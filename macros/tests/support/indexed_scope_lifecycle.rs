use super::*;
use quote::ToTokens;
use syn::visit_mut::VisitMut;

fn arms(tokens: TokenStream) -> Vec<syn::Arm> {
    syn::parse2::<syn::ExprMatch>(quote! { match value { #tokens } })
        .unwrap()
        .arms
}

struct ExtendMatch<'a> {
    expression: &'a str,
    arms: Vec<syn::Arm>,
    replace: bool,
    count: usize,
}

impl VisitMut for ExtendMatch<'_> {
    fn visit_expr_match_mut(&mut self, item: &mut syn::ExprMatch) {
        if item.expr.to_token_stream().to_string() == self.expression {
            if self.replace {
                item.arms = self.arms.clone();
            } else {
                item.arms.extend(self.arms.clone());
            }
            self.count += 1;
        } else {
            syn::visit_mut::visit_expr_match_mut(self, item);
        }
    }
}

fn extend_function(file: &mut syn::File, function: &str, expression: &str, added: Vec<syn::Arm>) {
    let item = file
        .items
        .iter_mut()
        .find_map(|item| match item {
            syn::Item::Fn(item) if item.sig.ident == function => Some(item),
            _ => None,
        })
        .expect("production function");
    let mut visitor = ExtendMatch {
        expression,
        arms: added,
        replace: false,
        count: 0,
    };
    visitor.visit_block_mut(&mut item.block);
    assert_eq!(visitor.count, 1, "production match in {function}");
}

fn fixture() -> syn::File {
    let (mut file, language, variants) = super::super::subst::indexed_scope_binding::fixture();
    for item in &mut file.items {
        if let syn::Item::Enum(item) = item {
            if language.types.iter().any(|ty| ty.name == item.ident) {
                item.attrs = vec![syn::parse_quote!(#[derive(Debug, PartialEq, Eq)])];
            }
        }
    }
    let category = format_ident!("Case");
    let ordinary = CloneEmissionNames::ordinary();
    let mut generated: syn::File = syn::parse2(generate_iterative_clone(&language)).unwrap();
    extend_function(
        &mut generated,
        "clone_handle_case",
        "source",
        variants
            .iter()
            .flat_map(|variant| arms(generate_visit_arm(&category, variant, &ordinary)))
            .collect(),
    );
    file.items.extend(generated.items);

    let plan = super::super::iterative_drop::select_dummy_plan(&language);
    let receipts = super::super::dummy_receipts::generate_dummy_receipts(&language, &plan).unwrap();
    let emission = CloneEmissionNames::checked(&language, &receipts);
    let tasks = generate_task_enum(&language, &emission);
    let engine = generate_engine(&language, &emission);
    let implementations = generate_impls(&language, &emission);
    let table = receipts.tokens;
    let mut generated: syn::File =
        syn::parse2(quote! { #table #tasks #engine #implementations }).unwrap();
    let template = generated
        .items
        .iter()
        .find_map(|item| match item {
            syn::Item::Fn(item) if item.sig.ident == "binding_handle_case_Empty" => {
                Some(item.clone())
            },
            _ => None,
        })
        .expect("production constructor handler");
    let mut selections = Vec::new();
    let mut assemblies = Vec::new();
    let mut declarations = Vec::new();
    for variant in &variants {
        let label = variant.label();
        let helper = format_ident!("binding_handle_case_{}", label);
        selections.extend(arms(quote! { Case::#label(..) => #helper::<E, F>, }));
        let mut definition = template.clone();
        definition.sig.ident = helper;
        let arm = generate_visit_arm(&category, variant, &emission);
        let mut visitor = ExtendMatch {
            expression: "source",
            arms: arms(quote! {
                #arm
                _ => unreachable!("checked binding constructor selector/payload mismatch"),
            }),
            replace: true,
            count: 0,
        };
        visitor.visit_block_mut(&mut definition.block);
        assert_eq!(visitor.count, 1);
        generated.items.push(syn::Item::Fn(definition));
        let task = generate_assemble_task(&category, variant, &emission).unwrap();
        let declaration: syn::ItemEnum = syn::parse2(quote! { enum Task { #task } }).unwrap();
        declarations.extend(declaration.variants);
        let task = format_ident!("AssembleCase_{}", label);
        let arm = generate_assemble_arm(&category, variant, false, &emission).unwrap();
        let (selection, definition) = generate_checked_task_handler(&task, arm, &emission);
        assemblies.extend(arms(selection));
        generated
            .items
            .extend(syn::parse2::<syn::File>(definition).unwrap().items);
    }
    let tasks = generated
        .items
        .iter_mut()
        .find_map(|item| match item {
            syn::Item::Enum(item) if item.ident == "CheckedBindingTask" => Some(item),
            _ => None,
        })
        .unwrap();
    tasks.variants.extend(declarations);
    extend_function(&mut generated, "binding_handle_case", "source", selections);
    extend_function(&mut generated, "copy_binding_iterative", "& task", assemblies);
    file.items.extend(generated.items);

    let mut generated: syn::File =
        syn::parse2(super::super::iterative_drop::generate_iterative_drop(&language)).unwrap();
    extend_function(
        &mut generated,
        "push_drop_children_case",
        "value",
        variants
            .iter()
            .flat_map(|variant| {
                arms(super::super::iterative_drop::indexed_scope_fixture_arm(
                    &category, variant, &language,
                ))
            })
            .collect(),
    );
    file.items.extend(generated.items);

    let field = super::super::subst::indexed_scope_binding::scope_field(false, true);
    let source = format_ident!("source");
    let shallow = indexed_scope_admission(&field, &source, false, &emission);
    let owned = indexed_scope_admission(&field, &source, true, &emission);
    let admission: syn::File = syn::parse2(quote! {
        fn scope_charge(source: &Option<Single>, owned: bool) -> (usize, usize) {
            let mut charge = (0, 0);
            let reserve = &mut |work, units| { charge = (work, units); Ok::<_, ()>(()) };
            let result: Result<(), mettail_runtime::BindingFailure<()>> = (|| {
                if owned { #owned } else { #shallow }
                Ok(())
            })();
            result.unwrap();
            charge
        }
    })
    .unwrap();
    file.items.extend(admission.items);
    file.items.extend(
        syn::parse_str::<syn::File>(include_str!("../fixtures/indexed_scope_lifecycle.rs"))
            .unwrap()
            .items,
    );
    file
}

#[test]
fn indexed_scope_lifecycle_emits_executable_fixture() {
    let fixture = fixture();
    if let Some(destination) = std::env::var_os("METTAIL_INDEXED_SCOPE_LIFECYCLE_FIXTURE") {
        let destination = std::path::PathBuf::from(destination);
        std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
        std::fs::write(destination, prettyplease::unparse(&fixture)).unwrap();
    }
}
