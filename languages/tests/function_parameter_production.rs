#[path = "definitions/functionparameter.rs"]
mod definition;
use definition::Proc;
use std::sync::Arc;

#[test]
fn ordinary_function_fields_parse_with_existing_generated_actions() {
    let direct = Proc::parse_via_wpda("lam x.x").unwrap();
    assert_eq!(
        Proc::parse_via_wpda("hold(lam x.x)").unwrap(),
        Proc::Hold(Arc::new(direct.clone()))
    );
    let nested = Proc::parse_via_wpda("lam x.lam y.x").unwrap();
    assert_eq!(
        Proc::parse_via_wpda("nested(lam x.lam y.x)").unwrap(),
        Proc::Nested(Arc::new(nested))
    );
    assert_eq!(
        Proc::parse_via_wpda("[lam x.x,lam y.y]").unwrap(),
        Proc::Many(vec![direct, Proc::parse_via_wpda("lam y.y").unwrap()])
    );
}
