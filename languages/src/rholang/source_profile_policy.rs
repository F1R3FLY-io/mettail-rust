//! The single closed Rholang source-profile table.
//!
//! Each row names an actual generated constructor and all its original field
//! slots. Rust types are consumed by the macro census; transitions are consumed
//! by both the census and the typed host policy. Opaque slots contain no host
//! category child. This table is deliberately independent of parser machinery.
//!
//! T/N/P/PN/G/D select term/name/pattern/name-pattern/guard/declaration roles.
//! I inherits the incoming role. Q maps a name-pattern quotation to a pattern
//! and other quotations to terms. B preserves guard context, otherwise term.

macro_rules! rholang_source_profile_rows {
    ($consumer:ident) => {
        $consumer! {
            Proc::PZero => [];
            Proc::PUnit => [];
            Proc::PCostSignedTerm => [Arc<Proc> => T, Arc<CostSig> => T];
            Proc::PCostStackCons => [Arc<CostSig> => T, Arc<CostStackChain> => T];
            CostSig::CostSigTransfer => [Arc<CostSig> => T, Arc<CostSig> => T];
            CostSig::CostSigCompound => [Arc<CostSig> => T, Arc<CostSig> => T];
            CostSig::CostSigGround => [Arc<Name> => N];
            CostSig::CostSigHash => [Arc<Proc> => T];
            CostSig::CostSigGroup => [Arc<CostSig> => I];
            CostStack::CostStackLift => [Arc<CostStackChain> => I];
            CostStack::CostStackPar => [Arc<CostStack> => I, Arc<CostStackChain> => I];
            CostStackChain::CostStackChainEmpty => [];
            CostStackChain::CostStackChainCons => [Arc<CostSig> => T, Arc<CostStackChain> => T];
            CostStackChain::CostStackChainGroup => [Arc<CostStack> => I];
            Proc::POutputNilEmpty => [];
            Proc::PPersistOutputNilEmpty => [];
            Proc::MapEmpty => [];
            Proc::PVar => [OrdVar => Opaque];
            Proc::PDrop => [Arc<Name> => N];
            Proc::PPar => [HashBag<Proc> => I];
            Proc::PParInfix => [Arc<Proc> => I, Arc<Proc> => I];
            Proc::POutput => [Arc<Name> => N, Arc<Proc> => T];
            Proc::PPersistOutput => [Arc<Name> => N, Arc<Proc> => T];
            Proc::POutputQuoted => [Arc<Name> => N, Arc<Proc> => T];
            Proc::POutputShort => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::PLookaheadAll => [Arc<Proc> => T];
            Proc::PLookahead => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::PPersistOutputShort => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::POutputEmpty => [Arc<Name> => N];
            Proc::PPersistOutputEmpty => [Arc<Name> => N];
            Proc::POutputQuotedEmpty => [Arc<Name> => N];
            Proc::POutput2Plus => [Arc<Name> => N, Arc<Proc> => T, Vec<Proc> => T];
            Proc::PPersistOutput2Plus => [Arc<Name> => N, Arc<Proc> => T, Vec<Proc> => T];
            Proc::POutputQuoted2Plus => [Arc<Name> => N, Arc<Proc> => T, Vec<Proc> => T];
            Proc::POutputShortEmpty => [Arc<Proc> => T];
            Proc::PPersistOutputShortEmpty => [Arc<Proc> => T];
            Proc::POutputNil => [Arc<Proc> => T];
            Proc::PPersistOutputNil => [Arc<Proc> => T];
            Proc::POutputShort2Plus => [Arc<Proc> => T, Arc<Proc> => T, Vec<Proc> => T];
            Proc::PPersistOutputShort2Plus => [Arc<Proc> => T, Arc<Proc> => T, Vec<Proc> => T];
            Proc::POutputNil2Plus => [Arc<Proc> => T, Vec<Proc> => T];
            Proc::PPersistOutputNil2Plus => [Arc<Proc> => T, Vec<Proc> => T];
            Proc::PNew => [Scope<Vec<Binder<String>>,Arc<Proc>> => T];
            Proc::PNewUris => [Vec<Uri> => I, Scope<Vec<Binder<String>>,Arc<Proc>> => T];
            Proc::PForUser => [Vec<ForRow> => I, Arc<Proc> => T];
            Proc::PForCostSigned => [Vec<ForRow> => I, Arc<Proc> => T];
            ForRow::ForRowSingleNoWhere => [Arc<InputBind> => I];
            ForRow::ForRowSingleWhere => [Arc<InputBind> => I, Arc<Proc> => G];
            ForRow::ForRowNoWhere => [Arc<InputBind> => I, Vec<InputBind> => I];
            ForRow::ForRowWhere => [Arc<InputBind> => I, Vec<InputBind> => I, Arc<Proc> => G];
            InputBind::InputBind => [Arc<Name> => PN, Arc<Name> => N];
            InputBind::InputBindPersistent => [Arc<Name> => PN, Arc<Name> => N];
            InputBind::InputBindPolyadic => [Arc<Name> => PN, Vec<Name> => PN, Arc<Name> => N];
            InputBind::InputBindPersistentPolyadic => [Arc<Name> => PN, Vec<Name> => PN, Arc<Name> => N];
            InputBind::InputBindEmpty => [Arc<Name> => N];
            InputBind::InputBindEmptyPersistent => [Arc<Name> => N];
            InputBind::InputBindQuoted => [Arc<Proc> => P, Arc<Name> => N];
            InputBind::InputBindQuotedPersistent => [Arc<Proc> => P, Arc<Name> => N];
            InputBind::InputBindQuery => [Arc<Name> => PN, Arc<Name> => N, Vec<Proc> => T];
            InputBind::InputBindEmptyQuery => [Arc<Name> => N, Vec<Proc> => T];
            InputBind::InputBindQuotedQuery => [Arc<Proc> => P, Arc<Name> => N, Vec<Proc> => T];
            InputBind::InputBindCostSigned => [Arc<Name> => PN, Arc<Name> => N, Arc<CostSig> => T];
            InputBind::InputBindCostSignedEmpty => [Arc<Name> => N, Arc<CostSig> => T];
            Name::NVar => [OrdVar => Opaque];
            Name::NQuoteNil => [];
            Name::NParen => [Arc<Name> => I];
            Name::NQuote => [Arc<Proc> => Q];
            Name::NQuoteShort => [Arc<Proc> => Q];
            Proc::CastInt => [Arc<Int> => I];
            Proc::CastBigInt => [Arc<BigInt> => I];
            Proc::CastBool => [Arc<Bool> => I];
            Proc::CastStr => [Arc<Str> => I];
            Proc::CastFloat => [Arc<Float> => I];
            Proc::CastBytes => [Arc<Bytes> => I];
            Proc::CastList => [Arc<List> => I];
            Proc::CastMap => [Arc<Map> => I];
            Int::NumLit => [i64 => Opaque];
            // Changed because every other row writes a carrier by its last path
            // segment (`Arc<Proc>` for `std::sync::Arc<Proc>`), and the macro
            // census compares slots with the actual field types under that
            // normalization (`shape` in macros/src/gen/term_ops/source_profile_tests.rs).
            // The full path made the census refuse an identical carrier.
            // `define_profile` reads only the roles. The code was:
            // BigInt::NumLit => [mettail_runtime::CanonicalBigInt => Opaque];
            BigInt::NumLit => [CanonicalBigInt => Opaque];
            Int::NegInt => [Arc<Int> => I];
            Bool::BoolLit => [bool => Opaque];
            Str::StringLit => [String => Opaque];
            // Changed for the same carrier normalization as `BigInt::NumLit`
            // above. The code was:
            // Float::FloatLit => [mettail_runtime::CanonicalFloat64 => Opaque];
            Float::FloatLit => [CanonicalFloat64 => Opaque];
            Bytes::BytesLit => [Vec<u8> => Opaque];
            List::ListLit => [Vec<Proc> => I];
            Map::MapLit => [HashMapLit<Proc,Proc> => I];
            Proc::MethodCall => [Arc<Proc> => T, String => Opaque, Vec<Proc> => T];
            Proc::Concat => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Add => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Sub => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Mul => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Div => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Mod => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::NegProc => [Arc<Proc> => T];
            Proc::Eq => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Ne => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Lt => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::Gt => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::LtEq => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::GtEq => [Arc<Proc> => T, Arc<Proc> => T];
            Proc::And => [Arc<Proc> => B, Arc<Proc> => B];
            Proc::Or => [Arc<Proc> => B, Arc<Proc> => B];
            Proc::Implies => [Arc<Proc> => B, Arc<Proc> => B];
            Proc::Not => [Arc<Proc> => B];
            Proc::Matches => [Arc<Proc> => T, Arc<Proc> => P];
            Proc::PFlt => [Arc<FltNode> => Opaque];
            Proc::PFltFence => [Arc<FltNode> => Opaque];
            Proc::PFltBrace => [Arc<FltNode> => Opaque];
            Uri::UriText => [String => Opaque];
            Proc::DdlModule => [String => Opaque, Vec<DdlModuleItem> => D];
            Proc::DdlModuleImported => [Arc<DdlImports> => D, String => Opaque, Vec<DdlModuleItem> => D];
            Proc::DdlTheory => [String => Opaque, Vec<DdlParam> => D, Arc<DdlTheoryExpr> => D];
            DdlModuleItem::DdlModuleTheoryItem => [Arc<DdlTheoryExpr> => D];
            DdlModuleItem::DdlModuleProcItem => [Arc<Proc> => T];
            DdlParam::DdlParamDecl => [String => Opaque, Arc<DdlPath> => D];
            DdlPath::DdlPathQualified => [String => Opaque, Arc<DdlPath> => D];
            DdlPath::DdlPathName => [String => Opaque];
            DdlImports::DdlImportsNonEmpty => [Arc<DdlImport> => D, Vec<DdlImport> => D];
            DdlImport::DdlImportModuleAs => [String => Opaque, String => Opaque];
            DdlImport::DdlImportFromModule => [String => Opaque, String => Opaque];
            DdlTheoryExpr::DdlTheoryDiff => [Arc<DdlTheoryExpr> => D, Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryJoin => [Arc<DdlTheoryExpr> => D, Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryMeet => [Arc<DdlTheoryExpr> => D, Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryEmpty => [];
            DdlTheoryExpr::DdlTheoryFree => [Arc<DdlPath> => D];
            DdlTheoryExpr::DdlTheoryRef => [Arc<DdlPath> => D];
            DdlTheoryExpr::DdlTheoryLet => [String => Opaque, Arc<DdlTheoryExpr> => D, Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryBraceGroup => [Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryParenGroup => [Arc<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryApply => [Arc<DdlPath> => D, Vec<DdlTheoryExpr> => D];
            DdlTheoryExpr::DdlTheoryTypes => [Arc<DdlTheoryExpr> => D, Vec<DdlCatDecl> => D];
            DdlTheoryExpr::DdlTheoryExports => [Arc<DdlTheoryExpr> => D, Vec<DdlExport> => D];
            DdlTheoryExpr::DdlTheoryReplacements => [Arc<DdlTheoryExpr> => D, Vec<DdlReplacement> => D];
            DdlTheoryExpr::DdlTheoryTerms => [Arc<DdlTheoryExpr> => D, Vec<DdlTermRule> => D];
            DdlTheoryExpr::DdlTheoryEquations => [Arc<DdlTheoryExpr> => D, Vec<DdlEquation> => D];
            DdlTheoryExpr::DdlTheoryRewritesNamed => [Arc<DdlTheoryExpr> => D, String => Opaque, String => Opaque, Vec<DdlRewrite> => D];
            DdlTheoryExpr::DdlTheoryRewrites => [Arc<DdlTheoryExpr> => D, Vec<DdlRewrite> => D];
            DdlTheoryExpr::DdlTheoryOptions => [Arc<DdlTheoryExpr> => D, Vec<DdlOptionSection> => D];
            DdlTheoryExpr::DdlTheoryData => [Arc<DdlTheoryExpr> => D, Arc<Proc> => T];
            DdlTheoryExpr::DdlTheoryTypesImplicit => [Vec<DdlCatDecl> => D];
            DdlTheoryExpr::DdlTheoryExportsImplicit => [Vec<DdlExport> => D];
            DdlTheoryExpr::DdlTheoryReplacementsImplicit => [Vec<DdlReplacement> => D];
            DdlTheoryExpr::DdlTheoryTermsImplicit => [Vec<DdlTermRule> => D];
            DdlTheoryExpr::DdlTheoryEquationsImplicit => [Vec<DdlEquation> => D];
            DdlTheoryExpr::DdlTheoryRewritesNamedImplicit => [String => Opaque, String => Opaque, Vec<DdlRewrite> => D];
            DdlTheoryExpr::DdlTheoryRewritesImplicit => [Vec<DdlRewrite> => D];
            DdlTheoryExpr::DdlTheoryOptionsImplicit => [Vec<DdlOptionSection> => D];
            DdlTheoryExpr::DdlTheoryDataImplicit => [Arc<Proc> => T];
            DdlOptionSection::DdlOptionSemanticsLimits => [Vec<DdlLimitEntry> => D];
            DdlLimitEntry::DdlLimitAssignment => [String => Opaque, Arc<Int> => D];
            DdlCatDecl::DdlCategory => [String => Opaque];
            DdlCatDecl::DdlCategoryNoAdmit => [String => Opaque];
            DdlCatDecl::DdlCategoryCarrier => [String => Opaque, Arc<DdlCarrier> => D];
            DdlCatDecl::DdlCategoryNoAdmitCarrier => [String => Opaque, Arc<DdlCarrier> => D];
            DdlCarrier::DdlCarrierIdent => [String => Opaque];
            DdlCarrier::DdlCarrierBool => [];
            DdlCarrier::DdlCarrierStr => [];
            DdlExport::DdlExportDirect => [String => Opaque];
            DdlExport::DdlExportRename => [String => Opaque, String => Opaque];
            DdlReplacement::DdlReplacementRule => [String => Opaque, Arc<DdlTermRule> => D];
            DdlTermRule::DdlTerm => [String => Opaque, Vec<DdlBinding> => D, Vec<DdlSyntaxItem> => D, String => Opaque];
            DdlTermRule::DdlTermAttributed => [String => Opaque, Vec<DdlBinding> => D, Vec<DdlSyntaxItem> => D, String => Opaque, Arc<DdlTermAttr> => D, Vec<DdlTermAttr> => D];
            DdlTermRule::DdlToken => [String => Opaque, String => Opaque, Vec<DdlRegPiece> => D, String => Opaque];
            DdlRegPiece::DdlRegLiteral => [String => Opaque];
            DdlRegPiece::DdlRegEscape => [String => Opaque];
            DdlRegPiece::DdlRegOperator => [String => Opaque];
            DdlRegPiece::DdlRegClass => [String => Opaque, Vec<DdlRegClassPiece> => D, String => Opaque];
            DdlRegClassPiece::DdlRegClassLiteral => [String => Opaque];
            DdlRegClassPiece::DdlRegClassEscape => [String => Opaque];
            DdlRegClassPiece::DdlRegClassHyphen => [String => Opaque];
            DdlRegClassPiece::DdlRegClassCaret => [String => Opaque];
            DdlTermAttr::DdlTermAttrWord => [String => Opaque];
            DdlTermAttr::DdlTermAttrCall => [String => Opaque, Arc<Int> => D];
            DdlBinding::DdlBindingPlain => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlBinding::DdlBindingBinder => [String => Opaque, String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlSort::DdlSortHashBag => [String => Opaque];
            DdlSort::DdlSortSet => [String => Opaque];
            DdlSort::DdlSortList => [String => Opaque];
            DdlSort::DdlSortCategory => [String => Opaque];
            DdlSyntaxItem::DdlSyntaxProjection => [String => Opaque, String => Opaque];
            DdlSyntaxItem::DdlSyntaxTerminal => [String => Opaque];
            DdlSyntaxItem::DdlSyntaxArgument => [String => Opaque];
            DdlEquation::DdlEquationTypedDirect => [String => Opaque, Vec<DdlRewriteContextBinding> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlEquation::DdlEquationTypedConditional => [String => Opaque, Vec<DdlRewriteContextBinding> => D, Arc<DdlFreshnesses> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlEquation::DdlEquationDirect => [Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlEquation::DdlEquationConditional => [Arc<DdlFreshnesses> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlFreshnesses::DdlFreshnessOne => [Arc<DdlFreshness> => D];
            DdlFreshnesses::DdlFreshnessMore => [Arc<DdlFreshness> => D, Arc<DdlFreshnesses> => D];
            DdlFreshness::DdlFreshness => [String => Opaque, String => Opaque];
            DdlRewrite::DdlRewriteDirect => [String => Opaque, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlRewrite::DdlRewriteConditional => [String => Opaque, Arc<DdlPremises> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlRewrite::DdlRewriteTypedDirect => [String => Opaque, Vec<DdlRewriteContextBinding> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlRewrite::DdlRewriteTypedConditional => [String => Opaque, Vec<DdlRewriteContextBinding> => D, Arc<DdlPremises> => D, Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlRewrite::DdlRewriteProjection => [String => Opaque, String => Opaque, Arc<DdlProjectionDirection> => D, String => Opaque, Vec<DdlProjectionRule> => D];
            DdlRewrite::DdlRewriteCarrierProjection => [String => Opaque, String => Opaque, Arc<DdlProjectionDirection> => D, String => Opaque, Arc<DdlProjectionCarrierMode> => D];
            DdlProjectionCarrierMode::DdlProjectionCarrierOnly => [];
            DdlProjectionDirection::DdlProjectionForward => [];
            DdlProjectionDirection::DdlProjectionBackward => [];
            DdlProjectionDirection::DdlProjectionBoth => [];
            DdlProjectionRowHead::DdlProjectionHeadPlain => [String => Opaque];
            DdlProjectionRowHead::DdlProjectionHeadContext => [String => Opaque, Vec<DdlProjectionBinding> => D];
            DdlProjectionBinding::DdlProjectionBindingGuest => [String => Opaque, String => Opaque];
            DdlProjectionBinding::DdlProjectionBindingHost => [String => Opaque, String => Opaque];
            DdlProjectionPremises::DdlProjectionPremisesList => [Vec<DdlProjectionPremise> => D];
            DdlProjectionPremise::DdlProjectionPremiseCall => [String => Opaque, String => Opaque, String => Opaque];
            DdlProjectionPremise::DdlProjectionPremiseTransition => [String => Opaque, String => Opaque];
            DdlProjectionRule::DdlProjectionRuleDirect => [Arc<DdlProjectionRowHead> => D, Arc<DdlRuleAst> => D, Arc<DdlProjectionDirection> => D, Arc<DdlRuleAst> => D];
            DdlProjectionRule::DdlProjectionRuleConditional => [Arc<DdlProjectionRowHead> => D, Arc<DdlProjectionPremises> => D, Arc<DdlRuleAst> => D, Arc<DdlProjectionDirection> => D, Arc<DdlRuleAst> => D];
            DdlPremises::DdlPremiseOne => [Arc<DdlPremise> => D];
            DdlPremises::DdlPremiseMore => [Arc<DdlPremise> => D, Arc<DdlPremises> => D];
            DdlPremise::DdlPremise => [String => Opaque, String => Opaque];
            DdlPremise::DdlIntrinsicPremise => [String => Opaque, Vec<DdlPremiseInput> => D, Vec<DdlRewriteBinding> => D];
            DdlPremiseInput::DdlPremiseInput => [String => Opaque];
            DdlRewriteBinding::DdlRewriteBinding => [String => Opaque, Arc<DdlSort> => D];
            DdlRewriteContextBinding::DdlRewriteContextBinding => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextCategory => [String => Opaque];
            DdlRewriteContextType::DdlRewriteContextArrow => [Arc<DdlRewriteContextType> => D, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextMulti => [Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextHashBag => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextSet => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextList => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextRewrite => [String => Opaque, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextMap => [String => Opaque, Arc<DdlRewriteContextType> => D, Arc<DdlRewriteContextType> => D];
            DdlRewriteContextType::DdlRewriteContextPathMap => [String => Opaque, Arc<DdlRewriteContextType> => D, Arc<DdlRewriteContextType> => D];
            DdlRuleAst::DdlRuleAstSubst => [Arc<DdlRuleAst> => D, Arc<DdlRuleAst> => D];
            DdlRuleAst::DdlRuleAstSExp => [String => Opaque, Vec<DdlRuleAst> => D];
            DdlRuleAst::DdlRuleAstHostSExp => [String => Opaque, Vec<DdlRuleAst> => D];
            DdlRuleAst::DdlRuleAstBoolean => [Arc<Bool> => D];
            DdlRuleAst::DdlRuleAstString => [String => Opaque];
            DdlRuleAst::DdlRuleAstInteger => [Arc<Int> => D];
            // Added because 7f14e45e declared these three DDL literal rules
            // (languages/src/rholang.rs, DdlRuleAstBigInt..DdlRuleAstFixed) and
            // the declaration closure requires a row for every DdlRuleAst
            // variant. The role follows DdlRuleAstInteger.
            DdlRuleAst::DdlRuleAstBigInt => [Arc<BigInt> => D];
            DdlRuleAst::DdlRuleAstBigRat => [Arc<BigRat> => D];
            DdlRuleAst::DdlRuleAstFixed => [Arc<Fixed> => D];
            DdlRuleAst::DdlRuleAstBytes => [Arc<Bytes> => D];
            DdlRuleAst::DdlRuleAstFloat => [Arc<Float> => D];
            DdlRuleAst::DdlRuleAstAbs => [String => Opaque, Arc<DdlRuleAst> => D];
            DdlRuleAst::DdlRuleAstCollectionEmpty => [];
            DdlRuleAst::DdlRuleAstRemainderOnly => [Arc<DdlRuleAstRemainderName> => D];
            DdlRuleAst::DdlRuleAstVar => [String => Opaque];
            DdlRuleAst::DdlRuleAstCollection => [Arc<DdlRuleAstItems> => D];
            DdlRuleAst::DdlRuleAstCollectionRemainder => [Arc<DdlRuleAst> => D, Arc<DdlRuleAstRemainderTail> => D];
            DdlRuleAst::DdlRuleAstTypedCollectionEmpty => [Arc<DdlSort> => D];
            DdlRuleAst::DdlRuleAstTypedCollection => [Arc<DdlRuleAstItems> => D, Arc<DdlSort> => D];
            DdlRuleAst::DdlRuleAstTypedRemainderOnly => [Arc<DdlRuleAstRemainderName> => D, Arc<DdlSort> => D];
            DdlRuleAst::DdlRuleAstTypedCollectionRemainder => [Arc<DdlRuleAst> => D, Arc<DdlRuleAstRemainderTail> => D, Arc<DdlSort> => D];
            DdlRuleAstItems::DdlRuleAstItemOne => [Arc<DdlRuleAst> => D];
            DdlRuleAstItems::DdlRuleAstItemMore => [Arc<DdlRuleAst> => D, Arc<DdlRuleAstItems> => D];
            DdlRuleAstRemainderTail::DdlRuleAstTailRemainder => [String => Opaque];
            DdlRuleAstRemainderTail::DdlRuleAstTailMore => [Arc<DdlRuleAst> => D, Arc<DdlRuleAstRemainderTail> => D];
            DdlRuleAstRemainderName::DdlRuleAstRemainderName => [String => Opaque];
        }
    };
}

pub(crate) use rholang_source_profile_rows;
