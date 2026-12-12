//! Runtime-neutral semantic grammar representation for MeTTaIL.
//!
//! Front ends lower into [`GrammarCoreV1`]. Compiler back ends consume only
//! that representation and may emit a verified [`ParserImageV1`]. The image is
//! a cache: the grammar value, not an image supplied beside it, is authoritative.

pub mod allocation_policy;
mod authored;
mod authored_bindings;
mod authored_capture;
pub mod behavioral_pred;
mod canonical;
mod capability;
pub mod collection_declaration;
pub mod constructor_labels;
pub mod context_items;
mod core;
mod cost_image;
mod default_whitespace;
mod dynamic;
mod finite_grade_projection;
mod flt_validation;
pub mod guest_body;
mod host_complete_profile;
mod host_compound_profile;
mod image;
mod installed;
mod language_core;
mod stored_layout;
pub use stored_layout::{
    SourceSemanticField, SourceSemanticFieldKind, StoredLayout, StoredLayoutField,
    StoredLayoutOrigin, StoredLayoutRole, StoredPayloadAtom, StoredPayloadRole, StoredPayloadTag,
};
mod lexical_selection;
mod literal_name;
pub mod native_comparison;
mod native_kind;
mod native_type;
pub mod native_variable;
mod nonterminal;
mod normalize;
mod precedence;
mod projection_core;
pub mod rewrite_family;
mod rewrite_registration;
pub use rewrite_registration::{
    TheoryRewriteBindingV1, TheoryRewriteContextV1, TheoryRewriteRegistrationV1,
};
mod runtime;
mod runtime_source;
mod semantic_machine;
mod semantic_term;
mod source_equation_section;
mod source_equation_terms;
mod string_literal;
mod term_param;
pub mod term_param_walk;
mod theorem;
mod theory_image;
mod theory_image_codec;
mod theory_rule;
mod token_observation;
pub mod variant_roster;
mod weight;

pub use authored::*;
pub use authored_bindings::*;
pub use authored_capture::*;
pub use behavioral_pred::{BehavioralPred, PredArg, QuantifiedDomain, Quantifier};
pub use canonical::*;
pub use capability::*;
pub use constructor_labels::LiteralNativeObservation;
pub use core::*;
pub use cost_image::*;
pub use default_whitespace::{is_default_ascii_whitespace, try_skip_default_whitespace};
pub use dynamic::*;
pub use finite_grade_projection::*;
pub use flt_validation::*;
pub use guest_body::{GuestBodyData, GuestBodyHole, GuestBodyPiece, GuestBodySourceRange};
pub use host_complete_profile::*;
pub use host_compound_profile::*;
pub use image::*;
pub use installed::*;
pub use language_core::*;
pub use lexical_selection::{visit_lexical_survivors, LexicalSelectionError};
pub use literal_name::normalize_literal_name;
pub use native_kind::NativeKind;
pub use native_type::NativeType;
pub use nonterminal::NonTerminalKind;
pub use normalize::*;
pub use precedence::production_precedence_valid;
pub use projection_core::*;
pub use runtime::*;
pub use runtime_source::*;
pub use semantic_machine::*;
pub use semantic_term::*;
pub use source_equation_section::*;
pub use string_literal::*;
pub use term_param::{TermParamObservation, TermParamReader};
pub use theorem::*;
pub use theory_image::*;
pub use theory_image_codec::AccountedTheoryFingerprintError;
pub use theory_rule::*;
pub use token_observation::*;
pub use weight::*;
