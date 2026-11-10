#![allow(dead_code, unused_imports, non_local_definitions)]
use mettail_macros::language;

language! {
    name: FunctionParameter,
    options {
        hosted_in: "tests/definitions/functionparameter.rs",
        parse_only: true,
        emit_tests: false,
        emit_simulator: false,
        emit_blockly: false,
    },
    types { Proc },
    terms {
        Unit . |- "unit" : Proc;
        Lam . ^x.body:[Proc -> Proc] |- "lam" x "." body : Proc;
        Hold . value:[Proc -> Proc] |- "hold" "(" value ")" : Proc;
        Nested . value:[Proc -> [Proc -> Proc]] |- "nested" "(" value ")" : Proc;
        Many . values:Vec([Proc -> Proc]) |- "[" values.*sep(",") "]" : Proc;
    },
    equations {},
    rewrites {},
}
