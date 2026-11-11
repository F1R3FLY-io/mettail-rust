#![allow(dead_code, unused_imports, non_local_definitions)]
use mettail_macros::language;

language! {
    name: FunctionReadback,
    options {
        emit_tests: false,
        emit_simulator: false,
        emit_blockly: false,
    },
    types { Proc Name },
    terms {
        Name0 . |- "name" : Name;
        Zero . |- "zero" : Proc;
        One . |- "one" : Proc;
        Hold . value:[Proc -> Proc] |- "hold" "(" value ")" : Proc;
        Nested . value:[Proc -> [Proc -> Proc]] |- "nested" "(" value ")" : Proc;
        Maybe . *opt(value:[Proc -> Proc]) |- "maybe" *opt("(" value ")") : Proc;
        Pair . left:Proc, right:Proc |- "pair" "(" left "," right ")" : Proc;
        Control . value:Proc |- "control" "(" value ")" : Proc;
        Probe . value:Proc |- "probe" value : Proc ![value.clone()] fold;
    },
    equations {},
    rewrites {
        ControlStep . |- (Control value) ~> value;
    },
}
