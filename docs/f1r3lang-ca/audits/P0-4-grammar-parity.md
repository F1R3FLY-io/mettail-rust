# P0-4 grammar parity audit: rholang-rs `00708d1` against MeTTaIL's Rholang grammar

Status: provisional (base `dd3bc6c`; expect a rebase if the wip snapshot is ahead). Nothing is fixed here.

## What was compared

- **rholang-rs** `00708d1` (branch `merge/syntax-dev-master-6e678c9`), `rholang-tree-sitter/grammar.js`.
- **MeTTaIL** `mettail-rust` `dd3bc6c`, the `language! { name: Rholang, version: "1.4-preview.1" }` definition in `languages/src/rholang.rs`, and its lowering in `rholang-runtime/src/rholang_ast.rs`.

## How each column was obtained

- **rholang-rs column: run.** The committed `rholang-tree-sitter/src/parser.c` at `00708d1` was compiled and each input parsed. "accepts" means no error node and exactly one top-level process. `source_file` is `repeat(_proc)`, so an input the grammar does not know as a construct can still parse as several juxtaposed processes; those are reported as rejected as one construct.
- **MeTTaIL column: read, not run.** The workspace does not build from a fresh clone (see P0-3), so no MeTTaIL parser was executed. Verdicts come from the term rules of the `language!` definition. Where the same or a near-identical input already appears in the repository's tests, the note says so. Rules the generator adds implicitly (variables, grouping parentheses, set delimiters, string escapes) were not traced; rows that depend on them say so.

Every MeTTaIL verdict must be re-run once the workspace builds. The inputs are in `P0-4-cases.tsv` beside this file.

## Findings that need a decision

1. **The normative where-clause form does not parse in rholang-rs `00708d1`** (C17, run). `for(..){% P %}[t2]` is rejected: `signed_cont` is `{% P %}` with no trailing signature. MeTTaIL parses the same text but as a lookahead `p[n]` applied to the receive (read), which its lowering refuses. Two neighbouring forms are accepted by both today: C17b (no `[t2]`) and C17c (body `{ {% P %}[t2] }`).
2. **MeTTaIL's Rholang grammar is a core calculus, not surface Rholang.** It has no production for `if`/`else`, `match`, `select`, `contract`, `let`, `bundle`, peek `<<-`, `?!`, sync send, name or collection remainders, tuples, `--`, `%%`, simple types, logical connectives in patterns, var-refs, agents, `try`/`catch`, lambda, application or Pi types.
3. **`where` exists on receipts only.** rholang-rs also has it on `select` branches and `match` cases; MeTTaIL has neither construct.
4. **`foreach`/`yield`: not accepted by MeTTaIL** (C29, C30). Reported only.
5. **Silent meaning change** (C56): a simple type in a pattern, such as `@Int`, reads in MeTTaIL as a variable pattern.
6. **Cost surface differences.** rholang-rs has a per-seal phlo limit `[s; n]` that MeTTaIL lacks (C02). MeTTaIL has parenthesised signatures that rholang-rs lacks (C06).
7. **MeTTaIL-only syntax** (C72 to C81): DDL `Module`/`Theory`, FLT quasi-quotes, bag and byte literals, lookahead, `implies`, bit operators, `error`, unsuffixed floats, non-decimal integers.

## Table

| ID | Construct | Test input | rholang-rs `00708d1` (run) | MeTTaIL `dd3bc6c` (read) | Basis / note |
|---|---|---|---|---|---|
| C01 | signed term {% P %}[s] | `{% Nil %}[alice]` | accepts (`signed_term`) | **accepts** | `PCostSignedTerm`; same input in repo tests |
| C02 | signed term with phlo limit [s; n] | `{% Nil %}[alice; 100]` | accepts (`signed_term`) | **rejects** | `PCostSignedTerm` has no `; n` limit slot |
| C03 | signature: hash # P | `{% Nil %}[#Nil]` | accepts (`signed_term`) | **accepts** | `CostSigHash`; same input in repo tests |
| C04 | signature: compound (*) | `{% Nil %}[alice (*) bob]` | accepts (`signed_term`) | **accepts** | `CostSigCompound`; near-identical input in repo tests |
| C05 | signature: transfer -o | `{% Nil %}[alice -o bob]` | accepts (`signed_term`) | **accepts** | `CostSigTransfer`; same input in repo tests |
| C06 | signature: parenthesised group | `{% Nil %}[(alice (*) bob) -o carol]` | rejects | **accepts** | `CostSigGroup`. MeTTaIL-only: rholang-rs has no parenthesised signature |
| C07 | token stack s :: () | `alice :: ()` | accepts (`token_stack`) | **accepts** | `PCostStackCons` + `CostStackChainEmpty` |
| C08 | token stack, two layers | `alice :: #Nil :: ()` | accepts (`token_stack`) | **accepts** | `CostStackChainCons` |
| C09 | located stacks in parallel | `alice :: () \| bob :: ()` | accepts (`par`) | **accepts** | `PParInfix` of two stacks; `CostStackPar` is a second candidate reading inside a chain group |
| C10 | signed bind {% y <- x %}[s] | `for({% y <- x %}[alice]){ Nil }` | accepts (`input`) | **accepts** | `InputBindCostSigned`; same input in repo tests |
| C11 | signed bind, no names | `for({% <- x %}[alice]){ Nil }` | accepts (`input`) | **accepts** | `InputBindCostSignedEmpty`; same input in repo tests |
| C12 | signed bind joined with plain bind | `for(a <- c & {% y <- x %}[alice]){ Nil }` | accepts (`input`) | **accepts** | `ForRowNoWhere`; similar input in repo tests |
| C13 | signed continuation for(..){% P %} | `for(y <- x){% Nil %}` | accepts (`input`) | **accepts** | `PForCostSigned`; similar input in repo tests |
| C14 | where on a receipt | `for(y <- x where y == 1){ Nil }` | accepts (`input`) | **accepts** | `ForRowSingleWhere`; similar input in repo tests |
| C15 | where on a joined receipt | `for(a <- c1 & b <- c2 where a > 1 and b > 2){ Nil }` | accepts (`input`) | **accepts** | `ForRowWhere`; same row in repo tests |
| C16 | where guard that is itself a signed term | `for(y <- x where {% y == 1 %}[t1]){ Nil }` | accepts (`input`) | **accepts** | syntactically (`cond:Proc`). Whether the guard classifier admits a signed term as a guard was not traced |
| C17 | normative form (decision 2026-12-10) | `{% for(y <- x where {% y == 1 %}[t1]){% Nil %}[t2] %}[s]` | rejects | **DIFFERS** | parses, but as `PLookahead(PForCostSigned(..), t2)`: the `[t2]` is read as the postfix lookahead `p[n]`, not as a cost on the body. Lowering then refuses a lookahead on a non-send |
| C17b | normative form without [t2] on the body | `{% for(y <- x where {% y == 1 %}[t1]){% Nil %} %}[s]` | accepts (`signed_term`) | **accepts** | `PCostSignedTerm` over `PForCostSigned`; both halves appear in repo tests |
| C17c | normative form, body a block holding a signed term | `{% for(y <- x where {% y == 1 %}[t1]){ {% Nil %}[t2] } %}[s]` | accepts (`signed_term`) | **accepts** | body is `PPar{ PCostSignedTerm }` |
| C18 | sequential receipts ; | `for(a <- c1 ; b <- c2){ Nil }` | accepts (`input`) | **accepts** | `rows.*sep(";")` |
| C19 | repeated bind <= | `for(y <= x){ Nil }` | accepts (`input`) | **accepts** | `InputBindPersistent` |
| C20 | peek bind <<- | `for(y <<- x){ Nil }` | accepts (`input`) | **rejects** | no `<<-` production |
| C21 | source x?! | `for(y <- x?!){ Nil }` | accepts (`input`) | **rejects** | no `?!` production |
| C22 | source x!?(args) | `for(y <- x!?(1)){ Nil }` | accepts (`input`) | **accepts** | `InputBindQuery`; similar input in repo tests. Lexed as `!` `?`, so `x! ?(1)` is also accepted |
| C23 | source method sugar x!m(args) | `for(y <- x!m(1)){ Nil }` | accepts (`input`) | **rejects** | no method-sugar source |
| C24 | name remainder ...@rest | `for(a, ...@rest <- x){ Nil }` | accepts (`input`) | **rejects** | `InputBindPolyadic` has no remainder |
| C25 | select | `select { y <- x => { Nil } }` | accepts (`choice`) | **rejects** | no `select` production |
| C26 | select branch with where | `select { y <- x where y == 1 => { Nil } }` | accepts (`choice`) | **rejects** | no `select` production |
| C27 | match | `match x { 1 => Nil _ => Nil }` | accepts (`match`) | **rejects** | no `match` production |
| C28 | match case with where | `match x { y where y > 1 => Nil _ => Nil }` | accepts (`match`) | **rejects** | no `match` production |
| C29 | foreach / yield | `foreach (a <- xs) yield (r) { Nil }` | accepts (`foreach`) | **rejects** | no `foreach` / `yield` production |
| C30 | foreach with & and where | `foreach (a <- xs & b <- ys where a == b) yield (r) { Nil }` | accepts (`foreach`) | **rejects** | no `foreach` / `yield` production |
| C31 | if / else | `if (true) { Nil } else { Nil }` | accepts (`ifElse`) | **rejects** | no `if` / `else` production |
| C32 | let (linear) | `let x <- 1 in { Nil }` | accepts (`let`) | **rejects** | `let` exists only inside DDL theory expressions |
| C33 | let var decl x = P | `let x = 1 in { Nil }` | accepts (`let`) | **rejects** | `let` exists only inside DDL theory expressions |
| C34 | contract | `contract c(x) = { Nil }` | accepts (`contract`) | **rejects** | no `contract` production |
| C35 | bundle | `bundle+{ Nil }` | accepts (`bundle`) | **rejects** | no `bundle` production |
| C36 | new | `new x in { Nil }` | accepts (`new`) | **accepts** | `PNew` |
| C37 | new without braces | `new x in x!(1)` | accepts (`new`) | **rejects** | `PNew` requires `in { .. }` |
| C38 | new with uri | `new x(`rho:io:stdout`) in { Nil }` | accepts (`new`) | **accepts** | `PNewUris` |
| C39 | send | `x!(1)` | accepts (`send`) | **accepts** | `POutput` |
| C40 | persistent send | `x!!(1)` | accepts (`send`) | **accepts** | `PPersistOutput` |
| C41 | send, many args | `x!(1, 2, 3)` | accepts (`send`) | **accepts** | `POutput2Plus` |
| C42 | sync send, empty cont | `x!?(1).` | accepts (`send_sync`) | **rejects** | no sync-send production |
| C43 | sync send, cont | `x!?(1); Nil` | accepts (`send_sync`) | **rejects** | no sync-send production |
| C44 | method send sugar | `x!m(1).` | accepts (`send_method`) | **rejects** | no method-send production |
| C45 | par | `Nil \| Nil` | accepts (`par`) | **accepts** | `PParInfix` |
| C46 | for body unbraced is rejected / block required | `for(y <- x){ y!(1) }` | accepts (`input`) | **accepts** | `PForUser` |
| C47 | eval *x | `*x` | accepts (`eval`) | **accepts** | `PDrop` |
| C48 | quote @P | `@Nil!(1)` | accepts (`send`) | **accepts** | `POutputNil`; same shape in repo tests |
| C49 | agent block | `agent a { constructor(x) { Nil } \| method m(y) { Nil } }` | accepts (`agent_block`) | **rejects** | no `agent` production |
| C50 | try / catch | `try @v <- x { Nil } catch @e { Nil }` | accepts (`try_block`) | **rejects** | no `try` / `catch` production |
| C51 | lambda | `(x) => x` | accepts (`lambda`) | **rejects** | no lambda production |
| C52 | application f(args) | `f(1)` | accepts (`app`) | **rejects** | no application production |
| C53 | Pi type | `(x: Int) -> Int` | accepts (`pi`) | **rejects** | no Pi production |
| C54 | var ref =x | `match x { =y => Nil }` | accepts (`match`) | **rejects** | no `match`, no `=x` var-ref |
| C55 | connectives /\ \/ ~ | `for(@{Int /\ ~Nil} <- x){ Nil }` | accepts (`input`) | **rejects** | `/\\` `\\/` exist only between DDL theory expressions; no `~` |
| C56 | simple type in pattern | `for(@Int <- x){ Nil }` | accepts (`input`) | **DIFFERS** | no simple-type production; `Int` lexes as an identifier, so the pattern reads as a variable that binds anything |
| C57 | FixedPoint pattern | `for(@FixedPoint(2) <- x){ Nil }` | accepts (`input`) | **rejects** | `FixedPoint` is an identifier and there is no application production |
| C58 | arithmetic / comparison / boolean | `1 + 2 * 3 == 7 and not false or true` | accepts (`or`) | **accepts** | `Add` `Mul` `Eq` `And` `Not` `Or`. Relative precedence not compared |
| C59 | ++ and -- | `[1] ++ [2] -- [1]` | accepts (`diff`) | **partial** | `++` accepted (`Concat`); no `--` production |
| C60 | interpolation %% | `"a${x}" %% {"x": 1}` | accepts (`interpolation`) | **rejects** | no `%%` production |
| C61 | method call | `x.length()` | accepts (`method`) | **accepts** | `MethodCall` |
| C62 | matches | `x matches 1` | accepts (`matches`) | **accepts** | `Matches` |
| C63 | list / tuple / set / map / pathmap | `[1, 2] \| (1, 2) \| Set(1, 2) \| {1: 2} \| {\| 1, 2 \|}` | accepts (`par`) | **partial** | list, map, pathmap accepted; no tuple production; `Set(..)` delimiters are generator defaults and were not traced |
| C64 | collection remainder ...r | `for(@[a, ...r] <- x){ Nil }` | accepts (`input`) | **rejects** | no `...` outside the DDL |
| C65 | unit () | `()` | accepts (`unit`) | **accepts** | `PUnit` |
| C66 | wildcard _ | `for(_ <- x){ Nil }` | accepts (`input`) | **accepts** | `_` lexes as an identifier. Whether it lowers to a wildcard was not traced |
| C67 | sized ints 1i8 / 1u8 | `1i8 + 2i8 \| 1u8` | accepts (`par`) | **rejects** | integer suffixes are `i32` `i64` `u32` only |
| C68 | bigint / bigrat | `1n \| 1r` | accepts (`par`) | **accepts** | `BigInt` and `BigRat` literals |
| C69 | float suffix f64 / fixed 1.5p1 | `1.5f64 \| 1.5p1` | accepts (`par`) | **accepts** | `Float` (optional `f64`) and `Fixed` literals |
| C70 | string / uri / bool literal | `"s" \| `rho:io:stdout` \| true` | accepts (`par`) | **partial** | string and bool accepted; a URI literal is accepted only as a `new` binder annotation, not as a process |
| C71 | comments | `// c\n/* d */ Nil` | accepts (`nil`) | **accepts** | `LineComment` / `BlockComment` |
| C72 | unsuffixed float 1.5 | `1.5` | rejects | **accepts** | MeTTaIL-only: `Float` pattern needs no suffix |
| C73 | hex int 0x1F | `0x1F` | rejects as one construct (reads 2 juxtaposed processes) | **accepts** | MeTTaIL-only: hex / octal / binary integers |
| C74 | byte literal b"0a" | `b"0a"` | rejects as one construct (reads 2 juxtaposed processes) | **accepts** | MeTTaIL-only: `Bytes` literal |
| C75 | bag literal #{ a \| b }# | `#{ 1 \| 2 }#` | rejects | **accepts** | MeTTaIL-only: `Bag` literal |
| C76 | FLT quasi-quote lang:Sort`..` | `x!(calc:Int`1 + 2`)` | rejects | **accepts** | MeTTaIL-only: `PFlt` quasi-quote. Needs a registered guest language to prepare |
| C77 | Module declaration | `Module M { Nil }` | rejects as one construct (reads 3 juxtaposed processes) | **accepts** | MeTTaIL-only: `DdlModule` |
| C78 | Theory declaration | `Theory T() { Empty }` | rejects as one construct (reads 3 juxtaposed processes) | **accepts** | MeTTaIL-only: `DdlTheory` |
| C79 | implies / bitand / bitor / bitnot | `true implies false \| 1 bitand 2 \| bitnot 1` | rejects as one construct (reads 6 juxtaposed processes) | **accepts** | MeTTaIL-only: `Implies` `BitAnd` `BitNot`. Lowering refuses the bit operators |
| C80 | lookahead p[n] | `x[1]` | rejects as one construct (reads 2 juxtaposed processes) | **accepts** | MeTTaIL-only: `PLookahead` |
| C81 | error literal | `error` | accepts (`var`) | **accepts** | MeTTaIL-only: `Err` |
