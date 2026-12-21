---
cross_references:
  - purpose: current
    repository: https://gitlab.com/smart-assets.io/gitlab-profile
    checkout: ../../SA/top-level-gitlab-profile
    revision: master
    path: docs/common/git-interaction-policy.md
    url: https://gitlab.com/smart-assets.io/gitlab-profile/-/blob/master/docs/common/git-interaction-policy.md
  - purpose: current
    repository: https://gitlab.com/smart-assets.io/gitlab-profile
    checkout: ../../SA/top-level-gitlab-profile
    revision: master
    path: docs/common/core-prompt/simplified-technical-english.md
    url: https://gitlab.com/smart-assets.io/gitlab-profile/-/blob/master/docs/common/core-prompt/simplified-technical-english.md
  - purpose: current
    repository: https://gitlab.com/smart-assets.io/gitlab-profile
    checkout: ../../SA/top-level-gitlab-profile
    revision: master
    path: docs/common/cross-reference-standards.md
    url: https://gitlab.com/smart-assets.io/gitlab-profile/-/blob/master/docs/common/cross-reference-standards.md
---

# MeTTaIL Agent Instructions

<!-- ste-policy: required -->

MeTTaIL generates Rust parsers, abstract syntax trees, substitution operations, and Ascent rewrite rules from `language!` definitions.
`CLAUDE.md` loads this file. Keep shared instructions here and detailed guidance in the documents below.

## Start here

1. Check the [task list](docs/ToDos.md) for related work, claims, and acceptance criteria.
2. Read the [contribution guide](docs/meta/contributing.md) and the relevant sections of the [documentation index](docs/README.md).
3. Identify the affected crates, assumptions, and tests before changing code.

Follow the user's current instructions when repository guidance conflicts with them.
Keep changes within the requested scope. Delegate work only when the user requests it.
Keep credentials, personal data, and local assistant settings out of the repository.

## Git controls

Follow the Git policy in the frontmatter. Use interactive mode unless the user selects another mode.

- Run GitHub CLI commands as `env -u GITHUB_TOKEN gh ...` to use stored credentials.
- Work in the current checkout and branch unless the user selects another one.
- Get confirmation before creating, switching, or deleting branches or changing worktrees.
- Get confirmation before moving files with Git or changing the stash.
- Do not use stash `pop`, `drop`, `clear`, or `branch`.
- Use the harness commands for commits and pushes. Get explicit authorization for each commit, including merge commits.
- Keep other contributors' changes intact. Do not include unrelated changes or assistant attribution in commits.

## Development controls

Change the language definition or its generator. The build regenerates the inspection files in `languages/src/generated/`.
Keep unit tests near the implementation. Put language integration tests in [languages/tests](languages/tests/).
Use the [RhoCalc walkthrough](docs/examples/rhocalc/00-overview.md) to trace a language through the pipeline.

| Area | Source |
| --- | --- |
| Language definitions and exports | [languages/src](languages/src/lib.rs) |
| Macro entry point, validation, and code generation | [language!](macros/src/lib.rs), [ast](macros/src/ast/), [gen](macros/src/gen/) |
| Lexer and parser generation | [PraTTaIL](prattail/src/) |
| Ascent rewrite rules | [macros/src/logic](macros/src/logic/) |
| Binding, substitution, and collections | [runtime](runtime/src/) |
| Query execution and Ascent syntax | [query](query/src/lib.rs), [ascent_syntax_export](ascent_syntax_export/src/lib.rs) |
| Interactive term explorer | [REPL](repl/src/main.rs) |

For embedded language changes, use the [conformance matrix](docs/design/embedded-language-conformance.md).
Record the backend revision with each result. Distinguish proposed capabilities from behavior verified by the consumer.

## Build and verification

Follow the [development setup](README.md#development-setup) for the nightly toolchain and platform linker.
Development and test builds use Cranelift. Release builds use LLVM.
On Apple Silicon, run this command before nightly tests or Git hooks to prevent hangs in `HashBag` doctests.

```sh
export RUSTDOCFLAGS=-Zcodegen-backend=cranelift
```

Use `cargo run -- rhocalc` to explore RhoCalc.
For focused tests, use `cargo test -p mettail-prattail` or `cargo test -p mettail-languages`.
The [pre-commit hook](hooks/pre-commit) runs these checks.

```sh
cargo fmt --all -- --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-features --workspace
```

The [pre-push hook](hooks/pre-push) repeats the tests and runs `cargo build --release`.
See the [CI workflow](.github/workflows/ci.yml) for stable toolchain adjustments, platform tests, and documentation checks.

## Writing controls

Follow the Simplified Technical English (STE) and cross-reference policies in the frontmatter.
Use Markdown and Mermaid for documentation. Use document-relative links within this checkout.
For other repositories, provide a structured reference with a local checkout and a matching hosted URL.
Use a full commit ID for evidence.

Run the STE Check for changed prompt or policy files and the reference checker for changed Markdown.
An automated check cannot replace human STE Review.
Use the [Markdown link workflow](.github/workflows/markdown-link-check.yml) to reproduce the repository link check.
