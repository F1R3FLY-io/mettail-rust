#!/usr/bin/env bash
set -euo pipefail

# Compile and run an already emitted declared-map consumer fixture.
#
# Usage, from the repository root:
#   bash scripts/verify-declared-map-consumers.sh <emitted-fixture.rs>
#
# The fixture file is written by the library test
# `declared_map_consumers_emit_executable_fixture` of the `macros` crate when
# METTAIL_DECLARED_MAP_CONSUMERS_FIXTURE names its destination. This script
# does not emit it. It wraps the file in a scratch crate under
# target/declared-map-consumer-fixture and runs that crate's tests, which are
# the properties of macros/tests/fixtures/declared_map_checked_operations.rs.

emitted_fixture="${1:?usage: $0 <emitted-fixture.rs> (run from the repository root)}"
repository_root="$PWD"
scratch_crate="$repository_root/target/declared-map-consumer-fixture"

if [[ ! -f "$emitted_fixture" ]]; then
  echo "emitted fixture not found: $emitted_fixture" >&2
  exit 2
fi
if [[ ! -f "$repository_root/runtime/Cargo.toml" || ! -f "$repository_root/Cargo.lock" ]]; then
  echo "run this script from the mettail-rust repository root" >&2
  exit 2
fi

mkdir -p "$scratch_crate/src"

# The dependency style of scripts/verify-scope-consumer-batch.py, limited to the
# crates that the emitted file names: the runtime, moniker (the derived
# BoundTerm expands to `extern crate moniker`) and proptest. The profile lines
# repeat the workspace profile, so the scratch crate builds as the workspace does.
cat > "$scratch_crate/Cargo.toml" <<MANIFEST
cargo-features = ["codegen-backend"]
[package]
name = "declared-map-consumer-fixture"
version = "0.0.0"
edition = "2021"
[workspace]
[dependencies]
mettail-runtime = { package = "runtime", path = "$repository_root/runtime" }
moniker = { version = "=0.5.0", features = ["moniker-derive"] }
proptest = "1"
[profile.dev]
codegen-backend = "cranelift"
debug = "line-tables-only"
[profile.dev.package.gxhash]
codegen-backend = "llvm"
[profile.test.package.gxhash]
codegen-backend = "llvm"
MANIFEST

# Resolve offline against the versions that the workspace already locked.
if [[ ! -f "$scratch_crate/Cargo.lock" ]]; then
  cp "$repository_root/Cargo.lock" "$scratch_crate/Cargo.lock"
fi

# The emitter may already have written the file in place.
if [[ ! "$emitted_fixture" -ef "$scratch_crate/src/lib.rs" ]]; then
  cp "$emitted_fixture" "$scratch_crate/src/lib.rs"
fi

CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$repository_root/target}" CARGO_INCREMENTAL=0 \
  cargo test --offline --manifest-path "$scratch_crate/Cargo.toml" -- --test-threads=1
