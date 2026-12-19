#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# The same checks CI runs: release scan, Lean build (the proofs), then the tests (rc and PASS count).
set -e
cd "$(dirname "$0")/.."
python3 ci/scan.py . ${SEED_TERMS_FILE:+--terms "$SEED_TERMS_FILE"}   # term list: private, outside the repository
(cd lean && lake build)
python3 run_tests.py
