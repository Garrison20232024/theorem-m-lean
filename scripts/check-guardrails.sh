#!/usr/bin/env bash
# Guardrails: the public proof must contain no escape hatches.
# Fails the build if any sorry/admit/noncompiled placeholder is found.
set -euo pipefail

echo "::group::Guardrails: scanning for sorry/admit"

# Only the project's own source files are scanned. The .lake directory holds
# third-party dependencies (git-ignored) and is explicitly excluded.
if grep -RInE '\b(sorry|admit)\b' --include='*.lean' --exclude-dir=.lake .; then
  echo "::error::Found a sorry/admit escape hatch. The proof must be fully closed."
  exit 1
fi

echo "No sorry/admit found."
echo "::endgroup::"
