Informational Effects in Conflict Escalation
Lean source release: 2026-12-05
Paper: https://arxiv.org/abs/2609.12210

Pinned Lean toolchain: leanprover/lean4:v4.33.1

REPRODUCTION
Install the Lean elan toolchain manager and make elan/lake available on PATH.
Extract source.zip and open a terminal in its top-level directory.
The following commands use Lean/lean-toolchain and the dependency revisions
recorded in Lean/lake-manifest.json; dependency downloads need network access.

    cd Lean
    lake exe cache get
    lake build

Keep the supplied toolchain and manifest when reproducing this release.
The archive contains project sources, not .lake dependencies or build caches.

VALIDATION AND SCOPE
See Lean/VALIDATION_REPORT.md for the scope and recorded validation.
See Lean/RELEASE_VALIDATION.txt for the supplied release validation record.
Exporting this archive does not run Lean or establish a new validation result.
Any supplied validation record describes the checks recorded by its authors.
The source/browser checksums establish file identity, not proof correctness.
