# Attribution & Third-Party License Notice (`Escalation` Lean Package)

This Lean 4 formalization package (`current version/Lean/`, root module `Escalation`) is released
under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)) and incorporates adapted open-source
modules from the following Apache-2.0 repositories:

---

## 1. `matheconlib/matheconlib` (`Escalation/MathEcon/`)

- **Repository:** [`https://github.com/matheconlib/matheconlib`](https://github.com/matheconlib/matheconlib)
- **Pinned upstream commit:** `3b1ed649219d36f3d2a4a0806195240cce0b87b1`
- **License:** Apache License, Version 2.0 (`http://www.apache.org/licenses/LICENSE-2.0`)
- **Upstream authors & copyright holders (retained per file header):**
  - **Bo Cowgill** — `SingleParameter/{Basic,IC,EnvelopeIC,Payment}.lean`,
    `ValueDistribution/{Basic,Demand,Density,TailIntegral,VirtualValue,SingleParameter,ExpectedPayment}.lean`,
    `GameTheory/Equilibrium/Problem.lean`, `GameTheory/Strategic/Bayesian/Measurable/Beliefs.lean`
  - **Jujian Zhang** — `ForMathlib/AbsolutelyContinuous.lean`, `Statistics/OrderStatistics.lean`
  - **Ruiz Chen** — `ForMathlib/StochasticOrder.lean`
  - **Daniel Lyng** — `GameTheory/Equilibrium/Problem.lean`, `GameTheory/Strategic/Basic.lean`,
    `GameTheory/Strategic/Bayesian/Game.lean`,
    `GameTheory/Strategic/Bayesian/Measurable/{Game,PureBNE,Beliefs,Interim}.lean`
  - **Ben Eltschig** — `GameTheory/Strategic/Basic.lean`
- **Summary of local modifications (2026-11-28):**
  - Backported from Lean `v4.35.0` to Lean `v4.33.1` (`Mathlib` `v4.33.1`) to preserve the
    precompiled Mathlib cache without conflicting Lake git dependencies;
  - Removed Lean 4.35 module-system keywords (`module`, `public import`, `@[expose] public`);
  - Replaced `Mathlib.Basic.Real.Basic` with `Mathlib.Data.Real.Basic` and replaced broad
    `import Mathlib` in `StochasticOrder.lean` and `OrderStatistics.lean` with targeted `Mathlib.*`
    imports;
  - Relocated the `MathEconLib` namespace to `Escalation.MathEcon` and normalized `fun x ↦ ...`
    lambda syntax.

---

## 2. `nikhgarg/AppliedModelingLib` (`Escalation/ExtendedExpectation.lean` & `.agents/skills/econcs-lean/`)

- **Repository:** [`https://github.com/nikhgarg/AppliedModelingLib`](https://github.com/nikhgarg/AppliedModelingLib)
  (associated with Nikhil Garg, *EconCSLib: AI-Assisted Lean Formalization for Economics &
  Computation research*, arXiv:2606.13306)
- **License:** Apache License, Version 2.0 (`http://www.apache.org/licenses/LICENSE-2.0`)
- **Upstream path adapted:** `AppliedModelingLib/Foundations/Probability/ExtendedExpectation.lean`
- **Summary of local modifications:**
  - Adapted `upperExpectation` in `EReal` and added one-dimensional `ConvexOrder` (`μ ≤_cx ν`) in
    `Escalation/ExtendedExpectation.lean` for Lean `v4.33.1`.
