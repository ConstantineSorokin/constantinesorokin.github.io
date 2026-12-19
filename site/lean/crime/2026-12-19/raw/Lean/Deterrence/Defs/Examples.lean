/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs
import Deterrence.Defs.Recruitment

/-!
# Running Examples and Boundary Primitives (`v28/main.tex` and `v28/online_appendix.tex`)

Model primitives for the running examples in *Strategic Fairness in Criminal Networks* (`v28`):
- **Example 1 & Table 1 (`main.tex` §§1–2; App. A.2, C.5):** the three-member star network with
  $\eta = 1/2$ (monetary amounts $\times 6$), including custom full-team divisions such as
  $(79, 12, 11)$ and $(79, 13, 10)$.
- **Linked pair (`main.tex` §§2–3; App. B.2):** two members earning $3$ alone and $24$ together.
- **Non-population-monotonic technology (`online_appendix.tex` App. C.4):** three symmetric members
  with proceeds $1, 4, 5$.
- **Missing-link network (`online_appendix.tex` App. B.3):** star with the $\{h, b\}$ link removed.
-/

namespace Deterrence

open Set

/-! ## 1. Three-Member Star (`Example 1`, `Figure 1`, `Table 1`, `App. A.2 & C.5`) -/

/-- Members of the three-node star: hub `h` and associates `a`, `b` (`main.tex`, Example 1). -/
inductive StarMember : Type
  | h
  | a
  | b
  deriving DecidableEq

instance : Fintype StarMember :=
  ⟨{.h, .a, .b}, fun x ↦ by cases x <;> simp⟩

/-- Unit-weight star network linking hub `h` to `a` and `b` (`main.tex`, Example 1). -/
def starNetwork : Network StarMember where
  g
    | .h, .a | .a, .h | .h, .b | .b, .h => 1
    | _, _ => 0
  symm i j := by cases i <;> cases j <;> rfl
  nonneg i j := by cases i <;> cases j <;> norm_num
  diag_zero i := by cases i <;> rfl

/-- Star proceeds multiplied by $6$, matching the monetary normalization of `Example 1` and
`Table 1` (`main.tex`, lines 191–192). -/
noncomputable def starScaledProceeds : Set StarMember → ℝ :=
  fun S ↦ 6 * lqProceeds starNetwork (1 / 2) S

/-- Star Nash earnings multiplied by $6$ (`main.tex`, Example 1 and Table 1). -/
noncomputable def starScaledNashPay (S : Set StarMember) (i : StarMember) : ℝ :=
  6 * lqNashEarnings starNetwork (1 / 2) S i

/-- Payment table on the star modifying only the full team's division to `(pH, pA, pB)` while
keeping scaled Nash earnings on proper teams (`main.tex`, Table 1 & §3; `App. A.2 & C.5`). -/
noncomputable def starFullTeamPay (pH pA pB : ℝ) (S : Set StarMember) (i : StarMember) : ℝ :=
  open scoped Classical in
  if S = univ then
    match i with
    | .h => pH
    | .a => pA
    | .b => pB
  else starScaledNashPay S i

/-! ## 2. Linked Pair (`main.tex` §§2–3; `App. B.2`) -/

/-- Members of the isolated linked pair: hub `h` and associate `a` (`main.tex`, §2). -/
inductive PairMember : Type
  | h
  | a
  deriving DecidableEq

instance : Fintype PairMember :=
  ⟨{.h, .a}, fun x ↦ by cases x <;> simp⟩

/-- Proceeds of the isolated linked pair: $0$ empty, $3$ alone, $24$ together (`main.tex`, §2). -/
noncomputable def pairProceeds (S : Set PairMember) : ℝ :=
  open scoped Classical in
  if S = ∅ then 0 else if S = univ then 24 else 3

/-! ## 3. Non-Population-Monotonic `1-4-5` Technology (`online_appendix.tex`, App. C.4) -/

/-- Symmetric three-member technology producing $1$ alone, $4$ for a pair, and $5$ for all three
(`online_appendix.tex`, Appendix C.4, line 618). -/
noncomputable def nonPMProceeds (S : Set StarMember) : ℝ :=
  match S.ncard with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | _ => 5

/-! ## 4. Missing-Link Network (`online_appendix.tex`, App. B.3) -/

/-- Three-member star with the $\{h, b\}$ link deleted (`online_appendix.tex`, App. B.3, line 445).
Only $\{h, a\}$ is linked with unit weight; $\eta = 1/2$ and monetary amounts $\times 6$. -/
def missingLinkNetwork : Network StarMember where
  g
    | .h, .a | .a, .h => 1
    | _, _ => 0
  symm i j := by cases i <;> cases j <;> rfl
  nonneg i j := by cases i <;> cases j <;> norm_num
  diag_zero i := by cases i <;> rfl

/-- Scaled proceeds ($\times 6$) on the missing-link network (`online_appendix.tex`, App. B.3):
$3$ alone, $24$ for $\{h, a\}$, $6$ for pairs with $b$, $27$ for all three. -/
noncomputable def missingLinkProceeds : Set StarMember → ℝ :=
  fun S ↦ 6 * lqProceeds missingLinkNetwork (1 / 2) S

end Deterrence
