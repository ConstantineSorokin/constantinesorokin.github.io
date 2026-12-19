/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.PaperInterface
import Deterrence.NetworkExtras
import Deterrence.Recruitment
import Deterrence.CostSharing
import Deterrence.Connected
import Deterrence.Technologies
import Deterrence.ExamplesV28

/-!
# Proof Interface — Certified Endpoints (`v28`)

Connects every specification in `Deterrence.PaperInterface` to its verified Lean 4 proof in the
modular proof layer (`NetworkExtras`, `Recruitment`, `CostSharing`, `Connected`, `Technologies`,
and `ExamplesV28`), together with a joint non-vacuity witness (`assumptions_nonempty`).
-/

namespace Deterrence

open Set

/-! ## 1. Network Technology, Walks, and Gains (`main.tex` §1, Proofs; `App. A.1`) -/

/-- Certified linear-quadratic equilibrium uniqueness, Nash earnings, and monotonicity. -/
theorem certified_propLQEquilibrium : propLQEquilibriumSpec :=
  fun V _ ↦ @prop_lq_equilibrium_v28 V _

/-- Certified Proposition A.1: walks, gains, Shapley shares, potential, and strict slack. -/
theorem certified_propWalksAndGains : propWalksAndGainsSpec :=
  fun V _ ↦ @prop_walks_and_gains_v28 V _

/-! ## 2. Star Example, Table 1, and Linked Pair (`main.tex` §§1–2; `App. A.2, B.2`) -/

/-- Certified Example 1, Figure 1, Table 1, and Appendix A.2 full-team optimality. -/
theorem certified_exStarAndTable1 : exStarAndTable1Spec :=
  ex_star_and_table1

/-- Certified Section 2 / Appendix B.2 linked-pair ex-post bound ($R(M) \le 15$). -/
theorem certified_propPairExPostBound : propPairExPostBoundSpec :=
  prop_pair_expost_bound

/-! ## 3. Solution Concepts, Sealed Reports, and Invitations (`main.tex` §3; `App. B.1–B.2`) -/

/-- Certified Appendix B.1 solution-concept hierarchy (OSP $\implies$ weak $\implies$ ex post). -/
theorem certified_propOSPImpliesWeakAndExPost : propOSPImpliesWeakAndExPostSpec :=
  prop_osp_implies_weak_and_expost

/-- Certified Section 3 / Appendix B.2 sealed-reports vs. invitations contrast. -/
theorem certified_propSealedReports : propSealedReportsSpec :=
  prop_sealed_reports

/-- Certified Section 3 reliable OSP implementation of population-monotonic division rules. -/
theorem certified_propPopMonotonicInvitations : propPopMonotonicInvitationsSpec :=
  prop_pop_monotonic_invitations

/-! ## 4. Lemma 1, Lemma A.2, and Theorem 1 (`main.tex` §4, Proofs; `App. A.2`) -/

/-- Certified **Lemma 1** (`\ref{lem:first}`, First disagreement). -/
theorem certified_lemmaFirstDisagreement : lemmaFirstDisagreementSpec :=
  lemma_first_disagreement

/-- Certified **Lemma A.2** (`\ref{lem:everyone}`, Viable full-team contract forces recruitment). -/
theorem certified_lemmaFullTeamRecruitment : lemmaFullTeamRecruitmentSpec :=
  lemma_full_team_recruitment

/-- Certified **Theorem 1** (`\ref{thm:main}`, Optimal recruitment). -/
theorem certified_thmOptimalRecruitment : thmOptimalRecruitmentSpec :=
  thm_optimal_recruitment

/-! ## 5. Essential Divisions, Connected Teams & Examples (`main.tex` §5; `App. A.4, B.3`) -/

/-- Certified Section 5 characterization of reliable rule implementation via essentiality. -/
theorem certified_propReliableRuleImplChar : propReliableRuleImplCharSpec :=
  prop_reliable_rule_impl_char

/-- Certified **Theorem 2** (`\ref{thm:essential}`, Essential divisions). -/
theorem certified_thmEssentialDivisions : thmEssentialDivisionsSpec :=
  thm_essential_divisions

/-- Certified **Corollary 1** (`\ref{cor:connected}`, Connected teams). -/
theorem certified_corConnectedTeams : corConnectedTeamsSpec :=
  cor_connected_teams

/-- Certified Appendix B.3 multi-division procedures (reliable, unreliable, two essential). -/
theorem certified_propSeveralDivisions : propSeveralDivisionsSpec :=
  prop_several_divisions

/-! ## 6. Beyond Networks, Boundaries & Cost Sharing (`main.tex` §6; `App. C–D`) -/

/-- Certified **Theorem C.1** (`\ref{thm:pm}`, Population monotonic Shapley value). -/
theorem certified_thmPopMonotonicOpt : thmPopMonotonicOptSpec :=
  thm_pop_monotonic_opt

/-- Certified **Propositions C.2 & C.3** (`\ref{prop:sincere}` & `\ref{prop:orders}`). -/
theorem certified_propSincereAndOrders : propSincereAndOrdersSpec :=
  prop_sincere_and_orders

/-- Certified Appendix C.4 non-population-monotonic `1-4-5` boundary ($R(M) = 5 > 14/3$). -/
theorem certified_propNonPMBoundary : propNonPMBoundarySpec :=
  prop_non_pm_boundary

/-- Certified Appendix C.5 coordinating recursion, strict-last-choice ex-post impossibility, and
the star `(79, 12, 11)` vs. `(79, 13, 10)` boundary. -/
theorem certified_propCoordinatingAndStrictLastChoice :
    propCoordinatingAndStrictLastChoiceSpec :=
  ⟨fun V _ v ↦ @coordinating_dp_v28 V _ v,
    fun V _ v ↦ @strict_last_choice_impossible_expost V _ v,
    star_transfer_boundary.1, star_transfer_boundary.2⟩

/-- Appendix D. Cost shares, the maximum over exit orders, and the potential identity. -/
theorem certified_propCostSharingEquiv : propCostSharingEquivSpec :=
  fun V _ ↦ @prop_cost_sharing_equiv V _

/-! ## 7. Joint Non-Vacuity Witness -/

/-- On the three-member star with $\eta = 1/2$, fair invitations in the order $h,a,b$ are
OSP, reliable and optimal. Proceeds are in the original units of the network model, before
the sixfold rescaling in Example 1. -/
theorem assumptions_nonempty :
    let η : ℝ := 1 / 2
    let v := lqProceeds starNetwork η
    0 < η ∧ η * spectralRadius starNetwork < 1 ∧
    IsShapleyPopMonotonic v ∧ HasPositiveShapleyShares v ∧
    ∃ (b : DivisionRule v) (M : Procedure.{0, 0} StarMember v),
      IsFairDivisionRule v b ∧ IsInvitationsProcedure b univ [.h, .a, .b] M ∧
      IsOSPProcedure M ∧ IsReliable M ∧ IsLeast (stoppingCosts M) (potential v univ) := by
  obtain ⟨hη, hρ, _⟩ := certified_exStarAndTable1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbud, -⟩ :=
    certified_propWalksAndGains StarMember starNetwork (1 / 2) hη hρ
  obtain ⟨b, hbFair, hOrd⟩ :=
    (certified_thmOptimalRecruitment StarMember starNetwork (1 / 2) hη hρ).2
  have hlist : IsOrderOf (univ : Set StarMember) [.h, .a, .b] := by
    refine ⟨by decide, fun i ↦ ?_⟩
    cases i <;> simp
  obtain ⟨M, hInv, hOSP, hRel, hLeast, _⟩ := hOrd [.h, .a, .b] hlist
  exact ⟨hη, hρ, fun T A hTA i hi ↦ ((hbud T A hTA).1 i hi).2,
    fun A i hi ↦ ((hbud A A Subset.rfl).1 i hi).1, b, M, hbFair, hInv, hOSP, hRel, hLeast⟩

end Deterrence
