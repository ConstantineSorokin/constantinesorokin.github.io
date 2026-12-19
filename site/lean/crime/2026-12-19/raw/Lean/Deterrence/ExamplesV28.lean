/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.CostSharing
import Deterrence.Defs.Examples
import Deterrence.NetworkExtras
import Deterrence.Recruitment

/-!
# Concrete Examples and Boundary Constructions (`v28`)

Certifies all concrete examples and boundary constructions in
*Strategic Fairness in Criminal Networks*
(`current version/main.tex` §§1–3, §5 and `current version/online_appendix.tex` Apps. A.2, B.2,
B.3, and C.5):
1. `ex_star_and_table1`: three-member star efforts, Nash earnings, proceeds, Shapley shares,
   potential, Table 1 deterrence costs (`42, 45, 40, 46`), and Appendix A.2 strict suboptimality
   of every other full-team division;
2. `prop_sealed_reports`: linked-pair sealed-report procedure matching sequential invitations
   (`R(M) = 15`), weakly dominant with voluntary participation yet failing obvious dominance at
   hub loss `6` (`main.tex` §3; `App. B.2`);
3. `prop_several_divisions`: Appendix B.3 multi-division examples on `missingLinkProceeds`
   (reliable optimal `18` with `(21, 3)` inessential and `(12, 12)` essential; unreliable `17`
   vs. `19` with `(13, 11)` and `(11, 13)`) and on `starScaledProceeds` (unreliable optimal `46`
   with two essential divisions `(12, 12)` and `(13, 11)` of `{h, a}`);
4. `star_transfer_boundary`: Appendix C.5(c) star transfer boundary — `(79, 12, 11)` reliably
   implemented by OSP invitations at cost `26` vs. `(79, 13, 10)` impossible even in ex post
   equilibrium.
-/

namespace Deterrence

open Set

/-! ## 1. Finite-Set and Summation Helpers on `StarMember` and `PairMember` -/

private lemma forall_star {P : StarMember → Prop} :
    (∀ x : StarMember, P x) ↔ P .h ∧ P .a ∧ P .b :=
  ⟨fun h ↦ ⟨h .h, h .a, h .b⟩, fun ⟨hh, ha, hb⟩ x ↦ by cases x <;> assumption⟩

private lemma exists_star {P : StarMember → Prop} :
    (∃ x : StarMember, P x) ↔ P .h ∨ P .a ∨ P .b :=
  ⟨fun ⟨x, hx⟩ ↦ by cases x <;> simp [hx],
    fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩

private lemma star_set_cases (S : Set StarMember) :
    S = ∅ ∨ S = {.h} ∨ S = {.a} ∨ S = {.b} ∨
      S = {.h, .a} ∨ S = {.h, .b} ∨ S = {.a, .b} ∨ S = univ := by
  by_cases hh : StarMember.h ∈ S <;>
    by_cases ha : StarMember.a ∈ S <;>
    by_cases hb : StarMember.b ∈ S
  · right; right; right; right; right; right; right; ext x; cases x <;> simp [hh, ha, hb]
  · right; right; right; right; left; ext x; cases x <;> simp [hh, ha, hb]
  · right; right; right; right; right; left; ext x; cases x <;> simp [hh, ha, hb]
  · right; left; ext x; cases x <;> simp [hh, ha, hb]
  · right; right; right; right; right; right; left; ext x; cases x <;> simp [hh, ha, hb]
  · right; right; left; ext x; cases x <;> simp [hh, ha, hb]
  · right; right; right; left; ext x; cases x <;> simp [hh, ha, hb]
  · left; ext x; cases x <;> simp [hh, ha, hb]

private lemma star_nonempty_cases {S : Set StarMember} (hS : S.Nonempty) :
    S = {.h} ∨ S = {.a} ∨ S = {.b} ∨
      S = {.h, .a} ∨ S = {.h, .b} ∨ S = {.a, .b} ∨ S = univ := by
  rcases star_set_cases S with rfl | h
  · exact absurd hS Set.not_nonempty_empty
  · exact h

private lemma star_proper_ne_univ {S : Set StarMember} (h : ∃ i : StarMember, i ∉ S) :
    S ≠ univ := by
  rintro rfl
  obtain ⟨i, hi⟩ := h
  exact hi (mem_univ i)

private lemma finsum_star (f : StarMember → ℝ) :
    (∑ᶠ i : StarMember, f i) = f .h + f .a + f .b := by
  have huniv : (univ : Set StarMember) = {.h, .a, .b} := by
    ext x; cases x <;> simp
  rw [← finsum_mem_univ, huniv,
    finsum_mem_insert _ (by simp) (Set.toFinite _),
    finsum_mem_insert _ (by simp) (Set.toFinite _),
    finsum_mem_singleton, ← add_assoc]

private lemma finsum_univ_star (f : StarMember → ℝ) :
    (∑ᶠ i ∈ (univ : Set StarMember), f i) = f .h + f .a + f .b := by
  rw [finsum_mem_univ, finsum_star]

private lemma finsum_pair_star {x y : StarMember} (hxy : x ≠ y) (f : StarMember → ℝ) :
    (∑ᶠ i ∈ ({x, y} : Set StarMember), f i) = f x + f y := by
  rw [finsum_mem_insert _ (by simp [hxy]) (Set.toFinite _), finsum_mem_singleton]

private lemma ncard_univ_star : (univ : Set StarMember).ncard = 3 := by
  have huniv : (univ : Set StarMember) = {.h, .a, .b} := by
    ext x; cases x <;> simp
  rw [huniv, ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp), ncard_singleton]

private lemma ncard_pair_star {x y : StarMember} (hxy : x ≠ y) :
    ({x, y} : Set StarMember).ncard = 2 := by
  rw [ncard_insert_of_notMem (by simp [hxy]), ncard_singleton]

private lemma potential_pair_star {x y : StarMember} (hxy : x ≠ y) (v : Set StarMember → ℝ) :
    potential v {x, y} = (v {x} + v {y} + v {x, y}) / 2 := by
  unfold potential
  have hset : {S : Set StarMember | S.Nonempty ∧ S ⊆ {x, y}} = {{x}, {y}, {x, y}} := by
    ext S
    rcases star_set_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x <;> cases y <;>
      simp_all [Set.Nonempty, Set.subset_def, Set.ext_iff, forall_star, exists_star]
  have hne1 : ({x} : Set StarMember) ∉ ({{y}, {x, y}} : Set (Set StarMember)) := by
    cases x <;> cases y <;> simp_all [Set.ext_iff, forall_star]
  have hne2 : ({y} : Set StarMember) ∉ ({{x, y}} : Set (Set StarMember)) := by
    cases x <;> cases y <;> simp_all [Set.ext_iff, forall_star]
  rw [hset, finsum_mem_insert _ hne1 (Set.toFinite _),
    finsum_mem_insert _ hne2 (Set.toFinite _), finsum_mem_singleton,
    ncard_pair_star hxy, ncard_singleton, ncard_singleton]
  norm_num [Nat.factorial]
  ring

private lemma potential_univ_star (v : Set StarMember → ℝ) :
    potential v univ =
      (v {.h} + v {.a} + v {.b}) / 3 + (v {.h, .a} + v {.h, .b} + v {.a, .b}) / 6 + v univ / 3 := by
  unfold potential
  have hset : {S : Set StarMember | S.Nonempty ∧ S ⊆ univ} =
      {{.h}, {.a}, {.b}, {.h, .a}, {.h, .b}, {.a, .b}, univ} := by
    ext S
    rcases star_set_cases S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Set.Nonempty, Set.ext_iff, forall_star, exists_star]
  rw [hset,
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_insert _ (by simp [Set.ext_iff, forall_star]) (Set.toFinite _),
    finsum_mem_singleton,
    ncard_univ_star, ncard_singleton, ncard_singleton, ncard_singleton,
    ncard_pair_star (by decide), ncard_pair_star (by decide), ncard_pair_star (by decide)]
  norm_num [Nat.factorial]
  ring

private lemma pair_set_cases (S : Set PairMember) :
    S = ∅ ∨ S = {.h} ∨ S = {.a} ∨ S = univ := by
  by_cases hh : PairMember.h ∈ S <;> by_cases ha : PairMember.a ∈ S
  · right; right; right; ext x; cases x <;> simp [hh, ha]
  · right; left; ext x; cases x <;> simp [hh, ha]
  · right; right; left; ext x; cases x <;> simp [hh, ha]
  · left; ext x; cases x <;> simp [hh, ha]

private lemma pair_nonempty_cases {S : Set PairMember} (hS : S.Nonempty) :
    S = {.h} ∨ S = {.a} ∨ S = univ := by
  rcases pair_set_cases S with rfl | h
  · exact absurd hS Set.not_nonempty_empty
  · exact h

private lemma finsum_pair_mem (f : PairMember → ℝ) :
    (∑ᶠ i : PairMember, f i) = f .h + f .a := by
  have huniv : (univ : Set PairMember) = {.h, .a} := by
    ext x; cases x <;> simp
  rw [← finsum_mem_univ, huniv,
    finsum_mem_insert _ (by simp) (Set.toFinite _), finsum_mem_singleton]

private lemma ncard_univ_pair : (univ : Set PairMember).ncard = 2 := by
  have huniv : (univ : Set PairMember) = {.h, .a} := by
    ext x; cases x <;> simp
  rw [huniv, ncard_insert_of_notMem (by simp), ncard_singleton]

/-! ## 2. Three-Member Star, Table 1, and Appendix A.2 (`ex_star_and_table1`) -/

private lemma starNetwork_spectralRadius_le : spectralRadius starNetwork ≤ 3 / 2 := by
  unfold spectralRadius
  refine csSup_le ?_ ?_
  · refine ⟨0, fun | .h => 1 | .a => 0 | .b => 0, ?_, ?_⟩
    · rw [finsum_star]; norm_num
    · simp only [finsum_star, starNetwork]; norm_num
  · rintro r ⟨x, hx, rfl⟩
    rw [finsum_star] at hx
    simp only [finsum_star, starNetwork]
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (3 * x .h - 2 * x .a - 2 * x .b),
        sq_nonneg (3 * x .h + 2 * x .a + 2 * x .b),
        sq_nonneg (x .a - x .b), sq_nonneg (x .a), sq_nonneg (x .b)]

private lemma starNetwork_half_spectralRadius_lt :
    (1 / 2 : ℝ) * spectralRadius starNetwork < 1 := by
  linarith [starNetwork_spectralRadius_le]

@[simp] private lemma starNetwork_g_hh : starNetwork.g .h .h = 0 := rfl
@[simp] private lemma starNetwork_g_aa : starNetwork.g .a .a = 0 := rfl
@[simp] private lemma starNetwork_g_bb : starNetwork.g .b .b = 0 := rfl
@[simp] private lemma starNetwork_g_ha : starNetwork.g .h .a = 1 := rfl
@[simp] private lemma starNetwork_g_ah : starNetwork.g .a .h = 1 := rfl
@[simp] private lemma starNetwork_g_hb : starNetwork.g .h .b = 1 := rfl
@[simp] private lemma starNetwork_g_bh : starNetwork.g .b .h = 1 := rfl
@[simp] private lemma starNetwork_g_ab : starNetwork.g .a .b = 0 := rfl
@[simp] private lemma starNetwork_g_ba : starNetwork.g .b .a = 0 := rfl

private lemma star_effort_foc (S : Set StarMember) (i : StarMember) (hi : i ∈ S) :
    lqEffort starNetwork (1 / 2) S i -
      (1 / 2) * (∑ᶠ j ∈ S, starNetwork.g i j * lqEffort starNetwork (1 / 2) S j) = 1 :=
  (prop_lq_equilibrium starNetwork (1 / 2) (by norm_num)
    starNetwork_half_spectralRadius_lt S).2.2.1 i hi

private lemma star_effort_singleton (i : StarMember) :
    lqEffort starNetwork (1 / 2) {i} i = 1 := by
  have h := star_effort_foc {i} i (mem_singleton i)
  rw [finsum_mem_singleton, starNetwork.diag_zero] at h
  linarith

private lemma star_effort_ab :
    lqEffort starNetwork (1 / 2) {.a, .b} .a = 1 ∧
      lqEffort starNetwork (1 / 2) {.a, .b} .b = 1 := by
  have ha := star_effort_foc {.a, .b} .a (by simp)
  have hb := star_effort_foc {.a, .b} .b (by simp)
  rw [finsum_pair_star (by decide)] at ha hb
  simp only [starNetwork_g_aa, starNetwork_g_ab, starNetwork_g_ba, starNetwork_g_bb] at ha hb
  constructor <;> linarith

private lemma star_effort_ha :
    lqEffort starNetwork (1 / 2) {.h, .a} .h = 2 ∧
      lqEffort starNetwork (1 / 2) {.h, .a} .a = 2 := by
  have hh := star_effort_foc {.h, .a} .h (by simp)
  have ha := star_effort_foc {.h, .a} .a (by simp)
  rw [finsum_pair_star (by decide)] at hh ha
  simp only [starNetwork_g_hh, starNetwork_g_ha, starNetwork_g_ah, starNetwork_g_aa] at hh ha
  constructor <;> linarith

private lemma star_effort_hb :
    lqEffort starNetwork (1 / 2) {.h, .b} .h = 2 ∧
      lqEffort starNetwork (1 / 2) {.h, .b} .b = 2 := by
  have hh := star_effort_foc {.h, .b} .h (by simp)
  have hb := star_effort_foc {.h, .b} .b (by simp)
  rw [finsum_pair_star (by decide)] at hh hb
  simp only [starNetwork_g_hh, starNetwork_g_hb, starNetwork_g_bh, starNetwork_g_bb] at hh hb
  constructor <;> linarith

private lemma star_effort_univ :
    lqEffort starNetwork (1 / 2) univ .h = 4 ∧
      lqEffort starNetwork (1 / 2) univ .a = 3 ∧
      lqEffort starNetwork (1 / 2) univ .b = 3 := by
  have hh := star_effort_foc univ .h (mem_univ _)
  have ha := star_effort_foc univ .a (mem_univ _)
  have hb := star_effort_foc univ .b (mem_univ _)
  rw [finsum_univ_star] at hh ha hb
  simp only [starNetwork_g_hh, starNetwork_g_ha, starNetwork_g_hb, starNetwork_g_ah,
    starNetwork_g_aa, starNetwork_g_ab, starNetwork_g_bh, starNetwork_g_ba,
    starNetwork_g_bb] at hh ha hb
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma star_nashPay_singleton (i : StarMember) :
    starScaledNashPay {i} i = 3 := by
  unfold starScaledNashPay lqNashEarnings
  rw [star_effort_singleton]; norm_num

private lemma star_nashPay_ab :
    starScaledNashPay {.a, .b} .a = 3 ∧ starScaledNashPay {.a, .b} .b = 3 := by
  unfold starScaledNashPay lqNashEarnings
  rw [star_effort_ab.1, star_effort_ab.2]; norm_num

private lemma star_nashPay_ha :
    starScaledNashPay {.h, .a} .h = 12 ∧ starScaledNashPay {.h, .a} .a = 12 := by
  unfold starScaledNashPay lqNashEarnings
  rw [star_effort_ha.1, star_effort_ha.2]; norm_num

private lemma star_nashPay_hb :
    starScaledNashPay {.h, .b} .h = 12 ∧ starScaledNashPay {.h, .b} .b = 12 := by
  unfold starScaledNashPay lqNashEarnings
  rw [star_effort_hb.1, star_effort_hb.2]; norm_num

private lemma star_nashPay_univ :
    starScaledNashPay univ .h = 48 ∧
      starScaledNashPay univ .a = 27 ∧
      starScaledNashPay univ .b = 27 := by
  unfold starScaledNashPay lqNashEarnings
  rw [star_effort_univ.1, star_effort_univ.2.1, star_effort_univ.2.2]; norm_num

private lemma star_proceeds_empty : starScaledProceeds ∅ = 0 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_mem_empty]; norm_num

private lemma star_proceeds_singleton (i : StarMember) : starScaledProceeds {i} = 3 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_mem_singleton, star_effort_singleton]; norm_num

private lemma star_proceeds_ab : starScaledProceeds {.a, .b} = 6 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_pair_star (by decide), star_effort_ab.1, star_effort_ab.2]; norm_num

private lemma star_proceeds_ha : starScaledProceeds {.h, .a} = 24 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_pair_star (by decide), star_effort_ha.1, star_effort_ha.2]; norm_num

private lemma star_proceeds_hb : starScaledProceeds {.h, .b} = 24 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_pair_star (by decide), star_effort_hb.1, star_effort_hb.2]; norm_num

private lemma star_proceeds_univ : starScaledProceeds univ = 102 := by
  unfold starScaledProceeds lqProceeds
  rw [finsum_univ_star, star_effort_univ.1, star_effort_univ.2.1, star_effort_univ.2.2]
  norm_num

private lemma star_potential_univ : potential starScaledProceeds univ = 46 := by
  rw [potential_univ_star, star_proceeds_singleton, star_proceeds_singleton,
    star_proceeds_singleton, star_proceeds_ha, star_proceeds_hb, star_proceeds_ab,
    star_proceeds_univ]
  norm_num

private lemma star_shapley_singleton (i : StarMember) :
    shapleyShare starScaledProceeds {i} i = 3 := by
  have h := shapleyShare_sum star_proceeds_empty {i}
  rw [finsum_mem_singleton, star_proceeds_singleton] at h
  exact h

private lemma star_shapley_pair {x y : StarMember} (hxy : x ≠ y)
    (v : Set StarMember → ℝ) (hv0 : v ∅ = 0) :
    shapleyShare v {x, y} x = (v {x} - v {y} + v {x, y}) / 2 := by
  have h := potential_identity v hv0 {x, y} x (by simp)
  have hdiff : ({x, y} : Set StarMember) \ {x} = {y} := by
    ext z; cases x <;> cases y <;> cases z <;> simp_all
  have hp1 : potential v {y} = v {y} := by
    have h1 := potential_identity v hv0 {y} y (mem_singleton y)
    have hs : ({y} : Set StarMember) \ {y} = ∅ := Set.sdiff_self
    have hsh : shapleyShare v {y} y = v {y} := by
      simpa [finsum_mem_singleton] using shapleyShare_sum hv0 {y}
    rw [hs, potential_empty, hsh] at h1
    linarith
  rw [hdiff, potential_pair_star hxy, hp1] at h
  linarith

private lemma star_shapley_ab :
    shapleyShare starScaledProceeds {.a, .b} .a = 3 ∧
      shapleyShare starScaledProceeds {.a, .b} .b = 3 := by
  have ha := star_shapley_pair (by decide : StarMember.a ≠ .b) _ star_proceeds_empty
  have hb := star_shapley_pair (by decide : StarMember.b ≠ .a) _ star_proceeds_empty
  have hcomm : ({StarMember.b, .a} : Set StarMember) = {.a, .b} := pair_comm StarMember.b .a
  rw [hcomm] at hb
  rw [star_proceeds_singleton, star_proceeds_singleton, star_proceeds_ab] at ha hb
  exact ⟨by linarith, by linarith⟩

private lemma star_shapley_ha :
    shapleyShare starScaledProceeds {.h, .a} .h = 12 ∧
      shapleyShare starScaledProceeds {.h, .a} .a = 12 := by
  have hh := star_shapley_pair (by decide : StarMember.h ≠ .a) _ star_proceeds_empty
  have ha := star_shapley_pair (by decide : StarMember.a ≠ .h) _ star_proceeds_empty
  have hcomm : ({StarMember.a, .h} : Set StarMember) = {.h, .a} := pair_comm StarMember.a .h
  rw [hcomm] at ha
  rw [star_proceeds_singleton, star_proceeds_singleton, star_proceeds_ha] at hh ha
  exact ⟨by linarith, by linarith⟩

private lemma star_shapley_hb :
    shapleyShare starScaledProceeds {.h, .b} .h = 12 ∧
      shapleyShare starScaledProceeds {.h, .b} .b = 12 := by
  have hh := star_shapley_pair (by decide : StarMember.h ≠ .b) _ star_proceeds_empty
  have hb := star_shapley_pair (by decide : StarMember.b ≠ .h) _ star_proceeds_empty
  have hcomm : ({StarMember.b, .h} : Set StarMember) = {.h, .b} := pair_comm StarMember.b .h
  rw [hcomm] at hb
  rw [star_proceeds_singleton, star_proceeds_singleton, star_proceeds_hb] at hh hb
  exact ⟨by linarith, by linarith⟩

private lemma star_shapley_univ :
    shapleyShare starScaledProceeds univ .h = 40 ∧
      shapleyShare starScaledProceeds univ .a = 31 ∧
      shapleyShare starScaledProceeds univ .b = 31 := by
  have hh := potential_identity starScaledProceeds star_proceeds_empty univ .h (mem_univ _)
  have ha := potential_identity starScaledProceeds star_proceeds_empty univ .a (mem_univ _)
  have hb := potential_identity starScaledProceeds star_proceeds_empty univ .b (mem_univ _)
  have hdiff_h : (univ : Set StarMember) \ {.h} = {.a, .b} := by ext x; cases x <;> simp
  have hdiff_a : (univ : Set StarMember) \ {.a} = {.h, .b} := by ext x; cases x <;> simp
  have hdiff_b : (univ : Set StarMember) \ {.b} = {.h, .a} := by ext x; cases x <;> simp
  rw [hdiff_h, star_potential_univ, potential_pair_star (by decide),
    star_proceeds_singleton, star_proceeds_singleton, star_proceeds_ab] at hh
  rw [hdiff_a, star_potential_univ, potential_pair_star (by decide),
    star_proceeds_singleton, star_proceeds_singleton, star_proceeds_hb] at ha
  rw [hdiff_b, star_potential_univ, potential_pair_star (by decide),
    star_proceeds_singleton, star_proceeds_singleton, star_proceeds_ha] at hb
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma starFullTeamPay_eval (pH pA pB : ℝ) :
    starFullTeamPay pH pA pB {.h} .h = 3 ∧
      starFullTeamPay pH pA pB {.a} .a = 3 ∧
      starFullTeamPay pH pA pB {.b} .b = 3 ∧
      starFullTeamPay pH pA pB {.a, .b} .a = 3 ∧
      starFullTeamPay pH pA pB {.a, .b} .b = 3 ∧
      starFullTeamPay pH pA pB {.h, .a} .h = 12 ∧
      starFullTeamPay pH pA pB {.h, .a} .a = 12 ∧
      starFullTeamPay pH pA pB {.h, .b} .h = 12 ∧
      starFullTeamPay pH pA pB {.h, .b} .b = 12 ∧
      starFullTeamPay pH pA pB univ .h = pH ∧
      starFullTeamPay pH pA pB univ .a = pA ∧
      starFullTeamPay pH pA pB univ .b = pB := by
  have h1 : ({StarMember.h} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.a, by simp⟩
  have h2 : ({StarMember.a} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.h, by simp⟩
  have h3 : ({StarMember.b} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.h, by simp⟩
  have h4 : ({StarMember.a, .b} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.h, by simp⟩
  have h5 : ({StarMember.h, .a} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.b, by simp⟩
  have h6 : ({StarMember.h, .b} : Set StarMember) ≠ univ := star_proper_ne_univ ⟨.a, by simp⟩
  simp [starFullTeamPay, h1, h2, h3, h4, h5, h6, star_nashPay_singleton,
    star_nashPay_ab.1, star_nashPay_ab.2, star_nashPay_ha.1, star_nashPay_ha.2,
    star_nashPay_hb.1, star_nashPay_hb.2]

private lemma starFullTeamNorm_resilience_le (pH pA pB : ℝ)
    (norm : DivisionNorm starScaledProceeds)
    (hpay : ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay pH pA pB S i) :
    resilience norm ≤ max pH 12 + 6 ∧
      resilience norm ≤ max pA 12 + 15 ∧
      resilience norm ≤ max pB 12 + 15 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval pH pA pB
  have hsucc : ∀ (eh ea eb : ℝ),
      0 ≤ eh → 0 ≤ ea → 0 ≤ eb →
      (3 ≤ eh ∧ 3 ≤ ea ∧ 3 ≤ eb) →
      (12 ≤ eh ∨ 12 ≤ ea) →
      (12 ≤ eh ∨ 12 ≤ eb) →
      (pH ≤ eh ∨ pA ≤ ea ∨ pB ≤ eb) →
      resilience norm ≤ eh + ea + eb := by
    intro eh ea eb h0h h0a h0b h3 hha hhb hu
    let e : StarMember → ℝ := fun | .h => eh | .a => ea | .b => eb
    have he : IsSuccessfulOn norm univ e := by
      refine ⟨fun i _ ↦ by cases i <;> assumption, fun S hS ↦ ?_⟩
      have hSne : S.Nonempty := norm.nonempty_of_mem S hS.1
      rcases star_nonempty_cases hSne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.h, by simp, by rw [hpay _ hS.1 .h (by simp), e1]; exact h3.1⟩
      · exact ⟨.a, by simp, by rw [hpay _ hS.1 .a (by simp), e2]; exact h3.2.1⟩
      · exact ⟨.b, by simp, by rw [hpay _ hS.1 .b (by simp), e3]; exact h3.2.2⟩
      · rcases hha with hh | ha
        · exact ⟨.h, by simp, by rw [hpay _ hS.1 .h (by simp), e6]; exact hh⟩
        · exact ⟨.a, by simp, by rw [hpay _ hS.1 .a (by simp), e7]; exact ha⟩
      · rcases hhb with hh | hb
        · exact ⟨.h, by simp, by rw [hpay _ hS.1 .h (by simp), e8]; exact hh⟩
        · exact ⟨.b, by simp, by rw [hpay _ hS.1 .b (by simp), e9]; exact hb⟩
      · exact ⟨.a, by simp, by rw [hpay _ hS.1 .a (by simp), e4]; exact h3.2.1⟩
      · rcases hu with hh | ha | hb
        · exact ⟨.h, mem_univ _, by rw [hpay _ hS.1 .h (mem_univ _), e10]; exact hh⟩
        · exact ⟨.a, mem_univ _, by rw [hpay _ hS.1 .a (mem_univ _), e11]; exact ha⟩
        · exact ⟨.b, mem_univ _, by rw [hpay _ hS.1 .b (mem_univ _), e12]; exact hb⟩
    have hle := deterrenceCost_le_of_successful norm univ he
    rw [finsum_univ_star] at hle
    exact hle
  refine ⟨?_, ?_, ?_⟩
  · have h := hsucc (max pH 12) 3 3 (by positivity) (by norm_num) (by norm_num)
      ⟨by linarith [le_max_right pH 12], by norm_num, by norm_num⟩
      (Or.inl (le_max_right pH 12)) (Or.inl (le_max_right pH 12))
      (Or.inl (le_max_left pH 12))
    linarith
  · have h := hsucc 12 (max pA 12) 3 (by norm_num) (by positivity) (by norm_num)
      ⟨by norm_num, by linarith [le_max_right pA 12], by norm_num⟩
      (Or.inl le_rfl) (Or.inl le_rfl) (Or.inr (Or.inl (le_max_left pA 12)))
    linarith
  · have h := hsucc 12 3 (max pB 12) (by norm_num) (by norm_num) (by positivity)
      ⟨by norm_num, by norm_num, by linarith [le_max_right pB 12]⟩
      (Or.inl le_rfl) (Or.inl le_rfl) (Or.inr (Or.inr (le_max_left pB 12)))
    linarith

private lemma starFullTeamNorm_resilience_ge (pH pA pB : ℝ)
    (norm : DivisionNorm starScaledProceeds)
    (hmenu : norm.menu = {S : Set StarMember | S.Nonempty})
    (hpay : ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay pH pA pB S i) :
    min (pH + 6) (min (pA + 15) (pB + 15)) ≤ resilience norm := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval pH pA pB
  obtain ⟨⟨e, he, hcost⟩, _⟩ := deterrenceCost_isLeast norm univ
  unfold resilience
  rw [hcost, finsum_univ_star]
  have hmem : ∀ S : Set StarMember, S.Nonempty → S ∈ permittedInPool norm univ :=
    fun S hS ↦ ⟨hmenu ▸ hS, subset_univ S⟩
  obtain ⟨ih, hih, hbh⟩ := he.2 {.h} (hmem {.h} (singleton_nonempty StarMember.h))
  rw [mem_singleton_iff] at hih; subst hih
  rw [hpay _ (hmem {.h} (singleton_nonempty StarMember.h)).1 .h (by simp), e1] at hbh
  obtain ⟨ia, hia, hba⟩ := he.2 {.a} (hmem {.a} (singleton_nonempty StarMember.a))
  rw [mem_singleton_iff] at hia; subst hia
  rw [hpay _ (hmem {.a} (singleton_nonempty StarMember.a)).1 .a (by simp), e2] at hba
  obtain ⟨ib, hib, hbb⟩ := he.2 {.b} (hmem {.b} (singleton_nonempty StarMember.b))
  rw [mem_singleton_iff] at hib; subst hib
  rw [hpay _ (hmem {.b} (singleton_nonempty StarMember.b)).1 .b (by simp), e3] at hbb
  obtain ⟨iha, hiha, hbha⟩ := he.2 {.h, .a} (hmem {.h, .a} ⟨StarMember.h, by simp⟩)
  obtain ⟨ihb, hihb, hbhb⟩ := he.2 {.h, .b} (hmem {.h, .b} ⟨StarMember.h, by simp⟩)
  obtain ⟨iu, _, hbu⟩ := he.2 univ (hmem univ ⟨StarMember.h, mem_univ _⟩)
  cases iu
  · rw [hpay _ (hmem univ ⟨StarMember.h, mem_univ _⟩).1 .h (mem_univ _), e10] at hbu
    exact le_trans (min_le_left _ _) (by linarith)
  · rw [hpay _ (hmem univ ⟨StarMember.h, mem_univ _⟩).1 .a (mem_univ _), e11] at hbu
    rcases hihb with rfl | rfl
    · rw [hpay _ (hmem {.h, .b} ⟨StarMember.h, by simp⟩).1 .h (by simp), e8] at hbhb
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
    · rw [hpay _ (hmem {.h, .b} ⟨StarMember.h, by simp⟩).1 .b (by simp), e9] at hbhb
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
  · rw [hpay _ (hmem univ ⟨StarMember.h, mem_univ _⟩).1 .b (mem_univ _), e12] at hbu
    rcases hiha with rfl | rfl
    · rw [hpay _ (hmem {.h, .a} ⟨StarMember.h, by simp⟩).1 .h (by simp), e6] at hbha
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))
    · rw [hpay _ (hmem {.h, .a} ⟨StarMember.h, by simp⟩).1 .a (by simp), e7] at hbha
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith))

private lemma starFullTeamNorm_resilience_eq (pH pA pB : ℝ)
    (hh : 12 ≤ pH) (ha : 12 ≤ pA) (hb : 12 ≤ pB)
    (norm : DivisionNorm starScaledProceeds)
    (hmenu : norm.menu = {S : Set StarMember | S.Nonempty})
    (hpay : ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay pH pA pB S i) :
    resilience norm = min (pH + 6) (min (pA + 15) (pB + 15)) := by
  obtain ⟨h1, h2, h3⟩ := starFullTeamNorm_resilience_le pH pA pB norm hpay
  rw [max_eq_left hh] at h1
  rw [max_eq_left ha] at h2
  rw [max_eq_left hb] at h3
  exact le_antisymm (le_min h1 (le_min h2 h3))
    (starFullTeamNorm_resilience_ge pH pA pB norm hmenu hpay)

/-- **Example 1, Figure 1, Table 1, and Appendix A.2** (`exStarAndTable1Spec`). -/
theorem ex_star_and_table1 :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) * spectralRadius starNetwork < 1 ∧
      lqEffort starNetwork (1 / 2) univ .h = 4 ∧
      lqEffort starNetwork (1 / 2) univ .a = 3 ∧
      lqEffort starNetwork (1 / 2) univ .b = 3 ∧
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.h}, lqEffort starNetwork (1 / 2) (univ \ {.h}) i) = 2 ∧
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.a}, lqEffort starNetwork (1 / 2) (univ \ {.a}) i) = 4 ∧
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.b}, lqEffort starNetwork (1 / 2) (univ \ {.b}) i) = 4 ∧
      starScaledNashPay univ .h = 48 ∧
      starScaledNashPay univ .a = 27 ∧
      starScaledNashPay univ .b = 27 ∧
      starScaledProceeds univ = 102 ∧
      (∀ i : StarMember, starScaledProceeds {i} = 3) ∧
      starScaledProceeds {.h, .a} = 24 ∧
      starScaledProceeds {.h, .b} = 24 ∧
      starScaledProceeds {.a, .b} = 6 ∧
      shapleyShare starScaledProceeds univ .h = 40 ∧
      shapleyShare starScaledProceeds univ .a = 31 ∧
      shapleyShare starScaledProceeds univ .b = 31 ∧
      potential starScaledProceeds univ = 46 ∧
      (∀ norm : DivisionNorm starScaledProceeds,
        norm.menu = {S : Set StarMember | S.Nonempty} →
        (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starScaledNashPay S i) →
        resilience norm = 42) ∧
      (∀ norm : DivisionNorm starScaledProceeds,
        norm.menu = {S : Set StarMember | S.Nonempty} →
        (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 42 30 30 S i) →
        resilience norm = 45) ∧
      (∀ norm : DivisionNorm starScaledProceeds,
        norm.menu = {S : Set StarMember | S.Nonempty} →
        (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 34 34 34 S i) →
        resilience norm = 40) ∧
      (∀ norm : DivisionNorm starScaledProceeds,
        norm.menu = {S : Set StarMember | S.Nonempty} →
        (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 40 31 31 S i) →
        resilience norm = 46) ∧
      (∀ (pH pA pB : ℝ) (norm : DivisionNorm starScaledProceeds),
        norm.menu = {S : Set StarMember | S.Nonempty} →
        (∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay pH pA pB S i) →
        (pH ≠ 40 ∨ pA ≠ 31 ∨ pB ≠ 31) →
        resilience norm < 46) := by
  have hdiff_h : (univ : Set StarMember) \ {.h} = {.a, .b} := by ext x; cases x <;> simp
  have hdiff_a : (univ : Set StarMember) \ {.a} = {.h, .b} := by ext x; cases x <;> simp
  have hdiff_b : (univ : Set StarMember) \ {.b} = {.h, .a} := by ext x; cases x <;> simp
  have hrem_h :
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.h},
        lqEffort starNetwork (1 / 2) (univ \ {.h}) i) = 2 := by
    rw [hdiff_h, finsum_pair_star (by decide), star_effort_ab.1, star_effort_ab.2]; norm_num
  have hrem_a :
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.a},
        lqEffort starNetwork (1 / 2) (univ \ {.a}) i) = 4 := by
    rw [hdiff_a, finsum_pair_star (by decide), star_effort_hb.1, star_effort_hb.2]; norm_num
  have hrem_b :
      (∑ᶠ i ∈ (univ : Set StarMember) \ {.b},
        lqEffort starNetwork (1 / 2) (univ \ {.b}) i) = 4 := by
    rw [hdiff_b, finsum_pair_star (by decide), star_effort_ha.1, star_effort_ha.2]; norm_num
  refine ⟨by norm_num, starNetwork_half_spectralRadius_lt,
    star_effort_univ.1, star_effort_univ.2.1, star_effort_univ.2.2,
    hrem_h, hrem_a, hrem_b,
    star_nashPay_univ.1, star_nashPay_univ.2.1, star_nashPay_univ.2.2,
    star_proceeds_univ, star_proceeds_singleton,
    star_proceeds_ha, star_proceeds_hb, star_proceeds_ab,
    star_shapley_univ.1, star_shapley_univ.2.1, star_shapley_univ.2.2,
    star_potential_univ, ?_, ?_, ?_, ?_, ?_⟩
  · intro norm hmenu hpay
    have hpay' : ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = starFullTeamPay 48 27 27 S i := by
      intro S hS i hi
      rw [hpay S hS i hi]
      by_cases hSu : S = univ
      · subst hSu
        cases i <;>
          simp [starFullTeamPay, star_nashPay_univ.1, star_nashPay_univ.2.1, star_nashPay_univ.2.2]
      · simp [starFullTeamPay, hSu]
    rw [starFullTeamNorm_resilience_eq 48 27 27 (by norm_num) (by norm_num) (by norm_num)
      norm hmenu hpay']
    norm_num
  · intro norm hmenu hpay
    rw [starFullTeamNorm_resilience_eq 42 30 30 (by norm_num) (by norm_num) (by norm_num)
      norm hmenu hpay]
    norm_num
  · intro norm hmenu hpay
    rw [starFullTeamNorm_resilience_eq 34 34 34 (by norm_num) (by norm_num) (by norm_num)
      norm hmenu hpay]
    norm_num
  · intro norm hmenu hpay
    rw [starFullTeamNorm_resilience_eq 40 31 31 (by norm_num) (by norm_num) (by norm_num)
      norm hmenu hpay]
    norm_num
  · intro pH pA pB norm hmenu hpay hne
    have hsum := norm.pay_sum univ (hmenu ▸ ⟨.h, mem_univ _⟩)
    rw [finsum_univ_star,
      hpay univ (hmenu ▸ ⟨.h, mem_univ _⟩) .h (mem_univ _),
      hpay univ (hmenu ▸ ⟨.h, mem_univ _⟩) .a (mem_univ _),
      hpay univ (hmenu ▸ ⟨.h, mem_univ _⟩) .b (mem_univ _),
      (starFullTeamPay_eval pH pA pB).2.2.2.2.2.2.2.2.2.1,
      (starFullTeamPay_eval pH pA pB).2.2.2.2.2.2.2.2.2.2.1,
      (starFullTeamPay_eval pH pA pB).2.2.2.2.2.2.2.2.2.2.2,
      star_proceeds_univ] at hsum
    obtain ⟨h1, h2, h3⟩ := starFullTeamNorm_resilience_le pH pA pB norm hpay
    have hlt : pH < 40 ∨ pA < 31 ∨ pB < 31 := by
      by_contra hall
      push Not at hall
      rcases hne with hne | hne | hne <;> apply hne <;> linarith
    rcases hlt with hh | ha | hb
    · have : max pH 12 < 40 := max_lt hh (by norm_num)
      linarith
    · have : max pA 12 < 31 := max_lt ha (by norm_num)
      linarith
    · have : max pB 12 < 31 := max_lt hb (by norm_num)
      linarith

/-! ## 3. Sealed Reports vs. Invitations on the Linked Pair (`prop_sealed_reports`) -/

private lemma pairProceeds_empty : pairProceeds ∅ = 0 := by
  simp [pairProceeds]

private lemma pairProceeds_singleton (x : PairMember) : pairProceeds {x} = 3 := by
  have hne_empty : ({x} : Set PairMember) ≠ ∅ := singleton_ne_empty x
  have hne_univ : ({x} : Set PairMember) ≠ univ := by
    intro hEq
    cases x with
    | h =>
      have : PairMember.a ∈ ({PairMember.h} : Set PairMember) := hEq ▸ mem_univ PairMember.a
      simp at this
    | a =>
      have : PairMember.h ∈ ({PairMember.a} : Set PairMember) := hEq ▸ mem_univ PairMember.h
      simp at this
  simp [pairProceeds, hne_empty, hne_univ]

private lemma pairProceeds_univ : pairProceeds (univ : Set PairMember) = 24 := by
  have hne : (univ : Set PairMember) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨PairMember.h, mem_univ _⟩
  simp [pairProceeds, hne]

private lemma pair_potential_univ : potential pairProceeds univ = 15 := by
  unfold potential
  have hne_eu : (∅ : Set PairMember) ≠ univ := fun h ↦
    notMem_empty PairMember.h (h ▸ mem_univ PairMember.h)
  have hne_ha : ({PairMember.h} : Set PairMember) ≠ {.a} := fun h ↦ by
    have : PairMember.h ∈ ({PairMember.a} : Set PairMember) := h ▸ mem_singleton PairMember.h
    simp at this
  have hne_hu : ({PairMember.h} : Set PairMember) ≠ univ := fun h ↦ by
    have : PairMember.a ∈ ({PairMember.h} : Set PairMember) := h ▸ mem_univ PairMember.a
    simp at this
  have hne_au : ({PairMember.a} : Set PairMember) ≠ univ := fun h ↦ by
    have : PairMember.h ∈ ({PairMember.a} : Set PairMember) := h ▸ mem_univ PairMember.h
    simp at this
  have hset : {S : Set PairMember | S.Nonempty ∧ S ⊆ univ} = {{.h}, {.a}, univ} := by
    ext S
    rcases pair_set_cases S with rfl | rfl | rfl | rfl
    · simp [hne_eu]
    · simp
    · simp
    · simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, or_true, iff_true]
      exact ⟨⟨.h, mem_univ _⟩, Subset.rfl⟩
  have hne1 : ({PairMember.h} : Set PairMember) ∉ ({{.a}, univ} : Set (Set PairMember)) := by
    simp [hne_ha, hne_hu]
  have hne2 : ({PairMember.a} : Set PairMember) ∉ ({univ} : Set (Set PairMember)) := by
    simp [hne_au]
  rw [hset, finsum_mem_insert _ hne1 (Set.toFinite _),
    finsum_mem_insert _ hne2 (Set.toFinite _), finsum_mem_singleton,
    ncard_univ_pair, ncard_singleton, ncard_singleton,
    pairProceeds_singleton, pairProceeds_singleton, pairProceeds_univ]
  norm_num [Nat.factorial]

private lemma pair_shapley_singleton (x : PairMember) :
    shapleyShare pairProceeds {x} x = 3 := by
  simpa [finsum_mem_singleton, pairProceeds_singleton] using shapleyShare_sum pairProceeds_empty {x}

private lemma pair_shapley_univ (x : PairMember) :
    shapleyShare pairProceeds univ x = 12 := by
  have h := potential_identity pairProceeds pairProceeds_empty univ x (mem_univ x)
  have hpot_s : ∀ y : PairMember, potential pairProceeds {y} = 3 := by
    intro y
    have h1 := potential_identity pairProceeds pairProceeds_empty {y} y (mem_singleton y)
    have hs : ({y} : Set PairMember) \ {y} = ∅ := Set.sdiff_self
    rw [hs, potential_empty, pair_shapley_singleton] at h1
    linarith
  cases x
  · have hd : (univ : Set PairMember) \ {.h} = {.a} := by ext z; cases z <;> simp
    rw [hd, pair_potential_univ, hpot_s .a] at h
    linarith
  · have hd : (univ : Set PairMember) \ {.a} = {.h} := by ext z; cases z <;> simp
    rw [hd, pair_potential_univ, hpot_s .h] at h
    linarith

private noncomputable def pairFairRule : DivisionRule pairProceeds where
  contract S hS :=
    { team := S
      pay := shapleyShare pairProceeds S
      nonempty := hS
      pay_pos := fun i hi ↦ by
        rcases pair_nonempty_cases hS with rfl | rfl | rfl
        · rw [mem_singleton_iff.mp hi, pair_shapley_singleton]; norm_num
        · rw [mem_singleton_iff.mp hi, pair_shapley_singleton]; norm_num
        · rw [pair_shapley_univ]; norm_num
      pay_sum := shapleyShare_sum pairProceeds_empty S
      pay_outside := fun i hi ↦ by simp [shapleyShare, dif_neg hi] }
  team_eq _ _ := rfl

private abbrev sealedInfo : InfoStructure.{0, 0} PairMember where
  InfoSet _ := PUnit
  Act _ := ℝ
  act_nonempty _ := ⟨0⟩

private noncomputable def sealedOutcome (rh ra : ℝ) : Option (Contract pairProceeds) :=
  open scoped Classical in
  if rh < 12 ∧ ra < 12 then some (pairFairRule.contract univ ⟨.h, mem_univ _⟩)
  else if rh < 3 then some (pairFairRule.contract {.h} (singleton_nonempty PairMember.h))
  else if ra < 3 then some (pairFairRule.contract {.a} (singleton_nonempty PairMember.a))
  else none

private noncomputable def sealedTree :
    GameTree sealedInfo (Option (Contract pairProceeds)) :=
  .node (i := .h) PUnit.unit fun rh ↦
    .node (i := .a) PUnit.unit fun ra ↦
      .term (sealedOutcome rh ra)

private lemma sealedTree_boundedDepth : sealedTree.BoundedDepth 2 :=
  fun _ _ ↦ trivial

private lemma sealedTree_experience_nil {i : PairMember} (I : sealedInfo.InfoSet i)
    {next : sealedInfo.Act I → GameTree sealedInfo (Option (Contract pairProceeds))}
    (p : TreePath sealedTree (.node I next)) :
    p.experience i = [] := by
  cases p with
  | nil => rfl
  | cons rh r₁ =>
    cases r₁ with
    | nil => simp [TreePath.experience]
    | cons ra r₂ => cases r₂

private lemma sealedTree_perfectRecall : sealedTree.PerfectRecall := by
  intro i I next₁ next₂ p₁ p₂
  rw [sealedTree_experience_nil I p₁, sealedTree_experience_nil I p₂]

private noncomputable abbrev sealedProtocol : Protocol.{0, 0} PairMember pairProceeds where
  info := sealedInfo
  tree := sealedTree
  finite_depth := ⟨2, sealedTree_boundedDepth⟩
  perfect_recall := sealedTree_perfectRecall

private noncomputable def sealedProcedure : Procedure.{0, 0} PairMember pairProceeds where
  protocol := sealedProtocol
  prescribed _ t _ := t

private lemma memberPayoff_pairFair_univ (i : PairMember) (t : ℝ) :
    memberPayoff (some (pairFairRule.contract univ ⟨.h, mem_univ _⟩)) i t = 12 - t := by
  simp [memberPayoff, pairFairRule, pair_shapley_univ]

private lemma memberPayoff_pairFair_solo (x i : PairMember) (t : ℝ) :
    memberPayoff (some (pairFairRule.contract {x} (singleton_nonempty x))) i t =
      if i = x then 3 - t else 0 := by
  by_cases hix : i = x
  · subst hix
    simp [memberPayoff, pairFairRule, pair_shapley_singleton]
  · simp [memberPayoff, pairFairRule, hix]

private lemma sealedOutcome_payoff_h (rh ra t : ℝ) :
    memberPayoff (sealedOutcome rh ra) .h t =
      if rh < 12 ∧ ra < 12 then 12 - t else if rh < 3 then 3 - t else 0 := by
  unfold sealedOutcome
  by_cases h1 : rh < 12 ∧ ra < 12
  · rw [if_pos h1, if_pos h1, memberPayoff_pairFair_univ]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : rh < 3
    · rw [if_pos h2, if_pos h2, memberPayoff_pairFair_solo]; simp
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : ra < 3
      · rw [if_pos h3, memberPayoff_pairFair_solo]; simp
      · rw [if_neg h3]; simp [memberPayoff]

private lemma sealedOutcome_payoff_a (rh ra t : ℝ) :
    memberPayoff (sealedOutcome rh ra) .a t =
      if rh < 12 ∧ ra < 12 then 12 - t else if ¬ (rh < 3) ∧ ra < 3 then 3 - t else 0 := by
  unfold sealedOutcome
  by_cases h1 : rh < 12 ∧ ra < 12
  · rw [if_pos h1, if_pos h1, memberPayoff_pairFair_univ]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : rh < 3
    · rw [if_pos h2, if_neg (fun h ↦ h.1 h2), memberPayoff_pairFair_solo]; simp
    · rw [if_neg h2]
      by_cases h3 : ra < 3
      · rw [if_pos h3, if_pos ⟨h2, h3⟩, memberPayoff_pairFair_solo]; simp
      · rw [if_neg h3, if_neg (fun h ↦ h3 h.2)]; simp [memberPayoff]

private lemma sealedProcedure_weaklyDominant (i : PairMember) (t : ℝ) :
    IsWeaklyDominant sealedProcedure.protocol (sealedProcedure.prescribed i t) t := by
  intro σi' σ
  dsimp only [sealedProcedure, sealedProtocol] at σi' σ ⊢
  cases i with
  | h =>
    have h1 : sealedTree.play
        (@Function.update PairMember _ (fun x y ↦ Classical.propDecidable (x = y)) σ .h σi') =
        sealedOutcome (σi' ()) (σ .a ()) := by
      simp [sealedTree, GameTree.play, Function.update]
    have h2 : sealedTree.play
        (@Function.update PairMember _ (fun x y ↦ Classical.propDecidable (x = y)) σ .h
          (fun _ ↦ t)) =
        sealedOutcome t (σ .a ()) := by
      simp [sealedTree, GameTree.play, Function.update]
    rw [h1, h2, sealedOutcome_payoff_h, sealedOutcome_payoff_h]
    set rh' : ℝ := σi' ()
    set ra : ℝ := σ .a ()
    by_cases hra : ra < 12
    · simp only [hra, and_true]; split_ifs <;> linarith
    · simp only [hra, and_false, ↓reduceIte]; split_ifs <;> linarith
  | a =>
    have h1 : sealedTree.play
        (@Function.update PairMember _ (fun x y ↦ Classical.propDecidable (x = y)) σ .a σi') =
        sealedOutcome (σ .h ()) (σi' ()) := by
      simp [sealedTree, GameTree.play, Function.update]
    have h2 : sealedTree.play
        (@Function.update PairMember _ (fun x y ↦ Classical.propDecidable (x = y)) σ .a
          (fun _ ↦ t)) =
        sealedOutcome (σ .h ()) t := by
      simp [sealedTree, GameTree.play, Function.update]
    rw [h1, h2, sealedOutcome_payoff_a, sealedOutcome_payoff_a]
    set rh : ℝ := σ .h ()
    set ra' : ℝ := σi' ()
    by_cases hrh3 : rh < 3
    · have hrh12 : rh < 12 := by linarith
      simp only [hrh3, hrh12, true_and, not_true_eq_false, false_and, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases hrh12 : rh < 12
      · simp only [hrh3, hrh12, true_and, not_false_eq_true]
        split_ifs <;> linarith
      · simp only [hrh3, hrh12, false_and, not_false_eq_true, true_and, ↓reduceIte]
        split_ifs <;> linarith

private lemma sealedProcedure_eq_invitations (e : PairMember → ℝ) :
    prescribedOutcome sealedProcedure e =
      prescribedOutcome (invitationsProcedure pairFairRule univ [.h, .a]) e := by
  have hd_h : (univ : Set PairMember) \ {.h} = {.a} := by ext x; cases x <;> simp
  have hd_a : (univ : Set PairMember) \ {.a} = {.h} := by ext x; cases x <;> simp
  have hp_u : ∀ (hA : (univ : Set PairMember).Nonempty) (i : PairMember),
      pairFairRule.payOf univ hA i = 12 := fun _ i ↦ pair_shapley_univ i
  have hp_s : ∀ (x : PairMember) (hA : ({x} : Set PairMember).Nonempty),
      pairFairRule.payOf {x} hA x = 3 := fun x _ ↦ pair_shapley_singleton x
  have hu : (univ : Set PairMember).Nonempty := ⟨.h, mem_univ _⟩
  have hfuel : invitationFuel ([PairMember.h, .a]) = 9 := rfl
  change sealedOutcome (e .h) (e .a) =
    (invitationTreeAux pairFairRule [.h, .a] (invitationFuel [.h, .a]) [] univ _).play
      (fun j ↦ sincereInvitationStrategy pairFairRule j (e j))
  simp only [hfuel, List.filter_cons, List.filter_nil, mem_univ, decide_true, ↓reduceIte]
  unfold sealedOutcome
  by_cases hh12 : e .h < 12
  · by_cases ha12 : e .a < 12
    · rw [if_pos ⟨hh12, ha12⟩]
      simp [invitationTreeAux, GameTree.play, sincereInvitationStrategy, hu, hp_u, hh12, ha12]
    · rw [if_neg (fun h ↦ ha12 h.2)]
      have ha3 : ¬ (e .a < 3) := by linarith
      by_cases hh3 : e .h < 3
      · rw [if_pos hh3]
        simp [invitationTreeAux, GameTree.play, sincereInvitationStrategy, hu, hp_u, hp_s,
          hh12, ha12, hd_a, hh3]
      · rw [if_neg hh3, if_neg ha3]
        simp [invitationTreeAux, GameTree.play, sincereInvitationStrategy, hu, hp_u, hp_s,
          hh12, ha12, hd_a, hh3]
  · have hh3 : ¬ (e .h < 3) := by linarith
    rw [if_neg (fun h ↦ hh12 h.1), if_neg hh3]
    by_cases ha3 : e .a < 3
    · rw [if_pos ha3]
      simp [invitationTreeAux, GameTree.play, sincereInvitationStrategy, hp_u, hp_s,
        hh12, hd_h, ha3]
    · rw [if_neg ha3]
      simp [invitationTreeAux, GameTree.play, sincereInvitationStrategy, hp_u, hp_s,
        hh12, hd_h, ha3]

/-- **Sealed reports vs. invitations on the linked pair** (`propSealedReportsSpec`). -/
theorem prop_sealed_reports :
    ∃ (b : DivisionRule pairProceeds)
      (M M_inv : Procedure.{0, 0} PairMember pairProceeds),
      IsFairDivisionRule pairProceeds b ∧
      IsInvitationsProcedure b univ [.h, .a] M_inv ∧
      (∀ i t, 0 ≤ t → IsWeaklyDominant M.protocol (M.prescribed i t) t) ∧
      HasVoluntaryParticipation M ∧
      (∀ e : PairMember → ℝ, IsPlan e → prescribedOutcome M e = prescribedOutcome M_inv e) ∧
      IsLeast (stoppingCosts M) 15 ∧
      ¬ IsObviouslyDominant M.protocol (M.prescribed .h 6) 6 := by
  refine ⟨pairFairRule, sealedProcedure, invitationsProcedure pairFairRule univ [.h, .a],
    fun _ _ _ _ ↦ rfl, ⟨rfl, rfl, fun _ _ ↦ rfl⟩,
    fun i t _ ↦ sealedProcedure_weaklyDominant i t, ?_,
    fun e _ ↦ sealedProcedure_eq_invitations e, ?_, ?_⟩
  · -- Voluntary participation
    intro e _ c hc
    change sealedOutcome (e .h) (e .a) = some c at hc
    unfold sealedOutcome at hc
    by_cases h1 : e .h < 12 ∧ e .a < 12
    · rw [if_pos h1] at hc
      injection hc with hc; subst hc
      intro i _; simp only [pairFairRule, pair_shapley_univ]
      cases i
      · exact h1.1
      · exact h1.2
    · rw [if_neg h1] at hc
      by_cases h2 : e .h < 3
      · rw [if_pos h2] at hc
        injection hc with hc; subst hc
        intro i hi
        rw [mem_singleton_iff.mp hi]
        simpa [pairFairRule, pair_shapley_singleton] using h2
      · rw [if_neg h2] at hc
        by_cases h3 : e .a < 3
        · rw [if_pos h3] at hc
          injection hc with hc; subst hc
          intro i hi
          rw [mem_singleton_iff.mp hi]
          simpa [pairFairRule, pair_shapley_singleton] using h3
        · rw [if_neg h3] at hc
          cases hc
  · -- IsLeast (stoppingCosts sealedProcedure) 15
    refine ⟨?_, ?_⟩
    · refine ⟨fun | .h => 12 | .a => 3, fun i ↦ by cases i <;> norm_num, ?_, ?_⟩
      · change sealedOutcome 12 3 = none
        unfold sealedOutcome; norm_num
      · rw [finsum_pair_mem]; norm_num
    · rintro _ ⟨e, _, hnone, rfl⟩
      change sealedOutcome (e .h) (e .a) = none at hnone
      unfold sealedOutcome at hnone
      by_cases h1 : e .h < 12 ∧ e .a < 12
      · rw [if_pos h1] at hnone; cases hnone
      · rw [if_neg h1] at hnone
        by_cases h2 : e .h < 3
        · rw [if_pos h2] at hnone; cases hnone
        · rw [if_neg h2] at hnone
          by_cases h3 : e .a < 3
          · rw [if_pos h3] at hnone; cases hnone
          · rw [finsum_pair_mem]
            by_cases hh : e .h < 12
            · have ha : ¬ (e .a < 12) := fun ha ↦ h1 ⟨hh, ha⟩
              linarith
            · linarith
  · -- Failure of obvious dominance at hub loss 6
    intro hOSP
    have hforall := (isObviouslyDominant_iff_forall sealedProtocol
      (sealedProcedure.prescribed .h 6) 6).mp hOSP
    let σi' : Strategy sealedInfo .h := fun _ ↦ (2 : ℝ)
    let σ₁ : StrategyProfile sealedInfo :=
      fun | .h => fun _ ↦ (6 : ℝ) | .a => fun _ ↦ (12 : ℝ)
    let σ₂ : StrategyProfile sealedInfo :=
      fun | .h => fun _ ↦ (2 : ℝ) | .a => fun _ ↦ (0 : ℝ)
    have hdep : IsEarliestDeparture sealedTree (sealedProcedure.prescribed .h 6) σi' () := by
      refine ⟨by change (6 : ℝ) ≠ 2; norm_num,
        ⟨σ₁, _, .nil sealedTree, rfl, trivial⟩,
        ⟨σ₂, _, .nil sealedTree, rfl, trivial⟩, ?_⟩
      intro next p m hm
      rw [sealedTree_experience_nil () p] at hm
      cases hm
    have hle := hforall σi' () hdep _ _ ⟨.nil sealedTree⟩ ⟨.nil sealedTree⟩ σ₁ σ₂ rfl rfl
    have h1 : sealedTree.play σ₁ = none := by
      change sealedOutcome 6 12 = none
      unfold sealedOutcome; norm_num
    have h2 : sealedTree.play σ₂ = some (pairFairRule.contract univ ⟨.h, mem_univ _⟩) := by
      change sealedOutcome 2 0 = _
      unfold sealedOutcome; norm_num
    change memberPayoff (sealedTree.play σ₂) .h 6 ≤ memberPayoff (sealedTree.play σ₁) .h 6 at hle
    rw [h1, h2, memberPayoff_pairFair_univ] at hle
    simp [memberPayoff] at hle
    linarith

/-! ## 4. Missing-Link Network & Appendix B.3 Multi-Division Examples (`prop_several_divisions`) -/

private lemma missingLink_spectralRadius_le : spectralRadius missingLinkNetwork ≤ 1 := by
  unfold spectralRadius
  refine csSup_le ?_ ?_
  · refine ⟨0, fun | .h => 1 | .a => 0 | .b => 0, ?_, ?_⟩
    · rw [finsum_star]; norm_num
    · simp only [finsum_star, missingLinkNetwork]; norm_num
  · rintro r ⟨x, hx, rfl⟩
    rw [finsum_star] at hx
    simp only [finsum_star, missingLinkNetwork]
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (x .h - x .a), sq_nonneg (x .h + x .a), sq_nonneg (x .b)]

private lemma missingLink_half_spectralRadius_lt :
    (1 / 2 : ℝ) * spectralRadius missingLinkNetwork < 1 := by
  linarith [missingLink_spectralRadius_le]

@[simp] private lemma missingLink_g_hh : missingLinkNetwork.g .h .h = 0 := rfl
@[simp] private lemma missingLink_g_aa : missingLinkNetwork.g .a .a = 0 := rfl
@[simp] private lemma missingLink_g_bb : missingLinkNetwork.g .b .b = 0 := rfl
@[simp] private lemma missingLink_g_ha : missingLinkNetwork.g .h .a = 1 := rfl
@[simp] private lemma missingLink_g_ah : missingLinkNetwork.g .a .h = 1 := rfl
@[simp] private lemma missingLink_g_hb : missingLinkNetwork.g .h .b = 0 := rfl
@[simp] private lemma missingLink_g_bh : missingLinkNetwork.g .b .h = 0 := rfl
@[simp] private lemma missingLink_g_ab : missingLinkNetwork.g .a .b = 0 := rfl
@[simp] private lemma missingLink_g_ba : missingLinkNetwork.g .b .a = 0 := rfl

private lemma missingLink_effort_foc (S : Set StarMember) (i : StarMember) (hi : i ∈ S) :
    lqEffort missingLinkNetwork (1 / 2) S i -
      (1 / 2) * (∑ᶠ j ∈ S, missingLinkNetwork.g i j * lqEffort missingLinkNetwork (1 / 2) S j) =
      1 :=
  (prop_lq_equilibrium missingLinkNetwork (1 / 2) (by norm_num)
    missingLink_half_spectralRadius_lt S).2.2.1 i hi

private lemma missingLink_effort_singleton (i : StarMember) :
    lqEffort missingLinkNetwork (1 / 2) {i} i = 1 := by
  have h := missingLink_effort_foc {i} i (mem_singleton i)
  rw [finsum_mem_singleton, missingLinkNetwork.diag_zero] at h
  linarith

private lemma missingLink_effort_ha :
    lqEffort missingLinkNetwork (1 / 2) {.h, .a} .h = 2 ∧
      lqEffort missingLinkNetwork (1 / 2) {.h, .a} .a = 2 := by
  have hh := missingLink_effort_foc {.h, .a} .h (by simp)
  have ha := missingLink_effort_foc {.h, .a} .a (by simp)
  rw [finsum_pair_star (by decide)] at hh ha
  simp only [missingLink_g_hh, missingLink_g_ha, missingLink_g_ah, missingLink_g_aa] at hh ha
  constructor <;> linarith

private lemma missingLink_effort_hb :
    lqEffort missingLinkNetwork (1 / 2) {.h, .b} .h = 1 ∧
      lqEffort missingLinkNetwork (1 / 2) {.h, .b} .b = 1 := by
  have hh := missingLink_effort_foc {.h, .b} .h (by simp)
  have hb := missingLink_effort_foc {.h, .b} .b (by simp)
  rw [finsum_pair_star (by decide)] at hh hb
  simp only [missingLink_g_hh, missingLink_g_hb, missingLink_g_bh, missingLink_g_bb] at hh hb
  constructor <;> linarith

private lemma missingLink_effort_ab :
    lqEffort missingLinkNetwork (1 / 2) {.a, .b} .a = 1 ∧
      lqEffort missingLinkNetwork (1 / 2) {.a, .b} .b = 1 := by
  have ha := missingLink_effort_foc {.a, .b} .a (by simp)
  have hb := missingLink_effort_foc {.a, .b} .b (by simp)
  rw [finsum_pair_star (by decide)] at ha hb
  simp only [missingLink_g_aa, missingLink_g_ab, missingLink_g_ba, missingLink_g_bb] at ha hb
  constructor <;> linarith

private lemma missingLink_effort_univ :
    lqEffort missingLinkNetwork (1 / 2) univ .h = 2 ∧
      lqEffort missingLinkNetwork (1 / 2) univ .a = 2 ∧
      lqEffort missingLinkNetwork (1 / 2) univ .b = 1 := by
  have hh := missingLink_effort_foc univ .h (mem_univ _)
  have ha := missingLink_effort_foc univ .a (mem_univ _)
  have hb := missingLink_effort_foc univ .b (mem_univ _)
  rw [finsum_univ_star] at hh ha hb
  simp only [missingLink_g_hh, missingLink_g_ha, missingLink_g_hb, missingLink_g_ah,
    missingLink_g_aa, missingLink_g_ab, missingLink_g_bh, missingLink_g_ba,
    missingLink_g_bb] at hh ha hb
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma missingLink_proceeds_singleton (i : StarMember) :
    missingLinkProceeds {i} = 3 := by
  unfold missingLinkProceeds lqProceeds
  rw [finsum_mem_singleton, missingLink_effort_singleton]; norm_num

private lemma missingLink_proceeds_ha : missingLinkProceeds {.h, .a} = 24 := by
  unfold missingLinkProceeds lqProceeds
  rw [finsum_pair_star (by decide), missingLink_effort_ha.1, missingLink_effort_ha.2]; norm_num

private lemma missingLink_proceeds_hb : missingLinkProceeds {.h, .b} = 6 := by
  unfold missingLinkProceeds lqProceeds
  rw [finsum_pair_star (by decide), missingLink_effort_hb.1, missingLink_effort_hb.2]; norm_num

private lemma missingLink_proceeds_ab : missingLinkProceeds {.a, .b} = 6 := by
  unfold missingLinkProceeds lqProceeds
  rw [finsum_pair_star (by decide), missingLink_effort_ab.1, missingLink_effort_ab.2]; norm_num

private lemma missingLink_proceeds_univ : missingLinkProceeds univ = 27 := by
  unfold missingLinkProceeds lqProceeds
  rw [finsum_univ_star, missingLink_effort_univ.1, missingLink_effort_univ.2.1,
    missingLink_effort_univ.2.2]
  norm_num

private lemma missingLink_potential_univ : potential missingLinkProceeds univ = 18 := by
  rw [potential_univ_star, missingLink_proceeds_singleton, missingLink_proceeds_singleton,
    missingLink_proceeds_singleton, missingLink_proceeds_ha, missingLink_proceeds_hb,
    missingLink_proceeds_ab, missingLink_proceeds_univ]
  norm_num

/-! ### Parametrized Two-Branch Procedure on `missingLinkProceeds` (App. B.3, Procs. 1 & 2) -/

private noncomputable def mlSoloContract (x : StarMember) : Contract missingLinkProceeds where
  team := {x}
  pay i := if i = x then 3 else 0
  nonempty := singleton_nonempty x
  pay_pos i hi := by rw [mem_singleton_iff.mp hi]; norm_num
  pay_sum := by rw [finsum_mem_singleton, if_pos rfl, missingLink_proceeds_singleton]
  pay_outside i hi := by rw [if_neg (by simpa using hi)]

private noncomputable def mlPairContract (pH pA : ℝ) (hpH : 0 < pH) (hpA : 0 < pA)
    (hsum : pH + pA = 24) : Contract missingLinkProceeds where
  team := {.h, .a}
  pay
    | .h => pH
    | .a => pA
    | .b => 0
  nonempty := ⟨.h, by simp⟩
  pay_pos i hi := by rcases hi with rfl | rfl <;> assumption
  pay_sum := by rw [finsum_pair_star (by decide), missingLink_proceeds_ha]; exact hsum
  pay_outside i hi := by cases i <;> simp at hi ⊢

private inductive TwoBranchNode : StarMember → Type
  | b3 : TwoBranchNode .b
  | h1 : TwoBranchNode .h
  | a1 : TwoBranchNode .a
  | h2 : TwoBranchNode .h
  | a2 : TwoBranchNode .a
  | hSolo : TwoBranchNode .h
  | aSolo : TwoBranchNode .a

private abbrev twoBranchInfo : InfoStructure.{0, 0} StarMember where
  InfoSet := TwoBranchNode
  Act _ := Bool
  act_nonempty _ := ⟨false⟩

private noncomputable def tbNextASolo :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .term (some (mlSoloContract .a))
  | false => .term none

private noncomputable def tbNextHSolo :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .term (some (mlSoloContract .h))
  | false => .term none

private noncomputable def tbNextA2 (c2 : Contract missingLinkProceeds) :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .term (some c2)
  | false => .node (i := .h) .hSolo tbNextHSolo

private noncomputable def tbNextH2 (c2 : Contract missingLinkProceeds) :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .node (i := .a) .a2 (tbNextA2 c2)
  | false => .node (i := .a) .aSolo tbNextASolo

private noncomputable def tbNextA1 (c1 : Contract missingLinkProceeds) :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .term (some c1)
  | false => .term (some (mlSoloContract .b))

private noncomputable def tbNextH1 (c1 : Contract missingLinkProceeds) :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .node (i := .a) .a1 (tbNextA1 c1)
  | false => .term (some (mlSoloContract .b))

private noncomputable def tbNextB3 (c1 c2 : Contract missingLinkProceeds) :
    Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | true => .node (i := .h) .h1 (tbNextH1 c1)
  | false => .node (i := .h) .h2 (tbNextH2 c2)

private noncomputable def twoBranchNext (c1 c2 : Contract missingLinkProceeds) :
    ∀ {i : StarMember}, TwoBranchNode i →
      Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))
  | _, .b3 => tbNextB3 c1 c2
  | _, .h1 => tbNextH1 c1
  | _, .a1 => tbNextA1 c1
  | _, .h2 => tbNextH2 c2
  | _, .a2 => tbNextA2 c2
  | _, .hSolo => tbNextHSolo
  | _, .aSolo => tbNextASolo

private noncomputable def twoBranchTree (c1 c2 : Contract missingLinkProceeds) :
    GameTree twoBranchInfo (Option (Contract missingLinkProceeds)) :=
  .node (i := .b) .b3 (tbNextB3 c1 c2)

private def twoBranchExp : ∀ {i : StarMember}, TwoBranchNode i → List (OwnMove twoBranchInfo i)
  | _, .hSolo => [⟨.h2, true⟩]
  | _, _ => []

private lemma twoBranchTree_boundedDepth (c1 c2 : Contract missingLinkProceeds) :
    (twoBranchTree c1 c2).BoundedDepth 4 := by
  intro ab; cases ab
  · intro ah2; cases ah2
    · intro aas; cases aas <;> trivial
    · intro aa2; cases aa2
      · intro ahs; cases ahs <;> trivial
      · trivial
  · intro ah1; cases ah1
    · trivial
    · intro aa1; cases aa1 <;> trivial

private lemma twoBranchTree_path_spec (c1 c2 : Contract missingLinkProceeds)
    {i : StarMember} (I : TwoBranchNode i)
    {next : Bool → GameTree twoBranchInfo (Option (Contract missingLinkProceeds))}
    (p : TreePath (twoBranchTree c1 c2) (.node I next)) :
    p.experience i = twoBranchExp I ∧ next = twoBranchNext c1 c2 I := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | cons ab r1 =>
    cases ab with
    | true =>
      cases r1 with
      | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
      | cons ah1 r2 =>
        cases ah1 with
        | false => cases r2
        | true =>
          cases r2 with
          | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
          | cons aa1 r3 => cases aa1 <;> cases r3
    | false =>
      cases r1 with
      | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
      | cons ah2 r2 =>
        cases ah2 with
        | false =>
          cases r2 with
          | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
          | cons aas r3 => cases aas <;> cases r3
        | true =>
          cases r2 with
          | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
          | cons aa2 r3 =>
            cases aa2 with
            | true => cases r3
            | false =>
              cases r3 with
              | nil => exact ⟨by simp [TreePath.experience, twoBranchExp], rfl⟩
              | cons ahs r4 => cases ahs <;> cases r4

private lemma twoBranchTree_perfectRecall (c1 c2 : Contract missingLinkProceeds) :
    (twoBranchTree c1 c2).PerfectRecall := by
  intro _ I _ _ p₁ p₂
  rw [(twoBranchTree_path_spec c1 c2 I p₁).1, (twoBranchTree_path_spec c1 c2 I p₂).1]

private noncomputable def twoBranchPrescribed (p1H p1A p2H p2A : ℝ) :
    ∀ (i : StarMember), ℝ → Strategy twoBranchInfo i
  | .b, t, .b3 => open scoped Classical in decide (t < 3)
  | .h, t, .h1 => open scoped Classical in decide (t < p1H)
  | .a, t, .a1 => open scoped Classical in decide (t < p1A)
  | .h, t, .h2 => open scoped Classical in decide (t < p2H)
  | .a, t, .a2 => open scoped Classical in decide (t < p2A)
  | .h, t, .hSolo => open scoped Classical in decide (t < 3)
  | .a, t, .aSolo => open scoped Classical in decide (t < 3)

private noncomputable abbrev twoBranchProtocol (c1 c2 : Contract missingLinkProceeds) :
    Protocol.{0, 0} StarMember missingLinkProceeds where
  info := twoBranchInfo
  tree := twoBranchTree c1 c2
  finite_depth := ⟨4, twoBranchTree_boundedDepth c1 c2⟩
  perfect_recall := twoBranchTree_perfectRecall c1 c2

private noncomputable def twoBranchProc (p1H p1A p2H p2A : ℝ)
    (hp1H : 0 < p1H) (hp1A : 0 < p1A) (hs1 : p1H + p1A = 24)
    (hp2H : 0 < p2H) (hp2A : 0 < p2A) (hs2 : p2H + p2A = 24) :
    Procedure.{0, 0} StarMember missingLinkProceeds where
  protocol := twoBranchProtocol (mlPairContract p1H p1A hp1H hp1A hs1)
    (mlPairContract p2H p2A hp2H hp2A hs2)
  prescribed := twoBranchPrescribed p1H p1A p2H p2A

private lemma twoBranchProc_menu (p1H p1A p2H p2A : ℝ)
    (hp1H : 0 < p1H) (hp1A : 0 < p1A) (hs1 : p1H + p1A = 24)
    (hp2H : 0 < p2H) (hp2A : 0 < p2A) (hs2 : p2H + p2A = 24) :
    let c1 := mlPairContract p1H p1A hp1H hp1A hs1
    let c2 := mlPairContract p2H p2A hp2H hp2A hs2
    (twoBranchProc p1H p1A p2H p2A hp1H hp1A hs1 hp2H hp2A hs2).menu =
      {c1, c2, mlSoloContract .b, mlSoloContract .h, mlSoloContract .a} := by
  intro c1 c2
  ext c
  change Nonempty (TreePath (twoBranchTree c1 c2) (.term (some c))) ↔
    c ∈ ({c1, c2, mlSoloContract .b, mlSoloContract .h, mlSoloContract .a} :
      Set (Contract missingLinkProceeds))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨p⟩
    cases p with
    | cons ab r1 =>
      cases ab with
      | true =>
        cases r1 with
        | cons ah1 r2 =>
          cases ah1 with
          | true =>
            cases r2 with
            | cons aa1 r3 =>
              cases aa1 with
              | true => cases r3; exact Or.inl rfl
              | false => cases r3; exact Or.inr (Or.inr (Or.inl rfl))
          | false => cases r2; exact Or.inr (Or.inr (Or.inl rfl))
      | false =>
        cases r1 with
        | cons ah2 r2 =>
          cases ah2 with
          | true =>
            cases r2 with
            | cons aa2 r3 =>
              cases aa2 with
              | true => cases r3; exact Or.inr (Or.inl rfl)
              | false =>
                cases r3 with
                | cons ahs r4 =>
                  cases ahs with
                  | true => cases r4; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  | false => cases r4
          | false =>
            cases r2 with
            | cons aas r3 =>
              cases aas with
              | true => cases r3; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              | false => cases r3
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨.cons true ?_⟩; refine .cons true ?_; refine .cons true ?_; exact .nil _
    · refine ⟨.cons false ?_⟩; refine .cons true ?_; refine .cons true ?_; exact .nil _
    · refine ⟨.cons true ?_⟩; refine .cons false ?_; exact .nil _
    · refine ⟨.cons false ?_⟩; refine .cons true ?_; refine .cons false ?_
      refine .cons true ?_; exact .nil _
    · refine ⟨.cons false ?_⟩; refine .cons false ?_; refine .cons true ?_; exact .nil _

private lemma twoBranchProc_isOSP (p1H p1A p2H p2A : ℝ)
    (hp1H : 0 < p1H) (hp1A : 0 < p1A) (hs1 : p1H + p1A = 24)
    (hp2H : 0 < p2H) (hp2A : 0 < p2A) (hs2 : p2H + p2A = 24)
    (h3h : 3 ≤ p2H) :
    IsOSPProcedure (twoBranchProc p1H p1A p2H p2A hp1H hp1A hs1 hp2H hp2A hs2) := by
  classical
  let c1 := mlPairContract p1H p1A hp1H hp1A hs1
  let c2 := mlPairContract p2H p2A hp2H hp2A hs2
  have hmp_solo : ∀ x i t, memberPayoff (some (mlSoloContract x)) i t =
      if i = x then 3 - t else 0 := fun x i t ↦ by
    by_cases hix : i = x
    · subst hix; simp [memberPayoff, mlSoloContract]
    · simp [memberPayoff, mlSoloContract, hix]
  have hmp_pair : ∀ (pH pA : ℝ) hpH hpA hs (i : StarMember) (t : ℝ),
      memberPayoff (some (mlPairContract pH pA hpH hpA hs)) i t =
        match i with | .h => pH - t | .a => pA - t | .b => 0 := fun _ _ _ _ _ i _ ↦ by
    cases i <;> simp [memberPayoff, mlPairContract]
  refine ⟨fun i t _ ↦ ?_, fun e _ c hc ↦ ?_⟩
  · refine (isObviouslyDominant_iff_forall (twoBranchProtocol c1 c2)
      (twoBranchPrescribed p1H p1A p2H p2A i t) t).mpr ?_
    intro σi' I hdep next₁ next₂ ⟨p₁⟩ ⟨p₂⟩ σ₁ σ₂ hσ₁ hσ₂
    dsimp only [twoBranchProtocol] at *
    have hact_ne : twoBranchPrescribed p1H p1A p2H p2A i t I ≠ σi' I := hdep.1
    have hnx1 : next₁ = twoBranchNext c1 c2 I := (twoBranchTree_path_spec c1 c2 I p₁).2
    have hnx2 : next₂ = twoBranchNext c1 c2 I := (twoBranchTree_path_spec c1 c2 I p₂).2
    subst hnx1; subst hnx2
    cases I with
    | b3 =>
      have hfalse_zero : ∀ σ : StrategyProfile twoBranchInfo,
          memberPayoff ((twoBranchNext c1 c2 .b3 false).play σ) .b t = 0 := by
        intro σ
        simp only [twoBranchNext, tbNextB3, GameTree.play]
        cases σ .h .h2 <;> simp only [tbNextH2, GameTree.play]
        · cases σ .a .aSolo <;>
            simp [tbNextASolo, GameTree.play, memberPayoff, mlSoloContract]
        · cases σ .a .a2 <;> simp only [tbNextA2, GameTree.play]
          · cases σ .h .hSolo <;>
              simp [tbNextHSolo, GameTree.play, memberPayoff, mlSoloContract]
          · simp [c2, hmp_pair]
      by_cases hlt : t < 3
      · have h1 : σ₁ .b .b3 = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .b .b3 = false := by
          rw [hσ₂]; cases hv : σi' .b3
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp only [twoBranchNext, tbNextB3, GameTree.play]
        cases σ₁ .h .h1 <;> simp only [tbNextH1, GameTree.play]
        · simp [hmp_solo]; linarith
        · cases σ₁ .a .a1 <;> simp only [tbNextA1, GameTree.play]
          · simp [hmp_solo]; linarith
          · simp [c1, hmp_pair]
      · have h1 : σ₁ .b .b3 = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .b .b3 = true := by
          rw [hσ₂]; cases hv : σi' .b3
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp only [twoBranchNext, tbNextB3, GameTree.play]
        cases σ₂ .h .h1 <;> simp only [tbNextH1, GameTree.play]
        · simp [hmp_solo]; linarith
        · cases σ₂ .a .a1 <;> simp only [tbNextA1, GameTree.play]
          · simp [hmp_solo]; linarith
          · simp [c1, hmp_pair]
    | h1 =>
      by_cases hlt : t < p1H
      · have h1 : σ₁ .h .h1 = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .h .h1 = false := by
          rw [hσ₂]; cases hv : σi' .h1
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextH1, hmp_solo]
        cases σ₁ .a .a1 <;> simp only [tbNextA1, GameTree.play]
        · simp [hmp_solo]
        · simp [c1, hmp_pair]; linarith
      · have h1 : σ₁ .h .h1 = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .h .h1 = true := by
          rw [hσ₂]; cases hv : σi' .h1
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextH1, hmp_solo]
        cases σ₂ .a .a1 <;> simp only [tbNextA1, GameTree.play]
        · simp [hmp_solo]
        · simp [c1, hmp_pair]; linarith
    | a1 =>
      by_cases hlt : t < p1A
      · have h1 : σ₁ .a .a1 = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .a .a1 = false := by
          rw [hσ₂]; cases hv : σi' .a1
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp [GameTree.play, h1, h2, twoBranchNext, tbNextA1, c1, hmp_solo, hmp_pair]; linarith
      · have h1 : σ₁ .a .a1 = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .a .a1 = true := by
          rw [hσ₂]; cases hv : σi' .a1
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp [GameTree.play, h1, h2, twoBranchNext, tbNextA1, c1, hmp_solo, hmp_pair]; linarith
    | h2 =>
      have hfalse_zero : ∀ σ : StrategyProfile twoBranchInfo,
          memberPayoff ((twoBranchNext c1 c2 .h2 false).play σ) .h t = 0 := by
        intro σ
        simp only [twoBranchNext, tbNextH2, GameTree.play]
        cases σ .a .aSolo <;> simp [tbNextASolo, GameTree.play, memberPayoff, mlSoloContract]
      by_cases hlt : t < p2H
      · have h1 : σ₁ .h .h2 = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .h .h2 = false := by
          rw [hσ₂]; cases hv : σi' .h2
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp only [twoBranchNext, tbNextH2, GameTree.play]
        cases σ₁ .a .a2 <;> simp only [tbNextA2, GameTree.play]
        · by_cases ht3 : t < 3
          · have h1s : σ₁ .h .hSolo = true := by
              rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr ht3]
            simp [tbNextHSolo, GameTree.play, h1s, hmp_solo]; linarith
          · have h1s : σ₁ .h .hSolo = false := by
              rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false ht3]
            simp [tbNextHSolo, GameTree.play, h1s, memberPayoff]
        · simp [c2, hmp_pair]; linarith
      · have h1 : σ₁ .h .h2 = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .h .h2 = true := by
          rw [hσ₂]; cases hv : σi' .h2
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp only [twoBranchNext, tbNextH2, GameTree.play]
        cases σ₂ .a .a2 <;> simp only [tbNextA2, GameTree.play]
        · cases σ₂ .h .hSolo <;> simp only [tbNextHSolo, GameTree.play]
          · simp [memberPayoff]
          · simp [hmp_solo]; linarith
        · simp [c2, hmp_pair]; linarith
    | a2 =>
      have hfalse_zero : ∀ σ : StrategyProfile twoBranchInfo,
          memberPayoff ((twoBranchNext c1 c2 .a2 false).play σ) .a t = 0 := by
        intro σ
        simp only [twoBranchNext, tbNextA2, GameTree.play]
        cases σ .h .hSolo <;> simp [tbNextHSolo, GameTree.play, memberPayoff, mlSoloContract]
      by_cases hlt : t < p2A
      · have h1 : σ₁ .a .a2 = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .a .a2 = false := by
          rw [hσ₂]; cases hv : σi' .a2
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp [twoBranchNext, tbNextA2, GameTree.play, c2, hmp_pair]; linarith
      · have h1 : σ₁ .a .a2 = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .a .a2 = true := by
          rw [hσ₂]; cases hv : σi' .a2
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, hfalse_zero]
        simp [twoBranchNext, tbNextA2, GameTree.play, c2, hmp_pair]; linarith
    | hSolo =>
      by_cases hlt : t < 3
      · have h1 : σ₁ .h .hSolo = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .h .hSolo = false := by
          rw [hσ₂]; cases hv : σi' .hSolo
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextHSolo, hmp_solo]
        simp [memberPayoff]; linarith
      · have h1 : σ₁ .h .hSolo = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .h .hSolo = true := by
          rw [hσ₂]; cases hv : σi' .hSolo
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextHSolo, hmp_solo]
        simp [memberPayoff]; linarith
    | aSolo =>
      by_cases hlt : t < 3
      · have h1 : σ₁ .a .aSolo = true := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .a .aSolo = false := by
          rw [hσ₂]; cases hv : σi' .aSolo
          · rfl
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextASolo, hmp_solo]
        simp [memberPayoff]; linarith
      · have h1 : σ₁ .a .aSolo = false := by
          rw [hσ₁]; simp [twoBranchPrescribed, decide_eq_false hlt]
        have h2 : σ₂ .a .aSolo = true := by
          rw [hσ₂]; cases hv : σi' .aSolo
          · exfalso; apply hact_ne; rw [← hσ₁, h1, hv]
          · rfl
        simp only [GameTree.play, h1, h2, twoBranchNext, tbNextASolo, hmp_solo]
        simp [memberPayoff]; linarith
  · -- Voluntary participation
    simp only [prescribedOutcome, twoBranchProc, twoBranchProtocol, twoBranchTree,
      twoBranchPrescribed, GameTree.play] at hc
    by_cases hb : e .b < 3
    · simp only [decide_eq_true_eq.mpr hb, tbNextB3, GameTree.play, twoBranchPrescribed] at hc
      by_cases hh1 : e .h < p1H
      · simp only [decide_eq_true_eq.mpr hh1, tbNextH1, GameTree.play, twoBranchPrescribed] at hc
        by_cases ha1 : e .a < p1A
        · simp only [decide_eq_true_eq.mpr ha1, tbNextA1, GameTree.play, Option.some.injEq] at hc
          subst hc; intro j hj; rcases hj with rfl | rfl <;> assumption
        · simp only [decide_eq_false ha1, tbNextA1, GameTree.play, Option.some.injEq] at hc
          subst hc; intro j hj; rw [mem_singleton_iff.mp hj]; simpa [mlSoloContract] using hb
      · simp only [decide_eq_false hh1, tbNextH1, GameTree.play, Option.some.injEq] at hc
        subst hc; intro j hj; rw [mem_singleton_iff.mp hj]; simpa [mlSoloContract] using hb
    · simp only [decide_eq_false hb, tbNextB3, GameTree.play, twoBranchPrescribed] at hc
      by_cases hh2 : e .h < p2H
      · simp only [decide_eq_true_eq.mpr hh2, tbNextH2, GameTree.play, twoBranchPrescribed] at hc
        by_cases ha2 : e .a < p2A
        · simp only [decide_eq_true_eq.mpr ha2, tbNextA2, GameTree.play, Option.some.injEq] at hc
          subst hc; intro j hj; rcases hj with rfl | rfl <;> assumption
        · simp only [decide_eq_false ha2, tbNextA2, GameTree.play, twoBranchPrescribed] at hc
          by_cases hh3 : e .h < 3
          · simp only [decide_eq_true_eq.mpr hh3, tbNextHSolo, GameTree.play,
              Option.some.injEq] at hc
            subst hc; intro j hj; rw [mem_singleton_iff.mp hj]; simpa [mlSoloContract] using hh3
          · simp only [decide_eq_false hh3, tbNextHSolo, GameTree.play] at hc; cases hc
      · simp only [decide_eq_false hh2, tbNextH2, GameTree.play, twoBranchPrescribed] at hc
        by_cases ha3 : e .a < 3
        · simp only [decide_eq_true_eq.mpr ha3, tbNextASolo, GameTree.play,
            Option.some.injEq] at hc
          subst hc; intro j hj; rw [mem_singleton_iff.mp hj]; simpa [mlSoloContract] using ha3
        · simp only [decide_eq_false ha3, tbNextASolo, GameTree.play] at hc; cases hc

private lemma twoBranchProc_none_iff (p1H p1A p2H p2A : ℝ)
    (hp1H : 0 < p1H) (hp1A : 0 < p1A) (hs1 : p1H + p1A = 24)
    (hp2H : 0 < p2H) (hp2A : 0 < p2A) (hs2 : p2H + p2A = 24)
    (h3h : 3 ≤ p2H) (h3a : 3 ≤ p2A) (e : StarMember → ℝ) :
    prescribedOutcome (twoBranchProc p1H p1A p2H p2A hp1H hp1A hs1 hp2H hp2A hs2) e = none ↔
      3 ≤ e .b ∧ 3 ≤ e .h ∧ 3 ≤ e .a ∧ (p2H ≤ e .h ∨ p2A ≤ e .a) := by
  classical
  simp only [prescribedOutcome, twoBranchProc, twoBranchProtocol, twoBranchTree,
    twoBranchPrescribed, GameTree.play]
  by_cases hb : e .b < 3
  · simp only [decide_eq_true_eq.mpr hb, tbNextB3, GameTree.play, twoBranchPrescribed]
    constructor
    · intro h
      by_cases hh1 : e .h < p1H
      · simp only [decide_eq_true_eq.mpr hh1, tbNextH1, GameTree.play, twoBranchPrescribed] at h
        by_cases ha1 : e .a < p1A
        · simp only [decide_eq_true_eq.mpr ha1, tbNextA1, GameTree.play] at h; cases h
        · simp only [decide_eq_false ha1, tbNextA1, GameTree.play] at h; cases h
      · simp only [decide_eq_false hh1, tbNextH1, GameTree.play] at h; cases h
    · intro h; linarith
  · simp only [decide_eq_false hb, tbNextB3, GameTree.play, twoBranchPrescribed]
    by_cases hh2 : e .h < p2H
    · simp only [decide_eq_true_eq.mpr hh2, tbNextH2, GameTree.play, twoBranchPrescribed]
      by_cases ha2 : e .a < p2A
      · simp only [decide_eq_true_eq.mpr ha2, tbNextA2, GameTree.play, reduceCtorEq, false_iff]
        rintro ⟨_, _, _, h | h⟩ <;> linarith
      · simp only [decide_eq_false ha2, tbNextA2, GameTree.play, twoBranchPrescribed]
        by_cases hh3 : e .h < 3
        · simp only [decide_eq_true_eq.mpr hh3, tbNextHSolo, GameTree.play, reduceCtorEq,
            false_iff]
          intro h; linarith
        · simp only [decide_eq_false hh3, tbNextHSolo, GameTree.play, true_iff]
          exact ⟨by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
    · simp only [decide_eq_false hh2, tbNextH2, GameTree.play, twoBranchPrescribed]
      by_cases ha3 : e .a < 3
      · simp only [decide_eq_true_eq.mpr ha3, tbNextASolo, GameTree.play, reduceCtorEq, false_iff]
        intro h; linarith
      · simp only [decide_eq_false ha3, tbNextASolo, GameTree.play, true_iff]
        exact ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩

/-! ### Appendix B.3 Procedure 3 on `starScaledProceeds` (Two Essential Pair Divisions) -/

private inductive Proc3InfoSet
  | rootB
  | withdrawH
  | withdrawA
  | inv (I : List Bool × Set StarMember × List StarMember)

private abbrev proc3Info : InfoStructure.{0, 0} StarMember where
  InfoSet _ := Proc3InfoSet
  Act _ := ULift.{0} Bool
  act_nonempty _ := ⟨ULift.up false⟩

private def liftInvTree {O : Type*} :
    GameTree (invitationInfo StarMember) O → GameTree proc3Info O
  | .term o => .term o
  | .node (i := i) I next => .node (i := i) (.inv I) (fun a ↦ liftInvTree (next a))

private lemma liftInvTree_boundedDepth {O : Type*}
    {t : GameTree (invitationInfo StarMember) O} {d : ℕ}
    (h : t.BoundedDepth d) : (liftInvTree t).BoundedDepth d := by
  induction t generalizing d with
  | term _ => trivial
  | node _ _ ih =>
    cases d with
    | zero => exact False.elim h
    | succ k => exact fun a ↦ ih a (h a)

private lemma liftInvTree_play {O : Type*} (t : GameTree (invitationInfo StarMember) O)
    (σ : StrategyProfile proc3Info) :
    (liftInvTree t).play σ = t.play (fun i I ↦ σ i (.inv I)) := by
  induction t with
  | term _ => rfl
  | node I _ ih => exact ih (σ _ (.inv I))

private def liftInvPath {O : Type*} {t sub : GameTree (invitationInfo StarMember) O} :
    TreePath t sub → TreePath (liftInvTree t) (liftInvTree sub)
  | .nil t => .nil (liftInvTree t)
  | @TreePath.cons _ _ _ i I next a _ rest =>
    @TreePath.cons _ proc3Info _ i (.inv I) (fun b ↦ liftInvTree (next b)) a _ (liftInvPath rest)

private lemma liftInvPath_experience {O : Type*}
    {t sub : GameTree (invitationInfo StarMember) O}
    (q : TreePath t sub) (j : StarMember) :
    (liftInvPath q).experience j = (q.experience j).map fun m ↦ ⟨.inv m.1, m.2⟩ := by
  induction q with
  | nil _ => rfl
  | @cons k K _ a _ rest ih =>
    simp only [liftInvPath, TreePath.experience]
    by_cases hkj : k = j
    · subst hkj; simp [ih]
    · simp [hkj, ih]

private lemma liftInvTree_node_spec {O : Type*}
    (t : GameTree (invitationInfo StarMember) O)
    {i : StarMember} {I : proc3Info.InfoSet i}
    {next : proc3Info.Act I → GameTree proc3Info O}
    (p : TreePath (liftInvTree t) (.node I next)) :
    ∃ (J : (invitationInfo StarMember).InfoSet i)
      (next₀ : (invitationInfo StarMember).Act J → GameTree (invitationInfo StarMember) O)
      (q : TreePath t (.node J next₀)),
      I = .inv J ∧
      next = (fun a ↦ liftInvTree (next₀ a)) ∧
      (∀ j, p.experience j = (q.experience j).map fun m ↦ ⟨.inv m.1, m.2⟩) ∧
      (∀ σ : StrategyProfile proc3Info,
        p.FollowedBy σ ↔ q.FollowedBy (fun k K ↦ σ k (.inv K))) := by
  induction t with
  | term _ => cases p
  | @node k K next₀ ih =>
    cases p with
    | nil =>
      refine ⟨K, next₀, .nil _, rfl, rfl, fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩
    | cons a rest =>
      rcases ih a rest with ⟨J, next', q', hI, hnext, hexp, hfol⟩
      refine ⟨J, next', @TreePath.cons _ (invitationInfo StarMember) _ k K next₀ a _ q',
        hI, hnext, fun j ↦ ?_, fun σ ↦ ?_⟩
      · simp only [TreePath.experience]
        by_cases hkj : k = j
        · subst hkj; simp [hexp k]
        · simp [hkj, hexp j]
      · exact and_congr_right fun _ ↦ hfol σ

private lemma invitationTreeAux_notMem_of_always_decline {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) (j : V)
    (σ : StrategyProfile (invitationInfo V)) (hσj : σ j = fun _ ↦ ULift.up false) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (j ∈ A → j ∈ rem) → (j ∈ A → j ∈ order) →
      ∀ c : Contract v, (invitationTreeAux b order fuel hist A rem).play σ = some c →
        j ∉ c.team
  | 0, _, _, _, _, _, _, h => by simp [invitationTreeAux, GameTree.play] at h
  | _ + 1, _, A, [], hrem, _, c, h => by
    simp only [invitationTreeAux] at h
    split_ifs at h with hA
    · simp only [GameTree.play, Option.some.injEq] at h
      subst h
      rw [b.team_eq A hA]
      intro hjA
      exact List.not_mem_nil (hrem hjA)
    · simp [GameTree.play] at h
  | fuel + 1, hist, A, k :: rem, hrem, hord, c, h => by
    simp only [invitationTreeAux] at h
    by_cases hk : k ∈ A
    · rw [if_pos hk] at h
      simp only [GameTree.play] at h
      by_cases hkj : k = j
      · subst hkj
        rw [hσj] at h
        exact invitationTreeAux_notMem_of_always_decline b order k σ hσj fuel
          (false :: hist) (A \ {k}) _ (fun hmem ↦ False.elim (hmem.2 rfl))
          (fun hmem ↦ False.elim (hmem.2 rfl)) c h
      · cases hb : (σ k (hist, A, k :: rem)).down with
        | true =>
          simp only [hb] at h
          refine invitationTreeAux_notMem_of_always_decline b order j σ hσj fuel
            (true :: hist) A rem (fun hjA ↦ ?_) hord c h
          rcases List.mem_cons.mp (hrem hjA) with rfl | hjrem
          · exact False.elim (hkj rfl)
          · exact hjrem
        | false =>
          simp only [hb] at h
          refine invitationTreeAux_notMem_of_always_decline b order j σ hσj fuel
            (false :: hist) (A \ {k}) _ (fun hjA' ↦ ?_) (fun hjA' ↦ hord hjA'.1) c h
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨hord hjA'.1, hjA'⟩
    · rw [if_neg hk] at h
      refine invitationTreeAux_notMem_of_always_decline b order j σ hσj fuel
        hist A rem (fun hjA ↦ ?_) hord c h
      rcases List.mem_cons.mp (hrem hjA) with rfl | hjrem
      · exact False.elim (hk hjA)
      · exact hjrem

private noncomputable def starPair1311 : Contract starScaledProceeds where
  team := {.h, .a}
  pay
    | .h => 13
    | .a => 11
    | .b => 0
  nonempty := ⟨.h, by simp⟩
  pay_pos i hi := by rcases hi with rfl | rfl <;> norm_num
  pay_sum := by rw [finsum_pair_star (by decide), star_proceeds_ha]; norm_num
  pay_outside i hi := by cases i <;> simp at hi ⊢

private noncomputable def starFairRule : DivisionRule starScaledProceeds where
  contract S hS :=
    { team := S
      pay := shapleyShare starScaledProceeds S
      nonempty := hS
      pay_pos := fun i hi ↦ by
        rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [mem_singleton_iff.mp hi, star_shapley_singleton]; norm_num
        · rw [mem_singleton_iff.mp hi, star_shapley_singleton]; norm_num
        · rw [mem_singleton_iff.mp hi, star_shapley_singleton]; norm_num
        · rcases hi with rfl | rfl
          · rw [star_shapley_ha.1]; norm_num
          · rw [star_shapley_ha.2]; norm_num
        · rcases hi with rfl | rfl
          · rw [star_shapley_hb.1]; norm_num
          · rw [star_shapley_hb.2]; norm_num
        · rcases hi with rfl | rfl
          · rw [star_shapley_ab.1]; norm_num
          · rw [star_shapley_ab.2]; norm_num
        · cases i
          · rw [star_shapley_univ.1]; norm_num
          · rw [star_shapley_univ.2.1]; norm_num
          · rw [star_shapley_univ.2.2]; norm_num
      pay_sum := shapleyShare_sum star_proceeds_empty S
      pay_outside := fun i hi ↦ by simp [shapleyShare, dif_neg hi] }
  team_eq _ _ := rfl

private lemma starFairRule_popMono : IsRulePopMonotonic starFairRule := by
  intro T A hT hA hTA i hiT
  change shapleyShare starScaledProceeds T i ≤ shapleyShare starScaledProceeds A i
  rcases star_nonempty_cases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases star_nonempty_cases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases i <;>
    simp_all [Set.subset_def, forall_star, star_shapley_singleton,
      star_shapley_ha.1, star_shapley_ha.2, star_shapley_hb.1, star_shapley_hb.2,
      star_shapley_ab.1, star_shapley_ab.2, star_shapley_univ.1,
      star_shapley_univ.2.1, star_shapley_univ.2.2] <;>
    norm_num

private lemma invAux_path_term {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V) (c : Contract v),
      Nonempty (TreePath (invitationTreeAux b order fuel hist A rem) (.term (some c))) →
      ∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ c = b.contract T hT
  | 0, _, _, _, _, ⟨p⟩ => by cases p
  | _ + 1, _, A, [], _, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    split_ifs at p with hA
    · cases p; exact ⟨A, hA, Subset.rfl, rfl⟩
    · cases p
  | fuel + 1, hist, A, i :: rem, c, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    by_cases hi : i ∈ A
    · rw [if_pos hi] at p
      cases p with
      | cons a rest =>
        cases ha : a.down with
        | true =>
          simp only [ha] at rest
          exact invAux_path_term b order fuel (true :: hist) A rem c ⟨rest⟩
        | false =>
          simp only [ha] at rest
          rcases invAux_path_term b order fuel (false :: hist) (A \ {i}) _ c ⟨rest⟩ with
            ⟨T, hT, hTA, hEq⟩
          exact ⟨T, hT, hTA.trans sdiff_subset, hEq⟩
    · rw [if_neg hi] at p
      exact invAux_path_term b order fuel hist A rem c ⟨p⟩

open scoped Classical in
private lemma invAux_voluntaryParticipation {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) (e : V → ℝ) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (∀ j ∈ A, j ∉ rem → ∃ hA : A.Nonempty, e j < b.payOf A hA j) →
      (∀ x ∈ A, x ∈ order) →
      ∀ c : Contract v,
        (invitationTreeAux b order fuel hist A rem).play
          (fun j ↦ sincereInvitationStrategy b j (e j)) = some c →
        c.IsViable e
  | 0, _, _, _, _, _, _, h => by simp [invitationTreeAux, GameTree.play] at h
  | _ + 1, _, A, [], hacc, _, c, h => by
    simp only [invitationTreeAux] at h
    split_ifs at h with hA
    · simp only [GameTree.play, Option.some.injEq] at h
      subst h
      intro j hj
      rw [b.team_eq A hA] at hj
      rcases hacc j hj (by simp) with ⟨hA', hlt⟩
      exact hlt
    · simp [GameTree.play] at h
  | fuel + 1, hist, A, i :: rem, hacc, hord, c, h => by
    simp only [invitationTreeAux] at h
    by_cases hi : i ∈ A
    · rw [if_pos hi] at h
      have hA : A.Nonempty := ⟨i, hi⟩
      simp only [GameTree.play, sincereInvitationStrategy, dif_pos hA] at h
      by_cases hlt : e i < b.payOf A hA i
      · simp only [decide_eq_true_eq.mpr hlt] at h
        refine invAux_voluntaryParticipation b order e fuel (true :: hist) A rem ?_ hord c h
        intro j hjA hjnot
        by_cases hji : j = i
        · subst hji; exact ⟨hA, hlt⟩
        · exact hacc j hjA (by simp [hji, hjnot])
      · simp only [decide_eq_false hlt] at h
        refine invAux_voluntaryParticipation b order e fuel
          (false :: hist) (A \ {i}) _ ?_ (fun x hx ↦ hord x hx.1) c h
        intro j hjA' hjnot
        have hmem : j ∈ order.filter (· ∈ A \ {i}) := by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨hord j hjA'.1, hjA'⟩
        exact False.elim (hjnot hmem)
    · rw [if_neg hi] at h
      refine invAux_voluntaryParticipation b order e fuel hist A rem ?_ hord c h
      intro j hjA hjnot
      exact hacc j hjA (by simp [show j ≠ i from fun hEq ↦ hi (hEq ▸ hjA), hjnot])

open scoped Classical in
private lemma invAux_recruits_of_popMono {V : Type*} [Finite V] {v : Set V → ℝ}
    (b : DivisionRule v) (hb_pm : IsRulePopMonotonic b) (order : List V) (e : V → ℝ) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      A.ncard * (order.length + 1) + rem.length + 1 ≤ fuel →
      (∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ (b.contract T hT).IsViable e) →
      ((invitationTreeAux b order fuel hist A rem).play
        (fun j ↦ sincereInvitationStrategy b j (e j))).isSome
  | 0, _, _, _, hfuel, _ => by omega
  | _ + 1, _, A, [], _, ⟨T, hT, hTA, _⟩ => by
    have hA : A.Nonempty := hT.mono hTA
    simp [invitationTreeAux, dif_pos hA, GameTree.play]
  | fuel + 1, hist, A, i :: rem, hfuel, ⟨T, hT, hTA, hviab⟩ => by
    simp only [List.length_cons] at hfuel
    simp only [invitationTreeAux]
    by_cases hi : i ∈ A
    · rw [if_pos hi]
      have hA : A.Nonempty := ⟨i, hi⟩
      simp only [GameTree.play, sincereInvitationStrategy, dif_pos hA]
      by_cases hlt : e i < b.payOf A hA i
      · simp only [decide_eq_true_eq.mpr hlt]
        exact invAux_recruits_of_popMono b hb_pm order e fuel (true :: hist) A rem
          (by omega) ⟨T, hT, hTA, hviab⟩
      · simp only [decide_eq_false hlt]
        have hi_not_T : i ∉ T := by
          intro hiT
          have hpm := hb_pm T A hT hA hTA i hiT
          have hv := hviab i (by rwa [b.team_eq T hT])
          exact hlt (hv.trans_le hpm)
        have hTA' : T ⊆ A \ {i} := fun j hjT ↦ ⟨hTA hjT, fun hji ↦ hi_not_T (hji ▸ hjT)⟩
        have hcard : (A \ {i}).ncard + 1 = A.ncard := ncard_sdiff_singleton_add_one hi
        have hfilt : (order.filter (· ∈ A \ {i})).length ≤ order.length :=
          List.length_filter_le _ order
        have hfuel' : (A \ {i}).ncard * (order.length + 1) +
            (order.filter (· ∈ A \ {i})).length + 1 ≤ fuel := by
          have h1 : (A \ {i}).ncard * (order.length + 1) + (order.length + 1) =
              A.ncard * (order.length + 1) := by
            rw [← hcard, Nat.add_mul, one_mul]
          omega
        exact invAux_recruits_of_popMono b hb_pm order e fuel (false :: hist)
          (A \ {i}) (order.filter (· ∈ A \ {i})) hfuel' ⟨T, hT, hTA', hviab⟩
    · rw [if_neg hi]
      exact invAux_recruits_of_popMono b hb_pm order e fuel hist A rem
        (by omega) ⟨T, hT, hTA, hviab⟩

private noncomputable def proc3Tree :
    GameTree proc3Info (Option (Contract starScaledProceeds)) :=
  .node (i := .b) .rootB fun ab ↦
    match ab.down with
    | true => liftInvTree (invitationTree starFairRule univ [.h, .a, .b])
    | false =>
      .node (i := .h) .withdrawH fun ah ↦
        match ah.down with
        | true =>
          .node (i := .a) .withdrawA fun aa ↦
            match aa.down with
            | true => .term (some starPair1311)
            | false => .term none
        | false => .term none

private lemma proc3Tree_boundedDepth :
    proc3Tree.BoundedDepth (invitationFuel ([StarMember.h, .a, .b]) + 1) := by
  rintro ⟨b⟩
  cases b
  · rintro ⟨ah⟩
    cases ah
    · trivial
    · rintro ⟨aa⟩; cases aa <;> trivial
  · exact liftInvTree_boundedDepth (invitationTree_boundedDepth starFairRule univ [.h, .a, .b])

private lemma proc3Tree_path_spec {i : StarMember} (I : proc3Info.InfoSet i)
    {next : proc3Info.Act I → GameTree proc3Info (Option (Contract starScaledProceeds))}
    (p : TreePath proc3Tree (.node I next)) :
    match I with
    | .rootB => i = .b ∧ p.experience i = [] ∧
        next = fun ab ↦ match ab.down with
          | true => liftInvTree (invitationTree starFairRule univ [.h, .a, .b])
          | false => .node (i := .h) .withdrawH fun ah ↦ match ah.down with
            | true => .node (i := .a) .withdrawA fun aa ↦ match aa.down with
              | true => .term (some starPair1311)
              | false => .term none
            | false => .term none
    | .withdrawH => i = .h ∧ p.experience i = [] ∧
        next = fun ah ↦ match ah.down with
          | true => .node (i := .a) .withdrawA fun aa ↦ match aa.down with
            | true => .term (some starPair1311)
            | false => .term none
          | false => .term none
    | .withdrawA => i = .a ∧ p.experience i = [] ∧
        next = fun aa ↦ match aa.down with
          | true => .term (some starPair1311)
          | false => .term none
    | .inv J =>
        ∃ (next₀ : (invitationInfo StarMember).Act J →
            GameTree (invitationInfo StarMember) (Option (Contract starScaledProceeds)))
          (q : TreePath (invitationTree starFairRule univ [.h, .a, .b]) (.node (i := i) J next₀)),
          next = (fun a ↦ liftInvTree (next₀ a)) ∧
          (∀ j, p.experience j =
            (if h : StarMember.b = j then [h ▸ (⟨.rootB, ULift.up true⟩ : OwnMove proc3Info .b)]
              else []) ++ (q.experience j).map fun m ↦ ⟨.inv m.1, m.2⟩) ∧
          (∀ σ : StrategyProfile proc3Info,
            p.FollowedBy σ → q.FollowedBy (fun k K ↦ σ k (.inv K))) := by
  cases p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a r =>
    rcases a with ⟨ba⟩
    cases ba with
    | true =>
      rcases liftInvTree_node_spec _ r with ⟨J, nx₀, q, hI, hnx, hexp, hfol⟩
      subst hI
      refine ⟨nx₀, q, hnx, fun j ↦ ?_, fun σ hσ ↦ (hfol σ).mp hσ.2⟩
      simp only [TreePath.experience, hexp j]
      split_ifs <;> rfl
    | false =>
      cases r with
      | nil => exact ⟨rfl, by simp [TreePath.experience], rfl⟩
      | cons b r' =>
        rcases b with ⟨bb⟩
        cases bb with
        | false => cases r'
        | true =>
          cases r' with
          | nil => exact ⟨rfl, by simp [TreePath.experience], rfl⟩
          | cons c r'' => rcases c with ⟨bc⟩; cases bc <;> cases r''

private lemma proc3Tree_perfectRecall : proc3Tree.PerfectRecall := by
  intro i I next₁ next₂ p₁ p₂
  have h1 := proc3Tree_path_spec I p₁
  have h2 := proc3Tree_path_spec I p₂
  cases I with
  | rootB => rw [h1.2.1, h2.2.1]
  | withdrawH => rw [h1.2.1, h2.2.1]
  | withdrawA => rw [h1.2.1, h2.2.1]
  | inv J =>
    rcases h1 with ⟨_, q₁, _, hexp₁, _⟩
    rcases h2 with ⟨_, q₂, _, hexp₂, _⟩
    rw [hexp₁ i, hexp₂ i, invitationTree_perfectRecall starFairRule univ [.h, .a, .b] J q₁ q₂]

private noncomputable def proc3Prescribed (i : StarMember) (t : ℝ) : Strategy proc3Info i
  | .rootB => open scoped Classical in ULift.up (decide (t < 35))
  | .withdrawH => open scoped Classical in ULift.up (decide (t < 13))
  | .withdrawA => open scoped Classical in ULift.up (decide (t < 11))
  | .inv J => sincereInvitationStrategy starFairRule i t J

private noncomputable abbrev proc3Protocol : Protocol.{0, 0} StarMember starScaledProceeds where
  info := proc3Info
  tree := proc3Tree
  finite_depth := ⟨invitationFuel [.h, .a, .b] + 1, proc3Tree_boundedDepth⟩
  perfect_recall := proc3Tree_perfectRecall

private noncomputable def proc3 : Procedure.{0, 0} StarMember starScaledProceeds where
  protocol := proc3Protocol
  prescribed := proc3Prescribed

private lemma proc3_isOSP : IsOSPProcedure proc3 := by
  classical
  set Mfair := invitationsProcedure starFairRule univ [.h, .a, .b]
  have hfair_osp : ∀ i t,
      IsObviouslyDominant Mfair.protocol (sincereInvitationStrategy starFairRule i t) t :=
    fun i t ↦ invitationTree_sincere_obviouslyDominant starFairRule starFairRule_popMono
      univ [.h, .a, .b] (fun x _ ↦ by cases x <;> simp) i t
  have hfair_vp : ∀ e c,
      Mfair.protocol.tree.play (fun j ↦ sincereInvitationStrategy starFairRule j (e j)) = some c →
      c.IsViable e := by
    intro e c hc
    refine invAux_voluntaryParticipation starFairRule [.h, .a, .b] e
      (invitationFuel [.h, .a, .b]) [] univ _ (fun j _ hjnot ↦ ?_)
      (fun x _ ↦ by cases x <;> simp) c hc
    have : j ∈ List.filter (fun x ↦ @decide (x ∈ (univ : Set StarMember))
        (Classical.propDecidable _)) [.h, .a, .b] := by
      cases j <;> simp
    exact False.elim (hjnot this)
  have hfair_menu : Mfair.menu ⊆ starFairRule.fullMenu := by
    intro c hc
    rcases invAux_path_term starFairRule [.h, .a, .b] (invitationFuel [.h, .a, .b])
        [] univ _ c hc with ⟨T, hT, _, hEq⟩
    exact ⟨T, hT, hEq⟩
  refine ⟨fun i t _ ↦ ?_, fun e _ c hc ↦ ?_⟩
  · refine (isObviouslyDominant_iff_forall proc3Protocol (proc3Prescribed i t) t).mpr ?_
    intro σi' I hdep next₁ next₂ ⟨p₁⟩ ⟨p₂⟩ σ₁ σ₂ hσ₁ hσ₂
    dsimp only [proc3Protocol] at *
    have hact_ne : proc3Prescribed i t I ≠ σi' I := hdep.1
    cases I with
    | rootB =>
      have hs1 := proc3Tree_path_spec .rootB p₁
      have hs2 := proc3Tree_path_spec .rootB p₂
      rcases hs1 with ⟨hi, _, hnx1⟩
      rcases hs2 with ⟨_, _, hnx2⟩
      subst hi; subst hnx1; subst hnx2
      have hwd_zero : ∀ σ : StrategyProfile proc3Info,
          σ .b .rootB = ULift.up false →
          memberPayoff (GameTree.play σ proc3Tree) .b t = 0 := by
        intro σ hσb
        simp only [proc3Tree, GameTree.play, hσb]
        cases (σ .h .withdrawH).down <;> simp only [GameTree.play]
        · simp [memberPayoff]
        · cases (σ .a .withdrawA).down <;> simp only [GameTree.play]
          · simp [memberPayoff]
          · simp [memberPayoff, starPair1311]
      by_cases hlt : t < 35
      · have h1 : σ₁ .b .rootB = ULift.up true := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .b .rootB = ULift.up false := by
          rw [hσ₂]
          cases hv : (σi' .rootB).down with
          | false => exact ULift.ext _ _ hv
          | true => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        change memberPayoff (GameTree.play σ₂ proc3Tree) .b t ≤
          memberPayoff (GameTree.play σ₁ proc3Tree) .b t
        rw [hwd_zero σ₂ h2]
        simp only [proc3Tree, GameTree.play, h1, liftInvTree_play]
        let τ : StrategyProfile (invitationInfo StarMember) := fun k K ↦ σ₁ k (.inv K)
        have hτb : τ .b = sincereInvitationStrategy starFairRule .b t := by
          funext K; change σ₁ .b (.inv K) = _; rw [hσ₁]; rfl
        have hwd := osp_implies_weakDominant Mfair.protocol
          (sincereInvitationStrategy starFairRule .b t) t (hfair_osp .b t)
          (fun _ ↦ ULift.up false) τ
        dsimp only [Mfair, invitationsProcedure] at hwd
        have h0 : ∀ (d : DecidableEq StarMember),
            memberPayoff ((invitationTree starFairRule univ [.h, .a, .b]).play
              (@Function.update StarMember _ d τ .b (fun _ ↦ ULift.up false))) .b t = 0 := by
          intro d
          cases ho : (invitationTree starFairRule univ [.h, .a, .b]).play
              (@Function.update StarMember _ d τ .b (fun _ ↦ ULift.up false)) with
          | none => simp [memberPayoff]
          | some c =>
            have hnot := invitationTreeAux_notMem_of_always_decline starFairRule [.h, .a, .b]
              .b (@Function.update StarMember _ d τ .b (fun _ ↦ ULift.up false))
              (by simp [Function.update]; rfl) (invitationFuel [.h, .a, .b]) [] univ _
              (fun _ ↦ by simp) (fun _ ↦ by simp) c ho
            simp [memberPayoff, if_neg hnot]
        have h1eq : ∀ (d : DecidableEq StarMember),
            @Function.update StarMember _ d τ .b
              (sincereInvitationStrategy starFairRule .b t) = τ := by
          intro d; funext k; by_cases hkb : k = .b
          · subst hkb; simp only [Function.update_self]; exact hτb.symm
          · simp only [Function.update_of_ne hkb]
        rw [h0, h1eq] at hwd
        exact hwd
      · have h1 : σ₁ .b .rootB = ULift.up false := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_false hlt]
        have h2 : σ₂ .b .rootB = ULift.up true := by
          rw [hσ₂]
          cases hv : (σi' .rootB).down with
          | true => exact ULift.ext _ _ hv
          | false => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        change memberPayoff (GameTree.play σ₂ proc3Tree) .b t ≤
          memberPayoff (GameTree.play σ₁ proc3Tree) .b t
        rw [hwd_zero σ₁ h1]
        simp only [proc3Tree, GameTree.play, h2, liftInvTree_play]
        cases ho : (invitationTree starFairRule univ [.h, .a, .b]).play
            (fun k K ↦ σ₂ k (.inv K)) with
        | none => simp [memberPayoff]
        | some c =>
          have hc_mem : c ∈ Mfair.menu := by
            have hp := play_mem_path (invitationTree starFairRule univ [.h, .a, .b])
              (fun k K ↦ σ₂ k (.inv K))
            rw [ho] at hp
            exact hp
          rcases hfair_menu hc_mem with ⟨S, hS, rfl⟩
          by_cases hbS : StarMember.b ∈ S
          · have hbS' : StarMember.b ∈ (starFairRule.contract S hS).team := hbS
            simp only [memberPayoff, if_pos hbS']
            change shapleyShare starScaledProceeds S .b - t ≤ 0
            have hle31 : shapleyShare starScaledProceeds S .b ≤ 31 := by
              rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp at hbS
              · simp at hbS
              · rw [star_shapley_singleton]; norm_num
              · simp at hbS
              · rw [star_shapley_hb.2]; norm_num
              · rw [star_shapley_ab.2]; norm_num
              · rw [star_shapley_univ.2.2]
            linarith
          · have hbS' : StarMember.b ∉ (starFairRule.contract S hS).team := hbS
            simp only [memberPayoff, if_neg hbS', le_rfl]
    | withdrawH =>
      rcases proc3Tree_path_spec .withdrawH p₁ with ⟨hi, _, hnx1⟩
      rcases proc3Tree_path_spec .withdrawH p₂ with ⟨_, _, hnx2⟩
      subst hi; subst hnx1; subst hnx2
      by_cases hlt : t < 13
      · have h1 : σ₁ .h .withdrawH = ULift.up true := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .h .withdrawH = ULift.up false := by
          rw [hσ₂]
          cases hv : (σi' .withdrawH).down with
          | false => exact ULift.ext _ _ hv
          | true => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        simp only [GameTree.play, h1, h2]
        cases (σ₁ .a .withdrawA).down
        · simp [GameTree.play, memberPayoff]
        · simp [GameTree.play, memberPayoff, starPair1311]; linarith
      · have h1 : σ₁ .h .withdrawH = ULift.up false := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_false hlt]
        have h2 : σ₂ .h .withdrawH = ULift.up true := by
          rw [hσ₂]
          cases hv : (σi' .withdrawH).down with
          | true => exact ULift.ext _ _ hv
          | false => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        simp only [GameTree.play, h1, h2]
        cases (σ₂ .a .withdrawA).down
        · simp [GameTree.play, memberPayoff]
        · simp [GameTree.play, memberPayoff, starPair1311]; linarith
    | withdrawA =>
      rcases proc3Tree_path_spec .withdrawA p₁ with ⟨hi, _, hnx1⟩
      rcases proc3Tree_path_spec .withdrawA p₂ with ⟨_, _, hnx2⟩
      subst hi; subst hnx1; subst hnx2
      by_cases hlt : t < 11
      · have h1 : σ₁ .a .withdrawA = ULift.up true := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_true_eq.mpr hlt]
        have h2 : σ₂ .a .withdrawA = ULift.up false := by
          rw [hσ₂]
          cases hv : (σi' .withdrawA).down with
          | false => exact ULift.ext _ _ hv
          | true => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        simp [GameTree.play, h1, h2, memberPayoff, starPair1311]; linarith
      · have h1 : σ₁ .a .withdrawA = ULift.up false := by
          rw [hσ₁]; simp [proc3Prescribed, decide_eq_false hlt]
        have h2 : σ₂ .a .withdrawA = ULift.up true := by
          rw [hσ₂]
          cases hv : (σi' .withdrawA).down with
          | true => exact ULift.ext _ _ hv
          | false => exfalso; apply hact_ne; rw [← hσ₁, h1]; exact ULift.ext _ _ hv.symm
        simp [GameTree.play, h1, h2, memberPayoff, starPair1311]; linarith
    | inv J =>
      rcases proc3Tree_path_spec (.inv J) p₁ with ⟨nx₁, q₁, hnx₁, _, _⟩
      rcases proc3Tree_path_spec (.inv J) p₂ with ⟨nx₂, q₂, hnx₂, _, _⟩
      subst hnx₁; subst hnx₂
      let J' : (invitationInfo StarMember).InfoSet i := J
      let τi' : Strategy (invitationInfo StarMember) i := fun K ↦ σi' (.inv K)
      have hdep_fair : IsEarliestDeparture Mfair.protocol.tree
          (sincereInvitationStrategy starFairRule i t) τi' J' := by
        refine ⟨hact_ne, ?_, ?_, ?_⟩
        · rcases hdep.2.1 with ⟨σ, nx, p, hσi, hp⟩
          rcases proc3Tree_path_spec (.inv J) p with ⟨nx₀, q, _, _, hfol⟩
          refine ⟨fun k K ↦ σ k (.inv K), nx₀, q, ?_, hfol σ hp⟩
          funext K; change σ i (.inv K) = _; rw [hσi]; rfl
        · rcases hdep.2.2.1 with ⟨σ, nx, p, hσi, hp⟩
          rcases proc3Tree_path_spec (.inv J) p with ⟨nx₀, q, _, _, hfol⟩
          refine ⟨fun k K ↦ σ k (.inv K), nx₀, q, ?_, hfol σ hp⟩
          funext K; change σ i (.inv K) = _; rw [hσi]
        · intro nx₀ q m hm
          dsimp only [Mfair, invitationsProcedure] at nx₀ q m hm
          let hlift_p : TreePath proc3Tree (liftInvTree (.node (I := J') nx₀)) := by
            refine @TreePath.cons _ proc3Info _ .b .rootB _ (ULift.up true) _ ?_
            exact liftInvPath q
          have hm_mem : (⟨.inv m.1, m.2⟩ : OwnMove proc3Info i) ∈ hlift_p.experience i := by
            simp only [hlift_p, TreePath.experience]
            split_ifs
            · exact List.mem_cons_of_mem _ (by
                rw [liftInvPath_experience]; exact List.mem_map_of_mem hm)
            · rw [liftInvPath_experience]; exact List.mem_map_of_mem hm
          exact hdep.2.2.2 _ hlift_p ⟨.inv m.1, m.2⟩ hm_mem
      have hle := (isObviouslyDominant_iff_forall Mfair.protocol
        (sincereInvitationStrategy starFairRule i t) t).mp (hfair_osp i t)
        τi' J' hdep_fair nx₁ nx₂ ⟨q₁⟩ ⟨q₂⟩ (fun k K ↦ σ₁ k (.inv K)) (fun k K ↦ σ₂ k (.inv K))
        (by funext K; rw [hσ₁]; rfl)
        (by funext K; rw [hσ₂])
      change memberPayoff ((liftInvTree (.node (I := J') nx₂)).play σ₂) i t ≤
        memberPayoff ((liftInvTree (.node (I := J') nx₁)).play σ₁) i t
      rw [liftInvTree_play, liftInvTree_play]
      exact hle
  · -- Voluntary participation
    simp only [prescribedOutcome, proc3, proc3Protocol, proc3Tree, proc3Prescribed,
      GameTree.play] at hc
    by_cases hb : e .b < 35
    · simp only [decide_eq_true_eq.mpr hb, liftInvTree_play] at hc
      exact hfair_vp e c hc
    · simp only [decide_eq_false hb, GameTree.play, proc3Prescribed] at hc
      by_cases hh : e .h < 13
      · simp only [decide_eq_true_eq.mpr hh, GameTree.play, proc3Prescribed] at hc
        by_cases ha : e .a < 11
        · simp only [decide_eq_true_eq.mpr ha, GameTree.play, Option.some.injEq] at hc
          subst hc; intro j hj; rcases hj with rfl | rfl <;> assumption
        · simp only [decide_eq_false ha, GameTree.play] at hc; cases hc
      · simp only [decide_eq_false hh, GameTree.play] at hc; cases hc

private lemma pair_essential_of_gt_three {v : Set StarMember → ℝ}
    (hsolo : ∀ x : StarMember, v {x} = 3)
    {menu : Set (Contract v)} {c : Contract v} (hc_mem : c ∈ menu)
    (hc_team : c.team = {.h, .a}) (hh : 3 < c.pay .h) (ha : 3 < c.pay .a) :
    IsEssential menu c := by
  refine ⟨hc_mem, fun _ ↦ 3, fun _ ↦ by norm_num, ?_, ?_⟩
  · intro i hi
    rw [hc_team] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro T hT_ne hT_sub c' _ hc'_team hviab
    rw [hc_team] at hT_sub
    have hT_cases : T = {.h} ∨ T = {.a} := by
      rcases star_nonempty_cases hT_ne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; have : StarMember.b ∈ ({StarMember.h, .a} : Set StarMember) :=
          hT_sub.1 (mem_singleton StarMember.b); simp at this
      · exact False.elim (hT_sub.2 Subset.rfl)
      · exfalso; have : StarMember.b ∈ ({StarMember.h, .a} : Set StarMember) :=
          hT_sub.1 (by simp); simp at this
      · exfalso; have : StarMember.b ∈ ({StarMember.h, .a} : Set StarMember) :=
          hT_sub.1 (by simp); simp at this
      · exfalso; have : StarMember.b ∈ ({StarMember.h, .a} : Set StarMember) :=
          hT_sub.1 (mem_univ StarMember.b); simp at this
    rcases hT_cases with rfl | rfl
    · have hsum := c'.pay_sum
      rw [hc'_team, finsum_mem_singleton, hsolo] at hsum
      have hlt := hviab .h (hc'_team ▸ mem_singleton StarMember.h)
      linarith
    · have hsum := c'.pay_sum
      rw [hc'_team, finsum_mem_singleton, hsolo] at hsum
      have hlt := hviab .a (hc'_team ▸ mem_singleton StarMember.a)
      linarith

/-- **Appendix B.3 multi-division examples** (`propSeveralDivisionsSpec`). -/
theorem prop_several_divisions :
    (potential missingLinkProceeds univ = 18) ∧
    (∃ M : Procedure.{0, 0} StarMember missingLinkProceeds,
      IsOSPProcedure M ∧ IsReliable M ∧ IsLeast (stoppingCosts M) 18 ∧
      ∃ c₁ c₂ : Contract missingLinkProceeds, c₁ ∈ M.menu ∧ c₂ ∈ M.menu ∧
        ¬ IsEssential M.menu c₁ ∧ IsEssential M.menu c₂ ∧
        c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 21 ∧ c₂.pay .h = 12) ∧
    (∃ M : Procedure.{0, 0} StarMember missingLinkProceeds,
      IsOSPProcedure M ∧ ¬ IsReliable M ∧ IsLeast (stoppingCosts M) 17 ∧
      IsLeast {s : ℝ | ∃ e : StarMember → ℝ,
        IsPlan e ∧ (∀ c ∈ M.menu, BlocksContract e c) ∧ s = ∑ᶠ i : StarMember, e i} 19 ∧
      ∃ c₁ c₂ : Contract missingLinkProceeds, c₁ ∈ M.menu ∧ c₂ ∈ M.menu ∧
        c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 13 ∧ c₂.pay .h = 11) ∧
    (∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
      IsOSPProcedure M ∧ ¬ IsReliable M ∧ IsLeast (stoppingCosts M) 46 ∧
      ∃ c₁ c₂ : Contract starScaledProceeds,
        IsEssential M.menu c₁ ∧ IsEssential M.menu c₂ ∧
        c₁.team = {.h, .a} ∧ c₂.team = {.h, .a} ∧ c₁.pay .h = 12 ∧ c₂.pay .h = 13) := by
  refine ⟨missingLink_potential_univ, ?_, ?_, ?_⟩
  · -- Procedure 1: (21, 3) and (12, 12) on missingLinkProceeds, reliable and optimal (18)
    let M₁ := twoBranchProc 21 3 12 12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    let c₁ := mlPairContract 21 3 (by norm_num) (by norm_num) (by norm_num)
    let c₂ := mlPairContract 12 12 (by norm_num) (by norm_num) (by norm_num)
    have hmenu : M₁.menu = {c₁, c₂, mlSoloContract .b, mlSoloContract .h, mlSoloContract .a} :=
      twoBranchProc_menu 21 3 12 12 _ _ _ _ _ _
    have hnone_iff : ∀ e, prescribedOutcome M₁ e = none ↔
        3 ≤ e .b ∧ 3 ≤ e .h ∧ 3 ≤ e .a ∧ (12 ≤ e .h ∨ 12 ≤ e .a) :=
      twoBranchProc_none_iff 21 3 12 12 _ _ _ _ _ _ (by norm_num) (by norm_num)
    refine ⟨M₁, twoBranchProc_isOSP 21 3 12 12 _ _ _ _ _ _ (by norm_num), ?_, ?_,
      c₁, c₂, by rw [hmenu]; simp, by rw [hmenu]; simp, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · -- IsReliable M₁
      intro e _ ⟨c, hc_mem, hc_viab⟩
      rw [Option.isSome_iff_ne_none]
      intro hnone
      obtain ⟨hb, hh, ha, hha⟩ := (hnone_iff e).mp hnone
      rw [hmenu] at hc_mem
      rcases hc_mem with rfl | rfl | rfl | rfl | rfl
      · have h := hc_viab .a (by simp [c₁, mlPairContract])
        simp only [c₁, mlPairContract] at h; linarith
      · have h1 := hc_viab .h (by simp [c₂, mlPairContract])
        have h2 := hc_viab .a (by simp [c₂, mlPairContract])
        simp only [c₂, mlPairContract] at h1 h2
        rcases hha with h | h <;> linarith
      · have h := hc_viab .b (by simp [mlSoloContract])
        simp only [mlSoloContract, ↓reduceIte] at h; linarith
      · have h := hc_viab .h (by simp [mlSoloContract])
        simp only [mlSoloContract, ↓reduceIte] at h; linarith
      · have h := hc_viab .a (by simp [mlSoloContract])
        simp only [mlSoloContract, ↓reduceIte] at h; linarith
    · -- IsLeast (stoppingCosts M₁) 18
      refine ⟨⟨fun | .h => 12 | .a => 3 | .b => 3, fun i ↦ by cases i <;> norm_num,
        (hnone_iff _).mpr (by norm_num), by rw [finsum_star]; norm_num⟩, ?_⟩
      rintro _ ⟨e, _, hnone, rfl⟩
      obtain ⟨hb, hh, ha, hha⟩ := (hnone_iff e).mp hnone
      rw [finsum_star]
      rcases hha with h | h <;> linarith
    · -- ¬ IsEssential M₁.menu c₁
      rintro ⟨_, e, _, hviab, hblk⟩
      have hsub : ({StarMember.a} : Set StarMember) ⊂ {.h, .a} :=
        ⟨by simp, fun h ↦ by
          have : StarMember.h ∈ ({StarMember.a} : Set StarMember) := h (by simp); simp at this⟩
      have hca_mem : mlSoloContract .a ∈ M₁.menu := by rw [hmenu]; simp
      refine hblk {.a} (singleton_nonempty StarMember.a) hsub (mlSoloContract .a) hca_mem rfl ?_
      intro i hi
      rw [mem_singleton_iff.mp hi]
      have ha_lt := hviab .a (by simp [c₁, mlPairContract])
      simpa [c₁, mlPairContract, mlSoloContract] using ha_lt
    · -- IsEssential M₁.menu c₂
      exact pair_essential_of_gt_three missingLink_proceeds_singleton
        (by rw [hmenu]; simp) rfl (by norm_num [c₂, mlPairContract])
        (by norm_num [c₂, mlPairContract])
  · -- Procedure 2: (13, 11) and (11, 13) on missingLinkProceeds, unreliable, R=17 vs blocking 19
    let M₂ := twoBranchProc 13 11 11 13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    let c₁ := mlPairContract 13 11 (by norm_num) (by norm_num) (by norm_num)
    let c₂ := mlPairContract 11 13 (by norm_num) (by norm_num) (by norm_num)
    have hmenu : M₂.menu = {c₁, c₂, mlSoloContract .b, mlSoloContract .h, mlSoloContract .a} :=
      twoBranchProc_menu 13 11 11 13 _ _ _ _ _ _
    have hnone_iff : ∀ e, prescribedOutcome M₂ e = none ↔
        3 ≤ e .b ∧ 3 ≤ e .h ∧ 3 ≤ e .a ∧ (11 ≤ e .h ∨ 13 ≤ e .a) :=
      twoBranchProc_none_iff 13 11 11 13 _ _ _ _ _ _ (by norm_num) (by norm_num)
    refine ⟨M₂, twoBranchProc_isOSP 13 11 11 13 _ _ _ _ _ _ (by norm_num), ?_, ?_, ?_,
      c₁, c₂, by rw [hmenu]; simp, by rw [hmenu]; simp, rfl, rfl, rfl, rfl⟩
    · -- ¬ IsReliable M₂
      intro hRel
      let e : StarMember → ℝ := fun | .h => 11 | .a => 3 | .b => 3
      have hviab : c₁.IsViable e := fun i hi ↦ by
        rcases hi with rfl | rfl <;> norm_num [e, c₁, mlPairContract]
      have hsome := hRel e (fun i ↦ by cases i <;> norm_num [e])
        ⟨c₁, by rw [hmenu]; simp, hviab⟩
      have hnone : prescribedOutcome M₂ e = none := (hnone_iff e).mpr (by norm_num [e])
      rw [hnone] at hsome
      simp at hsome
    · -- IsLeast (stoppingCosts M₂) 17
      refine ⟨⟨fun | .h => 11 | .a => 3 | .b => 3, fun i ↦ by cases i <;> norm_num,
        (hnone_iff _).mpr (by norm_num), by rw [finsum_star]; norm_num⟩, ?_⟩
      rintro _ ⟨e, _, hnone, rfl⟩
      obtain ⟨hb, hh, ha, hha⟩ := (hnone_iff e).mp hnone
      rw [finsum_star]
      rcases hha with h | h <;> linarith
    · -- IsLeast (blocking every menu contract) 19
      refine ⟨?_, ?_⟩
      · refine ⟨fun | .h => 13 | .a => 3 | .b => 3, fun i ↦ by cases i <;> norm_num, ?_,
          by rw [finsum_star]; norm_num⟩
        intro c hc hviab
        rw [hmenu] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · have h := hviab .h (by simp [c₁, mlPairContract]); norm_num [c₁, mlPairContract] at h
        · have h := hviab .h (by simp [c₂, mlPairContract]); norm_num [c₂, mlPairContract] at h
        · have h := hviab .b (by simp [mlSoloContract]); norm_num [mlSoloContract] at h
        · have h := hviab .h (by simp [mlSoloContract]); norm_num [mlSoloContract] at h
        · have h := hviab .a (by simp [mlSoloContract]); norm_num [mlSoloContract] at h
      · rintro _ ⟨e, _, hblk, rfl⟩
        have hb : 3 ≤ e .b := by
          by_contra hlt; push Not at hlt
          refine hblk (mlSoloContract .b) (by rw [hmenu]; simp) fun i hi ↦ ?_
          rw [mem_singleton_iff.mp hi]; simpa [mlSoloContract] using hlt
        have hh : 3 ≤ e .h := by
          by_contra hlt; push Not at hlt
          refine hblk (mlSoloContract .h) (by rw [hmenu]; simp) fun i hi ↦ ?_
          rw [mem_singleton_iff.mp hi]; simpa [mlSoloContract] using hlt
        have ha : 3 ≤ e .a := by
          by_contra hlt; push Not at hlt
          refine hblk (mlSoloContract .a) (by rw [hmenu]; simp) fun i hi ↦ ?_
          rw [mem_singleton_iff.mp hi]; simpa [mlSoloContract] using hlt
        have h1 : 13 ≤ e .h ∨ 11 ≤ e .a := by
          by_contra hlt; push Not at hlt
          refine hblk c₁ (by rw [hmenu]; simp) fun i hi ↦ ?_
          rcases hi with rfl | rfl <;> [exact hlt.1; exact hlt.2]
        have h2 : 11 ≤ e .h ∨ 13 ≤ e .a := by
          by_contra hlt; push Not at hlt
          refine hblk c₂ (by rw [hmenu]; simp) fun i hi ↦ ?_
          rcases hi with rfl | rfl <;> [exact hlt.1; exact hlt.2]
        rw [finsum_star]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · -- Procedure 3: unreliable optimal (46) on starScaledProceeds with (12, 12) and (13, 11)
    have hfair_vp : ∀ e c,
        (invitationTree starFairRule univ [.h, .a, .b]).play
          (fun j ↦ sincereInvitationStrategy starFairRule j (e j)) = some c →
        c.IsViable e := by
      intro e c hc
      refine invAux_voluntaryParticipation starFairRule [.h, .a, .b] e
        (invitationFuel [.h, .a, .b]) [] univ _ (fun j _ hjnot ↦ ?_)
        (fun x _ ↦ by cases x <;> simp) c hc
      have : j ∈ List.filter (fun x ↦ @decide (x ∈ (univ : Set StarMember))
          (Classical.propDecidable _)) [.h, .a, .b] := by
        cases j <;> simp
      exact False.elim (hjnot this)
    have hfair_menu : ∀ c,
        Nonempty (TreePath (invitationTree starFairRule univ [.h, .a, .b]) (.term (some c))) →
        c ∈ starFairRule.fullMenu := by
      intro c hc
      rcases invAux_path_term starFairRule [.h, .a, .b] (invitationFuel [.h, .a, .b])
          [] univ _ c hc with ⟨T, hT, _, hEq⟩
      exact ⟨T, hT, hEq⟩
    have hfair_rec : ∀ e (T : Set StarMember) (hT : T.Nonempty),
        (starFairRule.contract T hT).IsViable e →
        ((invitationTree starFairRule univ [.h, .a, .b]).play
          (fun j ↦ sincereInvitationStrategy starFairRule j (e j))).isSome := by
      intro e T hT hviab
      refine invAux_recruits_of_popMono starFairRule starFairRule_popMono [.h, .a, .b] e
        (invitationFuel [.h, .a, .b]) [] univ _ ?_ ⟨T, hT, subset_univ T, hviab⟩
      have hfilt := List.length_filter_le
        (fun x ↦ @decide (x ∈ (univ : Set StarMember)) (Classical.propDecidable _)) [.h, .a, .b]
      rw [ncard_univ_star, invitationFuel]
      simp only [List.length_cons, List.length_nil] at hfilt ⊢
      omega
    have hfair_eval : ∀ e : StarMember → ℝ, e .b < 35 →
        prescribedOutcome proc3 e =
          (invitationTree starFairRule univ [.h, .a, .b]).play
            (fun j ↦ sincereInvitationStrategy starFairRule j (e j)) := by
      intro e hb
      classical
      simp only [prescribedOutcome, proc3, proc3Protocol, proc3Tree, proc3Prescribed,
        GameTree.play, decide_eq_true_eq.mpr hb, liftInvTree_play]
    let c1212 : Contract starScaledProceeds := starFairRule.contract {.h, .a} ⟨.h, by simp⟩
    have hc1212_mem : c1212 ∈ proc3.menu := by
      let e3331 : StarMember → ℝ := fun | .h => 3 | .a => 3 | .b => 31
      have hviab : c1212.IsViable e3331 := fun i hi ↦ by
        rcases hi with rfl | rfl
        · change (3 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .h
          rw [star_shapley_ha.1]; norm_num
        · change (3 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .a
          rw [star_shapley_ha.2]; norm_num
      have hsome := hfair_rec e3331 {.h, .a} ⟨.h, by simp⟩ hviab
      rcases Option.isSome_iff_exists.mp hsome with ⟨c, hc⟩
      have hc_full : c ∈ starFairRule.fullMenu := by
        apply hfair_menu
        have hp := play_mem_path (invitationTree starFairRule univ [.h, .a, .b])
          (fun j ↦ sincereInvitationStrategy starFairRule j (e3331 j))
        rwa [hc] at hp
      rcases hc_full with ⟨S, hS, rfl⟩
      have hcv : (starFairRule.contract S hS).IsViable e3331 := hfair_vp e3331 _ hc
      have hSeq : S = {.h, .a} := by
        rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := hcv .h (by simp [starFairRule])
          simp [starFairRule, star_shapley_singleton, e3331] at h
        · have h := hcv .a (by simp [starFairRule])
          simp [starFairRule, star_shapley_singleton, e3331] at h
        · have h := hcv .b (by simp [starFairRule])
          simp [starFairRule, star_shapley_singleton, e3331] at h; linarith
        · rfl
        · have h := hcv .b (by simp [starFairRule])
          simp [starFairRule, star_shapley_hb.2, e3331] at h; linarith
        · have h := hcv .a (by simp [starFairRule])
          simp [starFairRule, star_shapley_ab.1, e3331] at h
        · have h := hcv .b (mem_univ _)
          simp [starFairRule, star_shapley_univ.2.2, e3331] at h
      subst hSeq
      have hproc_eq : prescribedOutcome proc3 e3331 = some c1212 := by
        rw [hfair_eval e3331 (by norm_num [e3331])]; exact hc
      have hp := play_mem_path proc3.protocol.tree (fun j ↦ proc3.prescribed j (e3331 j))
      change Nonempty (TreePath proc3.protocol.tree (.term (prescribedOutcome proc3 e3331))) at hp
      rwa [hproc_eq] at hp
    have hc1311_mem : starPair1311 ∈ proc3.menu := by
      change Nonempty (TreePath proc3Tree (.term (some starPair1311)))
      refine ⟨.cons (ULift.up false) ?_⟩
      refine .cons (ULift.up true) ?_
      refine .cons (ULift.up true) ?_
      exact .nil _
    refine ⟨proc3, proc3_isOSP, ?_, ?_, c1212, starPair1311, ?_, ?_, rfl, rfl,
      star_shapley_ha.1, rfl⟩
    · -- ¬ IsReliable proc3
      intro hRel
      let e : StarMember → ℝ := fun | .h => 0 | .a => 11 | .b => 35
      have he : IsPlan e := fun i ↦ by cases i <;> norm_num [e]
      have hviab : c1212.IsViable e := fun i hi ↦ by
        rcases hi with rfl | rfl
        · change (0 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .h
          rw [star_shapley_ha.1]; norm_num
        · change (11 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .a
          rw [star_shapley_ha.2]; norm_num
      have hsome := hRel e he ⟨c1212, hc1212_mem, hviab⟩
      have hnone : prescribedOutcome proc3 e = none := by
        classical
        simp [prescribedOutcome, proc3, proc3Protocol, proc3Tree, proc3Prescribed,
          GameTree.play, e]
      rw [hnone] at hsome
      simp at hsome
    · -- IsLeast (stoppingCosts proc3) 46
      refine ⟨?_, ?_⟩
      · let e40 : StarMember → ℝ := fun | .h => 40 | .a => 3 | .b => 3
        have he40 : IsPlan e40 := fun i ↦ by cases i <;> norm_num [e40]
        refine ⟨e40, he40, ?_, by rw [finsum_star]; norm_num [e40]⟩
        rw [hfair_eval e40 (by norm_num [e40])]
        cases ho : (invitationTree starFairRule univ [.h, .a, .b]).play
            (fun j ↦ sincereInvitationStrategy starFairRule j (e40 j)) with
        | none => rfl
        | some c =>
          exfalso
          have hc_full : c ∈ starFairRule.fullMenu := by
            apply hfair_menu
            have hp := play_mem_path (invitationTree starFairRule univ [.h, .a, .b])
              (fun j ↦ sincereInvitationStrategy starFairRule j (e40 j))
            rwa [ho] at hp
          rcases hc_full with ⟨S, hS, rfl⟩
          have hcv := hfair_vp e40 _ ho
          rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h := hcv .h (by simp [starFairRule])
            simp [starFairRule, star_shapley_singleton, e40] at h; linarith
          · have h := hcv .a (by simp [starFairRule])
            simp [starFairRule, star_shapley_singleton, e40] at h
          · have h := hcv .b (by simp [starFairRule])
            simp [starFairRule, star_shapley_singleton, e40] at h
          · have h := hcv .h (by simp [starFairRule])
            simp [starFairRule, star_shapley_ha.1, e40] at h; linarith
          · have h := hcv .h (by simp [starFairRule])
            simp [starFairRule, star_shapley_hb.1, e40] at h; linarith
          · have h := hcv .a (by simp [starFairRule])
            simp [starFairRule, star_shapley_ab.1, e40] at h
          · have h := hcv .h (mem_univ _)
            simp [starFairRule, star_shapley_univ.1, e40] at h
      · rintro _ ⟨e, he, hnone, rfl⟩
        rw [finsum_star]
        by_cases hb : e .b < 35
        · rw [hfair_eval e hb] at hnone
          have hblk : ∀ (S : Set StarMember) (hS : S.Nonempty),
              ¬ (starFairRule.contract S hS).IsViable e := by
            intro S hS hviab
            have hsome := hfair_rec e S hS hviab
            rw [hnone] at hsome
            simp at hsome
          have hh3 : 3 ≤ e .h := by
            by_contra h; push Not at h
            refine hblk {.h} (singleton_nonempty StarMember.h) fun i hi ↦ ?_
            rw [mem_singleton_iff.mp hi]; simpa [starFairRule, star_shapley_singleton] using h
          have ha3 : 3 ≤ e .a := by
            by_contra h; push Not at h
            refine hblk {.a} (singleton_nonempty StarMember.a) fun i hi ↦ ?_
            rw [mem_singleton_iff.mp hi]; simpa [starFairRule, star_shapley_singleton] using h
          have hb3 : 3 ≤ e .b := by
            by_contra h; push Not at h
            refine hblk {.b} (singleton_nonempty StarMember.b) fun i hi ↦ ?_
            rw [mem_singleton_iff.mp hi]; simpa [starFairRule, star_shapley_singleton] using h
          have hha : 12 ≤ e .h ∨ 12 ≤ e .a := by
            by_contra h; push Not at h
            refine hblk {.h, .a} ⟨.h, by simp⟩ fun i hi ↦ ?_
            rcases hi with rfl | rfl
            · simpa [starFairRule, star_shapley_ha.1] using h.1
            · simpa [starFairRule, star_shapley_ha.2] using h.2
          have hhb : 12 ≤ e .h ∨ 12 ≤ e .b := by
            by_contra h; push Not at h
            refine hblk {.h, .b} ⟨.h, by simp⟩ fun i hi ↦ ?_
            rcases hi with rfl | rfl
            · simpa [starFairRule, star_shapley_hb.1] using h.1
            · simpa [starFairRule, star_shapley_hb.2] using h.2
          have hu : 40 ≤ e .h ∨ 31 ≤ e .a ∨ 31 ≤ e .b := by
            by_contra h; push Not at h
            refine hblk univ ⟨StarMember.h, mem_univ _⟩ fun i _ ↦ ?_
            cases i
            · simpa [starFairRule, star_shapley_univ.1] using h.1
            · simpa [starFairRule, star_shapley_univ.2.1] using h.2.1
            · simpa [starFairRule, star_shapley_univ.2.2] using h.2.2
          rcases hu with hu | hu | hu
          · linarith
          · rcases hhb with h | h <;> linarith
          · rcases hha with h | h <;> linarith
        · classical
          simp only [prescribedOutcome, proc3, proc3Protocol, proc3Tree, proc3Prescribed,
            GameTree.play, decide_eq_false hb] at hnone
          have h0h := he .h
          have h0a := he .a
          by_cases hh : e .h < 13
          · simp only [decide_eq_true_eq.mpr hh, GameTree.play, proc3Prescribed] at hnone
            by_cases ha : e .a < 11
            · simp only [decide_eq_true_eq.mpr ha, GameTree.play] at hnone; cases hnone
            · linarith
          · linarith
    · exact pair_essential_of_gt_three star_proceeds_singleton hc1212_mem rfl
        (by change (3 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .h
            rw [star_shapley_ha.1]; norm_num)
        (by change (3 : ℝ) < shapleyShare starScaledProceeds {.h, .a} .a
            rw [star_shapley_ha.2]; norm_num)
    · exact pair_essential_of_gt_three star_proceeds_singleton hc1311_mem rfl
        (by norm_num [starPair1311]) (by norm_num [starPair1311])

/-! ## 5. Star Transfer Boundary (`star_transfer_boundary`, App. C.5(c)) -/

private noncomputable def starFullTeamRule (pH pA pB : ℝ)
    (hpH : 0 < pH) (hpA : 0 < pA) (hpB : 0 < pB) (hsum : pH + pA + pB = 102) :
    DivisionRule starScaledProceeds where
  contract S hS :=
    { team := S
      pay := open scoped Classical in fun i ↦ if i ∈ S then starFullTeamPay pH pA pB S i else 0
      nonempty := hS
      pay_pos := fun i hi ↦ by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval pH pA pB
        simp only [if_pos hi]
        rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [mem_singleton_iff.mp hi, e1]; norm_num
        · rw [mem_singleton_iff.mp hi, e2]; norm_num
        · rw [mem_singleton_iff.mp hi, e3]; norm_num
        · rcases hi with rfl | rfl <;> [rw [e6]; rw [e7]] <;> norm_num
        · rcases hi with rfl | rfl <;> [rw [e8]; rw [e9]] <;> norm_num
        · rcases hi with rfl | rfl <;> [rw [e4]; rw [e5]] <;> norm_num
        · cases i <;> [rw [e10]; rw [e11]; rw [e12]] <;> assumption
      pay_sum := by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval pH pA pB
        rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [finsum_mem_singleton, if_pos (mem_singleton _), e1, star_proceeds_singleton]
        · rw [finsum_mem_singleton, if_pos (mem_singleton _), e2, star_proceeds_singleton]
        · rw [finsum_mem_singleton, if_pos (mem_singleton _), e3, star_proceeds_singleton]
        · rw [finsum_pair_star (by decide), if_pos (by simp), if_pos (by simp), e6, e7,
            star_proceeds_ha]; norm_num
        · rw [finsum_pair_star (by decide), if_pos (by simp), if_pos (by simp), e8, e9,
            star_proceeds_hb]; norm_num
        · rw [finsum_pair_star (by decide), if_pos (by simp), if_pos (by simp), e4, e5,
            star_proceeds_ab]; norm_num
        · rw [finsum_univ_star, if_pos (mem_univ _), if_pos (mem_univ _), if_pos (mem_univ _),
            e10, e11, e12, star_proceeds_univ]; exact hsum
      pay_outside := fun i hi ↦ by simp [hi] }
  team_eq _ _ := rfl

private lemma invAux_play_subset {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V)
    (σ : StrategyProfile (invitationInfo V)) (c : Contract v)
    (h : (invitationTreeAux b order fuel hist A rem).play σ = some c) :
    ∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ c = b.contract T hT := by
  have hp := play_mem_path (invitationTreeAux b order fuel hist A rem) σ
  rw [h] at hp
  exact invAux_path_term b order fuel hist A rem c hp

open scoped Classical in
private lemma invAux_node_spec {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist₀ : List Bool) (A₀ : Set V) (rem₀ : List V)
      {i : V} {I : (invitationInfo V).InfoSet i}
      {next : (invitationInfo V).Act I → GameTree (invitationInfo V) (Option (Contract v))},
      (∃ pre, pre ++ rem₀ = order.filter (· ∈ A₀)) →
      Nonempty (TreePath (invitationTreeAux b order fuel hist₀ A₀ rem₀) (.node I next)) →
      ∃ (hist : List Bool) (A : Set V) (fuel' : ℕ) (rem : List V),
        I = (hist, A, i :: rem) ∧
        A ⊆ A₀ ∧
        i ∈ A ∧
        (∃ pre', pre' ++ (i :: rem) = order.filter (· ∈ A)) ∧
        next (ULift.up true) = invitationTreeAux b order fuel' (true :: hist) A rem ∧
        next (ULift.up false) =
          invitationTreeAux b order fuel' (false :: hist) (A \ {i})
            (order.filter (· ∈ A \ {i}))
  | 0, _, _, _, _, _, _, _, ⟨p⟩ => by cases p
  | _ + 1, _, _, [], _, _, _, _, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    split_ifs at p <;> cases p
  | fuel + 1, hist₀, A₀, k :: rem₀, i, I, next, hsuf, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    by_cases hk : k ∈ A₀
    · rw [if_pos hk] at p
      cases p with
      | nil => exact ⟨hist₀, A₀, fuel, rem₀, rfl, Subset.rfl, hk, hsuf, rfl, rfl⟩
      | cons a rest =>
        cases ha : a.down with
        | true =>
          simp only [ha] at rest
          rcases hsuf with ⟨pre, hpre⟩
          have hsuf' : ∃ pre', pre' ++ rem₀ = order.filter (· ∈ A₀) :=
            ⟨pre ++ [k], by simpa [List.append_assoc] using hpre⟩
          exact invAux_node_spec b order fuel (true :: hist₀) A₀ rem₀ hsuf' ⟨rest⟩
        | false =>
          simp only [ha] at rest
          have hsuf' : ∃ pre', pre' ++
              order.filter (fun x ↦ @decide (x ∈ A₀ \ {k}) (A₀.decidableSdiff {k} x)) =
              order.filter (fun x ↦ @decide (x ∈ A₀ \ {k}) (Classical.propDecidable _)) :=
            ⟨[], by simp only [List.nil_append]; exact List.filter_congr fun _ _ ↦ by congr 1⟩
          rcases invAux_node_spec b order fuel (false :: hist₀) (A₀ \ {k}) _ hsuf' ⟨rest⟩ with
            ⟨hist, A, fuel', rem, hI, hsub, hi, hsuf'', ht, hf⟩
          exact ⟨hist, A, fuel', rem, hI, hsub.trans sdiff_subset, hi, hsuf'', ht, hf⟩
    · rw [if_neg hk] at p
      rcases hsuf with ⟨pre, hpre⟩
      have hsuf' : ∃ pre', pre' ++ rem₀ = order.filter (· ∈ A₀) :=
        ⟨pre ++ [k], by simpa [List.append_assoc] using hpre⟩
      exact invAux_node_spec b order fuel hist₀ A₀ rem₀ hsuf' ⟨p⟩

open scoped Classical in
private lemma invAux_sincere_payoff_nonneg {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V)
    (i : V) (t : ℝ) (σ : StrategyProfile (invitationInfo V))
    (hσi : σ i = sincereInvitationStrategy b i t) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (i ∈ A → i ∉ rem → ∃ hA : A.Nonempty, t < b.payOf A hA i) →
      (∀ x ∈ A, x ∈ order) →
      0 ≤ memberPayoff ((invitationTreeAux b order fuel hist A rem).play σ) i t
  | 0, _, _, _, _, _ => by simp [invitationTreeAux, GameTree.play, memberPayoff]
  | _ + 1, _, A, [], hacc, _ => by
    simp only [invitationTreeAux]
    split_ifs with hA
    · simp only [GameTree.play, memberPayoff]
      rw [b.team_eq A hA]
      split_ifs with hiA
      · rcases hacc hiA (by simp) with ⟨hA', hlt⟩
        have hEq : b.payOf A hA' i = (b.contract A hA).pay i := rfl
        linarith
      · exact le_rfl
    · simp [GameTree.play, memberPayoff]
  | fuel + 1, hist, A, k :: rem, hacc, hord => by
    simp only [invitationTreeAux]
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      simp only [GameTree.play]
      by_cases hki : k = i
      · subst hki
        rw [hσi]
        have hA : A.Nonempty := ⟨k, hk⟩
        simp only [sincereInvitationStrategy, dif_pos hA]
        by_cases hlt : t < b.payOf A hA k
        · simp only [decide_eq_true_eq.mpr hlt]
          exact invAux_sincere_payoff_nonneg b order k t σ hσi fuel
            (true :: hist) A rem (fun _ _ ↦ ⟨hA, hlt⟩) hord
        · simp only [decide_eq_false hlt]
          exact invAux_sincere_payoff_nonneg b order k t σ hσi fuel
            (false :: hist) (A \ {k}) _
            (fun hmem _ ↦ False.elim (hmem.2 rfl)) (fun x hx ↦ hord x hx.1)
      · cases hb : (σ k (hist, A, k :: rem)).down with
        | true =>
          refine invAux_sincere_payoff_nonneg b order i t σ hσi fuel
            (true :: hist) A rem (fun hiA hnot ↦ hacc hiA ?_) hord
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hki, hnot⟩
        | false =>
          refine invAux_sincere_payoff_nonneg b order i t σ hσi fuel
            (false :: hist) (A \ {k}) _ ?_ (fun x hx ↦ hord x hx.1)
          intro hiA' hnot
          have hmem : i ∈ order.filter (· ∈ A \ {k}) := by
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨hord i hiA'.1, hiA'⟩
          exact False.elim (hnot hmem)
    · rw [if_neg hk]
      refine invAux_sincere_payoff_nonneg b order i t σ hσi fuel hist A rem ?_ hord
      intro hiA hnot
      refine hacc hiA ?_
      simp only [List.mem_cons, not_or]
      exact ⟨fun hEq ↦ hk (hEq ▸ hiA), hnot⟩

private lemma star791211_inv_eval (b₁ : DivisionRule starScaledProceeds)
    (hb₁ : ∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
      b₁.payOf S hS i = starFullTeamPay 79 12 11 S i)
    (e : StarMember → ℝ) :
    prescribedOutcome (invitationsProcedure b₁ univ [.h, .a, .b]) e = none ↔
      (79 ≤ e .h ∧ 3 ≤ e .a ∧ 3 ≤ e .b) ∨
      (e .h < 79 ∧ 12 ≤ e .a ∧ 3 ≤ e .h ∧ 3 ≤ e .b ∧ (12 ≤ e .h ∨ 12 ≤ e .b)) ∨
      (e .h < 79 ∧ e .a < 12 ∧ 11 ≤ e .b ∧ 12 ≤ e .h ∧ 3 ≤ e .a) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval 79 12 11
  have hp := hb₁
  have hplay_singleton : ∀ (x : StarMember) (fuel : ℕ) (hist : List Bool),
      2 ≤ fuel →
      ((invitationTreeAux b₁ [.h, .a, .b] fuel hist {x} [x]).play
        (fun j ↦ sincereInvitationStrategy b₁ j (e j)) = none ↔ 3 ≤ e x) := by
    intro x fuel hist hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hpx : b₁.payOf {x} (singleton_nonempty x) x = 3 := by
      rw [hp {x} (singleton_nonempty x) x (mem_singleton x)]
      cases x <;> assumption
    simp only [invitationTreeAux, mem_singleton, ↓reduceIte, GameTree.play,
      sincereInvitationStrategy, singleton_nonempty, ↓reduceDIte, hpx]
    by_cases hx : e x < 3
    · simp only [decide_eq_true_eq.mpr hx, GameTree.play, reduceCtorEq, false_iff]
      linarith
    · simp only [decide_eq_false hx, Set.sdiff_self, List.filter_cons, List.filter_nil,
        mem_empty_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        invitationTreeAux, Set.not_nonempty_empty, ↓reduceDIte, GameTree.play, true_iff]
      linarith
  have hfilt_singleton : ∀ (p : StarMember → Bool) (x : StarMember),
      (∀ z, p z = true ↔ z = x) → List.filter p [.h, .a, .b] = [x] := by
    intro p x hpx
    have hh : p .h = decide (StarMember.h = x) := Bool.eq_iff_iff.mpr (by simp [hpx])
    have ha : p .a = decide (StarMember.a = x) := Bool.eq_iff_iff.mpr (by simp [hpx])
    have hb : p .b = decide (StarMember.b = x) := Bool.eq_iff_iff.mpr (by simp [hpx])
    cases x <;> simp [List.filter_nil, hh, ha, hb]
  have hplay_pair : ∀ (x y : StarMember) (p : ℝ) (fuel : ℕ) (hist : List Bool),
      x ≠ y → 6 ≤ fuel →
      b₁.payOf {x, y} (insert_nonempty x {y}) x = p →
      b₁.payOf {x, y} (insert_nonempty x {y}) y = p →
      3 ≤ p →
      ((invitationTreeAux b₁ [.h, .a, .b] fuel hist {x, y} [x, y]).play
        (fun j ↦ sincereInvitationStrategy b₁ j (e j)) = none ↔
          3 ≤ e x ∧ 3 ≤ e y ∧ (p ≤ e x ∨ p ≤ e y)) := by
    intro x y p fuel hist hxy hfuel hpx hpy h3p
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
    have hdx : ({x, y} : Set StarMember) \ {x} = {y} := by
      ext z; cases x <;> cases y <;> cases z <;> simp_all
    have hdy : ({x, y} : Set StarMember) \ {y} = {x} := by
      ext z; cases x <;> cases y <;> cases z <;> simp_all
    have hne : ({x, y} : Set StarMember).Nonempty := insert_nonempty x {y}
    simp only [invitationTreeAux, mem_insert_iff, mem_singleton_iff, true_or, ↓reduceIte,
      GameTree.play, sincereInvitationStrategy, dif_pos hne, hpx]
    by_cases hx : e x < p
    · simp only [decide_eq_true_eq.mpr hx, or_true, ↓reduceIte, GameTree.play,
        sincereInvitationStrategy, dif_pos hne, hpy]
      by_cases hy : e y < p
      · simp only [decide_eq_true_eq.mpr hy, GameTree.play, reduceCtorEq, false_iff]
        rintro ⟨_, _, h | h⟩ <;> linarith
      · simp only [decide_eq_false hy, hdy]
        rw [hfilt_singleton _ x (fun z ↦ by simp)]
        rw [hplay_singleton x (f + 2) _ (by omega)]
        exact ⟨fun h ↦ ⟨h, by linarith, Or.inr (by linarith)⟩, fun h ↦ h.1⟩
    · simp only [decide_eq_false hx, hdx]
      rw [hfilt_singleton _ y (fun z ↦ by simp)]
      rw [hplay_singleton y (f + 3) _ (by omega)]
      exact ⟨fun h ↦ ⟨by linarith, h, Or.inl (by linarith)⟩, fun h ↦ h.2.1⟩
  have hd_h : (univ : Set StarMember) \ {.h} = {.a, .b} := by ext x; cases x <;> simp
  have hd_a : (univ : Set StarMember) \ {.a} = {.h, .b} := by ext x; cases x <;> simp
  have hd_b : (univ : Set StarMember) \ {.b} = {.h, .a} := by ext x; cases x <;> simp
  have hu_ne : (univ : Set StarMember).Nonempty := ⟨.h, mem_univ _⟩
  have hpu_h : b₁.payOf univ hu_ne .h = 79 := by rw [hp _ hu_ne .h (mem_univ _), e10]
  have hpu_a : b₁.payOf univ hu_ne .a = 12 := by rw [hp _ hu_ne .a (mem_univ _), e11]
  have hpu_b : b₁.payOf univ hu_ne .b = 11 := by rw [hp _ hu_ne .b (mem_univ _), e12]
  have hfuel : invitationFuel ([StarMember.h, .a, .b]) = 16 := rfl
  change (invitationTreeAux b₁ [.h, .a, .b] (invitationFuel [.h, .a, .b]) [] univ _).play
    (fun j ↦ sincereInvitationStrategy b₁ j (e j)) = none ↔ _
  simp only [hfuel, List.filter_cons, List.filter_nil, mem_univ, decide_true, ↓reduceIte]
  simp only [invitationTreeAux, mem_univ, ↓reduceIte, GameTree.play,
    sincereInvitationStrategy, dif_pos hu_ne, hpu_h]
  by_cases hh79 : e .h < 79
  · simp only [decide_eq_true_eq.mpr hh79, GameTree.play, sincereInvitationStrategy,
      dif_pos hu_ne, hpu_a]
    by_cases ha12 : e .a < 12
    · simp only [decide_eq_true_eq.mpr ha12, GameTree.play, sincereInvitationStrategy,
        dif_pos hu_ne, hpu_b]
      by_cases hb11 : e .b < 11
      · simp only [decide_eq_true_eq.mpr hb11, GameTree.play, reduceCtorEq, false_iff]
        rintro (h | h | h) <;> linarith
      · simp only [decide_eq_false hb11, hd_b, List.filter_cons, List.filter_nil,
          mem_insert_iff, mem_singleton_iff, true_or, or_true, reduceCtorEq, or_self,
          decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hplay_pair .h .a 12 13 _ (by decide) (by omega)
          (by rw [hp _ _ .h (by simp), e6]) (by rw [hp _ _ .a (by simp), e7]) (by norm_num)]
        constructor
        · rintro ⟨_, ha3, hh12 | ha12'⟩
          · exact Or.inr (Or.inr ⟨hh79, ha12, by linarith, hh12, ha3⟩)
          · linarith
        · rintro (h | h | ⟨_, _, _, hh12, ha3⟩)
          · linarith
          · linarith
          · exact ⟨by linarith, ha3, Or.inl hh12⟩
    · simp only [decide_eq_false ha12, hd_a, List.filter_cons, List.filter_nil,
        mem_insert_iff, mem_singleton_iff, true_or, or_true, reduceCtorEq, or_self,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hplay_pair .h .b 12 14 _ (by decide) (by omega)
        (by rw [hp _ _ .h (by simp), e8]) (by rw [hp _ _ .b (by simp), e9]) (by norm_num)]
      constructor
      · rintro ⟨hh3, hb3, hhb⟩
        exact Or.inr (Or.inl ⟨hh79, by linarith, hh3, hb3, hhb⟩)
      · rintro (h | ⟨_, _, hh3, hb3, hhb⟩ | h)
        · linarith
        · exact ⟨hh3, hb3, hhb⟩
        · linarith
  · simp only [decide_eq_false hh79, hd_h, List.filter_cons, List.filter_nil,
      mem_insert_iff, mem_singleton_iff, true_or, or_true, reduceCtorEq, or_self,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hplay_pair .a .b 3 15 _ (by decide) (by omega)
      (by rw [hp _ _ .a (by simp), e4]) (by rw [hp _ _ .b (by simp), e5]) (by norm_num)]
    constructor
    · rintro ⟨ha3, hb3, _⟩
      exact Or.inl ⟨by linarith, ha3, hb3⟩
    · rintro (⟨_, ha3, hb3⟩ | h | h)
      · exact ⟨ha3, hb3, Or.inl ha3⟩
      · linarith
      · linarith

private lemma starFullTeamPay_791211_mono {T A : Set StarMember} {i : StarMember}
    (hTA : T ⊆ A) (hiT : i ∈ T) (hnot : A ≠ univ ∨ i ≠ .b) :
    starFullTeamPay 79 12 11 T i ≤ starFullTeamPay 79 12 11 A i := by
  classical
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval 79 12 11
  have fh : ∀ S : Set StarMember, StarMember.h ∈ S →
      starFullTeamPay 79 12 11 S .h =
        if .a ∈ S ∧ .b ∈ S then 79 else if .a ∈ S ∨ .b ∈ S then 12 else 3 := by
    intro S hS
    rcases star_nonempty_cases ⟨.h, hS⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e1, e6, e8, e10] at hS ⊢
  have fa : ∀ S : Set StarMember, StarMember.a ∈ S →
      starFullTeamPay 79 12 11 S .a = if .h ∈ S then 12 else 3 := by
    intro S hS
    rcases star_nonempty_cases ⟨.a, hS⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e2, e4, e7, e11] at hS ⊢
  have fb : ∀ S : Set StarMember, StarMember.b ∈ S → S ≠ univ →
      starFullTeamPay 79 12 11 S .b = if .h ∈ S then 12 else 3 := by
    intro S hS hnu
    rcases star_nonempty_cases ⟨.b, hS⟩ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e3, e5, e9] at hS hnu ⊢
  cases i with
  | h =>
    rw [fh T hiT, fh A (hTA hiT)]
    by_cases h1 : .a ∈ T ∧ .b ∈ T
    · rw [if_pos h1, if_pos ⟨hTA h1.1, hTA h1.2⟩]
    · rw [if_neg h1]
      by_cases h2 : .a ∈ T ∨ .b ∈ T
      · rw [if_pos h2]
        split_ifs with h3 h4
        · norm_num
        · exact le_rfl
        · exact absurd (h2.imp (fun h ↦ hTA h) (fun h ↦ hTA h)) h4
      · rw [if_neg h2]; split_ifs <;> norm_num
  | a =>
    rw [fa T hiT, fa A (hTA hiT)]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hTA h1) h2
    · norm_num
    · exact le_rfl
  | b =>
    have hAnu : A ≠ univ := hnot.resolve_right (fun h ↦ h rfl)
    have hTnu : T ≠ univ := fun h ↦ hAnu (eq_univ_of_univ_subset (h ▸ hTA))
    rw [fb T hiT hTnu, fb A (hTA hiT) hAnu]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hTA h1) h2
    · norm_num
    · exact le_rfl

private lemma star791211_inv_isOSP (b₁ : DivisionRule starScaledProceeds)
    (hb₁ : ∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
      b₁.payOf S hS i = starFullTeamPay 79 12 11 S i) :
    IsOSPProcedure (invitationsProcedure b₁ univ [.h, .a, .b]) := by
  classical
  refine ⟨fun i t _ ↦ ?_, fun e _ c hc ↦ ?_⟩
  · change IsObviouslyDominant
      ({ info := invitationInfo StarMember
         tree := invitationTree b₁ univ [.h, .a, .b]
         finite_depth := ⟨invitationFuel [.h, .a, .b],
           invitationTree_boundedDepth b₁ univ [.h, .a, .b]⟩
         perfect_recall := invitationTree_perfectRecall b₁ univ [.h, .a, .b] } :
        Protocol StarMember starScaledProceeds)
      (sincereInvitationStrategy b₁ i t) t
    rw [isObviouslyDominant_iff_forall]
    dsimp only
    intro σi' I hdep next₁ next₂ hp₁ hp₂ σ₁ σ₂ hσ₁ hσ₂
    rcases invAux_node_spec b₁ [.h, .a, .b] (invitationFuel [.h, .a, .b]) [] univ _
        ⟨[], rfl⟩ hp₁ with ⟨hist, A, fuel₁, rem₁, hI₁, _, hiA, _, ht₁, hf₁⟩
    rcases invAux_node_spec b₁ [.h, .a, .b] (invitationFuel [.h, .a, .b]) [] univ _
        ⟨[], rfl⟩ hp₂ with ⟨hist₂, A₂, fuel₂, rem₂, hI₂, _, _, hsuf₂, ht₂, hf₂⟩
    have hIeq : (hist, A, i :: rem₁) = (hist₂, A₂, i :: rem₂) := hI₁.symm.trans hI₂
    rcases Prod.mk.inj hIeq with ⟨rfl, hIeq₂⟩
    rcases Prod.mk.inj hIeq₂ with ⟨rfl, _⟩
    have hA : A.Nonempty := ⟨i, hiA⟩
    have hne : sincereInvitationStrategy b₁ i t I ≠ σi' I := hdep.1
    have hfalse_zero : ∀ (fuel' : ℕ) (rem' : List StarMember)
        (σ : StrategyProfile (invitationInfo StarMember)),
        memberPayoff ((invitationTreeAux b₁ [.h, .a, .b] fuel' (false :: hist) (A \ {i})
          rem').play σ) i t = 0 := by
      intro fuel' rem' σ
      cases ho : (invitationTreeAux b₁ [.h, .a, .b] fuel' (false :: hist) (A \ {i})
          rem').play σ with
      | none => simp [memberPayoff]
      | some c =>
        rcases invAux_play_subset b₁ [.h, .a, .b] fuel' _ _ _ σ c ho with ⟨T, hT, hTA', rfl⟩
        have hiT : i ∉ (b₁.contract T hT).team := by
          rw [b₁.team_eq T hT]; intro hiT; exact (hTA' hiT).2 rfl
        simp [memberPayoff, if_neg hiT]
    by_cases hlt : t < b₁.payOf A hA i
    · have h1_act : σ₁ i I = ULift.up true := by
        rw [hσ₁, hI₁]; simp [sincereInvitationStrategy, dif_pos hA, decide_eq_true_eq.mpr hlt]; rfl
      have h2_act : σ₂ i I = ULift.up false := by
        rw [hσ₂]
        cases hv : (σi' I).down with
        | false => exact ULift.ext _ _ hv
        | true => exfalso; apply hne; rw [← hσ₁, h1_act]; exact ULift.ext _ _ hv.symm
      simp only [GameTree.play, h1_act, h2_act, ht₁, hf₂]
      rw [hfalse_zero fuel₂ _ σ₂]
      exact invAux_sincere_payoff_nonneg b₁ [.h, .a, .b] i t σ₁ hσ₁ fuel₁
        (true :: hist) A rem₁ (fun _ _ ↦ ⟨hA, hlt⟩) (fun x _ ↦ by cases x <;> simp)
    · have h1_act : σ₁ i I = ULift.up false := by
        rw [hσ₁, hI₁]; simp [sincereInvitationStrategy, dif_pos hA, decide_eq_false hlt]; rfl
      have h2_act : σ₂ i I = ULift.up true := by
        rw [hσ₂]
        cases hv : (σi' I).down with
        | true => exact ULift.ext _ _ hv
        | false => exfalso; apply hne; rw [← hσ₁, h1_act]; exact ULift.ext _ _ hv.symm
      simp only [GameTree.play, h1_act, h2_act, hf₁, ht₂]
      rw [hfalse_zero fuel₁ _ σ₁]
      cases ho : (invitationTreeAux b₁ [.h, .a, .b] fuel₂ (true :: hist) A rem₂).play σ₂ with
      | none => simp [memberPayoff]
      | some c =>
        rcases invAux_play_subset b₁ [.h, .a, .b] fuel₂ _ _ _ σ₂ c ho with ⟨T, hT, hTA, rfl⟩
        simp only [memberPayoff, b₁.team_eq T hT]
        split_ifs with hiT
        · have hpay_le : b₁.payOf T hT i ≤ b₁.payOf A hA i := by
            by_cases hnot : A ≠ univ ∨ i ≠ .b
            · rw [hb₁ T hT i hiT, hb₁ A hA i hiA]
              exact starFullTeamPay_791211_mono hTA hiT hnot
            · push Not at hnot
              rcases hnot with ⟨hAu, rfl⟩
              have hrem_nil : rem₂ = [] := by
                rcases hsuf₂ with ⟨pre', hpre'⟩
                rw [hAu] at hpre'
                simp only [List.filter_cons, List.filter_nil, mem_univ, decide_true,
                  ↓reduceIte] at hpre'
                cases pre' with
                | nil => simp at hpre'
                | cons x₁ xs₁ =>
                  cases xs₁ with
                  | nil => simp at hpre'
                  | cons x₂ xs₂ =>
                    cases xs₂ with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpre'
                      exact hpre'.2.2.2
                    | cons x₃ xs₃ =>
                      have hlen := congrArg List.length hpre'
                      simp at hlen
              subst hrem_nil
              cases fuel₂ with
              | zero => simp [invitationTreeAux, GameTree.play] at ho
              | succ f₂ =>
                simp only [invitationTreeAux, dif_pos hA, GameTree.play, Option.some.injEq] at ho
                have hTeq : T = A := by
                  have h1 := congrArg Contract.team ho
                  simpa [b₁.team_eq] using h1.symm
                subst hTeq; exact le_rfl
          have hle : b₁.payOf A hA i ≤ t := not_lt.mp hlt
          change b₁.payOf T hT i - t ≤ 0
          linarith
        · exact le_rfl
  · refine invAux_voluntaryParticipation b₁ [.h, .a, .b] e (invitationFuel [.h, .a, .b])
      [] univ _ (fun j _ hjnot ↦ ?_) (fun x _ ↦ by cases x <;> simp) c hc
    have : j ∈ List.filter (fun x ↦ @decide (x ∈ (univ : Set StarMember))
        (Classical.propDecidable _)) [.h, .a, .b] := by
      cases j <;> simp
    exact False.elim (hjnot this)

private lemma star791310_impossible (b₂ : DivisionRule starScaledProceeds)
    (hb₂ : ∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
      b₂.payOf S hS i = starFullTeamPay 79 13 10 S i) :
    ¬ ∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
      IsExPostEquilibrium M ∧ ReliablyImplements M b₂ := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval 79 13 10
  let e : StarMember → ℝ := fun | .h => 3 | .a => 12 | .b => 3
  have he : IsPlan e := fun i ↦ by cases i <;> norm_num [e]
  have hhb_ne : ({StarMember.h, .b} : Set StarMember).Nonempty := ⟨.h, by simp⟩
  have hu_ne : (univ : Set StarMember).Nonempty := ⟨.h, mem_univ _⟩
  have hv_hb : (b₂.contract {.h, .b} hhb_ne).IsViable e := fun i hi ↦ by
    rw [b₂.team_eq] at hi
    rcases hi with rfl | rfl
    · change (3 : ℝ) < b₂.payOf {.h, .b} hhb_ne .h
      rw [hb₂ _ hhb_ne .h (by simp), e8]; norm_num
    · change (3 : ℝ) < b₂.payOf {.h, .b} hhb_ne .b
      rw [hb₂ _ hhb_ne .b (by simp), e9]; norm_num
  have hv_univ : (b₂.contract univ hu_ne).IsViable e := fun i _ ↦ by
    cases i
    · change (3 : ℝ) < b₂.payOf univ hu_ne .h
      rw [hb₂ _ hu_ne .h (mem_univ _), e10]; norm_num
    · change (12 : ℝ) < b₂.payOf univ hu_ne .a
      rw [hb₂ _ hu_ne .a (mem_univ _), e11]; norm_num
    · change (3 : ℝ) < b₂.payOf univ hu_ne .b
      rw [hb₂ _ hu_ne .b (mem_univ _), e12]; norm_num
  have hviab_cases : ∀ (S : Set StarMember) (hS : S.Nonempty),
      (b₂.contract S hS).IsViable e → S = {.h, .b} ∨ S = univ := by
    intro S hS hviab
    rcases star_nonempty_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hviab .h (by rw [b₂.team_eq]; simp)
      change (3 : ℝ) < b₂.payOf {.h} hS .h at h
      rw [hb₂ _ hS .h (by simp), e1] at h; linarith
    · have h := hviab .a (by rw [b₂.team_eq]; simp)
      change (12 : ℝ) < b₂.payOf {.a} hS .a at h
      rw [hb₂ _ hS .a (by simp), e2] at h; linarith
    · have h := hviab .b (by rw [b₂.team_eq]; simp)
      change (3 : ℝ) < b₂.payOf {.b} hS .b at h
      rw [hb₂ _ hS .b (by simp), e3] at h; linarith
    · have h := hviab .a (by rw [b₂.team_eq]; simp)
      change (12 : ℝ) < b₂.payOf {.h, .a} hS .a at h
      rw [hb₂ _ hS .a (by simp), e7] at h; linarith
    · exact Or.inl rfl
    · have h := hviab .a (by rw [b₂.team_eq]; simp)
      change (12 : ℝ) < b₂.payOf {.a, .b} hS .a at h
      rw [hb₂ _ hS .a (by simp), e4] at h; linarith
    · exact Or.inr rfl
  have hne_hb_univ : ({StarMember.h, .b} : Set StarMember) ≠ univ :=
    star_proper_ne_univ ⟨.a, by simp⟩
  refine strict_last_choice_impossible_expost.{0, 0} b₂ e he ⟨univ, hu_ne, hv_univ⟩ ?_
  intro S hS hviab
  rcases hviab_cases S hS hviab with rfl | rfl
  · refine ⟨.h, hS, hviab, by simp, ⟨univ, hu_ne, hne_hb_univ.symm, mem_univ _, hv_univ⟩,
      fun S' hS' hne' _ hv' ↦ ?_⟩
    rcases hviab_cases S' hS' hv' with rfl | rfl
    · exact False.elim (hne' rfl)
    · rw [hb₂ _ hS .h (by simp), e8, hb₂ _ hS' .h (mem_univ _), e10]; norm_num
  · refine ⟨.b, hS, hviab, mem_univ _, ⟨{.h, .b}, hhb_ne, hne_hb_univ, by simp, hv_hb⟩,
      fun S' hS' hne' _ hv' ↦ ?_⟩
    rcases hviab_cases S' hS' hv' with rfl | rfl
    · rw [hb₂ _ hS .b (mem_univ _), e12, hb₂ _ hS' .b (by simp), e9]; norm_num
    · exact False.elim (hne' rfl)

/-- **Appendix C.5(c) star transfer boundary** (`propCoordinatingAndStrictLastChoiceSpec` part (c)):
on the star with smaller teams at Nash earnings, `(79, 12, 11)` admits reliable OSP implementation
with deterrence cost `26`, while `(79, 13, 10)` admits no reliable implementation even in ex post
equilibrium. -/
theorem star_transfer_boundary :
    (∃ b₁ : DivisionRule starScaledProceeds,
      (∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
        b₁.payOf S hS i = starFullTeamPay 79 12 11 S i) ∧
      (∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
        IsOSPProcedure M ∧ ReliablyImplements M b₁ ∧ IsLeast (stoppingCosts M) 26)) ∧
    (∃ b₂ : DivisionRule starScaledProceeds,
      (∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
        b₂.payOf S hS i = starFullTeamPay 79 13 10 S i) ∧
      ¬ ∃ M : Procedure.{0, 0} StarMember starScaledProceeds,
        IsExPostEquilibrium M ∧ ReliablyImplements M b₂) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: (79, 12, 11) via sequential invitations in order [h, a, b]
    let b₁ := starFullTeamRule 79 12 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb₁ : ∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
        b₁.payOf S hS i = starFullTeamPay 79 12 11 S i := fun _ _ _ hi ↦ by
      simp [b₁, starFullTeamRule, DivisionRule.payOf, hi]
    let M := invitationsProcedure b₁ univ [.h, .a, .b]
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := starFullTeamPay_eval 79 12 11
    have hOSP : IsOSPProcedure M := star791211_inv_isOSP b₁ hb₁
    have hMenu : M.menu ⊆ b₁.fullMenu := by
      intro c hc
      rcases invAux_path_term b₁ [.h, .a, .b] (invitationFuel [.h, .a, .b]) [] univ _ c hc with
        ⟨T, hT, _, hEq⟩
      exact ⟨T, hT, hEq⟩
    have hImpl : ReliablyImplements M b₁ := by
      refine ⟨hOSP.2, hMenu, fun e _ ⟨c, ⟨T, hT, hc_eq⟩, hviab⟩ ↦ ?_⟩
      subst hc_eq
      rw [Option.isSome_iff_ne_none]
      intro hnone
      have hcond := (star791211_inv_eval b₁ hb₁ e).mp hnone
      rcases star_nonempty_cases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := hviab .h (by simp [b₁.team_eq]); change e .h < b₁.payOf {.h} _ .h at h
        rw [hb₁ _ _ .h (by simp), e1] at h
        rcases hcond with h' | h' | h' <;> linarith
      · have h := hviab .a (by simp [b₁.team_eq]); change e .a < b₁.payOf {.a} _ .a at h
        rw [hb₁ _ _ .a (by simp), e2] at h
        rcases hcond with h' | h' | h' <;> linarith
      · have h := hviab .b (by simp [b₁.team_eq]); change e .b < b₁.payOf {.b} _ .b at h
        rw [hb₁ _ _ .b (by simp), e3] at h
        rcases hcond with h' | h' | h' <;> linarith
      · have hh := hviab .h (by simp [b₁.team_eq]); change e .h < b₁.payOf {.h, .a} _ .h at hh
        have ha := hviab .a (by simp [b₁.team_eq]); change e .a < b₁.payOf {.h, .a} _ .a at ha
        rw [hb₁ _ _ .h (by simp), e6] at hh; rw [hb₁ _ _ .a (by simp), e7] at ha
        rcases hcond with h' | h' | h' <;> linarith
      · have hh := hviab .h (by simp [b₁.team_eq]); change e .h < b₁.payOf {.h, .b} _ .h at hh
        have hb := hviab .b (by simp [b₁.team_eq]); change e .b < b₁.payOf {.h, .b} _ .b at hb
        rw [hb₁ _ _ .h (by simp), e8] at hh; rw [hb₁ _ _ .b (by simp), e9] at hb
        rcases hcond with h' | ⟨_, _, _, _, h' | h'⟩ | h' <;> linarith
      · have ha := hviab .a (by simp [b₁.team_eq]); change e .a < b₁.payOf {.a, .b} _ .a at ha
        rw [hb₁ _ _ .a (by simp), e4] at ha
        rcases hcond with h' | h' | h' <;> linarith
      · have hh := hviab .h (by rw [b₁.team_eq]; exact mem_univ _)
        have ha := hviab .a (by rw [b₁.team_eq]; exact mem_univ _)
        have hb := hviab .b (by rw [b₁.team_eq]; exact mem_univ _)
        change e .h < b₁.payOf univ _ .h at hh
        change e .a < b₁.payOf univ _ .a at ha
        change e .b < b₁.payOf univ _ .b at hb
        rw [hb₁ _ _ .h (mem_univ _), e10] at hh
        rw [hb₁ _ _ .a (mem_univ _), e11] at ha
        rw [hb₁ _ _ .b (mem_univ _), e12] at hb
        rcases hcond with h' | h' | h' <;> linarith
    have hLeast : IsLeast (stoppingCosts M) 26 := by
      refine ⟨⟨fun | .h => 12 | .a => 3 | .b => 11, fun i ↦ by cases i <;> norm_num,
        (star791211_inv_eval b₁ hb₁ _).mpr (Or.inr (Or.inr (by norm_num))),
        by rw [finsum_star]; norm_num⟩, ?_⟩
      rintro _ ⟨e, _, hnone, rfl⟩
      rw [finsum_star]
      rcases (star791211_inv_eval b₁ hb₁ e).mp hnone with h | ⟨_, _, _, _, h | h⟩ | h <;> linarith
    exact ⟨b₁, hb₁, M, hOSP, hImpl, hLeast⟩
  · -- Part 2: (79, 13, 10) impossible even in ex post equilibrium via strict last choice
    let b₂ := starFullTeamRule 79 13 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb₂ : ∀ (S : Set StarMember) (hS : S.Nonempty) (i : StarMember), i ∈ S →
        b₂.payOf S hS i = starFullTeamPay 79 13 10 S i := fun _ _ _ hi ↦ by
      simp [b₂, starFullTeamRule, DivisionRule.payOf, hi]
    exact ⟨b₂, hb₂, star791310_impossible b₂ hb₂⟩

end Deterrence
