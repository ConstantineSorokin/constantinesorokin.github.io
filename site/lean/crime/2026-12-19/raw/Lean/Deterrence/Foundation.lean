/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Foundational Deterrence Lemmas and Theorem 1 (`main.tex` Sections 2–3)

Establishes attainment of `bestOffer` and `deterrenceCost` over $\mathbb R_+^A$ via threshold
snapping, repeated top-team peeling into a stable grouping, and **Theorem 1** (`\ref{thm:removal}`).
-/

namespace Deterrence

open Set

private lemma finsum_mem_nonneg {V : Type*} [Finite V] {s : Set V} {f : V → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ᶠ i ∈ s, f i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun i hi ↦ hf i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_le_finsum_mem {V : Type*} [Finite V] {s : Set V} {f g : V → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ᶠ i ∈ s, f i) ≤ ∑ᶠ i ∈ s, g i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_le_sum fun i hi ↦ h i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_split_singleton {V : Type*} [Finite V] {A : Set V} {i : V}
    (hi : i ∈ A) (f : V → ℝ) :
    f i + (∑ᶠ j ∈ A \ {i}, f j) = ∑ᶠ j ∈ A, f j := by
  have h := finsum_mem_add_sdiff (f := f) (singleton_subset_iff.mpr hi) (toFinite A)
  rwa [finsum_mem_singleton] at h

private lemma groupingPay_insert_of_mem {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    {T : Set V} {G : Set (Set V)} (hdisj : ∀ U ∈ G, Disjoint T U) {i : V} (hi : i ∈ T) :
    groupingPay norm (insert T G) i = norm.pay T i := by
  have hset : {U ∈ insert T G | i ∈ U} = {T} := by
    ext U
    simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hUG, hiU⟩
      · rfl
      · exact False.elim ((Set.disjoint_left.mp (hdisj U hUG) hi) hiU)
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩
  rw [groupingPay, hset, finsum_mem_singleton]

private lemma groupingPay_insert_of_notMem {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    {T : Set V} {G : Set (Set V)} {i : V} (hi : i ∉ T) :
    groupingPay norm (insert T G) i = groupingPay norm G i := by
  have hset : {U ∈ insert T G | i ∈ U} = {U ∈ G | i ∈ U} := by
    ext U
    simp only [mem_sep_iff, mem_insert_iff]
    refine ⟨?_, fun ⟨hUG, hiU⟩ ↦ ⟨Or.inr hUG, hiU⟩⟩
    rintro ⟨rfl | hUG, hiU⟩
    · exact False.elim (hi hiU)
    · exact ⟨hUG, hiU⟩
  rw [groupingPay, groupingPay, hset]

theorem bestOffer_isGreatest {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) {i : V} (hi : i ∈ activeMembers norm A) :
    IsGreatest {x : ℝ | ∃ S ∈ permittedInPool norm A, i ∈ S ∧ x = norm.pay S i}
      (bestOffer norm A i) := by
  let s : Set ℝ := {x : ℝ | ∃ S ∈ permittedInPool norm A, i ∈ S ∧ x = norm.pay S i}
  have hs_fin : s.Finite := by
    refine ((toFinite (univ : Set (Set V))).image (fun S ↦ norm.pay S i)).subset ?_
    rintro _ ⟨S, -, -, rfl⟩
    exact ⟨S, mem_univ S, rfl⟩
  rcases hi with ⟨S, hS, hiS⟩
  have hs_ne : s.Nonempty := ⟨norm.pay S i, S, hS, hiS, rfl⟩
  exact ⟨hs_ne.csSup_mem hs_fin, fun _ hx ↦ le_csSup hs_fin.bddAbove hx⟩

theorem bestOffer_pos {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) {i : V} (hi : i ∈ activeMembers norm A) :
    0 < bestOffer norm A i := by
  rcases (bestOffer_isGreatest norm A hi).1 with ⟨S, hS, hiS, hq⟩
  rw [hq]
  exact norm.pay_pos S hS.1 i hiS

theorem pay_le_bestOffer {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    {A S : Set V} (hS : S ∈ permittedInPool norm A) {i : V} (hi : i ∈ S) :
    norm.pay S i ≤ bestOffer norm A i :=
  (bestOffer_isGreatest norm A ⟨S, hS, hi⟩).2 ⟨S, hS, hi, rfl⟩

theorem deterrenceCost_isLeast {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) :
    IsLeast (successfulCosts norm A) (deterrenceCost norm A) := by
  let dom : V → Set ℝ := fun i ↦
    insert 0 ((fun S ↦ norm.pay S i) '' {S ∈ permittedInPool norm A | i ∈ S})
  have hdom_fin : ∀ i : V, (dom i).Finite := fun i ↦ ((toFinite _).image _).insert 0
  have hdom_zero : ∀ i : V, (0 : ℝ) ∈ dom i := fun i ↦ mem_insert 0 _
  have hdom_nonneg : ∀ i : V, ∀ t ∈ dom i, 0 ≤ t := by
    intro i t ht
    rcases mem_insert_iff.mp ht with rfl | ⟨S, ⟨hS, hiS⟩, rfl⟩
    · exact le_rfl
    · exact (norm.pay_pos S hS.1 i hiS).le
  let grid : Set (V → ℝ) := {e : V → ℝ | ∀ i : V, e i ∈ dom i}
  have hgrid_fin : grid.Finite := Set.Finite.pi' hdom_fin
  let good : Set (V → ℝ) := {e ∈ grid | IsSuccessfulOn norm A e}
  have hgood_fin : good.Finite := hgrid_fin.sep _
  let eTop : V → ℝ := fun i ↦ sSup (dom i)
  have heTop_grid : eTop ∈ grid := fun i ↦
    Set.Nonempty.csSup_mem ⟨0, hdom_zero i⟩ (hdom_fin i)
  have heTop_succ : IsSuccessfulOn norm A eTop := by
    refine ⟨fun i _ ↦ hdom_nonneg i (eTop i) (heTop_grid i), fun S hS ↦ ?_⟩
    rcases norm.nonempty_of_mem S hS.1 with ⟨i, hiS⟩
    have hmem : norm.pay S i ∈ dom i := mem_insert_of_mem 0 ⟨S, ⟨hS, hiS⟩, rfl⟩
    exact ⟨i, hiS, le_csSup (hdom_fin i).bddAbove hmem⟩
  obtain ⟨eMin, ⟨_, heMin_succ⟩, heMin_le⟩ :=
    Set.exists_min_image good (fun e ↦ ∑ᶠ i ∈ A, e i) hgood_fin ⟨eTop, heTop_grid, heTop_succ⟩
  have hleast : IsLeast (successfulCosts norm A) (∑ᶠ i ∈ A, eMin i) := by
    refine ⟨⟨eMin, heMin_succ, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    let sub : V → Set ℝ := fun i ↦ {t ∈ dom i | t ≤ max 0 (e i)}
    have hsub_fin : ∀ i : V, (sub i).Finite := fun i ↦ (hdom_fin i).sep _
    have hsub_ne : ∀ i : V, (sub i).Nonempty := fun i ↦ ⟨0, hdom_zero i, le_max_left 0 (e i)⟩
    let snap : V → ℝ := fun i ↦ sSup (sub i)
    have hsnap_mem : ∀ i : V, snap i ∈ sub i := fun i ↦ (hsub_ne i).csSup_mem (hsub_fin i)
    have hsnap_grid : snap ∈ grid := fun i ↦ (hsnap_mem i).1
    have hsnap_succ : IsSuccessfulOn norm A snap := by
      refine ⟨fun i _ ↦ hdom_nonneg i (snap i) (hsnap_grid i), fun S hS ↦ ?_⟩
      rcases he.2 S hS with ⟨i, hiS, hpay⟩
      have hmem : norm.pay S i ∈ sub i :=
        ⟨mem_insert_of_mem 0 ⟨S, ⟨hS, hiS⟩, rfl⟩, hpay.trans (le_max_right 0 (e i))⟩
      exact ⟨i, hiS, le_csSup (hsub_fin i).bddAbove hmem⟩
    have hsnap_le : (∑ᶠ i ∈ A, snap i) ≤ ∑ᶠ i ∈ A, e i :=
      finsum_mem_le_finsum_mem fun i hiA ↦
        (hsnap_mem i).2.trans (max_le (he.1 i hiA) le_rfl)
    exact (heMin_le snap ⟨hsnap_grid, hsnap_succ⟩).trans hsnap_le
  rwa [deterrenceCost, hleast.csInf_eq]

theorem deterrenceCost_nonneg {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) :
    0 ≤ deterrenceCost norm A := by
  rcases (deterrenceCost_isLeast norm A).1 with ⟨e, he, hcost⟩
  rw [hcost]
  exact finsum_mem_nonneg he.1

theorem deterrenceCost_eq_zero_of_empty {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (A : Set V) (h : permittedInPool norm A = ∅) :
    deterrenceCost norm A = 0 := by
  refine le_antisymm ?_ (deterrenceCost_nonneg norm A)
  have hzero_succ : IsSuccessfulOn norm A (fun _ ↦ 0) := by
    refine ⟨fun _ _ ↦ le_rfl, fun S hS ↦ ?_⟩
    rw [h] at hS
    exact False.elim (notMem_empty S hS)
  have hle := (deterrenceCost_isLeast norm A).2 ⟨fun _ ↦ 0, hzero_succ, rfl⟩
  rwa [finsum_mem_zero] at hle

theorem deterrenceCost_le_of_successful {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (A : Set V) {e : V → ℝ} (he : IsSuccessfulOn norm A e) :
    deterrenceCost norm A ≤ ∑ᶠ i ∈ A, e i :=
  (deterrenceCost_isLeast norm A).2 ⟨e, he, rfl⟩

theorem deterrenceCost_le_bestOffer_add {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (A : Set V) {i : V} (hi : i ∈ activeMembers norm A) :
    deterrenceCost norm A ≤ bestOffer norm A i + deterrenceCost norm (A \ {i}) := by
  classical
  rcases hi with ⟨S₀, hS₀, hiS₀⟩
  have hiA : i ∈ A := hS₀.2 hiS₀
  have hi_act : i ∈ activeMembers norm A := ⟨S₀, hS₀, hiS₀⟩
  rcases (deterrenceCost_isLeast norm (A \ {i})).1 with ⟨e', he', hc'⟩
  let e : V → ℝ := Function.update e' i (bestOffer norm A i)
  have he_succ : IsSuccessfulOn norm A e := by
    refine ⟨fun j hjA ↦ ?_, fun S hS ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji
        simp only [e, Function.update_self]
        exact (bestOffer_pos norm A hi_act).le
      · simp only [e, Function.update_of_ne hji]
        exact he'.1 j ⟨hjA, hji⟩
    · by_cases hiS : i ∈ S
      · refine ⟨i, hiS, ?_⟩
        simp only [e, Function.update_self]
        exact pay_le_bestOffer norm hS hiS
      · have hS' : S ∈ permittedInPool norm (A \ {i}) :=
          ⟨hS.1, fun j hjS ↦ ⟨hS.2 hjS, fun hji ↦ hiS (hji ▸ hjS)⟩⟩
        rcases he'.2 S hS' with ⟨j, hjS, hpay⟩
        have hji : j ≠ i := fun hji ↦ hiS (hji ▸ hjS)
        refine ⟨j, hjS, ?_⟩
        simpa only [e, Function.update_of_ne hji] using hpay
  have hsum : (∑ᶠ j ∈ A, e j) = bestOffer norm A i + deterrenceCost norm (A \ {i}) := by
    rw [← finsum_mem_split_singleton hiA e]
    have hei : e i = bestOffer norm A i := Function.update_self i (bestOffer norm A i) e'
    have hrest : (∑ᶠ j ∈ A \ {i}, e j) = ∑ᶠ j ∈ A \ {i}, e' j :=
      finsum_mem_congr rfl fun j hj ↦ Function.update_of_ne hj.2 (bestOffer norm A i) e'
    rw [hei, hrest, ← hc']
  exact hsum ▸ deterrenceCost_le_of_successful norm A he_succ

theorem thm_removal_iff {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v) :
    IsCoordinating norm ↔
      ∀ A : Set V, (permittedInPool norm A).Nonempty →
        ∀ e : V → ℝ, IsSuccessfulOn norm A e →
          ∃ i ∈ activeMembers norm A, FullyDeters norm A e i := by
  refine ⟨fun hcoord A hne e he ↦ ?_, fun hrem A hne ↦ ?_⟩
  · rcases hcoord A hne with ⟨T, hT_perm, hT_top⟩
    rcases he.2 T hT_perm with ⟨i, hiT, hpay⟩
    refine ⟨i, ⟨T, hT_perm, hiT⟩, ?_⟩
    rw [FullyDeters, ← hT_top i hiT]
    exact hpay
  · by_contra hno
    have hno' : ∀ S ∈ permittedInPool norm A, ∃ i ∈ S, norm.pay S i < bestOffer norm A i := by
      intro S hS
      by_contra hS_all
      refine hno ⟨S, hS, fun i hiS ↦ ?_⟩
      exact le_antisymm (pay_le_bestOffer norm hS hiS) (not_lt.mp fun hlt ↦ hS_all ⟨i, hiS, hlt⟩)
    let subOffers : V → Set ℝ := fun i ↦
      insert 0 {x : ℝ | ∃ S ∈ permittedInPool norm A,
        i ∈ S ∧ norm.pay S i < bestOffer norm A i ∧ x = norm.pay S i}
    have hsub_fin : ∀ i : V, (subOffers i).Finite := by
      intro i
      refine (((toFinite (univ : Set (Set V))).image (fun S ↦ norm.pay S i)).insert 0).subset ?_
      rintro _ (rfl | ⟨S, -, -, -, rfl⟩)
      · exact mem_insert 0 _
      · exact mem_insert_of_mem 0 ⟨S, mem_univ S, rfl⟩
    let ℓ : V → ℝ := fun i ↦ sSup (subOffers i)
    have hℓ_mem : ∀ i : V, ℓ i ∈ subOffers i := fun i ↦
      Set.Nonempty.csSup_mem ⟨0, mem_insert 0 _⟩ (hsub_fin i)
    have hℓ_succ : IsSuccessfulOn norm A ℓ := by
      refine ⟨fun i _ ↦ ?_, fun S hS ↦ ?_⟩
      · rcases mem_insert_iff.mp (hℓ_mem i) with h0 | ⟨T, hT, hiT, -, hEq⟩
        · exact h0.ge
        · rw [hEq]
          exact (norm.pay_pos T hT.1 i hiT).le
      · rcases hno' S hS with ⟨i, hiS, hlt⟩
        have hmem : norm.pay S i ∈ subOffers i :=
          mem_insert_of_mem 0 ⟨S, hS, hiS, hlt, rfl⟩
        exact ⟨i, hiS, le_csSup (hsub_fin i).bddAbove hmem⟩
    rcases hrem A hne ℓ hℓ_succ with ⟨i, hi_act, hdet⟩
    have hlt : ℓ i < bestOffer norm A i := by
      rcases mem_insert_iff.mp (hℓ_mem i) with h0 | ⟨S, -, -, hlt, hEq⟩
      · rw [h0]
        exact bestOffer_pos norm A hi_act
      · rwa [hEq]
    exact hlt.not_ge hdet

theorem thm_removal_dp {V : Type*} [Finite V] {v : Set V → ℝ} (norm : DivisionNorm v)
    (hcoord : IsCoordinating norm) (A : Set V) (hne : (permittedInPool norm A).Nonempty) :
    IsLeast
      ((fun i ↦ bestOffer norm A i + deterrenceCost norm (A \ {i})) '' activeMembers norm A)
      (deterrenceCost norm A) := by
  refine ⟨?_, ?_⟩
  · rcases (deterrenceCost_isLeast norm A).1 with ⟨e, he, hcost⟩
    rcases (thm_removal_iff norm).mp hcoord A hne e he with ⟨i, hi_act, hdet⟩
    have hiA : i ∈ A := by
      rcases hi_act with ⟨S₀, hS₀, hiS₀⟩
      exact hS₀.2 hiS₀
    have he_sub : IsSuccessfulOn norm (A \ {i}) e :=
      ⟨fun j hj ↦ he.1 j hj.1, fun S hS ↦ he.2 S ⟨hS.1, hS.2.trans sdiff_subset⟩⟩
    have hle_sub : deterrenceCost norm (A \ {i}) ≤ ∑ᶠ j ∈ A \ {i}, e j :=
      deterrenceCost_le_of_successful norm (A \ {i}) he_sub
    have hge : bestOffer norm A i + deterrenceCost norm (A \ {i}) ≤ deterrenceCost norm A := by
      rw [hcost, ← finsum_mem_split_singleton hiA e]
      exact add_le_add hdet hle_sub
    exact ⟨i, hi_act, le_antisymm hge (deterrenceCost_le_bestOffer_add norm A hi_act)⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact deterrenceCost_le_bestOffer_add norm A hi

theorem coordinating_has_stableGrouping {V : Type*} [Finite V] {v : Set V → ℝ}
    (norm : DivisionNorm v) (hcoord : IsCoordinating norm) (A : Set V) :
    ∃ G : Set (Set V), IsStableGrouping norm A G := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      ∃ G : Set (Set V), IsStableGrouping norm B G from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    by_cases hne : (permittedInPool norm B).Nonempty
    · rcases hcoord B hne with ⟨T, hT_perm, hT_top⟩
      rcases norm.nonempty_of_mem T hT_perm.1 with ⟨x, hxT⟩
      have hxB : x ∈ B := hT_perm.2 hxT
      have hssub : B \ T ⊂ B := ⟨sdiff_subset, fun hsub ↦ (hsub hxB).2 hxT⟩
      have hlt : (B \ T).ncard < n := hcard ▸ ncard_lt_ncard hssub (toFinite B)
      rcases ih (B \ T).ncard hlt (B \ T) rfl with ⟨G', hG'_sub, hG'_disj, hG'_stab⟩
      have hdisj_T : ∀ U ∈ G', Disjoint T U := fun U hU ↦
        Set.disjoint_left.mpr fun y hyT hyU ↦ ((hG'_sub hU).2 hyU).2 hyT
      refine ⟨insert T G', ?_, ?_, ?_⟩
      · rintro U (rfl | hU)
        · exact hT_perm
        · exact ⟨(hG'_sub hU).1, (hG'_sub hU).2.trans sdiff_subset⟩
      · intro U₁ hU₁ U₂ hU₂ hneU
        rcases mem_insert_iff.mp hU₁ with rfl | hU₁' <;>
          rcases mem_insert_iff.mp hU₂ with rfl | hU₂'
        · exact False.elim (hneU rfl)
        · exact hdisj_T U₂ hU₂'
        · exact (hdisj_T U₁ hU₁').symm
        · exact hG'_disj hU₁' hU₂' hneU
      · rintro ⟨S, hS, hbetter⟩
        by_cases hST : ∃ i ∈ S, i ∈ T
        · rcases hST with ⟨i, hiS, hiT⟩
          have hpay : groupingPay norm (insert T G') i = bestOffer norm B i := by
            rw [groupingPay_insert_of_mem norm hdisj_T hiT, hT_top i hiT]
          have hle := pay_le_bestOffer norm hS hiS
          rw [← hpay] at hle
          exact (hbetter i hiS).not_ge hle
        · have hS_sub : S ∈ permittedInPool norm (B \ T) :=
            ⟨hS.1, fun i hiS ↦ ⟨hS.2 hiS, fun hiT ↦ hST ⟨i, hiS, hiT⟩⟩⟩
          refine hG'_stab ⟨S, hS_sub, fun i hiS ↦ ?_⟩
          have hiT : i ∉ T := fun hiT ↦ hST ⟨i, hiS, hiT⟩
          rw [← groupingPay_insert_of_notMem norm hiT]
          exact hbetter i hiS
    · refine ⟨∅, empty_subset _, pairwiseDisjoint_empty, ?_⟩
      rintro ⟨S, hS, _⟩
      exact hne ⟨S, hS⟩

end Deterrence
