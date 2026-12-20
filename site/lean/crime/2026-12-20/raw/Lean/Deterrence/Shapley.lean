/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Foundation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

/-!
# Shapley Shares, Potential, Theorem 2, and Outside Options (`main.tex` Sec. 4 & `App. B.1–B.3`)

Proves the Hart–Mas-Colell potential identity (`eq:potential`), **Theorem 2** (`\ref{thm:fair}`),
and the general outside-options envelope theorem and comparative statics (`Theorem B.3` and
`Proposition B.5`).
-/

namespace Deterrence

open Set

/-! ## 1. Finite-Sum Helpers and Fiber Counting for `potential_identity` -/

private lemma finsum_mem_const {α : Type*} (s : Set α) (hs : s.Finite) (c : ℝ) :
    (∑ᶠ _ ∈ s, c) = (s.ncard : ℝ) * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, ← ncard_eq_toFinset_card s hs,
    nsmul_eq_mul]

private lemma finsum_mem_nonneg' {α : Type*} {s : Set α} (hs : s.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun x hx ↦ hf x (hs.mem_toFinset.mp hx)

private lemma finsum_mem_le_finsum_mem' {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_le_sum fun x hx ↦ h x (hs.mem_toFinset.mp hx)

private lemma natCard_equiv_fin_set {V : Type*} [Finite V] {S : Set V} {n : ℕ}
    (hn : S.ncard = n) : Nat.card (Fin n ≃ ↥S) = n.factorial := by
  cases nonempty_fintype V
  classical
  have hcard : Fintype.card ↥S = n := by rw [Set.fintypeCard_eq_ncard, hn]
  let eS : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq hcard).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv eS, Fintype.card_fin]

private lemma arrivalPredecessors_subset_sdiff {V : Type*} {A : Set V}
    (σ : Fin A.ncard ≃ ↥A) {i : V} (hi : i ∈ A) :
    arrivalPredecessors σ ⟨i, hi⟩ ⊆ A \ {i} := by
  rintro j ⟨hjA, hlt⟩
  refine ⟨hjA, ?_⟩
  rintro rfl
  exact lt_irrefl _ hlt

private lemma ncard_arrivalPredecessors {V : Type*} [Finite V] {A : Set V}
    (σ : Fin A.ncard ≃ ↥A) (x : ↥A) :
    (arrivalPredecessors σ x).ncard = (σ.symm x : ℕ) := by
  let k : Fin A.ncard := σ.symm x
  let f : Fin (k : ℕ) → V := fun m ↦ (σ ⟨m.1, m.2.trans k.2⟩).1
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ hEq
    have hsub : σ ⟨m₁.1, m₁.2.trans k.2⟩ = σ ⟨m₂.1, m₂.2.trans k.2⟩ := Subtype.ext hEq
    have hfin := σ.injective hsub
    exact Fin.ext (Fin.mk.inj hfin)
  have himg : arrivalPredecessors σ x = range f := by
    ext j
    simp only [arrivalPredecessors, mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hjA, hlt⟩
      have hlt' : (σ.symm ⟨j, hjA⟩ : ℕ) < (k : ℕ) := hlt
      refine ⟨⟨(σ.symm ⟨j, hjA⟩ : ℕ), hlt'⟩, ?_⟩
      simp only [f]
      have hmk : (⟨(σ.symm ⟨j, hjA⟩ : ℕ), hlt'.trans k.2⟩ : Fin A.ncard) = σ.symm ⟨j, hjA⟩ :=
        Fin.ext rfl
      rw [hmk, σ.apply_symm_apply]
    · rintro ⟨m, rfl⟩
      refine ⟨(σ ⟨m.1, m.2.trans k.2⟩).2, ?_⟩
      simp only [f, Subtype.coe_eta, σ.symm_apply_apply]
      exact m.2
  rw [himg, ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def finSplitEquiv {a t : ℕ} (ha : 1 ≤ a) (ht : t ≤ a - 1) :
    Fin t ⊕ Unit ⊕ Fin (a - 1 - t) ≃ Fin a where
  toFun
    | Sum.inl m => ⟨m.1, by omega⟩
    | Sum.inr (Sum.inl ()) => ⟨t, by omega⟩
    | Sum.inr (Sum.inr m) => ⟨t + 1 + m.1, by omega⟩
  invFun m :=
    if h1 : m.1 < t then Sum.inl ⟨m.1, h1⟩
    else if _ : m.1 = t then Sum.inr (Sum.inl ())
    else Sum.inr (Sum.inr ⟨m.1 - (t + 1), by omega⟩)
  left_inv x := by
    rcases x with m | ⟨⟨⟩⟩ | m
    · simp [m.2]
    · simp
    · have h1 : ¬ (t + 1 + m.1 < t) := by omega
      have h2 : ¬ (t + 1 + m.1 = t) := by omega
      have h3 : t + 1 + m.1 - (t + 1) = m.1 := by omega
      simp [h1, h2, h3]
  right_inv m := by
    dsimp only
    by_cases h1 : m.1 < t
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : m.1 = t
      · rw [dif_pos h2]
        exact Fin.ext h2.symm
      · rw [dif_neg h2]
        exact Fin.ext (by dsimp only; omega)

private noncomputable def setSplitEquiv {V : Type*} {A T : Set V} {i : V}
    (hi : i ∈ A) (hT : T ⊆ A \ {i}) :
    ↥T ⊕ Unit ⊕ ↥((A \ {i}) \ T) ≃ ↥A :=
  open scoped Classical in
  { toFun
      | Sum.inl y => ⟨y.1, (hT y.2).1⟩
      | Sum.inr (Sum.inl ()) => ⟨i, hi⟩
      | Sum.inr (Sum.inr z) => ⟨z.1, z.2.1.1⟩
    invFun x :=
      if hxT : x.1 ∈ T then Sum.inl ⟨x.1, hxT⟩
      else if hxi : x.1 = i then Sum.inr (Sum.inl ())
      else Sum.inr (Sum.inr ⟨x.1, ⟨⟨x.2, hxi⟩, hxT⟩⟩)
    left_inv u := by
      rcases u with y | ⟨⟨⟩⟩ | z
      · dsimp only
        rw [dif_pos y.2]
      · dsimp only
        have hiT : i ∉ T := fun h ↦ (hT h).2 rfl
        rw [dif_neg hiT, dif_pos rfl]
      · dsimp only
        have hzi : z.1 ≠ i := z.2.1.2
        rw [dif_neg z.2.2, dif_neg hzi]
    right_inv x := by
      dsimp only
      by_cases hxT : x.1 ∈ T
      · rw [dif_pos hxT]
      · rw [dif_neg hxT]
        by_cases hxi : x.1 = i
        · rw [dif_pos hxi]
          exact Subtype.ext hxi.symm
        · rw [dif_neg hxi] }

private lemma ncard_arrivalPredecessors_fiber {V : Type*} [Finite V] {A T : Set V} {i : V}
    (hi : i ∈ A) (hT : T ⊆ A \ {i}) :
    {σ : Fin A.ncard ≃ ↥A | arrivalPredecessors σ ⟨i, hi⟩ = T}.ncard =
      T.ncard.factorial * (A.ncard - 1 - T.ncard).factorial := by
  classical
  have ha1 : (A \ {i}).ncard + 1 = A.ncard := ncard_sdiff_singleton_add_one hi
  have hT_le : T.ncard ≤ (A \ {i}).ncard := ncard_le_ncard hT
  have hRT : ((A \ {i}) \ T).ncard + T.ncard = (A \ {i}).ncard :=
    ncard_sdiff_add_ncard_of_subset hT
  set a := A.ncard
  set t := T.ncard
  set R := (A \ {i}) \ T
  have ha : 1 ≤ a := by omega
  have ht : t ≤ a - 1 := by omega
  have ht_lt : t < a := by omega
  have hR : R.ncard = a - 1 - t := by omega
  let eDom := finSplitEquiv ha ht
  let eCod := setSplitEquiv hi hT
  let innerMap : (Fin t ≃ ↥T) × (Fin (a - 1 - t) ≃ ↥R) →
      (Fin t ⊕ Unit ⊕ Fin (a - 1 - t) ≃ ↥T ⊕ Unit ⊕ ↥R) :=
    fun p ↦ p.1.sumCongr ((Equiv.refl Unit).sumCongr p.2)
  let mkPerm : (Fin t ≃ ↥T) × (Fin (a - 1 - t) ≃ ↥R) → (Fin a ≃ ↥A) := fun p ↦
    eDom.symm.trans ((innerMap p).trans eCod)
  have hmk_pred : ∀ p, arrivalPredecessors (mkPerm p) ⟨i, hi⟩ = T := by
    intro p
    have hsymm_i : (mkPerm p).symm ⟨i, hi⟩ = ⟨t, ht_lt⟩ := by
      rw [Equiv.symm_apply_eq]
      change ⟨i, hi⟩ = eCod (innerMap p (eDom.symm (eDom (Sum.inr (Sum.inl ())))))
      rw [eDom.symm_apply_apply]
      rfl
    ext j
    change (∃ hj : j ∈ A, (mkPerm p).symm ⟨j, hj⟩ < (mkPerm p).symm ⟨i, hi⟩) ↔ j ∈ T
    rw [hsymm_i]
    refine ⟨?_, ?_⟩
    · rintro ⟨hjA, hlt⟩
      let m := (mkPerm p).symm ⟨j, hjA⟩
      have hm_lt : m.1 < t := hlt
      let k₀ : Fin t := ⟨m.1, hm_lt⟩
      have hm_eq : mkPerm p m = ⟨j, hjA⟩ := (mkPerm p).apply_symm_apply ⟨j, hjA⟩
      have hm_dom : m = eDom (Sum.inl k₀) := Fin.ext rfl
      have hval : mkPerm p m = ⟨(p.1 k₀).1, (hT (p.1 k₀).2).1⟩ := by
        change eCod (innerMap p (eDom.symm m)) = _
        rw [hm_dom, eDom.symm_apply_apply]
        rfl
      have hj_eq : j = (p.1 k₀).1 := congrArg Subtype.val (hm_eq.symm.trans hval)
      rw [hj_eq]
      exact (p.1 k₀).2
    · intro hjT
      have hjA : j ∈ A := (hT hjT).1
      refine ⟨hjA, ?_⟩
      let k := p.1.symm ⟨j, hjT⟩
      have hmk_k : mkPerm p (eDom (Sum.inl k)) = ⟨j, hjA⟩ := by
        change eCod (innerMap p (eDom.symm (eDom (Sum.inl k)))) = _
        rw [eDom.symm_apply_apply]
        apply Subtype.ext
        change (p.1 k).1 = j
        exact congrArg Subtype.val (p.1.apply_symm_apply ⟨j, hjT⟩)
      rw [← hmk_k, (mkPerm p).symm_apply_apply]
      exact k.2
  have hextract_i : ∀ σ : Fin a ≃ ↥A, arrivalPredecessors σ ⟨i, hi⟩ = T →
      σ.symm ⟨i, hi⟩ = ⟨t, ht_lt⟩ := by
    intro σ hσ
    ext
    have hnc := ncard_arrivalPredecessors σ ⟨i, hi⟩
    rw [hσ] at hnc
    exact hnc.symm
  let extract₁ : ∀ σ : Fin a ≃ ↥A, arrivalPredecessors σ ⟨i, hi⟩ = T → (Fin t ≃ ↥T) :=
    fun σ hσ ↦
      { toFun := fun k ↦
          ⟨(σ ⟨k.1, k.2.trans ht_lt⟩).1, by
            rw [← hσ]
            refine ⟨(σ ⟨k.1, k.2.trans ht_lt⟩).2, ?_⟩
            rw [Subtype.coe_eta, σ.symm_apply_apply, hextract_i σ hσ]
            exact k.2⟩
        invFun := fun y ↦
          ⟨(σ.symm ⟨y.1, (hT y.2).1⟩).1, by
            have hy_pred : y.1 ∈ arrivalPredecessors σ ⟨i, hi⟩ := hσ.symm ▸ y.2
            rcases hy_pred with ⟨hyA, hlt⟩
            have hsub : (⟨y.1, (hT y.2).1⟩ : ↥A) = ⟨y.1, hyA⟩ := rfl
            rw [hsub, hextract_i σ hσ] at hlt
            exact hlt⟩
        left_inv := fun k ↦ by
          ext
          simp
        right_inv := fun y ↦ by
          ext
          simp [σ.apply_symm_apply] }
  let extract₂ : ∀ σ : Fin a ≃ ↥A, arrivalPredecessors σ ⟨i, hi⟩ = T → (Fin (a - 1 - t) ≃ ↥R) :=
    fun σ hσ ↦
      { toFun := fun k ↦
          ⟨(σ ⟨t + 1 + k.1, by omega⟩).1, by
            refine ⟨⟨(σ ⟨t + 1 + k.1, by omega⟩).2, ?_⟩, ?_⟩
            · intro hEq
              have hsub : σ ⟨t + 1 + k.1, by omega⟩ = ⟨i, hi⟩ := Subtype.ext hEq
              have hfin : σ.symm ⟨i, hi⟩ = ⟨t + 1 + k.1, by omega⟩ :=
                (σ.symm_apply_eq).mpr hsub.symm
              rw [hextract_i σ hσ] at hfin
              have hval : t = t + 1 + k.1 := congrArg Fin.val hfin
              omega
            · intro hmemT
              have hmem' : (σ ⟨t + 1 + k.1, by omega⟩).1 ∈ arrivalPredecessors σ ⟨i, hi⟩ :=
                hσ.symm ▸ hmemT
              rcases hmem' with ⟨_, hlt⟩
              rw [Subtype.coe_eta, σ.symm_apply_apply, hextract_i σ hσ] at hlt
              have hlt' : t + 1 + k.1 < t := hlt
              omega⟩
        invFun := fun z ↦
          ⟨(σ.symm ⟨z.1, z.2.1.1⟩).1 - (t + 1), by
            let m := σ.symm ⟨z.1, z.2.1.1⟩
            have hnot_lt : ¬ m.1 < t := by
              intro hlt
              have hzT : z.1 ∈ arrivalPredecessors σ ⟨i, hi⟩ := by
                refine ⟨z.2.1.1, ?_⟩
                rw [hextract_i σ hσ]
                exact hlt
              exact z.2.2 (hσ ▸ hzT)
            have hne_t : m.1 ≠ t := by
              intro hEq
              have hm : m = σ.symm ⟨i, hi⟩ := by
                rw [hextract_i σ hσ]
                exact Fin.ext hEq
              exact z.2.1.2 (congrArg Subtype.val (σ.symm.injective hm))
            have hm_lt : m.1 < a := m.2
            omega⟩
        left_inv := fun k ↦ by
          ext
          simp only [Subtype.coe_eta, σ.symm_apply_apply]
          omega
        right_inv := fun z ↦ by
          let m := σ.symm ⟨z.1, z.2.1.1⟩
          have hnot_lt : ¬ m.1 < t := by
            intro hlt
            have hzT : z.1 ∈ arrivalPredecessors σ ⟨i, hi⟩ := by
              refine ⟨z.2.1.1, ?_⟩
              rw [hextract_i σ hσ]
              exact hlt
            exact z.2.2 (hσ ▸ hzT)
          have hne_t : m.1 ≠ t := by
            intro hEq
            have hm : m = σ.symm ⟨i, hi⟩ := by
              rw [hextract_i σ hσ]
              exact Fin.ext hEq
            exact z.2.1.2 (congrArg Subtype.val (σ.symm.injective hm))
          have hadd : t + 1 + (m.1 - (t + 1)) = m.1 := by omega
          ext
          dsimp only
          have hfin : (⟨t + 1 + (m.1 - (t + 1)), by omega⟩ : Fin a) = m := Fin.ext hadd
          simp only [m] at hfin
          rw [hfin, σ.apply_symm_apply] }
  let eFib : ↥{σ : Fin a ≃ ↥A | arrivalPredecessors σ ⟨i, hi⟩ = T} ≃
      (Fin t ≃ ↥T) × (Fin (a - 1 - t) ≃ ↥R) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ (extract₁ σ hσ, extract₂ σ hσ)
      invFun := fun p ↦ ⟨mkPerm p, hmk_pred p⟩
      left_inv := by
        rintro ⟨σ, hσ⟩
        ext m
        by_cases h1 : m.1 < t
        · have hm : m = eDom (Sum.inl ⟨m.1, h1⟩) := Fin.ext rfl
          change (eCod (innerMap (extract₁ σ hσ, extract₂ σ hσ) (eDom.symm m))).1 = (σ m).1
          rw [hm, eDom.symm_apply_apply]
          rfl
        · by_cases h2 : m.1 = t
          · have hm : m = eDom (Sum.inr (Sum.inl ())) := Fin.ext h2
            change (eCod (innerMap (extract₁ σ hσ, extract₂ σ hσ) (eDom.symm m))).1 = (σ m).1
            rw [hm, eDom.symm_apply_apply]
            have hsymm : eDom (Sum.inr (Sum.inl ())) = σ.symm ⟨i, hi⟩ :=
              (hextract_i σ hσ).symm
            rw [hsymm, σ.apply_symm_apply]
            rfl
          · have hm : m = eDom (Sum.inr (Sum.inr ⟨m.1 - (t + 1), by omega⟩)) := by
              apply Fin.ext
              change m.1 = t + 1 + (m.1 - (t + 1))
              omega
            change (eCod (innerMap (extract₁ σ hσ, extract₂ σ hσ) (eDom.symm m))).1 = (σ m).1
            rw [hm, eDom.symm_apply_apply]
            rfl
      right_inv := by
        rintro ⟨τ₁, τ₂⟩
        refine Prod.ext ?_ ?_
        · ext k
          change (eCod (innerMap (τ₁, τ₂) (eDom.symm (eDom (Sum.inl k))))).1 = (τ₁ k).1
          rw [eDom.symm_apply_apply]
          rfl
        · ext k
          change (eCod (innerMap (τ₁, τ₂) (eDom.symm (eDom (Sum.inr (Sum.inr k)))))).1 = (τ₂ k).1
          rw [eDom.symm_apply_apply]
          rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr eFib, Nat.card_prod,
    natCard_equiv_fin_set (rfl : T.ncard = t), natCard_equiv_fin_set hR]

private lemma potential_eq_powerset_finsum {V : Type*} (v : Set V → ℝ) (hv0 : v ∅ = 0)
    (X : Set V) :
    potential v X =
      ∑ᶠ S ∈ 𝒫 X,
        (((S.ncard - 1).factorial * (X.ncard - S.ncard).factorial : ℕ) : ℝ) /
          (X.ncard.factorial : ℝ) * v S := by
  have hpow : 𝒫 X = insert (∅ : Set V) {S : Set V | S.Nonempty ∧ S ⊆ X} := by
    ext S
    simp only [mem_powerset_iff, mem_insert_iff]
    refine ⟨fun hSX ↦ ?_, ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, hSX⟩
    · rintro (rfl | ⟨_, hSX⟩)
      · exact empty_subset X
      · exact hSX
  rw [potential, hpow, finsum_mem_insert_zero]
  simp [hv0]

theorem potential_identity {V : Type*} [Finite V] (v : Set V → ℝ) (hv0 : v ∅ = 0)
    (A : Set V) (i : V) (hi : i ∈ A) :
    shapleyShare v A i = potential v A - potential v (A \ {i}) := by
  classical
  let a := A.ncard
  have ha1 : (A \ {i}).ncard + 1 = a := ncard_sdiff_singleton_add_one hi
  have ha_pos : 1 ≤ a := by omega
  have hB_card : (A \ {i}).ncard = a - 1 := by omega
  have haf_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have ha1f_ne : ((a - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - 1))
  -- Step 1: Partition the Shapley permutation sum into fibers over `T ∈ 𝒫 (A \ {i})`.
  let fib : Set V → Set (Fin a ≃ ↥A) := fun T ↦
    {σ : Fin a ≃ ↥A | arrivalPredecessors σ ⟨i, hi⟩ = T}
  have hfib_union : (univ : Set (Fin a ≃ ↥A)) = ⋃ T ∈ 𝒫 (A \ {i}), fib T := by
    ext σ
    simp only [mem_univ, mem_iUnion, mem_powerset_iff, fib, true_iff]
    exact ⟨arrivalPredecessors σ ⟨i, hi⟩, arrivalPredecessors_subset_sdiff σ hi, rfl⟩
  have hfib_disj : (𝒫 (A \ {i})).PairwiseDisjoint fib := by
    intro T₁ _ T₂ _ hne
    refine Set.disjoint_left.mpr fun σ h₁ h₂ ↦ hne ?_
    exact h₁.symm.trans h₂
  have hperm_fin : ∀ T ∈ 𝒫 (A \ {i}), (fib T).Finite := by
    cases nonempty_fintype V
    exact fun T _ ↦ toFinite (fib T)
  have hshap : shapleyShare v A i =
      ∑ᶠ T ∈ 𝒫 (A \ {i}),
        (((T.ncard.factorial * (a - 1 - T.ncard).factorial : ℕ) : ℝ) / (a.factorial : ℝ)) *
          (v (insert i T) - v T) := by
    rw [shapleyShare, dif_pos hi, ← finsum_mem_univ]
    change (∑ᶠ σ ∈ (univ : Set (Fin a ≃ ↥A)),
      (v (insert i (arrivalPredecessors σ ⟨i, hi⟩)) -
        v (arrivalPredecessors σ ⟨i, hi⟩))) / (a.factorial : ℝ) = _
    rw [hfib_union, finsum_mem_biUnion hfib_disj (toFinite _) hperm_fin,
      div_eq_mul_inv, finsum_mem_mul]
    refine finsum_mem_congr rfl fun T hT ↦ ?_
    have hconst : (∑ᶠ σ ∈ fib T,
        (v (insert i (arrivalPredecessors σ ⟨i, hi⟩)) - v (arrivalPredecessors σ ⟨i, hi⟩))) =
          ∑ᶠ _ ∈ fib T, (v (insert i T) - v T) := by
      refine finsum_mem_congr rfl fun σ hσ ↦ ?_
      rw [hσ]
    rw [hconst, finsum_mem_const (fib T) (hperm_fin T hT),
      ncard_arrivalPredecessors_fiber hi hT, Nat.cast_mul]
    ring
  -- Step 2: Expand `potential v A - potential v (A \ {i})` over `T ∈ 𝒫 (A \ {i})`.
  have hpot : potential v A - potential v (A \ {i}) =
      ∑ᶠ T ∈ 𝒫 (A \ {i}),
        (((T.ncard.factorial * (a - 1 - T.ncard).factorial : ℕ) : ℝ) / (a.factorial : ℝ)) *
          (v (insert i T) - v T) := by
    rw [potential_eq_powerset_finsum v hv0 A, potential_eq_powerset_finsum v hv0 (A \ {i}),
      finsum_mem_powerset_sdiff_elem (toFinite A) hi, hB_card]
    have hpow_fin : (𝒫 (A \ {i})).Finite := toFinite _
    rw [← finsum_mem_add_distrib hpow_fin, ← finsum_mem_sub_distrib _ _ hpow_fin]
    refine finsum_mem_congr rfl fun T hT ↦ ?_
    have hiT : i ∉ T := fun h ↦ (hT h).2 rfl
    let t := T.ncard
    have ht_le : t ≤ a - 1 := by
      have hle := ncard_le_ncard hT
      omega
    have hins_card : (insert i T).ncard = t + 1 := ncard_insert_of_notMem hiT
    have hsub1 : a - (t + 1) = a - 1 - t := by omega
    change (((t - 1).factorial * (a - t).factorial : ℕ) : ℝ) / (a.factorial : ℝ) * v T +
        ((((insert i T).ncard - 1).factorial * (a - (insert i T).ncard).factorial : ℕ) : ℝ) /
          (a.factorial : ℝ) * v (insert i T) -
        (((t - 1).factorial * (a - 1 - t).factorial : ℕ) : ℝ) / ((a - 1).factorial : ℝ) * v T =
      ((t.factorial * (a - 1 - t).factorial : ℕ) : ℝ) / (a.factorial : ℝ) * (v (insert i T) - v T)
    rw [hins_card, Nat.add_sub_cancel, hsub1]
    rcases T.eq_empty_or_nonempty with rfl | hT_ne
    · simp [t, hv0]
    · have ht_pos : 1 ≤ t := (ncard_pos).mpr hT_ne
      have hfa : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
        have h : a.factorial = a * (a - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel ha_pos]
          rw [Nat.factorial_succ, Nat.sub_add_cancel ha_pos]
        exact_mod_cast h
      have hft : (t.factorial : ℝ) = (t : ℝ) * ((t - 1).factorial : ℝ) := by
        have h : t.factorial = t * (t - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel ht_pos]
          rw [Nat.factorial_succ, Nat.sub_add_cancel ht_pos]
        exact_mod_cast h
      have hfat : ((a - t).factorial : ℝ) = ((a - t : ℕ) : ℝ) * ((a - 1 - t).factorial : ℝ) := by
        have hpos_at : 1 ≤ a - t := by omega
        have hEq : a - t - 1 = a - 1 - t := by omega
        have h : (a - t).factorial = (a - t) * (a - 1 - t).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos_at]
          rw [Nat.factorial_succ, Nat.sub_add_cancel hpos_at, hEq]
        exact_mod_cast h
      have hcast_at : ((a - t : ℕ) : ℝ) = (a : ℝ) - (t : ℝ) :=
        Nat.cast_sub (by omega : t ≤ a)
      push_cast
      rw [hft, hfat, hcast_at]
      have hfa' : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := hfa
      field_simp [haf_ne, ha1f_ne]
      rw [hfa']
      ring
  rw [hshap, hpot]

/-! ## 2. Potential Recursion, Finite Differences, and Shapley Lemmas (`Lemma B.2`) -/

theorem potential_empty {V : Type*} (g : Set V → ℝ) : potential g ∅ = 0 := by
  have hempty : {S : Set V | S.Nonempty ∧ S ⊆ ∅} = ∅ := by
    ext S
    refine ⟨fun ⟨⟨x, hx⟩, hsub⟩ ↦ False.elim (notMem_empty x (hsub hx)),
      fun h ↦ False.elim (notMem_empty S h)⟩
  rw [potential, hempty, finsum_mem_empty]

theorem potential_nonneg {V : Type*} [Finite V] {g : Set V → ℝ} (hg : ∀ S : Set V, 0 ≤ g S)
    (A : Set V) : 0 ≤ potential g A := by
  refine finsum_mem_nonneg' (toFinite _) fun S _ ↦ ?_
  exact mul_nonneg (by positivity) (hg S)

theorem potential_mono_fn {V : Type*} [Finite V] {g₁ g₂ : Set V → ℝ} (A : Set V)
    (h : ∀ S ⊆ A, S.Nonempty → g₁ S ≤ g₂ S) :
    potential g₁ A ≤ potential g₂ A := by
  refine finsum_mem_le_finsum_mem' (toFinite _) fun S hS ↦ ?_
  exact mul_le_mul_of_nonneg_left (h S hS.2 hS.1) (by positivity)

theorem potential_eq_zero_of_forall_eq_zero {V : Type*} [Finite V] {g : Set V → ℝ} {A : Set V}
    (h : ∀ S ⊆ A, S.Nonempty → g S = 0) :
    potential g A = 0 := by
  rw [potential]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun S hS ↦ ?_
  rw [h S hS.2 hS.1, mul_zero]

theorem potential_sub {V : Type*} [Finite V] (g₁ g₂ : Set V → ℝ) (A : Set V) :
    potential (fun S ↦ g₁ S - g₂ S) A = potential g₁ A - potential g₂ A := by
  rw [potential, potential, potential, ← finsum_mem_sub_distrib _ _ (toFinite _)]
  refine finsum_mem_congr rfl fun S _ ↦ ?_
  ring

theorem shapleyShare_sub {V : Type*} [Finite V] (g₁ g₂ : Set V → ℝ) (S : Set V) (i : V) :
    shapleyShare (fun T ↦ g₁ T - g₂ T) S i = shapleyShare g₁ S i - shapleyShare g₂ S i := by
  classical
  by_cases hi : i ∈ S
  · cases nonempty_fintype V
    simp only [shapleyShare, dif_pos hi, finsum_eq_sum_of_fintype]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine congrArg (· / (S.ncard.factorial : ℝ)) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    ring
  · simp [shapleyShare, dif_neg hi]

theorem shapleyShare_finsum_mem {V : Type*} [Finite V] (r : V → ℝ) {S : Set V} {i : V}
    (hi : i ∈ S) :
    shapleyShare (fun T ↦ ∑ᶠ j ∈ T, r j) S i = r i := by
  classical
  have hsf_ne : (S.ncard.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero S.ncard)
  rw [shapleyShare, dif_pos hi, ← finsum_mem_univ]
  have hcongr : (∑ᶠ σ ∈ (univ : Set (Fin S.ncard ≃ ↥S)),
      ((∑ᶠ j ∈ insert i (arrivalPredecessors σ ⟨i, hi⟩), r j) -
        ∑ᶠ j ∈ arrivalPredecessors σ ⟨i, hi⟩, r j)) =
      ∑ᶠ _ ∈ (univ : Set (Fin S.ncard ≃ ↥S)), r i := by
    refine finsum_mem_congr rfl fun σ _ ↦ ?_
    have hi_notMem : i ∉ arrivalPredecessors σ ⟨i, hi⟩ :=
      fun h ↦ (arrivalPredecessors_subset_sdiff σ hi h).2 rfl
    rw [finsum_mem_insert r hi_notMem (toFinite _), add_sub_cancel_right]
  have huniv_fin : (univ : Set (Fin S.ncard ≃ ↥S)).Finite := by
    cases nonempty_fintype V
    exact toFinite _
  rw [hcongr, finsum_mem_const _ huniv_fin, ncard_univ, natCard_equiv_fin_set rfl,
    mul_div_cancel_left₀ _ hsf_ne]

theorem potential_finsum_mem {V : Type*} [Finite V] (r : V → ℝ) (A : Set V) :
    potential (fun T ↦ ∑ᶠ j ∈ T, r j) A = ∑ᶠ j ∈ A, r j := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      potential (fun T ↦ ∑ᶠ j ∈ T, r j) B = ∑ᶠ j ∈ B, r j from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | ⟨i, hiB⟩
    · rw [potential_empty, finsum_mem_empty]
    · have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have h0 : (∑ᶠ j ∈ (∅ : Set V), r j) = 0 := finsum_mem_empty
      have hid := potential_identity (fun T ↦ ∑ᶠ j ∈ T, r j) h0 B i hiB
      rw [shapleyShare_finsum_mem r hiB, ih _ hlt (B \ {i}) rfl] at hid
      have hsplit := finsum_mem_add_sdiff (f := r) (singleton_subset_iff.mpr hiB) (toFinite B)
      rw [finsum_mem_singleton] at hsplit
      linarith

theorem shapleyShare_sum {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0) (S : Set V) :
    (∑ᶠ i ∈ S, shapleyShare g S i) = g S := by
  cases nonempty_fintype V
  classical
  let s := S.ncard
  have hsf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [← finsum_set_coe_eq_finsum_mem S, finsum_eq_sum_of_fintype]
  have hterm : ∀ x : ↥S, shapleyShare g S x.1 =
      (∑ σ : Fin s ≃ ↥S,
        (g (insert x.1 (arrivalPredecessors σ x)) - g (arrivalPredecessors σ x))) /
        (s.factorial : ℝ) := by
    intro x
    simp only [shapleyShare, dif_pos x.2, Subtype.coe_eta]
    rw [finsum_eq_sum_of_fintype]
  simp_rw [hterm, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have htele : ∀ σ : Fin s ≃ ↥S,
      (∑ x : ↥S, (g (insert x.1 (arrivalPredecessors σ x)) - g (arrivalPredecessors σ x))) =
        g S := by
    intro σ
    rw [← Equiv.sum_comp σ]
    let pref : ℕ → Set V := fun m ↦ {j : V | ∃ hj : j ∈ S, (σ.symm ⟨j, hj⟩ : ℕ) < m}
    have hpref_zero : pref 0 = ∅ := by
      ext j
      simp [pref]
    have hpref_full : pref s = S := by
      ext j
      refine ⟨fun ⟨hjS, _⟩ ↦ hjS, fun hjS ↦ ⟨hjS, (σ.symm ⟨j, hjS⟩).2⟩⟩
    have hstep : ∀ k : Fin s,
        g (insert (σ k).1 (arrivalPredecessors σ (σ k))) - g (arrivalPredecessors σ (σ k)) =
          g (pref (k.1 + 1)) - g (pref k.1) := by
      intro k
      have h1 : arrivalPredecessors σ (σ k) = pref k.1 := by
        ext j
        simp only [arrivalPredecessors, pref, σ.symm_apply_apply]
        rfl
      have h2 : insert (σ k).1 (pref k.1) = pref (k.1 + 1) := by
        ext j
        simp only [mem_insert_iff, pref]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hjS, hlt⟩)
          · refine ⟨(σ k).2, ?_⟩
            rw [Subtype.coe_eta, σ.symm_apply_apply]
            exact Nat.lt_succ_self k.1
          · exact ⟨hjS, Nat.lt_succ_of_lt hlt⟩
        · rintro ⟨hjS, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | hEq
          · exact Or.inr ⟨hjS, hlt'⟩
          · left
            have hfin : σ.symm ⟨j, hjS⟩ = k := Fin.ext hEq
            have hsub : (⟨j, hjS⟩ : ↥S) = σ k := (σ.symm_apply_eq).mp hfin
            exact congrArg Subtype.val hsub
      rw [h1, h2]
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (pref (m + 1)) - g (pref m)) s,
      Finset.sum_range_sub (fun m ↦ g (pref m)) s, hpref_full, hpref_zero, hg0, sub_zero]
  simp_rw [htele, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (Fin s ≃ ↥S) = s.factorial := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_equiv_fin_set rfl
  rw [hcard, nsmul_eq_mul, ← div_eq_mul_inv, mul_div_cancel_left₀ _ hsf_ne]

theorem potential_recursion {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (S : Set V) :
    (S.ncard : ℝ) * potential g S = g S + ∑ᶠ j ∈ S, potential g (S \ {j}) := by
  have hsum := shapleyShare_sum hg0 S
  have hid : (∑ᶠ j ∈ S, shapleyShare g S j) =
      ∑ᶠ j ∈ S, (potential g S - potential g (S \ {j})) :=
    finsum_mem_congr rfl fun j hj ↦ potential_identity g hg0 S j hj
  rw [hid, finsum_mem_sub_distrib _ _ (toFinite S), finsum_mem_const S (toFinite S)] at hsum
  linarith

private lemma insert_sdiff_self_of_notMem {V : Type*} {X : Set V} {k : V} (hk : k ∉ X) :
    insert k X \ {k} = X := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun hEq ↦ hk (hEq ▸ hx)⟩⟩

private noncomputable def potDiff {V : Type*} (g : Set V → ℝ) (k : V) (X : Set V) : ℝ :=
  potential g (insert k X) - potential g X

private lemma shapleyShare_eq_potDiff {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {S : Set V} {i : V} (hi : i ∈ S) :
    shapleyShare g S i = potDiff g i (S \ {i}) := by
  rw [potential_identity g hg0 S i hi, potDiff, insert_sdiff_singleton, insert_eq_of_mem hi]

private lemma potDiff_recursion {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {k : V} {X : Set V} (hk : k ∉ X) :
    ((X.ncard + 1 : ℕ) : ℝ) * potDiff g k X =
      (g (insert k X) - g X) + ∑ᶠ j ∈ X, potDiff g k (X \ {j}) := by
  have h1 := potential_recursion hg0 (insert k X)
  have h2 := potential_recursion hg0 X
  rw [ncard_insert_of_notMem hk, finsum_mem_insert _ hk (toFinite X),
    insert_sdiff_self_of_notMem hk] at h1
  have hcongr : (∑ᶠ j ∈ X, potential g (insert k X \ {j})) =
      ∑ᶠ j ∈ X, potential g (insert k (X \ {j})) := by
    refine finsum_mem_congr rfl fun j hjX ↦ ?_
    have hkj : k ≠ j := fun hEq ↦ hk (hEq ▸ hjX)
    rw [insert_sdiff_singleton_comm hkj]
  rw [hcongr] at h1
  have hdiff : (∑ᶠ j ∈ X, potDiff g k (X \ {j})) =
      (∑ᶠ j ∈ X, potential g (insert k (X \ {j}))) - ∑ᶠ j ∈ X, potential g (X \ {j}) := by
    simp only [potDiff]
    exact finsum_mem_sub_distrib _ _ (toFinite X)
  rw [hdiff, potDiff]
  push_cast at h1 ⊢
  linarith

private lemma potDiff_nonneg {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (hmono : IsMonotoneGame g) {X : Set V} {k : V} (hk : k ∉ X) :
    0 ≤ potDiff g k X := by
  suffices h : ∀ n : ℕ, ∀ Y : Set V, Y.ncard = n → ∀ m ∉ Y, 0 ≤ potDiff g m Y from
    h X.ncard X rfl k hk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hcard m hm
    have hrec := potDiff_recursion hg0 hm
    have hinc : 0 ≤ g (insert m Y) - g Y :=
      sub_nonneg.mpr (hmono Y (insert m Y) (subset_insert m Y))
    have hsum : 0 ≤ ∑ᶠ j ∈ Y, potDiff g m (Y \ {j}) := by
      refine finsum_mem_nonneg' (toFinite Y) fun j hjY ↦ ?_
      have hlt : (Y \ {j}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hjY
      exact ih _ hlt (Y \ {j}) rfl m fun hm' ↦ hm hm'.1
    have hpos : (0 : ℝ) < ((Y.ncard + 1 : ℕ) : ℝ) := by positivity
    nlinarith

theorem shapleyShare_nonneg {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (hmono : IsMonotoneGame g) (S : Set V) (i : V) :
    0 ≤ shapleyShare g S i := by
  by_cases hi : i ∈ S
  · rw [shapleyShare_eq_potDiff hg0 hi]
    exact potDiff_nonneg hg0 hmono fun h ↦ h.2 rfl
  · simp [shapleyShare, dif_neg hi]

private lemma potDiff_eq_zero_of_null {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {B : Set V} {k : V} (hkB : k ∉ B) (hnull : ∀ Y ⊆ B, g (insert k Y) = g Y)
    {X : Set V} (hXB : X ⊆ B) :
    potDiff g k X = 0 := by
  suffices h : ∀ n : ℕ, ∀ Y : Set V, Y.ncard = n → Y ⊆ B → potDiff g k Y = 0 from
    h X.ncard X rfl hXB
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hcard hYB
    have hkY : k ∉ Y := fun h ↦ hkB (hYB h)
    have hrec := potDiff_recursion hg0 hkY
    rw [hnull Y hYB, sub_self, zero_add] at hrec
    have hsum : (∑ᶠ j ∈ Y, potDiff g k (Y \ {j})) = 0 := by
      refine finsum_mem_eq_zero_of_forall_eq_zero fun j hjY ↦ ?_
      have hlt : (Y \ {j}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hjY
      exact ih _ hlt (Y \ {j}) rfl (sdiff_subset.trans hYB)
    rw [hsum] at hrec
    have hpos : ((Y.ncard + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hrec).resolve_left hpos

private lemma potential_union_nullPlayers {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {A M : Set V} (hMA : M ⊆ A)
    (hnull : ∀ k ∈ A \ M, ∀ Y ⊆ A, g (insert k Y) = g Y)
    {C D : Set V} (hCM : C ⊆ M) (hD : D ⊆ A \ M) :
    potential g (C ∪ D) = potential g C := by
  suffices h : ∀ n : ℕ, ∀ E : Set V, E.ncard = n → E ⊆ A \ M →
      potential g (C ∪ E) = potential g C from
    h D.ncard D rfl hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E hcard hE
    rcases E.eq_empty_or_nonempty with rfl | ⟨k, hkE⟩
    · rw [union_empty]
    · have hkAM : k ∈ A \ M := hE hkE
      let E' := E \ {k}
      have hlt : E'.ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hkE
      have hkCE' : k ∉ C ∪ E' := by
        rintro (hkC | hkE')
        · exact hkAM.2 (hCM hkC)
        · exact hkE'.2 rfl
      have hCE'_sub : C ∪ E' ⊆ A \ {k} := by
        intro x hx
        refine ⟨?_, fun hxk ↦ hkCE' (hxk ▸ hx)⟩
        rcases hx with hxC | hxE'
        · exact hMA (hCM hxC)
        · exact (hE hxE'.1).1
      have hpd : potDiff g k (C ∪ E') = 0 :=
        potDiff_eq_zero_of_null hg0 (fun h ↦ h.2 rfl)
          (fun Y hY ↦ hnull k hkAM Y (hY.trans sdiff_subset)) hCE'_sub
      have hins : insert k (C ∪ E') = C ∪ E := by
        rw [← union_insert, insert_sdiff_singleton, insert_eq_of_mem hkE]
      have hEq : potential g (C ∪ E) = potential g (C ∪ E') := by
        rw [← hins]
        linarith [show potential g (insert k (C ∪ E')) - potential g (C ∪ E') = 0 from hpd]
      rw [hEq, ih _ hlt E' rfl (sdiff_subset.trans hE)]

theorem potential_eq_of_nullPlayers {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {A M : Set V} (hMA : M ⊆ A) (hnull : ∀ k ∈ A \ M, ∀ Y ⊆ A, g (insert k Y) = g Y) :
    potential g A = potential g M := by
  have h := potential_union_nullPlayers hg0 hMA hnull Subset.rfl Subset.rfl
  rwa [union_sdiff_cancel hMA] at h

theorem shapleyShare_eq_of_nullPlayers {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    {A M : Set V} (hMA : M ⊆ A) (hnull : ∀ k ∈ A \ M, ∀ Y ⊆ A, g (insert k Y) = g Y)
    {i : V} (hiM : i ∈ M) :
    shapleyShare g A i = shapleyShare g M i := by
  have hiA : i ∈ A := hMA hiM
  rw [potential_identity g hg0 A i hiA, potential_identity g hg0 M i hiM,
    potential_eq_of_nullPlayers hg0 hMA hnull]
  have hsub : potential g ((M \ {i}) ∪ (A \ M)) = potential g (M \ {i}) :=
    potential_union_nullPlayers hg0 hMA hnull sdiff_subset Subset.rfl
  have hunion : (M \ {i}) ∪ (A \ M) = A \ {i} := by
    ext x
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hxM, hxi⟩ | ⟨hxA, hxM⟩)
      · exact ⟨hMA hxM, hxi⟩
      · exact ⟨hxA, fun hxi ↦ hxM (hxi ▸ hiM)⟩
    · rintro ⟨hxA, hxi⟩
      by_cases hxM : x ∈ M
      · exact Or.inl ⟨hxM, hxi⟩
      · exact Or.inr ⟨hxA, hxM⟩
  rw [hunion] at hsub
  rw [hsub]

private lemma potDiff_mono_insert {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (hsup : IsSupermodular g) {B : Set V} {i k : V} (hiB : i ∉ B) (hkB : k ∉ B) (hik : i ≠ k) :
    potDiff g k B ≤ potDiff g k (insert i B) := by
  suffices h : ∀ n : ℕ, ∀ X : Set V, X.ncard = n →
      ∀ a b : V, a ∉ X → b ∉ X → a ≠ b → potDiff g b X ≤ potDiff g b (insert a X) from
    h B.ncard B rfl i k hiB hkB hik
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hcard a b haX hbX hab
    have hba_ins : b ∉ insert a X := by
      rintro (rfl | hb)
      · exact hab rfl
      · exact hbX hb
    have hrec_ins := potDiff_recursion hg0 hba_ins
    have hrec_X := potDiff_recursion hg0 hbX
    rw [ncard_insert_of_notMem haX, finsum_mem_insert _ haX (toFinite X),
      insert_sdiff_self_of_notMem haX] at hrec_ins
    have hcongr : (∑ᶠ j ∈ X, potDiff g b (insert a X \ {j})) =
        ∑ᶠ j ∈ X, potDiff g b (insert a (X \ {j})) := by
      refine finsum_mem_congr rfl fun j hjX ↦ ?_
      have haj : a ≠ j := fun hEq ↦ haX (hEq ▸ hjX)
      rw [insert_sdiff_singleton_comm haj]
    rw [hcongr] at hrec_ins
    have hsum_le : (∑ᶠ j ∈ X, potDiff g b (X \ {j})) ≤
        ∑ᶠ j ∈ X, potDiff g b (insert a (X \ {j})) := by
      refine finsum_mem_le_finsum_mem' (toFinite X) fun j hjX ↦ ?_
      have hlt : (X \ {j}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hjX
      exact ih _ hlt (X \ {j}) rfl a b (fun h ↦ haX h.1) (fun h ↦ hbX h.1) hab
    have hsup_ab : g (insert b X) - g X ≤ g (insert b (insert a X)) - g (insert a X) := by
      have h := hsup (insert b X) (insert a X)
      have hunion : insert b X ∪ insert a X = insert b (insert a X) := by
        rw [insert_union, union_insert, union_self]
      have hinter : insert b X ∩ insert a X = X := by
        ext x
        simp only [mem_inter_iff, mem_insert_iff]
        refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
        rintro ⟨rfl | hx, rfl | hx⟩
        · exact False.elim (hab rfl)
        · exact hx
        · exact hx
        · exact hx
      rw [hunion, hinter] at h
      linarith
    have hpos : (0 : ℝ) < ((X.ncard + 1 + 1 : ℕ) : ℝ) := by positivity
    push_cast at hrec_ins hrec_X hpos
    nlinarith

theorem shapleyShare_popMono {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (hsup : IsSupermodular g) {T S : Set V} (hTS : T ⊆ S) {i : V} (hi : i ∈ T) :
    shapleyShare g T i ≤ shapleyShare g S i := by
  suffices h : ∀ n : ℕ, ∀ U : Set V, (S \ U).ncard = n → U ⊆ S → i ∈ U →
      shapleyShare g U i ≤ shapleyShare g S i from
    h (S \ T).ncard T rfl hTS hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hcard hUS hiU
    by_cases hEq : S \ U = ∅
    · have hSU : S ⊆ U := sdiff_eq_empty.mp hEq
      rw [Subset.antisymm hUS hSU]
    · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hEq
      have hkS : k ∈ S := hk.1
      have hkU : k ∉ U := hk.2
      let U' := insert k U
      have hU'S : U' ⊆ S := insert_subset hkS hUS
      have hsdiff : S \ U' = (S \ U) \ {k} := by
        ext x
        simp only [U', mem_sdiff, mem_insert_iff, mem_singleton_iff]
        tauto
      have hlt : (S \ U').ncard < n := by
        rw [hsdiff]
        exact hcard ▸ ncard_sdiff_singleton_lt_of_mem hk
      have hstep : shapleyShare g U i ≤ shapleyShare g U' i := by
        let B := U \ {i}
        have hiB : i ∉ B := fun h ↦ h.2 rfl
        have hkB : k ∉ B := fun h ↦ hkU h.1
        have hki : k ≠ i := fun h ↦ hkU (h ▸ hiU)
        have hU'_sdiff : U' \ {i} = insert k B :=
          (insert_sdiff_singleton_comm hki U).symm
        rw [shapleyShare_eq_potDiff hg0 hiU,
          shapleyShare_eq_potDiff hg0 (mem_insert_of_mem k hiU), hU'_sdiff]
        exact potDiff_mono_insert hg0 hsup hkB hiB hki
      exact hstep.trans (ih _ hlt U' rfl hU'S (mem_insert_of_mem k hiU))

theorem shapleyShare_core {V : Type*} [Finite V] {g : Set V → ℝ} (hg0 : g ∅ = 0)
    (hsup : IsSupermodular g) {A T : Set V} (hTA : T ⊆ A) :
    g T ≤ ∑ᶠ i ∈ T, shapleyShare g A i := by
  rw [← shapleyShare_sum hg0 T]
  exact finsum_mem_le_finsum_mem' (toFinite T) fun i hiT ↦
    shapleyShare_popMono hg0 hsup hTA hiT

/-! ## 3. Available Surplus Envelope and Potential Core Bound (`Lemma B.1` & `Prop. B.4`) -/

theorem surplusFn_zero {V : Type*} {v : Set V → ℝ} (hv0 : v ∅ = 0) (r : V → ℝ) :
    surplusFn v r ∅ = 0 := by
  simp [surplusFn, hv0]

theorem surplusFn_supermodular {V : Type*} [Finite V] {v : Set V → ℝ}
    (hsup : IsSupermodular v) (r : V → ℝ) :
    IsSupermodular (surplusFn v r) := by
  intro S T
  have hv_st := hsup S T
  have hr_st := finsum_mem_union_inter (f := r) (toFinite S) (toFinite T)
  simp only [surplusFn]
  linarith

theorem availableSurplus_isGreatest {V : Type*} [Finite V] (w : Set V → ℝ) (A : Set V) :
    IsGreatest {x : ℝ | ∃ T ⊆ A, x = w T} (availableSurplus w A) := by
  let s : Set ℝ := {x : ℝ | ∃ T ⊆ A, x = w T}
  have hs_fin : s.Finite := by
    refine ((toFinite (univ : Set (Set V))).image w).subset ?_
    rintro _ ⟨T, -, rfl⟩
    exact ⟨T, mem_univ T, rfl⟩
  have hs_ne : s.Nonempty := ⟨w ∅, ∅, empty_subset A, rfl⟩
  exact ⟨hs_ne.csSup_mem hs_fin, fun _ hx ↦ le_csSup hs_fin.bddAbove hx⟩

theorem le_availableSurplus {V : Type*} [Finite V] {w : Set V → ℝ} {T A : Set V} (hTA : T ⊆ A) :
    w T ≤ availableSurplus w A :=
  (availableSurplus_isGreatest w A).2 ⟨T, hTA, rfl⟩

theorem exists_subset_eq_availableSurplus {V : Type*} [Finite V] (w : Set V → ℝ) (A : Set V) :
    ∃ T ⊆ A, w T = availableSurplus w A := by
  rcases (availableSurplus_isGreatest w A).1 with ⟨T, hTA, hEq⟩
  exact ⟨T, hTA, hEq.symm⟩

theorem availableSurplus_le_iff {V : Type*} [Finite V] {w : Set V → ℝ} {A : Set V} {c : ℝ} :
    availableSurplus w A ≤ c ↔ ∀ T ⊆ A, w T ≤ c := by
  refine ⟨fun h T hTA ↦ (le_availableSurplus hTA).trans h, fun h ↦ ?_⟩
  rcases exists_subset_eq_availableSurplus w A with ⟨T, hTA, hEq⟩
  rw [← hEq]
  exact h T hTA

theorem availableSurplus_zero {V : Type*} [Finite V] {w : Set V → ℝ} (hw0 : w ∅ = 0) :
    availableSurplus w ∅ = 0 := by
  refine le_antisymm ?_ (hw0 ▸ le_availableSurplus (empty_subset ∅))
  rw [availableSurplus_le_iff]
  intro T hT
  rw [subset_empty_iff.mp hT, hw0]

theorem availableSurplus_nonneg {V : Type*} [Finite V] {w : Set V → ℝ} (hw0 : w ∅ = 0)
    (A : Set V) : 0 ≤ availableSurplus w A :=
  hw0 ▸ le_availableSurplus (empty_subset A)

theorem availableSurplus_mono {V : Type*} [Finite V] (w : Set V → ℝ) :
    IsMonotoneGame (availableSurplus w) := by
  intro A B hAB
  rw [availableSurplus_le_iff]
  intro T hTA
  exact le_availableSurplus (hTA.trans hAB)

theorem availableSurplus_supermodular {V : Type*} [Finite V] {w : Set V → ℝ}
    (hsup : IsSupermodular w) :
    IsSupermodular (availableSurplus w) := by
  intro A B
  rcases exists_subset_eq_availableSurplus w A with ⟨X, hXA, hX⟩
  rcases exists_subset_eq_availableSurplus w B with ⟨Y, hYB, hY⟩
  have hXY := hsup X Y
  have hU : w (X ∪ Y) ≤ availableSurplus w (A ∪ B) :=
    le_availableSurplus (union_subset_union hXA hYB)
  have hI : w (X ∩ Y) ≤ availableSurplus w (A ∩ B) :=
    le_availableSurplus (inter_subset_inter hXA hYB)
  linarith

theorem availableSurplus_eq_self_of_mono {V : Type*} [Finite V] {w : Set V → ℝ}
    (hmono : IsMonotoneGame w) (A : Set V) :
    availableSurplus w A = w A := by
  refine le_antisymm ?_ (le_availableSurplus Subset.rfl)
  rw [availableSurplus_le_iff]
  exact fun T hTA ↦ hmono T A hTA

theorem availableSurplus_eq_of_isStrictRecord {V : Type*} [Finite V] {w : Set V → ℝ} {S : Set V}
    (hS : IsStrictRecord w S) :
    availableSurplus w S = w S := by
  refine le_antisymm ?_ (le_availableSurplus Subset.rfl)
  rw [availableSurplus_le_iff]
  intro T hTS
  rcases eq_or_ssubset_of_subset hTS with rfl | hssub
  · exact le_rfl
  · exact (hS.2 T hssub).le

theorem shapleyShare_availableSurplus_pos {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) {S : Set V} (hS : IsStrictRecord w S) {i : V} (hi : i ∈ S) :
    0 < shapleyShare (availableSurplus w) S i := by
  let u := availableSurplus w
  have hu0 : u ∅ = 0 := availableSurplus_zero hw0
  have hu_mono : IsMonotoneGame u := availableSurplus_mono w
  rw [shapleyShare_eq_potDiff hu0 hi]
  have hi_not : i ∉ S \ {i} := fun h ↦ h.2 rfl
  have hrec := potDiff_recursion hu0 hi_not
  rw [insert_sdiff_singleton, insert_eq_of_mem hi] at hrec
  have huS : u S = w S := availableSurplus_eq_of_isStrictRecord hS
  rcases exists_subset_eq_availableSurplus w (S \ {i}) with ⟨T, hTSi, hT⟩
  have hT_ssub : T ⊂ S := ⟨hTSi.trans sdiff_subset, fun hST ↦ (hTSi (hST hi)).2 rfl⟩
  have hstrict : u (S \ {i}) < u S := by
    change availableSurplus w (S \ {i}) < u S
    rw [← hT, huS]
    exact hS.2 T hT_ssub
  have hsum_nonneg : 0 ≤ ∑ᶠ j ∈ S \ {i}, potDiff u i ((S \ {i}) \ {j}) :=
    finsum_mem_nonneg' (toFinite _) fun j _ ↦
      potDiff_nonneg hu0 hu_mono fun h ↦ hi_not h.1
  have hpos : (0 : ℝ) < (((S \ {i}).ncard + 1 : ℕ) : ℝ) := by positivity
  nlinarith

theorem availableSurplus_exists_minMaximizer {V : Type*} [Finite V] {w : Set V → ℝ}
    (hsup : IsSupermodular w) (A : Set V) :
    ∃ M ⊆ A, w M = availableSurplus w A ∧
      (M.Nonempty → IsStrictRecord w M) ∧
      (∀ S ⊆ A, IsStrictRecord w S → S ⊆ M) ∧
      (∀ k ∈ A \ M, ∀ Y ⊆ A,
        availableSurplus w (insert k Y) = availableSurplus w Y) := by
  let u := availableSurplus w
  let maxSet : Set (Set V) := {T : Set V | T ⊆ A ∧ w T = u A}
  rcases exists_subset_eq_availableSurplus w A with ⟨T₀, hT₀A, hT₀_eq⟩
  obtain ⟨M, ⟨hMA, hM_eq⟩, hM_min⟩ :=
    Set.exists_min_image maxSet Set.ncard (toFinite maxSet) ⟨T₀, hT₀A, hT₀_eq⟩
  refine ⟨M, hMA, hM_eq, ?_, ?_, ?_⟩
  · intro hM_ne
    refine ⟨hM_ne, fun T hTM ↦ ?_⟩
    have hle : w T ≤ w M := hM_eq.symm ▸ le_availableSurplus (hTM.subset.trans hMA)
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hmin := hM_min T ⟨hTM.subset.trans hMA, hEq.trans hM_eq⟩
    exact (ncard_lt_ncard hTM).not_ge hmin
  · intro S hSA hS_rec
    by_contra hnot_sub
    have hssub : S ∩ M ⊂ S :=
      ⟨inter_subset_left, fun hsub ↦ hnot_sub (hsub.trans inter_subset_right)⟩
    have hlt : w (S ∩ M) < w S := hS_rec.2 (S ∩ M) hssub
    have hsup_MS := hsup M S
    rw [inter_comm] at hsup_MS
    have hub : w (M ∪ S) ≤ u A := le_availableSurplus (union_subset hMA hSA)
    linarith
  · intro k hkAM Y hYA
    refine le_antisymm ?_ (availableSurplus_mono w Y (insert k Y) (subset_insert k Y))
    have hMAk : M ⊆ A \ {k} := fun x hxM ↦ ⟨hMA hxM, fun hxk ↦ hkAM.2 (hxk ▸ hxM)⟩
    have huAk : u (A \ {k}) = u A :=
      le_antisymm (availableSurplus_mono w _ _ sdiff_subset) (hM_eq ▸ le_availableSurplus hMAk)
    let Y' := Y \ {k}
    have hins : insert k Y' = insert k Y := insert_sdiff_singleton
    have hunion_sub : insert k Y' ∪ (A \ {k}) ⊆ A :=
      union_subset (insert_subset hkAM.1 (sdiff_subset.trans hYA)) sdiff_subset
    have hinter_eq : insert k Y' ∩ (A \ {k}) = Y' := by
      ext x
      simp only [Y', mem_inter_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | ⟨hxY, hxk⟩, -, hxk'⟩
        · exact False.elim (hxk' rfl)
        · exact ⟨hxY, hxk⟩
      · rintro ⟨hxY, hxk⟩
        exact ⟨Or.inr ⟨hxY, hxk⟩, hYA hxY, hxk⟩
    have hu_sup := availableSurplus_supermodular hsup (insert k Y') (A \ {k})
    have h1 : u (insert k Y' ∪ (A \ {k})) ≤ u A := availableSurplus_mono w _ _ hunion_sub
    have h2 : u Y' ≤ u Y := availableSurplus_mono w _ _ sdiff_subset
    change u (insert k Y') + u (A \ {k}) ≤ u (insert k Y' ∪ (A \ {k})) + u (insert k Y' ∩ (A \ {k}))
      at hu_sup
    rw [hinter_eq, huAk] at hu_sup
    rw [← hins]
    linarith

theorem isMonotoneGame_of_supermodular {V : Type*} [Finite V] {g : Set V → ℝ}
    (hg0 : g ∅ = 0) (hsup : IsSupermodular g) (hsolo : ∀ i : V, 0 ≤ g {i}) :
    IsMonotoneGame g := by
  have hstep : ∀ X : Set V, ∀ k ∉ X, g X ≤ g (insert k X) := by
    intro X k hk
    have h := hsup X {k}
    have hunion : X ∪ {k} = insert k X := union_singleton
    have hinter : X ∩ {k} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hx rfl
      exact hk hx
    rw [hunion, hinter, hg0] at h
    linarith [hsolo k]
  intro S T hST
  suffices h : ∀ n : ℕ, ∀ U : Set V, (T \ U).ncard = n → U ⊆ T → g U ≤ g T from
    h (T \ S).ncard S rfl hST
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hcard hUT
    by_cases hEq : T \ U = ∅
    · rw [Subset.antisymm hUT (sdiff_eq_empty.mp hEq)]
    · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hEq
      let U' := insert k U
      have hsdiff : T \ U' = (T \ U) \ {k} := by
        ext x
        simp only [U', mem_sdiff, mem_insert_iff, mem_singleton_iff]
        tauto
      have hlt : (T \ U').ncard < n := by
        rw [hsdiff]
        exact hcard ▸ ncard_sdiff_singleton_lt_of_mem hk
      exact (hstep U k hk.2).trans (ih _ hlt U' rfl (insert_subset hk.1 hUT))

theorem isStrictRecord_of_supermodular {V : Type*} [Finite V] {g : Set V → ℝ}
    (hg0 : g ∅ = 0) (hsup : IsSupermodular g) (hsolo : ∀ i : V, 0 < g {i})
    {S : Set V} (hne : S.Nonempty) :
    IsStrictRecord g S := by
  have hmono : IsMonotoneGame g :=
    isMonotoneGame_of_supermodular hg0 hsup fun i ↦ (hsolo i).le
  refine ⟨hne, fun T hTS ↦ ?_⟩
  obtain ⟨k, hkS, hkT⟩ := exists_of_ssubset hTS
  have h := hsup T {k}
  have hunion : T ∪ {k} = insert k T := union_singleton
  have hinter : T ∩ {k} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro hx rfl
    exact hkT hx
  rw [hunion, hinter, hg0] at h
  have hle : g (insert k T) ≤ g S := hmono (insert k T) S (insert_subset hkS hTS.subset)
  linarith [hsolo k]

private lemma exists_le_of_finsum_mem_le {V : Type*} [Finite V] {T : Set V} (hne : T.Nonempty)
    {f g : V → ℝ} (hle : (∑ᶠ i ∈ T, f i) ≤ ∑ᶠ i ∈ T, g i) :
    ∃ i ∈ T, f i ≤ g i := by
  by_contra! hlt
  have hT : T.Finite := toFinite T
  rw [finsum_mem_eq_finite_toFinset_sum f hT, finsum_mem_eq_finite_toFinset_sum g hT] at hle
  have hne' : hT.toFinset.Nonempty := hT.toFinset_nonempty.mpr hne
  have hlt_sum : (∑ i ∈ hT.toFinset, g i) < ∑ i ∈ hT.toFinset, f i :=
    Finset.sum_lt_sum_of_nonempty hne' fun i hi ↦ hlt i (hT.mem_toFinset.mp hi)
  exact hlt_sum.not_ge hle

private lemma deterrenceCost_le_potential_of_core {V : Type*} [Finite V]
    {w u : Set V → ℝ} (hu0 : u ∅ = 0) (hu_nonneg : ∀ S : Set V, 0 ≤ u S)
    (hw_le : ∀ S : Set V, w S ≤ u S)
    (hcore : ∀ B T : Set V, T ⊆ B → u T ≤ ∑ᶠ i ∈ T, shapleyShare u B i)
    (norm : DivisionNorm w) (hcoord : IsCoordinating norm) (A : Set V) :
    deterrenceCost norm A ≤ potential u A := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n → deterrenceCost norm B ≤ potential u B from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    by_cases hne : (permittedInPool norm B).Nonempty
    · rcases hcoord B hne with ⟨T, hT_perm, hT_top⟩
      have hT_ne : T.Nonempty := norm.nonempty_of_mem T hT_perm.1
      have hq_sum : (∑ᶠ i ∈ T, bestOffer norm B i) = w T := by
        rw [← norm.pay_sum T hT_perm.1]
        exact finsum_mem_congr rfl fun i hiT ↦ (hT_top i hiT).symm
      have hsum_le : (∑ᶠ i ∈ T, bestOffer norm B i) ≤ ∑ᶠ i ∈ T, shapleyShare u B i := by
        rw [hq_sum]
        exact (hw_le T).trans (hcore B T hT_perm.2)
      obtain ⟨i, hiT, hi_le⟩ := exists_le_of_finsum_mem_le hT_ne hsum_le
      have hi_act : i ∈ activeMembers norm B := ⟨T, hT_perm, hiT⟩
      have hiB : i ∈ B := hT_perm.2 hiT
      have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hdp := deterrenceCost_le_bestOffer_add norm B hi_act
      have hih := ih _ hlt (B \ {i}) rfl
      have hid := potential_identity u hu0 B i hiB
      linarith
    · have hempty : permittedInPool norm B = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [deterrenceCost_eq_zero_of_empty norm B hempty]
      exact potential_nonneg hu_nonneg B

theorem potential_core_bound {V : Type*} [Finite V] {w : Set V → ℝ} (hw0 : w ∅ = 0)
    (hcore : ∀ A T : Set V, T ⊆ A →
      availableSurplus w T ≤ ∑ᶠ i ∈ T, shapleyShare (availableSurplus w) A i)
    (norm : DivisionNorm w) (hcoord : IsCoordinating norm) (A : Set V) :
    deterrenceCost norm A ≤ potential (availableSurplus w) A :=
  deterrenceCost_le_potential_of_core (availableSurplus_zero hw0) (availableSurplus_nonneg hw0)
    (fun _ ↦ le_availableSurplus Subset.rfl) hcore norm hcoord A

/-! ## 4. Generalized Fair Rent Norm, Theorem 2, and Outside Options (`Thm. 2`, `B.3` & `B.5`) -/

theorem exists_generalFairRentNorm {V : Type*} [Finite V] {w : Set V → ℝ} (hw0 : w ∅ = 0) :
    ∃ fairNorm : DivisionNorm w, IsGeneralFairRentNorm w fairNorm := by
  let fairNorm : DivisionNorm w :=
    { menu := {S : Set V | IsStrictRecord w S}
      pay := fun S i ↦ shapleyShare (availableSurplus w) S i
      nonempty_of_mem := fun _ hS ↦ hS.1
      pay_pos := fun _ hS _ hi ↦ shapleyShare_availableSurplus_pos hw0 hS hi
      pay_sum := fun S hS ↦ by
        rw [shapleyShare_sum (availableSurplus_zero hw0) S,
          availableSurplus_eq_of_isStrictRecord hS] }
  exact ⟨fairNorm, rfl, fun _ _ _ _ ↦ rfl⟩

private lemma generalFairRentNorm_topTeam_and_bestOffer {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) (A : Set V)
    (hne : (permittedInPool fairNorm A).Nonempty) :
    ∃ M : Set V, IsTopTeam fairNorm A M ∧ activeMembers fairNorm A ⊆ M ∧
      ∀ i ∈ M, bestOffer fairNorm A i =
        potential (availableSurplus w) A - potential (availableSurplus w) (A \ {i}) := by
  let u := availableSurplus w
  have hu0 : u ∅ = 0 := availableSurplus_zero hw0
  have hu_sup : IsSupermodular u := availableSurplus_supermodular hsup
  obtain ⟨M, hMA, -, hM_rec, hM_sup, hM_null⟩ := availableSurplus_exists_minMaximizer hsup A
  rcases hne with ⟨S₀, hS₀_menu, hS₀A⟩
  have hS₀_rec : IsStrictRecord w S₀ := by
    rw [hfair.1] at hS₀_menu
    exact hS₀_menu
  have hS₀M : S₀ ⊆ M := hM_sup S₀ hS₀A hS₀_rec
  have hM_ne : M.Nonempty := hS₀_rec.1.mono hS₀M
  have hM_menu : M ∈ fairNorm.menu := by
    rw [hfair.1]
    exact hM_rec hM_ne
  have hM_perm : M ∈ permittedInPool fairNorm A := ⟨hM_menu, hMA⟩
  have hact_sub : activeMembers fairNorm A ⊆ M := by
    rintro i ⟨S, ⟨hS_menu, hSA⟩, hiS⟩
    have hS_rec : IsStrictRecord w S := by
      rw [hfair.1] at hS_menu
      exact hS_menu
    exact hM_sup S hSA hS_rec hiS
  have htop : ∀ i ∈ M, fairNorm.pay M i = bestOffer fairNorm A i := by
    intro i hiM
    refine le_antisymm (pay_le_bestOffer fairNorm hM_perm hiM) ?_
    have hi_act : i ∈ activeMembers fairNorm A := ⟨M, hM_perm, hiM⟩
    rcases (bestOffer_isGreatest fairNorm A hi_act).1 with ⟨S, ⟨hS_menu, hSA⟩, hiS, hq⟩
    have hS_rec : IsStrictRecord w S := by
      rw [hfair.1] at hS_menu
      exact hS_menu
    have hSM : S ⊆ M := hM_sup S hSA hS_rec
    rw [hq, hfair.2 S hS_menu i hiS, hfair.2 M hM_menu i hiM]
    exact shapleyShare_popMono hu0 hu_sup hSM hiS
  refine ⟨M, ⟨hM_perm, htop⟩, hact_sub, fun i hiM ↦ ?_⟩
  rw [← htop i hiM, hfair.2 M hM_menu i hiM,
    ← shapleyShare_eq_of_nullPlayers hu0 hMA hM_null hiM,
    potential_identity u hu0 A i (hMA hiM)]

theorem generalFairRentNorm_isCoordinating {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) :
    IsCoordinating fairNorm := by
  intro A hne
  rcases generalFairRentNorm_topTeam_and_bestOffer hw0 hsup fairNorm hfair A hne with
    ⟨M, hM_top, -, -⟩
  exact ⟨M, hM_top⟩

theorem generalFairRentNorm_bestOffer_eq {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) (A : Set V) {i : V}
    (hi : i ∈ activeMembers fairNorm A) :
    bestOffer fairNorm A i =
      potential (availableSurplus w) A - potential (availableSurplus w) (A \ {i}) := by
  have hne : (permittedInPool fairNorm A).Nonempty := by
    rcases hi with ⟨S, hS, -⟩
    exact ⟨S, hS⟩
  rcases generalFairRentNorm_topTeam_and_bestOffer hw0 hsup fairNorm hfair A hne with
    ⟨M, -, hact_sub, hq⟩
  exact hq i (hact_sub hi)

private lemma generalFairRentNorm_potential_eq_zero {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) {A : Set V}
    (hempty : permittedInPool fairNorm A = ∅) :
    potential (availableSurplus w) A = 0 := by
  refine potential_eq_zero_of_forall_eq_zero fun B hBA _ ↦ ?_
  obtain ⟨M, hMB, hM_eq, hM_rec, -, -⟩ := availableSurplus_exists_minMaximizer hsup B
  rcases M.eq_empty_or_nonempty with rfl | hM_ne
  · rw [← hM_eq, hw0]
  · have hM_menu : M ∈ fairNorm.menu := by
      rw [hfair.1]
      exact hM_rec hM_ne
    have hM_perm : M ∈ permittedInPool fairNorm A := ⟨hM_menu, hMB.trans hBA⟩
    rw [hempty] at hM_perm
    exact False.elim (notMem_empty M hM_perm)

theorem generalFairRentNorm_deterrenceCost_eq {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) (A : Set V) :
    deterrenceCost fairNorm A = potential (availableSurplus w) A := by
  have hcoord : IsCoordinating fairNorm :=
    generalFairRentNorm_isCoordinating hw0 hsup fairNorm hfair
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n →
      deterrenceCost fairNorm B = potential (availableSurplus w) B from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    by_cases hne : (permittedInPool fairNorm B).Nonempty
    · rcases (thm_removal_dp fairNorm hcoord B hne).1 with ⟨i, hi_act, hEq⟩
      have hiB : i ∈ B := by
        rcases hi_act with ⟨S, hS, hiS⟩
        exact hS.2 hiS
      have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hq := generalFairRentNorm_bestOffer_eq hw0 hsup fairNorm hfair B hi_act
      have hih := ih _ hlt (B \ {i}) rfl
      linarith
    · have hempty : permittedInPool fairNorm B = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [deterrenceCost_eq_zero_of_empty fairNorm B hempty,
        generalFairRentNorm_potential_eq_zero hw0 hsup fairNorm hfair hempty]

theorem generalFairRentNorm_weightedSeqCharge_eq {V : Type*} [Finite V] {w : Set V → ℝ}
    (hw0 : w ∅ = 0) (hsup : IsSupermodular w) (fairNorm : DivisionNorm w)
    (hfair : IsGeneralFairRentNorm w fairNorm) {A : Set V} {seq : List V}
    (hseq : IsActiveRemovalSeq fairNorm A seq) :
    weightedSeqCharge fairNorm (fun _ ↦ 1) A seq = potential (availableSurplus w) A := by
  induction hseq with
  | nil hempty =>
    simp [weightedSeqCharge, generalFairRentNorm_potential_eq_zero hw0 hsup fairNorm hfair hempty]
  | cons hi _ ih =>
    simp only [weightedSeqCharge, one_mul]
    rw [generalFairRentNorm_bestOffer_eq hw0 hsup fairNorm hfair _ hi, ih]
    ring

theorem thm_fair_defence {V : Type*} [Finite V] (v : Set V → ℝ)
    (hv0 : v ∅ = 0) (hsup : IsSupermodular v) (hpos : ∀ i : V, 0 < v {i}) :
    (∀ norm : DivisionNorm v, IsCoordinating norm →
      ∀ A : Set V, deterrenceCost norm A ≤ potential v A) ∧
    (∃ fairNorm : DivisionNorm v, IsFairDivisionNorm v fairNorm) ∧
    (∀ fairNorm : DivisionNorm v, IsFairDivisionNorm v fairNorm →
      IsCoordinating fairNorm ∧
        (∀ A : Set V, deterrenceCost fairNorm A = potential v A) ∧
        (∀ σ : Fin (univ : Set V).ncard ≃ V,
          (∑ k : Fin (univ : Set V).ncard,
            bestOffer fairNorm (remainingPool σ k) (σ k)) = potential v univ)) := by
  have hv_mono : IsMonotoneGame v :=
    isMonotoneGame_of_supermodular hv0 hsup fun i ↦ (hpos i).le
  have hu_eq_v : availableSurplus v = v := funext (availableSurplus_eq_self_of_mono hv_mono)
  have hrec_eq : {S : Set V | IsStrictRecord v S} = {S : Set V | S.Nonempty} := by
    ext S
    exact ⟨fun h ↦ h.1, isStrictRecord_of_supermodular hv0 hsup hpos⟩
  have hfair_iff : ∀ norm : DivisionNorm v,
      IsFairDivisionNorm v norm ↔ IsGeneralFairRentNorm v norm := by
    intro norm
    rw [IsFairDivisionNorm, IsGeneralFairRentNorm, hrec_eq, hu_eq_v]
  refine ⟨?_, ?_, ?_⟩
  · intro norm hcoord A
    have hle := potential_core_bound hv0
      (fun B T hTB ↦ by rw [hu_eq_v]; exact shapleyShare_core hv0 hsup hTB) norm hcoord A
    rwa [hu_eq_v] at hle
  · rcases exists_generalFairRentNorm hv0 with ⟨fairNorm, hgen⟩
    exact ⟨fairNorm, (hfair_iff fairNorm).mpr hgen⟩
  · intro fairNorm hfair
    have hgen : IsGeneralFairRentNorm v fairNorm := (hfair_iff fairNorm).mp hfair
    refine ⟨generalFairRentNorm_isCoordinating hv0 hsup fairNorm hgen,
      fun A ↦ by rw [generalFairRentNorm_deterrenceCost_eq hv0 hsup fairNorm hgen A, hu_eq_v],
      fun σ ↦ ?_⟩
    let n := (univ : Set V).ncard
    let remNat : ℕ → Set V := fun m ↦ {j : V | m ≤ (σ.symm j : ℕ)}
    have hrem0 : remNat 0 = univ := by
      ext j
      simp [remNat]
    have hremN : remNat n = ∅ := by
      ext j
      change n ≤ (σ.symm j : ℕ) ↔ False
      simp only [iff_false, not_le]
      exact (σ.symm j).2
    have hstep : ∀ k : Fin n,
        bestOffer fairNorm (remainingPool σ k) (σ k) =
          (- potential v (remNat (k.1 + 1))) - (- potential v (remNat k.1)) := by
      intro k
      have hk_mem : σ k ∈ remainingPool σ k := by
        simp [remainingPool]
      have hsing_perm : ({σ k} : Set V) ∈ permittedInPool fairNorm (remainingPool σ k) := by
        refine ⟨?_, singleton_subset_iff.mpr hk_mem⟩
        rw [hfair.1]
        exact singleton_nonempty (σ k)
      have hk_act : σ k ∈ activeMembers fairNorm (remainingPool σ k) :=
        ⟨{σ k}, hsing_perm, mem_singleton (σ k)⟩
      have hq := generalFairRentNorm_bestOffer_eq hv0 hsup fairNorm hgen (remainingPool σ k) hk_act
      rw [hu_eq_v] at hq
      have hpool : remainingPool σ k = remNat k.1 := rfl
      have hsdiff : remainingPool σ k \ {σ k} = remNat (k.1 + 1) := by
        ext j
        change (k ≤ σ.symm j ∧ j ≠ σ k) ↔ k.1 + 1 ≤ (σ.symm j : ℕ)
        rw [Fin.le_def]
        refine ⟨fun ⟨hle, hne⟩ ↦ ?_, fun hle ↦ ⟨Nat.le_of_succ_le hle, ?_⟩⟩
        · refine Nat.succ_le_of_lt (lt_of_le_of_ne hle fun hEq ↦ hne ?_)
          have hfin : σ.symm j = k := Fin.ext hEq.symm
          exact σ.symm_apply_eq.mp hfin
        · rintro rfl
          rw [σ.symm_apply_apply] at hle
          exact absurd hle (Nat.not_succ_le_self k.1)
      rw [hq, hsdiff, hpool]
      ring
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ (- potential v (remNat (m + 1))) - (- potential v (remNat m))) n,
      Finset.sum_range_sub (fun m ↦ - potential v (remNat m)) n,
      hremN, hrem0, potential_empty]
    ring

theorem thm_outside_options {V : Type*} [Finite V] (v : Set V → ℝ) (r : V → ℝ)
    (hv : IsProceedsFn v) (hsup : IsSupermodular v) (hr : ∀ i : V, 0 ≤ r i) :
    let w := surplusFn v r
    let u := availableSurplus w
    (∀ r' : V → ℝ, (∀ i : V, r i ≤ r' i) →
      potential (availableSurplus (surplusFn v r')) univ ≤ potential u univ) ∧
    (∀ norm : DivisionNorm w, IsCoordinating norm →
      ∀ A : Set V, deterrenceCost norm A ≤ potential u A) ∧
    (∃ fairNorm : DivisionNorm w,
      IsGeneralFairRentNorm w fairNorm ∧
      IsCoordinating fairNorm ∧
      (∀ A : Set V, deterrenceCost fairNorm A = potential u A) ∧
      (∀ seq : List V, IsActiveRemovalSeq fairNorm univ seq →
        weightedSeqCharge fairNorm (fun _ ↦ 1) univ seq = potential u univ) ∧
      ((∀ i : V, r i ≤ v {i}) →
        potential u univ = potential v univ - (∑ᶠ i : V, r i) ∧
        ∀ S ∈ fairNorm.menu, ∀ i ∈ S, r i + fairNorm.pay S i = shapleyShare v S i) ∧
      ((∀ i : V, r i < v {i}) → fairNorm.menu = {S : Set V | S.Nonempty})) := by
  let _ := hr
  dsimp only
  set w := surplusFn v r
  set u := availableSurplus w
  have hw0 : w ∅ = 0 := surplusFn_zero hv.1 r
  have hw_sup : IsSupermodular w := surplusFn_supermodular hsup r
  have hu0 : u ∅ = 0 := availableSurplus_zero hw0
  have hu_sup : IsSupermodular u := availableSurplus_supermodular hw_sup
  refine ⟨?_, ?_, ?_⟩
  · intro r' hrr'
    refine potential_mono_fn univ fun S _ _ ↦ ?_
    rw [availableSurplus_le_iff]
    intro T hTS
    have hr_le : (∑ᶠ i ∈ T, r i) ≤ ∑ᶠ i ∈ T, r' i :=
      finsum_mem_le_finsum_mem' (toFinite T) fun i _ ↦ hrr' i
    have hw_le : surplusFn v r' T ≤ w T := by
      simp only [w, surplusFn]
      linarith
    exact hw_le.trans (le_availableSurplus hTS)
  · intro norm hcoord A
    exact potential_core_bound hw0 (fun B T hTB ↦ shapleyShare_core hu0 hu_sup hTB) norm hcoord A
  · rcases exists_generalFairRentNorm hw0 with ⟨fairNorm, hfair⟩
    refine ⟨fairNorm, hfair,
      generalFairRentNorm_isCoordinating hw0 hw_sup fairNorm hfair,
      generalFairRentNorm_deterrenceCost_eq hw0 hw_sup fairNorm hfair,
      fun seq hseq ↦ generalFairRentNorm_weightedSeqCharge_eq hw0 hw_sup fairNorm hfair hseq,
      ?_, ?_⟩
    · intro hr_le
      have hw_solo : ∀ i : V, 0 ≤ w {i} := by
        intro i
        simp only [w, surplusFn, finsum_mem_singleton]
        linarith [hr_le i]
      have hw_mono : IsMonotoneGame w := isMonotoneGame_of_supermodular hw0 hw_sup hw_solo
      have hu_eq_w : u = w := funext (availableSurplus_eq_self_of_mono hw_mono)
      refine ⟨?_, ?_⟩
      · rw [hu_eq_w]
        change potential (fun S ↦ v S - ∑ᶠ j ∈ S, r j) univ = potential v univ - ∑ᶠ i : V, r i
        rw [potential_sub, potential_finsum_mem, finsum_mem_univ]
      · intro S hS i hiS
        rw [hfair.2 S hS i hiS]
        change r i + shapleyShare u S i = shapleyShare v S i
        rw [hu_eq_w]
        change r i + shapleyShare (fun T ↦ v T - ∑ᶠ j ∈ T, r j) S i = shapleyShare v S i
        rw [shapleyShare_sub, shapleyShare_finsum_mem r hiS]
        ring
    · intro hr_lt
      have hw_solo_pos : ∀ i : V, 0 < w {i} := by
        intro i
        simp only [w, surplusFn, finsum_mem_singleton]
        linarith [hr_lt i]
      rw [hfair.1]
      ext S
      exact ⟨fun h ↦ h.1, isStrictRecord_of_supermodular hw0 hw_sup hw_solo_pos⟩

end Deterrence
