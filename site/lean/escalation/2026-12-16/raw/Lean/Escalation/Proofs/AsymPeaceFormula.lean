/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.SymmetricEquilibrium
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Asymmetric Probability of Peace and Disaster Formula

Proves **Lemma OA.6 (`\ref{disaster-formula}`)** (`online.tex`) for general value
supports ($0 \le \underline\theta_i < \bar\theta_i \le \infty$), arbitrary admissible shifts
$k \in \mathbb R$ (`IsAdmissibleShift`), and arbitrary escalation technologies $G$:
1. $1 - q_G(E_k) = \int_{u_{0,k}}^1 \psi_{Q_2}(v_k(u)) e^{-\mathcal Z_k(u)}\,du
   = \int_{u_{0,k}}^1 (1 - v_k(u))\,Q_2(v_k(u))\,e^{-\mathcal Z_k(u)}\,du$;
2. Escalation-technology neutrality $q_{G_1}(E_k) = q_{G_2}(E_k)$, and coincidence with
   `asymPeaceProb` when `HasConvergentMatchingShift Q₁ Q₂` and $k = \kappa$;
3. Symmetric consistency $q_G(E_0) = q_G[F_1]$ when $Q_1 = Q_2$ on $(0, 1)$, and
   $1 - q_G[F_1] = \int_0^1 (1 - u)\,\nu(u)\,\sigma_\nu(u)\,du$.

Also exports `shiftedPeaceProb_eq_integral_min_exposure`, `shiftedPeaceProb_eq_integral_Ioo`, and
`asymFirstConcessionExposure_tail` for `GlobalPeace`.
-/

namespace Escalation

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

private def unitOpenMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitOpenMeasure :=
  ⟨by rw [unitOpenMeasure, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

private def clampedQuantile (F : RegularValueDist) : ℝ → ℝ :=
  (Ico (0 : ℝ) 1).piecewise F.quantileFn (fun _ ↦ 0)

private theorem measurable_clampedQuantile (F : RegularValueDist) :
    Measurable (clampedQuantile F) :=
  F.continuousOn_quantileFn.measurable_piecewise continuousOn_const measurableSet_Ico

private theorem map_clampedQuantile_eq (F : RegularValueDist) :
    unitOpenMeasure.map (clampedQuantile F) = F.μ := by
  have hae : clampedQuantile F =ᵐ[unitOpenMeasure] F.quantileFn := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact piecewise_eq_of_mem _ _ _ ⟨hu.1.le, hu.2⟩
  rw [Measure.map_congr hae]
  exact map_quantile_eq F.measure_compl_Ici_θMin

private theorem prod_map_clampedQuantile_eq₂ (F₁ F₂ : RegularValueDist) :
    (unitOpenMeasure.prod unitOpenMeasure).map
      (Prod.map (clampedQuantile F₁) (clampedQuantile F₂)) = F₁.μ.prod F₂.μ := by
  rw [← Measure.map_prod_map unitOpenMeasure unitOpenMeasure
    (measurable_clampedQuantile F₁) (measurable_clampedQuantile F₂),
    map_clampedQuantile_eq, map_clampedQuantile_eq]

private theorem measure_eq_one_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h0 : μ sᶜ = 0) : μ s = 1 := by
  have h := measure_add_measure_compl hs (μ := μ)
  rw [h0, add_zero, measure_univ] at h
  exact h

private theorem measure_compl_eq_zero_of_eq_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s)
    (h1 : μ s = 1) : μ sᶜ = 0 := by
  rw [measure_compl hs (measure_ne_top μ s), measure_univ, h1, tsub_self]

private theorem ae_mem_interiorInterval (F : RegularValueDist) :
    ∀ᵐ x ∂F.μ, x ∈ F.interiorInterval :=
  ae_iff.mpr F.measure_compl_interiorInterval

private theorem ae_mem_prod_interiorInterval₂ (F₁ F₂ : RegularValueDist) :
    ∀ᵐ θ ∂(F₁.μ.prod F₂.μ),
      θ.1 ∈ F₁.interiorInterval ∧ θ.2 ∈ F₂.interiorInterval := by
  have hm₁ := F₁.isOpen_interiorInterval.measurableSet
  have hm₂ := F₂.isOpen_interiorInterval.measurableSet
  have h1 : F₁.μ F₁.interiorInterval = 1 :=
    measure_eq_one_of_compl_eq_zero F₁.μ hm₁ F₁.measure_compl_interiorInterval
  have h2 : F₂.μ F₂.interiorInterval = 1 :=
    measure_eq_one_of_compl_eq_zero F₂.μ hm₂ F₂.measure_compl_interiorInterval
  have hprod : (F₁.μ.prod F₂.μ) (F₁.interiorInterval ×ˢ F₂.interiorInterval) = 1 := by
    rw [Measure.prod_prod, h1, h2, mul_one]
  exact ae_iff.mpr
    (measure_compl_eq_zero_of_eq_one (F₁.μ.prod F₂.μ) (hm₁.prod hm₂) hprod)

private theorem ae_mem_prod_unitOpen :
    ∀ᵐ u ∂(unitOpenMeasure.prod unitOpenMeasure),
      u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : unitOpenMeasure (Ioo (0 : ℝ) 1) = 1 := by
    rw [unitOpenMeasure, Measure.restrict_apply_self, Real.volume_Ioo]
    norm_num
  have hprod : (unitOpenMeasure.prod unitOpenMeasure) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, h1, mul_one]
  exact ae_iff.mpr
    (measure_compl_eq_zero_of_eq_one (unitOpenMeasure.prod unitOpenMeasure)
      (measurableSet_Ioo.prod measurableSet_Ioo) hprod)

private theorem cdfFn_mem_Ico_of_mem_halfOpen' (F : RegularValueDist) {x : ℝ}
    (hx : x ∈ F.halfOpenSupport) :
    F.cdfFn x ∈ Ico (0 : ℝ) 1 :=
  ⟨ProbabilityTheory.cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩

/-! ### 1. General-Shift Measurability and Integral Representations of `shiftedPeaceProb` -/

private theorem quantileFn_nonneg_all (F : RegularValueDist) (w : ℝ) :
    0 ≤ F.quantileFn w := by
  by_cases hw : w ≤ 0
  · have heq : F.quantileFn w = F.quantileFn 0 := by
      rw [RegularValueDist.quantileFn, RegularValueDist.quantileFn, quantile, quantile,
        if_pos hw, if_pos le_rfl]
    rw [heq, F.quantileFn_zero]
    exact F.θMin_nonneg
  · push Not at hw
    rw [RegularValueDist.quantileFn, quantile, if_neg (not_le.mpr hw)]
    let S := {x : ℝ | w ≤ ProbabilityTheory.cdf F.μ x}
    by_cases hne : S.Nonempty
    · refine le_csInf hne fun x hx ↦ ?_
      by_contra hlt
      push Not at hlt
      have h0 : ProbabilityTheory.cdf F.μ x = 0 :=
        F.cdfFn_of_le_θMin (hlt.le.trans F.θMin_nonneg)
      have hx' : w ≤ ProbabilityTheory.cdf F.μ x := hx
      linarith
    · change 0 ≤ sInf S
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem shiftedLowestRank₁_mem_Icc_all (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) :
    shiftedLowestRank₁ Q₁ Q₂ k ∈ Icc (0 : ℝ) 1 := by
  unfold shiftedLowestRank₁
  have hlb : ∀ u ∈ insert (1 : ℝ) {u ∈ Ioo (0 : ℝ) 1 |
      lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal)}, 0 ≤ u := by
    rintro u (rfl | ⟨hu, _⟩)
    · norm_num
    · exact hu.1.le
  exact ⟨le_csInf (insert_nonempty _ _) hlb, csInf_le ⟨0, hlb⟩ (mem_insert _ _)⟩

private theorem shiftedExposure₁_nonneg_all (F₁ F₂ : RegularValueDist) (k : ℝ) {u : ℝ}
    (hu : u < 1) :
    0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u := by
  unfold shiftedExposure₁
  split_ifs with hle
  · exact le_rfl
  · rw [intervalIntegral.integral_of_le (not_le.mp hle).le]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    exact div_nonneg (quantileFn_nonneg_all F₂ _) (sub_pos.mpr (hs.2.trans_lt hu)).le

private theorem monotoneOn_matchingIndex_Ioo (F : RegularValueDist) :
    MonotoneOn (matchingIndex F.quantileFn) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · let f : ℝ → ℝ := fun s ↦ 1 / (F.quantileFn s * (1 - s))
    have hcont : ContinuousOn f (Ioo (0 : ℝ) 1) := by
      refine continuousOn_const.div
        ((F.continuousOn_quantileFn.mono Ioo_subset_Ico_self).mul
          (continuousOn_const.sub continuousOn_id)) ?_
      intro s hs
      have hqs_pos : 0 < F.quantileFn s :=
        lt_of_le_of_lt F.θMin_nonneg (F.quantileFn_mem_interiorInterval hs).1
      exact (mul_pos hqs_pos (sub_pos.mpr hs.2)).ne'
    have hiv : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → IntervalIntegrable f volume a b :=
      fun a b ha hb ↦
        (hcont.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable
    have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hiv (1 / 2) u₁ h12 hu₁) (hiv u₁ u₂ hu₁ hu₂)
    have hnn : 0 ≤ ∫ s in u₁..u₂, f s := by
      rw [intervalIntegral.integral_of_le hlt.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₁.1.trans hs.1, hs.2.trans_lt hu₂.2⟩
      exact (one_div_pos.mpr (mul_pos
        (lt_of_le_of_lt F.θMin_nonneg (F.quantileFn_mem_interiorInterval hs_Ioo).1)
        (sub_pos.mpr hs_Ioo.2))).le
    change matchingIndex F.quantileFn u₁ ≤ matchingIndex F.quantileFn u₂
    unfold matchingIndex
    linarith

private theorem measurable_clampedShiftedRankMatch (F₁ F₂ : RegularValueDist) (k : ℝ) :
    Measurable ((Ioo (0 : ℝ) 1).piecewise
      (shiftedRankMatch F₁.quantileFn F₂.quantileFn k) (fun _ ↦ 0)) := by
  classical
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let D := {s ∈ Ioo (0 : ℝ) 1 |
    {w ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ s + k ≤ matchingIndex Q₂ w}.Nonempty}
  let v_mono : ℝ → ℝ := fun s ↦
    if s ≤ 0 then 0 else if s ∈ D then shiftedRankMatch Q₁ Q₂ k s else 1
  have hv_mono_mem : ∀ s ∈ D, shiftedRankMatch Q₁ Q₂ k s ∈ Ico (0 : ℝ) 1 := by
    intro s ⟨_, w, hw, hle⟩
    have hlb : ∀ w' ∈ {w' ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ s + k ≤ matchingIndex Q₂ w'},
        0 ≤ w' := fun _ hw' ↦ hw'.1.1.le
    exact ⟨le_csInf ⟨w, hw, hle⟩ hlb, (csInf_le ⟨0, hlb⟩ ⟨hw, hle⟩).trans_lt hw.2⟩
  have hv_mono : Monotone v_mono := by
    intro s₁ s₂ hs
    dsimp only [v_mono]
    by_cases h1 : s₁ ≤ 0
    · rw [if_pos h1]
      by_cases h2 : s₂ ≤ 0
      · rw [if_pos h2]
      · rw [if_neg h2]
        by_cases h2D : s₂ ∈ D
        · rw [if_pos h2D]; exact (hv_mono_mem s₂ h2D).1
        · rw [if_neg h2D]; exact zero_le_one
    · rw [if_neg h1]
      have h2 : ¬ s₂ ≤ 0 := fun h2 ↦ h1 (hs.trans h2)
      rw [if_neg h2]
      by_cases h2D : s₂ ∈ D
      · have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨not_le.mp h1, hs.trans_lt h2D.1.2⟩
        have hidx := monotoneOn_matchingIndex_Ioo F₁ hs₁_Ioo h2D.1 hs
        have h1D : s₁ ∈ D := by
          obtain ⟨w, hw, hle₂⟩ := h2D.2
          exact ⟨hs₁_Ioo, w, hw, by linarith⟩
        rw [if_pos h1D, if_pos h2D]
        refine csInf_le_csInf ⟨0, fun _ hw ↦ hw.1.1.le⟩ h2D.2 ?_
        intro w ⟨hw, hle₂⟩
        exact ⟨hw, by linarith⟩
      · rw [if_neg h2D]
        by_cases h1D : s₁ ∈ D
        · rw [if_pos h1D]; exact (hv_mono_mem s₁ h1D).2.le
        · rw [if_neg h1D]
  have hv_meas : Measurable v_mono := hv_mono.measurable
  have heq : (Ioo (0 : ℝ) 1).piecewise (shiftedRankMatch Q₁ Q₂ k) (fun _ ↦ 0) =
      fun s ↦ if s ∈ Ioo (0 : ℝ) 1 then (if v_mono s < 1 then v_mono s else 0) else 0 := by
    ext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ hs, if_pos hs]
      by_cases hsD : s ∈ D
      · have hv_lt1 : v_mono s < 1 := by
          dsimp only [v_mono]
          rw [if_neg (not_le.mpr hs.1), if_pos hsD]
          exact (hv_mono_mem s hsD).2
        rw [if_pos hv_lt1]
        dsimp only [v_mono]
        rw [if_neg (not_le.mpr hs.1), if_pos hsD]
      · have hv_eq1 : v_mono s = 1 := by
          dsimp only [v_mono]
          rw [if_neg (not_le.mpr hs.1), if_neg hsD]
        rw [hv_eq1, if_neg (lt_irrefl 1)]
        have hempty : {w ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ s + k ≤ matchingIndex Q₂ w} = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hsD ⟨hs, hne⟩
        rw [shiftedRankMatch, hempty, Real.sInf_empty]
    · rw [piecewise_eq_of_notMem _ _ _ hs, if_neg hs]
  rw [heq]
  exact Measurable.ite measurableSet_Ioo
    (Measurable.ite (measurableSet_lt hv_meas measurable_const) hv_meas measurable_const)
    measurable_const

private theorem measurable_clampedShiftedExposure₁ (F₁ F₂ : RegularValueDist) (k : ℝ) :
    Measurable ((Ico (0 : ℝ) 1).piecewise
      (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k) (fun _ ↦ 0)) := by
  classical
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
  have hu₀_Icc := shiftedLowestRank₁_mem_Icc_all Q₁ Q₂ k
  let cv := (Ioo (0 : ℝ) 1).piecewise (shiftedRankMatch Q₁ Q₂ k) (fun _ ↦ 0)
  have hcv_meas : Measurable cv := measurable_clampedShiftedRankMatch F₁ F₂ k
  have hcv_mem : ∀ s, cv s ∈ Ico (0 : ℝ) 1 := by
    intro s
    dsimp only [cv]
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ hs]
      by_cases hne :
          {w ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ s + k ≤ matchingIndex Q₂ w}.Nonempty
      · obtain ⟨w, hw, hle⟩ := hne
        have hlb : ∀ w' ∈ {w' ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ s + k ≤ matchingIndex Q₂ w'},
            0 ≤ w' := fun _ hw' ↦ hw'.1.1.le
        exact ⟨le_csInf ⟨w, hw, hle⟩ hlb, (csInf_le ⟨0, hlb⟩ ⟨hw, hle⟩).trans_lt hw.2⟩
      · rw [shiftedRankMatch, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
        exact ⟨le_rfl, zero_lt_one⟩
    · rw [piecewise_eq_of_notMem _ _ _ hs]
      exact ⟨le_rfl, zero_lt_one⟩
  have hQ₂_cv_meas : Measurable (fun s ↦ Q₂ (cv s)) := by
    have heq : (fun s ↦ Q₂ (cv s)) = fun s ↦ clampedQuantile F₂ (cv s) := by
      ext s
      exact (piecewise_eq_of_mem (Ico (0 : ℝ) 1) F₂.quantileFn (fun _ ↦ 0) (hcv_mem s)).symm
    rw [heq]
    exact (measurable_clampedQuantile F₂).comp hcv_meas
  let g : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (fun s ↦ Q₂ (cv s) / (1 - s)) (fun _ ↦ 0)
  have hg_meas : Measurable g :=
    Measurable.piecewise measurableSet_Ioo
      (hQ₂_cv_meas.div (measurable_const.sub measurable_id)) measurable_const
  have hg_nn : ∀ s, 0 ≤ g s := by
    intro s
    dsimp only [g]
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ hs]
      exact div_nonneg (quantileFn_nonneg_all F₂ _) (sub_pos.mpr hs.2).le
    · rw [piecewise_eq_of_notMem _ _ _ hs]
  let L_enn : ℝ → ℝ≥0∞ := fun u ↦
    if u ≤ u₀ then 0
    else if u < 1 then ∫⁻ s in Ioc u₀ u, ENNReal.ofReal (g s)
    else ⊤
  have hL_mono : Monotone L_enn := by
    intro u₁ u₂ hu
    dsimp only [L_enn]
    split_ifs with h1 h2 h2lt h1lt h2lt'
    · exact le_rfl
    · exact zero_le
    · exact zero_le
    · linarith
    · exact lintegral_mono_set (Ioc_subset_Ioc_right hu)
    · exact le_top
    · linarith
    · linarith
    · exact le_rfl
  have hL_meas : Measurable (fun u ↦ (L_enn u).toReal) :=
    ENNReal.measurable_toReal.comp hL_mono.measurable
  have heq_b₁ : (Ico (0 : ℝ) 1).piecewise (shiftedExposure₁ Q₁ Q₂ k) (fun _ ↦ 0) =
      (Ico (0 : ℝ) 1).piecewise (fun u ↦ (L_enn u).toReal) (fun _ ↦ 0) := by
    ext u
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · rw [piecewise_eq_of_mem _ _ _ hu, piecewise_eq_of_mem _ _ _ hu]
      by_cases hle : u ≤ u₀
      · dsimp only [shiftedExposure₁, L_enn, u₀]
        rw [if_pos hle, if_pos hle, ENNReal.toReal_zero]
      · push Not at hle
        rw [shiftedExposure₁, if_neg (not_le.mpr hle), intervalIntegral.integral_of_le hle.le]
        dsimp only [L_enn]
        rw [if_neg (not_le.mpr hle), if_pos hu.2]
        have hcongr_g : EqOn (fun s ↦ Q₂ (shiftedRankMatch Q₁ Q₂ k s) / (1 - s)) g
            (Ioc u₀ u) := by
          intro s hs
          have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_Icc.1.trans_lt hs.1, hs.2.trans_lt hu.2⟩
          simp [g, cv, piecewise_eq_of_mem _ _ _ hs_Ioo]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr_g]
        by_cases hint : IntegrableOn g (Ioc u₀ u) volume
        · exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
            hg_meas.aestronglyMeasurable
        · have hnot_fin : ¬ HasFiniteIntegral g (volume.restrict (Ioc u₀ u)) :=
            fun hfin ↦ hint ⟨hg_meas.aestronglyMeasurable, hfin⟩
          rw [hasFiniteIntegral_iff_enorm] at hnot_fin
          have henorm : ∀ s, ‖g s‖ₑ = ENNReal.ofReal (g s) :=
            fun s ↦ Real.enorm_eq_ofReal (hg_nn s)
          simp_rw [henorm] at hnot_fin
          have htop : ∫⁻ s in Ioc u₀ u, ENNReal.ofReal (g s) = ⊤ :=
            not_lt_top_iff.mp hnot_fin
          rw [integral_undef hint, htop, ENNReal.toReal_top]
    · simp [piecewise_eq_of_notMem _ _ _ hu]
  rw [heq_b₁]
  exact Measurable.piecewise measurableSet_Ico hL_meas measurable_const

private theorem measurable_shiftedExtendedStrategy₁_all (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (k : ℝ) :
    Measurable (shiftedExtendedStrategy₁ G F₁ F₂ k) := by
  classical
  let cb₁ := (Ico (0 : ℝ) 1).piecewise
    (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k) (fun _ ↦ 0)
  have hcb₁_meas : Measurable cb₁ := measurable_clampedShiftedExposure₁ F₁ F₂ k
  let cH_inv := (Ici (0 : ℝ)).piecewise G.invHazardClock (fun _ ↦ 0)
  have hcH_meas : Measurable cH_inv :=
    G.continuousOn_invHazardClock.measurable_piecewise continuousOn_const measurableSet_Ici
  let τ_meas : ℝ → ℝ := fun x ↦ cH_inv (cb₁ (F₁.cdfFn x))
  have hτ_meas : Measurable τ_meas :=
    hcH_meas.comp (hcb₁_meas.comp F₁.continuous_cdfFn.measurable)
  have heq : shiftedExtendedStrategy₁ G F₁ F₂ k = fun x ↦
      if x < F₁.θMin then 0
      else if ENNReal.ofReal x < F₁.θMax then ENNReal.ofReal (τ_meas x)
      else ⊤ := by
    ext x
    by_cases h1 : x < F₁.θMin
    · simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1]
    · by_cases h2 : ENNReal.ofReal x < F₁.θMax
      · have hx : x ∈ F₁.halfOpenSupport := ⟨not_lt.mp h1, h2⟩
        have hc := cdfFn_mem_Ico_of_mem_halfOpen' F₁ hx
        have hb_nn := shiftedExposure₁_nonneg_all F₁ F₂ k hc.2
        have hcb_eq : cb₁ (F₁.cdfFn x) =
            shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x) :=
          piecewise_eq_of_mem _ _ _ hc
        have hτ_eq : τ_meas x = shiftedPhysicalStrategy₁ G F₁ F₂ k x := by
          dsimp only [τ_meas, shiftedPhysicalStrategy₁]
          rw [hcb_eq]
          exact piecewise_eq_of_mem _ _ _ hb_nn
        simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1, h2, hτ_eq]
      · simp [shiftedExtendedStrategy₁, toExtendedStrategy, h1, h2]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      (ENNReal.measurable_ofReal.comp hτ_meas) measurable_const)

/-- Representation of $q_G(E_k)$ as $\mathbb E_{F_1 \otimes F_2}[\exp(-Z_{12,k})]$, valid for
every escalation technology $G$ and every shift $k \in \mathbb R$ (`main.tex`, Appendix A;
`online.tex`, Online Appendix OD). -/
theorem shiftedPeaceProb_eq_integral_min_exposure (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (k : ℝ) :
    shiftedPeaceProb G F₁ F₂ k =
      ∫ p : ℝ × ℝ, Real.exp (-asymFirstConcessionExposure F₁ F₂ k p) ∂(F₁.μ.prod F₂.μ) := by
  let σ₁ := shiftedExtendedStrategy₁ G F₁ F₂ k
  let σ₂ := shiftedExtendedStrategy₂ G F₁ F₂ k
  have hσ₁_meas : Measurable σ₁ := measurable_shiftedExtendedStrategy₁_all G F₁ F₂ k
  have hσ₂_meas : Measurable σ₂ := measurable_shiftedExtendedStrategy₁_all G F₂ F₁ (-k)
  rw [shiftedPeaceProb, strategyPeaceProb_eq_integral_extSurvivalFn G F₁.μ F₂.μ hσ₁_meas hσ₂_meas]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_prod_interiorInterval₂ F₁ F₂] with p hp
  have hp1_ho : p.1 ∈ F₁.halfOpenSupport := ⟨hp.1.1.le, hp.1.2⟩
  have hp2_ho : p.2 ∈ F₂.halfOpenSupport := ⟨hp.2.1.le, hp.2.2⟩
  have hc1 := cdfFn_mem_Ico_of_mem_halfOpen' F₁ hp1_ho
  have hc2 := cdfFn_mem_Ico_of_mem_halfOpen' F₂ hp2_ho
  have hb1_nn := shiftedExposure₁_nonneg_all F₁ F₂ k hc1.2
  have hb2_nn := shiftedExposure₁_nonneg_all F₂ F₁ (-k) hc2.2
  have hσ1_p : σ₁ p.1 = ENNReal.ofReal
      (G.invHazardClock (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn p.1))) := by
    simp [σ₁, shiftedExtendedStrategy₁, toExtendedStrategy, not_lt.mpr hp1_ho.1, hp1_ho.2,
      shiftedPhysicalStrategy₁]
  have hσ2_p : σ₂ p.2 = ENNReal.ofReal
      (G.invHazardClock (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k (F₂.cdfFn p.2))) := by
    simp [σ₂, shiftedExtendedStrategy₂, toExtendedStrategy, not_lt.mpr hp2_ho.1, hp2_ho.2,
      shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁, shiftedExposure₂]
  rw [hσ1_p, hσ2_p]
  have hmin_eq : min (ENNReal.ofReal
        (G.invHazardClock (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn p.1))))
      (ENNReal.ofReal
        (G.invHazardClock (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k (F₂.cdfFn p.2)))) =
      ENNReal.ofReal (G.invHazardClock (asymFirstConcessionExposure F₁ F₂ k p)) := by
    unfold asymFirstConcessionExposure
    dsimp only [shiftedExposure₂]
    by_cases hle : shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn p.1) ≤
        shiftedExposure₁ F₂.quantileFn F₁.quantileFn (-k) (F₂.cdfFn p.2)
    · have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb1_nn hb2_nn hle
      rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hτ)]
    · have hle' := le_of_not_ge hle
      have hτ := G.strictMonoOn_invHazardClock.monotoneOn hb2_nn hb1_nn hle'
      rw [min_eq_right hle', min_eq_right (ENNReal.ofReal_le_ofReal hτ)]
  have hmin_nn : 0 ≤ asymFirstConcessionExposure F₁ F₂ k p := le_min hb1_nn hb2_nn
  rw [hmin_eq, EscalationTech.extSurvivalFn, if_neg ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (G.invHazardClock_nonneg hmin_nn),
    G.survivalFn_invHazardClock hmin_nn]

/-- Rank-space representation of $q_G(E_k)$ as an iterated integral over $(0, 1)^2$, independent
of the escalation technology $G$. -/
theorem shiftedPeaceProb_eq_integral_Ioo (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (k : ℝ) :
    shiftedPeaceProb G F₁ F₂ k =
      ∫ u in Ioo (0 : ℝ) 1, ∫ w in Ioo (0 : ℝ) 1,
        Real.exp (-min (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u)
          (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k w)) := by
  rw [shiftedPeaceProb_eq_integral_min_exposure G F₁ F₂ k]
  let cb₁ := (Ico (0 : ℝ) 1).piecewise
    (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k) (fun _ ↦ 0)
  let cb₂ := (Ico (0 : ℝ) 1).piecewise
    (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k) (fun _ ↦ 0)
  have hcb₁_meas : Measurable cb₁ := measurable_clampedShiftedExposure₁ F₁ F₂ k
  have hcb₂_meas : Measurable cb₂ := measurable_clampedShiftedExposure₁ F₂ F₁ (-k)
  let H_θ : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-min (cb₁ (F₁.cdfFn p.1)) (cb₂ (F₂.cdfFn p.2)))
  have hHθ_meas : Measurable H_θ :=
    Real.continuous_exp.measurable.comp
      (((hcb₁_meas.comp F₁.continuous_cdfFn.measurable).comp measurable_fst).min
        ((hcb₂_meas.comp F₂.continuous_cdfFn.measurable).comp measurable_snd)).neg
  have hae_θ : (fun p ↦ Real.exp (-asymFirstConcessionExposure F₁ F₂ k p)) =ᵐ[F₁.μ.prod F₂.μ]
      H_θ := by
    filter_upwards [ae_mem_prod_interiorInterval₂ F₁ F₂] with p hp
    have hc1 := cdfFn_mem_Ico_of_mem_halfOpen' F₁ ⟨hp.1.1.le, hp.1.2⟩
    have hc2 := cdfFn_mem_Ico_of_mem_halfOpen' F₂ ⟨hp.2.1.le, hp.2.2⟩
    simp [H_θ, asymFirstConcessionExposure, cb₁, cb₂,
      piecewise_eq_of_mem _ _ _ hc1, piecewise_eq_of_mem _ _ _ hc2]
  let φ := Prod.map (clampedQuantile F₁) (clampedQuantile F₂)
  have hφ_meas : Measurable φ :=
    (measurable_clampedQuantile F₁).prodMap (measurable_clampedQuantile F₂)
  rw [integral_congr_ae hae_θ, ← prod_map_clampedQuantile_eq₂ F₁ F₂,
    integral_map hφ_meas.aemeasurable
      (by rw [prod_map_clampedQuantile_eq₂ F₁ F₂]; exact hHθ_meas.aestronglyMeasurable)]
  let H_u : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-min (cb₁ p.1) (cb₂ p.2))
  have hHu_meas : Measurable H_u :=
    Real.continuous_exp.measurable.comp
      ((hcb₁_meas.comp measurable_fst).min (hcb₂_meas.comp measurable_snd)).neg
  have hHu_int : Integrable H_u (unitOpenMeasure.prod unitOpenMeasure) := by
    refine Integrable.of_bound hHu_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_prod_unitOpen] with p hp
    have h1 := shiftedExposure₁_nonneg_all F₁ F₂ k hp.1.2
    have h2 := shiftedExposure₁_nonneg_all F₂ F₁ (-k) hp.2.2
    dsimp only [H_u, cb₁, cb₂]
    rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.1.1.le, hp.1.2⟩,
      piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hp.2.1.le, hp.2.2⟩,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min h1 h2))
  have hae_u : (fun p ↦ H_θ (φ p)) =ᵐ[unitOpenMeasure.prod unitOpenMeasure] H_u := by
    filter_upwards [ae_mem_prod_unitOpen] with p hp
    have hp1 : p.1 ∈ Ico (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2⟩
    have hp2 : p.2 ∈ Ico (0 : ℝ) 1 := ⟨hp.2.1.le, hp.2.2⟩
    have hq1 : (φ p).1 = F₁.quantileFn p.1 := by
      change clampedQuantile F₁ p.1 = F₁.quantileFn p.1
      exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp1
    have hq2 : (φ p).2 = F₂.quantileFn p.2 := by
      change clampedQuantile F₂ p.2 = F₂.quantileFn p.2
      exact piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hp2
    simp [H_θ, H_u, hq1, hq2, F₁.cdfFn_quantileFn hp1, F₂.cdfFn_quantileFn hp2]
  rw [integral_congr_ae hae_u, MeasureTheory.integral_prod _ hHu_int]
  change ∫ u in Ioo (0 : ℝ) 1, (∫ w in Ioo (0 : ℝ) 1, H_u (u, w)) = _
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
  dsimp only [H_u, cb₁, cb₂]
  rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hu.1.le, hu.2⟩,
    piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hw.1.le, hw.2⟩]

/-! ### 2. Tail Law of `asymFirstConcessionExposure` and Proof of Lemma OA.6 -/

private theorem measure_gt_shiftedExposure₁ (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    F₁.μ {x : ℝ | shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u <
      shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x)} =
        ENNReal.ofReal (1 - u) := by
  obtain ⟨hu₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb₁_zero, _, hb₁_mono, _, _, _, _, _⟩ :=
    admissibleShift_props F₁ F₂ hk
  let Q₁ := F₁.quantileFn
  let u₀ := shiftedLowestRank₁ Q₁ F₂.quantileFn k
  let b₁ := shiftedExposure₁ Q₁ F₂.quantileFn k
  have hu_01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.trans_lt hu.1, hu.2⟩
  have hqu_int : Q₁ u ∈ F₁.interiorInterval := F₁.quantileFn_mem_interiorInterval hu_01
  have hbu_pos : 0 < b₁ u := by
    rw [← hb₁_zero u₀ le_rfl]
    exact hb₁_mono ⟨le_rfl, hu₀.2⟩ ⟨hu.1.le, hu.2⟩ hu.1
  have hae_set : ({x : ℝ | b₁ u < b₁ (F₁.cdfFn x)} : Set ℝ) =ᵐ[F₁.μ] Ioi (Q₁ u) := by
    filter_upwards [ae_mem_interiorInterval F₁] with x hx
    change (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u <
        shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x)) = (Q₁ u < x)
    exact propext ⟨fun hlt ↦ by
      have hc_mem := cdfFn_mem_Ico_of_mem_halfOpen' F₁ ⟨hx.1.le, hx.2⟩
      by_contra hnot
      have hle : x ≤ Q₁ u := not_lt.mp hnot
      have hcdf_le : F₁.cdfFn x ≤ u := by
        rw [← F₁.cdfFn_quantileFn ⟨hu_01.1.le, hu_01.2⟩]
        exact (ProbabilityTheory.cdf F₁.μ).mono hle
      rcases le_or_gt (F₁.cdfFn x) (shiftedLowestRank₁ Q₁ F₂.quantileFn k) with hc_u₀ | hc_gt
      · rw [hb₁_zero _ hc_u₀] at hlt
        exact not_lt_of_gt hbu_pos hlt
      · exact not_le_of_gt hlt
          (hb₁_mono.monotoneOn ⟨hc_gt.le, hc_mem.2⟩ ⟨hu.1.le, hu.2⟩ hcdf_le),
      fun hgt ↦ by
      have hc_mem := cdfFn_mem_Ico_of_mem_halfOpen' F₁ ⟨hx.1.le, hx.2⟩
      have hcdf_gt : u < F₁.cdfFn x := by
        rw [← F₁.cdfFn_quantileFn ⟨hu_01.1.le, hu_01.2⟩]
        exact F₁.strictMonoOn_cdfFn ⟨hqu_int.1.le, hqu_int.2.le⟩ ⟨hx.1.le, hx.2.le⟩ hgt
      exact hb₁_mono ⟨hu.1.le, hu.2⟩ ⟨(hu.1.trans hcdf_gt).le, hc_mem.2⟩ hcdf_gt⟩
  rw [measure_congr hae_set, ← compl_Iic,
    measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ProbabilityTheory.ofReal_cdf F₁.μ (Q₁ u), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (ProbabilityTheory.cdf_nonneg F₁.μ (Q₁ u))]
  congr 1
  change 1 - F₁.cdfFn (Q₁ u) = 1 - u
  rw [F₁.cdfFn_quantileFn ⟨hu_01.1.le, hu_01.2⟩]

/-- Tail probability $\mathbb P(Z_{12,k}(\theta_1, \theta_2) > b_{1,k}(u)) = (1 - u)(1 - v_k(u))$
under $F_1 \otimes F_2$ for any admissible shift $k$ and escalating rank $u \in (u_{0,k}, 1)$,
exported for `GlobalPeace`. -/
theorem asymFirstConcessionExposure_tail (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k)
    {u : ℝ} (hu : u ∈ Ioo (shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k) 1) :
    (F₁.μ.prod F₂.μ).real
        {p : ℝ × ℝ | shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u <
          asymFirstConcessionExposure F₁ F₂ k p} =
      (1 - u) * (1 - shiftedRankMatch F₁.quantileFn F₂.quantileFn k u) := by
  obtain ⟨_, _, _, _, _, _, _, hv_maps, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb₁_match, _⟩ :=
    admissibleShift_props F₁ F₂ hk
  let Q₁ := F₁.quantileFn
  let Q₂ := F₂.quantileFn
  let v := shiftedRankMatch Q₁ Q₂ k
  let b₁ := shiftedExposure₁ Q₁ Q₂ k
  let b₂ := shiftedExposure₂ Q₁ Q₂ k
  have hv_mem : v u ∈ Ioo (shiftedLowestRank₁ Q₂ Q₁ (-k)) 1 := hv_maps hu
  have hb_eq : b₁ u = b₂ (v u) := (hb₁_match u hu).1.symm
  have hprod_set : {p : ℝ × ℝ | b₁ u < asymFirstConcessionExposure F₁ F₂ k p} =
      {x : ℝ | b₁ u < b₁ (F₁.cdfFn x)} ×ˢ {y : ℝ | b₂ (v u) < b₂ (F₂.cdfFn y)} := by
    ext p
    simp only [asymFirstConcessionExposure, mem_ofPred_eq, mem_prod, lt_min_iff]
    rw [hb_eq]
  rw [hprod_set, measureReal_def, Measure.prod_prod]
  dsimp only [b₁, b₂, shiftedExposure₂, Q₁, Q₂]
  rw [measure_gt_shiftedExposure₁ F₁ F₂ hk hu,
    measure_gt_shiftedExposure₁ F₂ F₁ hk.symm hv_mem,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hu.2).le,
    ENNReal.toReal_ofReal (sub_pos.mpr hv_mem.2).le]

private theorem ofReal_one_sub_exp_neg_eq_lintegral {m : ℝ} (hm : 0 ≤ m) :
    ENNReal.ofReal (1 - Real.exp (-m)) =
      ∫⁻ z in Ioi (0 : ℝ), (Iio m).indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z))) z := by
  have hint : IntervalIntegrable (fun z ↦ Real.exp (-z)) volume 0 m :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 m
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) m, HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-z)) z := by
    intro z _
    have heq : Real.exp (-z) = -(Real.exp (-z) * -1) := by ring
    rw [heq]
    exact ((hasDerivAt_id z).neg.exp).neg
  have hftc : ∫ z in (0 : ℝ)..m, Real.exp (-z) = 1 - Real.exp (-m) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  rw [← hftc, intervalIntegral.integral_of_le hm, integral_Ioc_eq_integral_Ioo]
  have hint_on : IntegrableOn (fun z ↦ Real.exp (-z)) (Ioo 0 m) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hm).mp hint
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 m)] fun z ↦ Real.exp (-z) :=
    Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
  rw [ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio m ∩ Ioi (0 : ℝ) = Ioo 0 m := by ext z; simp [and_comm]
  rw [hset]

private theorem unitOpenMeasure_gt_exposure {x₀ : ℝ} (hx₀ : x₀ ∈ Ico (0 : ℝ) 1)
    {b : ℝ → ℝ} (hb_zero : ∀ u ≤ x₀, b u = 0) (hb_mono : StrictMonoOn b (Ico x₀ 1))
    {x : ℝ} (hx : x ∈ Ioo x₀ 1) :
    unitOpenMeasure {u : ℝ | b x < (Ico (0 : ℝ) 1).piecewise b (fun _ ↦ 0) u} =
      ENNReal.ofReal (1 - x) := by
  have hbx_pos : 0 < b x := by
    rw [← hb_zero x₀ le_rfl]
    exact hb_mono ⟨le_rfl, hx₀.2⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rw [unitOpenMeasure, Measure.restrict_apply' measurableSet_Ioo]
  have hset : {u : ℝ | b x < (Ico (0 : ℝ) 1).piecewise b (fun _ ↦ 0) u} ∩ Ioo (0 : ℝ) 1 =
      Ioo x 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    refine ⟨fun ⟨hbu, hu⟩ ↦ ⟨?_, hu.2⟩, fun hu ↦ ?_⟩
    · rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) b (fun _ ↦ 0) ⟨hu.1.le, hu.2⟩] at hbu
      by_contra hle
      push Not at hle
      rcases le_or_gt u x₀ with hux₀ | hux₀
      · rw [hb_zero u hux₀] at hbu
        exact not_lt_of_gt hbx_pos hbu
      · exact not_le_of_gt hbu (hb_mono.monotoneOn ⟨hux₀.le, hu.2⟩ ⟨hx.1.le, hx.2⟩ hle)
    · have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨(hx₀.1.trans_lt hx.1).trans hu.1, hu.2⟩
      refine ⟨?_, hu_Ioo⟩
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) b (fun _ ↦ 0) ⟨hu_Ioo.1.le, hu_Ioo.2⟩]
      exact hb_mono ⟨hx.1.le, hx.2⟩ ⟨(hx.1.trans hu.1).le, hu.2⟩ hu.1
  rw [hset, Real.volume_Ioo]

private theorem image_exposure_Ioo_eq_Ioi {u₀ : ℝ} (hu₀ : u₀ ∈ Ico (0 : ℝ) 1)
    {b : ℝ → ℝ} (hb_cont : ContinuousOn b (Ico (0 : ℝ) 1))
    (hb_zero : ∀ u ≤ u₀, b u = 0) (hb_mono : StrictMonoOn b (Ico u₀ 1))
    (hb_top : Tendsto b (𝓝[<] (1 : ℝ)) atTop) :
    b '' Ioo u₀ 1 = Ioi (0 : ℝ) := by
  ext z
  simp only [mem_image, mem_Ioo, mem_Ioi]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [← hb_zero u₀ le_rfl]
    exact hb_mono ⟨le_rfl, hu₀.2⟩ ⟨hu.1.le, hu.2⟩ hu.1
  · have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo u₀ 1 ∧ z + 1 ≤ b u := by
      filter_upwards [Ioo_mem_nhdsLT hu₀.2, tendsto_atTop.mp hb_top (z + 1)] with u hu₁ hu₂
      exact ⟨hu₁, hu₂⟩
    obtain ⟨u₁, hu₁_mem, hu₁_ge⟩ := hev.exists
    have hcont_sub : ContinuousOn b (Icc u₀ u₁) :=
      hb_cont.mono (fun t ht ↦ ⟨hu₀.1.trans ht.1, ht.2.trans_lt hu₁_mem.2⟩)
    have hz_mem : z ∈ Ioo (b u₀) (b u₁) := by
      rw [hb_zero u₀ le_rfl]
      exact ⟨hz, by linarith⟩
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo hu₁_mem.1.le hcont_sub hz_mem
    exact ⟨u, ⟨hu.1, hu.2.trans hu₁_mem.2⟩, rfl⟩

private theorem one_sub_shiftedPeaceProb_eq (F₁ F₂ : RegularValueDist) {k : ℝ}
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) (G : EscalationTech) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
    let v := shiftedRankMatch Q₁ Q₂ k
    let Z := shiftedExposure₁ Q₁ Q₂ k
    1 - shiftedPeaceProb G F₁ F₂ k =
      ∫ u in u₀..1, (1 - v u) * Q₂ (v u) * Real.exp (-Z u) := by
  intro Q₁ Q₂ u₀ v Z
  obtain ⟨hu₀, hv₀, _, _, _, hv_cont, _, hv_maps, _, _, _, _, _, _,
    hb₁_cont, hb₂_cont, hb₁_zero, hb₂_zero, hb₁_mono, hb₂_mono, hb₁_top, _,
    hb₁_deriv, _⟩ := admissibleShift_props F₁ F₂ hk
  let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
  let b₁ := shiftedExposure₁ Q₁ Q₂ k
  let b₂ := shiftedExposure₂ Q₁ Q₂ k
  let cb₁ := (Ico (0 : ℝ) 1).piecewise b₁ (fun _ ↦ 0)
  let cb₂ := (Ico (0 : ℝ) 1).piecewise b₂ (fun _ ↦ 0)
  have hcb₁_meas : Measurable cb₁ :=
    hb₁_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  have hcb₂_meas : Measurable cb₂ :=
    hb₂_cont.measurable_piecewise continuousOn_const measurableSet_Ico
  have hcb₁_nn : ∀ u, 0 ≤ cb₁ u := fun u ↦ by
    dsimp only [cb₁, b₁, Q₁, Q₂]
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hu]
      exact shiftedExposure₁_nonneg_all F₁ F₂ k hu.2
    · rw [piecewise_eq_of_notMem (Ico (0 : ℝ) 1) _ _ hu]
  have hcb₂_nn : ∀ w, 0 ≤ cb₂ w := fun w ↦ by
    dsimp only [cb₂, b₂, shiftedExposure₂, Q₁, Q₂]
    by_cases hw : w ∈ Ico (0 : ℝ) 1
    · rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ hw]
      exact shiftedExposure₁_nonneg_all F₂ F₁ (-k) hw.2
    · rw [piecewise_eq_of_notMem (Ico (0 : ℝ) 1) _ _ hw]
  let μ_prod := unitOpenMeasure.prod unitOpenMeasure
  let f_peace : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-min (cb₁ p.1) (cb₂ p.2)))
  let f_dis : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (1 - Real.exp (-min (cb₁ p.1) (cb₂ p.2)))
  have hf_peace_meas : Measurable f_peace :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((hcb₁_meas.comp measurable_fst).min (hcb₂_meas.comp measurable_snd)).neg)
  have hsum_one : ∫⁻ p, f_peace p ∂μ_prod + ∫⁻ p, f_dis p ∂μ_prod = 1 := by
    rw [← lintegral_add_left hf_peace_meas]
    have hpt : ∀ p, f_peace p + f_dis p = 1 := fun p ↦ by
      have hm_nn : 0 ≤ min (cb₁ p.1) (cb₂ p.2) := le_min (hcb₁_nn p.1) (hcb₂_nn p.2)
      have hexp_le : Real.exp (-min (cb₁ p.1) (cb₂ p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm_nn)
      dsimp only [f_peace, f_dis]
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hexp_le), add_sub_cancel,
        ENNReal.ofReal_one]
    simp_rw [hpt, lintegral_const, measure_univ, mul_one]
  have hpeace_le_one : ∫⁻ p, f_peace p ∂μ_prod ≤ 1 := le_self_add.trans_eq hsum_one
  have hdis_eq_sub : ∫⁻ p, f_dis p ∂μ_prod = 1 - ∫⁻ p, f_peace p ∂μ_prod := by
    rw [← hsum_one,
      ENNReal.add_sub_cancel_left (lt_of_le_of_lt hpeace_le_one ENNReal.one_lt_top).ne]
  have hpeace_prob : shiftedPeaceProb G F₁ F₂ k = (∫⁻ p, f_peace p ∂μ_prod).toReal := by
    let H_u : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-min (cb₁ p.1) (cb₂ p.2))
    have hHu_meas : Measurable H_u :=
      Real.continuous_exp.measurable.comp
        ((hcb₁_meas.comp measurable_fst).min (hcb₂_meas.comp measurable_snd)).neg
    have hHu_int : Integrable H_u μ_prod := by
      refine Integrable.of_bound hHu_meas.aestronglyMeasurable 1 ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min (hcb₁_nn p.1) (hcb₂_nn p.2)))
    have h1 := shiftedPeaceProb_eq_integral_Ioo G F₁ F₂ k
    have h2 : ∫ p, H_u p ∂μ_prod =
        ∫ u in Ioo (0 : ℝ) 1, ∫ w in Ioo (0 : ℝ) 1,
          Real.exp (-min (b₁ u) (b₂ w)) := by
      rw [MeasureTheory.integral_prod _ hHu_int]
      change ∫ u in Ioo (0 : ℝ) 1, (∫ w in Ioo (0 : ℝ) 1, H_u (u, w)) = _
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      dsimp only [H_u, cb₁, cb₂]
      rw [piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hu.1.le, hu.2⟩,
        piecewise_eq_of_mem (Ico (0 : ℝ) 1) _ _ ⟨hw.1.le, hw.2⟩]
    have h3 : (∫⁻ p, f_peace p ∂μ_prod).toReal = ∫ p, H_u p ∂μ_prod :=
      (integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hHu_int.aestronglyMeasurable).symm
    exact h1.trans (h2.symm.trans h3.symm)
  have hone_sub_toReal : 1 - shiftedPeaceProb G F₁ F₂ k = (∫⁻ p, f_dis p ∂μ_prod).toReal := by
    rw [hdis_eq_sub, ENNReal.toReal_sub_of_le hpeace_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, hpeace_prob]
  let K : (ℝ × ℝ) × ℝ → ℝ≥0∞ :=
    {q | q.2 < min (cb₁ q.1.1) (cb₂ q.1.2)}.indicator
      (fun q ↦ ENNReal.ofReal (Real.exp (-q.2)))
  have hK_meas : Measurable K := by
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 < min (cb₁ q.1.1) (cb₂ q.1.2)} :=
      measurableSet_lt measurable_snd
        ((hcb₁_meas.comp (measurable_fst.comp measurable_fst)).min
          (hcb₂_meas.comp (measurable_snd.comp measurable_fst)))
    exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp measurable_snd.neg)).indicator hset
  have hfub : ∫⁻ p, f_dis p ∂μ_prod =
      ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-z)) *
          (unitOpenMeasure {u | z < cb₁ u} * unitOpenMeasure {w | z < cb₂ w}) := by
    have hpt : ∀ p, f_dis p = ∫⁻ z in Ioi (0 : ℝ), K (p, z) := fun p ↦ by
      dsimp only [f_dis, K]
      rw [ofReal_one_sub_exp_neg_eq_lintegral (le_min (hcb₁_nn p.1) (hcb₂_nn p.2))]
      rfl
    simp_rw [hpt]
    rw [← lintegral_prod K hK_meas.aemeasurable, lintegral_prod_symm' K hK_meas]
    refine lintegral_congr fun z ↦ ?_
    have hslice : (fun p : ℝ × ℝ ↦ K (p, z)) =
        ({u : ℝ | z < cb₁ u} ×ˢ {w : ℝ | z < cb₂ w}).indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-z))) := by
      ext p
      dsimp only [K]
      by_cases hz : z < min (cb₁ p.1) (cb₂ p.2)
      · have hprod_mem : p ∈ {u : ℝ | z < cb₁ u} ×ˢ {w : ℝ | z < cb₂ w} := lt_min_iff.mp hz
        rw [indicator_of_mem (show (p, z) ∈ {q | q.2 < min (cb₁ q.1.1) (cb₂ q.1.2)} from hz),
          indicator_of_mem hprod_mem]
      · have hprod_nmem : p ∉ {u : ℝ | z < cb₁ u} ×ˢ {w : ℝ | z < cb₂ w} :=
          fun hm ↦ hz (lt_min_iff.mpr hm)
        rw [indicator_of_notMem (show (p, z) ∉ {q | q.2 < min (cb₁ q.1.1) (cb₂ q.1.2)} from hz),
          indicator_of_notMem hprod_nmem]
    have hmeas_prod : MeasurableSet ({u : ℝ | z < cb₁ u} ×ˢ {w : ℝ | z < cb₂ w}) :=
      (measurableSet_lt measurable_const hcb₁_meas).prod
        (measurableSet_lt measurable_const hcb₂_meas)
    rw [hslice, lintegral_indicator_const hmeas_prod, Measure.prod_prod]
  have himg : b₁ '' Ioo u₀ 1 = Ioi (0 : ℝ) :=
    image_exposure_Ioo_eq_Ioi hu₀ hb₁_cont hb₁_zero hb₁_mono hb₁_top
  let ψ : ℝ → ℝ := fun u ↦ (1 - v u) * Q₂ (v u) * Real.exp (-b₁ u)
  have hjac : ∫⁻ p, f_dis p ∂μ_prod = ∫⁻ u in Ioo u₀ 1, ENNReal.ofReal (ψ u) := by
    rw [hfub, ← himg,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun u hu ↦ (hb₁_deriv u hu).2.hasDerivWithinAt)
        (hb₁_mono.mono Ioo_subset_Ico_self).injOn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hv_mem : v u ∈ Ioo v₀ 1 := hv_maps hu
    have hQ₂_nn : 0 ≤ Q₂ (v u) := quantileFn_nonneg_all F₂ (v u)
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have hm1 := unitOpenMeasure_gt_exposure hu₀ hb₁_zero hb₁_mono hu
    have hm2 := unitOpenMeasure_gt_exposure hv₀ hb₂_zero hb₂_mono hv_mem
    dsimp only [v] at hm2
    rw [(hb₁_deriv u hu).1] at hm2
    change ENNReal.ofReal |Q₂ (v u) / (1 - u)| *
      (ENNReal.ofReal (Real.exp (-b₁ u)) *
        (unitOpenMeasure {u' | b₁ u < cb₁ u'} * unitOpenMeasure {w' | b₁ u < cb₂ w'})) =
      ENNReal.ofReal (ψ u)
    rw [hm1, hm2, abs_of_nonneg (div_nonneg hQ₂_nn h1u_pos.le),
      ← ENNReal.ofReal_mul h1u_pos.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (div_nonneg hQ₂_nn h1u_pos.le)]
    congr 1
    dsimp only [ψ, v]
    field_simp [h1u_pos.ne']
  have hψ_cont : ContinuousOn ψ (Ioo u₀ 1) := by
    have hv_maps_Ico : MapsTo v (Ioo u₀ 1) (Ico 0 1) :=
      fun u hu ↦ ⟨(hv₀.1.trans_lt (hv_maps hu).1).le, (hv_maps hu).2⟩
    exact ((continuousOn_const.sub hv_cont).mul
      (F₂.continuousOn_quantileFn.comp hv_cont hv_maps_Ico)).mul
      (Real.continuous_exp.comp_continuousOn
        (hb₁_cont.mono (fun u hu ↦ ⟨(hu₀.1.trans_lt hu.1).le, hu.2⟩)).neg)
  have hψ_nn_ae : 0 ≤ᵐ[volume.restrict (Ioo u₀ 1)] ψ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hv_mem : v u ∈ Ioo v₀ 1 := hv_maps hu
    exact mul_nonneg (mul_nonneg (sub_pos.mpr hv_mem.2).le (quantileFn_nonneg_all F₂ (v u)))
      (Real.exp_pos _).le
  have hψ_int : IntegrableOn ψ (Ioo u₀ 1) volume := by
    refine ⟨hψ_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hcongr : (fun u ↦ ‖ψ u‖ₑ) =ᵐ[volume.restrict (Ioo u₀ 1)]
        fun u ↦ ENNReal.ofReal (ψ u) := by
      filter_upwards [hψ_nn_ae] with u hu
      exact Real.enorm_eq_ofReal hu
    rw [lintegral_congr_ae hcongr, ← hjac]
    exact (le_add_self.trans_eq hsum_one).trans_lt ENNReal.one_lt_top
  rw [hone_sub_toReal, hjac,
    ← integral_eq_lintegral_of_nonneg_ae hψ_nn_ae hψ_int.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu₀.2.le]

private theorem ae_ne_singleton (x : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ x :=
  ae_iff.mpr (by simp)

private theorem shiftedExposure₁_zero_eq_quantileExposure_of_eqOn (F₁ F₂ : RegularValueDist)
    (hQ : EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    shiftedExposure₁ F₁.quantileFn F₂.quantileFn 0 u = quantileExposure F₁.quantileFn u := by
  obtain ⟨hu₀_zero, _, hv_id⟩ := diagonal_shiftedRankMatch_of_eqOn F₁ F₂ hQ
  rw [shiftedExposure₁, hu₀_zero, if_neg (not_le_of_gt hu.1), quantileExposure,
    intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_singleton u] with s hsu hs
  have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, (lt_of_le_of_ne hs.2 hsu).trans hu.2⟩
  rw [hv_id hs_Ioo, id, (hQ hs_Ioo).symm]

private theorem one_sub_shiftedPeaceProb_zero_eq_sym (F₁ F₂ : RegularValueDist)
    (G : EscalationTech) (hQ : EqOn F₁.quantileFn F₂.quantileFn (Ioo (0 : ℝ) 1)) :
    1 - shiftedPeaceProb G F₁ F₂ 0 =
      ∫ u in (0 : ℝ)..1, (1 - u) * F₁.quantileFn u * quantileSurvival F₁.quantileFn u := by
  have hk0 : IsAdmissibleShift F₁.quantileFn F₂.quantileFn 0 := isAdmissibleShift_zero_of_eqOn hQ
  obtain ⟨hu₀_zero, _, hv_id⟩ := diagonal_shiftedRankMatch_of_eqOn F₁ F₂ hQ
  rw [one_sub_shiftedPeaceProb_eq F₁ F₂ hk0 G, hu₀_zero,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_singleton 1] with u hu1 hu
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  rw [hv_id hu_Ioo, id, (hQ hu_Ioo).symm,
    shiftedExposure₁_zero_eq_quantileExposure_of_eqOn F₁ F₂ hQ hu_Ioo, quantileSurvival]

private theorem shiftedPeaceProb_self (G : EscalationTech) (F : RegularValueDist) :
    shiftedPeaceProb G F F 0 = peaceProb G F := by
  obtain ⟨hu₀_zero, _, _⟩ := diagonal_shiftedRankMatch_of_eqOn F F (eqOn_refl _ _)
  have hσ₁ : shiftedExtendedStrategy₁ G F F 0 = selectedExtendedStrategy G F := by
    ext x
    unfold shiftedExtendedStrategy₁ selectedExtendedStrategy toExtendedStrategy
    split_ifs with hx1 hx2
    · rfl
    · have hx_min : F.θMin ≤ x := not_lt.mp hx1
      congr 2
      unfold shiftedPhysicalStrategy₁ selectedPhysicalStrategy
      congr 1
      rcases eq_or_lt_of_le hx_min with rfl | hx_gt
      · rw [F.cdfFn_of_le_θMin le_rfl, shiftedExposure₁, hu₀_zero, if_pos le_rfl,
          plannedExposure, intervalIntegral.integral_same]
      · have hu_pos : 0 < F.cdfFn x := by
          rw [← F.cdfFn_of_le_θMin le_rfl]
          exact F.strictMonoOn_cdfFn ⟨le_rfl, F.θMin_lt_θMax.le⟩ ⟨hx_gt.le, hx2.le⟩ hx_gt
        have hu_Ico : F.cdfFn x ∈ Ico (0 : ℝ) 1 :=
          cdfFn_mem_Ico_of_mem_halfOpen' F ⟨hx_gt.le, hx2⟩
        have hu_Ioo : F.cdfFn x ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos, hu_Ico.2⟩
        rw [shiftedExposure₁_zero_eq_quantileExposure_of_eqOn F F (eqOn_refl _ _) hu_Ioo,
          ← plannedExposure_quantileFn F hu_Ico, F.quantileFn_cdfFn ⟨hx_gt.le, hx2.le⟩]
    · rfl
  have hσ₂ : shiftedExtendedStrategy₂ G F F 0 = selectedExtendedStrategy G F := by
    have heq : shiftedExtendedStrategy₂ G F F 0 = shiftedExtendedStrategy₁ G F F 0 := by
      unfold shiftedExtendedStrategy₂ shiftedExtendedStrategy₁
      congr 1; ext x
      simp [shiftedPhysicalStrategy₂]
    exact heq.trans hσ₁
  rw [shiftedPeaceProb, peaceProb, hσ₁, hσ₂]

/-- **Lemma OA.6** (`\ref{disaster-formula}`, Disaster probability under rank matching,
`online.tex`, Online Appendix OA). -/
theorem lemmaDisasterFormula (F₁ F₂ : RegularValueDist) (k : ℝ) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    IsAdmissibleShift Q₁ Q₂ k →
      ∀ (G₁ G₂ : EscalationTech),
        let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
        let v := shiftedRankMatch Q₁ Q₂ k
        let Z := shiftedExposure₁ Q₁ Q₂ k
        1 - shiftedPeaceProb G₁ F₁ F₂ k =
            ∫ u in u₀..1, rankWeight Q₂ (v u) * Real.exp (-Z u) ∧
          1 - shiftedPeaceProb G₁ F₁ F₂ k =
            ∫ u in u₀..1, (1 - v u) * Q₂ (v u) * Real.exp (-Z u) ∧
          shiftedPeaceProb G₁ F₁ F₂ k = shiftedPeaceProb G₂ F₁ F₂ k ∧
          (HasConvergentMatchingShift Q₁ Q₂ → k = matchingShift Q₁ Q₂ →
            shiftedPeaceProb G₁ F₁ F₂ k = asymPeaceProb G₁ F₁ F₂) ∧
          (EqOn Q₁ Q₂ (Ioo 0 1) → k = 0 →
            shiftedPeaceProb G₁ F₁ F₂ 0 = peaceProb G₁ F₁ ∧
              1 - peaceProb G₁ F₁ =
                ∫ u in (0 : ℝ)..1, (1 - u) * Q₁ u * quantileSurvival Q₁ u) := by
  intro Q₁ Q₂ hk G₁ G₂ u₀ v Z
  have hdis₁ : 1 - shiftedPeaceProb G₁ F₁ F₂ k =
      ∫ u in u₀..1, (1 - v u) * Q₂ (v u) * Real.exp (-Z u) :=
    one_sub_shiftedPeaceProb_eq F₁ F₂ hk G₁
  have hdis₂ : 1 - shiftedPeaceProb G₂ F₁ F₂ k =
      ∫ u in u₀..1, (1 - v u) * Q₂ (v u) * Real.exp (-Z u) :=
    one_sub_shiftedPeaceProb_eq F₁ F₂ hk G₂
  refine ⟨?_, hdis₁, by linarith, fun _ hk_eq ↦ ?_, fun hQ _ ↦ ?_⟩
  · rw [hdis₁]
    congr 1
    ext u
    unfold rankWeight
    ring
  · subst hk_eq
    have hσ₁ : shiftedExtendedStrategy₁ G₁ F₁ F₂ (matchingShift Q₁ Q₂) =
        asymSelectedExtendedStrategy₁ G₁ F₁ F₂ := rfl
    have hσ₂ : shiftedExtendedStrategy₂ G₁ F₁ F₂ (matchingShift Q₁ Q₂) =
        asymSelectedExtendedStrategy₂ G₁ F₁ F₂ := by
      dsimp only [Q₁, Q₂]
      unfold shiftedExtendedStrategy₂ asymSelectedExtendedStrategy₂
      congr 1; ext y
      simp only [shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁,
        asymSelectedPhysicalStrategy₂, asymSelectedPhysicalStrategy₁, asymLimitExposure₁,
        matchingShift_symm F₁.quantileFn F₂.quantileFn]
    rw [shiftedPeaceProb, asymPeaceProb, hσ₁, hσ₂]
  · have h1 := one_sub_shiftedPeaceProb_zero_eq_sym F₁ F₂ G₁ hQ
    have h2 := one_sub_shiftedPeaceProb_zero_eq_sym F₁ F₁ G₁ (eqOn_refl _ _)
    rw [shiftedPeaceProb_self G₁ F₁] at h2
    exact ⟨by linarith, h2⟩

end

end Escalation
