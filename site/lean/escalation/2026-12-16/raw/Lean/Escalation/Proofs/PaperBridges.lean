/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.LocalOnesided
import Escalation.Proofs.OnesidedReversal
import Escalation.Proofs.Stakes
import Escalation.Proofs.SymmetricEquilibrium
import Escalation.Proofs.SymmetricPeace
import Escalation.Proofs.SymmetricWelfare
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# Paper-Interface Bridges and Direct Version 2-7 Exports

Connects the December 5, 2026 specification surface (`Escalation.PaperInterface`) to the core
proof modules:

1. **Distributional inequality vs. quantile separation (`nontrivialComparisonIffNeSpec`):**
   `isNontrivialComparison_iff_ne` for arbitrary Borel probability measures on $\mathbb R$;
2. **Half-line `[0, ∞)` $C^1$ decreasing convex extension (`exists_contDiff_extension_Ici_zero`):**
   proves `lemmaIntegratedQuantileComparison`, `propPlannedExposureOrdering_v27`, and
   `corAsymExposureOrdering_v27` directly for $\Phi$ defined on $[0, \infty)$;
3. **Symmetric peace-limit bridge (`symmetricPeaceIsLimit`):** $q_c[F, F] \to q_G[F]$ as
   $c \uparrow 1$ across all `IsAsymPerturbedEquilibrium G F F c` families;
4. **Proposition 1 (`propEquilibriumAndSelection`) and Lemma OA.3
   (`propSelectedSymmetricEquilibriumFull`):** canonical lowest-type-zero type-coordinate
   characterization, outcome invariance modulo the null lowest types, explicit continuity of $\tau$,
   and the exact equivalence between `IsPerturbedEquilibrium G F c` and lowest-type-zero
   `IsAsymPerturbedEquilibrium G F F c`;
5. **Lemma OA.5 (`lemmaLimitMatchingFull`) and Lemma OA.4 (`lemmaComparableTails`):** sequential
   physical-strategy convergence on the open interiors, the $C_{c_n} \to -\infty$ mirror case, and
   the standalone comparable-tails criterion;
6. **Direct statements and named witnesses:** `thmInformationPeaceAndWelfare`, `thmGlobalPeace_v27`,
   `thmLocalOnesidedAndReversal_v27`, `propHigherStakesLowerPeace_v27`, `propHigherStakesExample`,
   `propHigherStakes`, `propHigherStakesCanLowerWelfare_v27`, `corAnyInfoBeatsNoneEqualMeans`,
   `remRareWildTypes_of_globalPeace`, `lemmaOnesidedHalfComparison_v27`, `remOnesidedReverse_v27`,
   and `remOnesidedReverseExample`.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## 1. Quantile Separation vs. Measure Inequality (`nontrivialComparisonIffNeSpec`) -/

private theorem quantile_le_iff_general {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [quantile, if_neg (not_le_of_gt hu.1)]
  let S := {y : ℝ | u ≤ cdf μ y}
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := ((tendsto_order.mp (tendsto_cdf_atTop μ)).1 u hu.2).exists
    exact ⟨y, hy.le⟩
  have hS_bdd : BddBelow S := by
    obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp ((tendsto_order.mp (tendsto_cdf_atBot μ)).2 u hu.1)
    refine ⟨a₀, fun y hy ↦ ?_⟩
    by_contra hlt
    exact not_lt_of_ge hy (ha₀ y (le_of_lt (not_le.mp hlt)))
  have hq_mem : u ≤ cdf μ (sInf S) := by
    rw [← (cdf μ).iInf_Ioi_eq (sInf S)]
    have : Nonempty (Ioi (sInf S)) := ⟨⟨sInf S + 1, mem_Ioi.mpr (lt_add_one _)⟩⟩
    refine le_ciInf fun r ↦ ?_
    obtain ⟨y, hyS, hyr⟩ := exists_lt_of_csInf_lt hS_ne r.2
    exact le_trans hyS ((cdf μ).mono hyr.le)
  exact ⟨fun hle ↦ le_trans hq_mem ((cdf μ).mono hle), fun hx ↦ csInf_le hS_bdd hx⟩

private theorem monotoneOn_quantile_general (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (quantile μ) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [quantile_le_iff_general hu₁]
  exact le_trans hle ((quantile_le_iff_general hu₂ (quantile μ u₂)).mp le_rfl)

private theorem map_quantile_eq_general (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ) = μ := by
  have hprob_Ioo : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    norm_num
  have hmeas : AEMeasurable (quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_quantile_general μ)
  let ν := (volume.restrict (Ioo (0 : ℝ) 1)).map (quantile μ)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas
  refine Measure.eq_of_cdf ν μ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  have hle1 : cdf μ x ≤ 1 := cdf_le_one μ x
  have hnn : 0 ≤ cdf μ x := cdf_nonneg μ x
  rcases hle1.eq_or_lt with heq1 | hlt1
  · have hset : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
      exact fun hu ↦ (quantile_le_iff_general hu x).mpr (heq1 ▸ hu.2.le)
    rw [hset, Real.volume_Ioo, heq1]
    norm_num
  · have hset : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 (cdf μ x) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
      refine ⟨fun ⟨hq, hu⟩ ↦ ⟨hu.1, (quantile_le_iff_general hu x).mp hq⟩,
        fun ⟨hu0, huc⟩ ↦ ?_⟩
      have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_le_of_lt huc hlt1⟩
      exact ⟨(quantile_le_iff_general hu x).mpr huc, hu⟩
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hnn]

/-- **Distributional inequality vs. quantile separation (`nontrivialComparisonIffNeSpec`).** -/
theorem isNontrivialComparison_iff_ne (μ₀ μ₁ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    IsNontrivialComparison μ₀ μ₁ ↔ μ₀ ≠ μ₁ := by
  refine ⟨fun hnt h_eq ↦ ?_, fun hne ↦ ?_⟩
  · unfold IsNontrivialComparison at hnt
    simp [h_eq] at hnt
  · by_contra hnot
    unfold IsNontrivialComparison at hnot
    have hzero : volume {u ∈ Ioo (0 : ℝ) 1 | quantile μ₀ u ≠ quantile μ₁ u} = 0 :=
      le_antisymm (not_lt.mp hnot) zero_le
    have hae : quantile μ₀ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] quantile μ₁ := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine ae_iff.mpr ?_
      convert hzero using 2
      ext u
      simp only [mem_ofPred_eq, Classical.not_imp, and_comm]
    have hμ_eq : μ₀ = μ₁ := by
      rw [← map_quantile_eq_general μ₀, ← map_quantile_eq_general μ₁]
      exact Measure.map_congr hae
    exact hne hμ_eq

/-- Specification wrapper for `isNontrivialComparison_iff_ne`. -/
theorem nontrivialComparisonIffNe : nontrivialComparisonIffNeSpec :=
  fun μ₀ μ₁ _ _ ↦ isNontrivialComparison_iff_ne μ₀ μ₁

/-! ## 2. Half-Line `[0, ∞)` $C^1$ Decreasing Convex Extension (`O1`) -/

private theorem exists_contDiff_extension_Ici_zero {Φ : ℝ → ℝ}
    (hΦc : ContDiffOn ℝ 1 Φ (Ici 0)) (hΦdec : AntitoneOn Φ (Ici 0))
    (hΦcx : ConvexOn ℝ (Ici 0) Φ) :
    ∃ Φ_ext : ℝ → ℝ,
      (∀ z ≥ (0 : ℝ), Φ_ext z = Φ z) ∧
        ContDiff ℝ 1 Φ_ext ∧
        Antitone Φ_ext ∧
        ConvexOn ℝ univ Φ_ext ∧
        ((∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z < 0) → ∀ z : ℝ, deriv Φ_ext z < 0) := by
  have hud : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  obtain ⟨hdiff_on, hcont_dw⟩ := (contDiffOn_one_iff_derivWithin hud).mp hΦc
  set s := derivWithin Φ (Ici 0) 0
  let Φ_ext : ℝ → ℝ := fun z ↦ if 0 ≤ z then Φ z else Φ 0 + s * z
  have hag : ∀ z ≥ (0 : ℝ), Φ_ext z = Φ z := fun z hz ↦ if_pos hz
  have hhd_pos : ∀ z > (0 : ℝ), HasDerivAt Φ_ext (derivWithin Φ (Ici 0) z) z := by
    intro z hz
    have hmem : Ici (0 : ℝ) ∈ 𝓝 z := Ici_mem_nhds hz
    have hd_Φ : HasDerivAt Φ (derivWithin Φ (Ici 0) z) z :=
      (hdiff_on z hz.le).hasDerivWithinAt.hasDerivAt hmem
    refine hd_Φ.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw using hag w hw
  have hhd_neg : ∀ z < (0 : ℝ), HasDerivAt Φ_ext s z := by
    intro z hz
    have hmem : Iio (0 : ℝ) ∈ 𝓝 z := Iio_mem_nhds hz
    have hd_lin : HasDerivAt (fun w : ℝ ↦ Φ 0 + s * w) s z :=
      ((hasDerivAt_id z).const_mul s).const_add (Φ 0) |>.congr_deriv (by ring)
    refine hd_lin.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    exact if_neg (not_le_of_gt hw)
  have hhd_zero : HasDerivAt Φ_ext s 0 := by
    have h_right : HasDerivWithinAt Φ_ext s (Ici 0) 0 :=
      ((hdiff_on 0 self_mem_Ici).hasDerivWithinAt).congr (fun z hz ↦ hag z hz) (hag 0 le_rfl)
    have h_left : HasDerivWithinAt Φ_ext s (Iic 0) 0 := by
      have hd_lin : HasDerivWithinAt (fun w : ℝ ↦ Φ 0 + s * w) s (Iic 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add (Φ 0) |>.congr_deriv (by ring))
          |>.hasDerivWithinAt
      refine hd_lin.congr (fun z hz ↦ ?_) (by simp [Φ_ext])
      rcases (mem_Iic.mp hz).eq_or_lt with rfl | hlt
      · simp [Φ_ext]
      · exact if_neg (not_le_of_gt hlt)
    have hu := h_left.union h_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  have hhd_all : ∀ z : ℝ,
      HasDerivAt Φ_ext (if 0 ≤ z then derivWithin Φ (Ici 0) z else s) z := by
    intro z
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · rw [if_neg (not_le_of_gt hlt)]; exact hhd_neg z hlt
    · simp [s, hhd_zero]
    · rw [if_pos hgt.le]; exact hhd_pos z hgt
  have hdiff_ext : Differentiable ℝ Φ_ext := fun z ↦ (hhd_all z).differentiableAt
  have hderiv_eq : deriv Φ_ext = fun z ↦ if 0 ≤ z then derivWithin Φ (Ici 0) z else s := by
    ext z; exact (hhd_all z).deriv
  have hcont_deriv : Continuous (deriv Φ_ext) := by
    rw [hderiv_eq, continuous_iff_continuousAt]
    intro z
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · rw [ContinuousAt, if_neg (not_le_of_gt hlt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hlt] with w hw
      exact (if_neg (not_le_of_gt hw)).symm
    · rw [ContinuousAt, show (if (0 : ℝ) ≤ 0 then derivWithin Φ (Ici 0) 0 else s) = s by simp [s]]
      have hunion : 𝓝 (0 : ℝ) = 𝓝[Iic 0] 0 ⊔ 𝓝[Ici 0] 0 := by
        rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]
      rw [hunion, tendsto_sup]
      refine ⟨?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        rcases (mem_Iic.mp hw).eq_or_lt with rfl | hlt
        · simp [s]
        · exact (if_neg (not_le_of_gt hlt)).symm
      · refine (hcont_dw 0 self_mem_Ici).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (if_pos hw).symm
    · refine ((hcont_dw z hgt.le).continuousAt (Ici_mem_nhds hgt)).congr ?_
      filter_upwards [Ici_mem_nhds hgt] with w hw
      exact (if_pos hw).symm
  have hC1 : ContDiff ℝ 1 Φ_ext := contDiff_one_iff_deriv.mpr ⟨hdiff_ext, hcont_deriv⟩
  have hdw_nonpos : ∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z ≤ 0 :=
    fun _ _ ↦ hΦdec.derivWithin_nonpos
  have hderiv_nonpos : ∀ z : ℝ, deriv Φ_ext z ≤ 0 := by
    intro z
    rw [hderiv_eq]
    dsimp only
    split_ifs with hz
    · exact hdw_nonpos z hz
    · exact hdw_nonpos 0 le_rfl
  have hanti : Antitone Φ_ext := antitone_of_deriv_nonpos hdiff_ext hderiv_nonpos
  have hcx_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) Φ_ext :=
    (hΦcx.subset Ioi_subset_Ici_self (convex_Ioi 0)).congr fun z hz ↦ (hag z hz.le).symm
  have hmono_Ioi : MonotoneOn (deriv Φ_ext) (Ioi (0 : ℝ)) :=
    hcx_Ioi.monotoneOn_deriv fun z _ ↦ hdiff_ext z
  have hs_le_pos : ∀ z > (0 : ℝ), s ≤ deriv Φ_ext z := by
    intro z hz
    have htend : Tendsto (deriv Φ_ext) (𝓝[>] (0 : ℝ)) (𝓝 (deriv Φ_ext 0)) :=
      (hcont_deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), deriv Φ_ext w ≤ deriv Φ_ext z := by
      filter_upwards [Ioo_mem_nhdsGT hz] with w hw
      exact hmono_Ioi hw.1 hz hw.2.le
    have h0 : deriv Φ_ext 0 ≤ deriv Φ_ext z := le_of_tendsto htend hev
    simpa [hderiv_eq, s] using h0
  have hmono_deriv : Monotone (deriv Φ_ext) := by
    intro x y hxy
    rcases le_or_gt x 0 with hx0 | hx0
    · have hx_val : deriv Φ_ext x = s := by
        rcases hx0.eq_or_lt with rfl | hlt
        · simp [hderiv_eq, s]
        · simp [hderiv_eq, not_le_of_gt hlt]
      rw [hx_val]
      rcases le_or_gt y 0 with hy0 | hy0
      · rcases hy0.eq_or_lt with rfl | hlt
        · simp [hderiv_eq, s]
        · simp [hderiv_eq, not_le_of_gt hlt]
      · exact hs_le_pos y hy0
    · exact hmono_Ioi hx0 (hx0.trans_le hxy) hxy
  have hcx_ext : ConvexOn ℝ univ Φ_ext :=
    (hmono_deriv.monotoneOn _).convexOn_of_deriv convex_univ hdiff_ext.continuous.continuousOn
      (by simpa using hdiff_ext.differentiableOn)
  refine ⟨Φ_ext, hag, hC1, hanti, hcx_ext, fun hneg z ↦ ?_⟩
  rw [hderiv_eq]
  dsimp only
  split_ifs with hz
  · exact hneg z hz
  · exact hneg 0 le_rfl

/-! ## 3. Lemma 1, Inequality (OD.1), and Proposition OD.1 on `[0, ∞)` -/

private theorem measurable_piecewise_Ioo_of_monotoneOn {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    Measurable ((Ioo (0 : ℝ) 1).piecewise f (fun _ ↦ 0)) := by
  refine measurable_of_Ioi fun c ↦ ?_
  let g := (Ioo (0 : ℝ) 1).piecewise f (fun _ ↦ 0)
  have hsplit : g ⁻¹' Ioi c =
      {u ∈ Ioo (0 : ℝ) 1 | c < f u} ∪ (g ⁻¹' Ioi c ∩ (Ioo (0 : ℝ) 1)ᶜ) := by
    ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp_all [g]
  have h1 : MeasurableSet {u ∈ Ioo (0 : ℝ) 1 | c < f u} :=
    Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz ↦
      ⟨⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩,
        hx.2.trans_le (hf hx.1 ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩ hz.1)⟩⟩
  have h2 : MeasurableSet (g ⁻¹' Ioi c ∩ (Ioo (0 : ℝ) 1)ᶜ) := by
    by_cases hc : c < 0
    · have heq : g ⁻¹' Ioi c ∩ (Ioo (0 : ℝ) 1)ᶜ = (Ioo (0 : ℝ) 1)ᶜ := by
        ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [g, hu, hc]
      rw [heq]; exact measurableSet_Ioo.compl
    · have heq : g ⁻¹' Ioi c ∩ (Ioo (0 : ℝ) 1)ᶜ = ∅ := by
        ext u; by_cases hu : u ∈ Ioo (0 : ℝ) 1 <;> simp [g, hu, hc]
      rw [heq]; exact MeasurableSet.empty
  rw [hsplit]
  exact h1.union h2

private theorem quantileExposure_nonneg_of_support_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Ici (0 : ℝ))ᶜ = 0) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ quantileExposure (quantile μ) u := by
  rw [quantileExposure, intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun v hv ↦ ?_
  have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
  exact div_nonneg (quantile_ge_of_support_Ici hsupp hv_Ioo) (sub_pos.mpr hv_Ioo.2).le

private theorem firstConcessionExposure_ae_nonneg (F : RegularValueDist) :
    ∀ᵐ θ : ℝ × ℝ ∂(F.μ.prod F.μ), 0 ≤ firstConcessionExposure F θ := by
  have hm := F.isOpen_interiorInterval.measurableSet
  have h1 : F.μ F.interiorInterval = 1 := by
    have h := measure_add_measure_compl (μ := F.μ) hm
    rw [F.measure_compl_interiorInterval, add_zero, measure_univ] at h; exact h
  have hae : ∀ᵐ θ : ℝ × ℝ ∂(F.μ.prod F.μ),
      θ.1 ∈ F.interiorInterval ∧ θ.2 ∈ F.interiorInterval := by
    refine ae_iff.mpr ?_
    have hsub : {θ : ℝ × ℝ | ¬(θ.1 ∈ F.interiorInterval ∧ θ.2 ∈ F.interiorInterval)} =
        (F.interiorInterval ×ˢ F.interiorInterval)ᶜ := by
      ext θ; simp [mem_prod]
    rw [hsub, prob_compl_eq_zero_iff (hm.prod hm), Measure.prod_prod, h1, mul_one]
  filter_upwards [hae] with θ ⟨hθ1, hθ2⟩
  have hmin_lt : ENNReal.ofReal (min θ.1 θ.2) < F.θMax := by
    rcases le_total θ.1 θ.2 with hle | hle
    · simpa [min_eq_left hle] using hθ1.2
    · simpa [min_eq_right hle] using hθ2.2
  have hmin_ho : min θ.1 θ.2 ∈ F.halfOpenSupport := ⟨le_min hθ1.1.le hθ2.1.le, hmin_lt⟩
  have hu : F.cdfFn (min θ.1 θ.2) ∈ Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg F.μ _, F.cdfFn_lt_one hmin_ho.2⟩
  have hq : F.quantileFn (F.cdfFn (min θ.1 θ.2)) = min θ.1 θ.2 :=
    F.quantileFn_cdfFn ⟨hmin_ho.1, hmin_ho.2.le⟩
  unfold firstConcessionExposure
  rw [← hq, plannedExposure_quantileFn F hu]
  exact quantileExposure_nonneg F hu

private theorem shiftedRankMatch_value_nonneg (FA FB : RegularValueDist) (s w : ℝ) :
    0 ≤ FB.quantileFn (shiftedRankMatch FA.quantileFn FB.quantileFn s w) := by
  let S := {v ∈ Ioo (0 : ℝ) 1 |
    matchingIndex FA.quantileFn w + s ≤ matchingIndex FB.quantileFn v}
  change 0 ≤ quantile FB.μ (sInf S)
  by_cases hle0 : sInf S ≤ 0
  · rw [quantile, if_pos hle0, FB.support_eq]
    have hmin_mem : FB.θMin ∈ FB.supportInterval := ⟨le_rfl, FB.θMin_lt_θMax.le⟩
    exact FB.θMin_nonneg.trans (le_csInf ⟨FB.θMin, hmin_mem⟩ fun x hx ↦ hx.1)
  · have hpos : 0 < sInf S := not_le.mp hle0
    have hlt1 : sInf S < 1 := by
      by_cases hne : S.Nonempty
      · obtain ⟨v, hvS⟩ := hne
        rcases (csInf_le ⟨0, fun z hz ↦ hz.1.1.le⟩ hvS).lt_or_eq with hlt | heq
        · exact hlt.trans hvS.1.2
        · exact heq ▸ hvS.1.2
      · simp [Set.not_nonempty_iff_eq_empty.mp hne] at hpos
    exact FB.θMin_nonneg.trans
      (quantile_ge_of_support_Ici FB.measure_compl_Ici_θMin ⟨hpos, hlt1⟩)

private theorem asymFirstConcessionExposure_nonneg (F₁ F₂ : RegularValueDist) (k : ℝ)
    (hk : IsAdmissibleShift F₁.quantileFn F₂.quantileFn k) (θ : ℝ × ℝ) :
    0 ≤ asymFirstConcessionExposure F₁ F₂ k θ := by
  have hnn_exp : ∀ (FA FB : RegularValueDist) (s : ℝ) (u : ℝ),
      u ∈ Icc (0 : ℝ) 1 →
      0 ≤ shiftedExposure₁ FA.quantileFn FB.quantileFn s u := by
    intro FA FB s u hu
    unfold shiftedExposure₁
    split_ifs with hle
    · exact le_rfl
    · have hu_gt : shiftedLowestRank₁ FA.quantileFn FB.quantileFn s < u := not_le.mp hle
      rw [intervalIntegral.integral_of_le hu_gt.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun w hw ↦ ?_
      have hw_lt1 : w < 1 := hw.2.trans_le hu.2
      have hvw := shiftedRankMatch_value_nonneg FA FB s w
      exact div_nonneg hvw (sub_pos.mpr hw_lt1).le
  have hu1 : F₁.cdfFn θ.1 ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg F₁.μ _, cdf_le_one F₁.μ _⟩
  have hu2 : F₂.cdfFn θ.2 ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg F₂.μ _, cdf_le_one F₂.μ _⟩
  have _ := hk
  exact le_min (hnn_exp F₁ F₂ k (F₁.cdfFn θ.1) hu1) (hnn_exp F₂ F₁ (-k) (F₂.cdfFn θ.2) hu2)

private theorem lemmaIntegratedQuantileComparison_univ :
    ∀ (μ μ_hat : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_hat],
      μ (Ici (0 : ℝ))ᶜ = 0 →
        μ_hat (Ici (0 : ℝ))ᶜ = 0 →
        Integrable (fun x : ℝ ↦ x) μ →
        Integrable (fun x : ℝ ↦ x) μ_hat →
        (let M := fun u ↦ ∫ v in (0 : ℝ)..u, quantile μ v
         let M_hat := fun u ↦ ∫ v in (0 : ℝ)..u, quantile μ_hat v
         (∀ u ∈ Icc (0 : ℝ) 1, M u ≤ M_hat u) →
           ∀ Φ : ℝ → ℝ, ContDiff ℝ 1 Φ → Antitone Φ → ConvexOn ℝ univ Φ →
             IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ) u))
               (Ioo (0 : ℝ) 1) volume ∧
               IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ_hat) u))
                 (Ioo (0 : ℝ) 1) volume ∧
               (2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) ≤
                 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)) ∧
               ((∃ u ∈ Icc (0 : ℝ) 1, M u ≠ M_hat u) → (∀ z : ℝ, deriv Φ z < 0) →
                 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) <
                   2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)) ∧
               (∀ F : RegularValueDist, F.μ = μ →
                 ∫ θ, Φ (firstConcessionExposure F θ) ∂(F.μ.prod F.μ) =
                   2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u))) := by
  intro μ μ_hat _ _ hsupp hsupp_hat hid hid_hat M M_hat hM Φ hΦc hΦdec hΦcx
  let ν : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (quantile μ) (fun _ ↦ 0)
  let ν_hat : ℝ → ℝ := (Ioo (0 : ℝ) 1).piecewise (quantile μ_hat) (fun _ ↦ 0)
  have hν_meas : Measurable ν :=
    measurable_piecewise_Ioo_of_monotoneOn (monotoneOn_quantile hsupp)
  have hν_hat_meas : Measurable ν_hat :=
    measurable_piecewise_Ioo_of_monotoneOn (monotoneOn_quantile hsupp_hat)
  have hν_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ν v := fun v hv ↦ by
    simpa [ν, piecewise_eq_of_mem _ _ _ hv] using quantile_ge_of_support_Ici hsupp hv
  have hν_hat_nn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ ν_hat v := fun v hv ↦ by
    simpa [ν_hat, piecewise_eq_of_mem _ _ _ hv] using quantile_ge_of_support_Ici hsupp_hat hv
  have hν_int : IntegrableOn ν (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_quantile hsupp hid).congr_fun
      (fun v hv ↦ (piecewise_eq_of_mem _ _ _ hv).symm) measurableSet_Ioo
  have hν_hat_int : IntegrableOn ν_hat (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_quantile hsupp_hat hid_hat).congr_fun
      (fun v hv ↦ (piecewise_eq_of_mem _ _ _ hv).symm) measurableSet_Ioo
  have hM_ν : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, ν v = M u := by
    intro u hu
    dsimp only [M]
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦
      piecewise_eq_of_mem _ _ _ ⟨hv.1, hv.2.trans_le hu.2⟩
  have hM_ν_hat : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, ν_hat v = M_hat u := by
    intro u hu
    dsimp only [M_hat]
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦
      piecewise_eq_of_mem _ _ _ ⟨hv.1, hv.2.trans_le hu.2⟩
  have hcum : ∀ u ∈ Icc (0 : ℝ) 1, ∫ v in (0 : ℝ)..u, (ν v - ν_hat v) ≤ 0 := by
    intro u hu
    have hi₁ : IntervalIntegrable ν volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mpr
        (hν_int.mono_set (Ioo_subset_Ioo_right hu.2))
    have hi₂ : IntervalIntegrable ν_hat volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu.1).mpr
        (hν_hat_int.mono_set (Ioo_subset_Ioo_right hu.2))
    rw [intervalIntegral.integral_sub hi₁ hi₂, hM_ν u hu, hM_ν_hat u hu]
    exact sub_nonpos.mpr (hM u hu)
  have hZ_eq : ∀ u ∈ Ioo (0 : ℝ) 1, quantileExposure ν u = quantileExposure (quantile μ) u := by
    intro u hu
    rw [quantileExposure, quantileExposure, intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      dsimp only [ν]
      rw [piecewise_eq_of_mem _ _ _ hv_Ioo]
  have hZ_hat_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
      quantileExposure ν_hat u = quantileExposure (quantile μ_hat) u := by
    intro u hu
    rw [quantileExposure, quantileExposure, intervalIntegral.integral_of_le hu.1.le,
      intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      have hv_Ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
      dsimp only [ν_hat]
      rw [piecewise_eq_of_mem _ _ _ hv_Ioo]
  obtain ⟨hint_hat_ν, hint_ν, hle_ν, hlt_ν⟩ := quantilePath_le_and_lt
    hν_hat_meas hν_meas hν_hat_nn hν_nn hν_hat_int hν_int hcum hΦc hΦdec hΦcx
  have hint_q : IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ) u))
      (Ioo (0 : ℝ) 1) volume :=
    hint_ν.congr_fun (fun u hu ↦ by dsimp only; rw [hZ_eq u hu]) measurableSet_Ioo
  have hint_q_hat : IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ_hat) u))
      (Ioo (0 : ℝ) 1) volume :=
    hint_hat_ν.congr_fun (fun u hu ↦ by dsimp only; rw [hZ_hat_eq u hu]) measurableSet_Ioo
  have hint_eq_q : (∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν u)) =
      ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hZ_eq u hu]
  have hint_eq_q_hat : (∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure ν_hat u)) =
      ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hZ_hat_eq u hu]
  rw [hint_eq_q, hint_eq_q_hat] at hle_ν hlt_ν
  refine ⟨hint_q, hint_q_hat, hle_ν, fun ⟨u₁, hu₁, hne⟩ hΦ'_neg ↦ ?_, fun F hFμ ↦ ?_⟩
  · have hlt₁ : M u₁ < M_hat u₁ := lt_of_le_of_ne (hM u₁ hu₁) hne
    have hex_Ioo : ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∫ v in (0 : ℝ)..u₀, (ν v - ν_hat v) < 0 := by
      have hne0 : u₁ ≠ 0 := by
        rintro rfl
        simp [M, M_hat] at hne
      rcases hu₁.2.eq_or_lt with rfl | hu₁_lt1
      · have hcont_M : ContinuousOn M (Icc (0 : ℝ) 1) := by
          have hp := intervalIntegral.continuousOn_primitive_interval'
            (intervalIntegrable_quantile hsupp hid ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
            left_mem_uIcc
          rwa [uIcc_of_le zero_le_one] at hp
        have hcont_M_hat : ContinuousOn M_hat (Icc (0 : ℝ) 1) := by
          have hp := intervalIntegral.continuousOn_primitive_interval'
            (intervalIntegrable_quantile hsupp_hat hid_hat ⟨le_rfl, zero_le_one⟩
              ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
          rwa [uIcc_of_le zero_le_one] at hp
        have hcont_diff : ContinuousOn (fun u ↦ M u - M_hat u) (Icc (0 : ℝ) 1) :=
          hcont_M.sub hcont_M_hat
        let ε := (M_hat 1 - M 1) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousOn_iff.mp hcont_diff 1
          ⟨zero_le_one, le_rfl⟩ ε hε
        let u₀ := max (1 / 2) (1 - δ / 2)
        have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
            max_lt (by norm_num) (by linarith)⟩
        have hdist : dist u₀ 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu₀.2)]
          have hge : 1 - δ / 2 ≤ u₀ := le_max_right _ _
          linarith
        have hclose := Real.dist_eq _ _ ▸ hball u₀ ⟨hu₀.1.le, hu₀.2.le⟩ hdist
        have hneg_u₀ : M u₀ - M_hat u₀ < 0 := by
          have hle_abs := (abs_lt.mp hclose).2
          dsimp [ε] at hle_abs
          linarith
        have hi₁ : IntervalIntegrable ν volume 0 u₀ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.1.le).mpr
            (hν_int.mono_set (Ioo_subset_Ioo_right hu₀.2.le))
        have hi₂ : IntervalIntegrable ν_hat volume 0 u₀ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀.1.le).mpr
            (hν_hat_int.mono_set (Ioo_subset_Ioo_right hu₀.2.le))
        refine ⟨u₀, hu₀, ?_⟩
        rw [intervalIntegral.integral_sub hi₁ hi₂, hM_ν u₀ ⟨hu₀.1.le, hu₀.2.le⟩,
          hM_ν_hat u₀ ⟨hu₀.1.le, hu₀.2.le⟩]
        exact hneg_u₀
      · have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu₁.1 hne0.symm, hu₁_lt1⟩
        have hi₁ : IntervalIntegrable ν volume 0 u₁ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.1).mpr
            (hν_int.mono_set (Ioo_subset_Ioo_right hu₁.2))
        have hi₂ : IntervalIntegrable ν_hat volume 0 u₁ :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.1).mpr
            (hν_hat_int.mono_set (Ioo_subset_Ioo_right hu₁.2))
        refine ⟨u₁, hu₁_Ioo, ?_⟩
        rw [intervalIntegral.integral_sub hi₁ hi₂, hM_ν u₁ hu₁, hM_ν_hat u₁ hu₁]
        linarith
    exact hlt_ν hex_Ioo hΦ'_neg
  · subst hFμ
    have hΦ_bdd : ∃ C D : ℝ, ∀ z : ℝ, 0 ≤ z → |Φ z| ≤ C + D * z := by
      refine ⟨|Φ 0|, |Φ (-1) - Φ 0|, fun z hz ↦ ?_⟩
      have hupper : Φ z ≤ Φ 0 := hΦdec hz
      have hzp1 : 0 < z + 1 := by linarith
      let p := z / (z + 1)
      let q := 1 / (z + 1)
      have hp : 0 ≤ p := div_nonneg hz hzp1.le
      have hq : 0 ≤ q := div_nonneg zero_le_one hzp1.le
      have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hzp1.ne']
      have hconv := hΦcx.2 (mem_univ (-1)) (mem_univ z) hp hq hpq
      have hpt : p • (-1 : ℝ) + q • z = 0 := by
        simp only [smul_eq_mul, p, q]; field_simp [hzp1.ne']; ring
      rw [hpt] at hconv
      simp only [smul_eq_mul, p, q] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hzp1.le
      have hrhs : (z + 1) * (z / (z + 1) * Φ (-1) + 1 / (z + 1) * Φ z) =
          z * Φ (-1) + Φ z := by field_simp [hzp1.ne']
      rw [hrhs] at hmul
      have hlower : Φ 0 - |Φ (-1) - Φ 0| * z ≤ Φ z := by
        have habs : Φ (-1) - Φ 0 ≤ |Φ (-1) - Φ 0| := le_abs_self _
        have hprod : (Φ (-1) - Φ 0) * z ≤ |Φ (-1) - Φ 0| * z :=
          mul_le_mul_of_nonneg_right habs hz
        linarith
      exact abs_le.mpr ⟨by linarith [le_abs_self (-Φ 0), abs_neg (Φ 0)],
        by linarith [le_abs_self (Φ 0), mul_nonneg (abs_nonneg (Φ (-1) - Φ 0)) hz]⟩
    exact (firstConcessionExposure_expectation_eq F hΦc.continuous.measurable hΦ_bdd).2

/-- **Lemma 1** (`\ref{lem:integrated-quantile}`, Integrated-quantile comparison; `main.tex`,
Appendix B) on $[0, \infty)$. -/
theorem lemmaIntegratedQuantileComparison : lemmaIntegratedQuantileComparisonSpec := by
  intro μ μ_hat _ _ hsupp hsupp_hat hid hid_hat M M_hat hM Φ hΦc hΦdec hΦcx
  obtain ⟨Φ_ext, hag, hC1, hanti, hcx, hneg_imp⟩ :=
    exists_contDiff_extension_Ici_zero hΦc hΦdec hΦcx
  obtain ⟨hi_μ, hi_hat, hle, hlt, hF_eq⟩ :=
    lemmaIntegratedQuantileComparison_univ μ μ_hat hsupp hsupp_hat hid hid_hat hM Φ_ext hC1 hanti
      hcx
  have h_eq_μ : ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 - u) * Φ_ext (quantileExposure (quantile μ) u) =
        (1 - u) * Φ (quantileExposure (quantile μ) u) :=
    fun u hu ↦ by rw [hag _ (quantileExposure_nonneg_of_support_Ici hsupp hu)]
  have h_eq_hat : ∀ u ∈ Ioo (0 : ℝ) 1,
      (1 - u) * Φ_ext (quantileExposure (quantile μ_hat) u) =
        (1 - u) * Φ (quantileExposure (quantile μ_hat) u) :=
    fun u hu ↦ by rw [hag _ (quantileExposure_nonneg_of_support_Ici hsupp_hat hu)]
  have hint_μ_eq :
      (∫ u in (0 : ℝ)..1, (1 - u) * Φ_ext (quantileExposure (quantile μ) u)) =
        ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h_eq_μ
  have hint_hat_eq :
      (∫ u in (0 : ℝ)..1, (1 - u) * Φ_ext (quantileExposure (quantile μ_hat) u)) =
        ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h_eq_hat
  rw [hint_μ_eq, hint_hat_eq] at hle hlt
  refine ⟨hi_μ.congr_fun h_eq_μ measurableSet_Ioo,
    hi_hat.congr_fun h_eq_hat measurableSet_Ioo,
    hle, fun hex hneg ↦ hlt hex (hneg_imp hneg), fun F hFμ ↦ ?_⟩
  have hae : (fun θ ↦ Φ_ext (firstConcessionExposure F θ)) =ᵐ[F.μ.prod F.μ]
      fun θ ↦ Φ (firstConcessionExposure F θ) := by
    filter_upwards [firstConcessionExposure_ae_nonneg F] with θ hθ using hag _ hθ
  rw [← integral_congr_ae hae, hF_eq F hFμ, hint_μ_eq]

/-- **Inequality (OD.1)** (`\eqref{mps-dcx}`, Symmetric planned-exposure ordering; `online.tex`,
Online Appendix OD). -/
theorem propPlannedExposureOrdering_v27 : propPlannedExposureOrderingSpec := by
  intro F₀ F₁ hmps Φ hΦc hΦdec hΦcx
  obtain ⟨Φ_ext, hag, hC1, hanti, hcx, hneg_imp⟩ :=
    exists_contDiff_extension_Ici_zero hΦc hΦdec hΦcx
  obtain ⟨hi₀, hi₁, hle, hlt⟩ := propPlannedExposureOrdering F₀ F₁ hmps Φ_ext hC1 hanti hcx
  have hae₀ : (fun θ ↦ Φ_ext (firstConcessionExposure F₀ θ)) =ᵐ[F₀.μ.prod F₀.μ]
      fun θ ↦ Φ (firstConcessionExposure F₀ θ) := by
    filter_upwards [firstConcessionExposure_ae_nonneg F₀] with θ hθ using hag _ hθ
  have hae₁ : (fun θ ↦ Φ_ext (firstConcessionExposure F₁ θ)) =ᵐ[F₁.μ.prod F₁.μ]
      fun θ ↦ Φ (firstConcessionExposure F₁ θ) := by
    filter_upwards [firstConcessionExposure_ae_nonneg F₁] with θ hθ using hag _ hθ
  have hi₀_eq : ∫ θ, Φ_ext (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) =
      ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) := integral_congr_ae hae₀
  have hi₁_eq : ∫ θ, Φ_ext (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ) =
      ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ) := integral_congr_ae hae₁
  rw [hi₀_eq, hi₁_eq] at hle hlt
  exact ⟨hi₀.congr hae₀, hi₁.congr hae₁, hle,
    fun hne hneg ↦ hlt ((isNontrivialComparison_iff_ne F₀.μ F₁.μ).mpr hne) (hneg_imp hneg)⟩

/-- **Proposition OD.1** (`\ref{cor:asym-exposure}`, Asymmetric planned-exposure ordering;
`online.tex`, Online Appendix OD). -/
theorem corAsymExposureOrdering_v27 : corAsymExposureOrderingSpec := by
  intro F₀ F₁ F₂ hmps₁ hmps₂ Q₁ Q₂ C_c
  obtain ⟨⟨hint₀, hpos₀, hadm, hκ_mean⟩, hshape_core⟩ :=
    corAsymExposureOrdering_core_of_limitMatching lemmaLimitMatching F₀ F₁ F₂ hmps₁ hmps₂
  have hne_iff : (F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
      (IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) :=
    Or.imp (isNontrivialComparison_iff_ne F₀.μ F₁.μ).mpr
      (isNontrivialComparison_iff_ne F₀.μ F₂.μ).mpr
  refine ⟨⟨hint₀, hpos₀,
    fun k hk ↦ ⟨(hadm k hk).1, (hadm k hk).2.1, fun hne ↦ (hadm k hk).2.2 (hne_iff hne)⟩,
    fun κ hκ ↦ ⟨(hκ_mean κ hκ).1, (hκ_mean κ hκ).2.1,
      fun hne ↦ (hκ_mean κ hκ).2.2 (hne_iff hne)⟩⟩,
    fun hshape Φ hΦc hΦdec hΦcx ↦ ?_⟩
  obtain ⟨Φ_ext, hag, hC1, hanti, hcx, hneg_imp⟩ :=
    exists_contDiff_extension_Ici_zero hΦc hΦdec hΦcx
  obtain ⟨hi₀, hκ_dcx, hinf_dcx⟩ := hshape_core hshape Φ_ext hC1 hanti hcx
  have hae₀ : (fun θ ↦ Φ_ext (firstConcessionExposure F₀ θ)) =ᵐ[F₀.μ.prod F₀.μ]
      fun θ ↦ Φ (firstConcessionExposure F₀ θ) := by
    filter_upwards [firstConcessionExposure_ae_nonneg F₀] with θ hθ using hag _ hθ
  have hi₀_eq : ∫ θ, Φ_ext (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) =
      ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) := integral_congr_ae hae₀
  refine ⟨hi₀.congr hae₀, fun κ hκ ↦ ?_, fun hdiv ↦ ?_⟩
  · obtain ⟨c_seq, hc_mem, hc_lim, hc_lt⟩ :=
      show ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto s atTop (𝓝 1) ∧
          Tendsto s atTop (𝓝[<] (1 : ℝ)) from by
        refine ⟨fun n ↦ 1 - 1 / ((n : ℝ) + 2), fun n ↦ ?_, ?_, ?_⟩
        · have hd : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          exact ⟨by linarith [(div_lt_one (zero_lt_one.trans hd)).mpr hd],
            sub_lt_self 1 (div_pos zero_lt_one (zero_lt_one.trans hd))⟩
        · have hr : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
              fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
          simpa using tendsto_const_nhds.sub hr
        · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
          · have hr : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr
                fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
            simpa using tendsto_const_nhds.sub hr
          · have hd : (0 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            exact sub_lt_self 1 (div_pos zero_lt_one hd)
    have hadm_κ : IsAdmissibleShift F₁.quantileFn F₂.quantileFn κ :=
      ((lemmaLimitMatching F₁ F₂).1 c_seq κ hc_mem hc_lim (hκ.comp hc_lt)).1
    have hfun_eq : (fun θ ↦ Φ_ext (asymFirstConcessionExposure F₁ F₂ κ θ)) =
        fun θ ↦ Φ (asymFirstConcessionExposure F₁ F₂ κ θ) := by
      ext θ; exact hag _ (asymFirstConcessionExposure_nonneg F₁ F₂ κ hadm_κ θ)
    obtain ⟨hi_κ, hle_κ, hlt_κ⟩ := hκ_dcx κ hκ
    rw [hi₀_eq, hfun_eq] at hle_κ hlt_κ
    rw [hfun_eq] at hi_κ
    exact ⟨hi_κ, hle_κ, fun hne hneg ↦ hlt_κ (hne_iff hne) (hneg_imp hneg)⟩
  · obtain ⟨hle_0, hlt_0⟩ := hinf_dcx hdiv
    rw [hi₀_eq, hag 0 le_rfl] at hle_0 hlt_0
    exact ⟨hle_0, fun hneg ↦ hlt_0 (hneg_imp hneg)⟩

/-! ## 4. Symmetric Peace-Limit Bridge (`symmetricPeaceIsLimitSpec`, `R6(a)`) -/

/-- **Symmetric peace-limit bridge (`symmetricPeaceIsLimitSpec`).** -/
theorem symmetricPeaceIsLimit : symmetricPeaceIsLimitSpec := by
  intro F G σ₁ σ₂ hσ
  have hProp3 := propUpperTailSelection_of_limitMatching lemmaLimitMatching F F G
  have hC_zero : Tendsto (perturbedMatchingShift F.quantileFn F.quantileFn)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr fun _ ↦ (sub_self _).symm
  obtain ⟨hadm₀, _, _, _, _, _, _, _, hq_shift⟩ :=
    (hProp3.2.2.2.2 σ₁ σ₂ hσ).2.2.2 0 hC_zero
  have hshift_eq : shiftedPeaceProb G F F 0 = peaceProb G F :=
    ((lemmaDisasterFormula F F 0 hadm₀ G G).2.2.2.2 (fun _ _ ↦ rfl) rfl).1
  exact hshift_eq ▸ hq_shift

/-! ## 5. Lemma OA.3 (`propSelectedSymmetricEquilibriumFull`) & Proposition 1
(`propEquilibriumAndSelection`, `R2` + `O4`) -/

private theorem tendsto_quantileExposure_atTop_aux (F : RegularValueDist) :
    Tendsto (quantileExposure F.quantileFn) (𝓝[<] (1 : ℝ)) atTop := by
  let q₀ := F.quantileFn (1 / 2)
  have hq₀_pos : 0 < q₀ :=
    F.θMin_nonneg.trans_lt (F.quantileFn_mem_interiorInterval ⟨by norm_num, by norm_num⟩).1
  have hS_lim : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_sub : Continuous (fun u : ℝ ↦ 1 - u) := continuous_const.sub continuous_id
      simpa using (hc_sub.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.mpr (mem_Iio.mp hu)
  have hlog_atTop : Tendsto (fun u ↦ -Real.log (1 - u)) (𝓝[<] (1 : ℝ)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hS_lim)
  have hrhs_atTop : Tendsto (fun u ↦ q₀ * (Real.log (1 / 2) + -Real.log (1 - u)))
      (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_const_nhds.add_atTop hlog_atTop).const_mul_atTop hq₀_pos
  refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ hrhs_atTop
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
  let g : ℝ → ℝ := fun v ↦ F.quantileFn v / (1 - v)
  have hg_int_on : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < 1 → IntervalIntegrable g volume a b := by
    intro a b ha0 hab hb1
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (F.continuousOn_quantileFn.mono fun v hv ↦ ⟨ha0.trans hv.1, hv.2.trans_lt hb1⟩).div
      (continuousOn_const.sub continuousOn_id)
      fun v hv ↦ (sub_pos.mpr (hv.2.trans_lt hb1)).ne'
  have hint_0 : IntervalIntegrable g volume 0 (1 / 2) :=
    hg_int_on 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  have hint_u : IntervalIntegrable g volume (1 / 2) u :=
    hg_int_on (1 / 2) u (by norm_num) hu.1.le hu.2
  have hsplit : quantileExposure F.quantileFn u =
      (∫ v in (0 : ℝ)..(1 / 2), g v) + ∫ v in (1 / 2 : ℝ)..u, g v :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0 hint_u).symm
  have h0_nn : 0 ≤ ∫ v in (0 : ℝ)..(1 / 2), g v := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun v hv ↦ ?_
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
    exact div_nonneg (F.θMin_nonneg.trans (F.quantileFn_mem_halfOpenSupport hv_Ico).1)
      (sub_pos.mpr hv_Ico.2).le
  have hc_int : IntervalIntegrable (fun v ↦ q₀ / (1 - v)) volume (1 / 2) u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.1.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun v hv ↦ (sub_pos.mpr (hv.2.trans_lt hu.2)).ne'
  have hc_val : ∫ v in (1 / 2 : ℝ)..u, q₀ / (1 - v) =
      q₀ * (Real.log (1 / 2) + -Real.log (1 - u)) := by
    have hd : ∀ v ∈ uIcc (1 / 2 : ℝ) u,
        HasDerivAt (fun w ↦ -q₀ * Real.log (1 - w)) (q₀ / (1 - v)) v := by
      intro v hv
      rw [uIcc_of_le hu.1.le] at hv
      have hv1 : 0 < 1 - v := sub_pos.mpr (hv.2.trans_lt hu.2)
      exact ((((hasDerivAt_id' v).const_sub 1).log hv1.ne').const_mul (-q₀)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_int]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  have hmono_int : ∫ v in (1 / 2 : ℝ)..u, q₀ / (1 - v) ≤ ∫ v in (1 / 2 : ℝ)..u, g v := by
    refine intervalIntegral.integral_mono_on hu.1.le hc_int hint_u fun v hv ↦ ?_
    have hv_Ico : v ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hv.1], hv.2.trans_lt hu.2⟩
    exact div_le_div_of_nonneg_right
      (F.strictMonoOn_quantileFn.monotoneOn ⟨by norm_num, by norm_num⟩ hv_Ico hv.1)
      (sub_pos.mpr hv_Ico.2).le
  linarith [hsplit, h0_nn, hc_val, hmono_int]

private theorem measurable_update_const {s : ℝ → ℝ≥0∞} (hs : Measurable s) (x₀ : ℝ)
    (v : ℝ≥0∞) : Measurable (Function.update s x₀ v) := by
  have heq : Function.update s x₀ v = fun x ↦ if x = x₀ then v else s x := by
    ext x
    by_cases hx : x = x₀ <;> simp [hx]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton x₀) measurable_const hs

private theorem ae_posSupport_prod_three (G : EscalationTech) (F₁ F₂ : RegularValueDist) :
    ∀ᵐ p : (ℝ × ℝ) × ℝ ∂((F₁.μ.prod F₂.μ).prod G.μ),
      p.1.1 ∈ F₁.posSupportInterval ∧ p.1.2 ∈ F₂.posSupportInterval := by
  refine ae_iff.mpr ?_
  have hsub : {p : (ℝ × ℝ) × ℝ |
      ¬(p.1.1 ∈ F₁.posSupportInterval ∧ p.1.2 ∈ F₂.posSupportInterval)} ⊆
      ((F₁.posSupportIntervalᶜ ×ˢ univ) ×ˢ univ) ∪ ((univ ×ˢ F₂.posSupportIntervalᶜ) ×ˢ univ) := by
    intro p hp
    by_cases hp1 : p.1.1 ∈ F₁.posSupportInterval
    · exact Or.inr ⟨⟨trivial, fun hp2 ↦ hp ⟨hp1, hp2⟩⟩, trivial⟩
    · exact Or.inl ⟨⟨hp1, trivial⟩, trivial⟩
  have hnull1 : ((F₁.μ.prod F₂.μ).prod G.μ) ((F₁.posSupportIntervalᶜ ×ˢ univ) ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, Measure.prod_prod, F₁.measure_compl_posSupportInterval, zero_mul,
      zero_mul]
  have hnull2 : ((F₁.μ.prod F₂.μ).prod G.μ) ((univ ×ˢ F₂.posSupportIntervalᶜ) ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, Measure.prod_prod, F₂.measure_compl_posSupportInterval, mul_zero,
      zero_mul]
  exact measure_mono_null hsub (measure_union_null hnull1 hnull2)

private theorem perturbedInterimPayoff_congr_posSupport (G : EscalationTech)
    (F : RegularValueDist) (c θ : ℝ) (a : ℝ≥0∞) {s₁ s₂ : ℝ → ℝ≥0∞}
    (heq : EqOn s₁ s₂ F.posSupportInterval) :
    perturbedInterimPayoff G F c θ a s₁ = perturbedInterimPayoff G F c θ a s₂ := by
  unfold perturbedInterimPayoff
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr F.measure_compl_posSupportInterval] with y hy
  rw [heq hy]

private theorem strategyPeaceProb_congr_posSupport (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {s₁ σ₁ s₂ σ₂ : ℝ → ℝ≥0∞}
    (h₁ : EqOn s₁ σ₁ F₁.posSupportInterval) (h₂ : EqOn s₂ σ₂ F₂.posSupportInterval) :
    strategyPeaceProb G F₁.μ F₂.μ s₁ s₂ = strategyPeaceProb G F₁.μ F₂.μ σ₁ σ₂ := by
  unfold strategyPeaceProb
  refine measureReal_congr ?_
  filter_upwards [ae_posSupport_prod_three G F₁ F₂] with p ⟨hp1, hp2⟩
  refine propext ?_
  change min (s₁ p.1.1) (s₂ p.1.2) ≤ ENNReal.ofReal p.2 ↔
    min (σ₁ p.1.1) (σ₂ p.1.2) ≤ ENNReal.ofReal p.2
  rw [h₁ hp1, h₂ hp2]

private theorem perturbedStrategyPeaceProb_congr_posSupport (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) (c : ℝ) {s₁ σ₁ s₂ σ₂ : ℝ → ℝ≥0∞}
    (h₁ : EqOn s₁ σ₁ F₁.posSupportInterval) (h₂ : EqOn s₂ σ₂ F₂.posSupportInterval) :
    perturbedStrategyPeaceProb G F₁.μ F₂.μ c s₁ s₂ =
      perturbedStrategyPeaceProb G F₁.μ F₂.μ c σ₁ σ₂ := by
  unfold perturbedStrategyPeaceProb
  rw [strategyPeaceProb_congr_posSupport G F₁ F₂ h₁ h₂,
    strategyPeaceProb_congr_posSupport G F₁ F₂ h₁ (fun _ _ ↦ rfl),
    strategyPeaceProb_congr_posSupport G F₁ F₂ (fun _ _ ↦ rfl) h₂]

private theorem strategyExAnteUtility_congr_posSupport (G : EscalationTech)
    (F₁ F₂ : RegularValueDist) {s₁ σ₁ s₂ σ₂ : ℝ → ℝ≥0∞}
    (h₁ : EqOn s₁ σ₁ F₁.posSupportInterval) (h₂ : EqOn s₂ σ₂ F₂.posSupportInterval) :
    strategyExAnteUtility G F₁.μ F₂.μ s₁ s₂ = strategyExAnteUtility G F₁.μ F₂.μ σ₁ σ₂ := by
  unfold strategyExAnteUtility
  refine integral_congr_ae ?_
  filter_upwards [ae_posSupport_prod_three G F₁ F₂] with p ⟨hp1, hp2⟩
  rw [h₁ hp1, h₂ hp2]

private theorem continuousOn_selectedPhysicalStrategy_aux (G : EscalationTech)
    (F : RegularValueDist) :
    ContinuousOn (selectedPhysicalStrategy G F) F.halfOpenSupport := by
  have hβ_eq : EqOn (plannedExposure F) (fun x ↦ quantileExposure F.quantileFn (F.cdfFn x))
      F.halfOpenSupport := by
    intro x hx
    have hu : F.cdfFn x ∈ Ico (0 : ℝ) 1 := ⟨cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩
    have hq : F.quantileFn (F.cdfFn x) = x := F.quantileFn_cdfFn ⟨hx.1, hx.2.le⟩
    conv_lhs => rw [← hq]
    exact plannedExposure_quantileFn F hu
  have hβ_cont : ContinuousOn (plannedExposure F) F.halfOpenSupport :=
    ((continuousOn_quantileExposure F).comp F.continuous_cdfFn.continuousOn
      fun x hx ↦ ⟨cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩).congr hβ_eq
  exact G.continuousOn_invHazardClock.comp hβ_cont fun x hx ↦ by
    rw [hβ_eq hx]
    exact quantileExposure_nonneg F ⟨cdf_nonneg F.μ x, F.cdfFn_lt_one hx.2⟩

private theorem symmetric_perturbed_iff (F : RegularValueDist) (G : EscalationTech) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (s₁ s₂ : ℝ → ℝ≥0∞) :
    (IsPerturbedEquilibrium G F c s₁ s₂ ↔
      IsAsymPerturbedEquilibrium G F F c s₁ s₂ ∧ s₁ F.θMin = 0 ∧ s₂ F.θMin = 0) ∧
      (IsAsymPerturbedEquilibrium G F F c s₁ s₂ →
        EqOn s₁ s₂ F.posSupportInterval ∧
          IsPerturbedEquilibrium G F c
            (Function.update s₁ F.θMin 0) (Function.update s₂ F.θMin 0)) := by
  have hcan_sym : IsPerturbedEquilibrium G F c
      (perturbedExtendedStrategy G F c) (perturbedExtendedStrategy G F c) :=
    isPerturbedEquilibrium_canonical G F hc
  have hcan_asym : IsAsymPerturbedEquilibrium G F F c
      (perturbedExtendedStrategy G F c) (perturbedExtendedStrategy G F c) :=
    ⟨hcan_sym.1, hcan_sym.2.1,
      fun θ hθ a ↦ hcan_sym.2.2.1 θ ⟨hθ.1.le, hθ.2⟩ a,
      fun θ hθ a ↦ hcan_sym.2.2.2 θ ⟨hθ.1.le, hθ.2⟩ a⟩
  have hcan_min : perturbedExtendedStrategy G F c F.θMin = 0 := by
    have hmin_supp : F.θMin ∈ F.supportInterval := ⟨le_rfl, F.θMin_lt_θMax.le⟩
    simp [perturbedExtendedStrategy, hmin_supp.2, perturbedPhysicalStrategy,
      perturbedPlannedExposure, G.invHazardClock_zero]
  have hcan_props := asymPerturbedEquilibrium_canonical_props F F G hc
  have heq_pos_of_asym : ∀ u₁ u₂ : ℝ → ℝ≥0∞,
      IsAsymPerturbedEquilibrium G F F c u₁ u₂ →
        EqOn u₁ (perturbedExtendedStrategy G F c) F.posSupportInterval ∧
          EqOn u₂ (perturbedExtendedStrategy G F c) F.posSupportInterval := by
    intro u₁ u₂ hu
    have hu_can := hcan_props.2.1 u₁ u₂ hu
    have hp_can := hcan_props.2.1 _ _ hcan_asym
    exact ⟨hu_can.1.trans hp_can.1.symm, hu_can.2.trans hp_can.2.symm⟩
  have hbwd : ∀ u₁ u₂ : ℝ → ℝ≥0∞,
      IsAsymPerturbedEquilibrium G F F c u₁ u₂ → u₁ F.θMin = 0 → u₂ F.θMin = 0 →
        IsPerturbedEquilibrium G F c u₁ u₂ := by
    intro u₁ u₂ hasym hs10 hs20
    obtain ⟨he1, he2⟩ := heq_pos_of_asym u₁ u₂ hasym
    have he1_supp : EqOn u₁ (perturbedExtendedStrategy G F c) F.supportInterval := by
      intro x hx
      rcases hx.1.eq_or_lt with heq_min | hgt
      · rw [← heq_min, hs10, hcan_min]
      · exact he1 ⟨hgt, hx.2⟩
    have he2_supp : EqOn u₂ (perturbedExtendedStrategy G F c) F.supportInterval := by
      intro x hx
      rcases hx.1.eq_or_lt with heq_min | hgt
      · rw [← heq_min, hs20, hcan_min]
      · exact he2 ⟨hgt, hx.2⟩
    refine ⟨hasym.1, hasym.2.1, fun θ hθ a ↦ ?_, fun θ hθ a ↦ ?_⟩
    · rw [perturbedInterimPayoff_congr_posSupport G F c θ a he2,
        he1_supp hθ, perturbedInterimPayoff_congr_posSupport G F c θ _ he2]
      exact hcan_sym.2.2.1 θ hθ a
    · rw [perturbedInterimPayoff_congr_posSupport G F c θ a he1,
        he2_supp hθ, perturbedInterimPayoff_congr_posSupport G F c θ _ he1]
      exact hcan_sym.2.2.2 θ hθ a
  refine ⟨⟨fun hpert ↦ ?_, fun ⟨hasym, h10, h20⟩ ↦ hbwd s₁ s₂ hasym h10 h20⟩, fun hasym ↦ ?_⟩
  · have hmin_supp : F.θMin ∈ F.supportInterval := ⟨le_rfl, F.θMin_lt_θMax.le⟩
    have huniq := eqOn_perturbedExtendedStrategy_of_isPerturbedEquilibrium G F hc hpert
    exact ⟨⟨hpert.1, hpert.2.1,
      fun θ hθ a ↦ hpert.2.2.1 θ ⟨hθ.1.le, hθ.2⟩ a,
      fun θ hθ a ↦ hpert.2.2.2 θ ⟨hθ.1.le, hθ.2⟩ a⟩,
      (huniq.1 hmin_supp).trans hcan_min, (huniq.2 hmin_supp).trans hcan_min⟩
  · obtain ⟨he1, he2⟩ := heq_pos_of_asym s₁ s₂ hasym
    have hupd_asym : IsAsymPerturbedEquilibrium G F F c
        (Function.update s₁ F.θMin 0) (Function.update s₂ F.θMin 0) := by
      have hu1_pos : EqOn (Function.update s₁ F.θMin 0) s₁ F.posSupportInterval :=
        fun x hx ↦ Function.update_of_ne hx.1.ne' 0 s₁
      have hu2_pos : EqOn (Function.update s₂ F.θMin 0) s₂ F.posSupportInterval :=
        fun x hx ↦ Function.update_of_ne hx.1.ne' 0 s₂
      refine ⟨measurable_update_const hasym.1 F.θMin 0,
        measurable_update_const hasym.2.1 F.θMin 0,
        fun θ hθ a ↦ ?_, fun θ hθ a ↦ ?_⟩
      · rw [perturbedInterimPayoff_congr_posSupport G F c θ a hu2_pos, hu1_pos hθ,
          perturbedInterimPayoff_congr_posSupport G F c θ _ hu2_pos]
        exact hasym.2.2.1 θ hθ a
      · rw [perturbedInterimPayoff_congr_posSupport G F c θ a hu1_pos, hu2_pos hθ,
          perturbedInterimPayoff_congr_posSupport G F c θ _ hu1_pos]
        exact hasym.2.2.2 θ hθ a
    refine ⟨he1.trans he2.symm,
      hbwd _ _ hupd_asym (Function.update_self F.θMin 0 s₁) (Function.update_self F.θMin 0 s₂)⟩

private theorem isAsymWildTypeSelectedProfile_symmetric (F : RegularValueDist)
    (G : EscalationTech) :
    IsAsymWildTypeSelectedProfile G F F
      (selectedPhysicalStrategy G F) (selectedPhysicalStrategy G F) := by
  have hsel := (propSelectedSymmetricEquilibrium F G).1
  refine ⟨hsel.1, hsel.1, fun c hc ↦ ?_, fun σ₁ σ₂ hσ ↦ ?_⟩
  · exact ⟨_, _, (asymPerturbedEquilibrium_canonical_props F F G hc).1⟩
  · let s1_zero : ℝ → ℝ → ℝ≥0∞ := fun c ↦
      if c ∈ Ioo (0 : ℝ) 1 then Function.update (σ₁ c) F.θMin 0
      else perturbedExtendedStrategy G F (1 / 2)
    let s2_zero : ℝ → ℝ → ℝ≥0∞ := fun c ↦
      if c ∈ Ioo (0 : ℝ) 1 then Function.update (σ₂ c) F.θMin 0
      else perturbedExtendedStrategy G F (1 / 2)
    have hpert : ∀ c ∈ Ioo (0 : ℝ) 1, IsPerturbedEquilibrium G F c (s1_zero c) (s2_zero c) := by
      intro c hc
      dsimp only [s1_zero, s2_zero]
      rw [if_pos hc, if_pos hc]
      exact ((symmetric_perturbed_iff F G hc (σ₁ c) (σ₂ c)).2 (hσ c hc)).2
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have ht := (hsel.2.2 s1_zero s2_zero hpert x ⟨hx.1.le, hx.2⟩).1
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      dsimp only [s1_zero]
      rw [if_pos hc, Function.update_of_ne hx.1.ne']
    · have ht := (hsel.2.2 s1_zero s2_zero hpert y ⟨hy.1.le, hy.2⟩).2
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      dsimp only [s2_zero]
      rw [if_pos hc, Function.update_of_ne hy.1.ne']

/-- **Lemma OA.3** (`\ref{FOC}`, Selected symmetric equilibrium, `online.tex`, Online Appendix OA),
including continuity on $[\underline\theta, \bar\theta)$, interior `IsAsymPerturbedEquilibrium`
selection, surjectivity onto $[0, \bar T)$, and $\tau(x) \uparrow \bar T$. -/
theorem propSelectedSymmetricEquilibriumFull : propSelectedSymmetricEquilibriumSpec := by
  intro F G
  obtain ⟨h_sel, h_uniq, h_zero, h_mono, h_foc, h_ident, h_br⟩ :=
    propSelectedSymmetricEquilibrium F G
  let τ := selectedPhysicalStrategy G F
  have h_cont : ContinuousOn τ F.halfOpenSupport :=
    continuousOn_selectedPhysicalStrategy_aux G F
  have h_asym_sel : IsAsymWildTypeSelectedProfile G F F τ τ :=
    isAsymWildTypeSelectedProfile_symmetric F G
  have h_surj : SurjOn τ F.halfOpenSupport G.halfOpenSupport := by
    intro t ht
    let b := G.hazardClock t
    have hb_nn : 0 ≤ b := G.hazardClock_nonneg ht
    obtain ⟨u, hu_ge, hu_mem⟩ := ((tendsto_quantileExposure_atTop_aux F).eventually_ge_atTop b
      |>.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hcont : ContinuousOn (quantileExposure F.quantileFn) (Icc 0 u) :=
      (continuousOn_quantileExposure F).mono fun w hw ↦ ⟨hw.1, hw.2.trans_lt hu_mem.2⟩
    have hmem_range : b ∈ Icc (quantileExposure F.quantileFn 0) (quantileExposure F.quantileFn u) :=
      ⟨by simp [quantileExposure, hb_nn], hu_ge⟩
    obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc hu_mem.1.le hcont hmem_range
    have hw_Ico : w ∈ Ico (0 : ℝ) 1 := ⟨hw_Icc.1, hw_Icc.2.trans_lt hu_mem.2⟩
    refine ⟨F.quantileFn w, F.quantileFn_mem_halfOpenSupport hw_Ico, ?_⟩
    dsimp only [τ, selectedPhysicalStrategy]
    rw [plannedExposure_quantileFn F hw_Ico, hw_eq, G.invHazardClock_hazardClock ht]
  have hex_above : ∀ a : ℝ≥0∞, a < G.tMax →
      ∃ x₀ ∈ F.halfOpenSupport, ∀ x ∈ F.halfOpenSupport, x₀ ≤ x → a < ENNReal.ofReal (τ x) := by
    intro a ha
    have ha_ne : a ≠ ⊤ := (lt_of_lt_of_le ha le_top).ne
    have ha_mem : a.toReal ∈ G.halfOpenSupport :=
      ⟨ENNReal.toReal_nonneg, by rwa [ENNReal.ofReal_toReal ha_ne]⟩
    let B := G.hazardClock a.toReal + 1
    have hB_nn : 0 ≤ B := add_nonneg (G.hazardClock_nonneg ha_mem) zero_le_one
    let t₁ := G.invHazardClock B
    have ht₁_mem : t₁ ∈ G.halfOpenSupport := G.invHazardClock_mem_halfOpenSupport hB_nn
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := h_surj ht₁_mem
    refine ⟨x₀, hx₀_mem, fun x hx hle ↦ ?_⟩
    have ha_lt_t₁ : a.toReal < t₁ := by
      calc a.toReal = G.invHazardClock (G.hazardClock a.toReal) :=
            (G.invHazardClock_hazardClock ha_mem).symm
        _ < G.invHazardClock B := G.strictMonoOn_invHazardClock
            (G.hazardClock_nonneg ha_mem) hB_nn (lt_add_one _)
    have ht₁_le_τ : t₁ ≤ τ x := hx₀_eq ▸ h_mono.monotoneOn hx₀_mem hx hle
    rw [← ENNReal.ofReal_toReal ha_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
      (ha_lt_t₁.trans_le ht₁_le_τ)
  have h_tend_fin : F.θMax < ⊤ →
      Tendsto (fun x ↦ ENNReal.ofReal (τ x)) (𝓝[<] F.θMax.toReal) (𝓝 G.tMax) := by
    intro hfin
    have hne : F.θMax ≠ ⊤ := hfin.ne
    have h_toReal_mem : ∀ {x : ℝ}, x < F.θMax.toReal → ENNReal.ofReal x < F.θMax := by
      intro x hx
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [ENNReal.ofReal_eq_zero.mpr hx0]; exact F.θMax_pos
      · rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le).mpr hx
    have hθ_lt : F.θMin < F.θMax.toReal := by
      by_contra! hle
      exact not_le_of_gt F.θMin_lt_θMax
        ((ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hle))
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x₀, hx₀_mem, hx₀⟩ := hex_above a ha
      have hx₀_lt : x₀ < F.θMax.toReal := by
        by_contra! hge
        exact not_le_of_gt hx₀_mem.2
          ((ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hge))
      filter_upwards [Ioo_mem_nhdsLT hx₀_lt] with x hx
      exact hx₀ x ⟨hx₀_mem.1.trans hx.1.le, h_toReal_mem hx.2⟩ hx.1.le
    · filter_upwards [Ioo_mem_nhdsLT hθ_lt] with x hx
      exact (h_ident x ⟨hx.1.le, h_toReal_mem hx.2⟩).1.2.trans ha
  have h_tend_top : F.θMax = ⊤ →
      Tendsto (fun x ↦ ENNReal.ofReal (τ x)) atTop (𝓝 G.tMax) := by
    intro htop
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x₀, hx₀_mem, hx₀⟩ := hex_above a ha
      filter_upwards [Ici_mem_atTop x₀] with x hx
      exact hx₀ x ⟨hx₀_mem.1.trans hx, htop ▸ ENNReal.ofReal_lt_top⟩ hx
    · filter_upwards [Ici_mem_atTop F.θMin] with x hx
      exact (h_ident x ⟨hx, htop ▸ ENNReal.ofReal_lt_top⟩).1.2.trans ha
  exact ⟨h_sel, h_asym_sel, h_uniq, h_zero, h_cont, h_mono, h_surj, h_tend_fin, h_tend_top,
    h_foc, h_ident, h_br⟩

private theorem canonical_type_props_one_side (F₁ F₂ : RegularValueDist) (G : EscalationTech)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let u₀ := perturbedLowestRank₁ Q₁ Q₂ c
    let θ₀₁ := Q₁ u₀
    let σ₁ := asymPerturbedExtendedStrategy₁ G F₁ F₂ c
    let bTop := asymPerturbedExposure₁ Q₁ Q₂ c 1
    let aTop := ENNReal.ofReal (G.invHazardClock bTop)
    σ₁ F₁.θMin = 0 ∧
      θ₀₁ ∈ F₁.halfOpenSupport ∧
      (u₀ = 0 → θ₀₁ = F₁.θMin) ∧
      (u₀ = 0 → F₁.μ {x | σ₁ x = 0} = 0) ∧
      (∀ x ∈ Icc F₁.θMin θ₀₁, σ₁ x = 0) ∧
      (∀ x ∈ F₁.supportInterval, θ₀₁ < x → 0 < σ₁ x) ∧
      ContinuousOn σ₁ F₁.supportInterval ∧
      ContinuousOn (fun x ↦ (σ₁ x).toReal) F₁.supportInterval ∧
      StrictMonoOn σ₁ {x ∈ F₁.supportInterval | θ₀₁ ≤ x} ∧
      StrictMonoOn (fun x ↦ (σ₁ x).toReal) {x ∈ F₁.supportInterval | θ₀₁ ≤ x} ∧
      sSup (σ₁ '' F₁.posSupportInterval) = aTop ∧
      sSup (σ₁ '' F₁.halfOpenSupport) = aTop ∧
      sSup (σ₁ '' F₁.supportInterval) = aTop := by
  intro Q₁ Q₂ u₀ θ₀₁ σ₁ bTop aTop
  obtain ⟨_, _, hlt_tMax, _, hb₁_eq, _, hu₀, _, _, _, hb₁_cont, _, hbTop_pos, _, hb₁_tend, _,
    hb₁_zero, _, hb₁_strict, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
  let B₁ := asymPerturbedExposure₁ F₁.quantileFn F₂.quantileFn c
  have hB₁_zero : ∀ u ∈ Icc 0 u₀, B₁ u = 0 := fun u hu ↦ by
    dsimp only [B₁]
    rw [← hb₁_eq u ⟨hu.1, hu.2.trans_lt hu₀.2⟩, hb₁_zero u hu]
  have hB₁_strict_Ico : StrictMonoOn B₁ (Ico u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    dsimp only [B₁]
    rw [← hb₁_eq u₁ ⟨hu₀.1.trans hu₁.1, hu₁.2⟩, ← hb₁_eq u₂ ⟨hu₀.1.trans hu₂.1, hu₂.2⟩]
    exact hb₁_strict hu₁ hu₂ hlt
  have hB₁_tend : Tendsto B₁ (𝓝[<] (1 : ℝ)) (𝓝 bTop) := by
    refine hb₁_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact hb₁_eq u ⟨hu.1.le, hu.2⟩
  have hB₁_strict : StrictMonoOn B₁ (Icc u₀ 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    rcases hu₂.2.eq_or_lt with rfl | hu₂_lt
    · let m := (u₁ + 1) / 2
      have hm_gt : u₁ < m := by dsimp [m]; linarith
      have hm_lt : m < 1 := by dsimp [m]; linarith
      have hm_Ico : m ∈ Ico u₀ 1 := ⟨hu₁.1.trans hm_gt.le, hm_lt⟩
      have h1 : B₁ u₁ < B₁ m := hB₁_strict_Ico ⟨hu₁.1, hlt⟩ hm_Ico hm_gt
      have h2 : B₁ m ≤ bTop := by
        refine ge_of_tendsto hB₁_tend ?_
        filter_upwards [Ioo_mem_nhdsLT hm_lt] with w hw
        exact (hB₁_strict_Ico hm_Ico ⟨hm_Ico.1.trans hw.1.le, hw.2⟩ hw.1).le
      exact h1.trans_le h2
    · exact hB₁_strict_Ico ⟨hu₁.1, hlt.trans hu₂_lt⟩ ⟨hu₂.1, hu₂_lt⟩ hlt
  have hB₁_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ B₁ u := by
    intro u hu
    rcases le_or_gt u u₀ with hle | hgt
    · rw [hB₁_zero u ⟨hu.1, hle⟩]
    · rw [← hB₁_zero u₀ ⟨hu₀.1, le_rfl⟩]
      exact (hB₁_strict ⟨le_rfl, hu₀.2.le⟩ ⟨hgt.le, hu.2⟩ hgt).le
  have hB₁_cont : ContinuousOn B₁ (Icc (0 : ℝ) 1) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hu_lt
    · rw [ContinuousWithinAt]
      have heq_nhds : 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) = 𝓝[<] 1 ⊔ pure 1 := by
        have hIcc : Icc (0 : ℝ) 1 = Ico (0 : ℝ) 1 ∪ {1} := Ico_union_right zero_le_one |>.symm
        rw [hIcc, nhdsWithin_union, nhdsWithin_singleton]
        congr 1
        exact nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds zero_lt_one)
          (Set.ext fun w ↦ ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.le, h1⟩, h2⟩⟩)
      rw [heq_nhds, tendsto_sup]
      exact ⟨hB₁_tend, tendsto_pure_nhds _ _⟩
    · have hcont_Ico : ContinuousOn B₁ (Ico (0 : ℝ) 1) :=
        hb₁_cont.congr fun w hw ↦ (hb₁_eq w hw).symm
      exact (hcont_Ico u ⟨hu.1, hu_lt⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hu_lt, fun w hw ↦ ⟨hw.2.1, hw.1⟩⟩)
  have hθ₀_ho : θ₀₁ ∈ F₁.halfOpenSupport := F₁.quantileFn_mem_halfOpenSupport hu₀
  have hcdf_θ₀ : F₁.cdfFn θ₀₁ = u₀ := F₁.cdfFn_quantileFn hu₀
  have hσ₁_eq_on : ∀ x ∈ F₁.supportInterval,
      σ₁ x = ENNReal.ofReal (G.invHazardClock (B₁ (F₁.cdfFn x))) ∧
        (σ₁ x).toReal = G.invHazardClock (B₁ (F₁.cdfFn x)) := by
    intro x hx
    have h1 : σ₁ x = ENNReal.ofReal (G.invHazardClock (B₁ (F₁.cdfFn x))) := by
      simp [σ₁, asymPerturbedExtendedStrategy₁, not_lt.mpr hx.1, asymPerturbedPhysicalStrategy₁,
        B₁]
    have hnn : 0 ≤ G.invHazardClock (B₁ (F₁.cdfFn x)) :=
      G.invHazardClock_nonneg (hB₁_nn _ ⟨cdf_nonneg F₁.μ x, cdf_le_one F₁.μ x⟩)
    exact ⟨h1, by rw [h1, ENNReal.toReal_ofReal hnn]⟩
  have hσ₁_min : σ₁ F₁.θMin = 0 := by
    rw [(hσ₁_eq_on F₁.θMin ⟨le_rfl, F₁.θMin_lt_θMax.le⟩).1, F₁.cdfFn_of_le_θMin le_rfl,
      hB₁_zero 0 ⟨le_rfl, hu₀.1⟩, G.invHazardClock_zero, ENNReal.ofReal_zero]
  have hθ₀_of_u0 : u₀ = 0 → θ₀₁ = F₁.θMin := by
    intro hu0
    dsimp [θ₀₁]
    rw [hu0]
    exact F₁.quantileFn_zero
  have hzero_Icc : ∀ x ∈ Icc F₁.θMin θ₀₁, σ₁ x = 0 := by
    intro x hx
    have hx_supp : x ∈ F₁.supportInterval :=
      ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans hθ₀_ho.2.le⟩
    have hcdf_le : F₁.cdfFn x ≤ u₀ := by
      rw [← hcdf_θ₀]
      exact (cdf F₁.μ).mono hx.2
    rw [(hσ₁_eq_on x hx_supp).1, hB₁_zero (F₁.cdfFn x) ⟨cdf_nonneg F₁.μ x, hcdf_le⟩,
      G.invHazardClock_zero, ENNReal.ofReal_zero]
  have hpos_above : ∀ x ∈ F₁.supportInterval, θ₀₁ < x → 0 < σ₁ x := by
    intro x hx hgt
    have hcdf_gt : u₀ < F₁.cdfFn x := by
      rw [← hcdf_θ₀]
      exact F₁.strictMonoOn_cdfFn ⟨hθ₀_ho.1, hθ₀_ho.2.le⟩ hx hgt
    have hB_pos : 0 < B₁ (F₁.cdfFn x) := by
      rw [← hB₁_zero u₀ ⟨hu₀.1, le_rfl⟩]
      exact hB₁_strict ⟨le_rfl, hu₀.2.le⟩ ⟨hcdf_gt.le, cdf_le_one F₁.μ x⟩ hcdf_gt
    have hinv_pos : 0 < G.invHazardClock (B₁ (F₁.cdfFn x)) := by
      rw [← G.invHazardClock_zero]
      exact G.strictMonoOn_invHazardClock self_mem_Ici hB_pos.le hB_pos
    rw [(hσ₁_eq_on x hx).1]
    exact ENNReal.ofReal_pos.mpr hinv_pos
  have hnull_of_u0 : u₀ = 0 → F₁.μ {x | σ₁ x = 0} = 0 := by
    intro hu0
    have hθ0 := hθ₀_of_u0 hu0
    refine measure_mono_null (s := {x | σ₁ x = 0}) (t := F₁.posSupportIntervalᶜ) (fun x hx ↦ ?_)
      F₁.measure_compl_posSupportInterval
    intro hpos_supp
    have hgt : θ₀₁ < x := hθ0 ▸ hpos_supp.1
    exact (hpos_above x ⟨hpos_supp.1.le, hpos_supp.2⟩ hgt).ne' hx
  let τ_real : ℝ → ℝ := fun x ↦ G.invHazardClock (B₁ (F₁.cdfFn x))
  have hτ_cont : ContinuousOn τ_real F₁.supportInterval :=
    G.continuousOn_invHazardClock.comp
      (hB₁_cont.comp F₁.continuous_cdfFn.continuousOn
        fun x _ ↦ ⟨cdf_nonneg F₁.μ x, cdf_le_one F₁.μ x⟩)
      fun x _ ↦ hB₁_nn _ ⟨cdf_nonneg F₁.μ x, cdf_le_one F₁.μ x⟩
  have hcont_toReal : ContinuousOn (fun x ↦ (σ₁ x).toReal) F₁.supportInterval :=
    hτ_cont.congr fun x hx ↦ (hσ₁_eq_on x hx).2
  have hcont_σ₁ : ContinuousOn σ₁ F₁.supportInterval :=
    (ENNReal.continuous_ofReal.comp_continuousOn hτ_cont).congr fun x hx ↦ (hσ₁_eq_on x hx).1
  have hstrict_toReal :
      StrictMonoOn (fun x ↦ (σ₁ x).toReal) {x ∈ F₁.supportInterval | θ₀₁ ≤ x} := by
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only
    rw [(hσ₁_eq_on x₁ hx₁.1).2, (hσ₁_eq_on x₂ hx₂.1).2]
    have hc1 : u₀ ≤ F₁.cdfFn x₁ := hcdf_θ₀ ▸ (cdf F₁.μ).mono hx₁.2
    have hc2 : u₀ ≤ F₁.cdfFn x₂ := hcdf_θ₀ ▸ (cdf F₁.μ).mono hx₂.2
    have hc_lt : F₁.cdfFn x₁ < F₁.cdfFn x₂ := F₁.strictMonoOn_cdfFn hx₁.1 hx₂.1 hlt
    have hB_lt : B₁ (F₁.cdfFn x₁) < B₁ (F₁.cdfFn x₂) :=
      hB₁_strict ⟨hc1, cdf_le_one F₁.μ x₁⟩ ⟨hc2, cdf_le_one F₁.μ x₂⟩ hc_lt
    exact G.strictMonoOn_invHazardClock
      (hB₁_nn _ ⟨cdf_nonneg F₁.μ x₁, cdf_le_one F₁.μ x₁⟩)
      (hB₁_nn _ ⟨cdf_nonneg F₁.μ x₂, cdf_le_one F₁.μ x₂⟩) hB_lt
  have hstrict_σ₁ : StrictMonoOn σ₁ {x ∈ F₁.supportInterval | θ₀₁ ≤ x} := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have htr := hstrict_toReal hx₁ hx₂ hlt
    dsimp only at htr
    rw [(hσ₁_eq_on x₁ hx₁.1).1, (hσ₁_eq_on x₂ hx₂.1).1]
    rw [(hσ₁_eq_on x₁ hx₁.1).2, (hσ₁_eq_on x₂ hx₂.1).2] at htr
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (G.invHazardClock_nonneg (hB₁_nn _ ⟨cdf_nonneg F₁.μ x₁, cdf_le_one F₁.μ x₁⟩))).mpr htr
  have hσ₁_le_aTop : ∀ x ∈ F₁.supportInterval, σ₁ x ≤ aTop := by
    intro x hx
    rw [(hσ₁_eq_on x hx).1]
    refine ENNReal.ofReal_le_ofReal (G.strictMonoOn_invHazardClock.monotoneOn
      (hB₁_nn _ ⟨cdf_nonneg F₁.μ x, cdf_le_one F₁.μ x⟩) hbTop_pos.le ?_)
    rcases le_or_gt (F₁.cdfFn x) u₀ with hle | hgt
    · rw [hB₁_zero _ ⟨cdf_nonneg F₁.μ x, hle⟩]; exact hbTop_pos.le
    · exact hB₁_strict.monotoneOn ⟨hgt.le, cdf_le_one F₁.μ x⟩ ⟨hu₀.2.le, le_rfl⟩
        (cdf_le_one F₁.μ x)
  have htend_σ₁ : Tendsto (fun u ↦ σ₁ (Q₁ u)) (𝓝[<] (1 : ℝ)) (𝓝 aTop) := by
    have ht_b : Tendsto B₁ (𝓝[<] (1 : ℝ)) (𝓝[Ici (0 : ℝ)] bTop) :=
      tendsto_nhdsWithin_iff.mpr ⟨hB₁_tend, by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
        exact hB₁_nn u ⟨hu.1.le, hu.2.le⟩⟩
    have ht_inv := (G.continuousOn_invHazardClock bTop hbTop_pos.le).tendsto.comp ht_b
    have ht_enn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_inv
    refine ht_enn.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    have hq_int := F₁.quantileFn_mem_interiorInterval hu
    rw [(hσ₁_eq_on (Q₁ u) ⟨hq_int.1.le, hq_int.2.le⟩).1,
      F₁.cdfFn_quantileFn ⟨hu.1.le, hu.2⟩]
    rfl
  have hsSup_eq : ∀ S : Set ℝ, F₁.interiorInterval ⊆ S → S ⊆ F₁.supportInterval →
      sSup (σ₁ '' S) = aTop := by
    intro S hsub1 hsub2
    refine sSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ fun r hr ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hσ₁_le_aTop x (hsub2 hx)
    · obtain ⟨u, hu_gt, hu_mem⟩ :=
        ((htend_σ₁.eventually (lt_mem_nhds hr)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
      exact ⟨σ₁ (Q₁ u), ⟨Q₁ u, hsub1 (F₁.quantileFn_mem_interiorInterval hu_mem), rfl⟩, hu_gt⟩
  exact ⟨hσ₁_min, hθ₀_ho, hθ₀_of_u0, hnull_of_u0, hzero_Icc, hpos_above, hcont_σ₁,
    hcont_toReal, hstrict_σ₁, hstrict_toReal,
    hsSup_eq F₁.posSupportInterval (fun _ hx ↦ ⟨hx.1, hx.2.le⟩) (fun _ hx ↦ ⟨hx.1.le, hx.2⟩),
    hsSup_eq F₁.halfOpenSupport (fun _ hx ↦ ⟨hx.1.le, hx.2⟩) (fun _ hx ↦ ⟨hx.1, hx.2.le⟩),
    hsSup_eq F₁.supportInterval (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) Subset.rfl⟩

/-- **Proposition 1** (`\ref{prop:equilibrium}`, Equilibrium and selection; `main.tex`,
Section 3.1, derived in Appendix A and proved in `online.tex`, Online Appendix OA). -/
theorem propEquilibriumAndSelection : propEquilibriumAndSelectionSpec := by
  refine ⟨fun F₁ F₂ G c hc ↦ ?_, fun F G ↦ ?_⟩
  · obtain ⟨h_eq, h_uniq, hlt1, hlt2, _, _, _, _, hmul, _, _, _, hbTop_pos, hbTop_eq,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      asymPerturbedEquilibrium_canonical_props F₁ F₂ G hc
    obtain ⟨hmin1, hθ01_ho, hθ01_u0, hnull1_u0, hzero1, hpos1, hcont1, hcont1_r,
      hstrict1, hstrict1_r, hsup1_pos, hsup1_ho, hsup1_supp⟩ :=
      canonical_type_props_one_side F₁ F₂ G hc
    obtain ⟨hmin2, hθ02_ho, hθ02_v0, hnull2_v0, hzero2, hpos2, hcont2, hcont2_r,
      hstrict2, hstrict2_r, hsup2_pos, hsup2_ho, hsup2_supp⟩ :=
      canonical_type_props_one_side F₂ F₁ G hc
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let σ₁ := asymPerturbedExtendedStrategy₁ G F₁ F₂ c
    let σ₂ := asymPerturbedExtendedStrategy₂ G F₁ F₂ c
    let θ₀₁ := Q₁ (perturbedLowestRank₁ Q₁ Q₂ c)
    let θ₀₂ := Q₂ (perturbedLowestRank₂ Q₁ Q₂ c)
    let bTop := asymPerturbedExposure₁ Q₁ Q₂ c 1
    let aTop := ENNReal.ofReal (G.invHazardClock bTop)
    have haTop_eq2 : ENNReal.ofReal (G.invHazardClock (asymPerturbedExposure₁ Q₂ Q₁ c 1)) =
        aTop := by
      change ENNReal.ofReal (G.invHazardClock (asymPerturbedExposure₂ Q₁ Q₂ c 1)) = aTop
      rw [← hbTop_eq]
    have haTop_pos : 0 < aTop := by
      refine ENNReal.ofReal_pos.mpr ?_
      rw [← G.invHazardClock_zero]
      exact G.strictMonoOn_invHazardClock self_mem_Ici hbTop_pos.le hbTop_pos
    have haTop_lt : aTop < G.tMax :=
      (G.invHazardClock_mem_halfOpenSupport hbTop_pos.le).2
    have hmul_or : perturbedLowestRank₁ Q₁ Q₂ c = 0 ∨ perturbedLowestRank₂ Q₁ Q₂ c = 0 :=
      mul_eq_zero.mp hmul
    have hθ_or : θ₀₁ = F₁.θMin ∨ θ₀₂ = F₂.θMin :=
      hmul_or.imp hθ01_u0 hθ02_v0
    have hnull_or : F₁.μ {x | σ₁ x = 0} = 0 ∨ F₂.μ {y | σ₂ y = 0} = 0 :=
      hmul_or.imp hnull1_u0 hnull2_v0
    refine ⟨σ₁, σ₂, θ₀₁, θ₀₂, aTop, h_eq, hmin1, hmin2, hθ01_ho, hθ02_ho, hθ_or,
      haTop_pos, haTop_lt, fun s₁ s₂ hs ↦ ?_,
      hlt1, hlt2, hzero1, hzero2, hpos1, hpos2, hcont1, hcont2, hcont1_r, hcont2_r,
      hstrict1, hstrict2, hstrict1_r, hstrict2_r, hnull_or,
      hsup1_supp, haTop_eq2 ▸ hsup2_supp, hsup1_ho, haTop_eq2 ▸ hsup2_ho⟩
    obtain ⟨he1, he2⟩ := h_uniq s₁ s₂ hs
    have hupd1_supp : EqOn (Function.update s₁ F₁.θMin 0) σ₁ F₁.supportInterval := by
      intro x hx
      rcases hx.1.eq_or_lt with heq_min | hgt
      · rw [← heq_min, Function.update_self]; exact hmin1.symm
      · rw [Function.update_of_ne hgt.ne']; exact he1 ⟨hgt, hx.2⟩
    have hupd2_supp : EqOn (Function.update s₂ F₂.θMin 0) σ₂ F₂.supportInterval := by
      intro y hy
      rcases hy.1.eq_or_lt with heq_min | hgt
      · rw [← heq_min, Function.update_self]; exact hmin2.symm
      · rw [Function.update_of_ne hgt.ne']; exact he2 ⟨hgt, hy.2⟩
    have hupd_eq : IsAsymPerturbedEquilibrium G F₁ F₂ c
        (Function.update s₁ F₁.θMin 0) (Function.update s₂ F₂.θMin 0) := by
      have hu1_pos : EqOn (Function.update s₁ F₁.θMin 0) σ₁ F₁.posSupportInterval :=
        fun x hx ↦ hupd1_supp ⟨hx.1.le, hx.2⟩
      have hu2_pos : EqOn (Function.update s₂ F₂.θMin 0) σ₂ F₂.posSupportInterval :=
        fun y hy ↦ hupd2_supp ⟨hy.1.le, hy.2⟩
      refine ⟨measurable_update_const hs.1 F₁.θMin 0,
        measurable_update_const hs.2.1 F₂.θMin 0,
        fun θ hθ a ↦ ?_, fun θ hθ a ↦ ?_⟩
      · rw [perturbedInterimPayoff_congr_posSupport G F₂ c θ a hu2_pos, hu1_pos hθ,
          perturbedInterimPayoff_congr_posSupport G F₂ c θ _ hu2_pos]
        exact h_eq.2.2.1 θ hθ a
      · rw [perturbedInterimPayoff_congr_posSupport G F₁ c θ a hu1_pos, hu2_pos hθ,
          perturbedInterimPayoff_congr_posSupport G F₁ c θ _ hu1_pos]
        exact h_eq.2.2.2 θ hθ a
    have hnull_s : F₁.μ {x | s₁ x = 0} = 0 ∨ F₂.μ {y | s₂ y = 0} = 0 := by
      refine hnull_or.imp (fun h0 ↦ ?_) (fun h0 ↦ ?_)
      · refine measure_mono_null (t := {x | σ₁ x = 0} ∪ F₁.posSupportIntervalᶜ)
          (fun x hx ↦ ?_) (measure_union_null h0 F₁.measure_compl_posSupportInterval)
        by_cases hp : x ∈ F₁.posSupportInterval
        · exact Or.inl ((he1 hp).symm.trans hx)
        · exact Or.inr hp
      · refine measure_mono_null (t := {y | σ₂ y = 0} ∪ F₂.posSupportIntervalᶜ)
          (fun y hy ↦ ?_) (measure_union_null h0 F₂.measure_compl_posSupportInterval)
        by_cases hp : y ∈ F₂.posSupportInterval
        · exact Or.inl ((he2 hp).symm.trans hy)
        · exact Or.inr hp
    exact ⟨he1, he2, hupd_eq, hupd1_supp, hupd2_supp,
      perturbedStrategyPeaceProb_congr_posSupport G F₁ F₂ c he1 he2,
      strategyExAnteUtility_congr_posSupport G F₁ F₂ he1 he2,
      strategyExAnteUtility_congr_posSupport G F₂ F₁ he2 he1,
      fun x hx ↦ he1 hx ▸ hlt1 x ⟨hx.1.le, hx.2⟩,
      fun y hy ↦ he2 hy ▸ hlt2 y ⟨hy.1.le, hy.2⟩,
      hnull_s,
      by rw [he1.image_eq]; exact hsup1_pos,
      by rw [he2.image_eq]; exact haTop_eq2 ▸ hsup2_pos⟩
  · obtain ⟨h_sel, h_asym_sel, _, h_zero, h_cont, h_mono, h_surj, h_tend_fin, h_tend_top,
      _, _, h_br⟩ := propSelectedSymmetricEquilibriumFull F G
    exact ⟨fun c hc s₁ s₂ ↦ symmetric_perturbed_iff F G hc s₁ s₂,
      h_sel, h_asym_sel, h_cont, h_mono, h_surj, h_zero, h_tend_fin, h_tend_top, h_br⟩

/-! ## 6. Lemma OA.4 (`lemmaComparableTails`) and Lemma OA.5 (`lemmaLimitMatchingFull`,
`R5` + `O3`) -/

/-- **Lemma OA.4** (`\ref{lem:tail-criterion}`, Comparable upper tails; `online.tex`, Online
Appendix OA). -/
theorem lemmaComparableTails : lemmaComparableTailsSpec :=
  fun F₁ F₂ ↦ ⟨(lemmaLimitMatching F₁ F₂).2.2.2.1, (lemmaLimitMatching F₁ F₂).2.1,
    (lemmaLimitMatching F₁ F₂).2.2.1⟩

private theorem shiftedExposure₁_nonneg_aux (F₁ F₂ : RegularValueDist) (k : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ shiftedExposure₁ F₁.quantileFn F₂.quantileFn k u := by
  unfold shiftedExposure₁
  split_ifs with hle
  · exact le_rfl
  · have hu_gt : shiftedLowestRank₁ F₁.quantileFn F₂.quantileFn k < u := not_le.mp hle
    rw [intervalIntegral.integral_of_le hu_gt.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hs_lt1 : s < 1 := hs.2.trans hu.2
    let S := {v ∈ Ioo (0 : ℝ) 1 |
      matchingIndex F₁.quantileFn s + k ≤ matchingIndex F₂.quantileFn v}
    have hq_nn : 0 ≤ F₂.quantileFn (sInf S) := by
      change 0 ≤ quantile F₂.μ (sInf S)
      by_cases h0 : sInf S ≤ 0
      · rw [quantile, if_pos h0, F₂.support_eq]
        exact F₂.θMin_nonneg.trans
          (le_csInf ⟨F₂.θMin, le_rfl, F₂.θMin_lt_θMax.le⟩ fun x hx ↦ hx.1)
      · have hpos : 0 < sInf S := not_le.mp h0
        have hlt1 : sInf S < 1 := by
          by_cases hne : S.Nonempty
          · obtain ⟨v, hvS⟩ := hne
            rcases (csInf_le ⟨0, fun z hz ↦ hz.1.1.le⟩ hvS).lt_or_eq with hlt | heq
            · exact hlt.trans hvS.1.2
            · exact heq ▸ hvS.1.2
          · simp [Set.not_nonempty_iff_eq_empty.mp hne] at hpos
        exact F₂.θMin_nonneg.trans
          (quantile_ge_of_support_Ici F₂.measure_compl_Ici_θMin ⟨hpos, hlt1⟩)
    exact div_nonneg hq_nn (sub_pos.mpr hs_lt1).le

/-- **Lemma OA.5** (`\ref{limit-matching}`, Selected rank matching and wild-type limits,
`online.tex`, Online Appendix OA) including sequential physical-strategy convergence and the
$C_{c_n} \to -\infty$ mirror case. -/
theorem lemmaLimitMatchingFull : lemmaLimitMatchingSpec := by
  intro F₁ F₂
  obtain ⟨hseq_k, heq_top, hdens_top, hiff_tail, hconv_κ, hseq_top, hgt_top, hlt_bot⟩ :=
    lemmaLimitMatching F₁ F₂
  refine ⟨fun c_seq k hc_mem hc_lim hC_lim ↦ ?_, heq_top, hdens_top, hiff_tail, hconv_κ,
    fun c_seq G hc_mem hc_lim hC_top ↦ ?_,
    fun c_seq G hc_mem hc_lim hC_bot ↦ ?_, hgt_top, hlt_bot⟩
  · obtain ⟨hadm, hG_core⟩ := hseq_k c_seq k hc_mem hc_lim hC_lim
    refine ⟨hadm, fun G ↦ ?_⟩
    obtain ⟨hu₀, hv₀, hmul, hbr₁, hbr₂, hconv_core⟩ := hG_core G
    refine ⟨hu₀, hv₀, hmul, hbr₁, hbr₂, fun s₁ s₂ hs ↦ ?_⟩
    obtain ⟨hv_conv, hb₁_conv, hb₂_conv, hq_conv⟩ := hconv_core s₁ s₂ hs
    have hs₁_conv : ∀ x ∈ F₁.interiorInterval,
        Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 (shiftedExtendedStrategy₁ G F₁ F₂ k x)) := by
      intro x hx
      obtain ⟨hu, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
      have hb_nn := shiftedExposure₁_nonneg_aux F₁ F₂ k hu
      have ht := tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hc_mem hs hx hb_nn
        (hb₁_conv (F₁.cdfFn x) hu)
      have hval : shiftedExtendedStrategy₁ G F₁ F₂ k x =
          ENNReal.ofReal (G.invHazardClock
            (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x))) := by
        simp [shiftedExtendedStrategy₁, toExtendedStrategy, not_lt_of_gt hx.1, hx.2,
          shiftedPhysicalStrategy₁]
      rwa [hval]
    have hs₂_conv : ∀ y ∈ F₂.interiorInterval,
        Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 (shiftedExtendedStrategy₂ G F₁ F₂ k y)) := by
      intro y hy
      obtain ⟨hw, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
      have hb_nn : 0 ≤ shiftedExposure₂ F₁.quantileFn F₂.quantileFn k (F₂.cdfFn y) :=
        shiftedExposure₁_nonneg_aux F₂ F₁ (-k) hw
      have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
        fun c hc ↦ isAsymPerturbedEquilibrium_symm_iff.mp (hs c hc)
      have ht := tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hc_mem hswap hy hb_nn
        (hb₂_conv (F₂.cdfFn y) hw)
      have hval : shiftedExtendedStrategy₂ G F₁ F₂ k y =
          ENNReal.ofReal (G.invHazardClock
            (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k (F₂.cdfFn y))) := by
        simp [shiftedExtendedStrategy₂, toExtendedStrategy, not_lt_of_gt hy.1, hy.2,
          shiftedPhysicalStrategy₂, shiftedPhysicalStrategy₁, shiftedExposure₂]
      rwa [hval]
    exact ⟨hv_conv, hb₁_conv, hb₂_conv, hs₁_conv, hs₂_conv, hq_conv⟩
  · obtain ⟨hbr₁, hbr₂, hconv_core⟩ := hseq_top c_seq G hc_mem hc_lim hC_top
    refine ⟨hbr₁, hbr₂, fun s₁ s₂ hs ↦ ?_⟩
    obtain ⟨hb₂_0, hb₁_lim, hq_1⟩ := hconv_core s₁ s₂ hs
    have hs₁_lim : ∀ x ∈ F₁.interiorInterval,
        Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 (instantExitExtendedStrategy₁ G F₁ F₂ x)) ∧
          (F₂.θMax = ⊤ → Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 G.tMax)) := by
      intro x hx
      obtain ⟨hu, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
      have hu_lim := hb₁_lim (F₁.cdfFn x) hu
      have ht_top : F₂.θMax = ⊤ → Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 G.tMax) :=
        fun hθ₂ ↦ tendsto_perturbed_strategy_of_hazardClock_atTop G F₁ F₂ hc_mem hs hx
          (hu_lim.2 hθ₂)
      refine ⟨?_, ht_top⟩
      by_cases hθ₂ : F₂.θMax = ⊤
      · have hval : instantExitExtendedStrategy₁ G F₁ F₂ x = G.tMax := by
          simp [instantExitExtendedStrategy₁, not_le_of_gt hx.1, hx.2, hθ₂]
        rw [hval]; exact ht_top hθ₂
      · have hθ₂_lt : F₂.θMax < ⊤ := lt_top_iff_ne_top.mpr hθ₂
        let b := F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x))
        have hb_nn : 0 ≤ b := by
          have h1u : 0 < 1 - F₁.cdfFn x := sub_pos.mpr hu.2
          have hgt1 : 1 ≤ 1 / (1 - F₁.cdfFn x) := (le_div_iff₀ h1u).mpr (by linarith [hu.1])
          exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hgt1)
        have hval : instantExitExtendedStrategy₁ G F₁ F₂ x =
            ENNReal.ofReal (G.invHazardClock b) := by
          simp [instantExitExtendedStrategy₁, not_le_of_gt hx.1, hx.2, hθ₂, b]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hc_mem hs hx hb_nn
          (hu_lim.1 hθ₂_lt)
    have hs₂_lim : ∀ y ∈ F₂.interiorInterval,
        Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 0) := by
      intro y hy
      obtain ⟨hw, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
      have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
        fun c hc ↦ isAsymPerturbedEquilibrium_symm_iff.mp (hs c hc)
      have h0 := tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hc_mem hswap hy le_rfl
        (hb₂_0 (F₂.cdfFn y) hw)
      simpa [G.invHazardClock_zero] using h0
    exact ⟨hb₂_0, hb₁_lim, hs₁_lim, hs₂_lim, hq_1⟩
  · have htop_swap :
        Tendsto (fun n ↦ perturbedMatchingShift F₂.quantileFn F₁.quantileFn (c_seq n))
          atTop atTop :=
      (tendsto_perturbedMatchingShift_atBot_iff F₁.quantileFn F₂.quantileFn c_seq).mp hC_bot
    obtain ⟨hbr₂_sw, hbr₁_sw, hconv_sw⟩ :=
      (lemmaLimitMatching F₂ F₁).2.2.2.2.2.1 c_seq G hc_mem hc_lim htop_swap
    refine ⟨hbr₁_sw, hbr₂_sw, fun s₁ s₂ hs ↦ ?_⟩
    have hswap : ∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₂ F₁ c (s₂ c) (s₁ c) :=
      fun c hc ↦ isAsymPerturbedEquilibrium_symm_iff.mp (hs c hc)
    obtain ⟨hb₁_0, hb₂_lim, hq_sw⟩ := hconv_sw s₂ s₁ hswap
    have hs₁_lim : ∀ x ∈ F₁.interiorInterval,
        Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 0) := by
      intro x hx
      obtain ⟨hu, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₁ hx
      have h0 := tendsto_perturbed_strategy_of_hazardClock_nhds G F₁ F₂ hc_mem hs hx le_rfl
        (hb₁_0 (F₁.cdfFn x) hu)
      simpa [G.invHazardClock_zero] using h0
    have hs₂_lim : ∀ y ∈ F₂.interiorInterval,
        Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 (instantExitExtendedStrategy₁ G F₂ F₁ y)) ∧
          (F₁.θMax = ⊤ → Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 G.tMax)) := by
      intro y hy
      obtain ⟨hw, _⟩ := cdfFn_mem_Ioo_and_quantileFn_eq F₂ hy
      have hw_lim := hb₂_lim (F₂.cdfFn y) hw
      have ht_top : F₁.θMax = ⊤ → Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 G.tMax) :=
        fun hθ₁ ↦ tendsto_perturbed_strategy_of_hazardClock_atTop G F₂ F₁ hc_mem hswap hy
          (hw_lim.2 hθ₁)
      refine ⟨?_, ht_top⟩
      by_cases hθ₁ : F₁.θMax = ⊤
      · have hval : instantExitExtendedStrategy₁ G F₂ F₁ y = G.tMax := by
          simp [instantExitExtendedStrategy₁, not_le_of_gt hy.1, hy.2, hθ₁]
        rw [hval]; exact ht_top hθ₁
      · have hθ₁_lt : F₁.θMax < ⊤ := lt_top_iff_ne_top.mpr hθ₁
        let b := F₁.θMax.toReal * Real.log (1 / (1 - F₂.cdfFn y))
        have hb_nn : 0 ≤ b := by
          have h1w : 0 < 1 - F₂.cdfFn y := sub_pos.mpr hw.2
          have hgt1 : 1 ≤ 1 / (1 - F₂.cdfFn y) := (le_div_iff₀ h1w).mpr (by linarith [hw.1])
          exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hgt1)
        have hval : instantExitExtendedStrategy₁ G F₂ F₁ y =
            ENNReal.ofReal (G.invHazardClock b) := by
          simp [instantExitExtendedStrategy₁, not_le_of_gt hy.1, hy.2, hθ₁, b]
        rw [hval]
        exact tendsto_perturbed_strategy_of_hazardClock_nhds G F₂ F₁ hc_mem hswap hy hb_nn
          (hw_lim.1 hθ₁_lt)
    have hq_1 : Tendsto
        (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n) (s₁ (c_seq n)) (s₂ (c_seq n)))
        atTop (𝓝 1) :=
      hq_sw.congr' (Eventually.of_forall fun n ↦ by
        have heq_n := hs (c_seq n) (hc_mem n)
        exact perturbedStrategyPeaceProb_symm G F₁.μ F₂.μ (c_seq n) heq_n.1 heq_n.2.1)
    exact ⟨hb₁_0, hb₂_lim, hs₁_lim, hs₂_lim, hq_1⟩

/-! ## 7. Remaining v2-7 Direct Wrappers and Named Witnesses (`R3`, `R4`, `R6`, `R7`) -/

/-- **Theorem 1** (`\ref{thm:info}`, Better information promotes peace and welfare; `main.tex`,
Section 2.3, proved in Appendix B). -/
theorem thmInformationPeaceAndWelfare : thmInformationPeaceAndWelfareSpec :=
  fun F₀ F₁ G hmps ↦
    ⟨(thmInformationPeace F₀ F₁ G hmps).1, (thmInformationWelfare F₀ F₁ G hmps).1,
      fun hne ↦
        have hnt := (isNontrivialComparison_iff_ne F₀.μ F₁.μ).mpr hne
        ⟨(thmInformationPeace F₀ F₁ G hmps).2 hnt, (thmInformationWelfare F₀ F₁ G hmps).2 hnt⟩⟩

/-- **Theorem 2** (`\ref{thm:global-peace}`, Unequal improvements from a common baseline;
`main.tex`, Section 2.3, proved in Appendix C). -/
theorem thmGlobalPeace_v27 : thmGlobalPeaceSpec := by
  intro F₀ F₁ F₂ G hshape hmps₁ hmps₂
  obtain ⟨hex_pert, hfam⟩ :=
    thmGlobalPeace_core_of_limitMatching lemmaLimitMatching F₀ F₁ F₂ G hshape hmps₁ hmps₂
  have hne_iff : (F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
      (IsNontrivialComparison F₀.μ F₁.μ ∨ IsNontrivialComparison F₀.μ F₂.μ) :=
    Or.imp (isNontrivialComparison_iff_ne F₀.μ F₁.μ).mpr
      (isNontrivialComparison_iff_ne F₀.μ F₂.μ).mpr
  refine ⟨hex_pert, fun σ₁ σ₂ hσ ↦ ?_⟩
  obtain ⟨hle_r, hle_e, hlt_lim, hsel⟩ := hfam σ₁ σ₂ hσ
  exact ⟨hle_r, hle_e, fun hne ↦ hlt_lim (hne_iff hne),
    fun p₁ p₂ hp ↦ ⟨(hsel p₁ p₂ hp).1, (hsel p₁ p₂ hp).2.1,
      fun hne ↦ (hsel p₁ p₂ hp).2.2 (hne_iff hne)⟩⟩

/-- **Theorem 3** (`\ref{onesided}`, Local improvements and reversals; `main.tex`, Section 2.3,
proved in Appendix D). -/
theorem thmLocalOnesidedAndReversal_v27 : thmLocalOnesidedAndReversalSpec := by
  refine ⟨fun F δ hδ ⟨η₁, hη₁_pos, hη₁⟩ ↦ ?_, ?_⟩
  · refine thmLocalOnesidedPartOne F δ hδ ⟨η₁, hη₁_pos, fun η hη ↦ ?_⟩
    obtain ⟨hprob, hmps, hne⟩ := hη₁ η hη
    have := hprob
    exact ⟨hprob, hmps, (isNontrivialComparison_iff_ne F.μ _).mpr hne.symm⟩
  · obtain ⟨μ_prior, F₂, F₁_start, κ₂, κ_start, F₁_imp, κ_imp, hBar,
      hp, hsupp, hint, hhBar, hne_st, hind₂, hind_st, htail_st, hf_lip, hcdf_unif, hfam⟩ :=
      thmLocalOnesidedPartTwo
    refine ⟨μ_prior, F₂, F₁_start, κ₂, κ_start, F₁_imp, κ_imp, hBar,
      hp, hsupp, hint, hhBar, hne_st, hind₂, hind_st, htail_st, hf_lip, hcdf_unif,
      fun h hh ↦ ?_⟩
    obtain ⟨hmin, hind_h, hbw, hmps, hnt, htail_h, hG⟩ := hfam h hh
    exact ⟨hmin, hind_h, hbw, hmps,
      ((isNontrivialComparison_iff_ne F₁_start.μ (F₁_imp h).μ).mp hnt).symm,
      hnt, htail_h, hG⟩

/-- **Proposition 3(i)** (`\ref{FOD}`, Higher stakes lower peace; `main.tex`, Section 4.2, proved in
Appendix E). -/
theorem propHigherStakesLowerPeace_v27 : propHigherStakesLowerPeaceSpec :=
  fun F₀ F₁ G hfosd ↦
    ⟨(propHigherStakesLowerPeace F₀ F₁ G hfosd).1,
      fun hne ↦ (propHigherStakesLowerPeace F₀ F₁ G hfosd).2
        ((isNontrivialComparison_iff_ne F₀.μ F₁.μ).mpr hne)⟩

/-- **Proposition 3(ii)** (`\ref{FOD}`, alias `\ref{fod-welfare}`, Higher stakes — named
distributions on $[0, 1]$; `main.tex`, Section 4.2, proved in Appendix E). -/
theorem propHigherStakesExample : propHigherStakesExampleSpec := by
  obtain ⟨hfosd, hnt, hG⟩ := propHigherStakesExample_core
  exact ⟨hfosd, (isNontrivialComparison_iff_ne uniformZeroOne.μ quadraticZeroOne.μ).mp hnt,
    hnt, hG⟩

/-- **Proposition 3** (`\ref{FOD}`, alias `\ref{fod-welfare}`, Higher stakes; `main.tex`,
Section 4.2, proved in Appendix E). -/
theorem propHigherStakes : propHigherStakesSpec :=
  ⟨propHigherStakesLowerPeace_v27, propHigherStakesExample⟩

/-- **Proposition 3(ii) (existential consequence)** (`\ref{FOD}`, alias `\ref{fod-welfare}`). -/
theorem propHigherStakesCanLowerWelfare_v27 : propHigherStakesCanLowerWelfareSpec :=
  ⟨uniformZeroOne, quadraticZeroOne, propHigherStakesExample.1, propHigherStakesExample.2.1,
    propHigherStakesExample.2.2.1, fun G ↦ (propHigherStakesExample.2.2.2 G).symm⟩

/-- **Corollary 1** (`\ref{cor:noinfo}`, Any information beats none — equal means; `main.tex`,
Section 4.3, proved in Appendix C). -/
theorem corAnyInfoBeatsNoneEqualMeans : corAnyInfoBeatsNoneEqualMeansSpec := by
  intro F₁ F₂ G hmean
  obtain ⟨hex_pert, hfam⟩ := corAnyInfoBeatsNone_of_limitMatching lemmaLimitMatching F₁ F₂ G
  refine ⟨hex_pert, fun σ₁ σ₂ hσ ↦ ?_⟩
  obtain ⟨hlt_r, hlt_e⟩ := hfam σ₁ σ₂ hσ
  have hmean_nn : 0 ≤ F₁.mean := integral_nonneg_of_ae (by
    filter_upwards [ae_iff.mpr F₁.measure_compl_Ici_zero] with x hx using hx)
  have hsqrt : Real.sqrt (F₁.mean * F₂.mean) = F₁.mean := by
    rw [← hmean, Real.sqrt_mul_self hmean_nn]
  rw [hsqrt] at hlt_r hlt_e
  exact ⟨hlt_r, hlt_e⟩

/-- **Remark OA.8** (`\ref{rem:finite-c}`, Rare wild types; `online.tex`, Online Appendix OA). -/
theorem remRareWildTypes_of_globalPeace
    (hThm2 : thmGlobalPeaceSpec) :
    remRareWildTypesSpec := by
  intro F₀ F₁ F₂ G hshape hmps₁ hmps₂ hne σ₁ σ₂ σ₀₁ σ₀₂ hσ hσ₀ q_c q₀_c
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hq₀_lim : Tendsto q₀_c (𝓝[<] (1 : ℝ)) (𝓝 (peaceProb G F₀)) :=
    symmetricPeaceIsLimit F₀ G σ₀₁ σ₀₂ hσ₀
  have hlt_ereal : (peaceProb G F₀ : EReal) <
      Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ)) :=
    (((hThm2 F₀ F₁ F₂ G hshape hmps₁ hmps₂).2 σ₁ σ₂ hσ).2.2.1 hne).2
  have hex_mid : ∃ m : ℝ, peaceProb G F₀ < m ∧
      (m : EReal) < Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ)) := by
    generalize hL : Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ)) = L at hlt_ereal ⊢
    induction L using EReal.rec with
    | bot => exact (not_lt_bot hlt_ereal).elim
    | coe r =>
      have hr : peaceProb G F₀ < r := EReal.coe_lt_coe_iff.mp hlt_ereal
      exact ⟨(peaceProb G F₀ + r) / 2, by linarith,
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨peaceProb G F₀ + 1, lt_add_one _, EReal.coe_lt_top _⟩
  obtain ⟨m, hm_gt, hm_lt⟩ := hex_mid
  have hev_qc : ∀ᶠ c in 𝓝[<] (1 : ℝ), m < q_c c := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hm_lt] with c hc
    exact EReal.coe_lt_coe_iff.mp hc
  have hev_q0 : ∀ᶠ c in 𝓝[<] (1 : ℝ), q₀_c c < m :=
    hq₀_lim.eventually (gt_mem_nhds hm_gt)
  obtain ⟨l, hl_lt1, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev_q0.and hev_qc)
  let c₀ := max (1 / 2 : ℝ) l
  have hc₀_mem : c₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hl_lt1⟩
  refine ⟨hq₀_lim, c₀, hc₀_mem, fun c hc ↦ ?_⟩
  have hc_sub := hsub ⟨(le_max_right _ _).trans_lt hc.1, hc.2⟩
  exact hc_sub.1.trans hc_sub.2

/-- **Lemma OD.2** (`\ref{onesided-half}`, First-order comparison of one-sided and two-sided
effects; `online.tex`, Online Appendix OD). -/
theorem lemmaOnesidedHalfComparison_v27 : lemmaOnesidedHalfComparisonSpec := by
  intro F δ hδ ⟨η₁, hη₁_pos, hη₁⟩
  refine lemmaOnesidedHalfComparison_core F δ hδ ⟨η₁, hη₁_pos, fun η hη ↦ ?_⟩
  obtain ⟨hprob, hmps, hne⟩ := hη₁ η hη
  have := hprob
  exact ⟨hprob, hmps, (isNontrivialComparison_iff_ne F.μ _).mpr hne.symm⟩

private theorem isUniformDist_uniformTwoThree : IsUniformDist uniformTwoThree 2 3 :=
  ⟨by norm_num, by norm_num, rfl, rfl, 1, zero_lt_one, fun _ _ ↦ rfl⟩

/-- **Remark OD.3 (named example)** (`\ref{rem:onesided-reverse}`, Uniform distribution on $[2, 3]$
with polynomial direction; `online.tex`, Online Appendix OD). -/
theorem remOnesidedReverseExample : remOnesidedReverseExampleSpec := by
  obtain ⟨hmin_pos, hdir, hmps_pos, η₀, hη₀_pos, hneg_peace⟩ :=
    remOnesidedReverse_uniform23 uniformTwoThree isUniformDist_uniformTwoThree
  have hdir' : IsLocalOnesidedDirection uniformTwoThree onesidedReverseDirection := hdir
  have ⟨η₁, hη₁_pos, hη₁⟩ := hmps_pos
  have hmps_pos_v27 : ∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
      let μ_η := perturbedDensityMeasure uniformTwoThree onesidedReverseDirection η
      IsProbabilityMeasure μ_η ∧
        IsMeanPreservingSpread uniformTwoThree.μ μ_η ∧
        μ_η ≠ uniformTwoThree.μ ∧
        IsNontrivialComparison uniformTwoThree.μ μ_η := by
    refine ⟨η₁, hη₁_pos, fun η hη ↦ ?_⟩
    obtain ⟨hprob, hmps, hnt⟩ := hη₁ η hη
    have := hprob
    exact ⟨hprob, hmps, ((isNontrivialComparison_iff_ne uniformTwoThree.μ _).mp hnt).symm, hnt⟩
  obtain ⟨_, ηBar, hηBar_pos, _, hneg_mps, _⟩ :=
    remOnesidedReverse_part1_core uniformTwoThree onesidedReverseDirection hdir' hmps_pos
  let η₂ := min η₀ ηBar
  refine ⟨hmin_pos, isUniformDist_uniformTwoThree, hdir', hmps_pos_v27,
    η₂, lt_min hη₀_pos hηBar_pos, fun η hη ↦ ?_⟩
  have hη_0 : η ∈ Ioo (-η₀) 0 :=
    ⟨by linarith [hη.1, min_le_left η₀ ηBar], hη.2⟩
  have hη_b : η ∈ Ioo (-ηBar) 0 :=
    ⟨by linarith [hη.1, min_le_right η₀ ηBar], hη.2⟩
  obtain ⟨hprob, hmps_c, hnt_c⟩ := hneg_mps η hη_b
  have := hprob
  have hne_c : perturbedDensityMeasure uniformTwoThree onesidedReverseDirection η ≠
      uniformTwoThree.μ :=
    (isNontrivialComparison_iff_ne _ uniformTwoThree.μ).mp hnt_c
  obtain ⟨hex_Fη, hG_peace⟩ := hneg_peace η hη_0
  exact ⟨hprob, hmps_c, hne_c, hnt_c, hex_Fη, hG_peace⟩

/-- **Remark OD.3** (`\ref{rem:onesided-reverse}`, Less information near symmetry — general
characterization; `online.tex`, Online Appendix OD). -/
theorem remOnesidedReverse_v27 : remOnesidedReverseSpec := by
  refine ⟨fun F δ hδ ⟨η₁, hη₁_pos, hη₁⟩ ↦ ?_, ?_⟩
  · have hmps_nt : ∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          IsNontrivialComparison F.μ μ_η := by
      refine ⟨η₁, hη₁_pos, fun η hη ↦ ?_⟩
      obtain ⟨hprob, hmps, hne⟩ := hη₁ η hη
      have := hprob
      exact ⟨hprob, hmps, (isNontrivialComparison_iff_ne F.μ _).mpr hne.symm⟩
    obtain ⟨hint, ηBar, hηBar_pos, hrep, hneg_mps, hG_all⟩ :=
      remOnesidedReverse_part1_core F δ hδ hmps_nt
    refine ⟨hint, ηBar, hηBar_pos, hrep, fun η hη ↦ ?_, hG_all⟩
    obtain ⟨hprob, hmps_c, hnt_c⟩ := hneg_mps η hη
    have := hprob
    exact ⟨hprob, hmps_c, (isNontrivialComparison_iff_ne _ F.μ).mp hnt_c, hnt_c⟩
  · obtain ⟨hmin_pos, _, hdir, hmps_pos, η₀, hη₀_pos, hneg⟩ := remOnesidedReverseExample
    refine ⟨uniformTwoThree, onesidedReverseDirection, hmin_pos, hdir, hmps_pos, η₀, hη₀_pos,
      fun η hη ↦ ?_⟩
    obtain ⟨_, _, _, _, ⟨F_η, hμ, _, _, htail⟩, hG⟩ := hneg η hη
    exact ⟨⟨F_η, hμ, htail⟩, fun F_η' G hμ' ↦ ⟨(hG F_η' G hμ').2.1, (hG F_η' G hμ').2.2.2⟩⟩

end

end Escalation
