/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.PaperInterface
import Escalation.Proofs.AsymLimitMatching
import Escalation.Proofs.AsymPeaceFormula
import Escalation.Proofs.AsymPerturbedUniqueness
import Escalation.Proofs.AsymWelfare
import Escalation.Proofs.GlobalPeace
import Escalation.Proofs.LocalOnesided
import Escalation.Proofs.NonVacuity
import Escalation.Proofs.OnesidedReversal
import Escalation.Proofs.PaperBridges
import Escalation.Proofs.Stakes
import Escalation.Proofs.SufficientConditions
import Escalation.Proofs.SymmetricEquilibrium
import Escalation.Proofs.SymmetricPeace
import Escalation.Proofs.SymmetricWelfare

/-!
# Certified Proof Interface — December 5, 2026 Manuscript & Online Appendix

Connects every specification in `Escalation.PaperInterface` to its verified proof. The references
below follow the numbering in `main.tex` and `online.tex`.
* **Section 2.2 definitional bridges:** `certified_symmetricPeaceIsLimit`,
  `certified_nontrivialComparisonIffNe`.
* **Section 2.3 main theorems:** `certified_thmInformationPeaceAndWelfare` (Theorem 1),
  `certified_thmGlobalPeace` (Theorem 2), `certified_thmLocalOnesidedAndReversal` (Theorem 3).
* **Section 3.1 equilibrium & selection:** `certified_propEquilibriumAndSelection` (Proposition 1),
  `certified_obsTechnologyNeutrality` (Observation 1).
* **Section 4 implications & examples:** `certified_propAsymWelfareCanFall` (Proposition 2),
  `certified_propHigherStakesLowerPeace` / `certified_propHigherStakesExample` /
  `certified_propHigherStakes` / `certified_propHigherStakesCanLowerWelfare` (Proposition 3),
  `certified_corAnyInfoBeatsNoneEqualMeans` (Corollary 1).
* **Appendix B:** `certified_lemmaIntegratedQuantileComparison` (Lemma 1).
* **Online Appendix OA:** `certified_propPerturbedEquilibriumUniqueness` (Lemma OA.2),
  `certified_propSelectedSymmetricEquilibrium` (Lemma OA.3), `certified_lemmaComparableTails`
  (Lemma OA.4), `certified_lemmaLimitMatching` (Lemma OA.5), `certified_lemmaDisasterFormula`
  (Lemma OA.6), `certified_propUpperTailSelection` (Proposition OA.7) and
  `certified_remRareWildTypes` (Remark OA.8).
* **Online Appendices OC, OD and OE:**
  `certified_propSufficientShapeConditions` (Proposition OC.1),
  `certified_propPlannedExposureOrdering` (Inequality `(OD.1)`),
  `certified_corAsymExposureOrdering` (Proposition OD.1),
  `certified_lemmaOnesidedHalfComparison` (Lemma OD.2),
  `certified_remOnesidedReverse` & `certified_remOnesidedReverseExample` (Remark OD.3),
  `certified_corPeaceBounds` (Proposition OE.1), `certified_corAnyInfoBeatsNone` (Proposition OE.2).
-/

namespace Escalation

/-! ## Section 2.2: Definitional Bridges (`main.tex`, `\ref{sec:outcomes}`) -/

/-- Certified Section 2.2 limit-peace bridge (`q_G[F]` equals the `c ↑ 1` wild-type limit). -/
theorem certified_symmetricPeaceIsLimit : symmetricPeaceIsLimitSpec :=
  symmetricPeaceIsLimit

/-- Certified nontriviality equivalence (`μ₀ ≠ μ₁ ↔ IsNontrivialComparison μ₀ μ₁`). -/
theorem certified_nontrivialComparisonIffNe : nontrivialComparisonIffNeSpec :=
  nontrivialComparisonIffNe

/-! ## Section 2.3: Main Results (`main.tex`, `\ref{sec:results}`) -/

/-- Certified Theorem 1 (`\ref{thm:info}`, aliases `\ref{mps}`, `\ref{welfare}`). -/
theorem certified_thmInformationPeaceAndWelfare : thmInformationPeaceAndWelfareSpec :=
  thmInformationPeaceAndWelfare

/-- Certified Theorem 2 (`\ref{thm:global-peace}`). -/
theorem certified_thmGlobalPeace : thmGlobalPeaceSpec :=
  thmGlobalPeace_v27

/-- Certified Theorem 3 (`\ref{onesided}`). -/
theorem certified_thmLocalOnesidedAndReversal : thmLocalOnesidedAndReversalSpec :=
  thmLocalOnesidedAndReversal_v27

/-! ## Section 3.1: Equilibrium and Selection (`main.tex`, `\ref{sec:equilibrium}`) -/

/-- Certified Proposition 1 (`\ref{prop:equilibrium}`). -/
theorem certified_propEquilibriumAndSelection : propEquilibriumAndSelectionSpec :=
  propEquilibriumAndSelection

/-- Certified Observation 1 (`\ref{indie}`). -/
theorem certified_obsTechnologyNeutrality : obsTechnologyNeutralitySpec :=
  obsTechnologyNeutrality

/-! ## Section 4: Further Implications and Examples (`main.tex`, `\ref{sec:implications}`) -/

/-- Certified Proposition 2 (`\ref{prop:asym-welfare}`). -/
theorem certified_propAsymWelfareCanFall : propAsymWelfareCanFallSpec :=
  propAsymWelfareCanFall_of_tailClassification propSufficientShapeConditions
    (propUpperTailSelection_of_limitMatching lemmaLimitMatching) certified_thmGlobalPeace

/-- Certified Proposition 3(i) (`\ref{FOD}`). -/
theorem certified_propHigherStakesLowerPeace : propHigherStakesLowerPeaceSpec :=
  propHigherStakesLowerPeace_v27

/-- Certified Proposition 3(ii) (`\ref{FOD}`, alias `\ref{fod-welfare}`; named example). -/
theorem certified_propHigherStakesExample : propHigherStakesExampleSpec :=
  propHigherStakesExample

/-- Certified Proposition 3 (`\ref{FOD}`, alias `\ref{fod-welfare}`; combined). -/
theorem certified_propHigherStakes : propHigherStakesSpec :=
  propHigherStakes

/-- Certified Proposition 3(ii) (`\ref{FOD}`, alias `\ref{fod-welfare}`; existential corollary). -/
theorem certified_propHigherStakesCanLowerWelfare : propHigherStakesCanLowerWelfareSpec :=
  propHigherStakesCanLowerWelfare_v27

/-- Certified Corollary 1 (`\ref{cor:noinfo}`; equal means). -/
theorem certified_corAnyInfoBeatsNoneEqualMeans : corAnyInfoBeatsNoneEqualMeansSpec :=
  corAnyInfoBeatsNoneEqualMeans

/-! ## Online Appendix OA: Equilibrium results used in Appendix A (`online.tex`, `\ref{app:oa}`) -/

/-- Certified Lemma OA.2 (`\ref{wild-type-uniqueness}`). -/
theorem certified_propPerturbedEquilibriumUniqueness : propPerturbedEquilibriumUniquenessSpec :=
  lemmaWildTypeUniqueness

/-- Certified Lemma OA.3 (`\ref{FOC}`). -/
theorem certified_propSelectedSymmetricEquilibrium : propSelectedSymmetricEquilibriumSpec :=
  propSelectedSymmetricEquilibriumFull

/-- Certified Lemma OA.5 (`\ref{limit-matching}`). -/
theorem certified_lemmaLimitMatching : lemmaLimitMatchingSpec :=
  lemmaLimitMatchingFull

/-- Certified Lemma OA.6 (`\ref{disaster-formula}`). -/
theorem certified_lemmaDisasterFormula : lemmaDisasterFormulaSpec :=
  lemmaDisasterFormula

/-! ## Appendix B: Comparison Lemma and Symmetric Proofs (`main.tex`, `\ref{app:symmetric}`) -/

/-- Certified Lemma 1 (`\ref{lem:integrated-quantile}`). -/
theorem certified_lemmaIntegratedQuantileComparison : lemmaIntegratedQuantileComparisonSpec :=
  lemmaIntegratedQuantileComparison

/-! ## Online Appendix OA: Upper tails and selection (`online.tex`, `\ref{app:oa}`) -/

/-- Certified Lemma OA.4 (`\ref{lem:tail-criterion}`). -/
theorem certified_lemmaComparableTails : lemmaComparableTailsSpec :=
  lemmaComparableTails

/-- Certified Proposition OA.7 (`\ref{prop:selection}`, alias `\ref{cor:tail-classification}`). -/
theorem certified_propUpperTailSelection : propUpperTailSelectionSpec :=
  propUpperTailSelection_of_limitMatching lemmaLimitMatching

/-- Certified Remark OA.8 (`\ref{rem:finite-c}`). -/
theorem certified_remRareWildTypes : remRareWildTypesSpec :=
  remRareWildTypes_of_globalPeace certified_thmGlobalPeace

/-! ## Online Appendix OC: Baseline Shape Condition (`online.tex`, `\ref{app:baseline}`) -/

/-- Certified Proposition OC.1 (`\ref{prop:sufficient}`). -/
theorem certified_propSufficientShapeConditions : propSufficientShapeConditionsSpec :=
  propSufficientShapeConditions

/-! ## Online Appendix OD: Exposure Comparisons (`online.tex`, `\ref{app:exposure}`) -/

/-- Certified Inequality `(OD.1)` (`\eqref{mps-dcx}`). -/
theorem certified_propPlannedExposureOrdering : propPlannedExposureOrderingSpec :=
  propPlannedExposureOrdering_v27

/-- Certified Proposition OD.1 (`\ref{cor:asym-exposure}`). -/
theorem certified_corAsymExposureOrdering : corAsymExposureOrderingSpec :=
  corAsymExposureOrdering_v27

/-- Certified Lemma OD.2 (`\ref{onesided-half}`). -/
theorem certified_lemmaOnesidedHalfComparison : lemmaOnesidedHalfComparisonSpec :=
  lemmaOnesidedHalfComparison_v27

/-- Certified Remark OD.3 (`\ref{rem:onesided-reverse}`; general `d(F)` criterion). -/
theorem certified_remOnesidedReverse : remOnesidedReverseSpec :=
  remOnesidedReverse_v27

/-- Certified Remark OD.3 (`\ref{rem:onesided-reverse}`; named `Uniform[2, 3]` witness). -/
theorem certified_remOnesidedReverseExample : remOnesidedReverseExampleSpec :=
  remOnesidedReverseExample

/-! ## Online Appendix OE: Extremal Information Structures (`online.tex`, `\ref{app:oe}`) -/

/-- Certified Proposition OE.1 (`\ref{maxminsp}`). -/
theorem certified_corPeaceBounds : corPeaceBoundsSpec :=
  corPeaceBounds

/-- Certified Proposition OE.2 (`\ref{cor:noinfo-general}`). -/
theorem certified_corAnyInfoBeatsNone : corAnyInfoBeatsNoneSpec :=
  corAnyInfoBeatsNone_of_limitMatching lemmaLimitMatching

end Escalation
