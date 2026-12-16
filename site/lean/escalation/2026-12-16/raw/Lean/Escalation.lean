/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Basic
import Escalation.Defs.Examples
import Escalation.Defs.LocalOnesided
import Escalation.ExtendedExpectation
import Escalation.MathEcon
import Escalation.PaperInterface
import Escalation.ProofInterface

open Escalation Escalation.MathEcon

-- Non-vacuity witness
#print axioms assumptions_nonempty

-- Section 2.2 definitional bridges (`main.tex`)
#print axioms certified_symmetricPeaceIsLimit
#print axioms certified_nontrivialComparisonIffNe

-- Section 2.3 main theorems (`main.tex`)
#print axioms certified_thmInformationPeaceAndWelfare
#print axioms certified_thmGlobalPeace
#print axioms certified_thmLocalOnesidedAndReversal

-- Section 3.1 equilibrium & selection (`main.tex`)
#print axioms certified_propEquilibriumAndSelection
#print axioms certified_obsTechnologyNeutrality

-- Section 4 implications & examples (`main.tex`)
#print axioms certified_propAsymWelfareCanFall
#print axioms certified_propHigherStakesLowerPeace
#print axioms certified_propHigherStakesExample
#print axioms certified_propHigherStakes
#print axioms certified_propHigherStakesCanLowerWelfare
#print axioms certified_corAnyInfoBeatsNoneEqualMeans

-- Equilibrium lemmas OA.2, OA.3, OA.5 and OA.6 used in Appendix A
#print axioms certified_propPerturbedEquilibriumUniqueness
#print axioms certified_propSelectedSymmetricEquilibrium
#print axioms certified_lemmaLimitMatching
#print axioms certified_lemmaDisasterFormula

-- Appendix B, Lemma 1
#print axioms certified_lemmaIntegratedQuantileComparison

-- Online Appendices OA, OC, OD, & OE (`online.tex`)
#print axioms certified_lemmaComparableTails
#print axioms certified_propUpperTailSelection
#print axioms certified_remRareWildTypes
#print axioms certified_propSufficientShapeConditions
#print axioms certified_propPlannedExposureOrdering
#print axioms certified_corAsymExposureOrdering
#print axioms certified_lemmaOnesidedHalfComparison
#print axioms certified_remOnesidedReverse
#print axioms certified_remOnesidedReverseExample
#print axioms certified_corPeaceBounds
#print axioms certified_corAnyInfoBeatsNone
