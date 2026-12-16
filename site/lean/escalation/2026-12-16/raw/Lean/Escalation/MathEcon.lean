/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.MathEcon.AbsolutelyContinuous
import Escalation.MathEcon.GameTheory.Strategic.Bayesian.Measurable.Interim
import Escalation.MathEcon.OrderStatistics
import Escalation.MathEcon.SingleParameter.Payment
import Escalation.MathEcon.StochasticOrder
import Escalation.MathEcon.ValueDistribution.ExpectedPayment

/-!
# Vendored `MathEconLib` Foundations for Conflict Escalation

Umbrella import for the selected `matheconlib/matheconlib` modules (commit `3b1ed64`, Apache-2.0)
ported to Lean `v4.33.1` (`Mathlib` `v4.33.1`):

* `Escalation.MathEcon.AbsolutelyContinuous` — absolute continuity of powers and CDFs, Radon-Nikodym
  vanishing on null sets.
* `Escalation.MathEcon.StochasticOrder` — likelihood-ratio order (`LikelihoodRatioLE`) and
  monotone-expectation / upper-tail dominance (`MLR ⇒ FOSD`).
* `Escalation.MathEcon.SingleParameter.*` — action-parametric single-parameter mechanism/screening
  problem (`SingleParameterProblem`), universal / type-deviation / envelope IC, monotonicity,
  envelope integral representation, and Myerson payment uniqueness & sufficiency.
* `Escalation.MathEcon.ValueDistribution.*` — real-valued `ProbabilityMeasure ℝ` vocabulary,
  closed-tail survival `probAtLeast`, canonical Radon-Nikodym `realDensity`, density-free Tonelli
  triangular tail-integral identity (`integral_intervalIntegral_eq_integral_mul_probAtLeast`), and
  expected-payment / virtual-surplus identities.
* `Escalation.MathEcon.OrderStatistics` — `orderStatistics`, `OrderStatisticsSetup`, binomial CDF,
  telescoping PDF, layer-cake expectation, CDF-power IBP, and expected second-highest order
  statistic.
* `Escalation.MathEcon.GameTheory.*` — abstract `EquilibriumProblem`, `StrategicGame`, measurable
  `BayesianGame`, pure `IsBNE`, Markov-kernel `ConditionalBeliefs` (`canonicalBeliefs` and
  `independentBeliefs`), interim expected payoffs, Law of Total Expectation, and sufficient a.e.
  interim best-response theorems (`isBNE_of_ae_interim`, `isBNE_of_best_response_on_ae_set`).
-/
