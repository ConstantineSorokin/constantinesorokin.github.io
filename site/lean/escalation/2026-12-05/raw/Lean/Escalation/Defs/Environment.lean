/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.MathEcon.GameTheory.Strategic.Bayesian.Measurable.Interim
import Escalation.MathEcon.ValueDistribution.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.CDF

/-!
# Conflict Escalation Model Environment

Formalizes Section 2.1 of *Informational Effects in Conflict Escalation* (`main.tex`,
`\ref{sec:environment}`):

* `RegularValueDist` — Posterior-value distribution $F$ satisfying Assumption 1(a)
  (`main.tex`, Section 2.1): finite mean $\mathbb E[\theta] < \infty$, interval support with
  endpoints $0 \le \underline\theta < \bar\theta \le \infty$, and density $f$ continuous and
  strictly positive on $(\underline\theta, \bar\theta)$.
* `EscalationTech` — Escalation technology $G$ satisfying Assumption 1(b) (`main.tex`, Section 2.1):
  interval support with endpoints $0 < \bar T \le \infty$, $G(0) = 0$,
  $\lim_{t\uparrow\bar T} G(t) = 1$, and continuous strictly positive density $g$ on $(0, \bar T)$,
  with survival $S_G$, hazard $\lambda_G$, and disaster-hazard clock $H(t) = -\log S_G(t)$.
* `realizedPayoff` & `escalationBayesianGame` — Two-player conflict escalation game in physical
  concession levels $a_i \in [0, \infty]$ (`ℝ≥0∞`, where `⊤` represents never conceding) with
  independent disaster threshold $T \sim G$ and fair-coin tie-breaking (`main.tex`, Section 2.1).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Lower quantile function $\nu(u) = F^{-1}(u)$ of a probability measure $\mu$ on $\mathbb R$.
At $u \le 0$ this returns the lower endpoint $\inf \operatorname{supp}(\mu)$, and for $u > 0$ it
returns $\inf \{x \in \mathbb R \mid u \le F(x)\}$. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then sInf (Measure.support μ) else sInf {x : ℝ | u ≤ cdf μ x}

/-- Survival probability $S_\mu(x) = 1 - F(x)$ associated with the CDF of $\mu$. -/
def survival (μ : Measure ℝ) (x : ℝ) : ℝ :=
  1 - cdf μ x

/-- **Assumption 1(a) (Maintained conditions — Posterior values, `main.tex`, Section 2.1).**
A probability distribution $F$ with finite mean, interval support with endpoints
$0 \le \underline\theta < \bar\theta \le \infty$, and a density $f$ that is continuous and strictly
positive on the open interior $(\underline\theta, \bar\theta)$. -/
structure RegularValueDist where
  /-- Underlying Borel probability measure on $\mathbb R$. -/
  μ : Measure ℝ
  /-- Lower support endpoint $\underline\theta \in [0, \infty)$. -/
  θMin : ℝ
  /-- Upper support endpoint $\bar\theta \in (\underline\theta, \infty]$ (`ℝ≥0∞`). -/
  θMax : ℝ≥0∞
  /-- Density representative $f : \mathbb R \to \mathbb R$ on $(\underline\theta, \bar\theta)$. -/
  f : ℝ → ℝ
  /-- $F$ is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Nonnegative lower support bound $0 \le \underline\theta$. -/
  θMin_nonneg : 0 ≤ θMin
  /-- Nondegenerate interval support $\underline\theta < \bar\theta \le \infty$. -/
  θMin_lt_θMax : ENNReal.ofReal θMin < θMax
  /-- Finite mean $\mathbb E_F[|\theta|] < \infty$. -/
  integrable_id : Integrable (fun x : ℝ ↦ x) μ
  /-- $F$ has density $f$ on $(\underline\theta, \bar\theta)$ and zero mass outside it. -/
  μ_eq_withDensity :
    μ = (volume.restrict {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax}).withDensity
      (fun x ↦ ENNReal.ofReal (f x))
  /-- $f$ is continuous on the interior $(\underline\theta, \bar\theta)$. -/
  f_continuousOn : ContinuousOn f {x : ℝ | θMin < x ∧ ENNReal.ofReal x < θMax}
  /-- $f$ is strictly positive on the interior $(\underline\theta, \bar\theta)$. -/
  f_pos : ∀ x, θMin < x → ENNReal.ofReal x < θMax → 0 < f x

attribute [instance] RegularValueDist.isProb

namespace RegularValueDist

/-- Closed support interval in $\mathbb R$: $[\underline\theta, \bar\theta]$ when
$\bar\theta < \infty$, and $[\underline\theta, \infty)$ when $\bar\theta = \infty$. -/
def supportInterval (F : RegularValueDist) : Set ℝ :=
  {x : ℝ | F.θMin ≤ x ∧ ENNReal.ofReal x ≤ F.θMax}

/-- Half-open support $[\underline\theta, \bar\theta) \cap \mathbb R$:
$[\underline\theta, \bar\theta)$ when $\bar\theta < \infty$, and $[\underline\theta, \infty)$ when
$\bar\theta = \infty$. -/
def halfOpenSupport (F : RegularValueDist) : Set ℝ :=
  {x : ℝ | F.θMin ≤ x ∧ ENNReal.ofReal x < F.θMax}

/-- Left-open support $(\underline\theta, \bar\theta] \cap \mathbb R$:
$(\underline\theta, \bar\theta]$ when $\bar\theta < \infty$, and $(\underline\theta, \infty)$ when
$\bar\theta = \infty$. -/
def posSupportInterval (F : RegularValueDist) : Set ℝ :=
  {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x ≤ F.θMax}

/-- Open interior $(\underline\theta, \bar\theta)$ of the support. -/
def interiorInterval (F : RegularValueDist) : Set ℝ :=
  {x : ℝ | F.θMin < x ∧ ENNReal.ofReal x < F.θMax}

/-- Cumulative distribution function $F(x)$. -/
def cdfFn (F : RegularValueDist) (x : ℝ) : ℝ :=
  cdf F.μ x

/-- Survival function $S_F(x) = 1 - F(x)$ (`main.tex`, Section 2.1). -/
def survivalFn (F : RegularValueDist) (x : ℝ) : ℝ :=
  survival F.μ x

/-- Hazard rate $\lambda_F(x) = f(x) / S_F(x)$ (`main.tex`, Section 2.1). -/
def hazardRate (F : RegularValueDist) (x : ℝ) : ℝ :=
  F.f x / F.survivalFn x

/-- Mean posterior value $\mu = \mathbb E[\theta_i]$ (`main.tex`, Section 2.1). -/
def mean (F : RegularValueDist) : ℝ :=
  ∫ x, x ∂F.μ

/-- Quantile function $\nu = F^{-1}$ on $[0, 1)$ (`main.tex`, Appendix A). -/
def quantileFn (F : RegularValueDist) (u : ℝ) : ℝ :=
  quantile F.μ u

end RegularValueDist

/-- **Assumption 1(b) (Maintained conditions — Escalation technology, `main.tex`, Section 2.1).**
A disaster-threshold distribution $G$ supported on the interval with endpoints
$0 < \bar T \le \infty$, with a density $g$ that is continuous and strictly positive on
$(0, \bar T)$ (entailing $G(0) = 0$ and $\lim_{t\uparrow\bar T} G(t) = 1$). -/
structure EscalationTech where
  /-- Underlying Borel probability measure of the disaster threshold $T$. -/
  μ : Measure ℝ
  /-- Upper endpoint $\bar T \in (0, \infty]$ (`ℝ≥0∞`) of the disaster-threshold support. -/
  tMax : ℝ≥0∞
  /-- Continuous density $g : \mathbb R \to \mathbb R$ on $(0, \bar T)$. -/
  g : ℝ → ℝ
  /-- $G$ is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Positive upper endpoint $0 < \bar T \le \infty$. -/
  tMax_pos : 0 < tMax
  /-- $G$ is given by density $g$ restricted to $(0, \bar T)$. -/
  μ_eq_withDensity :
    μ = (volume.restrict {t : ℝ | 0 < t ∧ ENNReal.ofReal t < tMax}).withDensity
      (fun t ↦ ENNReal.ofReal (g t))
  /-- $g$ is continuous on $(0, \bar T)$. -/
  g_continuousOn : ContinuousOn g {t : ℝ | 0 < t ∧ ENNReal.ofReal t < tMax}
  /-- $g$ is strictly positive on $(0, \bar T)$. -/
  g_pos : ∀ t, 0 < t → ENNReal.ofReal t < tMax → 0 < g t

attribute [instance] EscalationTech.isProb

namespace EscalationTech

/-- Open interior $(0, \bar T)$ of the escalation-technology support. -/
def interiorInterval (G : EscalationTech) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ENNReal.ofReal t < G.tMax}

/-- Half-open active escalation domain $[0, \bar T)$ mapped onto $[0, \infty)$ by $H_G$. -/
def halfOpenSupport (G : EscalationTech) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < G.tMax}

/-- Cumulative distribution function $G(t)$ (`main.tex`, Section 2.1). -/
def cdfFn (G : EscalationTech) (t : ℝ) : ℝ :=
  cdf G.μ t

/-- Disaster-survival probability $S_G(t) = 1 - G(t)$ (`main.tex`, Section 2.1). -/
def survivalFn (G : EscalationTech) (t : ℝ) : ℝ :=
  survival G.μ t

/-- Extended survival probability on $[0, \infty]$ (`ℝ≥0∞`), assigning $0$ to `⊤` (never
conceding; note `survivalFn a.toReal = 0` automatically when `G.tMax ≤ a < ⊤`). -/
def extSurvivalFn (G : EscalationTech) (a : ℝ≥0∞) : ℝ :=
  if a = ⊤ then 0 else G.survivalFn a.toReal

/-- Disaster hazard rate $\lambda_G(t) = g(t) / S_G(t)$ (`main.tex`, Section 2.1). -/
def hazardRate (G : EscalationTech) (t : ℝ) : ℝ :=
  G.g t / G.survivalFn t

/-- **Disaster-hazard clock** $H(t) = -\log S_G(t)$ (`main.tex`, Section 2.1,
eq. `\eqref{hazard-clock}`). -/
def hazardClock (G : EscalationTech) (t : ℝ) : ℝ :=
  -Real.log (G.survivalFn t)

/-- Inverse disaster-hazard clock $H^{-1}(b) = \inf \{t \ge 0 \mid S_G(t) \le e^{-b}\}$
(`main.tex`, Section 3.1). -/
def invHazardClock (G : EscalationTech) (b : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ G.survivalFn t ≤ Real.exp (-b)}

end EscalationTech

/-- Realized payoff of party $i$ with posterior value $\theta_i$ when party $i$ chooses concession
level $a_i \in [0, \infty]$, the opponent chooses $a_j \in [0, \infty]$, and the disaster
threshold is $t \in \mathbb R$ (`main.tex`, Section 2.1):
* $0$ if disaster occurs strictly before the first concession ($t < \min\{a_i, a_j\}$);
* $1$ if party $i$ concedes strictly first and before disaster;
* $1 + \theta_i$ if the opponent concedes strictly first and before disaster;
* $1 + \theta_i / 2$ if both concede simultaneously before disaster (fair-coin tie-break). -/
def realizedPayoff (θ_i : ℝ) (a_i a_j : ℝ≥0∞) (t : ℝ) : ℝ :=
  if ENNReal.ofReal t < min a_i a_j then 0
  else if a_i < a_j then 1
  else if a_j < a_i then 1 + θ_i
  else 1 + θ_i / 2

/-- Expected payoff of party $i$ with posterior value $\theta_i$ from action pair $(a_i, a_j)$
after integrating over the independent disaster threshold $T \sim G$. -/
def actionPayoff (G : EscalationTech) (θ_i : ℝ) (a_i a_j : ℝ≥0∞) : ℝ :=
  ∫ t, realizedPayoff θ_i a_i a_j t ∂G.μ

/-- Opponent index in the two-party confrontation (`Fin 2`). -/
def otherParty (i : Fin 2) : Fin 2 :=
  1 - i

/-- The two-party private-value conflict escalation game formulated as a `BayesianGame`
(`Escalation.MathEcon.GameTheory.BayesianGame`) with type space $\mathbb R$ and action space
$[0, \infty]$ (`ℝ≥0∞`). -/
def escalationBayesianGame (G : EscalationTech) :
    MathEcon.GameTheory.BayesianGame (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ≥0∞) ℝ where
  payoff i a θ := actionPayoff G (θ i) (a i) (a (otherParty i))

/-- Common independent type-profile prior $F \otimes F$ on `Fin 2 → ℝ` for two ex-ante identical
parties (`main.tex`, Section 2.1). -/
def symmetricTypePrior (F : RegularValueDist) : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ ↦ F.μ)

end

end Escalation
