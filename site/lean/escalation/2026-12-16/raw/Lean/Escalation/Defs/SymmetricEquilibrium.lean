/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.Environment

/-!
# Wild-Type Equilibrium Selection, Planned Exposure, and Peace

Formalizes Sections 2.2–2.3 and Section 3.1's equilibrium functionals (`main.tex`,
`\ref{sec:outcomes}`, `\ref{sec:results}`, `\ref{sec:equilibrium}`) for general supports
$0 \le \underline\theta < \bar\theta \le \infty$ and $0 < \bar T \le \infty$:

* `perturbedInterimPayoff` & `IsPerturbedEquilibrium` — The common wild-type perturbation
  $c \in (0, 1)$, where with probability $1 - c$ the opponent is a wild type that never concedes
  (`⊤ : ℝ≥0∞`), and interim equilibrium over all ordinary types in `F.supportInterval`.
* `IsWildTypeSelectedStrategy` — Limiting physical concession strategy $\tau$ selected as
  $c \uparrow 1$ on `F.halfOpenSupport` ($[\underline\theta, \bar\theta)$).
* `plannedExposure` ($\beta_F$), `quantileExposure` ($\mathcal Z_\nu$), `quantileSurvival`
  ($\sigma_\nu$), and `firstConcessionExposure` ($Z_F = \beta_F(\min\{\theta_1, \theta_2\})$).
* `peaceProb` ($q_G[F]$) and `exAnteUtility` ($\overline U_G[F]$) defined directly from the
  game's product probability space $(F \otimes F) \otimes G$, alongside the quantile extension
  `quantilePeaceProb` (`main.tex`, Appendix A, eq. `\eqref{peace1}`; `online.tex`,
  Proposition OE.1).
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- Interim expected payoff of an ordinary type $\theta_i$ choosing concession level
$a_i \in [0, \infty]$ in the $c$-wild-type-perturbed game ($c \in (0, 1)$) when ordinary opponents
have distribution $F$ and follow strategy $\sigma_{\mathrm{opp}} : \mathbb R \to [0, \infty]$
(`online.tex`, Online Appendix OA, eq. `\eqref{perturbed-EU}` for the symmetric equilibrium). -/
def perturbedInterimPayoff (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (θ_i : ℝ) (a_i : ℝ≥0∞) (σ_opp : ℝ → ℝ≥0∞) : ℝ :=
  c * (∫ θ_j, actionPayoff G θ_i a_i (σ_opp θ_j) ∂F.μ) +
    (1 - c) * actionPayoff G θ_i a_i ⊤

/-- Unperturbed ($c = 1$) interim expected payoff of type $\theta_i$ choosing $a_i \in [0, \infty]$
against opponent strategy $\sigma_{\mathrm{opp}}$ (`online.tex`, Online Appendix OA,
eq. `\eqref{EU}` for the symmetric equilibrium). -/
def unperturbedInterimPayoff (G : EscalationTech) (F : RegularValueDist)
    (θ_i : ℝ) (a_i : ℝ≥0∞) (σ_opp : ℝ → ℝ≥0∞) : ℝ :=
  ∫ θ_j, actionPayoff G θ_i a_i (σ_opp θ_j) ∂F.μ

/-- A pure-strategy equilibrium $(\sigma_1, \sigma_2)$ of the $c$-wild-type-perturbed game:
both ordinary strategies are Borel measurable and every ordinary type in `F.supportInterval`
chooses a global best response in $[0, \infty]$ (`online.tex`, Lemma OA.2,
`\ref{wild-type-uniqueness}`, with the symmetric normalization in Lemma OA.3). -/
def IsPerturbedEquilibrium (G : EscalationTech) (F : RegularValueDist) (c : ℝ)
    (σ₁ σ₂ : ℝ → ℝ≥0∞) : Prop :=
  Measurable σ₁ ∧ Measurable σ₂ ∧
    (∀ θ ∈ F.supportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff G F c θ a σ₂ ≤ perturbedInterimPayoff G F c θ (σ₁ θ) σ₂) ∧
    (∀ θ ∈ F.supportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff G F c θ a σ₁ ≤ perturbedInterimPayoff G F c θ (σ₂ θ) σ₁)

/-- Embedding a finite physical concession strategy $\tau : \mathbb R \to \mathbb R$ on
`F.halfOpenSupport` ($[\underline\theta, \bar\theta)$) into $[0, \infty]$ (`ℝ≥0∞`), clamping
values below $\underline\theta$ to $0$ and assigning `⊤` (never conceding) at and above
$\bar\theta$ when $\bar\theta < \infty$ (`online.tex`, Lemma OA.3). -/
def toExtendedStrategy (F : RegularValueDist) (τ : ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  if θ < F.θMin then 0 else if ENNReal.ofReal θ < F.θMax then ENNReal.ofReal (τ θ) else ⊤

/-- A physical concession strategy $\tau : \mathbb R \to \mathbb R$ (considered on
`F.halfOpenSupport` $= [\underline\theta, \bar\theta)$) is **selected by the common wild-type
refinement** if:
1. every $c \in (0, 1)$ admits a $c$-perturbed equilibrium, and
2. for every family $(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria and every
   $x \in [\underline\theta, \bar\theta)$, both $\sigma_{1,c}(x)$ and $\sigma_{2,c}(x)$ converge
   to `ENNReal.ofReal (τ x)` as $c \uparrow 1$, while $\tau(x) \in [0, \bar T)$ (`main.tex`,
   Sections 2.2 & 3.1, Proposition 1(b)). -/
def IsWildTypeSelectedStrategy (G : EscalationTech) (F : RegularValueDist) (τ : ℝ → ℝ) : Prop :=
  (∀ x ∈ F.halfOpenSupport, τ x ∈ G.halfOpenSupport) ∧
    (∀ c ∈ Ioo (0 : ℝ) 1, ∃ σ₁ σ₂, IsPerturbedEquilibrium G F c σ₁ σ₂) ∧
    (∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
      (∀ c ∈ Ioo (0 : ℝ) 1, IsPerturbedEquilibrium G F c (σ₁ c) (σ₂ c)) →
      ∀ x ∈ F.halfOpenSupport,
        Tendsto (fun c ↦ σ₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (τ x))) ∧
        Tendsto (fun c ↦ σ₂ c x) (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (τ x))))

/-- **Planned exposure** $\beta_F(x) = \int_{\underline\theta}^x z \lambda_F(z)\,dz$ (`main.tex`,
Section 3.1 and Appendix A, eq. `\eqref{beta-definition}`). -/
def plannedExposure (F : RegularValueDist) (x : ℝ) : ℝ :=
  ∫ z in F.θMin..x, z * F.hazardRate z

/-- Candidate limiting physical concession strategy $\tau_{G,F}(x) = H_G^{-1}(\beta_F(x))$
(`main.tex`, Section 3.1, Proposition 1(b)). Lemma OA.3 (`propSelectedSymmetricEquilibriumSpec`)
proves that this is the unique strategy selected by the common wild-type refinement. -/
def selectedPhysicalStrategy (G : EscalationTech) (F : RegularValueDist) (x : ℝ) : ℝ :=
  G.invHazardClock (plannedExposure F x)

/-- Extended strategy `ℝ → ℝ≥0∞` induced by `selectedPhysicalStrategy`. -/
def selectedExtendedStrategy (G : EscalationTech) (F : RegularValueDist) : ℝ → ℝ≥0∞ :=
  toExtendedStrategy F (selectedPhysicalStrategy G F)

/-- Probability of peace under arbitrary strategies $(\sigma_1, \sigma_2)$ on the product
probability space $(F_1 \otimes F_2) \otimes G$: the probability that at least one party concedes
weakly before the disaster threshold $T$ (`main.tex`, Section 2.1). -/
def strategyPeaceProb (G : EscalationTech) (μ₁ μ₂ : Measure ℝ) (σ₁ σ₂ : ℝ → ℝ≥0∞) : ℝ :=
  ((μ₁.prod μ₂).prod G.μ).real
    {p : (ℝ × ℝ) × ℝ | min (σ₁ p.1.1) (σ₂ p.1.2) ≤ ENNReal.ofReal p.2}

/-- Unconditional probability of peace in the $c$-wild-type-perturbed game ($c \in (0, 1)$) when
ordinary types follow $(\sigma_1, \sigma_2)$ and each party is independently ordinary with
probability $c$ and wild (`⊤`, never conceding) with probability $1 - c$ (`main.tex`,
Section 2.2). -/
def perturbedStrategyPeaceProb (G : EscalationTech) (μ₁ μ₂ : Measure ℝ) (c : ℝ)
    (σ₁ σ₂ : ℝ → ℝ≥0∞) : ℝ :=
  c ^ 2 * strategyPeaceProb G μ₁ μ₂ σ₁ σ₂ +
    c * (1 - c) * strategyPeaceProb G μ₁ μ₂ σ₁ (fun _ ↦ ⊤) +
    (1 - c) * c * strategyPeaceProb G μ₁ μ₂ (fun _ ↦ ⊤) σ₂

/-- Party 1's ex-ante expected payoff under arbitrary strategies $(\sigma_1, \sigma_2)$ on
$(F_1 \otimes F_2) \otimes G$. -/
def strategyExAnteUtility (G : EscalationTech) (μ₁ μ₂ : Measure ℝ) (σ₁ σ₂ : ℝ → ℝ≥0∞) : ℝ :=
  ∫ p : (ℝ × ℝ) × ℝ, realizedPayoff p.1.1 (σ₁ p.1.1) (σ₂ p.1.2) p.2 ∂((μ₁.prod μ₂).prod G.μ)

/-- **Selected equilibrium probability of peace** $q_G[F]$ (`main.tex`, Section 2.2), defined
directly from the game's product measure $(F \otimes F) \otimes G$ at
`selectedExtendedStrategy G F`. -/
def peaceProb (G : EscalationTech) (F : RegularValueDist) : ℝ :=
  strategyPeaceProb G F.μ F.μ (selectedExtendedStrategy G F) (selectedExtendedStrategy G F)

/-- **Ex-ante equilibrium utility** $\overline U_G[F]$ of either party (`main.tex`, Section 2.2),
defined directly from the game's expected payoff at `selectedExtendedStrategy G F`. -/
def exAnteUtility (G : EscalationTech) (F : RegularValueDist) : ℝ :=
  strategyExAnteUtility G F.μ F.μ (selectedExtendedStrategy G F) (selectedExtendedStrategy G F)

/-- Planned exposure at quantile rank $u$:
$\mathcal Z_\nu(u) = \int_0^u \frac{\nu(v)}{1 - v}\,dv$ (`main.tex`, Appendix A). -/
def quantileExposure (ν : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, ν v / (1 - v)

/-- Disaster-survival probability at quantile rank $u$:
$\sigma_\nu(u) = \exp(-\mathcal Z_\nu(u))$ (`main.tex`, Appendix A). -/
def quantileSurvival (ν : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-quantileExposure ν u)

/-- **Quantile peace functional** $q[\nu] = 2 \int_0^1 (1 - u)\sigma_\nu(u)\,du$ (`main.tex`,
Appendix A, eq. `\eqref{peace1}`) and its continuous quantile extension $q[\mu]$ for general
probability measures $\mu$ with atoms (`online.tex`, Online Appendix OE, Proposition OE.1). -/
def quantilePeaceFunctional (ν : ℝ → ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (1 - u) * quantileSurvival ν u

/-- Continuous quantile extension of the probability of peace for an arbitrary probability
distribution $\mu$ on $\mathbb R$ (`online.tex`, Online Appendix OE, Proposition OE.1). -/
def quantilePeaceProb (μ : Measure ℝ) : ℝ :=
  quantilePeaceFunctional (quantile μ)

/-- **Planned exposure at the first concession** $Z_F(\theta_1, \theta_2) =
\beta_F(\min\{\theta_1, \theta_2\})$ on the independent type-pair space
$(\theta_1, \theta_2) \sim F \otimes F$ (`online.tex`, Online Appendix OD). -/
def firstConcessionExposure (F : RegularValueDist) (θ : ℝ × ℝ) : ℝ :=
  plannedExposure F (min θ.1 θ.2)

end

end Escalation
