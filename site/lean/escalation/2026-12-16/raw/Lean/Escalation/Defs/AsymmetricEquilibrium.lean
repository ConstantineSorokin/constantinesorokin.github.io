/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs.SymmetricEquilibrium

/-!
# Asymmetric Wild-Type Equilibrium Selection, Rank Matching, and Peace

Formalizes the asymmetric equilibrium, wild-type limit, and probability-of-peace primitives in
Sections 2.2 and 3.1 and Appendix A (`main.tex`), and in Online Appendix OA (`online.tex`),
specifically Lemmas OA.2 (`\ref{wild-type-uniqueness}`), OA.5 (`\ref{limit-matching}`),
and OA.6 (`\ref{disaster-formula}`).

* `IsAsymPerturbedEquilibrium` — Pure-strategy interim equilibrium of the $c$-wild-type-perturbed
  game with ordinary-type distributions $(F_1, F_2)$ on general supports.
* `perturbedMatchingIndex` ($\Lambda_{Q,c}$) and `perturbedMatchingShift` ($C_c$).
* `matchingIndex` ($\Lambda_Q$), `rankWeight` ($\psi_Q$), `lowerMatchingLimit` ($\Lambda_Q(0^+)$),
  `upperMatchingLimit` ($\Lambda_Q(1^-)$), `IsAdmissibleShift`, `HasConvergentMatchingShift`,
  `HasComparableUpperTails` (eq. `\eqref{eq:tail}`), and `matchingShift` ($\kappa$).
* Admissible family $E_k$: `shiftedLowestRank₁` ($u_{0,k}$), `shiftedLowestRank₂` ($v_{0,k}$),
  `shiftedRankMatch` ($v_k(u)$), `shiftedExposure₁` ($b_{1,k}$), `shiftedExposure₂` ($b_{2,k}$),
  `shiftedPeaceProb` ($q_G(E_k)$), and specialization at $k = \kappa$ (`asymPeaceProb`).
* Immediate-concession limiting profile (`instantExitExtendedStrategy₁`) when $C_c \to +\infty$.
-/

namespace Escalation

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-- A pure-strategy equilibrium $(\sigma_1, \sigma_2)$ of the $c$-wild-type-perturbed game when
party 1's ordinary types follow $F_1$ and party 2's ordinary types follow $F_2$: both ordinary
strategies are Borel measurable and every ordinary type in `Fᵢ.posSupportInterval`
($(\underline\theta_i, \bar\theta_i] \cap \mathbb R$) chooses a global best response in
$[0, \infty]$ (`online.tex`, Lemma OA.2, `\ref{wild-type-uniqueness}`), excluding the measure-zero
lower endpoint $\underline\theta_i$, where fair-coin tie-breaking precludes a pure best response
when $\underline\theta_i > 0$ and the opponent has an atom at $0$. -/
def IsAsymPerturbedEquilibrium (G : EscalationTech) (F₁ F₂ : RegularValueDist) (c : ℝ)
    (σ₁ σ₂ : ℝ → ℝ≥0∞) : Prop :=
  Measurable σ₁ ∧ Measurable σ₂ ∧
    (∀ θ ∈ F₁.posSupportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff G F₂ c θ a σ₂ ≤ perturbedInterimPayoff G F₂ c θ (σ₁ θ) σ₂) ∧
    (∀ θ ∈ F₂.posSupportInterval, ∀ a : ℝ≥0∞,
      perturbedInterimPayoff G F₁ c θ a σ₁ ≤ perturbedInterimPayoff G F₁ c θ (σ₂ θ) σ₁)

/-- Perturbed rank-matching index $\Lambda_{Q,c}(w) = \int_{1/2}^w \frac{ds}{Q(s)(1 - c s)}$
(`main.tex`, Appendix A and `online.tex`, Lemma OA.2). -/
def perturbedMatchingIndex (Q : ℝ → ℝ) (c w : ℝ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..w, 1 / (Q s * (1 - c * s))

/-- Perturbed top-endpoint matching shift
$C_c(Q_1, Q_2) = \Lambda_{Q_2,c}(1) - \Lambda_{Q_1,c}(1)$
(`online.tex`, Online Appendix OA, eq. `\eqref{wild-type-matching}`). -/
def perturbedMatchingShift (Q₁ Q₂ : ℝ → ℝ) (c : ℝ) : ℝ :=
  perturbedMatchingIndex Q₂ c 1 - perturbedMatchingIndex Q₁ c 1

/-- Limiting rank-matching index $\Lambda_Q(w) = \int_{1/2}^w \frac{ds}{Q(s)(1 - s)}$
(`main.tex`, Appendix A, eq. `\eqref{matching-index}`). -/
def matchingIndex (Q : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..w, 1 / (Q s * (1 - s))

/-- Rank weight $\psi_Q(w) = Q(w)(1 - w)$ (`main.tex`, Appendix A, eq. `\eqref{matching-index}`). -/
def rankWeight (Q : ℝ → ℝ) (w : ℝ) : ℝ :=
  Q w * (1 - w)

/-- Lower rank-index limit $\Lambda_Q(0^+) \in [-\infty, 0]$ in `EReal`, equal to
$-\int_{(0, 1/2)} \frac{ds}{Q(s)(1 - s)}$ (`⊥` when the lower tail diverges; `main.tex`,
Appendix A). -/
def lowerMatchingLimit (Q : ℝ → ℝ) : EReal :=
  -((∫⁻ s in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (1 / (Q s * (1 - s)))) : EReal)

/-- Upper rank-index limit $\Lambda_Q(1^-) \in [0, \infty]$ in `EReal`, equal to
$\int_{(1/2, 1)} \frac{ds}{Q(s)(1 - s)}$ (`⊤` whenever $\bar\theta < \infty$; `main.tex`,
Appendix A). -/
def upperMatchingLimit (Q : ℝ → ℝ) : EReal :=
  ((∫⁻ s in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (1 / (Q s * (1 - s)))) : EReal)

/-- A finite constant $k \in \mathbb R$ is **admissible** for $(Q_1, Q_2)$ if either both upper
matching limits are $+\infty$, or both are finite with
$\Lambda_{Q_2}(1^-) = \Lambda_{Q_1}(1^-) + k$ (`main.tex`, Appendix A). -/
def IsAdmissibleShift (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) : Prop :=
  (upperMatchingLimit Q₁ = ⊤ ∧ upperMatchingLimit Q₂ = ⊤) ∨
    (upperMatchingLimit Q₁ < ⊤ ∧ upperMatchingLimit Q₂ < ⊤ ∧
      upperMatchingLimit Q₂ = upperMatchingLimit Q₁ + (k : EReal))

/-- Integrand $\frac{Q_1(s) - Q_2(s)}{Q_1(s) Q_2(s) (1 - s)}$ of the limiting matching shift
$\kappa$ (`main.tex`, Appendix A, eq. `\eqref{kappa-condition}`). -/
def matchingShiftIntegrand (Q₁ Q₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Q₁ s - Q₂ s) / (Q₁ s * Q₂ s * (1 - s))

/-- Absolute convergence of the top-rank matching shift $\kappa$ on $(1/2, 1)$ (`main.tex`,
Appendix A, eq. `\eqref{kappa-condition}`). -/
def HasConvergentMatchingShift (Q₁ Q₂ : ℝ → ℝ) : Prop :=
  IntegrableOn (matchingShiftIntegrand Q₁ Q₂) (Ioo (1 / 2 : ℝ) 1) volume

/-- **Comparable upper tails (`main.tex`, Appendix A, eq. `\eqref{eq:tail}`; `online.tex`, Online
Appendix OA):** common upper support endpoint $\bar\theta_1 = \bar\theta_2 =: \bar\theta$ and
$\int_{x_0}^{\bar\theta} |\log(S_1(x)/S_2(x))| x^{-2}\,dx < \infty$ for some
$x_0 \in (0, \bar\theta)$ strictly above both medians. -/
def HasComparableUpperTails (F₁ F₂ : RegularValueDist) : Prop :=
  F₁.θMax = F₂.θMax ∧
    ∃ x₀ : ℝ, max (F₁.quantileFn (1 / 2)) (F₂.quantileFn (1 / 2)) < x₀ ∧
      ENNReal.ofReal x₀ < F₁.θMax ∧
      IntegrableOn (fun x ↦ |Real.log (F₁.survivalFn x / F₂.survivalFn x)| / x ^ 2)
        {x : ℝ | x₀ < x ∧ ENNReal.ofReal x < F₁.θMax} volume

/-- Limiting rank-matching shift
$\kappa(Q_1, Q_2) = \int_{(1/2, 1)} \frac{Q_1(s) - Q_2(s)}{Q_1(s) Q_2(s) (1 - s)}\,ds$
(`main.tex`, Appendix A, eq. `\eqref{kappa-condition}`). -/
def matchingShift (Q₁ Q₂ : ℝ → ℝ) : ℝ :=
  ∫ s in Ioo (1 / 2 : ℝ) 1, matchingShiftIntegrand Q₁ Q₂ s

/-- Party 1's lowest escalating rank $u_{0,k} \in [0, 1)$ in the unperturbed equilibrium $E_k$
with shift $k \in \mathbb R$ (`main.tex`, Appendix A). -/
def shiftedLowestRank₁ (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) : ℝ :=
  sInf (insert (1 : ℝ)
    {u ∈ Ioo (0 : ℝ) 1 |
      lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + k : ℝ) : EReal)})

/-- Party 2's lowest escalating rank $v_{0,k} \in [0, 1)$ in $E_k$. -/
def shiftedLowestRank₂ (Q₁ Q₂ : ℝ → ℝ) (k : ℝ) : ℝ :=
  shiftedLowestRank₁ Q₂ Q₁ (-k)

/-- Rank-matching map $v_k(u)$ in $E_k$, sending an escalating party-1 rank $u \in (u_{0,k}, 1)$
to the unique party-2 rank $v \in (v_{0,k}, 1)$ solving $\Lambda_{Q_2}(v) = \Lambda_{Q_1}(u) + k$
(`main.tex`, Appendix A). -/
def shiftedRankMatch (Q₁ Q₂ : ℝ → ℝ) (k u : ℝ) : ℝ :=
  sInf {v ∈ Ioo (0 : ℝ) 1 | matchingIndex Q₁ u + k ≤ matchingIndex Q₂ v}

/-- Party 1's planned exposure in rank coordinates in $E_k$:
$b_{1,k}(u) = \int_{u_{0,k}}^u \frac{Q_2(v_k(s))}{1 - s}\,ds$ for $u > u_{0,k}$, and $0$ for
$u \le u_{0,k}$ (`online.tex`, Online Appendix OA, eq. `\eqref{limit-strategies}`). -/
def shiftedExposure₁ (Q₁ Q₂ : ℝ → ℝ) (k u : ℝ) : ℝ :=
  if u ≤ shiftedLowestRank₁ Q₁ Q₂ k then 0
  else ∫ s in shiftedLowestRank₁ Q₁ Q₂ k..u, Q₂ (shiftedRankMatch Q₁ Q₂ k s) / (1 - s)

/-- Party 2's planned exposure in rank coordinates in $E_k$. -/
def shiftedExposure₂ (Q₁ Q₂ : ℝ → ℝ) (k v : ℝ) : ℝ :=
  shiftedExposure₁ Q₂ Q₁ (-k) v

/-- Party 1's physical concession strategy $\tau_{1,k}(x) = H_G^{-1}(b_{1,k}(F_1(x)))$ in $E_k$. -/
def shiftedPhysicalStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (k x : ℝ) : ℝ :=
  G.invHazardClock (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn x))

/-- Party 2's physical concession strategy $\tau_{2,k}(y) = H_G^{-1}(b_{2,k}(F_2(y)))$ in $E_k$. -/
def shiftedPhysicalStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (k y : ℝ) : ℝ :=
  shiftedPhysicalStrategy₁ G F₂ F₁ (-k) y

/-- Party 1's extended strategy `ℝ → ℝ≥0∞` in $E_k$. -/
def shiftedExtendedStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (k : ℝ) : ℝ → ℝ≥0∞ :=
  toExtendedStrategy F₁ (shiftedPhysicalStrategy₁ G F₁ F₂ k)

/-- Party 2's extended strategy `ℝ → ℝ≥0∞` in $E_k$. -/
def shiftedExtendedStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (k : ℝ) : ℝ → ℝ≥0∞ :=
  toExtendedStrategy F₂ (shiftedPhysicalStrategy₂ G F₁ F₂ k)

/-- **Probability of peace $q_G(E_k)$** in the unperturbed equilibrium $E_k$ (`main.tex`,
Appendix A). -/
def shiftedPeaceProb (G : EscalationTech) (F₁ F₂ : RegularValueDist) (k : ℝ) : ℝ :=
  strategyPeaceProb G F₁.μ F₂.μ
    (shiftedExtendedStrategy₁ G F₁ F₂ k) (shiftedExtendedStrategy₂ G F₁ F₂ k)

/-- Planned exposure at the first concession $Z_{12,k}(\theta_1, \theta_2) =
\min\{b_{1,k}(F_1(\theta_1)), b_{2,k}(F_2(\theta_2))\}$ in $E_k$ (`online.tex`, Online Appendix
OD). -/
def asymFirstConcessionExposure (F₁ F₂ : RegularValueDist) (k : ℝ) (θ : ℝ × ℝ) : ℝ :=
  min (shiftedExposure₁ F₁.quantileFn F₂.quantileFn k (F₁.cdfFn θ.1))
    (shiftedExposure₂ F₁.quantileFn F₂.quantileFn k (F₂.cdfFn θ.2))

/-- Party 1's lowest escalating rank $u_0 \in [0, 1)$ at the convergent wild-type shift $\kappa$. -/
def lowestEscalatingRank₁ (Q₁ Q₂ : ℝ → ℝ) : ℝ :=
  shiftedLowestRank₁ Q₁ Q₂ (matchingShift Q₁ Q₂)

/-- Party 2's lowest escalating rank $v_0 \in [0, 1)$ at the convergent wild-type shift $\kappa$. -/
def lowestEscalatingRank₂ (Q₁ Q₂ : ℝ → ℝ) : ℝ :=
  lowestEscalatingRank₁ Q₂ Q₁

/-- Limiting rank-matching map $v(u)$ at the convergent wild-type shift $\kappa$
(`main.tex` eq. `\eqref{limit-matching-eq}`). -/
def limitRankMatch (Q₁ Q₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  shiftedRankMatch Q₁ Q₂ (matchingShift Q₁ Q₂) u

/-- Party 1's limiting planned exposure $\mathcal Z(u) = b_1(u)$ at $\kappa$. -/
def asymLimitExposure₁ (Q₁ Q₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  shiftedExposure₁ Q₁ Q₂ (matchingShift Q₁ Q₂) u

/-- Party 2's limiting planned exposure $b_2(v)$ at $\kappa$. -/
def asymLimitExposure₂ (Q₁ Q₂ : ℝ → ℝ) (v : ℝ) : ℝ :=
  asymLimitExposure₁ Q₂ Q₁ v

/-- Party 1's candidate wild-type-selected physical concession strategy at $\kappa$. -/
def asymSelectedPhysicalStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (x : ℝ) : ℝ :=
  G.invHazardClock (asymLimitExposure₁ F₁.quantileFn F₂.quantileFn (F₁.cdfFn x))

/-- Party 2's candidate wild-type-selected physical concession strategy at $\kappa$. -/
def asymSelectedPhysicalStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (y : ℝ) : ℝ :=
  asymSelectedPhysicalStrategy₁ G F₂ F₁ y

/-- Extended strategy `ℝ → ℝ≥0∞` for party 1 at $\kappa$. -/
def asymSelectedExtendedStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) : ℝ → ℝ≥0∞ :=
  toExtendedStrategy F₁ (asymSelectedPhysicalStrategy₁ G F₁ F₂)

/-- Extended strategy `ℝ → ℝ≥0∞` for party 2 at $\kappa$. -/
def asymSelectedExtendedStrategy₂ (G : EscalationTech) (F₁ F₂ : RegularValueDist) : ℝ → ℝ≥0∞ :=
  toExtendedStrategy F₂ (asymSelectedPhysicalStrategy₂ G F₁ F₂)

/-- Party 1's limiting extended strategy when $C_c \to +\infty$ (`online.tex`, Lemma OA.5(b),
`\ref{limit-matching}`). Exposure is $\bar\theta_2 \log[1 / (1 - F_1(x))]$ if $\bar\theta_2 <
\infty$. If $\bar\theta_2 = \infty$, the physical strategy is `G.tMax` (never conceding before
the disaster ceiling $\bar T$) on $(\underline\theta_1, \bar\theta_1)$. -/
def instantExitExtendedStrategy₁ (G : EscalationTech) (F₁ F₂ : RegularValueDist) (x : ℝ) : ℝ≥0∞ :=
  if x ≤ F₁.θMin then 0
  else if ENNReal.ofReal x < F₁.θMax then
    if F₂.θMax = ⊤ then G.tMax
    else ENNReal.ofReal (G.invHazardClock (F₂.θMax.toReal * Real.log (1 / (1 - F₁.cdfFn x))))
  else ⊤

/-- A pair of physical concession strategies $(\tau_1, \tau_2)$ (considered on
`F₁.halfOpenSupport` and `F₂.halfOpenSupport`) is **selected by the common wild-type refinement**
for $(F_1, F_2)$ if:
1. every $c \in (0, 1)$ admits a $c$-perturbed equilibrium, and
2. for every family $(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria, $\sigma_{1,c}(x)$
   converges to `ENNReal.ofReal (τ₁ x)` for all $x \in F_1.\mathrm{interiorInterval}$ and
   $\sigma_{2,c}(y)$ converges to `ENNReal.ofReal (τ₂ y)` for all
   $y \in F_2.\mathrm{interiorInterval}$ as $c \uparrow 1$, with $\tau_i$ taking values in
   `G.halfOpenSupport` (`online.tex`, Lemma OA.5(a), `\ref{limit-matching}`). -/
def IsAsymWildTypeSelectedProfile (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (τ₁ τ₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ F₁.halfOpenSupport, τ₁ x ∈ G.halfOpenSupport) ∧
    (∀ y ∈ F₂.halfOpenSupport, τ₂ y ∈ G.halfOpenSupport) ∧
    (∀ c ∈ Ioo (0 : ℝ) 1, ∃ σ₁ σ₂, IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂) ∧
    (∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
      (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
      (∀ x ∈ F₁.interiorInterval,
        Tendsto (fun c ↦ σ₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (τ₁ x)))) ∧
        (∀ y ∈ F₂.interiorInterval,
          Tendsto (fun c ↦ σ₂ c y) (𝓝[<] (1 : ℝ)) (𝓝 (ENNReal.ofReal (τ₂ y)))))

/-- A pair of extended strategies $(\sigma_1, \sigma_2)$ (`ℝ → ℝ≥0∞`) is **selected in $[0, \infty]$
by the common wild-type refinement** if every $c \in (0, 1)$ admits a $c$-perturbed equilibrium and
for every family $(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria, $\sigma_{i,c}$
converges pointwise on `Fᵢ.interiorInterval` to $\sigma_i$ in the topology of $[0, \infty]$
(`ℝ≥0∞`, covering both interior limits and Case (a) where $\sigma_1 \equiv G.\mathrm{tMax}$ on
`F₁.interiorInterval` when $\bar\theta_2 = \infty$). -/
def IsAsymWildTypeSelectedExtendedProfile (G : EscalationTech) (F₁ F₂ : RegularValueDist)
    (σ₁ σ₂ : ℝ → ℝ≥0∞) : Prop :=
  (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
    (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
      (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
      (∀ x ∈ F₁.interiorInterval, Tendsto (fun c ↦ s₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (σ₁ x))) ∧
        (∀ y ∈ F₂.interiorInterval, Tendsto (fun c ↦ s₂ c y) (𝓝[<] (1 : ℝ)) (𝓝 (σ₂ y))))

/-- **Selected asymmetric probability of peace** $q_G[F_1, F_2]$ in the interior regime
(`online.tex`, Online Appendix OA), evaluated directly on the game's product probability space
$(F_1 \otimes F_2) \otimes G$ at the selected extended strategy pair. -/
def asymPeaceProb (G : EscalationTech) (F₁ F₂ : RegularValueDist) : ℝ :=
  strategyPeaceProb G F₁.μ F₂.μ
    (asymSelectedExtendedStrategy₁ G F₁ F₂) (asymSelectedExtendedStrategy₂ G F₁ F₂)

end

end Escalation
