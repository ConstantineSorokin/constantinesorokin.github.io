/-
Copyright (c) 2026 Constantine Sorokin and Eyal Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Eyal Winter
-/
import Escalation.Defs
import Escalation.Defs.Examples
import Escalation.Defs.LocalOnesided
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

/-!
# Paper Interface — Manuscript and Online Appendix Specification Surface

Human-readable and semantic-audit specification surface for *Informational Effects in Conflict
Escalation* (`current version/main.tex` and `current version/online.tex`, Sorokin & Winter,
December 5, 2026), organized in manuscript and online-appendix order:

- **Section 2.2 (`\ref{sec:outcomes}`, `main.tex`):** Foundational bridges for symmetric wild-type
  peace limits (`symmetricPeaceIsLimitSpec`) and distributional inequality versus quantile
  separation (`nontrivialComparisonIffNeSpec`);
- **Section 2.3 (`\ref{sec:results}`, `main.tex`):** Theorems 1–3 (`\ref{thm:info}`,
  `\ref{thm:global-peace}`, `\ref{onesided}`);
- **Section 3.1 (`\ref{sec:equilibrium}`, `main.tex`):** Proposition 1 (`\ref{prop:equilibrium}`)
  and Observation 1 (`\ref{indie}`);
- **Section 4 (`\ref{sec:implications}`, `main.tex`):** Proposition 2 (`\ref{prop:asym-welfare}`),
  Proposition 3 (`\ref{FOD}` / `\ref{fod-welfare}`: part (i), named part (ii), combined statement,
  and existential consequence), and Corollary 1 (`\ref{cor:noinfo}`);
- **Appendix A (`\ref{app:equilibrium}`, `main.tex`):** Lemmas 1–4 (`\ref{wild-type-uniqueness}`,
  `\ref{FOC}`, `\ref{limit-matching}`, `\ref{disaster-formula}`);
- **Appendix B (`\ref{app:symmetric}`, `main.tex`):** Lemma 5 (`\ref{lem:integrated-quantile}`);
- **Online Appendix OA (`\ref{app:oa}`, `online.tex`):** Lemma OA.2 (`\ref{lem:tail-criterion}`),
  Proposition OA.3 (`\ref{prop:selection}` / `\ref{cor:tail-classification}`), and Remark OA.4
  (`\ref{rem:finite-c}`);
- **Online Appendix OC (`\ref{app:baseline}`, `online.tex`):** Proposition OC.1
  (`\ref{prop:sufficient}`);
- **Online Appendix OD (`\ref{app:exposure}`, `online.tex`):** Inequality (OD.1)
  (`\eqref{mps-dcx}`), Proposition OD.1 (`\ref{cor:asym-exposure}`), Lemma OD.2
  (`\ref{onesided-half}`), and Remark OD.3 (`\ref{rem:onesided-reverse}`, general statement and
  named uniform-polynomial witness);
- **Online Appendix OE (`\ref{app:oe}`, `online.tex`):** Propositions OE.1–OE.2 (`\ref{maxminsp}`,
  `\ref{cor:noinfo-general}`).

**Intentional exclusions (Online Appendix OF, `\ref{app:numerics}`):**
Internal proof-step Lemmas OA.1
(`\ref{lem:regularity}`), OB.1 (`\ref{lem:local-domination}`), and OB.2
(`\ref{lem:path-differentiability}`); the mixed-strategy no-information benchmark; unnumbered
prose claims in Section 3.2 and Online Appendices OC–OE; and numerical values, tables, and figures.

Every specification is stated as a standalone transparent `Prop` importing *only*
`Escalation.Defs*` and Mathlib primitives (zero proof modules, zero implementation-only binders).
-/

namespace Escalation

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-!
## Section 2.2: Outcomes, Selection, and Comparison Bridges (`\ref{sec:outcomes}`, `main.tex`)
-/

/-- **Symmetric peace-limit bridge** (`main.tex`, Section 2.2, `\ref{sec:outcomes}`; proved from
Lemmas 3 and 4 in Appendix A): for any $F$ and $G$ satisfying Assumption 1 and any family
$(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria of the symmetric game $(F, F)$, the
perturbed probabilities of peace $q_c[F, F]$ converge as $c \uparrow 1$ to the selected symmetric
probability of peace $q_G[F]$ (`peaceProb G F`). -/
def symmetricPeaceIsLimitSpec : Prop :=
  ∀ (F : RegularValueDist) (G : EscalationTech) (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
    (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F F c (σ₁ c) (σ₂ c)) →
    Tendsto (fun c ↦ perturbedStrategyPeaceProb G F.μ F.μ c (σ₁ c) (σ₂ c))
      (𝓝[<] (1 : ℝ)) (𝓝 (peaceProb G F))

/-- **Distributional inequality vs. quantile-separation bridge** (`main.tex`, Sections 2.3 and 4.3;
`online.tex`, Online Appendices OA and OD): for any Borel probability measures $\mu_0, \mu_1$ on
$\mathbb R$, their lower quantile functions differ on a set of positive Lebesgue measure in $(0, 1)$
(`IsNontrivialComparison μ₀ μ₁`) if and only if $\mu_0 \ne \mu_1$. -/
def nontrivialComparisonIffNeSpec : Prop :=
  ∀ (μ₀ μ₁ : Measure ℝ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁],
    IsNontrivialComparison μ₀ μ₁ ↔ μ₀ ≠ μ₁

/-!
## Section 2.3: The Three Main Theorems (`\ref{sec:results}`, `main.tex`)
-/

/-- **Theorem 1** (`\ref{thm:info}`, aliases `\ref{mps}`, `\ref{welfare}`, Better information
promotes peace and welfare; `main.tex`, Section 2.3, proved in Appendix B):
Suppose $F^0$ and $F^1$ satisfy Assumption 1(a) and $F^1$ is a mean-preserving spread of $F^0$.
Then for every escalation technology $G$:
1. **(i) Peace rises:** $q_G[F^1] \ge q_G[F^0]$;
2. **(ii) Each party's utility rises:** $\overline U_G[F^1] \ge \overline U_G[F^0]$.
Both inequalities are strict if $F^1 \ne F^0$. -/
def thmInformationPeaceAndWelfareSpec : Prop :=
  ∀ (F₀ F₁ : RegularValueDist) (G : EscalationTech),
    IsMeanPreservingSpread F₀.μ F₁.μ →
      peaceProb G F₀ ≤ peaceProb G F₁ ∧
        exAnteUtility G F₀ ≤ exAnteUtility G F₁ ∧
        (F₀.μ ≠ F₁.μ →
          peaceProb G F₀ < peaceProb G F₁ ∧ exAnteUtility G F₀ < exAnteUtility G F₁)

/-- **Theorem 2** (`\ref{thm:global-peace}`, Unequal improvements from a common baseline;
`main.tex`, Section 2.3, proved in Appendix C):
Suppose $F_0, F_1, F_2$ and $G$ satisfy Assumption 1, $F_0$ satisfies Assumption 2
(`\ref{ass:shape}`, `HasConvexBaselineExposure F₀`), and $F_1, F_2$ are mean-preserving spreads of
$F_0$. Then every $c \in (0, 1)$ admits a $c$-perturbed equilibrium, and for every family
$(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria with peace probabilities
$q_c = q_c[F_1, F_2]$:
1. $\liminf_{c \uparrow 1} q_c \ge q_G[F_0]$ (in both $\mathbb R$ and `EReal`), strictly if
   $F_1 \ne F_0$ or $F_2 \ne F_0$;
2. whenever a selected extended equilibrium $(p_1, p_2)$ exists
   (`IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂`), $q_c$ converges as $c \uparrow 1$ to
   $q_{\mathrm{sel}} = \mathrm{strategyPeaceProb}\,G\,F_1.\mu\,F_2.\mu\,p_1\,p_2$, and
   $q_{\mathrm{sel}} \ge q_G[F_0]$, strictly if $F_1 \ne F_0$ or $F_2 \ne F_0$. -/
def thmGlobalPeaceSpec : Prop :=
  ∀ (F₀ F₁ F₂ : RegularValueDist) (G : EscalationTech),
    HasConvexBaselineExposure F₀ →
      IsMeanPreservingSpread F₀.μ F₁.μ →
      IsMeanPreservingSpread F₀.μ F₂.μ →
      (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
        ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
          (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
          let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
          peaceProb G F₀ ≤ Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
            ((peaceProb G F₀ : EReal) ≤
              Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))) ∧
            ((F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
              peaceProb G F₀ < Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
                (peaceProb G F₀ : EReal) <
                  Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))) ∧
            (∀ p₁ p₂ : ℝ → ℝ≥0∞,
              IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
              let q_sel := strategyPeaceProb G F₁.μ F₂.μ p₁ p₂
              Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 q_sel) ∧
                peaceProb G F₀ ≤ q_sel ∧
                ((F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) → peaceProb G F₀ < q_sel))

/-- **Theorem 3** (`\ref{onesided}`, Local improvements and reversals; `main.tex`, Section 2.3,
proved in Appendix D):
1. **(i) At symmetry, a small one-sided improvement promotes peace:**
   Under Assumption 3 (`\ref{ass:onesided-regularity}`, `IsLocalOnesidedDirection F δ`), suppose
   that for all sufficiently small $\eta > 0$, $F_\eta$ (`perturbedDensityMeasure F δ η`) is a
   probability distribution, a mean-preserving spread of $F$, and $F_\eta \ne F$. Then there exists
   $\bar\eta > 0$ such that for every $\eta \in (0, \bar\eta)$, $F_\eta$ satisfies Assumption 1(a)
   with support endpoints $(\underline\theta, \bar\theta)$, $(F_\eta, F)$ has comparable upper
   tails and selects an interior equilibrium, and $q_G[F_\eta, F] > q_G[F]$ across all escalation
   technologies $G$.
2. **(ii) Away from symmetry, a small one-sided improvement can lower peace:**
   There exist a nonnegative integrable prior benefit distribution $\mu_{\mathrm{prior}}$, regular
   distributions $F_{1,*} \ne F_2$ induced by Markov signals $\kappa_*, \kappa_2$ about benefits
   drawn from $\mu_{\mathrm{prior}}$, and a family of signals $h \mapsto (F_{1,h}, \kappa_h)$ for
   party 1 ($h \in (0, \bar h)$) such that each $\kappa_h$ is more informative than $\kappa_*$ in
   Blackwell's sense, $|f_1^h - f_1| \le C h f_1$ on $(\underline\theta_1, \bar\theta_1)$ (with
   uniform CDF convergence), and the selected equilibria exist and satisfy
   $q_G[F_{1,h}, F_2] < q_G[F_{1,*}, F_2]$ across all escalation technologies $G$. -/
def thmLocalOnesidedAndReversalSpec : Prop :=
  (∀ (F : RegularValueDist) (δ : ℝ → ℝ),
    IsLocalOnesidedDirection F δ →
      (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          μ_η ≠ F.μ) →
      ∃ ηBar > 0, ∀ η ∈ Ioo (0 : ℝ) ηBar,
        (∃ F_η : RegularValueDist,
          F_η.μ = perturbedDensityMeasure F δ η ∧
            F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
            EqOn F_η.f (fun x ↦ F.f x + η * δ x) F.interiorInterval) ∧
          ∀ (F_η : RegularValueDist) (G : EscalationTech),
            F_η.μ = perturbedDensityMeasure F δ η →
            HasComparableUpperTails F_η F ∧
              IsAsymWildTypeSelectedProfile G F_η F
                (asymSelectedPhysicalStrategy₁ G F_η F)
                (asymSelectedPhysicalStrategy₂ G F_η F) ∧
              (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                  (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
              peaceProb G F < asymPeaceProb G F_η F) ∧
    ∃ (μ_prior : Measure ℝ) (F₂ F₁_start : RegularValueDist)
      (κ₂ κ_start : ProbabilityTheory.Kernel ℝ ℝ)
      (F₁_imp : ℝ → RegularValueDist) (κ_imp : ℝ → ProbabilityTheory.Kernel ℝ ℝ)
      (hBar : ℝ),
      IsProbabilityMeasure μ_prior ∧
        μ_prior (Ici (0 : ℝ))ᶜ = 0 ∧
        Integrable (fun x : ℝ ↦ x) μ_prior ∧
        0 < hBar ∧
        F₁_start.μ ≠ F₂.μ ∧
        InducesPosteriorValueDist μ_prior κ₂ F₂ ∧
        InducesPosteriorValueDist μ_prior κ_start F₁_start ∧
        HasComparableUpperTails F₁_start F₂ ∧
        (∃ C > 0, ∀ h ∈ Ioo (0 : ℝ) hBar, ∀ x ∈ F₁_start.interiorInterval,
          |(F₁_imp h).f x - F₁_start.f x| ≤ C * h * F₁_start.f x) ∧
        (∀ ε > 0, ∃ δ₀ > 0, ∀ h ∈ Ioo (0 : ℝ) δ₀, ∀ x : ℝ,
          |(F₁_imp h).cdfFn x - F₁_start.cdfFn x| < ε) ∧
        ∀ h ∈ Ioo (0 : ℝ) hBar,
          (F₁_imp h).θMin = F₁_start.θMin ∧
            InducesPosteriorValueDist μ_prior (κ_imp h) (F₁_imp h) ∧
            IsBlackwellMoreInformative μ_prior (κ_imp h) κ_start ∧
            IsMeanPreservingSpread F₁_start.μ (F₁_imp h).μ ∧
            (F₁_imp h).μ ≠ F₁_start.μ ∧
            IsNontrivialComparison F₁_start.μ (F₁_imp h).μ ∧
            HasComparableUpperTails (F₁_imp h) F₂ ∧
            ∀ G : EscalationTech,
              IsAsymWildTypeSelectedProfile G (F₁_imp h) F₂
                (asymSelectedPhysicalStrategy₁ G (F₁_imp h) F₂)
                (asymSelectedPhysicalStrategy₂ G (F₁_imp h) F₂) ∧
                IsAsymWildTypeSelectedProfile G F₁_start F₂
                  (asymSelectedPhysicalStrategy₁ G F₁_start F₂)
                  (asymSelectedPhysicalStrategy₂ G F₁_start F₂) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1,
                    IsAsymPerturbedEquilibrium G (F₁_imp h) F₂ c (s₁ c) (s₂ c)) →
                  Tendsto
                    (fun c ↦ perturbedStrategyPeaceProb G (F₁_imp h).μ F₂.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G (F₁_imp h) F₂))) ∧
                (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1,
                    IsAsymPerturbedEquilibrium G F₁_start F₂ c (s₁ c) (s₂ c)) →
                  Tendsto
                    (fun c ↦ perturbedStrategyPeaceProb G F₁_start.μ F₂.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F₁_start F₂))) ∧
                asymPeaceProb G (F₁_imp h) F₂ < asymPeaceProb G F₁_start F₂

/-!
## Section 3.1: Selection and Concession Behavior (`\ref{sec:equilibrium}`, `main.tex`)
-/

/-- **Proposition 1** (`\ref{prop:equilibrium}`, Equilibrium and selection; `main.tex`, Section 3.1,
proved in Appendix A via Lemmas 1 and 2):
Let $F_1, F_2$, and $G$ satisfy Assumption 1 (`\ref{ass:regularity}`).
1. **(a) Perturbed equilibrium in type coordinates and lowest-type normalization:**
   For every $c \in (0, 1)$, there exist a canonical lowest-type-zero perturbed equilibrium
   $(\sigma_1, \sigma_2)$ (`\sigma_i(\underline\theta_i) = 0`), cutoff types
   $\theta_{0,i} \in [\underline\theta_i, \bar\theta_i)$ with
   $\theta_{0,1} = \underline\theta_1 \lor \theta_{0,2} = \underline\theta_2$, and a common positive
   supremum $0 < \bar a_c < \bar T$ such that:
   - every equilibrium $(s_1, s_2)$ of the $c$-perturbed game (`IsAsymPerturbedEquilibrium`,
     which exempts the probability-zero lowest types $\underline\theta_i$ from optimality) agrees
     with $(\sigma_1, \sigma_2)$ on `F₁.posSupportInterval × F₂.posSupportInterval`, has canonical
     lowest-type-zero normalization `(Function.update s₁ F₁.θMin 0, Function.update s₂ F₂.θMin 0)`
     that is also an equilibrium with identical peace probability and ex-ante utilities, satisfies
     $s_i < \bar T$ on `Fᵢ.posSupportInterval`, has at most one party conceding immediately with
     positive probability, and has common ordinary-type supremum $\bar a_c$;
   - for the canonical representative $(\sigma_1, \sigma_2)$, $\sigma_i < \bar T$ on all of
     `Fᵢ.supportInterval`, $\sigma_i = 0$ on $[\underline\theta_i, \theta_{0,i}]$, $\sigma_i > 0$
     above $\theta_{0,i}$ in `Fᵢ.supportInterval`, $\sigma_i$ (and its `ℝ`-valued physical level)
     is continuous on `Fᵢ.supportInterval` and strictly increasing on
     $\{x \in F_i.\mathrm{supportInterval} \mid \theta_{0,i} \le x\}$, and both `supportInterval`
     and `halfOpenSupport` have supremum $\bar a_c$.
2. **(b) Symmetric wild-type selection and boundary bridge ($F_1 = F_2 = F$):**
   For every $c \in (0, 1)$, `IsPerturbedEquilibrium G F c` (best responses on the closed
   `F.supportInterval`) is equivalent to `IsAsymPerturbedEquilibrium G F F c` with action zero at
   $\underline\theta$, and normalizing any `IsAsymPerturbedEquilibrium G F F c` at
   $\underline\theta$ yields an `IsPerturbedEquilibrium G F c`. As $c \uparrow 1$, arbitrary
   `IsAsymPerturbedEquilibrium G F F c` families converge on $(\underline\theta, \bar\theta)$
   (`IsAsymWildTypeSelectedProfile`) and lowest-type-zero families converge on
   $[\underline\theta, \bar\theta)$ (`IsWildTypeSelectedStrategy`) to the symmetric strategy $\tau$
   (`selectedPhysicalStrategy G F`), which is continuous and strictly increasing on
   $[\underline\theta, \bar\theta)$ onto $[0, \bar T)$ with $\tau(\underline\theta) = 0$,
   $\tau(x) \uparrow \bar T$ as $x \uparrow \bar\theta$, and a global interim best response, in
   the game without wild types (`unperturbedInterimPayoff`), for every
   $\theta \in [\underline\theta, \bar\theta)$. -/
def propEquilibriumAndSelectionSpec : Prop :=
  (∀ (F₁ F₂ : RegularValueDist) (G : EscalationTech) (c : ℝ),
    c ∈ Ioo (0 : ℝ) 1 →
      ∃ (σ₁ σ₂ : ℝ → ℝ≥0∞) (θ₀₁ θ₀₂ : ℝ) (aTop : ℝ≥0∞),
        IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂ ∧
          σ₁ F₁.θMin = 0 ∧ σ₂ F₂.θMin = 0 ∧
          θ₀₁ ∈ F₁.halfOpenSupport ∧ θ₀₂ ∈ F₂.halfOpenSupport ∧
          (θ₀₁ = F₁.θMin ∨ θ₀₂ = F₂.θMin) ∧
          0 < aTop ∧ aTop < G.tMax ∧
          (∀ s₁ s₂ : ℝ → ℝ≥0∞, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂ →
            EqOn s₁ σ₁ F₁.posSupportInterval ∧ EqOn s₂ σ₂ F₂.posSupportInterval ∧
              IsAsymPerturbedEquilibrium G F₁ F₂ c
                (Function.update s₁ F₁.θMin 0) (Function.update s₂ F₂.θMin 0) ∧
              EqOn (Function.update s₁ F₁.θMin 0) σ₁ F₁.supportInterval ∧
              EqOn (Function.update s₂ F₂.θMin 0) σ₂ F₂.supportInterval ∧
              perturbedStrategyPeaceProb G F₁.μ F₂.μ c s₁ s₂ =
                perturbedStrategyPeaceProb G F₁.μ F₂.μ c σ₁ σ₂ ∧
              strategyExAnteUtility G F₁.μ F₂.μ s₁ s₂ =
                strategyExAnteUtility G F₁.μ F₂.μ σ₁ σ₂ ∧
              strategyExAnteUtility G F₂.μ F₁.μ s₂ s₁ =
                strategyExAnteUtility G F₂.μ F₁.μ σ₂ σ₁ ∧
              (∀ x ∈ F₁.posSupportInterval, s₁ x < G.tMax) ∧
              (∀ y ∈ F₂.posSupportInterval, s₂ y < G.tMax) ∧
              (F₁.μ {x | s₁ x = 0} = 0 ∨ F₂.μ {y | s₂ y = 0} = 0) ∧
              sSup (s₁ '' F₁.posSupportInterval) = aTop ∧
              sSup (s₂ '' F₂.posSupportInterval) = aTop) ∧
          (∀ x ∈ F₁.supportInterval, σ₁ x < G.tMax) ∧
          (∀ y ∈ F₂.supportInterval, σ₂ y < G.tMax) ∧
          (∀ x ∈ Icc F₁.θMin θ₀₁, σ₁ x = 0) ∧
          (∀ y ∈ Icc F₂.θMin θ₀₂, σ₂ y = 0) ∧
          (∀ x ∈ F₁.supportInterval, θ₀₁ < x → 0 < σ₁ x) ∧
          (∀ y ∈ F₂.supportInterval, θ₀₂ < y → 0 < σ₂ y) ∧
          ContinuousOn σ₁ F₁.supportInterval ∧
          ContinuousOn σ₂ F₂.supportInterval ∧
          ContinuousOn (fun x ↦ (σ₁ x).toReal) F₁.supportInterval ∧
          ContinuousOn (fun y ↦ (σ₂ y).toReal) F₂.supportInterval ∧
          StrictMonoOn σ₁ {x ∈ F₁.supportInterval | θ₀₁ ≤ x} ∧
          StrictMonoOn σ₂ {y ∈ F₂.supportInterval | θ₀₂ ≤ y} ∧
          StrictMonoOn (fun x ↦ (σ₁ x).toReal) {x ∈ F₁.supportInterval | θ₀₁ ≤ x} ∧
          StrictMonoOn (fun y ↦ (σ₂ y).toReal) {y ∈ F₂.supportInterval | θ₀₂ ≤ y} ∧
          (F₁.μ {x | σ₁ x = 0} = 0 ∨ F₂.μ {y | σ₂ y = 0} = 0) ∧
          sSup (σ₁ '' F₁.supportInterval) = aTop ∧
          sSup (σ₂ '' F₂.supportInterval) = aTop ∧
          sSup (σ₁ '' F₁.halfOpenSupport) = aTop ∧
          sSup (σ₂ '' F₂.halfOpenSupport) = aTop) ∧
    ∀ (F : RegularValueDist) (G : EscalationTech),
      let τ := selectedPhysicalStrategy G F
      let σ := selectedExtendedStrategy G F
      (∀ c ∈ Ioo (0 : ℝ) 1, ∀ s₁ s₂ : ℝ → ℝ≥0∞,
        (IsPerturbedEquilibrium G F c s₁ s₂ ↔
          IsAsymPerturbedEquilibrium G F F c s₁ s₂ ∧ s₁ F.θMin = 0 ∧ s₂ F.θMin = 0) ∧
          (IsAsymPerturbedEquilibrium G F F c s₁ s₂ →
            EqOn s₁ s₂ F.posSupportInterval ∧
              IsPerturbedEquilibrium G F c
                (Function.update s₁ F.θMin 0) (Function.update s₂ F.θMin 0))) ∧
        IsWildTypeSelectedStrategy G F τ ∧
        IsAsymWildTypeSelectedProfile G F F τ τ ∧
        ContinuousOn τ F.halfOpenSupport ∧
        StrictMonoOn τ F.halfOpenSupport ∧
        SurjOn τ F.halfOpenSupport G.halfOpenSupport ∧
        τ F.θMin = 0 ∧
        (F.θMax < ⊤ →
          Tendsto (fun x ↦ ENNReal.ofReal (τ x)) (𝓝[<] F.θMax.toReal) (𝓝 G.tMax)) ∧
        (F.θMax = ⊤ →
          Tendsto (fun x ↦ ENNReal.ofReal (τ x)) atTop (𝓝 G.tMax)) ∧
        (∀ θ ∈ F.halfOpenSupport, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F θ a σ ≤ unperturbedInterimPayoff G F θ (σ θ) σ)

/-- **Observation 1** (`\ref{indie}`, quantile formula `\eqref{peace1}`, Neutrality of the
escalation technology; `main.tex`, Section 3.1, proved in Appendix A):
For any posterior-value distribution $F$ satisfying Assumption 1(a), the selected symmetric
equilibrium probability of peace $q_G[F]$ equals the quantile functional $q[F]$
(`quantilePeaceProb F.μ`), and neither $q_G[F]$ nor each party's utility $\overline U_G[F]$ depends
on the escalation technology $G$ across all $0 < \bar T \le \infty$. -/
def obsTechnologyNeutralitySpec : Prop :=
  ∀ (F : RegularValueDist) (G₁ G₂ : EscalationTech),
    peaceProb G₁ F = quantilePeaceProb F.μ ∧
      peaceProb G₁ F = peaceProb G₂ F ∧
      exAnteUtility G₁ F = exAnteUtility G₂ F

/-!
## Section 4: Economic Implications and Limits (`\ref{sec:implications}`, `main.tex`)
-/

/-- **Proposition 2** (`\ref{prop:asym-welfare}`, One-sided information can lower welfare;
`main.tex`, Section 4.1, proved in Appendix E):
There exist a baseline distribution $F_0$ satisfying Assumptions 1(a) and 2 (`\ref{ass:shape}`,
`HasConvexBaselineExposure F₀`) and a mean-preserving spread $F_1 \ne F_0$ of $F_0$ satisfying
Assumption 1(a) such that, for every escalation technology $G$, moving from $(F_0, F_0)$ to
$(F_1, F_0)$ selects an extended equilibrium $(p_1, p_2)$ with probability of peace
$1 > q_G[F_0]$ (and $q_c[F_1, F_0] \to 1$), while strictly lowering aggregate welfare and party 2's
utility across every measurable selected profile. -/
def propAsymWelfareCanFallSpec : Prop :=
  ∃ (F₀ F₁ : RegularValueDist),
    HasConvexBaselineExposure F₀ ∧
      IsMeanPreservingSpread F₀.μ F₁.μ ∧
      F₀.μ ≠ F₁.μ ∧
      IsNontrivialComparison F₀.μ F₁.μ ∧
      ∀ G : EscalationTech,
        let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₀
        let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
        IsAsymWildTypeSelectedExtendedProfile G F₁ F₀ σ₁_exit σ₂_exit ∧
          (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
            unperturbedInterimPayoff G F₀ θ₁ a σ₂_exit ≤
              unperturbedInterimPayoff G F₀ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
          (∀ θ₂ ∈ F₀.interiorInterval, ∀ a : ℝ≥0∞,
            unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
              unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
          strategyPeaceProb G F₁.μ F₀.μ σ₁_exit σ₂_exit = 1 ∧
          peaceProb G F₀ < 1 ∧
          (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
            (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₀ c (s₁ c) (s₂ c)) →
            Tendsto (fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₀.μ c (s₁ c) (s₂ c))
              (𝓝[<] (1 : ℝ)) (𝓝 1)) ∧
          (∀ p₁ p₂ : ℝ → ℝ≥0∞,
            IsAsymWildTypeSelectedExtendedProfile G F₁ F₀ p₁ p₂ →
            Measurable p₁ → Measurable p₂ →
            strategyPeaceProb G F₁.μ F₀.μ p₁ p₂ = 1 ∧
              strategyExAnteUtility G F₀.μ F₁.μ p₂ p₁ < exAnteUtility G F₀ ∧
              strategyExAnteUtility G F₁.μ F₀.μ p₁ p₂ +
                strategyExAnteUtility G F₀.μ F₁.μ p₂ p₁ < 2 * exAnteUtility G F₀) ∧
          strategyExAnteUtility G F₀.μ F₁.μ σ₂_exit σ₁_exit < exAnteUtility G F₀ ∧
          strategyExAnteUtility G F₁.μ F₀.μ σ₁_exit σ₂_exit +
            strategyExAnteUtility G F₀.μ F₁.μ σ₂_exit σ₁_exit < 2 * exAnteUtility G F₀

/-- **Proposition 3(i)** (`\ref{FOD}`, Higher stakes — first-order dominance lowers peace;
`main.tex`, Section 4.2, proved in Appendix E):
If $F^0$ and $F^1$ satisfy Assumption 1(a) and $F^1$ first-order stochastically dominates $F^0$,
then $q_G[F^1] \le q_G[F^0]$ for every escalation technology $G$, strictly if $F^1 \ne F^0$. -/
def propHigherStakesLowerPeaceSpec : Prop :=
  ∀ (F₀ F₁ : RegularValueDist) (G : EscalationTech),
    FOSD F₀.μ F₁.μ →
      peaceProb G F₁ ≤ peaceProb G F₀ ∧
        (F₀.μ ≠ F₁.μ → peaceProb G F₁ < peaceProb G F₀)

/-- **Proposition 3(ii)** (`\ref{FOD}`, alias `\ref{fod-welfare}`, Higher stakes — named
distributions on $[0, 1]$; `main.tex`, Section 4.2, proved in Appendix E):
For $F^0(x) = x$ (`uniformZeroOne`) and $F^1(x) = x^2$ (`quadraticZeroOne`) on $[0, 1]$, $F^1$
strictly first-order stochastically dominates $F^0$, and for every escalation technology $G$, both
the probability of peace and each party's utility are strictly lower under $F^1$. -/
def propHigherStakesExampleSpec : Prop :=
  FOSD uniformZeroOne.μ quadraticZeroOne.μ ∧
    uniformZeroOne.μ ≠ quadraticZeroOne.μ ∧
    IsNontrivialComparison uniformZeroOne.μ quadraticZeroOne.μ ∧
    ∀ G : EscalationTech,
      peaceProb G quadraticZeroOne < peaceProb G uniformZeroOne ∧
        exAnteUtility G quadraticZeroOne < exAnteUtility G uniformZeroOne

/-- **Proposition 3** (`\ref{FOD}`, alias `\ref{fod-welfare}`, Higher stakes; `main.tex`,
Section 4.2, proved in Appendix E): combined statement of parts (i) and (ii). -/
def propHigherStakesSpec : Prop :=
  propHigherStakesLowerPeaceSpec ∧ propHigherStakesExampleSpec

/-- **Proposition 3(ii) (existential consequence)** (`\ref{FOD}`, alias `\ref{fod-welfare}`, Higher
stakes can lower utility; `main.tex`, Section 4.2, proved in Appendix E):
There exist regular posterior-value distributions $F^0, F^1$ such that $F^1$ strictly first-order
stochastically dominates $F^0$, yet for every escalation technology $G$, both the probability of
peace and each party's utility are strictly lower under $F^1$. -/
def propHigherStakesCanLowerWelfareSpec : Prop :=
  ∃ (F₀ F₁ : RegularValueDist),
    FOSD F₀.μ F₁.μ ∧ F₀.μ ≠ F₁.μ ∧ IsNontrivialComparison F₀.μ F₁.μ ∧
      ∀ G : EscalationTech,
        exAnteUtility G F₁ < exAnteUtility G F₀ ∧ peaceProb G F₁ < peaceProb G F₀

/-- **Corollary 1** (`\ref{cor:noinfo}`, Any information beats none; `main.tex`, Section 4.3,
proved in Appendix C):
Let $F_1, F_2$, and $G$ satisfy Assumption 1, and suppose $F_1$ and $F_2$ have the same mean $\mu$.
Then every $c \in (0, 1)$ admits a $c$-perturbed equilibrium, and for every family
$(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria:
$$\liminf_{c \uparrow 1} q_c[F_1, F_2] > \frac{2}{2 + \mu}.$$ -/
def corAnyInfoBeatsNoneEqualMeansSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist) (G : EscalationTech),
    F₁.mean = F₂.mean →
      (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
        ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
          (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
          let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
          2 / (2 + F₁.mean) < Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
            ((2 / (2 + F₁.mean) : ℝ) : EReal) <
              Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))

/-!
## Appendix A: Equilibrium Foundations (`\ref{app:equilibrium}`, `main.tex`)
-/

/-- **Lemma 1** (`\ref{wild-type-uniqueness}`, eq. `\eqref{wild-type-matching}`, Characterization of
the perturbed equilibrium; `main.tex`, Appendix A; the proof is completed in `online.tex`,
Online Appendix OA: differentiability in Step 2 and Step 3):
For any $c \in (0, 1)$, escalation technology $G$, and posterior-value distributions $F_1, F_2$
satisfying Assumption 1(a) with quantile functions $Q_1, Q_2$:
1. the $c$-perturbed game has a Borel pure-strategy equilibrium $(\sigma_1, \sigma_2)$ (the
   canonical lowest-type-zero representative), unique on
   `F₁.posSupportInterval × F₂.posSupportInterval` up to the probability-zero lowest types
   $\underline\theta_1, \underline\theta_2$, with $\sigma_i < \bar T$ everywhere on
   `Fᵢ.supportInterval` (and therefore on `Fᵢ.posSupportInterval` for every equilibrium);
2. **(a)–(b)** in rank coordinates $b_i(w) = H_G((\sigma_i(Q_i(w))).\mathrm{toReal})$ on $[0, 1)$,
   both ordinary exposure schedules are continuous with a common positive finite upper endpoint
   $0 < \bar b_c < \infty$ as $w \uparrow 1$, and there exist lowest escalating ranks
   $u_0, v_0 \in [0, 1)$ with $u_0 v_0 = 0$ such that $b_1 = 0$ on $[0, u_0]$, $b_2 = 0$ on
   $[0, v_0]$, and $b_1, b_2$ are strictly increasing above $u_0, v_0$;
3. **(c)** ranks $u \in (u_0, 1)$ and $v \in (v_0, 1)$ concede at the same positive exposure
   ($b_1(u) = b_2(v)$) if and only if
   $\Lambda_{Q_2,c}(v) = \Lambda_{Q_1,c}(u) + C_c(Q_1, Q_2)$ (`\eqref{wild-type-matching}`),
   inducing a continuous strictly increasing bijection $v_c : [u_0, 1] \to [v_0, 1]$ (inverse
   $u_c$) with $b_1'(u) = \frac{c\,Q_2(v_c(u))}{1 - c u}$ and
   $b_2'(v) = \frac{c\,Q_1(u_c(v))}{1 - c v}$;
4. if $Q_1 = Q_2$ on $(0, 1)$, then $C_c(Q_1, Q_2) = 0$, $u_0 = v_0 = 0$, $v_c(u) = u$, and the
   canonical lowest-type-zero equilibrium satisfies $\sigma_1 = \sigma_2$ on `F₁.supportInterval`.
-/
def propPerturbedEquilibriumUniquenessSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist) (G : EscalationTech) (c : ℝ),
    c ∈ Ioo (0 : ℝ) 1 →
      let Q₁ := F₁.quantileFn
      let Q₂ := F₂.quantileFn
      ∃ (σ₁ σ₂ : ℝ → ℝ≥0∞) (u₀ v₀ bTop : ℝ) (v_c u_c : ℝ → ℝ),
        IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁ σ₂ ∧
          (∀ σ₁' σ₂' : ℝ → ℝ≥0∞, IsAsymPerturbedEquilibrium G F₁ F₂ c σ₁' σ₂' →
            EqOn σ₁' σ₁ F₁.posSupportInterval ∧ EqOn σ₂' σ₂ F₂.posSupportInterval) ∧
          (∀ x ∈ F₁.supportInterval, σ₁ x < G.tMax) ∧
          (∀ y ∈ F₂.supportInterval, σ₂ y < G.tMax) ∧
          u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧ 0 < bTop ∧
          (let b₁ := fun u ↦ G.hazardClock (σ₁ (Q₁ u)).toReal
           let b₂ := fun v ↦ G.hazardClock (σ₂ (Q₂ v)).toReal
           ContinuousOn b₁ (Ico 0 1) ∧ ContinuousOn b₂ (Ico 0 1) ∧
             Tendsto b₁ (𝓝[<] 1) (𝓝 bTop) ∧ Tendsto b₂ (𝓝[<] 1) (𝓝 bTop) ∧
             (∀ u ∈ Icc 0 u₀, b₁ u = 0) ∧ (∀ v ∈ Icc 0 v₀, b₂ v = 0) ∧
             StrictMonoOn b₁ (Ico u₀ 1) ∧ StrictMonoOn b₂ (Ico v₀ 1) ∧
             ContinuousOn v_c (Icc u₀ 1) ∧ StrictMonoOn v_c (Icc u₀ 1) ∧
             MapsTo v_c (Icc u₀ 1) (Icc v₀ 1) ∧ MapsTo u_c (Icc v₀ 1) (Icc u₀ 1) ∧
             LeftInvOn u_c v_c (Icc u₀ 1) ∧ RightInvOn u_c v_c (Icc v₀ 1) ∧
             v_c u₀ = v₀ ∧ v_c 1 = 1 ∧
             (∀ u ∈ Ioo u₀ 1, ∀ v ∈ Ioo v₀ 1,
               b₁ u = b₂ v ↔
                 perturbedMatchingIndex Q₂ c v =
                   perturbedMatchingIndex Q₁ c u + perturbedMatchingShift Q₁ Q₂ c) ∧
             (∀ u ∈ Ioo u₀ 1,
               b₁ u = b₂ (v_c u) ∧ DifferentiableAt ℝ b₁ u ∧
                 deriv b₁ u = c * Q₂ (v_c u) / (1 - c * u)) ∧
             (∀ v ∈ Ioo v₀ 1,
               b₂ v = b₁ (u_c v) ∧ DifferentiableAt ℝ b₂ v ∧
                 deriv b₂ v = c * Q₁ (u_c v) / (1 - c * v))) ∧
          (EqOn Q₁ Q₂ (Ioo 0 1) →
            perturbedMatchingShift Q₁ Q₂ c = 0 ∧ u₀ = 0 ∧ v₀ = 0 ∧
              EqOn v_c id (Icc 0 1) ∧ EqOn σ₁ σ₂ F₁.supportInterval)

/-- **Lemma 2** (`\ref{FOC}`, eqs. `\eqref{beta-definition}`, `\eqref{equilibrium-survival}`,
`\eqref{FOC-i}`, Selected symmetric equilibrium; `main.tex`, Appendix A):
Under Assumption 1 (`F : RegularValueDist`, `G : EscalationTech`):
1. `selectedPhysicalStrategy G F` ($\tau = H_G^{-1} \circ \beta_F$) is selected both on
   $[\underline\theta, \bar\theta)$ among lowest-type-zero perturbed equilibria
   (`IsWildTypeSelectedStrategy G F`) and on $(\underline\theta, \bar\theta)$ across all
   `IsAsymPerturbedEquilibrium G F F c` families (`IsAsymWildTypeSelectedProfile G F F τ τ`), and is
   unique on `F.halfOpenSupport`;
2. $\tau(\underline\theta) = 0$, $\tau$ is continuous and strictly increasing on
   $[\underline\theta, \bar\theta)$ onto $[0, \bar T)$ (`SurjOn`), and $\tau(x) \uparrow \bar T$ as
   $x \uparrow \bar\theta$ (both when $\bar\theta < \infty$ and when $\bar\theta = \infty$);
3. $\tau$ is differentiable on $(\underline\theta, \bar\theta)$ and satisfies the first-order
   condition $\lambda_G(\tau(x))\,\tau'(x) = x\,\lambda_F(x)$ (`\eqref{FOC-i}`);
4. on the disaster-hazard clock, $H_G(\tau(x)) = \beta_F(x)$ and
   $S_G(\tau(x)) = \exp(-\beta_F(x))$ (`\eqref{equilibrium-survival}`) for all
   $x \in [\underline\theta, \bar\theta)$;
5. in the unperturbed game, choosing $\tau(\theta)$ is a global interim best response over
   $a \in [0, \infty]$ for every $\theta \in [\underline\theta, \bar\theta)$. -/
def propSelectedSymmetricEquilibriumSpec : Prop :=
  ∀ (F : RegularValueDist) (G : EscalationTech),
    let τ := selectedPhysicalStrategy G F
    let σ := selectedExtendedStrategy G F
    IsWildTypeSelectedStrategy G F τ ∧
      IsAsymWildTypeSelectedProfile G F F τ τ ∧
      (∀ τ' : ℝ → ℝ, IsWildTypeSelectedStrategy G F τ' → EqOn τ' τ F.halfOpenSupport) ∧
      τ F.θMin = 0 ∧
      ContinuousOn τ F.halfOpenSupport ∧
      StrictMonoOn τ F.halfOpenSupport ∧
      SurjOn τ F.halfOpenSupport G.halfOpenSupport ∧
      (F.θMax < ⊤ →
        Tendsto (fun x ↦ ENNReal.ofReal (τ x)) (𝓝[<] F.θMax.toReal) (𝓝 G.tMax)) ∧
      (F.θMax = ⊤ →
        Tendsto (fun x ↦ ENNReal.ofReal (τ x)) atTop (𝓝 G.tMax)) ∧
      (∀ x ∈ F.interiorInterval,
        DifferentiableAt ℝ τ x ∧ G.hazardRate (τ x) * deriv τ x = x * F.hazardRate x) ∧
      (∀ x ∈ F.halfOpenSupport,
        τ x ∈ G.halfOpenSupport ∧
          G.hazardClock (τ x) = plannedExposure F x ∧
          G.survivalFn (τ x) = Real.exp (-plannedExposure F x)) ∧
      (∀ θ ∈ F.halfOpenSupport, ∀ a : ℝ≥0∞,
        unperturbedInterimPayoff G F θ a σ ≤ unperturbedInterimPayoff G F θ (σ θ) σ)

/-- **Lemma 3** (`\ref{limit-matching}`, eqs. `\eqref{kappa-condition}`, `\eqref{eq:tail}`,
`\eqref{limit-matching-eq}`, Selected rank matching and wild-type limits; stated in `main.tex`,
Appendix A; proved in `online.tex`, Online Appendix OA, with Lemma OA.2):
For any $F_1, F_2$ and $G$ satisfying Assumption 1 with $Q_i = F_i.\mathrm{quantileFn}$:
1. **(Sequential convergence to $E_k$, part (a)):** Along any sequence $c_n \in (0, 1)$ with
   $c_n \uparrow 1$ and $C_{c_n} \to k \in \mathbb R$, $k$ is admissible
   (`IsAdmissibleShift Q₁ Q₂ k`), $E_k$ is an equilibrium of the unperturbed game on
   `F₁.interiorInterval × F₂.interiorInterval`, and for every family $(s_{1,c}, s_{2,c})$ of
   $c$-perturbed equilibria, matched ranks on $(u_{0,k}, 1)$, planned exposures on $(0, 1)$,
   physical strategies on `F₁.interiorInterval` and `F₂.interiorInterval`, and probabilities of
   peace converge along $c_n$ to those of $E_k$;
2. **(Comparable-tail criteria and selection of $E_\kappa$, part (a)):**
   `HasConvergentMatchingShift Q₁ Q₂` holds whenever $Q_1 = Q_2$ near $1$ or whenever
   $\bar\theta_1 = \bar\theta_2 < \infty$ with positive finite upper-endpoint density limits; when
   $\bar\theta_1 = \bar\theta_2$, `HasConvergentMatchingShift Q₁ Q₂ ↔ HasComparableUpperTails F₁ F₂`
   (`\eqref{eq:tail}`); and under `HasConvergentMatchingShift Q₁ Q₂`,
   $C_c \to \kappa = \mathrm{matchingShift}\,Q_1\,Q_2$, selecting the unique interior equilibrium
   $E_\kappa$ (`IsAsymWildTypeSelectedProfile`);
3. **(Immediate concession when $C_{c_n} \to +\infty$ or $C_{c_n} \to -\infty$, part (b)):**
   Along any sequence $c_n \in (0, 1)$ with $c_n \uparrow 1$ and $C_{c_n} \to +\infty$, party 2's
   exposure on $(0, 1)$ and physical strategy on $(\underline\theta_2, \bar\theta_2)$ tend to $0$,
   party 1's exposure at rank $u \in (0, 1)$ tends to $\bar\theta_2 \log[1 / (1 - u)]$ (or
   $+\infty$ if $\bar\theta_2 = \infty$) and party 1's physical strategy on
   $(\underline\theta_1, \bar\theta_1)$ tends to `instantExitExtendedStrategy₁` (equal to $\bar T$
   when $\bar\theta_2 = \infty$), $q_{c_n}[F_1, F_2] \to 1$, and the limiting immediate-concession
   profile is an equilibrium on the open interiors; the symmetric conclusions hold with parties 1
   and 2 exchanged when $C_{c_n} \to -\infty$; and $\bar\theta_2 < \bar\theta_1 \implies
   C_c \to +\infty$ while $\bar\theta_1 < \bar\theta_2 \implies C_c \to -\infty$. -/
def lemmaLimitMatchingSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist),
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (∀ (c_seq : ℕ → ℝ) (k : ℝ),
        (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
        Tendsto c_seq atTop (𝓝 1) →
        Tendsto (fun n ↦ perturbedMatchingShift Q₁ Q₂ (c_seq n)) atTop (𝓝 k) →
        IsAdmissibleShift Q₁ Q₂ k ∧
          ∀ G : EscalationTech,
            let u₀ := shiftedLowestRank₁ Q₁ Q₂ k
            let v₀ := shiftedLowestRank₂ Q₁ Q₂ k
            let v := shiftedRankMatch Q₁ Q₂ k
            let b₁ := shiftedExposure₁ Q₁ Q₂ k
            let b₂ := shiftedExposure₂ Q₁ Q₂ k
            let σ₁ := shiftedExtendedStrategy₁ G F₁ F₂ k
            let σ₂ := shiftedExtendedStrategy₂ G F₁ F₂ k
            u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂ ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁ θ₁) σ₂) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁ ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂ θ₂) σ₁) ∧
              ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
                (∀ u ∈ Ioo u₀ 1,
                  Tendsto
                    (fun n ↦ sInf {w ∈ Ioo (0 : ℝ) 1 | s₁ (c_seq n) (Q₁ u) ≤ s₂ (c_seq n) (Q₂ w)})
                    atTop (𝓝 (v u))) ∧
                  (∀ u ∈ Ioo (0 : ℝ) 1,
                    Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal)
                      atTop (𝓝 (b₁ u))) ∧
                  (∀ w ∈ Ioo (0 : ℝ) 1,
                    Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal)
                      atTop (𝓝 (b₂ w))) ∧
                  (∀ x ∈ F₁.interiorInterval,
                    Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 (σ₁ x))) ∧
                  (∀ y ∈ F₂.interiorInterval,
                    Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 (σ₂ y))) ∧
                  Tendsto
                    (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
                      (s₁ (c_seq n)) (s₂ (c_seq n)))
                    atTop (𝓝 (shiftedPeaceProb G F₁ F₂ k))) ∧
      ((∃ δ > 0, EqOn Q₁ Q₂ (Ioo (1 - δ) 1)) → HasConvergentMatchingShift Q₁ Q₂) ∧
      ((∃ θTop : ℝ, F₁.θMax = ENNReal.ofReal θTop ∧ F₂.θMax = ENNReal.ofReal θTop ∧
          (∃ l₁ > 0, Tendsto F₁.f (𝓝[<] θTop) (𝓝 l₁)) ∧
          (∃ l₂ > 0, Tendsto F₂.f (𝓝[<] θTop) (𝓝 l₂))) →
        HasConvergentMatchingShift Q₁ Q₂) ∧
      (F₁.θMax = F₂.θMax → (HasConvergentMatchingShift Q₁ Q₂ ↔ HasComparableUpperTails F₁ F₂)) ∧
      (HasConvergentMatchingShift Q₁ Q₂ →
        Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) (𝓝 (matchingShift Q₁ Q₂)) ∧
          ∀ G : EscalationTech,
            let u₀ := lowestEscalatingRank₁ Q₁ Q₂
            let v₀ := lowestEscalatingRank₂ Q₁ Q₂
            let v := limitRankMatch Q₁ Q₂
            let u_inv := limitRankMatch Q₂ Q₁
            let b₁ := asymLimitExposure₁ Q₁ Q₂
            let b₂ := asymLimitExposure₂ Q₁ Q₂
            let τ₁ := asymSelectedPhysicalStrategy₁ G F₁ F₂
            let τ₂ := asymSelectedPhysicalStrategy₂ G F₁ F₂
            let σ₁ := asymSelectedExtendedStrategy₁ G F₁ F₂
            let σ₂ := asymSelectedExtendedStrategy₂ G F₁ F₂
            u₀ ∈ Ico (0 : ℝ) 1 ∧ v₀ ∈ Ico (0 : ℝ) 1 ∧ u₀ * v₀ = 0 ∧
              (∀ u ∈ Ioo (0 : ℝ) 1,
                (lowerMatchingLimit Q₂ < ((matchingIndex Q₁ u + matchingShift Q₁ Q₂ : ℝ) : EReal) ↔
                  u ∈ Ioo u₀ 1)) ∧
              (∀ u ∈ Ioo u₀ 1,
                v u ∈ Ioo v₀ 1 ∧
                  matchingIndex Q₂ (v u) = matchingIndex Q₁ u + matchingShift Q₁ Q₂ ∧
                  (∀ w ∈ Ioo (0 : ℝ) 1,
                    matchingIndex Q₂ w = matchingIndex Q₁ u + matchingShift Q₁ Q₂ → w = v u)) ∧
              Tendsto v (𝓝[>] u₀) (𝓝 v₀) ∧
              IsAsymWildTypeSelectedProfile G F₁ F₂ τ₁ τ₂ ∧
              (∀ τ₁' τ₂' : ℝ → ℝ, IsAsymWildTypeSelectedProfile G F₁ F₂ τ₁' τ₂' →
                EqOn τ₁' τ₁ F₁.interiorInterval ∧ EqOn τ₂' τ₂ F₂.interiorInterval) ∧
              τ₁ F₁.θMin = 0 ∧ τ₂ F₂.θMin = 0 ∧
              b₁ u₀ = 0 ∧ b₂ v₀ = 0 ∧
              (∀ u ∈ Ioo u₀ 1,
                DifferentiableAt ℝ b₁ u ∧ deriv b₁ u = Q₂ (v u) / (1 - u)) ∧
              (∀ w ∈ Ioo v₀ 1,
                DifferentiableAt ℝ b₂ w ∧ deriv b₂ w = Q₁ (u_inv w) / (1 - w)) ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂ ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁ θ₁) σ₂) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁ ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂ θ₂) σ₁) ∧
              (EqOn Q₁ Q₂ (Ioo 0 1) →
                matchingShift Q₁ Q₂ = 0 ∧ u₀ = 0 ∧ v₀ = 0 ∧ EqOn v id (Ioo 0 1))) ∧
      (∀ (c_seq : ℕ → ℝ) (G : EscalationTech),
        (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
        Tendsto c_seq atTop (𝓝 1) →
        Tendsto (fun n ↦ perturbedMatchingShift Q₁ Q₂ (c_seq n)) atTop atTop →
        let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
        let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
          (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
            unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
              unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
          ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
            (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
            (∀ w ∈ Ioo (0 : ℝ) 1,
              Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop (𝓝 0)) ∧
              (∀ u ∈ Ioo (0 : ℝ) 1,
                (F₂.θMax < ⊤ →
                  Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal)
                    atTop (𝓝 (F₂.θMax.toReal * Real.log (1 / (1 - u))))) ∧
                  (F₂.θMax = ⊤ →
                    Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop atTop)) ∧
              (∀ x ∈ F₁.interiorInterval,
                Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 (σ₁_exit x)) ∧
                  (F₂.θMax = ⊤ → Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 G.tMax))) ∧
              (∀ y ∈ F₂.interiorInterval,
                Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 0)) ∧
              Tendsto
                (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
                  (s₁ (c_seq n)) (s₂ (c_seq n)))
                atTop (𝓝 1)) ∧
      (∀ (c_seq : ℕ → ℝ) (G : EscalationTech),
        (∀ n, c_seq n ∈ Ioo (0 : ℝ) 1) →
        Tendsto c_seq atTop (𝓝 1) →
        Tendsto (fun n ↦ perturbedMatchingShift Q₁ Q₂ (c_seq n)) atTop atBot →
        let σ₁_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
        let σ₂_exit := instantExitExtendedStrategy₁ G F₂ F₁
        (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
          unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
            unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
          (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
            unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
              unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
          ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
            (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (s₁ c) (s₂ c)) →
            (∀ u ∈ Ioo (0 : ℝ) 1,
              Tendsto (fun n ↦ G.hazardClock (s₁ (c_seq n) (Q₁ u)).toReal) atTop (𝓝 0)) ∧
              (∀ w ∈ Ioo (0 : ℝ) 1,
                (F₁.θMax < ⊤ →
                  Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal)
                    atTop (𝓝 (F₁.θMax.toReal * Real.log (1 / (1 - w))))) ∧
                  (F₁.θMax = ⊤ →
                    Tendsto (fun n ↦ G.hazardClock (s₂ (c_seq n) (Q₂ w)).toReal) atTop atTop)) ∧
              (∀ x ∈ F₁.interiorInterval,
                Tendsto (fun n ↦ s₁ (c_seq n) x) atTop (𝓝 0)) ∧
              (∀ y ∈ F₂.interiorInterval,
                Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 (σ₂_exit y)) ∧
                  (F₁.θMax = ⊤ → Tendsto (fun n ↦ s₂ (c_seq n) y) atTop (𝓝 G.tMax))) ∧
              Tendsto
                (fun n ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ (c_seq n)
                  (s₁ (c_seq n)) (s₂ (c_seq n)))
                atTop (𝓝 1)) ∧
      (F₂.θMax < F₁.θMax → Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) atTop) ∧
      (F₁.θMax < F₂.θMax → Tendsto (perturbedMatchingShift Q₁ Q₂) (𝓝[<] (1 : ℝ)) atBot)

/-- **Lemma 4** (`\ref{disaster-formula}`, eqs. `\eqref{disaster-eq}`,
`\eqref{symmetric-disaster-formula}`, Disaster probability under rank matching; `main.tex`,
Appendix A):
For any $F_1, F_2$ satisfying Assumption 1(a), any admissible shift $k \in \mathbb R$
(`IsAdmissibleShift F₁.quantileFn F₂.quantileFn k`), and any escalation technologies $G_1, G_2$:
1. the probability of peace $q_{G_1}(E_k)$ satisfies the disaster formula (`\eqref{disaster-eq}`)
   $$1 - q_{G_1}(E_k) = \int_{u_{0,k}}^1 \psi_{Q_2}(v_k(u)) e^{-\mathcal Z_k(u)}\,du
     = \int_{u_{0,k}}^1 (1 - v_k(u))\,Q_2(v_k(u))\,e^{-\mathcal Z_k(u)}\,du;$$
2. $q_G(E_k)$ does not depend on $G$ ($q_{G_1}(E_k) = q_{G_2}(E_k)$), and coincides with
   `asymPeaceProb G₁ F₁ F₂` when `HasConvergentMatchingShift Q₁ Q₂` and $k = \kappa$;
3. at a symmetric pair ($Q_1 = Q_2$ on $(0, 1)$) with $k = 0$, $q_{G_1}(E_0) = q_{G_1}[F_1]$ and
   $1 - q_{G_1}[F_1] = \int_0^1 (1 - u)\,Q_1(u)\,e^{-\mathcal Z_{Q_1}(u)}\,du$
   (`\eqref{symmetric-disaster-formula}`). -/
def lemmaDisasterFormulaSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist) (k : ℝ),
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
                ∫ u in (0 : ℝ)..1, (1 - u) * Q₁ u * quantileSurvival Q₁ u)

/-!
## Appendix B: The Comparison Lemma and the Symmetric Results (`\ref{app:symmetric}`, `main.tex`)
-/

/-- **Lemma 5** (`\ref{lem:integrated-quantile}`, Integrated-quantile comparison; `main.tex`,
Appendix B):
Let $\mu$ and $\hat\mu$ be Borel probability distributions on $[0, \infty)$ with finite means,
possibly with atoms, whose integrated quantile functions
$M(u) = \int_0^u F^{-1}(v)\,dv$ and $\hat M(u) = \int_0^u \hat F^{-1}(v)\,dv$ satisfy
$M(u) \le \hat M(u)$ for all $u \in [0, 1]$. Then for every continuously differentiable,
decreasing, convex function $\Phi$ on $[0, \infty)$, the first-concession exposure expectations
$\mathbb E[\Phi(Z_F)] = 2\int_0^1 (1 - u)\Phi(\mathcal Z_{F^{-1}}(u))\,du$ are integrable and
satisfy $\mathbb E[\Phi(Z_F)] \ge \mathbb E[\Phi(Z_{\hat F})]$, strictly if $M \ne \hat M$ on
$[0, 1]$ and $\Phi' < 0$ everywhere on $[0, \infty)$ (and agreeing with
$\int \Phi(Z_F)\,d(F \otimes F)$ whenever $F$ satisfies Assumption 1(a)). -/
def lemmaIntegratedQuantileComparisonSpec : Prop :=
  ∀ (μ μ_hat : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_hat],
    μ (Ici (0 : ℝ))ᶜ = 0 →
      μ_hat (Ici (0 : ℝ))ᶜ = 0 →
      Integrable (fun x : ℝ ↦ x) μ →
      Integrable (fun x : ℝ ↦ x) μ_hat →
      (let M := fun u ↦ ∫ v in (0 : ℝ)..u, quantile μ v
       let M_hat := fun u ↦ ∫ v in (0 : ℝ)..u, quantile μ_hat v
       (∀ u ∈ Icc (0 : ℝ) 1, M u ≤ M_hat u) →
         ∀ Φ : ℝ → ℝ, ContDiffOn ℝ 1 Φ (Ici 0) → AntitoneOn Φ (Ici 0) → ConvexOn ℝ (Ici 0) Φ →
           IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ) u))
             (Ioo (0 : ℝ) 1) volume ∧
             IntegrableOn (fun u ↦ (1 - u) * Φ (quantileExposure (quantile μ_hat) u))
               (Ioo (0 : ℝ) 1) volume ∧
             (2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) ≤
               2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)) ∧
             ((∃ u ∈ Icc (0 : ℝ) 1, M u ≠ M_hat u) →
               (∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z < 0) →
               2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ_hat) u) <
                 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)) ∧
             (∀ F : RegularValueDist, F.μ = μ →
               ∫ θ, Φ (firstConcessionExposure F θ) ∂(F.μ.prod F.μ) =
                 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Φ (quantileExposure (quantile μ) u)))

/-!
## Online Appendix OA: Equilibrium Verification and Selection (`\ref{app:oa}`, `online.tex`)
-/

/-- **Lemma OA.2** (`\ref{lem:tail-criterion}`, Comparable upper tails; `online.tex`, Online
Appendix OA):
Let $F_1$ and $F_2$ satisfy Assumption 1(a) with quantile functions $Q_i = F_i^{-1}$. The
top-rank matching integral `\eqref{kappa-condition}` converges absolutely
(`HasConvergentMatchingShift Q₁ Q₂`):
1. when $\bar\theta_1 = \bar\theta_2$, if and only if `\eqref{eq:tail}` holds for some
   $x_0 \in (0, \bar\theta)$ above both medians (`HasComparableUpperTails F₁ F₂`);
2. whenever $Q_1 = Q_2$ near rank $1$; and
3. whenever $\bar\theta_1 = \bar\theta_2 < \infty$ and both densities have positive finite limits at
   $\bar\theta$. -/
def lemmaComparableTailsSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist),
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    (F₁.θMax = F₂.θMax → (HasConvergentMatchingShift Q₁ Q₂ ↔ HasComparableUpperTails F₁ F₂)) ∧
      ((∃ δ > 0, EqOn Q₁ Q₂ (Ioo (1 - δ) 1)) → HasConvergentMatchingShift Q₁ Q₂) ∧
      ((∃ θTop : ℝ, F₁.θMax = ENNReal.ofReal θTop ∧ F₂.θMax = ENNReal.ofReal θTop ∧
          (∃ l₁ > 0, Tendsto F₁.f (𝓝[<] θTop) (𝓝 l₁)) ∧
          (∃ l₂ > 0, Tendsto F₂.f (𝓝[<] θTop) (𝓝 l₂))) →
        HasConvergentMatchingShift Q₁ Q₂)

/-- **Proposition OA.3** (`\ref{prop:selection}`, alias `\ref{cor:tail-classification}`, Upper tails
and equilibrium selection; `online.tex`, Online Appendix OA):
Let $F_1, F_2$ and $G$ satisfy Assumption 1 (`\ref{ass:regularity}`), and let
$C_c = \mathrm{perturbedMatchingShift}\,Q_1\,Q_2\,c$. Every $c \in (0, 1)$ admits a $c$-perturbed
equilibrium, and across every family $(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria with
peace probabilities $q_c = q_c[F_1, F_2]$, exactly one of the following three mutually exclusive
cases holds as $c \uparrow 1$:
- **(a) Immediate concession (`Tendsto C_c (𝓝[<] 1) atTop ∨ Tendsto C_c (𝓝[<] 1) atBot`):**
  arises whenever $\bar\theta_1 \ne \bar\theta_2$; if $C_c \to +\infty$, the selected extended
  equilibrium exists (`IsAsymWildTypeSelectedExtendedProfile`), party 2 concedes immediately with
  probability $1$, and $q_c \to 1$ (and symmetrically with the parties exchanged if
  $C_c \to -\infty$);
- **(b) No selection (`¬ ∃ L : EReal, Tendsto (C_c · : EReal) (𝓝[<] 1) (𝓝 L)`):**
  the perturbed equilibria do not converge pointwise on
  `F₁.interiorInterval × F₂.interiorInterval`, and no selected extended equilibrium exists;
- **(c) Interior selection (`∃ κ : ℝ, Tendsto C_c (𝓝[<] 1) (𝓝 κ)`):**
  arises whenever $\bar\theta_1 = \bar\theta_2$ and `\eqref{eq:tail}` holds
  (`HasComparableUpperTails F₁ F₂`); $\kappa$ is admissible, the selected equilibrium $E_\kappa$
  exists, both parties escalate with positive probability, escalating ranks
  $u \in (u_{0,\kappa}, 1)$ and $w \in (v_{0,\kappa}, 1)$ are matched ($b_{1,\kappa}(u) =
  b_{2,\kappa}(w)$) if and only if $\Lambda_{Q_2}(w) = \Lambda_{Q_1}(u) + \kappa$, and
  $q_c \to q_G(E_\kappa)$. -/
def propUpperTailSelectionSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist) (G : EscalationTech),
    let Q₁ := F₁.quantileFn
    let Q₂ := F₂.quantileFn
    let C_c := perturbedMatchingShift Q₁ Q₂
    let caseA := Tendsto C_c (𝓝[<] (1 : ℝ)) atTop ∨ Tendsto C_c (𝓝[<] (1 : ℝ)) atBot
    let caseB := ¬ ∃ L : EReal, Tendsto (fun c ↦ (C_c c : EReal)) (𝓝[<] (1 : ℝ)) (𝓝 L)
    let caseC := ∃ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ)
    (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
      ((caseA ∧ ¬ caseB ∧ ¬ caseC) ∨ (¬ caseA ∧ caseB ∧ ¬ caseC) ∨
        (¬ caseA ∧ ¬ caseB ∧ caseC)) ∧
      (F₁.θMax ≠ F₂.θMax → caseA) ∧
      (HasComparableUpperTails F₁ F₂ → caseC) ∧
      ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
        let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
        (Tendsto C_c (𝓝[<] (1 : ℝ)) atTop →
          let σ₁_exit := instantExitExtendedStrategy₁ G F₁ F₂
          let σ₂_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
          IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit ∧
            (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
              unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
                unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
            (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
              unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
                unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
            (∀ p₁ p₂ : ℝ → ℝ≥0∞,
              IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
                F₂.μ {y | p₂ y = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1) ∧
            strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 ∧
            Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1)) ∧
          (Tendsto C_c (𝓝[<] (1 : ℝ)) atBot →
            let σ₁_exit : ℝ → ℝ≥0∞ := fun _ ↦ 0
            let σ₂_exit := instantExitExtendedStrategy₁ G F₂ F₁
            IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_exit σ₂_exit ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂_exit ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁_exit θ₁) σ₂_exit) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁_exit ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂_exit θ₂) σ₁_exit) ∧
              (∀ p₁ p₂ : ℝ → ℝ≥0∞,
                IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
                  F₁.μ {x | p₁ x = 0} = 1 ∧ strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = 1) ∧
              strategyPeaceProb G F₁.μ F₂.μ σ₁_exit σ₂_exit = 1 ∧
              Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 1)) ∧
          (caseB →
            (¬ ∃ p₁ p₂ : ℝ → ℝ≥0∞,
              (∀ x ∈ F₁.interiorInterval, Tendsto (fun c ↦ σ₁ c x) (𝓝[<] (1 : ℝ)) (𝓝 (p₁ x))) ∧
                (∀ y ∈ F₂.interiorInterval,
                  Tendsto (fun c ↦ σ₂ c y) (𝓝[<] (1 : ℝ)) (𝓝 (p₂ y)))) ∧
              ¬ ∃ p₁ p₂ : ℝ → ℝ≥0∞, IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂) ∧
          (∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
            let u₀ := shiftedLowestRank₁ Q₁ Q₂ κ
            let v₀ := shiftedLowestRank₂ Q₁ Q₂ κ
            let b₁ := shiftedExposure₁ Q₁ Q₂ κ
            let b₂ := shiftedExposure₂ Q₁ Q₂ κ
            let σ₁_κ := shiftedExtendedStrategy₁ G F₁ F₂ κ
            let σ₂_κ := shiftedExtendedStrategy₂ G F₁ F₂ κ
            IsAdmissibleShift Q₁ Q₂ κ ∧
              IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ σ₁_κ σ₂_κ ∧
              (∀ θ₁ ∈ F₁.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₂ θ₁ a σ₂_κ ≤
                  unperturbedInterimPayoff G F₂ θ₁ (σ₁_κ θ₁) σ₂_κ) ∧
              (∀ θ₂ ∈ F₂.interiorInterval, ∀ a : ℝ≥0∞,
                unperturbedInterimPayoff G F₁ θ₂ a σ₁_κ ≤
                  unperturbedInterimPayoff G F₁ θ₂ (σ₂_κ θ₂) σ₁_κ) ∧
              0 < F₁.μ {x | 0 < σ₁_κ x} ∧
              0 < F₂.μ {y | 0 < σ₂_κ y} ∧
              (∀ u ∈ Ioo u₀ 1, ∀ w ∈ Ioo v₀ 1,
                b₁ u = b₂ w ↔ matchingIndex Q₂ w = matchingIndex Q₁ u + κ) ∧
              (∀ p₁ p₂ : ℝ → ℝ≥0∞,
                IsAsymWildTypeSelectedExtendedProfile G F₁ F₂ p₁ p₂ →
                  0 < F₁.μ {x | 0 < p₁ x} ∧
                    0 < F₂.μ {y | 0 < p₂ y} ∧
                    strategyPeaceProb G F₁.μ F₂.μ p₁ p₂ = shiftedPeaceProb G F₁ F₂ κ) ∧
              Tendsto q_c (𝓝[<] (1 : ℝ)) (𝓝 (shiftedPeaceProb G F₁ F₂ κ)))

/-- **Remark OA.4** (`\ref{rem:finite-c}`, Rare wild types; `online.tex`, Online Appendix OA):
Under the hypotheses of Theorem 2 (`\ref{thm:global-peace}`), if $F_1 \ne F_0$ or $F_2 \ne F_0$,
then in the perturbed game itself $q_c[F_0, F_0] \to q_G[F_0]$ as $c \uparrow 1$ and there exists a
threshold $c_0 \in (0, 1)$ such that $q_c[F_1, F_2] > q_c[F_0, F_0]$ for every $c \in (c_0, 1)$
across all $c$-perturbed equilibrium families. -/
def remRareWildTypesSpec : Prop :=
  ∀ (F₀ F₁ F₂ : RegularValueDist) (G : EscalationTech),
    HasConvexBaselineExposure F₀ →
      IsMeanPreservingSpread F₀.μ F₁.μ →
      IsMeanPreservingSpread F₀.μ F₂.μ →
      (F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
      ∀ (σ₁ σ₂ σ₀₁ σ₀₂ : ℝ → ℝ → ℝ≥0∞),
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₀ F₀ c (σ₀₁ c) (σ₀₂ c)) →
        let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
        let q₀_c := fun c ↦ perturbedStrategyPeaceProb G F₀.μ F₀.μ c (σ₀₁ c) (σ₀₂ c)
        Tendsto q₀_c (𝓝[<] (1 : ℝ)) (𝓝 (peaceProb G F₀)) ∧
          ∃ c₀ ∈ Ioo (0 : ℝ) 1, ∀ c ∈ Ioo c₀ 1, q₀_c c < q_c c

/-!
## Online Appendix OC: The Baseline Condition (`\ref{app:baseline}`, `online.tex`)
-/

/-- **Proposition OC.1** (`\ref{prop:sufficient}`, Sufficient conditions for the baseline shape
condition; `online.tex`, Online Appendix OC):
1. Assumption 2 (`\ref{ass:shape}`, `HasConvexBaselineExposure F₀`) holds if and only if
   `plannedExposure F₀` ($\beta_{F_0}$) is convex on $(\underline\theta_0, \bar\theta_0)$;
2. `HasConvexBaselineExposure F₀` holds whenever $f_0$ is log-concave on
   $(\underline\theta_0, \bar\theta_0)$ (`IsLogConcaveDensity F₀`);
3. Every $\mathrm{Beta}(a, b)$ on $[0, \bar\theta_0]$ ($a, b > 0, \bar\theta_0 > 0$), every uniform
   distribution on $[\underline\theta_0, \bar\theta_0]$ ($0 \le \underline\theta_0 < \bar\theta_0$),
   and every exponential ($r > 0$), gamma ($a > 0, \theta > 0$), Weibull ($k, s > 0$), lognormal
   ($\sigma > 0$), and finite-mean Pareto ($\alpha > 1, \underline\theta_0 > 0$) distribution exists
   as a `RegularValueDist` and satisfies `HasConvexBaselineExposure`. -/
def propSufficientShapeConditionsSpec : Prop :=
  (∀ F₀ : RegularValueDist,
    HasConvexBaselineExposure F₀ ↔ ConvexOn ℝ F₀.interiorInterval (plannedExposure F₀)) ∧
    (∀ F₀ : RegularValueDist, IsLogConcaveDensity F₀ → HasConvexBaselineExposure F₀) ∧
    (∀ a b θMax : ℝ, 0 < a → 0 < b → 0 < θMax →
      (∃ F₀ : RegularValueDist, IsBetaDist F₀ a b θMax) ∧
        ∀ F₀ : RegularValueDist, IsBetaDist F₀ a b θMax → HasConvexBaselineExposure F₀) ∧
    (∀ θMin θMax : ℝ, 0 ≤ θMin → θMin < θMax →
      (∃ F₀ : RegularValueDist, IsUniformDist F₀ θMin θMax) ∧
        ∀ F₀ : RegularValueDist, IsUniformDist F₀ θMin θMax → HasConvexBaselineExposure F₀) ∧
    (∀ r : ℝ, 0 < r →
      (∃ F₀ : RegularValueDist, IsExponentialDist F₀ r) ∧
        ∀ F₀ : RegularValueDist, IsExponentialDist F₀ r → HasConvexBaselineExposure F₀) ∧
    (∀ a θ : ℝ, 0 < a → 0 < θ →
      (∃ F₀ : RegularValueDist, IsGammaDist F₀ a θ) ∧
        ∀ F₀ : RegularValueDist, IsGammaDist F₀ a θ → HasConvexBaselineExposure F₀) ∧
    (∀ k s : ℝ, 0 < k → 0 < s →
      (∃ F₀ : RegularValueDist, IsWeibullDist F₀ k s) ∧
        ∀ F₀ : RegularValueDist, IsWeibullDist F₀ k s → HasConvexBaselineExposure F₀) ∧
    (∀ m σ : ℝ, 0 < σ →
      (∃ F₀ : RegularValueDist, IsLognormalDist F₀ m σ) ∧
        ∀ F₀ : RegularValueDist, IsLognormalDist F₀ m σ → HasConvexBaselineExposure F₀) ∧
    (∀ α θMin : ℝ, 1 < α → 0 < θMin →
      (∃ F₀ : RegularValueDist, IsParetoDist F₀ α θMin) ∧
        ∀ F₀ : RegularValueDist, IsParetoDist F₀ α θMin → HasConvexBaselineExposure F₀)

/-!
## Online Appendix OD: Exposure Comparisons and Local Refinements (`\ref{app:exposure}`,
`online.tex`)
-/

/-- **Inequality (OD.1)** (`\eqref{mps-dcx}`, Symmetric planned-exposure ordering; `online.tex`,
Online Appendix OD):
Suppose $F^0$ and $F^1$ satisfy Assumption 1(a) and $F^1$ is a mean-preserving spread of $F^0$.
Then for every continuously differentiable, decreasing, convex function $\Phi$ on $[0, \infty)$,
$Z_{F^0}$ and $Z_{F^1}$ have integrable $\Phi$-expectations under $F^k \otimes F^k$ satisfying
$\mathbb E[\Phi(Z_{F^1})] \ge \mathbb E[\Phi(Z_{F^0})]$, strictly whenever $F^1 \ne F^0$ and
$\Phi' < 0$ everywhere on $[0, \infty)$. -/
def propPlannedExposureOrderingSpec : Prop :=
  ∀ (F₀ F₁ : RegularValueDist),
    IsMeanPreservingSpread F₀.μ F₁.μ →
      ∀ Φ : ℝ → ℝ, ContDiffOn ℝ 1 Φ (Ici 0) → AntitoneOn Φ (Ici 0) → ConvexOn ℝ (Ici 0) Φ →
        Integrable (fun θ ↦ Φ (firstConcessionExposure F₀ θ)) (F₀.μ.prod F₀.μ) ∧
          Integrable (fun θ ↦ Φ (firstConcessionExposure F₁ θ)) (F₁.μ.prod F₁.μ) ∧
          (∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤
            ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ)) ∧
          (F₀.μ ≠ F₁.μ → (∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z < 0) →
            ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) <
              ∫ θ, Φ (firstConcessionExposure F₁ θ) ∂(F₁.μ.prod F₁.μ))

/-- **Proposition OD.1** (`\ref{cor:asym-exposure}`, Asymmetric planned-exposure ordering;
`online.tex`, Online Appendix OD):
Suppose $F_0, F_1, F_2$ satisfy Assumption 1(a) and $F_1, F_2$ are mean-preserving spreads of
$F_0$:
1. **(i) Shape-free expected exposure reduction:** Without Assumption 2 (`\ref{ass:shape}`),
   $Z_{F_0}$ is integrable with $\mathbb E[Z_{F_0}] > 0$ (covering Case (a) of Proposition OA.3
   where $Z_{12} = 0$), and for every admissible $k \in \mathbb R$ (`IsAdmissibleShift`, including
   Case (c) at $k = \kappa$), $Z_{12,k}$ is integrable under $F_1 \otimes F_2$ and satisfies
   $\mathbb E[Z_{12,k}] \le \mathbb E[Z_{F_0}]$, strictly if $F_1 \ne F_0$ or $F_2 \ne F_0$;
2. **(ii) Decreasing-convex ordering under Assumption 2 (`\ref{ass:shape}`):** If in addition
   `HasConvexBaselineExposure F₀` holds, then for every continuously differentiable, decreasing,
   convex function $\Phi$ on $[0, \infty)$, in Case (c) ($C_c \to \kappa \in \mathbb R$)
   $\mathbb E[\Phi(Z_{12,\kappa})] \ge \mathbb E[\Phi(Z_{F_0})]$ (strictly if $F_1 \ne F_0$ or
   $F_2 \ne F_0$ and $\Phi' < 0$ everywhere on $[0, \infty)$), and in Case (a)
   ($C_c \to \pm\infty$) $\Phi(0) \ge \mathbb E[\Phi(Z_{F_0})]$ (strictly whenever $\Phi' < 0$
   everywhere on $[0, \infty)$). -/
def corAsymExposureOrderingSpec : Prop :=
  ∀ (F₀ F₁ F₂ : RegularValueDist),
    IsMeanPreservingSpread F₀.μ F₁.μ →
      IsMeanPreservingSpread F₀.μ F₂.μ →
      let Q₁ := F₁.quantileFn
      let Q₂ := F₂.quantileFn
      let C_c := perturbedMatchingShift Q₁ Q₂
      (Integrable (firstConcessionExposure F₀) (F₀.μ.prod F₀.μ) ∧
        0 < ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ) ∧
        (∀ k : ℝ, IsAdmissibleShift Q₁ Q₂ k →
          Integrable (asymFirstConcessionExposure F₁ F₂ k) (F₁.μ.prod F₂.μ) ∧
            (∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) ≤
              ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
            ((F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
              ∫ θ, asymFirstConcessionExposure F₁ F₂ k θ ∂(F₁.μ.prod F₂.μ) <
                ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ))) ∧
        (∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
          Integrable (asymFirstConcessionExposure F₁ F₂ κ) (F₁.μ.prod F₂.μ) ∧
            (∫ θ, asymFirstConcessionExposure F₁ F₂ κ θ ∂(F₁.μ.prod F₂.μ) ≤
              ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)) ∧
            ((F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
              ∫ θ, asymFirstConcessionExposure F₁ F₂ κ θ ∂(F₁.μ.prod F₂.μ) <
                ∫ θ, firstConcessionExposure F₀ θ ∂(F₀.μ.prod F₀.μ)))) ∧
        (HasConvexBaselineExposure F₀ →
          ∀ Φ : ℝ → ℝ, ContDiffOn ℝ 1 Φ (Ici 0) → AntitoneOn Φ (Ici 0) → ConvexOn ℝ (Ici 0) Φ →
            Integrable (fun θ ↦ Φ (firstConcessionExposure F₀ θ)) (F₀.μ.prod F₀.μ) ∧
              (∀ κ : ℝ, Tendsto C_c (𝓝[<] (1 : ℝ)) (𝓝 κ) →
                Integrable (fun θ ↦ Φ (asymFirstConcessionExposure F₁ F₂ κ θ)) (F₁.μ.prod F₂.μ) ∧
                  (∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤
                    ∫ θ, Φ (asymFirstConcessionExposure F₁ F₂ κ θ) ∂(F₁.μ.prod F₂.μ)) ∧
                  ((F₀.μ ≠ F₁.μ ∨ F₀.μ ≠ F₂.μ) →
                    (∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z < 0) →
                    ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) <
                      ∫ θ, Φ (asymFirstConcessionExposure F₁ F₂ κ θ) ∂(F₁.μ.prod F₂.μ))) ∧
              ((Tendsto C_c (𝓝[<] (1 : ℝ)) atTop ∨ Tendsto C_c (𝓝[<] (1 : ℝ)) atBot) →
                ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) ≤ Φ 0 ∧
                  ((∀ z ≥ (0 : ℝ), derivWithin Φ (Ici 0) z < 0) →
                    ∫ θ, Φ (firstConcessionExposure F₀ θ) ∂(F₀.μ.prod F₀.μ) < Φ 0)))

/-- **Lemma OD.2** (`\ref{onesided-half}`, eqs. `\eqref{onesided-half-identity}`,
`\eqref{onesided-half-general}`, First-order comparison of one-sided and two-sided effects;
`online.tex`, Online Appendix OD):
Under the conditions of part (i) of Theorem 3 (`\ref{onesided}`), write
$D(x) = \int_{\underline\theta}^x \delta(z)\,dz$ (`directionCdfShift F δ x`). For $|\eta|$
sufficiently small, $F_\eta$ is a `RegularValueDist` with comparable upper tails against $F$,
$q_{\mathrm{two}}(\eta) := q_G[F_\eta, F_\eta]$ is two-sided differentiable at $\eta = 0$ with
strictly positive derivative $d_2 > 0$, and for $q_{\mathrm{one}}(\eta) := q_G[F_\eta, F]$:
1. if $\underline\theta = 0$, $q_{\mathrm{one}}$ is two-sided differentiable at $0$ with
   $q_{\mathrm{one}}'(0) = \frac{1}{2} d_2$ (`\eqref{onesided-half-identity}`);
2. for general $\underline\theta \ge 0$, the right-hand derivative $q_{\mathrm{one},+}'(0)$ exists
   and equals $\frac{1}{2} d_2 + \mathbf 1_{\{\underline\theta > 0\}} \frac{\underline\theta^2}{2}
   q_G[F] \left|\int_{\underline\theta}^{\bar\theta} \frac{D(x)}{x^2 S_F(x)}\,dx\right| \ge
   \frac{1}{2} d_2$ (`\eqref{onesided-half-general}`). -/
def lemmaOnesidedHalfComparisonSpec : Prop :=
  ∀ (F : RegularValueDist) (δ : ℝ → ℝ),
    IsLocalOnesidedDirection F δ →
      (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          μ_η ≠ F.μ) →
      let D := directionCdfShift F δ
      (0 < F.θMin →
        IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume) ∧
        ∃ ηBar > 0,
          (∀ η ∈ Ioo (-ηBar) ηBar,
            ∃ F_η : RegularValueDist,
              F_η.μ = perturbedDensityMeasure F δ η ∧
                F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
                HasComparableUpperTails F_η F) ∧
          ∀ G : EscalationTech,
            ∃ (q₁ q₂ : ℝ → ℝ) (d₂ : ℝ),
              (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                F_η.μ = perturbedDensityMeasure F δ η →
                q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η) ∧
              0 < d₂ ∧
              ∀ (q₁' q₂' : ℝ → ℝ),
                (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                  F_η.μ = perturbedDensityMeasure F δ η →
                  q₁' η = asymPeaceProb G F_η F ∧ q₂' η = peaceProb G F_η) →
                let atomTerm :=
                  if 0 < F.θMin then
                    (F.θMin ^ 2 / 2) * peaceProb G F *
                      |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
                  else 0
                HasDerivAt q₂' d₂ 0 ∧
                  (F.θMin = 0 → HasDerivAt q₁' (d₂ / 2) 0) ∧
                  HasDerivWithinAt q₁' (d₂ / 2 + atomTerm) (Ioi 0) 0 ∧
                  d₂ / 2 ≤ d₂ / 2 + atomTerm

/-- **Remark OD.3** (`\ref{rem:onesided-reverse}`, Less information near symmetry — general
characterization; `online.tex`, Online Appendix OD):
Under the conditions of part (i) of Theorem 3 (`\ref{onesided}`), for small $\eta < 0$, $F_\eta$ is
a mean-preserving contraction of $F$ with $F_\eta \ne F$, and the left-hand derivative of
$q(\eta) = q_G[F_\eta, F]$ at $\eta = 0$ equals $\frac{1}{2} d_2 - \mathrm{atomTerm}$: hence small
contractions strictly lower peace ($q_G[F_\eta, F] < q_G[F]$) whenever $\underline\theta = 0$ or
$\mathrm{atomTerm} < \frac{1}{2} d_2$, and strictly raise peace ($q_G[F_\eta, F] > q_G[F]$) whenever
$\underline\theta > 0$ and $\mathrm{atomTerm} > \frac{1}{2} d_2$ (which occurs for regular pairs
$(F, \delta)$ with $\underline\theta > 0$). -/
def remOnesidedReverseSpec : Prop :=
  (∀ (F : RegularValueDist) (δ : ℝ → ℝ),
    IsLocalOnesidedDirection F δ →
      (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
        let μ_η := perturbedDensityMeasure F δ η
        IsProbabilityMeasure μ_η ∧
          IsMeanPreservingSpread F.μ μ_η ∧
          μ_η ≠ F.μ) →
      let D := directionCdfShift F δ
      (0 < F.θMin →
        IntegrableOn (fun x ↦ D x / (x ^ 2 * F.survivalFn x)) F.interiorInterval volume) ∧
        ∃ ηBar > 0,
          (∀ η ∈ Ioo (-ηBar) ηBar,
            ∃ F_η : RegularValueDist,
              F_η.μ = perturbedDensityMeasure F δ η ∧
                F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧
                HasComparableUpperTails F_η F) ∧
          (∀ η ∈ Ioo (-ηBar) 0,
            let μ_η := perturbedDensityMeasure F δ η
            IsProbabilityMeasure μ_η ∧
              IsMeanPreservingSpread μ_η F.μ ∧
              μ_η ≠ F.μ ∧
              IsNontrivialComparison μ_η F.μ) ∧
          ∀ G : EscalationTech,
            (∀ η ∈ Ioo (-ηBar) 0, ∀ F_η : RegularValueDist,
              F_η.μ = perturbedDensityMeasure F δ η →
              IsAsymWildTypeSelectedProfile G F_η F
                (asymSelectedPhysicalStrategy₁ G F_η F)
                (asymSelectedPhysicalStrategy₂ G F_η F) ∧
                ∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
                  (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
                  Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                    (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
            ∃ (q₁ q₂ : ℝ → ℝ) (d₂ : ℝ),
              (∀ η ∈ Ioo (-ηBar) ηBar, ∀ F_η : RegularValueDist,
                F_η.μ = perturbedDensityMeasure F δ η →
                q₁ η = asymPeaceProb G F_η F ∧ q₂ η = peaceProb G F_η) ∧
              0 < d₂ ∧
              let atomTerm :=
                if 0 < F.θMin then
                  (F.θMin ^ 2 / 2) * peaceProb G F *
                    |∫ x in F.interiorInterval, D x / (x ^ 2 * F.survivalFn x)|
                else 0
              HasDerivAt q₂ d₂ 0 ∧
                (F.θMin = 0 → HasDerivAt q₁ (d₂ / 2) 0) ∧
                HasDerivWithinAt q₁ (d₂ / 2 - atomTerm) (Iio 0) 0 ∧
                ((F.θMin = 0 ∨ atomTerm < d₂ / 2) →
                  ∃ η₀ ∈ Ioo (0 : ℝ) ηBar, ∀ η ∈ Ioo (-η₀) 0, ∀ F_η : RegularValueDist,
                    F_η.μ = perturbedDensityMeasure F δ η →
                    asymPeaceProb G F_η F < peaceProb G F) ∧
                (d₂ / 2 < atomTerm →
                  ∃ η₀ ∈ Ioo (0 : ℝ) ηBar, ∀ η ∈ Ioo (-η₀) 0, ∀ F_η : RegularValueDist,
                    F_η.μ = perturbedDensityMeasure F δ η →
                    peaceProb G F < asymPeaceProb G F_η F)) ∧
    ∃ (F : RegularValueDist) (δ : ℝ → ℝ),
      0 < F.θMin ∧
        IsLocalOnesidedDirection F δ ∧
        (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
          let μ_η := perturbedDensityMeasure F δ η
          IsProbabilityMeasure μ_η ∧
            IsMeanPreservingSpread F.μ μ_η ∧
            μ_η ≠ F.μ ∧
            IsNontrivialComparison F.μ μ_η) ∧
        ∃ η₀ > 0, ∀ η ∈ Ioo (-η₀) 0,
          (∃ F_η : RegularValueDist,
            F_η.μ = perturbedDensityMeasure F δ η ∧ HasComparableUpperTails F_η F) ∧
            ∀ (F_η : RegularValueDist) (G : EscalationTech),
              F_η.μ = perturbedDensityMeasure F δ η →
              IsAsymWildTypeSelectedProfile G F_η F
                (asymSelectedPhysicalStrategy₁ G F_η F)
                (asymSelectedPhysicalStrategy₂ G F_η F) ∧
                peaceProb G F < asymPeaceProb G F_η F

/-- **Remark OD.3 (named example)** (`\ref{rem:onesided-reverse}`, Uniform distribution on $[2, 3]$
with polynomial direction; `online.tex`, Online Appendix OD):
For $F = \mathrm{uniformTwoThree}$ (uniform on $[2, 3]$) and
$\delta(x) = 6(x - 2) - 24(x - 2)^2 + 20(x - 2)^3$ on $(2, 3)$ (`onesidedReverseDirection`, zero
outside $(2, 3)$), $(F, \delta)$ satisfies Assumption 3 (`IsLocalOnesidedDirection`), $F_\eta$ is a
probability distribution and a nontrivial mean-preserving spread of $F$ for all sufficiently small
$\eta > 0$, and for all sufficiently small contractions $\eta < 0$, $F_\eta$ is a nontrivial
mean-preserving contraction of $F$ satisfying Assumption 1(a) with comparable upper tails against
$F$, selected equilibria exist, and $q_G[F_\eta, F] > q_G[F]$ across all escalation technologies
$G$. -/
def remOnesidedReverseExampleSpec : Prop :=
  let F := uniformTwoThree
  let δ := onesidedReverseDirection
  0 < F.θMin ∧
    IsUniformDist F 2 3 ∧
    IsLocalOnesidedDirection F δ ∧
    (∃ η₁ > 0, ∀ η ∈ Ioo (0 : ℝ) η₁,
      let μ_η := perturbedDensityMeasure F δ η
      IsProbabilityMeasure μ_η ∧
        IsMeanPreservingSpread F.μ μ_η ∧
        μ_η ≠ F.μ ∧
        IsNontrivialComparison F.μ μ_η) ∧
    ∃ η₀ > 0, ∀ η ∈ Ioo (-η₀) 0,
      let μ_η := perturbedDensityMeasure F δ η
      IsProbabilityMeasure μ_η ∧
        IsMeanPreservingSpread μ_η F.μ ∧
        μ_η ≠ F.μ ∧
        IsNontrivialComparison μ_η F.μ ∧
        (∃ F_η : RegularValueDist,
          F_η.μ = μ_η ∧ F_η.θMin = F.θMin ∧ F_η.θMax = F.θMax ∧ HasComparableUpperTails F_η F) ∧
        ∀ (F_η : RegularValueDist) (G : EscalationTech),
          F_η.μ = μ_η →
          HasComparableUpperTails F_η F ∧
            IsAsymWildTypeSelectedProfile G F_η F
              (asymSelectedPhysicalStrategy₁ G F_η F)
              (asymSelectedPhysicalStrategy₂ G F_η F) ∧
            (∀ (s₁ s₂ : ℝ → ℝ → ℝ≥0∞),
              (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F_η F c (s₁ c) (s₂ c)) →
              Tendsto (fun c ↦ perturbedStrategyPeaceProb G F_η.μ F.μ c (s₁ c) (s₂ c))
                (𝓝[<] (1 : ℝ)) (𝓝 (asymPeaceProb G F_η F))) ∧
            peaceProb G F < asymPeaceProb G F_η F

/-!
## Online Appendix OE: Bounds, Benchmarks, and Further Examples (`\ref{app:oe}`, `online.tex`)
-/

/-- **Proposition OE.1** (`\ref{maxminsp}`, Bounds on the probability of peace; `online.tex`,
Online Appendix OE):
Across all probability distributions $\mu_F$ supported on a bounded interval
$[\underline\theta, \bar\theta]$ ($0 \le \underline\theta < \bar\theta < \infty$) with mean
$\mu = \int x\,d\mu_F$, letting $\pi = (\mu - \underline\theta) / (\bar\theta - \underline\theta)$,
the quantile probability-of-peace functional $q[\mu_F]$ satisfies
$$\frac{2}{2 + \mu} \le q[\mu_F] \le
  \bigl(1 - \pi^{2 + \underline\theta}\bigr)\frac{2}{2 + \underline\theta} +
  \pi^{2 + \underline\theta}\frac{2}{2 + \bar\theta},$$
and agrees with the equilibrium probability of peace $q_G[F]$ whenever $\mu_F$ satisfies
Assumption 1(a). -/
def corPeaceBoundsSpec : Prop :=
  ∀ (θMin θMax : ℝ), 0 ≤ θMin → θMin < θMax →
    ∀ (μ_F : Measure ℝ) [IsProbabilityMeasure μ_F],
      μ_F (Icc θMin θMax)ᶜ = 0 →
        let m := ∫ x, x ∂μ_F
        let π := (m - θMin) / (θMax - θMin)
        2 / (2 + m) ≤ quantilePeaceProb μ_F ∧
          quantilePeaceProb μ_F ≤
            (1 - π ^ (2 + θMin)) * (2 / (2 + θMin)) + π ^ (2 + θMin) * (2 / (2 + θMax)) ∧
          (∀ (F : RegularValueDist) (G : EscalationTech),
            F.μ = μ_F → peaceProb G F = quantilePeaceProb μ_F)

/-- **Proposition OE.2** (`\ref{cor:noinfo-general}`, Unequal means; `online.tex`, Online Appendix
OE):
For any $F_1, F_2$ and $G$ satisfying Assumption 1 (with means $\mu_1, \mu_2$ and no baseline shape
condition), every $c \in (0, 1)$ admits a $c$-perturbed equilibrium, and for every family
$(\sigma_{1,c}, \sigma_{2,c})$ of $c$-perturbed equilibria:
$$\liminf_{c \uparrow 1} q_c[F_1, F_2] > \frac{2}{2 + \sqrt{\mu_1 \mu_2}}.$$ -/
def corAnyInfoBeatsNoneSpec : Prop :=
  ∀ (F₁ F₂ : RegularValueDist) (G : EscalationTech),
    (∀ c ∈ Ioo (0 : ℝ) 1, ∃ s₁ s₂, IsAsymPerturbedEquilibrium G F₁ F₂ c s₁ s₂) ∧
      ∀ (σ₁ σ₂ : ℝ → ℝ → ℝ≥0∞),
        (∀ c ∈ Ioo (0 : ℝ) 1, IsAsymPerturbedEquilibrium G F₁ F₂ c (σ₁ c) (σ₂ c)) →
        let q_c := fun c ↦ perturbedStrategyPeaceProb G F₁.μ F₂.μ c (σ₁ c) (σ₂ c)
        2 / (2 + Real.sqrt (F₁.mean * F₂.mean)) < Filter.liminf q_c (𝓝[<] (1 : ℝ)) ∧
          ((2 / (2 + Real.sqrt (F₁.mean * F₂.mean)) : ℝ) : EReal) <
            Filter.liminf (fun c ↦ (q_c c : EReal)) (𝓝[<] (1 : ℝ))

end Escalation
