/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Model Primitives and Definitions (`v19/main.tex` and `v19/online_appendix.tex`)

Foundational model definitions for *Fairness, Coordination and Deterrence* (Sorokin, Nesterov &
Savvateev, December 2026). All objects are defined over an arbitrary type `V` of potential members
using `Set V`, `Set.ncard`, and `finsum` (`∑ᶠ`), avoiding constructive finiteness or decidable
equality binders in the public specification surface (`PaperInterface.lean`).
-/

namespace Deterrence

open Set

/-! ## 1. Proceeds, Division Norms, Deterrence, and Coordination (`main.tex` Sections 1–3) -/

/-- A normalized nonnegative proceeds function $v : 2^N \to \mathbb R_+$ with $v(\varnothing)=0$
(`main.tex`, Section 2, line 255). -/
def IsProceedsFn {V : Type*} (v : Set V → ℝ) : Prop :=
  v ∅ = 0 ∧ ∀ S : Set V, 0 ≤ v S

/-- **Definition 1** (`\ref{def:norm}`, Division norm; `main.tex`, Section 2, lines 259–263):
a menu $\mathcal F$ of nonempty permitted teams and strictly positive payments $b_i(S) > 0$ on
$S \in \mathcal F$ that exhaust $v(S)$. With outside options (`online_appendix.tex`, Section B.1),
applying `DivisionNorm` to surplus $w(S) = v(S) - \sum_{i\in S} r_i$ represents positive rents
$d_i(S) = b_i(S) - r_i > 0$ exhausting $w(S)$. -/
structure DivisionNorm {V : Type*} (v : Set V → ℝ) where
  menu : Set (Set V)
  pay : Set V → V → ℝ
  nonempty_of_mem : ∀ S ∈ menu, S.Nonempty
  pay_pos : ∀ S ∈ menu, ∀ i ∈ S, 0 < pay S i
  pay_sum : ∀ S ∈ menu, (∑ᶠ i ∈ S, pay S i) = v S

/-- Permitted teams inside an available pool $A \subseteq N$:
$\mathcal F_A = \{S \in \mathcal F : S \subseteq A\}$ (`main.tex`, line 271). -/
def permittedInPool {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V) :
    Set (Set V) :=
  {S ∈ norm.menu | S ⊆ A}

/-- Capacity vector $e$ blocks team $S$ through member $i \in S$ if $e_i \ge b_i(S)$
(indifference deters; `main.tex`, lines 198–200). -/
def BlocksThrough {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (e : V → ℝ)
    (S : Set V) (i : V) : Prop :=
  i ∈ S ∧ norm.pay S i ≤ e i

/-- Capacity vector $e$ is successful on pool $A \subseteq N$ if $e_i \ge 0$ on $A$ and every
permitted team $S \in \mathcal F_A$ contains some $i \in S$ with $e_i \ge b_i(S)$
(`main.tex`, lines 200–201 and eq. `\eqref{eq:cost}`). -/
def IsSuccessfulOn {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V)
    (e : V → ℝ) : Prop :=
  (∀ i ∈ A, 0 ≤ e i) ∧ ∀ S ∈ permittedInPool norm A, ∃ i ∈ S, norm.pay S i ≤ e i

/-- The set of total pool capacities $\sum_{i \in A} e_i$ achieved by vectors $e \in \mathbb R_+^A$
successful on $A$ (`main.tex`, eq. `\eqref{eq:cost}`). -/
def successfulCosts {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V) : Set ℝ :=
  {c : ℝ | ∃ e : V → ℝ, IsSuccessfulOn norm A e ∧ c = ∑ᶠ i ∈ A, e i}

/-- Cost of total deterrence $C(A)$ on pool $A$ (`main.tex`, eq. `\eqref{eq:cost}`). -/
noncomputable def deterrenceCost {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) : ℝ :=
  sInf (successfulCosts norm A)

/-- Organization resilience $C(N)$ on the full member set (`main.tex`, lines 277–278). -/
noncomputable def resilience {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) : ℝ :=
  deterrenceCost norm univ

/-- Active members $I(A) = \bigcup_{S \in \mathcal F_A} S$ in pool $A$ (`main.tex`, line 376). -/
def activeMembers {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V) : Set V :=
  {i : V | ∃ S ∈ permittedInPool norm A, i ∈ S}

/-- Member $i$'s best offer $q_i(A) = \max\{b_i(S) : S \in \mathcal F_A,\ i \in S\}$
(`main.tex`, eq. `\eqref{eq:q}`). -/
noncomputable def bestOffer {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (A : Set V) (i : V) : ℝ :=
  sSup {x : ℝ | ∃ S ∈ permittedInPool norm A, i ∈ S ∧ x = norm.pay S i}

/-- **Definition 2** (`\ref{def:coord}`, Top team; `main.tex`, lines 382–384):
$T \in \mathcal F_A$ is a top team in $A$ if $b_i(T) = q_i(A)$ for every $i \in T$. -/
def IsTopTeam {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A T : Set V) : Prop :=
  T ∈ permittedInPool norm A ∧ ∀ i ∈ T, norm.pay T i = bestOffer norm A i

/-- **Definition 2** (`\ref{def:coord}`, Coordinating norm; `main.tex`, lines 384–385):
every pool that contains a permitted team contains a top team. -/
def IsCoordinating {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) : Prop :=
  ∀ A : Set V, (permittedInPool norm A).Nonempty → ∃ T : Set V, IsTopTeam norm A T

/-- Capacity vector $e$ fully deters member $i$ in pool $A$ if $e_i \ge q_i(A)$
(`main.tex`, lines 414–416). -/
def FullyDeters {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V)
    (e : V → ℝ) (i : V) : Prop :=
  bestOffer norm A i ≤ e i

/-- Population monotonicity (`main.tex`, lines 397–400; `online_appendix.tex`, line 149):
$b_i(T) \le b_i(S)$ whenever $i \in T \subseteq S$ (for permitted $T, S$). -/
def IsPopulationMonotonic {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) : Prop :=
  ∀ T ∈ norm.menu, ∀ S ∈ norm.menu, T ⊆ S → ∀ i ∈ T, norm.pay T i ≤ norm.pay S i

/-- Core-stable division of each permitted team against subgroup breakaways
(`main.tex`, lines 401–404 and 637–639; `online_appendix.tex`, Proposition B.11):
for every permitted $S$ and subset $T \subseteq S$, $\sum_{i\in T} b_i(S) \ge v(T)$. -/
def HasCoreAllocations {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) : Prop :=
  ∀ S ∈ norm.menu, ∀ T ⊆ S, v T ≤ ∑ᶠ i ∈ T, norm.pay S i

/-- Member $i$'s payment in a pairwise-disjoint team grouping $\mathcal G$ (zero if unmatched). -/
noncomputable def groupingPay {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (G : Set (Set V)) (i : V) : ℝ :=
  ∑ᶠ T ∈ {T ∈ G | i ∈ T}, norm.pay T i

/-- A stable grouping of pool $A$ under `norm` (`main.tex`, lines 392–398;
`online_appendix.tex`, lines 638–641): a pairwise-disjoint collection $\mathcal G \subseteq
\mathcal F_A$ of permitted teams inside $A$ such that no permitted team $S \in \mathcal F_A$ makes
every $i \in S$ strictly better off than her payment in $\mathcal G$. -/
def IsStableGrouping {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (A : Set V)
    (G : Set (Set V)) : Prop :=
  G ⊆ permittedInPool norm A ∧
    G.PairwiseDisjoint id ∧
    ¬ ∃ S ∈ permittedInPool norm A, ∀ i ∈ S, groupingPay norm G i < norm.pay S i

/-! ## 2. Shapley Shares, Potential, and Complementarity (`main.tex` Section 4) -/

/-- Predecessors of member $x \in S$ in arrival order $\sigma : \mathrm{Fin}\,|S| \simeq S$. -/
def arrivalPredecessors {V : Type*} {S : Set V} (σ : Fin S.ncard ≃ ↥S) (x : ↥S) : Set V :=
  {j : V | ∃ hj : j ∈ S, σ.symm ⟨j, hj⟩ < σ.symm x}

/-- Member $i$'s Shapley (or fair) share $\phi_i(S)$: her average marginal contribution when the
members of $S$ arrive in a uniformly random order (`main.tex`, lines 483–485). -/
noncomputable def shapleyShare {V : Type*} (v : Set V → ℝ) (S : Set V) (i : V) : ℝ :=
  open scoped Classical in
  if hi : i ∈ S then
    (∑ᶠ σ : Fin S.ncard ≃ ↥S,
      (v (insert i (arrivalPredecessors σ ⟨i, hi⟩)) -
        v (arrivalPredecessors σ ⟨i, hi⟩))) / (S.ncard.factorial : ℝ)
  else 0

/-- The Hart–Mas-Colell potential $P(A)$ (`main.tex`, eq. `\eqref{eq:potential}`). -/
noncomputable def potential {V : Type*} (v : Set V → ℝ) (A : Set V) : ℝ :=
  ∑ᶠ S ∈ {S : Set V | S.Nonempty ∧ S ⊆ A},
    (((S.ncard - 1).factorial * (A.ncard - S.ncard).factorial : ℕ) : ℝ) /
      (A.ncard.factorial : ℝ) * v S

/-- Complementary (supermodular) production: $v(S) + v(T) \le v(S \cup T) + v(S \cap T)$
(`main.tex`, lines 498–500). -/
def IsSupermodular {V : Type*} (v : Set V → ℝ) : Prop :=
  ∀ S T : Set V, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- Monotone set function: $S \subseteq T \implies v(S) \le v(T)$. -/
def IsMonotoneGame {V : Type*} (v : Set V → ℝ) : Prop :=
  ∀ S T : Set V, S ⊆ T → v S ≤ v T

/-- Baseline fair-division norm: permits every nonempty team and pays Shapley shares
(`main.tex`, lines 485–486). -/
def IsFairDivisionNorm {V : Type*} (v : Set V → ℝ) (norm : DivisionNorm v) : Prop :=
  norm.menu = {S : Set V | S.Nonempty} ∧
    ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = shapleyShare v S i

/-- Pool of members remaining at step $k$ along an order $\sigma : \mathrm{Fin}\,|N| \simeq N$
(`main.tex`, Theorem 2(c)). -/
def remainingPool {V : Type*} (σ : Fin (univ : Set V).ncard ≃ V)
    (k : Fin (univ : Set V).ncard) : Set V :=
  {j : V | k ≤ σ.symm j}

/-! ## 3. Linear-Quadratic Networks and Walk Projects (`main.tex` Sec. 1 & 4; `App. B.4, C.1`) -/

/-- A symmetric network $G = (g_{ij})$ with nonnegative weights and zero diagonal
(`main.tex`, lines 174–175). -/
structure Network (V : Type*) where
  g : V → V → ℝ
  symm : ∀ i j, g i j = g j i
  nonneg : ∀ i j, 0 ≤ g i j
  diag_zero : ∀ i, g i i = 0

/-- Spectral radius $\rho(G)$ of a real symmetric matrix $G$ via its Rayleigh quotient on the
Euclidean unit sphere (`main.tex`, line 186). -/
noncomputable def spectralRadius {V : Type*} (G : Network V) : ℝ :=
  sSup {r : ℝ | ∃ x : V → ℝ, (∑ᶠ i : V, (x i) ^ 2) = 1 ∧
    r = |∑ᶠ i : V, ∑ᶠ j : V, x i * G.g i j * x j|}

/-- Linear-quadratic individual payoff
$\pi_i(x; S) = x_i - x_i^2/2 + \eta x_i \sum_{j\in S} g_{ij} x_j$
(`main.tex`, eq. `\eqref{eq:lq}`). -/
noncomputable def lqPayoff {V : Type*} (G : Network V) (η : ℝ) (S : Set V)
    (x : V → ℝ) (i : V) : ℝ :=
  x i - (x i) ^ 2 / 2 + η * x i * ∑ᶠ j ∈ S, G.g i j * x j

/-- Nash equilibrium in team $S$ (`main.tex`, eq. `\eqref{eq:lq}`, lines 178–190): members outside
$S$ exert zero effort, and each $i \in S$ chooses $x_i \ge 0$ maximizing $\pi_i(x; S)$. -/
def IsLQEquilibrium {V : Type*} (G : Network V) (η : ℝ) (S : Set V) (x : V → ℝ) : Prop :=
  open scoped Classical in
  (∀ i ∉ S, x i = 0) ∧
    ∀ i ∈ S, 0 ≤ x i ∧
      ∀ x' : ℝ, 0 ≤ x' → lqPayoff G η S (Function.update x i x') i ≤ lqPayoff G η S x i

/-- Weight $\omega_W = \eta^k \prod_{t=0}^{k-1} g_{i_t, i_{t+1}}$ of a length-$k$ walk
$W = (w_0, \dots, w_k)$ (`online_appendix.tex`, Section C.1, line 695). -/
def walkWeight {V : Type*} (G : Network V) (η : ℝ) (k : ℕ) (w : Fin (k + 1) → V) : ℝ :=
  η ^ k * ∏ t : Fin k, G.g (w t.castSucc) (w t.succ)

/-- Value $\frac12(k+1)\omega_W$ of a length-$k$ walk (`online_appendix.tex`, line 697). -/
noncomputable def walkValue {V : Type*} (G : Network V) (η : ℝ) (k : ℕ)
    (w : Fin (k + 1) → V) : ℝ :=
  ((k : ℝ) + 1) / 2 * walkWeight G η k w

/-- Number $m_i(W)$ of a length-$k$ walk's $k+1$ positions occupied by member $i$
(`online_appendix.tex`, lines 696–697). -/
noncomputable def walkOccupancy {V : Type*} (k : ℕ) (w : Fin (k + 1) → V) (i : V) : ℕ :=
  {t : Fin (k + 1) | w t = i}.ncard

/-- Unique linear-quadratic equilibrium effort $x_i(S) = ((I - \eta G_S)^{-1}\mathbf 1)_i$ via its
walk series on $S$ (`main.tex`, eq. `\eqref{eq:lq}`; `online_appendix.tex`, line 729). -/
noncomputable def lqEffort {V : Type*} (G : Network V) (η : ℝ) (S : Set V) (i : V) : ℝ :=
  ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | (∀ t, w t ∈ S) ∧ w 0 = i}, walkWeight G η k w

/-- Nash earnings $\pi_i(S) = x_i(S)^2 / 2$ in team $S$ (`main.tex`, lines 189–190). -/
noncomputable def lqNashEarnings {V : Type*} (G : Network V) (η : ℝ) (S : Set V) (i : V) : ℝ :=
  (lqEffort G η S i) ^ 2 / 2

/-- Team proceeds $v(S) = \frac12 \sum_{i\in S} x_i(S)^2$ (`main.tex`, eq. `\eqref{eq:lq}`). -/
noncomputable def lqProceeds {V : Type*} (G : Network V) (η : ℝ) (S : Set V) : ℝ :=
  (∑ᶠ i ∈ S, (lqEffort G η S i) ^ 2) / 2

/-- Project $\gamma_D$ collecting all walks whose set of distinct visited members is exactly $D$
(`main.tex`, eq. `\eqref{eq:walks}`; `online_appendix.tex`, Proposition C.1(a)). -/
noncomputable def projectValue {V : Type*} (G : Network V) (η : ℝ) (D : Set V) : ℝ :=
  ∑' k : ℕ, ∑ᶠ w ∈ {w : Fin (k + 1) → V | range w = D}, walkValue G η k w

/-- Connectedness of a nonempty team $A \subseteq N$ along positive-weight links $g_{ij} > 0$
(`online_appendix.tex`, Section B.4, lines 426–427). -/
def IsConnectedSubnetwork {V : Type*} (G : Network V) (A : Set V) : Prop :=
  A.Nonempty ∧
    ∀ i ∈ A, ∀ j ∈ A,
      Relation.ReflTransGen (fun u w ↦ u ∈ A ∧ w ∈ A ∧ 0 < G.g u w) i j

/-! ## 4. Outside Options, Renegotiation, Weighted Costs, and Sequential Cases (`App. B & D`) -/

/-- Team surplus $w(S) = v(S) - \sum_{i\in S} r_i$ over outside options $r_i \ge 0$
(`online_appendix.tex`, Section B.1, lines 252–253). -/
noncomputable def surplusFn {V : Type*} (v : Set V → ℝ) (r : V → ℝ) (S : Set V) : ℝ :=
  v S - ∑ᶠ i ∈ S, r i

/-- Available surplus envelope $u(A) = \max_{T \subseteq A} w(T)$ (`online_appendix.tex`,
eq. `\eqref{eq:envelope}`). -/
noncomputable def availableSurplus {V : Type*} (w : Set V → ℝ) (A : Set V) : ℝ :=
  sSup {x : ℝ | ∃ T ⊆ A, x = w T}

/-- Nonempty strict record $S \in \mathcal E$: $w(S) > w(T)$ for every proper subset
$T \subsetneq S$, including $\varnothing$ (`online_appendix.tex`, lines 262–264). -/
def IsStrictRecord {V : Type*} (w : Set V → ℝ) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ T : Set V, T ⊂ S → w T < w S

/-- Generalized fair-division rent norm with outside options (`online_appendix.tex`,
eq. `\eqref{eq:fair-general}`): permits $\mathcal E$ and pays rents $\phi^u_i(S)$. -/
def IsGeneralFairRentNorm {V : Type*} (w : Set V → ℝ) (norm : DivisionNorm w) : Prop :=
  norm.menu = {S : Set V | IsStrictRecord w S} ∧
    ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = shapleyShare (availableSurplus w) S i

/-- Active-member removal sequence starting from pool $A$ until no permitted team remains
(`online_appendix.tex`, Theorems B.3(b) and D.4(b)). -/
inductive IsActiveRemovalSeq {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) :
    Set V → List V → Prop
  | nil {A : Set V} : permittedInPool norm A = ∅ → IsActiveRemovalSeq norm A []
  | cons {A : Set V} {i : V} {rest : List V} :
      i ∈ activeMembers norm A →
      IsActiveRemovalSeq norm (A \ {i}) rest →
      IsActiveRemovalSeq norm A (i :: rest)

/-- Total weighted best-offer charge along a removal sequence
(unit weights when $\kappa \equiv 1$). -/
noncomputable def weightedSeqCharge {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (κ : V → ℝ) : Set V → List V → ℝ
  | _, [] => 0
  | A, i :: rest => κ i * bestOffer norm A i + weightedSeqCharge norm κ (A \ {i}) rest

/-- Reassigned allocations
$X_\mu(S) = \{(1-\mu)b(S) + \mu z : z \in \mathbb R_+^S,\ \sum_{i\in S} z_i = v(S)\}$
under limited renegotiation $\mu \in [0, 1]$ (`online_appendix.tex`, Section D.1). -/
def RenegotiatedAllocations {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (μ : ℝ)
    (S : Set V) : Set (V → ℝ) :=
  {x : V → ℝ | ∃ z : V → ℝ, (∀ i ∈ S, 0 ≤ z i) ∧ (∑ᶠ i ∈ S, z i) = v S ∧
    ∀ i ∈ S, x i = (1 - μ) * norm.pay S i + μ * z i}

/-- Team $S$ operates under capacities $e$ and flexibility $\mu$ if some $x \in X_\mu(S)$ has
$x_i > e_i$ for every $i \in S$ (`online_appendix.tex`, lines 1219–1221). -/
def OperatesUnderReneg {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (μ : ℝ)
    (e : V → ℝ) (S : Set V) : Prop :=
  ∃ x ∈ RenegotiatedAllocations norm μ S, ∀ i ∈ S, e i < x i

/-- $\mu$-successful capacity vector (`online_appendix.tex`, lines 1222–1224). -/
def IsMuSuccessful {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (μ : ℝ)
    (e : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ e i) ∧ ∀ S ∈ norm.menu, ¬ OperatesUnderReneg norm μ e S

/-- Cost of total deterrence $C_\mu(b)$ under limited renegotiation (`online_appendix.tex`,
lines 1223–1224). -/
noncomputable def renegDeterrenceCost {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (μ : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ e : V → ℝ, IsMuSuccessful norm μ e ∧ c = ∑ᶠ i : V, e i}

/-- Weighted deterrence cost
$C^\kappa(A) = \min\{\sum_{i\in A} \kappa_i e_i : e \text{ successful on } A\}$
(`online_appendix.tex`, Section D.2, lines 1284–1285). -/
noncomputable def weightedDeterrenceCost {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (κ : V → ℝ) (A : Set V) : ℝ :=
  sInf {c : ℝ | ∃ e : V → ℝ, IsSuccessfulOn norm A e ∧ c = ∑ᶠ i ∈ A, κ i * e i}

/-- Harsanyi dividend $c_T(g) = \sum_{S \subseteq T} (-1)^{|T|-|S|} g(S)$ of a game $g$. -/
noncomputable def harsanyiDividend {V : Type*} (g : Set V → ℝ) (T : Set V) : ℝ :=
  ∑ᶠ S ∈ {S : Set V | S ⊆ T}, (-1 : ℝ) ^ (T.ncard - S.ncard) * g S

/-- Closed-form Hart–Mas-Colell weighted potential
$P^\omega_g(A) = \sum_{\varnothing \ne T \subseteq A} c_T(g) / \sum_{j\in T} \omega_j$
(`online_appendix.tex`, Section D.2, lines 1289–1295 and 1312–1318). -/
noncomputable def weightedPotential {V : Type*} (g : Set V → ℝ) (ω : V → ℝ) (A : Set V) : ℝ :=
  ∑ᶠ T ∈ {T : Set V | T.Nonempty ∧ T ⊆ A},
    harsanyiDividend g T / (∑ᶠ j ∈ T, ω j)

/-- Defining recursion of the Hart–Mas-Colell weighted potential (`online_appendix.tex`,
Section D.2, lines 1290–1293). -/
def IsWeightedPotential {V : Type*} (g : Set V → ℝ) (ω : V → ℝ) (Pω : Set V → ℝ) : Prop :=
  Pω ∅ = 0 ∧ ∀ A : Set V, A.Nonempty → (∑ᶠ i ∈ A, ω i * (Pω A - Pω (A \ {i}))) = g A

/-- Weighted Shapley shares
$\phi^{\omega,g}_i(A) = \omega_i [P^\omega_g(A) - P^\omega_g(A\setminus\{i\})]$
(`online_appendix.tex`, lines 1294–1297; Kalai & Samet 1987). -/
noncomputable def weightedShapleyShare {V : Type*} (g : Set V → ℝ) (ω : V → ℝ)
    (A : Set V) (i : V) : ℝ :=
  ω i * (weightedPotential g ω A - weightedPotential g ω (A \ {i}))

/-- Weighted fair-division rent norm (`online_appendix.tex`, Theorem D.4, lines 1329–1330). -/
def IsWeightedFairRentNorm {V : Type*} (w : Set V → ℝ) (ω : V → ℝ)
    (norm : DivisionNorm w) : Prop :=
  norm.menu = {S : Set V | IsStrictRecord w S} ∧
    ∀ S ∈ norm.menu, ∀ i ∈ S, norm.pay S i = weightedShapleyShare (availableSurplus w) ω S i

/-- Largest viable team $M(e) = \bigcup \{S \in \mathcal F : \forall i \in S, b_i(S) > e_i\}$
under sequential enforcement (`online_appendix.tex`, Section D.3, lines 1377–1381). -/
def largestViableTeam {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v) (e : V → ℝ) :
    Set V :=
  ⋃₀ {S ∈ norm.menu | ∀ i ∈ S, e i < norm.pay S i}

/-- Admissible sequential case-building policy $e_0, e_1, e_2, \dots$ (`online_appendix.tex`,
Section D.3, lines 1375–1385): starts at zero, never falls, raises at most one member's capacity per
period, has bounded total capacity, and eventually stops every team. -/
def IsSequentialPolicy {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (eSeq : ℕ → V → ℝ) : Prop :=
  (∀ i : V, eSeq 0 i = 0) ∧
    (∀ t : ℕ, ∀ i : V, eSeq t i ≤ eSeq (t + 1) i) ∧
    (∀ t : ℕ, {i : V | eSeq (t + 1) i ≠ eSeq t i}.Subsingleton) ∧
    (∃ T : ℕ, largestViableTeam norm (eSeq T) = ∅) ∧
    BddAbove (range (fun t : ℕ ↦ ∑ᶠ i : V, eSeq t i))

/-- Sequential enforcement objective: final total capacity plus $\lambda \sum_{t \ge 1} h(M_t)$
(`online_appendix.tex`, lines 1383–1384). -/
noncomputable def sequentialObjective {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (h : Set V → ℝ) (lam : ℝ) (eSeq : ℕ → V → ℝ) : ℝ :=
  (⨆ t : ℕ, ∑ᶠ i : V, eSeq t i) +
    lam * ∑' t : ℕ, h (largestViableTeam norm (eSeq (t + 1)))

/-- Objective of a single-member-per-period removal order $\sigma$ (`online_appendix.tex`,
Proposition D.5, lines 1388–1391). -/
noncomputable def sequentialOrderValue {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (h : Set V → ℝ) (lam : ℝ) (σ : Fin (univ : Set V).ncard ≃ V) : ℝ :=
  ∑ k : Fin (univ : Set V).ncard,
    (norm.pay (remainingPool σ k) (σ k) + lam * h (remainingPool σ k \ {σ k}))

/-- Sequential policy charging member $\sigma_k$ her pay $b_{\sigma_k}(R_k)$ in period $k+1$
(`online_appendix.tex`, Proposition D.5, lines 1392–1393). -/
noncomputable def sequentialOrderPolicy {V : Type*} {v : Set V → ℝ} (norm : DivisionNorm v)
    (σ : Fin (univ : Set V).ncard ≃ V) (t : ℕ) (i : V) : ℝ :=
  open scoped Classical in
  if (σ.symm i : ℕ) < t then norm.pay (remainingPool σ (σ.symm i)) i else 0

end Deterrence
