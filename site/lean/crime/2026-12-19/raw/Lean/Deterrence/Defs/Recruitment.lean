/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs

/-!
# Recruitment Procedures, Extensive Game Forms, and Obvious Strategy-Proofness (`v28`)

Foundational mechanism-design primitives for *Strategic Fairness in Criminal Networks*
(`current version/main.tex`
Sections 3–6 and `current version/online_appendix.tex` Appendices A–D, Sorokin, Nesterov &
Savvateev, December 2026).

All public definitions avoid implementation-only typeclass binders (`[Fintype]`, `[DecidableEq]`)
so that `PaperInterface.lean` exposes a clean, human-auditable specification surface.
-/

namespace Deterrence

open Set

/-! ## 1. Contracts, Plans, Viability, and Menus (`main.tex` §3 & §5) -/

/-- A **contract** $(S, p)$ (`main.tex`, Section 3, lines 370–372): a nonempty team $S \subseteq N$
and strictly positive payments $p_i > 0$ ($i \in S$) exhausting $v(S)$, normalized to zero outside
$S$ so contract equality is extensional on $(S, p|_S)$. -/
@[ext]
structure Contract {V : Type*} (v : Set V → ℝ) where
  team : Set V
  pay : V → ℝ
  nonempty : team.Nonempty
  pay_pos : ∀ i ∈ team, 0 < pay i
  pay_sum : (∑ᶠ i ∈ team, pay i) = v team
  pay_outside : ∀ i ∉ team, pay i = 0

/-- An enforcement **plan** assigns each member $i$ a nonnegative expected loss $e_i \ge 0$
(`main.tex`, Section 1, line 173). -/
def IsPlan {V : Type*} (e : V → ℝ) : Prop :=
  ∀ i : V, 0 ≤ e i

/-- A contract $(S, p)$ is **viable** at plan $e$ if every member's pay strictly exceeds her loss
(`main.tex`, Section 3, lines 433–434). -/
def Contract.IsViable {V : Type*} {v : Set V → ℝ} (c : Contract v) (e : V → ℝ) : Prop :=
  ∀ i ∈ c.team, e i < c.pay i

/-- Plan $e$ **blocks** contract $c$ if $c$ is not viable at $e$ (equality keeps a member out;
`main.tex`, Section 1, line 178 & Section 3, line 434). -/
def BlocksContract {V : Type*} {v : Set V → ℝ} (e : V → ℝ) (c : Contract v) : Prop :=
  ¬ c.IsViable e

/-- Plan $e$ **blocks team** $S$ under menu $\Gamma$ if it blocks every contract for $S$ in
$\Gamma$ (`main.tex`, Section 5, lines 590–591). -/
def BlocksTeam {V : Type*} {v : Set V → ℝ} (menu : Set (Contract v)) (e : V → ℝ)
    (S : Set V) : Prop :=
  ∀ c ∈ menu, c.team = S → BlocksContract e c

/-- A contract $c = (S, p) \in \Gamma$ is **essential** under menu $\Gamma$ if it is viable at
some plan that blocks every proper subteam $T \subsetneq S$ under $\Gamma$
(`main.tex`, Section 5, lines 592–593 and 598–599). -/
def IsEssential {V : Type*} {v : Set V → ℝ} (menu : Set (Contract v)) (c : Contract v) : Prop :=
  c ∈ menu ∧ ∃ e : V → ℝ, IsPlan e ∧ c.IsViable e ∧
    ∀ T : Set V, T.Nonempty → T ⊂ c.team → BlocksTeam menu e T

/-- Net payoff of member $i$ with loss $t$ from recruitment outcome $o \in \{\varnothing\} \cup
\mathrm{Contract}(v)$: $p_i - t$ if $i \in S$, and $0$ otherwise (`main.tex`, lines 382–383). -/
noncomputable def memberPayoff {V : Type*} {v : Set V → ℝ} (o : Option (Contract v))
    (i : V) (t : ℝ) : ℝ :=
  open scoped Classical in
  match o with
  | none => 0
  | some c => if i ∈ c.team then c.pay i - t else 0

/-! ## 2. Extensive-Form Protocols, Paths, Perfect Recall, and Strategies (`main.tex` §3) -/

/-- Information sets and available (possibly infinite, nonempty) action sets per player
(`main.tex`, Section 3, lines 362–368). -/
structure InfoStructure.{u, w} (V : Type u) where
  InfoSet : V → Type w
  Act : ∀ {i : V}, InfoSet i → Type w
  act_nonempty : ∀ {i : V} (I : InfoSet i), Nonempty (Act I)

/-- A deterministic extensive game tree over information structure `S` with terminal outcomes in
`O`. Every node tagged with information set `I` shares the action set `S.Act I`. -/
inductive GameTree {V : Type*} (S : InfoStructure V) (O : Type*) where
  | term : O → GameTree S O
  | node {i : V} (I : S.InfoSet i) (next : S.Act I → GameTree S O) : GameTree S O

/-- Uniform finite depth bound: every path in `t` has length at most `d` (`main.tex`, line 367). -/
def GameTree.BoundedDepth {V : Type*} {S : InfoStructure V} {O : Type*} :
    GameTree S O → ℕ → Prop
  | .term _, _ => True
  | .node _ _, 0 => False
  | .node _ next, d + 1 => ∀ a, (next a).BoundedDepth d

/-- A history (path) in a game tree from root `t` down to subtree `sub`. -/
inductive TreePath {V : Type*} {S : InfoStructure V} {O : Type*} :
    GameTree S O → GameTree S O → Type _ where
  | nil (t : GameTree S O) : TreePath t t
  | cons {i : V} {I : S.InfoSet i} {next : S.Act I → GameTree S O}
      (a : S.Act I) {sub : GameTree S O} (rest : TreePath (next a) sub) :
      TreePath (.node I next) sub

/-- One own move `(I, a)` of member `j` recorded in her perfect-recall experience. -/
abbrev OwnMove {V : Type*} (S : InfoStructure V) (j : V) :=
  (I : S.InfoSet j) × S.Act I

/-- Member `j`'s ordered sequence of own `(information set, action)` pairs strictly preceding the
end of path `p`. -/
noncomputable def TreePath.experience {V : Type*} {S : InfoStructure V} {O : Type*} (j : V) :
    ∀ {t sub : GameTree S O}, TreePath t sub → List (OwnMove S j)
  | _, _, .nil _ => []
  | _, _, @TreePath.cons _ _ _ i I _ a _ rest =>
    open scoped Classical in
    if h : i = j then
      (h ▸ (⟨I, a⟩ : OwnMove S i)) :: rest.experience j
    else
      rest.experience j

/-- **Perfect recall** (Kuhn / Osborne–Rubinstein; `main.tex`, line 368): any two histories
reaching the same information set `I` of member `i` share the exact same sequence of `i`'s own
prior information sets and actions. -/
def GameTree.PerfectRecall {V : Type*} {S : InfoStructure V} {O : Type*}
    (t : GameTree S O) : Prop :=
  ∀ {i : V} (I : S.InfoSet i)
    {next₁ next₂ : S.Act I → GameTree S O}
    (p₁ : TreePath t (.node I next₁))
    (p₂ : TreePath t (.node I next₂)),
    p₁.experience i = p₂.experience i

/-- A recruitment **protocol** (`main.tex`, lines 362–372): a deterministic extensive game form of
finite depth with perfect recall whose terminal histories specify either no team (`none`) or a
contract (`some c`). -/
structure Protocol.{u, w} (V : Type u) (v : Set V → ℝ) where
  info : InfoStructure.{u, w} V
  tree : GameTree info (Option (Contract v))
  finite_depth : ∃ D : ℕ, tree.BoundedDepth D
  perfect_recall : tree.PerfectRecall

/-- A pure strategy of member `i` assigns an available action to each of her information sets
(`main.tex`, lines 375–376). -/
abbrev Strategy {V : Type*} (S : InfoStructure V) (i : V) :=
  ∀ I : S.InfoSet i, S.Act I

/-- A strategy profile for all members. -/
abbrev StrategyProfile {V : Type*} (S : InfoStructure V) :=
  ∀ i : V, Strategy S i

/-- Terminal outcome reached when play continues from subtree `t` under strategy profile `σ`. -/
def GameTree.play {V : Type*} {S : InfoStructure V} {O : Type*}
    (σ : StrategyProfile S) : GameTree S O → O
  | .term o => o
  | .node I next => GameTree.play σ (next (σ _ I))

/-- Strategy profile `σ` follows path `p` from its root to its target subtree. -/
def TreePath.FollowedBy {V : Type*} {S : InfoStructure V} {O : Type*}
    (σ : StrategyProfile S) : ∀ {t sub : GameTree S O}, TreePath t sub → Prop
  | _, _, .nil _ => True
  | _, _, @TreePath.cons _ _ _ j I _ a _ rest =>
    σ j I = a ∧ rest.FollowedBy σ

/-- First member along the common play path of two strategy profiles `σ₁, σ₂` whose actions differ,
or `none` if both follow the exact same terminal path (`main.tex`, Lemma 1). -/
noncomputable def firstDisagreementMover {V : Type*} {S : InfoStructure V} {O : Type*}
    (σ₁ σ₂ : StrategyProfile S) : GameTree S O → Option V
  | .term _ => none
  | .node (i := i) I next =>
    open scoped Classical in
    if σ₁ i I = σ₂ i I then
      firstDisagreementMover σ₁ σ₂ (next (σ₁ i I))
    else
      some i

/-- Strategy `σi` of member `i` can reach information set `I` in tree `t`: there exists an
opponent strategy profile under which play reaches some history in `I`. -/
def CanReach {V : Type*} {S : InfoStructure V} {O : Type*}
    (t : GameTree S O) {i : V} (σi : Strategy S i) (I : S.InfoSet i) : Prop :=
  ∃ (σ : StrategyProfile S) (next : S.Act I → GameTree S O)
    (p : TreePath t (.node I next)),
    σ i = σi ∧ p.FollowedBy σ

/-- **Earliest point of departure** between `σi` and `σi'` (Li 2017, Definition 2; `main.tex`,
lines 398–400; `online_appendix.tex`, lines 375–377): `σi` and `σi'` prescribe different actions
at `I`, both can reach `I`, and they agree at every information set of `i` strictly before `I`. -/
def IsEarliestDeparture {V : Type*} {S : InfoStructure V} {O : Type*}
    (t : GameTree S O) {i : V} (σi σi' : Strategy S i) (I : S.InfoSet i) : Prop :=
  σi I ≠ σi' I ∧
  CanReach t σi I ∧
  CanReach t σi' I ∧
  ∀ (next : S.Act I → GameTree S O) (p : TreePath t (.node I next)),
    ∀ m ∈ p.experience i, σi m.1 = σi' m.1

/-! ## 3. Recruitment Procedures, Solution Concepts, Reliability, and $R(M)$ (`main.tex` §3) -/

/-- A **recruitment procedure** $M$ (`main.tex`, lines 374–376): a protocol together with a
prescribed strategy for each member at each possible loss. -/
structure Procedure.{u, w} (V : Type u) (v : Set V → ℝ) where
  protocol : Protocol.{u, w} V v
  prescribed : ∀ i : V, ℝ → Strategy protocol.info i

/-- Prescribed outcome $F_M(e)$ at plan $e$ (`main.tex`, line 467). -/
def prescribedOutcome {V : Type*} {v : Set V → ℝ} (M : Procedure V v) (e : V → ℝ) :
    Option (Contract v) :=
  M.protocol.tree.play (fun i ↦ M.prescribed i (e i))

/-- All terminal contracts specified by protocol `P`, on or off the prescribed path
($\Gamma(M)$, `main.tex`, lines 439–440). -/
def Protocol.menu {V : Type*} {v : Set V → ℝ} (P : Protocol V v) : Set (Contract v) :=
  {c : Contract v | Nonempty (TreePath P.tree (.term (some c)))}

/-- Menu $\Gamma(M)$ of recruitment procedure $M$. -/
def Procedure.menu {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Set (Contract v) :=
  M.protocol.menu

/-- Payoffs member `i` (with loss `tLoss`) can obtain when play continues from any history `h ∈ I`
under `σi` and arbitrary strategies `σ_{-i}` of the others (`online_appendix.tex`, App. B.1). -/
def continuationPayoffs {V : Type*} {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (I : P.info.InfoSet i)
    (σi : Strategy P.info i) (tLoss : ℝ) : Set ℝ :=
  {u : ℝ | ∃ (next : P.info.Act I → GameTree P.info (Option (Contract v)))
    (_ : Nonempty (TreePath P.tree (.node I next)))
    (σ : StrategyProfile P.info),
    σ i = σi ∧ u = memberPayoff (GameTree.play σ (.node I next)) i tLoss}

/-- **Obvious dominance** (`main.tex`, lines 385–402; `online_appendix.tex`, App. B.1;
Li 2017, Defs. 2–3): at every earliest point of departure `I` against any alternative `σi'`,
$\inf_{h\in I, \sigma_{-i}} u_i(h, \sigma_i, \sigma_{-i}; t) \ge
 \sup_{h'\in I, \sigma'_{-i}} u_i(h', \sigma'_i, \sigma'_{-i}; t)$. -/
def IsObviouslyDominant {V : Type*} {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (σi : Strategy P.info i) (tLoss : ℝ) : Prop :=
  ∀ (σi' : Strategy P.info i) (I : P.info.InfoSet i),
    IsEarliestDeparture P.tree σi σi' I →
    sSup (continuationPayoffs P I σi' tLoss) ≤ sInf (continuationPayoffs P I σi tLoss)

/-- **Weak dominance** (`main.tex`, lines 391–394): optimal against every fixed strategy profile of
the others. -/
def IsWeaklyDominant {V : Type*} {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (σi : Strategy P.info i) (tLoss : ℝ) : Prop :=
  ∀ (σi' : Strategy P.info i) (σ : StrategyProfile P.info),
    open scoped Classical in
    memberPayoff (P.tree.play (Function.update σ i σi')) i tLoss ≤
      memberPayoff (P.tree.play (Function.update σ i σi)) i tLoss

/-- **Ex post equilibrium** (`main.tex`, lines 390–391): at every plan `e`, each member's
prescribed strategy is optimal provided the others follow theirs. -/
def IsExPostEquilibrium {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Prop :=
  ∀ (e : V → ℝ), IsPlan e → ∀ (i : V) (σi' : Strategy M.protocol.info i),
    open scoped Classical in
    memberPayoff
        (M.protocol.tree.play (Function.update (fun j ↦ M.prescribed j (e j)) i σi'))
        i (e i) ≤
      memberPayoff (prescribedOutcome M e) i (e i)

/-- **Voluntary participation** (`main.tex`, lines 435–436): prescribed play selects only viable
contracts at every plan $e \in \mathbb R_+^N$. -/
def HasVoluntaryParticipation {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Prop :=
  ∀ (e : V → ℝ), IsPlan e → ∀ c : Contract v, prescribedOutcome M e = some c → c.IsViable e

/-- **OSP procedure** ($M \in \mathcal M$; `main.tex`, lines 385–387 and 435–437): each member's
prescribed strategy is obviously dominant at every nonnegative loss, and prescribed play satisfies
voluntary participation. -/
def IsOSPProcedure {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Prop :=
  (∀ (i : V) (t : ℝ), 0 ≤ t → IsObviouslyDominant M.protocol (M.prescribed i t) t) ∧
    HasVoluntaryParticipation M

/-- A procedure is **reliable** (`main.tex`, lines 440–441) if at every plan $e \in \mathbb R_+^N$,
prescribed play recruits a team whenever some menu contract in $\Gamma(M)$ is viable. -/
def IsReliable {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Prop :=
  ∀ (e : V → ℝ), IsPlan e → (∃ c ∈ M.menu, c.IsViable e) → (prescribedOutcome M e).isSome

/-- Total costs $\sum_i e_i$ of plans $e \in \mathbb R_+^N$ that stop recruitment ($F_M(e) =
\varnothing$; `main.tex`, line 471). -/
def stoppingCosts {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : Set ℝ :=
  {c : ℝ | ∃ e : V → ℝ, IsPlan e ∧ prescribedOutcome M e = none ∧ c = ∑ᶠ i : V, e i}

/-- **Cost of stopping recruitment** $R(M) = \inf\{\sum_i e_i : F_M(e) = \varnothing\}$
(`main.tex`, lines 469–472). -/
noncomputable def stoppingCost {V : Type*} {v : Set V → ℝ} (M : Procedure V v) : ℝ :=
  sInf (stoppingCosts M)

/-! ## 4. Division Rules, Reliable Implementation, and Population Monotonicity (`main.tex` §§3–6) -/

/-- A **division rule** fixes one contract $(S, b(S))$ for every nonempty team $S \subseteq N$
(`main.tex`, line 443). -/
structure DivisionRule {V : Type*} (v : Set V → ℝ) where
  contract : ∀ S : Set V, S.Nonempty → Contract v
  team_eq : ∀ S (hS : S.Nonempty), (contract S hS).team = S

/-- The full menu $\{(S, b(S)) : S \neq \varnothing\}$ of a division rule (`main.tex`, line 599). -/
def DivisionRule.fullMenu {V : Type*} {v : Set V → ℝ} (b : DivisionRule v) : Set (Contract v) :=
  {c : Contract v | ∃ (S : Set V) (hS : S.Nonempty), c = b.contract S hS}

/-- Pay of member $i$ in nonempty team $S$ under division rule $b$. -/
def DivisionRule.payOf {V : Type*} {v : Set V → ℝ} (b : DivisionRule v)
    (S : Set V) (hS : S.Nonempty) (i : V) : ℝ :=
  (b.contract S hS).pay i

/-- Procedure $M$ **reliably implements** division rule $b$ (`main.tex`, lines 443–446): every
contract in $\Gamma(M)$ belongs to $b$'s full menu, voluntary participation holds, and prescribed
play recruits whenever any team is viable under $b$ (including teams absent from $\Gamma(M)$). -/
def ReliablyImplements {V : Type*} {v : Set V → ℝ} (M : Procedure V v) (b : DivisionRule v) :
    Prop :=
  HasVoluntaryParticipation M ∧
  M.menu ⊆ b.fullMenu ∧
  ∀ (e : V → ℝ), IsPlan e → (∃ c ∈ b.fullMenu, c.IsViable e) → (prescribedOutcome M e).isSome

/-- A division rule $b$ is **population monotonic** if no member's pay falls as partners join
(`main.tex`, lines 448–449). -/
def IsRulePopMonotonic {V : Type*} {v : Set V → ℝ} (b : DivisionRule v) : Prop :=
  ∀ (T A : Set V) (hT : T.Nonempty) (hA : A.Nonempty), T ⊆ A → ∀ i ∈ T,
    b.payOf T hT i ≤ b.payOf A hA i

/-- A division rule $b$ is **fair division** if it pays every nonempty team its members' Shapley
shares (`main.tex`, Section 4, lines 484–485). -/
def IsFairDivisionRule {V : Type*} (v : Set V → ℝ) (b : DivisionRule v) : Prop :=
  ∀ (S : Set V) (hS : S.Nonempty) (i : V), i ∈ S → b.payOf S hS i = shapleyShare v S i

/-- The **Shapley value** of $v$ is **population monotonic** if $\phi_i(T) \le \phi_i(A)$ whenever
$i \in T \subseteq A$ (`main.tex`, Section 6, lines 660–661; `online_appendix.tex`, App. C). -/
def IsShapleyPopMonotonic {V : Type*} (v : Set V → ℝ) : Prop :=
  ∀ (T A : Set V), T ⊆ A → ∀ i ∈ T, shapleyShare v T i ≤ shapleyShare v A i

/-- All Shapley shares are strictly positive (`online_appendix.tex`, Propositions C.2 & C.3). -/
def HasPositiveShapleyShares {V : Type*} (v : Set V → ℝ) : Prop :=
  ∀ (A : Set V), ∀ i ∈ A, 0 < shapleyShare v A i

/-- The **Shapley plan** associated with targeting order $\sigma : \mathrm{Fin}\,|N| \simeq N$:
assigns each member $\sigma(k)$ her Shapley share in the remaining pool $R_k = \{\sigma(m) : m \ge
k\}$ (`main.tex`, Theorem 1; `online_appendix.tex`, Section C.3). -/
noncomputable def shapleyPlan {V : Type*} (v : Set V → ℝ)
    (σ : Fin (univ : Set V).ncard ≃ V) (i : V) : ℝ :=
  shapleyShare v (remainingPool σ (σ.symm i)) i

/-- A **strict last choice** among teams viable under division rule $b$ at plan $e$
(`online_appendix.tex`, Section C.5, lines 676–678): member $i$ belongs to viable team $S$ and at
least one other viable team $S'$, and earns strictly less in $S$ than in every other viable team
containing her. -/
def IsStrictLastChoice {V : Type*} {v : Set V → ℝ} (b : DivisionRule v) (e : V → ℝ)
    (S : Set V) (i : V) : Prop :=
  ∃ (hS : S.Nonempty), (b.contract S hS).IsViable e ∧ i ∈ S ∧
    (∃ (S' : Set V) (hS' : S'.Nonempty), S' ≠ S ∧ i ∈ S' ∧ (b.contract S' hS').IsViable e) ∧
    ∀ (S' : Set V) (hS' : S'.Nonempty), S' ≠ S → i ∈ S' → (b.contract S' hS').IsViable e →
      b.payOf S hS i < b.payOf S' hS' i

/-! ## 5. Sequential Invitations for a Division Rule (`main.tex` §§3–4 & App. C.2) -/

/-- Information structure for sequential invitations in a finite pool: each decision node is
uniquely identified by the public reply history `hist : List Bool`, the current pool $A$, and the
remaining ordered invitee list $L$ (perfect information), with binary accept (`true`) / decline
(`false`) actions. -/
def invitationInfo.{u} (V : Type u) : InfoStructure.{u, u} V where
  InfoSet _ := List Bool × Set V × List V
  Act _ := ULift.{u} Bool
  act_nonempty _ := ⟨ULift.up false⟩

/-- Game tree of sequential invitations for division rule `b`, starting from pool `A` with ordered
invitee list `order`, remaining unasked invitees `rem`, and public reply history `hist`
(`main.tex`, lines 450–454). Using fuel `(order.length + 1)^2` makes termination structural and
bounded depth manifest. -/
noncomputable def invitationTreeAux {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ℕ → List Bool → Set V → List V → GameTree (invitationInfo V) (Option (Contract v))
  | 0, _, _, _ => .term none
  | _ + 1, _, A, [] =>
    open scoped Classical in
    if hA : A.Nonempty then .term (some (b.contract A hA)) else .term none
  | fuel + 1, hist, A, i :: rem =>
    open scoped Classical in
    if i ∈ A then
      .node (i := i) (hist, A, i :: rem) fun accept ↦
        match accept.down with
        | true => invitationTreeAux b order fuel (true :: hist) A rem
        | false =>
          let A' := A \ {i}
          invitationTreeAux b order fuel (false :: hist) A' (order.filter (· ∈ A'))
    else
      invitationTreeAux b order fuel hist A rem

/-- Canonical fuel sufficient for sequential invitations over `order` (`order.length` rounds of at
most `order.length` asks each, plus terminal leaves). -/
def invitationFuel {V : Type*} (order : List V) : ℕ :=
  (order.length + 1) * (order.length + 1)

/-- Sequential invitations tree starting from pool `A₀` in the fixed order `order`
(`main.tex`, lines 450–454; `online_appendix.tex`, Section C.2). -/
noncomputable def invitationTree {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (A₀ : Set V) (order : List V) :
    GameTree (invitationInfo V) (Option (Contract v)) :=
  open scoped Classical in
  invitationTreeAux b order (invitationFuel order) [] A₀ (order.filter (· ∈ A₀))

/-- Sincere acceptance strategy for invitations under rule `b`: accept at `(hist, A, L)` iff the
offer `b_i(A)` strictly exceeds member `i`'s loss `t` (`main.tex`, line 454). -/
noncomputable def sincereInvitationStrategy {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (i : V) (t : ℝ) : Strategy (invitationInfo V) i :=
  open scoped Classical in
  fun I ↦ ULift.up (if hA : I.2.1.Nonempty then decide (t < b.payOf I.2.1 hA i) else false)

/-- Condition that `order : List V` is a duplicate-free enumeration of pool `A₀` (`main.tex`,
lines 450–451). -/
def IsOrderOf {V : Type*} (A₀ : Set V) (order : List V) : Prop :=
  order.Nodup ∧ ∀ i : V, i ∈ order ↔ i ∈ A₀

/-- Helper predicate: a recruitment procedure `M` is **sequential invitations** for rule `b` on
pool `A₀` in order `order` with sincere strategies. -/
def IsInvitationsProcedure.{u} {V : Type u} {v : Set V → ℝ}
    (b : DivisionRule v) (A₀ : Set V) (order : List V) (M : Procedure.{u, u} V v) : Prop :=
  ∃ h : M.protocol.info = invitationInfo V,
    (h ▸ M.protocol.tree) = invitationTree b A₀ order ∧
    ∀ i t, (h ▸ M.prescribed i t) = sincereInvitationStrategy b i t

end Deterrence
