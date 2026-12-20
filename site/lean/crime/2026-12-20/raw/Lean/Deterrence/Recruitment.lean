/-
Copyright (c) 2026 C. Sorokin, A. Nesterov, and A. Savvateev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Constantine Sorokin, Alexander Nesterov, Alexei Savvateev
-/
import Deterrence.Defs.Examples
import Deterrence.Defs.Recruitment
import Deterrence.Shapley

/-!
# Extensive-Form Protocols, Obvious Strategy-Proofness, and Main Recruitment Theorems

Core extensive-form, perfect-recall, and obvious strategy-proofness (OSP) theory for
*Strategic Fairness in Criminal Networks*
(`current version/main.tex` §§2–6 and `online_appendix.tex` Apps. A–C),
proving:

- Solution-concept hierarchy (`prop_osp_implies_weak_and_expost`, App. B.1);
- Linked-pair ex-post bound (`prop_pair_expost_bound`, §2 & App. B.2);
- Lemma 1 (`lemma_first_disagreement`, `main.tex` Proofs) and Lemma A.2
  (`lemma_full_team_recruitment`, App. A.2);
- First-varying-node box pay bound (`pay_bound_on_box`, App. A.4 eq. `\eqref{eq:cap}`) and
  generalized pool-box upper bound (`bound_from_pool_box`, reusable in `Connected.lean`);
- Sequential invitations for population-monotonic rules (`prop_pop_monotonic_invitations`, §3);
- Theorem C.1 (`thm_pop_monotonic_opt`, App. C.1, also yielding Theorem 1);
- Characterization of reliable rule implementation (`prop_reliable_rule_impl_char`, §5);
- Theorem 2 (`thm_essential_divisions`, §5).
-/

namespace Deterrence

open Set

/-! ## 1. Local Finite-Sum and Contract Helpers -/

private lemma finsum_mem_nonneg {V : Type*} [Finite V] {s : Set V} {f : V → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ᶠ i ∈ s, f i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_nonneg fun i hi ↦ hf i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_le {V : Type*} [Finite V] {s : Set V} {f g : V → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ᶠ i ∈ s, f i) ≤ ∑ᶠ i ∈ s, g i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_le_sum fun i hi ↦ h i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_lt {V : Type*} [Finite V] {s : Set V} (hne : s.Nonempty) {f g : V → ℝ}
    (h : ∀ i ∈ s, f i < g i) : (∑ᶠ i ∈ s, f i) < ∑ᶠ i ∈ s, g i := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum f hs, finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_lt_sum_of_nonempty (hs.toFinset_nonempty.mpr hne) fun i hi ↦
    h i (hs.mem_toFinset.mp hi)

private lemma finsum_mem_split_singleton {V : Type*} [Finite V] {A : Set V} {i : V}
    (hi : i ∈ A) (f : V → ℝ) :
    f i + (∑ᶠ j ∈ A \ {i}, f j) = ∑ᶠ j ∈ A, f j := by
  have h := finsum_mem_add_sdiff (f := f) (singleton_subset_iff.mpr hi) (toFinite A)
  rwa [finsum_mem_singleton] at h

private lemma finsum_mem_const {V : Type*} [Finite V] (s : Set V) (c : ℝ) :
    (∑ᶠ _ ∈ s, c) = (s.ncard : ℝ) * c := by
  have hs : s.Finite := toFinite s
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, ← ncard_eq_toFinset_card s hs,
    nsmul_eq_mul]

/-- Every member's pay in a contract is bounded above by the team's proceeds. -/
theorem Contract.pay_le_proceeds {V : Type*} [Finite V] {v : Set V → ℝ}
    (c : Contract v) {i : V} (hi : i ∈ c.team) :
    c.pay i ≤ v c.team := by
  have hsplit := finsum_mem_split_singleton hi c.pay
  rw [c.pay_sum] at hsplit
  have hrest : 0 ≤ ∑ᶠ j ∈ c.team \ {i}, c.pay j :=
    finsum_mem_nonneg fun j hj ↦ (c.pay_pos j hj.1).le
  linarith

/-- Any viable contract in a menu contains an essential viable contract in the same menu. -/
theorem exists_essential_of_viable {V : Type*} [Finite V] {v : Set V → ℝ}
    {menu : Set (Contract v)} {e : V → ℝ} (he : IsPlan e)
    {c₀ : Contract v} (hc₀_mem : c₀ ∈ menu) (hc₀_viab : c₀.IsViable e) :
    ∃ c : Contract v, IsEssential menu c ∧ c.team ⊆ c₀.team ∧ c.IsViable e := by
  let Sset : Set (Set V) :=
    {T : Set V | T ⊆ c₀.team ∧ ∃ c ∈ menu, c.team = T ∧ c.IsViable e}
  have hne : Sset.Nonempty := ⟨c₀.team, Subset.rfl, c₀, hc₀_mem, rfl, hc₀_viab⟩
  obtain ⟨S, ⟨hS_sub, c, hc_mem, hc_team, hc_viab⟩, hmin⟩ :=
    Set.exists_min_image Sset Set.ncard (toFinite Sset) hne
  refine ⟨c, ⟨hc_mem, e, he, hc_viab, ?_⟩, hc_team ▸ hS_sub, hc_viab⟩
  intro T _ hTS c' hc'_mem hc'_team hc'_viab
  rw [hc_team] at hTS
  have hT_mem : T ∈ Sset := ⟨hTS.subset.trans hS_sub, c', hc'_mem, hc'_team, hc'_viab⟩
  exact (ncard_lt_ncard hTS (toFinite S)).not_ge (hmin T hT_mem)

/-! ## 2. Extensive-Form Trees, Perfect Recall, and Obvious Dominance API -/

/-- Monotonicity of uniform finite depth bounds. -/
theorem GameTree.BoundedDepth.mono {V : Type*} {S : InfoStructure V} {O : Type*}
    {t : GameTree S O} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    t.BoundedDepth d₁ → t.BoundedDepth d₂ := by
  induction t generalizing d₁ d₂ with
  | term _ => intro _; trivial
  | node I next ih =>
    cases d₁ with
    | zero => intro hf; exact False.elim hf
    | succ k₁ =>
      cases d₂ with
      | zero => omega
      | succ k₂ =>
        intro hb a
        exact ih a (Nat.le_of_succ_le_succ h) (hb a)

/-- Concatenation of two composable paths in a game tree. -/
def TreePath.append {V : Type*} {S : InfoStructure V} {O : Type*}
    {t₁ t₂ t₃ : GameTree S O} :
    TreePath t₁ t₂ → TreePath t₂ t₃ → TreePath t₁ t₃
  | .nil _, q => q
  | .cons a rest, q => .cons a (rest.append q)

/-- Experience along a concatenated path is the concatenation of experiences. -/
theorem experience_append {V : Type*} {S : InfoStructure V} {O : Type*}
    (j : V) {t₁ t₂ t₃ : GameTree S O} (p : TreePath t₁ t₂) (q : TreePath t₂ t₃) :
    (p.append q).experience j = p.experience j ++ q.experience j := by
  induction p with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [TreePath.append, TreePath.experience]
    split_ifs
    · simp [ih q]
    · exact ih q

/-- A profile follows a concatenated path iff it follows both pieces. -/
theorem TreePath.followedBy_append {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ : StrategyProfile S} {t₁ t₂ t₃ : GameTree S O}
    (p : TreePath t₁ t₂) (q : TreePath t₂ t₃) :
    (p.append q).FollowedBy σ ↔ p.FollowedBy σ ∧ q.FollowedBy σ := by
  induction p with
  | nil _ => simp [TreePath.append, TreePath.FollowedBy]
  | cons a rest ih => simp [TreePath.append, TreePath.FollowedBy, ih, and_assoc]

/-- Following a path `p : TreePath t sub` preserves the terminal play outcome. -/
theorem play_eq_of_followedBy {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ : StrategyProfile S} {t sub : GameTree S O} (p : TreePath t sub)
    (hp : p.FollowedBy σ) :
    t.play σ = sub.play σ := by
  induction p with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [GameTree.play, hp.1]
    exact ih hp.2

/-- Play under any strategy profile reaches its terminal outcome along some tree path. -/
theorem play_mem_path {V : Type*} {S : InfoStructure V} {O : Type*}
    (t : GameTree S O) (σ : StrategyProfile S) :
    Nonempty (TreePath t (.term (t.play σ))) := by
  induction t with
  | term o => exact ⟨.nil (.term o)⟩
  | node I next ih =>
    rcases ih (σ _ I) with ⟨p⟩
    exact ⟨.cons (σ _ I) p⟩

/-- A strategy profile follows path `p` iff every member agrees with every own move in `p`. -/
theorem TreePath.followedBy_iff_experience {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ : StrategyProfile S} {t sub : GameTree S O} (p : TreePath t sub) :
    p.FollowedBy σ ↔ ∀ (j : V) (m : OwnMove S j), m ∈ p.experience j → σ j m.1 = m.2 := by
  induction p with
  | nil _ =>
    simp [TreePath.FollowedBy, TreePath.experience]
  | @cons i I next a sub rest ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨ha, hrest⟩ j m hm
      simp only [TreePath.experience] at hm
      by_cases h : i = j
      · subst h
        rw [dif_pos rfl] at hm
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact ha
        · exact (ih.mp hrest) i m hm'
      · simp only [dif_neg h] at hm
        exact (ih.mp hrest) j m hm
    · intro hall
      refine ⟨?_, ih.mpr fun j m hm ↦ ?_⟩
      · have hmem : (⟨I, a⟩ : OwnMove S i) ∈ (TreePath.cons a rest).experience i := by
          simp [TreePath.experience]
        exact hall i ⟨I, a⟩ hmem
      · apply hall j m
        simp only [TreePath.experience]
        split_ifs
        · exact List.mem_cons_of_mem _ hm
        · exact hm

/-- Any move in `p.experience j` splits `p` into a prefix reaching that information set and a
suffix starting with that action. -/
lemma exists_split_of_mem_experience {V : Type*} {S : InfoStructure V} {O : Type*}
    {j : V} {t sub : GameTree S O} (p : TreePath t sub) {m : OwnMove S j}
    (hm : m ∈ p.experience j) :
    ∃ (next : S.Act m.1 → GameTree S O) (p₁ : TreePath t (.node m.1 next))
      (p₂ : TreePath (next m.2) sub),
      p = p₁.append (.cons m.2 p₂) := by
  induction p with
  | nil _ => simp [TreePath.experience] at hm
  | @cons i I next a sub rest ih =>
    simp only [TreePath.experience] at hm
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl] at hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact ⟨next, .nil (.node I next), rest, rfl⟩
      · rcases ih hm' with ⟨next', p₁', p₂', hEq⟩
        refine ⟨next', .cons a p₁', p₂', ?_⟩
        simp [TreePath.append, hEq]
    · simp only [dif_neg h] at hm
      rcases ih hm with ⟨next', p₁', p₂', hEq⟩
      refine ⟨next', .cons a p₁', p₂', ?_⟩
      simp [TreePath.append, hEq]

/-- Perfect recall is inherited by every immediate child subtree. -/
theorem GameTree.PerfectRecall.of_cons {V : Type*} {S : InfoStructure V} {O : Type*}
    {k : V} {K : S.InfoSet k} {next : S.Act K → GameTree S O}
    (h : (GameTree.node K next).PerfectRecall) (a : S.Act K) :
    (next a).PerfectRecall := by
  intro i I next₁ next₂ p₁ p₂
  have hEq := h I (.cons a p₁) (.cons a p₂)
  simp only [TreePath.experience] at hEq
  split_ifs at hEq
  · exact (List.cons.inj hEq).2
  · exact hEq

/-- Under perfect recall, a path reaching information set `I` of member `j` never visited `I`
strictly earlier. -/
theorem not_revisit_infoSet {V : Type*} {S : InfoStructure V} {O : Type*}
    {t : GameTree S O} (ht : t.PerfectRecall) {j : V} {I : S.InfoSet j}
    {next : S.Act I → GameTree S O} (p : TreePath t (.node I next))
    {m : OwnMove S j} (hm : m ∈ p.experience j) :
    m.1 ≠ I := by
  intro hI
  rcases m with ⟨I', a⟩
  dsimp only at hI
  subst hI
  rcases exists_split_of_mem_experience p hm with ⟨next', p₁, p₂, hEq⟩
  have hpr := ht I' p p₁
  rw [hEq, experience_append] at hpr
  have hlen := congrArg List.length hpr
  simp [TreePath.experience] at hlen

/-- Under perfect recall, the sequence of information sets visited by member `j` along any path
contains no duplicates. -/
theorem experience_fst_nodup {V : Type*} {S : InfoStructure V} {O : Type*}
    {t sub : GameTree S O} (ht : t.PerfectRecall) (p : TreePath t sub) (j : V) :
    ((p.experience j).map Sigma.fst).Nodup := by
  induction p with
  | nil _ => simp [TreePath.experience]
  | @cons i I next a sub rest ih =>
    have hnodup := ih (ht.of_cons a)
    simp only [TreePath.experience]
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnodup⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨m, hm, hmI⟩
      rcases m with ⟨I', a'⟩
      dsimp only at hmI
      subst hmI
      rcases exists_split_of_mem_experience rest hm with ⟨next', p₁, _, _⟩
      have hmem' : (⟨I', a⟩ : OwnMove S i) ∈ (TreePath.cons a p₁).experience i := by
        simp [TreePath.experience]
      exact not_revisit_infoSet ht (.cons a p₁) hmem' rfl
    · simp only [dif_neg h]
      exact hnodup

private lemma eq_of_mem_of_fst_nodup {α : Type*} {β : α → Type*} {l : List (Sigma β)}
    (hl : (l.map Sigma.fst).Nodup) {x y : Sigma β} (hx : x ∈ l) (hy : y ∈ l)
    (h1 : x.1 = y.1) : x = y := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hl.1 (h1 ▸ List.mem_map_of_mem hy'))
    · exact False.elim (hl.1 (h1.symm ▸ List.mem_map_of_mem hx'))
    · exact ih hl.2 hx' hy'

private noncomputable def defaultStrategy {V : Type*} (S : InfoStructure V) (j : V) :
    Strategy S j :=
  fun I ↦ Classical.choice (S.act_nonempty I)

private noncomputable def overrideAlongPath {V : Type*} {S : InfoStructure V} {O : Type*}
    {t sub : GameTree S O} (p : TreePath t sub) (j : V) (σ₀ : Strategy S j) :
    Strategy S j :=
  open scoped Classical in
  fun I ↦
    if h : ∃ a : S.Act I, (⟨I, a⟩ : OwnMove S j) ∈ p.experience j then
      h.choose
    else
      σ₀ I

private lemma overrideAlongPath_mem {V : Type*} {S : InfoStructure V} {O : Type*}
    {t sub : GameTree S O} (ht : t.PerfectRecall) (p : TreePath t sub)
    (j : V) (σ₀ : Strategy S j) {m : OwnMove S j} (hm : m ∈ p.experience j) :
    overrideAlongPath p j σ₀ m.1 = m.2 := by
  rcases m with ⟨I, a⟩
  have hex : ∃ a' : S.Act I, (⟨I, a'⟩ : OwnMove S j) ∈ p.experience j := ⟨a, hm⟩
  simp only [overrideAlongPath, dif_pos hex]
  have hEq := eq_of_mem_of_fst_nodup (experience_fst_nodup ht p j) hex.choose_spec hm rfl
  exact eq_of_heq (Sigma.mk.inj hEq).2

/-- Under perfect recall, any strategy `σi` of member `i` consistent with path `p` extends to a
full strategy profile following `p`. -/
theorem exists_profile_following_path {V : Type*} {S : InfoStructure V} {O : Type*}
    {t sub : GameTree S O} (ht : t.PerfectRecall) (p : TreePath t sub)
    (i : V) (σi : Strategy S i) (hcons : ∀ m ∈ p.experience i, σi m.1 = m.2) :
    ∃ σ : StrategyProfile S, σ i = σi ∧ p.FollowedBy σ := by
  classical
  let σ : StrategyProfile S := fun j ↦
    if h : j = i then h ▸ σi else overrideAlongPath p j (defaultStrategy S j)
  refine ⟨σ, by simp [σ], (TreePath.followedBy_iff_experience p).mpr fun j m hm ↦ ?_⟩
  by_cases h : j = i
  · subst h
    simpa [σ] using hcons m hm
  · simp only [σ, dif_neg h]
    exact overrideAlongPath_mem ht p j (defaultStrategy S j) hm

/-- Under perfect recall, every path in a game tree is followed by some strategy profile. -/
theorem exists_profile_following_path' {V : Type*} {S : InfoStructure V} {O : Type*}
    {t sub : GameTree S O} (ht : t.PerfectRecall) (p : TreePath t sub) :
    ∃ σ : StrategyProfile S, p.FollowedBy σ := by
  let σ : StrategyProfile S := fun j ↦ overrideAlongPath p j (defaultStrategy S j)
  exact ⟨σ, (TreePath.followedBy_iff_experience p).mpr fun j m hm ↦
    overrideAlongPath_mem ht p j (defaultStrategy S j) hm⟩

/-- Boundedness and nonemptiness of continuation payoff sets for a finite set of members. -/
theorem continuationPayoffs_bdd {V : Type*} [Finite V] {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (I : P.info.InfoSet i)
    (σi : Strategy P.info i) (tLoss : ℝ) :
    BddBelow (continuationPayoffs P I σi tLoss) ∧
    BddAbove (continuationPayoffs P I σi tLoss) ∧
    (CanReach P.tree σi I → (continuationPayoffs P I σi tLoss).Nonempty) := by
  have hrange_fin : (range v).Finite := (toFinite (univ : Set (Set V))).image v |>.subset
    (by rintro _ ⟨S, rfl⟩; exact ⟨S, mem_univ S, rfl⟩)
  refine ⟨⟨min 0 (-tLoss), ?_⟩, ⟨max 0 (sSup (range v) - tLoss), ?_⟩, ?_⟩
  · rintro u ⟨next, _, σ, _, rfl⟩
    cases ho : GameTree.play σ (.node I next) with
    | none => simp [memberPayoff]
    | some c =>
      simp only [memberPayoff]
      split_ifs with hi
      · have hpos := c.pay_pos i hi
        exact (min_le_right 0 (-tLoss)).trans (by linarith)
      · exact min_le_left 0 (-tLoss)
  · rintro u ⟨next, _, σ, _, rfl⟩
    cases ho : GameTree.play σ (.node I next) with
    | none => simp [memberPayoff]
    | some c =>
      simp only [memberPayoff]
      split_ifs with hi
      · have hle : c.pay i ≤ sSup (range v) :=
          (c.pay_le_proceeds hi).trans (le_csSup hrange_fin.bddAbove ⟨c.team, rfl⟩)
        exact (by linarith : c.pay i - tLoss ≤ sSup (range v) - tLoss).trans
          (le_max_right 0 (sSup (range v) - tLoss))
      · exact le_max_left 0 _
  · rintro ⟨σ, next, p, hσi, _⟩
    exact ⟨memberPayoff (GameTree.play σ (.node I next)) i tLoss, next, ⟨p⟩, σ, hσi, rfl⟩

/-- Pointwise characterization of obvious dominance over all reachable histories and
continuations. -/
theorem isObviouslyDominant_iff_forall {V : Type*} [Finite V] {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (σi : Strategy P.info i) (tLoss : ℝ) :
    IsObviouslyDominant P σi tLoss ↔
      ∀ (σi' : Strategy P.info i) (I : P.info.InfoSet i),
        IsEarliestDeparture P.tree σi σi' I →
        ∀ (next₁ next₂ : P.info.Act I → GameTree P.info (Option (Contract v))),
          Nonempty (TreePath P.tree (.node I next₁)) →
          Nonempty (TreePath P.tree (.node I next₂)) →
          ∀ (σ₁ σ₂ : StrategyProfile P.info),
            σ₁ i = σi → σ₂ i = σi' →
            memberPayoff (GameTree.play σ₂ (.node I next₂)) i tLoss ≤
              memberPayoff (GameTree.play σ₁ (.node I next₁)) i tLoss := by
  refine ⟨fun h σi' I hdep next₁ next₂ hp₁ hp₂ σ₁ σ₂ hσ₁ hσ₂ ↦ ?_, fun h σi' I hdep ↦ ?_⟩
  · have hbdd₁ := continuationPayoffs_bdd P I σi tLoss
    have hbdd₂ := continuationPayoffs_bdd P I σi' tLoss
    have h1 : memberPayoff (GameTree.play σ₁ (.node I next₁)) i tLoss ∈
        continuationPayoffs P I σi tLoss := ⟨next₁, hp₁, σ₁, hσ₁, rfl⟩
    have h2 : memberPayoff (GameTree.play σ₂ (.node I next₂)) i tLoss ∈
        continuationPayoffs P I σi' tLoss := ⟨next₂, hp₂, σ₂, hσ₂, rfl⟩
    exact (le_csSup hbdd₂.2.1 h2).trans ((h σi' I hdep).trans (csInf_le hbdd₁.1 h1))
  · have hne₁ := (continuationPayoffs_bdd P I σi tLoss).2.2 hdep.2.1
    have hne₂ := (continuationPayoffs_bdd P I σi' tLoss).2.2 hdep.2.2.1
    refine csSup_le hne₂ ?_
    rintro u₂ ⟨next₂, hp₂, σ₂, hσ₂, rfl⟩
    refine le_csInf hne₁ ?_
    rintro u₁ ⟨next₁, hp₁, σ₁, hσ₁, rfl⟩
    exact h σi' I hdep next₁ next₂ hp₁ hp₂ σ₁ σ₂ hσ₁ hσ₂

/-- If two strategy profiles both follow `p` to `.node I next` and disagree at `I`, then `I` is an
earliest point of departure between their strategies under perfect recall. -/
theorem isEarliestDeparture_of_followedBy {V : Type*} {S : InfoStructure V} {O : Type*}
    {t : GameTree S O} (ht : t.PerfectRecall) {σ₁ σ₂ : StrategyProfile S}
    {i : V} {I : S.InfoSet i} {next : S.Act I → GameTree S O}
    (p : TreePath t (.node I next)) (hp₁ : p.FollowedBy σ₁) (hp₂ : p.FollowedBy σ₂)
    (hne : σ₁ i I ≠ σ₂ i I) :
    IsEarliestDeparture t (σ₁ i) (σ₂ i) I := by
  refine ⟨hne, ⟨σ₁, next, p, rfl, hp₁⟩, ⟨σ₂, next, p, rfl, hp₂⟩, fun next' p' m hm ↦ ?_⟩
  rw [ht I p' p] at hm
  rw [(TreePath.followedBy_iff_experience p).mp hp₁ i m hm,
    (TreePath.followedBy_iff_experience p).mp hp₂ i m hm]

private lemma firstDisagreementMover_eq_some_raw {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ₁ σ₂ : StrategyProfile S} {t : GameTree S O} {i : V}
    (h : firstDisagreementMover σ₁ σ₂ t = some i) :
    ∃ (I : S.InfoSet i) (next : S.Act I → GameTree S O) (p : TreePath t (.node I next)),
      p.FollowedBy σ₁ ∧ p.FollowedBy σ₂ ∧ σ₁ i I ≠ σ₂ i I := by
  induction t with
  | term _ => simp [firstDisagreementMover] at h
  | @node j J next ih =>
    simp only [firstDisagreementMover] at h
    split_ifs at h with hEq
    · rcases ih (σ₁ j J) h with ⟨I, next', p', hp₁, hp₂, hne⟩
      exact ⟨I, next', .cons (σ₁ j J) p', ⟨rfl, hp₁⟩, ⟨hEq.symm, hp₂⟩, hne⟩
    · injection h with hji
      subst hji
      exact ⟨J, next, .nil (.node J next), trivial, trivial, hEq⟩

/-- Structural specification of `firstDisagreementMover` under perfect recall: when two profiles
first disagree at member `i`, they reach a common node in some information set `I` of `i`, where
`I` is an earliest point of departure in both directions. -/
theorem firstDisagreement_spec {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ₁ σ₂ : StrategyProfile S} {t : GameTree S O} (ht : t.PerfectRecall) {i : V}
    (h : firstDisagreementMover σ₁ σ₂ t = some i) :
    ∃ (I : S.InfoSet i) (next : S.Act I → GameTree S O) (p : TreePath t (.node I next)),
      p.FollowedBy σ₁ ∧ p.FollowedBy σ₂ ∧ σ₁ i I ≠ σ₂ i I ∧
      IsEarliestDeparture t (σ₁ i) (σ₂ i) I ∧
      IsEarliestDeparture t (σ₂ i) (σ₁ i) I := by
  rcases firstDisagreementMover_eq_some_raw h with ⟨I, next, p, hp₁, hp₂, hne⟩
  exact ⟨I, next, p, hp₁, hp₂, hne,
    isEarliestDeparture_of_followedBy ht p hp₁ hp₂ hne,
    isEarliestDeparture_of_followedBy ht p hp₂ hp₁ hne.symm⟩

/-- Two strategy profiles reaching different terminal outcomes must have a first disagreement
mover. -/
theorem exists_firstDisagreement_of_play_ne {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ₁ σ₂ : StrategyProfile S} {t : GameTree S O} (hne : t.play σ₁ ≠ t.play σ₂) :
    ∃ i : V, firstDisagreementMover σ₁ σ₂ t = some i := by
  induction t with
  | term _ => exact False.elim (hne rfl)
  | @node j J next ih =>
    by_cases hEq : σ₁ j J = σ₂ j J
    · have hne' : (next (σ₁ j J)).play σ₁ ≠ (next (σ₁ j J)).play σ₂ := by
        simpa [GameTree.play, hEq] using hne
      rcases ih (σ₁ j J) hne' with ⟨i, hi⟩
      exact ⟨i, by simp only [firstDisagreementMover, if_pos hEq]; exact hi⟩
    · exact ⟨j, by simp [firstDisagreementMover, hEq]⟩

private lemma firstDisagreementMover_eq_of_followedBy_aux {V : Type*} {S : InfoStructure V}
    {O : Type*} {σ₁ σ₂ : StrategyProfile S} {t sub : GameTree S O}
    (p : TreePath t sub) (hp₁ : p.FollowedBy σ₁) (hp₂ : p.FollowedBy σ₂)
    {i : V} {I : S.InfoSet i} {next : S.Act I → GameTree S O}
    (hsub : sub = .node I next) (hne : σ₁ i I ≠ σ₂ i I) :
    firstDisagreementMover σ₁ σ₂ t = some i := by
  induction p with
  | nil _ =>
    subst hsub
    simp [firstDisagreementMover, hne]
  | @cons j J next' a sub' rest ih =>
    rcases hp₁ with ⟨h₁, hp₁⟩
    rcases hp₂ with ⟨h₂, hp₂⟩
    subst h₁
    simp only [firstDisagreementMover, if_pos h₂.symm]
    exact ih hp₁ hp₂ hsub

/-- If both profiles follow path `p` to `.node I next` and disagree at `I`, then `i` is their
first disagreement mover. -/
theorem firstDisagreementMover_eq_of_followedBy {V : Type*} {S : InfoStructure V} {O : Type*}
    {σ₁ σ₂ : StrategyProfile S} {t : GameTree S O} {i : V} {I : S.InfoSet i}
    {next : S.Act I → GameTree S O} (p : TreePath t (.node I next))
    (hp₁ : p.FollowedBy σ₁) (hp₂ : p.FollowedBy σ₂) (hne : σ₁ i I ≠ σ₂ i I) :
    firstDisagreementMover σ₁ σ₂ t = some i :=
  firstDisagreementMover_eq_of_followedBy_aux p hp₁ hp₂ rfl hne

/-- First-varying-node lemma: whenever a family of strategy profiles produces varying terminal
outcomes on a set `E`, there is a first decision node reached by all of `E` at which two profiles
in `E` choose different actions. -/
theorem firstVaryingOnSet {α V : Type*} {S : InfoStructure V} {O : Type*}
    (t : GameTree S O) (E : Set α) (prof : α → StrategyProfile S)
    (hvar : ∃ e₁ ∈ E, ∃ e₂ ∈ E, t.play (prof e₁) ≠ t.play (prof e₂)) :
    ∃ (i : V) (I : S.InfoSet i) (next : S.Act I → GameTree S O)
      (p : TreePath t (.node I next)),
      (∀ e ∈ E, p.FollowedBy (prof e)) ∧
      ∃ e₁ ∈ E, ∃ e₂ ∈ E, prof e₁ i I ≠ prof e₂ i I := by
  induction t with
  | term _ =>
    rcases hvar with ⟨_, _, _, _, hne⟩
    exact False.elim (hne rfl)
  | @node j J next ih =>
    by_cases hdiff : ∃ e₁ ∈ E, ∃ e₂ ∈ E, prof e₁ j J ≠ prof e₂ j J
    · exact ⟨j, J, next, .nil (.node J next), fun _ _ ↦ trivial, hdiff⟩
    · push Not at hdiff
      rcases hvar with ⟨e₁, he₁, e₂, he₂, hne⟩
      let a := prof e₁ j J
      have ha : ∀ e ∈ E, prof e j J = a := fun e he ↦ hdiff e he e₁ he₁
      have hvar' : ∃ e₁' ∈ E, ∃ e₂' ∈ E,
          (next a).play (prof e₁') ≠ (next a).play (prof e₂') := by
        refine ⟨e₁, he₁, e₂, he₂, ?_⟩
        simpa [GameTree.play, ha e₁ he₁, ha e₂ he₂] using hne
      rcases ih a hvar' with ⟨i, I, next', p', hp', hdiff'⟩
      exact ⟨i, I, next', .cons a p', fun e he ↦ ⟨ha e he, hp' e he⟩, hdiff'⟩

/-! ## 3. Solution-Concept Hierarchy and Linked-Pair Bound (`§2–§3`, `App. B.1–B.2`) -/

/-- Obvious dominance implies weak dominance (`online_appendix.tex`, App. B.1). -/
theorem osp_implies_weakDominant {V : Type*} [Finite V] {v : Set V → ℝ}
    (P : Protocol V v) {i : V} (σi : Strategy P.info i) (t : ℝ)
    (hOSP : IsObviouslyDominant P σi t) :
    IsWeaklyDominant P σi t := by
  classical
  intro σi' σ
  let σ₁ : StrategyProfile P.info := Function.update σ i σi
  let σ₂ : StrategyProfile P.info := Function.update σ i σi'
  by_cases hEq : P.tree.play σ₁ = P.tree.play σ₂
  · exact le_of_eq (congrArg (fun o ↦ memberPayoff o i t) hEq.symm)
  · rcases exists_firstDisagreement_of_play_ne hEq with ⟨j, hj⟩
    rcases firstDisagreement_spec P.perfect_recall hj with
      ⟨I, next, p, hp₁, hp₂, hne, hdep, -⟩
    have hji : j = i := by
      by_contra hne_ji
      exact hne (by simp [σ₁, σ₂, Function.update_of_ne hne_ji])
    subst hji
    have hσ₁i : σ₁ j = σi := Function.update_self j σi σ
    have hσ₂i : σ₂ j = σi' := Function.update_self j σi' σ
    rw [hσ₁i, hσ₂i] at hdep
    have hle := (isObviouslyDominant_iff_forall P σi t).mp hOSP σi' I hdep next next
      ⟨p⟩ ⟨p⟩ σ₁ σ₂ hσ₁i hσ₂i
    rwa [← play_eq_of_followedBy p hp₁, ← play_eq_of_followedBy p hp₂] at hle

/-- Weakly dominant prescribed strategies form an ex post equilibrium. -/
theorem weakDominant_implies_exPost {V : Type*} {v : Set V → ℝ} (M : Procedure V v)
    (hWD : ∀ i t, 0 ≤ t → IsWeaklyDominant M.protocol (M.prescribed i t) t) :
    IsExPostEquilibrium M := by
  classical
  intro e he i σi'
  have hle := hWD i (e i) (he i) σi' (fun j ↦ M.prescribed j (e j))
  simpa [prescribedOutcome, Function.update_eq_self] using hle

/-- **Solution-concept hierarchy** (`propOSPImpliesWeakAndExPostSpec`): obvious dominance implies
weak dominance, and weakly dominant prescribed strategies form an ex post equilibrium. -/
theorem prop_osp_implies_weak_and_expost :
    (∀ (V : Type) [Finite V] (v : Set V → ℝ) (P : Protocol.{0, 0} V v)
        (i : V) (σi : Strategy P.info i) (t : ℝ),
      IsObviouslyDominant P σi t → IsWeaklyDominant P σi t) ∧
    (∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
      (∀ i t, 0 ≤ t → IsWeaklyDominant M.protocol (M.prescribed i t) t) →
      IsExPostEquilibrium M) :=
  ⟨fun _ _ _ P _ σi t h ↦ osp_implies_weakDominant P σi t h,
   fun _ _ _ M h ↦ weakDominant_implies_exPost M h⟩

private lemma pairProceeds_singleton (x : PairMember) :
    pairProceeds ({x} : Set PairMember) = 3 := by
  have hne_empty : ({x} : Set PairMember) ≠ ∅ := singleton_ne_empty x
  have hne_univ : ({x} : Set PairMember) ≠ univ := by
    intro hEq
    cases x with
    | h =>
      have : PairMember.a ∈ ({PairMember.h} : Set PairMember) := hEq ▸ mem_univ PairMember.a
      simp at this
    | a =>
      have : PairMember.h ∈ ({PairMember.a} : Set PairMember) := hEq ▸ mem_univ PairMember.h
      simp at this
  simp [pairProceeds, hne_empty, hne_univ]

private lemma pairProceeds_univ : pairProceeds (univ : Set PairMember) = 24 := by
  have hne : (univ : Set PairMember) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨PairMember.h, mem_univ _⟩
  simp [pairProceeds, hne]

private lemma pair_finsum_eq (f : PairMember → ℝ) :
    (∑ᶠ i : PairMember, f i) = f .h + f .a := by
  rw [finsum_eq_sum_of_fintype]
  change ∑ i ∈ ({PairMember.h, PairMember.a} : Finset PairMember), f i = f .h + f .a
  simp

private lemma pair_team_eq_univ_of_mem {S : Set PairMember} (hh : PairMember.h ∈ S)
    (ha : PairMember.a ∈ S) : S = univ := by
  ext x
  cases x <;> simp [hh, ha]

private lemma pair_team_cases {S : Set PairMember} (hne : S.Nonempty) :
    S = {.h} ∨ S = {.a} ∨ S = univ := by
  by_cases hh : PairMember.h ∈ S <;> by_cases ha : PairMember.a ∈ S
  · exact Or.inr (Or.inr (pair_team_eq_univ_of_mem hh ha))
  · left
    ext x
    cases x <;> simp [hh, ha]
  · right; left
    ext x
    cases x <;> simp [hh, ha]
  · rcases hne with ⟨x, hx⟩
    cases x <;> contradiction

/-- **Linked-pair ex-post bound** (`propPairExPostBoundSpec`; `main.tex` §2, `online_appendix.tex`
App. B.2): for every ex-post-equilibrium procedure with voluntary participation on the isolated
pair, one of `(12, 3)` and `(3, 12)` stops recruitment, so `R(M) ≤ 15`. -/
theorem prop_pair_expost_bound :
    ∀ M : Procedure.{0, 0} PairMember pairProceeds,
      IsExPostEquilibrium M → HasVoluntaryParticipation M →
        (prescribedOutcome M (fun i ↦ match i with | .h => 12 | .a => 3) = none ∨
          prescribedOutcome M (fun i ↦ match i with | .h => 3 | .a => 12) = none) ∧
        stoppingCost M ≤ 15 := by
  classical
  intro M hExPost hVP
  let e_ha : PairMember → ℝ := fun i ↦ match i with | .h => 12 | .a => 3
  let e_ah : PairMember → ℝ := fun i ↦ match i with | .h => 3 | .a => 12
  let e_33 : PairMember → ℝ := fun _ ↦ 3
  have he_ha : IsPlan e_ha := fun i ↦ by cases i <;> norm_num [e_ha]
  have he_ah : IsPlan e_ah := fun i ↦ by cases i <;> norm_num [e_ah]
  have he_33 : IsPlan e_33 := fun _ ↦ by norm_num [e_33]
  have hstop : prescribedOutcome M e_ha = none ∨ prescribedOutcome M e_ah = none := by
    by_contra hboth
    push Not at hboth
    obtain ⟨c₁, hc₁⟩ := Option.ne_none_iff_exists'.mp hboth.1
    obtain ⟨c₂, hc₂⟩ := Option.ne_none_iff_exists'.mp hboth.2
    have hv₁ : c₁.IsViable e_ha := hVP e_ha he_ha c₁ hc₁
    have hv₂ : c₂.IsViable e_ah := hVP e_ah he_ah c₂ hc₂
    have hc₁_univ : c₁.team = univ := by
      rcases pair_team_cases c₁.nonempty with h1 | h1 | h1
      · have hsum := c₁.pay_sum
        rw [h1, finsum_mem_singleton, pairProceeds_singleton] at hsum
        have hlt := hv₁ .h (h1 ▸ mem_singleton PairMember.h)
        simp only [e_ha] at hlt
        linarith
      · have hsum := c₁.pay_sum
        rw [h1, finsum_mem_singleton, pairProceeds_singleton] at hsum
        have hlt := hv₁ .a (h1 ▸ mem_singleton PairMember.a)
        simp only [e_ha] at hlt
        linarith
      · exact h1
    have hc₂_univ : c₂.team = univ := by
      rcases pair_team_cases c₂.nonempty with h2 | h2 | h2
      · have hsum := c₂.pay_sum
        rw [h2, finsum_mem_singleton, pairProceeds_singleton] at hsum
        have hlt := hv₂ .h (h2 ▸ mem_singleton PairMember.h)
        simp only [e_ah] at hlt
        linarith
      · have hsum := c₂.pay_sum
        rw [h2, finsum_mem_singleton, pairProceeds_singleton] at hsum
        have hlt := hv₂ .a (h2 ▸ mem_singleton PairMember.a)
        simp only [e_ah] at hlt
        linarith
      · exact h2
    have hdev_h : memberPayoff (prescribedOutcome M e_ha) .h 3 ≤
        memberPayoff (prescribedOutcome M e_33) .h 3 := by
      have h := hExPost e_33 he_33 .h (M.prescribed .h 12)
      convert h using 3
      dsimp only [prescribedOutcome]
      congr 1
      funext j; cases j <;> simp [Function.update, e_33, e_ha]
    have hdev_a : memberPayoff (prescribedOutcome M e_ah) .a 3 ≤
        memberPayoff (prescribedOutcome M e_33) .a 3 := by
      have h := hExPost e_33 he_33 .a (M.prescribed .a 12)
      convert h using 3
      dsimp only [prescribedOutcome]
      congr 1
      funext j; cases j <;> simp [Function.update, e_33, e_ah]
    have hpay₁ : 12 < c₁.pay .h := hv₁ .h (hc₁_univ ▸ mem_univ PairMember.h)
    have hpay₂ : 12 < c₂.pay .a := hv₂ .a (hc₂_univ ▸ mem_univ PairMember.a)
    have hmp₁ : memberPayoff (prescribedOutcome M e_ha) .h 3 = c₁.pay .h - 3 := by
      simp [hc₁, memberPayoff, hc₁_univ]
    have hmp₂ : memberPayoff (prescribedOutcome M e_ah) .a 3 = c₂.pay .a - 3 := by
      simp [hc₂, memberPayoff, hc₂_univ]
    rw [hmp₁] at hdev_h
    rw [hmp₂] at hdev_a
    cases h33 : prescribedOutcome M e_33 with
    | none =>
      simp only [h33, memberPayoff] at hdev_h
      linarith
    | some c₃ =>
      simp only [h33, memberPayoff] at hdev_h hdev_a
      have hh3 : PairMember.h ∈ c₃.team := by
        by_contra hnot
        simp only [if_neg hnot] at hdev_h
        linarith
      have ha3 : PairMember.a ∈ c₃.team := by
        by_contra hnot
        simp only [if_neg hnot] at hdev_a
        linarith
      simp only [if_pos hh3] at hdev_h
      simp only [if_pos ha3] at hdev_a
      have hc₃_univ : c₃.team = univ := pair_team_eq_univ_of_mem hh3 ha3
      have hsum := c₃.pay_sum
      rw [hc₃_univ, finsum_mem_univ, pair_finsum_eq, pairProceeds_univ] at hsum
      linarith
  refine ⟨hstop, ?_⟩
  have hbdd : BddBelow (stoppingCosts M) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨e, he, _, rfl⟩
    rw [← finsum_mem_univ]
    exact finsum_mem_nonneg fun i _ ↦ he i
  have h15 : (15 : ℝ) ∈ stoppingCosts M := by
    rcases hstop with h1 | h2
    · exact ⟨e_ha, he_ha, h1, by rw [pair_finsum_eq]; norm_num [e_ha]⟩
    · exact ⟨e_ah, he_ah, h2, by rw [pair_finsum_eq]; norm_num [e_ah]⟩
  exact csInf_le hbdd h15

/-! ## 4. Lemma 1, Lemma A.2, Box Pay Bound, and Pool-Box Upper Bound (`§4`, `App. A.2 & A.4`) -/

/-- General universe-polymorphic version of **Lemma 1 (First disagreement)**. -/
theorem first_disagreement_payoffs {V : Type*} [Finite V] {v : Set V → ℝ}
    {M : Procedure V v} (hOSP : IsOSPProcedure M)
    {e₁ e₂ : V → ℝ} (he₁ : IsPlan e₁) (he₂ : IsPlan e₂) {i : V}
    (hfirst : firstDisagreementMover (fun j ↦ M.prescribed j (e₁ j))
      (fun j ↦ M.prescribed j (e₂ j)) M.protocol.tree = some i) :
    (∀ c₁ c₂, prescribedOutcome M e₁ = some c₁ → prescribedOutcome M e₂ = some c₂ →
      i ∈ c₁.team → i ∈ c₂.team → c₁.pay i = c₂.pay i) ∧
    (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∈ c₁.team →
      (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∉ c₂.team) → c₁.pay i ≤ e₂ i) ∧
    (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∈ c₂.team →
      (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∉ c₁.team) → c₂.pay i ≤ e₁ i) := by
  let σ₁ : StrategyProfile M.protocol.info := fun j ↦ M.prescribed j (e₁ j)
  let σ₂ : StrategyProfile M.protocol.info := fun j ↦ M.prescribed j (e₂ j)
  rcases firstDisagreement_spec M.protocol.perfect_recall hfirst with
    ⟨I, next, p, hp₁, hp₂, -, hdep₁₂, hdep₂₁⟩
  have hle₁ : memberPayoff (prescribedOutcome M e₂) i (e₁ i) ≤
      memberPayoff (prescribedOutcome M e₁) i (e₁ i) := by
    have h := (isObviouslyDominant_iff_forall M.protocol (σ₁ i) (e₁ i)).mp
      (hOSP.1 i (e₁ i) (he₁ i)) (σ₂ i) I hdep₁₂ next next ⟨p⟩ ⟨p⟩ σ₁ σ₂ rfl rfl
    rw [← play_eq_of_followedBy p hp₁, ← play_eq_of_followedBy p hp₂] at h
    exact h
  have hle₂ : memberPayoff (prescribedOutcome M e₁) i (e₂ i) ≤
      memberPayoff (prescribedOutcome M e₂) i (e₂ i) := by
    have h := (isObviouslyDominant_iff_forall M.protocol (σ₂ i) (e₂ i)).mp
      (hOSP.1 i (e₂ i) (he₂ i)) (σ₁ i) I hdep₂₁ next next ⟨p⟩ ⟨p⟩ σ₂ σ₁ rfl rfl
    rw [← play_eq_of_followedBy p hp₁, ← play_eq_of_followedBy p hp₂] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ h₁ h₂ hi₁ hi₂
    simp only [h₁, h₂, memberPayoff, if_pos hi₁, if_pos hi₂] at hle₁ hle₂
    linarith
  · intro c₁ h₁ hi₁ hout₂
    have hmp₂ : memberPayoff (prescribedOutcome M e₂) i (e₂ i) = 0 := by
      cases ho : prescribedOutcome M e₂ with
      | none => simp [memberPayoff]
      | some c₂ => simp [memberPayoff, if_neg (hout₂ c₂ ho)]
    rw [hmp₂] at hle₂
    simp only [h₁, memberPayoff, if_pos hi₁] at hle₂
    linarith
  · intro c₂ h₂ hi₂ hout₁
    have hmp₁ : memberPayoff (prescribedOutcome M e₁) i (e₁ i) = 0 := by
      cases ho : prescribedOutcome M e₁ with
      | none => simp [memberPayoff]
      | some c₁ => simp [memberPayoff, if_neg (hout₁ c₁ ho)]
    rw [hmp₁] at hle₁
    simp only [h₂, memberPayoff, if_pos hi₂] at hle₁
    linarith

/-- **Lemma 1 (First disagreement)** (`lemmaFirstDisagreementSpec`, `main.tex` Proofs). -/
theorem lemma_first_disagreement :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
      IsOSPProcedure M →
      ∀ (e₁ e₂ : V → ℝ), IsPlan e₁ → IsPlan e₂ →
        ∀ i : V,
          firstDisagreementMover (fun j ↦ M.prescribed j (e₁ j))
            (fun j ↦ M.prescribed j (e₂ j)) M.protocol.tree = some i →
          (∀ c₁ c₂, prescribedOutcome M e₁ = some c₁ → prescribedOutcome M e₂ = some c₂ →
            i ∈ c₁.team → i ∈ c₂.team → c₁.pay i = c₂.pay i) ∧
          (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∈ c₁.team →
            (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∉ c₂.team) → c₁.pay i ≤ e₂ i) ∧
          (∀ c₂, prescribedOutcome M e₂ = some c₂ → i ∈ c₂.team →
            (∀ c₁, prescribedOutcome M e₁ = some c₁ → i ∉ c₁.team) → c₂.pay i ≤ e₁ i) :=
  fun _ _ _ _ hOSP _ _ he₁ he₂ _ hfirst ↦ first_disagreement_payoffs hOSP he₁ he₂ hfirst

/-- **Lemma A.2 (Viable full-team contract)** (`lemmaFullTeamRecruitmentSpec`,
`online_appendix.tex` App. A.2): in any OSP procedure, prescribed play recruits someone whenever
a full-team contract in `Γ(M)` is viable. -/
theorem lemma_full_team_recruitment :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
      IsOSPProcedure M →
      ∀ (e : V → ℝ), IsPlan e →
        (∃ c ∈ M.menu, c.team = univ ∧ c.IsViable e) →
        (prescribedOutcome M e).isSome := by
  intro V _ v M hOSP e he ⟨c, hc_mem, hc_univ, hc_viab⟩
  by_contra hnot
  have hnone : prescribedOutcome M e = none := Option.not_isSome_iff_eq_none.mp hnot
  rcases hc_mem with ⟨p_c⟩
  rcases exists_profile_following_path' M.protocol.perfect_recall p_c with ⟨τ, hτ⟩
  let σ : StrategyProfile M.protocol.info := fun j ↦ M.prescribed j (e j)
  have hplay_τ : M.protocol.tree.play τ = some c := play_eq_of_followedBy p_c hτ
  have hplay_σ : M.protocol.tree.play σ = none := hnone
  have hne : M.protocol.tree.play σ ≠ M.protocol.tree.play τ := by
    rw [hplay_σ, hplay_τ]
    simp
  rcases exists_firstDisagreement_of_play_ne hne with ⟨i, hi⟩
  rcases firstDisagreement_spec M.protocol.perfect_recall hi with
    ⟨I, next, p, hpσ, hpτ, -, hdep, -⟩
  have hle := (isObviouslyDominant_iff_forall M.protocol (σ i) (e i)).mp
    (hOSP.1 i (e i) (he i)) (τ i) I hdep next next ⟨p⟩ ⟨p⟩ σ τ rfl rfl
  rw [← play_eq_of_followedBy p hpσ, ← play_eq_of_followedBy p hpτ, hplay_σ, hplay_τ] at hle
  have hi_team : i ∈ c.team := hc_univ ▸ mem_univ i
  simp only [memberPayoff, if_pos hi_team] at hle
  linarith [hc_viab i hi_team]

/-- **Pay bound on a box** (`online_appendix.tex`, App. A.4 eq. `\eqref{eq:cap}`): given a set `E`
of plans containing `d` with `F_M(d) = ∅` on which prescribed play varies, at the first varying
node mover `i` (with some `d' ∈ E` choosing a different answer at that node, hence `d' i ≠ d i`),
every plan `e ∈ E` recruiting `i` pays her at most `max (d i) (d' i)`. -/
theorem pay_bound_on_box {V : Type*} [Finite V] {v : Set V → ℝ}
    {M : Procedure V v} (hOSP : IsOSPProcedure M)
    {E : Set (V → ℝ)} (hE_plan : ∀ e ∈ E, IsPlan e)
    {d : V → ℝ} (hd_mem : d ∈ E) (hd_none : prescribedOutcome M d = none)
    (hvar : ∃ e₁ ∈ E, ∃ e₂ ∈ E, prescribedOutcome M e₁ ≠ prescribedOutcome M e₂) :
    ∃ (i : V) (d' : V → ℝ), d' ∈ E ∧ d' i ≠ d i ∧
      ∀ e ∈ E, ∀ c : Contract v, prescribedOutcome M e = some c → i ∈ c.team →
        c.pay i ≤ max (d i) (d' i) := by
  let prof : (V → ℝ) → StrategyProfile M.protocol.info :=
    fun e j ↦ M.prescribed j (e j)
  rcases firstVaryingOnSet M.protocol.tree E prof hvar with
    ⟨i, I, next, p, hp, e₁, he₁, e₂, he₂, hdiff⟩
  have hex_d' : ∃ d' ∈ E, prof d' i I ≠ prof d i I := by
    by_cases h1 : prof e₁ i I = prof d i I
    · exact ⟨e₂, he₂, fun h2 ↦ hdiff (h1.trans h2.symm)⟩
    · exact ⟨e₁, he₁, h1⟩
  rcases hex_d' with ⟨d', hd'_mem, hd'_ne⟩
  have hd'_val_ne : d' i ≠ d i := fun hEq ↦ hd'_ne (by simp [prof, hEq])
  refine ⟨i, d', hd'_mem, hd'_val_ne, fun e he_mem c hc hi_team ↦ ?_⟩
  by_cases hed : prof e i I = prof d i I
  · have hed' : prof e i I ≠ prof d' i I := fun hEq ↦ hd'_ne (hEq.symm.trans hed)
    have hfirst_ed' :=
      firstDisagreementMover_eq_of_followedBy p (hp e he_mem) (hp d' hd'_mem) hed'
    have hlem_ed' := first_disagreement_payoffs hOSP (hE_plan e he_mem) (hE_plan d' hd'_mem)
      hfirst_ed'
    by_cases hrec' : ∃ c', prescribedOutcome M d' = some c' ∧ i ∈ c'.team
    · rcases hrec' with ⟨c', hc', hi'⟩
      have hpay_eq : c.pay i = c'.pay i := hlem_ed'.1 c c' hc hc' hi_team hi'
      have hfirst_d'd :=
        firstDisagreementMover_eq_of_followedBy p (hp d' hd'_mem) (hp d hd_mem) hd'_ne
      have hlem_d'd := first_disagreement_payoffs hOSP (hE_plan d' hd'_mem) (hE_plan d hd_mem)
        hfirst_d'd
      have hle_d : c'.pay i ≤ d i :=
        hlem_d'd.2.1 c' hc' hi' (fun _ hsome ↦ by rw [hd_none] at hsome; cases hsome)
      rw [hpay_eq]
      exact hle_d.trans (le_max_left (d i) (d' i))
    · push Not at hrec'
      exact (hlem_ed'.2.1 c hc hi_team hrec').trans (le_max_right (d i) (d' i))
  · have hfirst_ed :=
      firstDisagreementMover_eq_of_followedBy p (hp e he_mem) (hp d hd_mem) hed
    have hlem_ed := first_disagreement_payoffs hOSP (hE_plan e he_mem) (hE_plan d hd_mem)
      hfirst_ed
    have hle_d : c.pay i ≤ d i :=
      hlem_ed.2.1 c hc hi_team (fun _ hsome ↦ by rw [hd_none] at hsome; cases hsome)
    exact hle_d.trans (le_max_left (d i) (d' i))

private lemma shapleyShare_singleton {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) (i : V) :
    shapleyShare v ({i} : Set V) i = v {i} := by
  simpa [finsum_mem_singleton] using shapleyShare_sum hv0 ({i} : Set V)

private lemma shapleyShare_nonneg_of_popMono {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) (hsolo : ∀ i : V, 0 ≤ v {i}) (hpm : IsShapleyPopMonotonic v)
    {A : Set V} {i : V} (hi : i ∈ A) :
    0 ≤ shapleyShare v A i := by
  have h1 : shapleyShare v {i} i ≤ shapleyShare v A i :=
    hpm {i} A (singleton_subset_iff.mpr hi) i (mem_singleton i)
  rw [shapleyShare_singleton hv0 i] at h1
  exact (hsolo i).trans h1

private lemma potential_nonneg_of_popMono {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) (hsolo : ∀ i : V, 0 ≤ v {i}) (hpm : IsShapleyPopMonotonic v)
    (A : Set V) :
    0 ≤ potential v A := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n → 0 ≤ potential v B from h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | ⟨i, hiB⟩
    · rw [potential_empty]
    · have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hid := potential_identity v hv0 B i hiB
      have hsh := shapleyShare_nonneg_of_popMono hv0 hsolo hpm hiB
      have hih := ih _ hlt (B \ {i}) rfl
      linarith

/-- **Generalized pool-box upper bound**: starting from ANY pool `A` with fixed nonnegative losses
`e₀` outside `A` such that members outside `A` are recruited nowhere on the closed box
`E = {e | (∀ j ∉ A, e j = e₀ j) ∧ ∀ j ∈ A, 0 ≤ e j ≤ φ_j(A)}`, there exists a stopping plan
`e ∈ E` spending at most `P(A)` inside `A`. Exported for both Theorem C.1 / Theorem 1 and the
necessity proof of Corollary 1 in `Connected.lean`. -/
theorem bound_from_pool_box {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) (hsolo : ∀ i : V, 0 ≤ v {i}) (hpm : IsShapleyPopMonotonic v)
    {M : Procedure V v} (hOSP : IsOSPProcedure M)
    (A : Set V) (e₀ : V → ℝ) (he₀ : ∀ j ∉ A, 0 ≤ e₀ j)
    (hexcl : ∀ e : V → ℝ, (∀ j ∉ A, e j = e₀ j) →
      (∀ j ∈ A, 0 ≤ e j ∧ e j ≤ shapleyShare v A j) →
      ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ A) :
    ∃ e : V → ℝ,
      IsPlan e ∧
      (∀ j ∉ A, e j = e₀ j) ∧
      (∀ j ∈ A, 0 ≤ e j ∧ e j ≤ shapleyShare v A j) ∧
      prescribedOutcome M e = none ∧
      (∑ᶠ j ∈ A, e j) ≤ potential v A := by
  classical
  suffices h : ∀ n : ℕ, ∀ (B : Set V), B.ncard = n →
      ∀ (f₀ : V → ℝ), (∀ j ∉ B, 0 ≤ f₀ j) →
      (∀ e : V → ℝ, (∀ j ∉ B, e j = f₀ j) →
        (∀ j ∈ B, 0 ≤ e j ∧ e j ≤ shapleyShare v B j) →
        ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ B) →
      ∃ e : V → ℝ,
        IsPlan e ∧
        (∀ j ∉ B, e j = f₀ j) ∧
        (∀ j ∈ B, 0 ≤ e j ∧ e j ≤ shapleyShare v B j) ∧
        prescribedOutcome M e = none ∧
        (∑ᶠ j ∈ B, e j) ≤ potential v B from
    h A.ncard A rfl e₀ he₀ hexcl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard f₀ hf₀ hexclB
    let E : Set (V → ℝ) :=
      {e | (∀ j ∉ B, e j = f₀ j) ∧ ∀ j ∈ B, 0 ≤ e j ∧ e j ≤ shapleyShare v B j}
    have hE_plan : ∀ e ∈ E, IsPlan e := by
      intro e he j
      by_cases hj : j ∈ B
      · exact (he.2 j hj).1
      · rw [he.1 j hj]; exact hf₀ j hj
    let d : V → ℝ := fun j ↦ if j ∈ B then shapleyShare v B j else f₀ j
    have hd_mem : d ∈ E := by
      refine ⟨fun j hj ↦ by simp [d, hj], fun j hj ↦ ?_⟩
      simp only [d, if_pos hj]
      exact ⟨shapleyShare_nonneg_of_popMono hv0 hsolo hpm hj, le_rfl⟩
    have hd_none : prescribedOutcome M d = none := by
      cases ho : prescribedOutcome M d with
      | none => rfl
      | some c =>
        have hc_sub : c.team ⊆ B := hexclB d hd_mem.1 hd_mem.2 c ho
        have hc_viab : c.IsViable d := hOSP.2 d (hE_plan d hd_mem) c ho
        have hlt : (∑ᶠ j ∈ c.team, shapleyShare v B j) < ∑ᶠ j ∈ c.team, c.pay j := by
          refine finsum_mem_lt c.nonempty fun j hj ↦ ?_
          have h := hc_viab j hj
          simpa [d, if_pos (hc_sub hj)] using h
        have hcore : v c.team ≤ ∑ᶠ j ∈ c.team, shapleyShare v B j := by
          rw [← shapleyShare_sum hv0 c.team]
          exact finsum_mem_le fun j hj ↦ hpm c.team B hc_sub j hj
        rw [c.pay_sum] at hlt
        linarith
    by_cases hvar : ∃ e₁ ∈ E, ∃ e₂ ∈ E, prescribedOutcome M e₁ ≠ prescribedOutcome M e₂
    · rcases pay_bound_on_box hOSP hE_plan hd_mem hd_none hvar with
        ⟨i, d', hd'_mem, hd'_ne, hcap⟩
      have hiB : i ∈ B := by
        by_contra hi
        exact hd'_ne ((hd'_mem.1 i hi).trans (hd_mem.1 i hi).symm)
      have hmax_le : max (d i) (d' i) ≤ shapleyShare v B i := by
        refine max_le ?_ (hd'_mem.2 i hiB).2
        simp [d, hiB]
      let B' := B \ {i}
      let f₀' : V → ℝ := Function.update f₀ i (shapleyShare v B i)
      have hlt_card : B'.ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hf₀' : ∀ j ∉ B', 0 ≤ f₀' j := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp only [f₀', Function.update_self]
          exact shapleyShare_nonneg_of_popMono hv0 hsolo hpm hiB
        · have hjB : j ∉ B := fun hjB ↦ hj ⟨hjB, hji⟩
          simp only [f₀', Function.update_of_ne hji]
          exact hf₀ j hjB
      have hsub_E : ∀ e : V → ℝ, (∀ j ∉ B', e j = f₀' j) →
          (∀ j ∈ B', 0 ≤ e j ∧ e j ≤ shapleyShare v B' j) → e ∈ E := by
        intro e he_out he_in
        refine ⟨fun j hjB ↦ ?_, fun j hjB ↦ ?_⟩
        · have hji : j ≠ i := fun hEq ↦ hjB (hEq ▸ hiB)
          have hjB' : j ∉ B' := fun h ↦ hjB h.1
          rw [he_out j hjB']
          simp [f₀', Function.update_of_ne hji]
        · by_cases hji : j = i
          · subst hji
            have hiB' : j ∉ B' := fun h ↦ h.2 rfl
            rw [he_out j hiB']
            simp only [f₀', Function.update_self]
            exact ⟨shapleyShare_nonneg_of_popMono hv0 hsolo hpm hiB, le_rfl⟩
          · have hjB' : j ∈ B' := ⟨hjB, hji⟩
            exact ⟨(he_in j hjB').1,
              (he_in j hjB').2.trans (hpm B' B sdiff_subset j hjB')⟩
      have hexclB' : ∀ e : V → ℝ, (∀ j ∉ B', e j = f₀' j) →
          (∀ j ∈ B', 0 ≤ e j ∧ e j ≤ shapleyShare v B' j) →
          ∀ c : Contract v, prescribedOutcome M e = some c → c.team ⊆ B' := by
        intro e he_out he_in c hc
        have heE : e ∈ E := hsub_E e he_out he_in
        have hcB : c.team ⊆ B := hexclB e heE.1 heE.2 c hc
        intro j hj
        refine ⟨hcB hj, fun hji ↦ ?_⟩
        subst hji
        have hpay_le : c.pay j ≤ shapleyShare v B j :=
          (hcap e heE c hc hj).trans hmax_le
        have hjB' : j ∉ B' := fun h ↦ h.2 rfl
        have hej : e j = shapleyShare v B j := by
          rw [he_out j hjB']
          simp [f₀']
        have hviab := hOSP.2 e (hE_plan e heE) c hc j hj
        linarith
      rcases ih B'.ncard hlt_card B' rfl f₀' hf₀' hexclB' with
        ⟨e, he_plan, he_out, he_in, he_none, he_sum⟩
      have heE : e ∈ E := hsub_E e he_out he_in
      have hei : e i = shapleyShare v B i := by
        rw [he_out i (fun h ↦ h.2 rfl)]
        simp [f₀']
      have htot : (∑ᶠ j ∈ B, e j) ≤ potential v B := by
        rw [← finsum_mem_split_singleton hiB e, hei]
        have hid := potential_identity v hv0 B i hiB
        linarith
      exact ⟨e, he_plan, heE.1, heE.2, he_none, htot⟩
    · push Not at hvar
      let e_zero : V → ℝ := fun j ↦ if j ∈ B then 0 else f₀ j
      have he_zero_mem : e_zero ∈ E := by
        refine ⟨fun j hj ↦ by simp [e_zero, hj], fun j hj ↦ ?_⟩
        simp only [e_zero, if_pos hj]
        exact ⟨le_rfl, shapleyShare_nonneg_of_popMono hv0 hsolo hpm hj⟩
      have he_zero_none : prescribedOutcome M e_zero = none :=
        (hvar e_zero he_zero_mem d hd_mem).trans hd_none
      have he_zero_sum : (∑ᶠ j ∈ B, e_zero j) = 0 := by
        refine finsum_mem_eq_zero_of_forall_eq_zero fun j hj ↦ ?_
        simp [e_zero, hj]
      exact ⟨e_zero, hE_plan e_zero he_zero_mem, he_zero_mem.1, he_zero_mem.2, he_zero_none,
        he_zero_sum.le.trans (potential_nonneg_of_popMono hv0 hsolo hpm B)⟩

/-! ## 5. Sequential Invitations for Population-Monotonic Rules (`§3`, `App. C.2`) -/

/-- Uniform finite depth bound for `invitationTreeAux`. -/
theorem invitationTreeAux_boundedDepth {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (invitationTreeAux b order fuel hist A rem).BoundedDepth fuel
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => by
    simp only [invitationTreeAux]
    split_ifs <;> trivial
  | fuel + 1, hist, A, i :: rem => by
    simp only [invitationTreeAux]
    split_ifs
    · rintro ⟨b'⟩
      cases b'
      · exact invitationTreeAux_boundedDepth b order fuel _ _ _
      · exact invitationTreeAux_boundedDepth b order fuel _ _ _
    · exact (invitationTreeAux_boundedDepth b order fuel hist A rem).mono (Nat.le_succ fuel)

/-- Uniform finite depth bound for `invitationTree`. -/
theorem invitationTree_boundedDepth {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (A₀ : Set V) (order : List V) :
    (invitationTree b A₀ order).BoundedDepth (invitationFuel order) :=
  invitationTreeAux_boundedDepth b order (invitationFuel order) [] A₀ _

private lemma invitationTreeAux_hist_suffix {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V)
      {j : V} {I : (invitationInfo V).InfoSet j}
      {next : (invitationInfo V).Act I → GameTree (invitationInfo V) (Option (Contract v))}
      (_ : TreePath (invitationTreeAux b order fuel hist A rem) (.node I next)),
      ∃ pre : List Bool, I.1 = pre ++ hist
  | 0, _, _, _, _, _, _, p => by cases p
  | _ + 1, _, _, [], _, _, _, p => by
    simp only [invitationTreeAux] at p
    split_ifs at p <;> cases p
  | fuel + 1, hist, A, i :: rem, j, I, next, p => by
    simp only [invitationTreeAux] at p
    by_cases hi : i ∈ A
    · rw [if_pos hi] at p
      cases p with
      | nil => exact ⟨[], rfl⟩
      | cons a rest =>
        cases ha : a.down with
        | true =>
          simp only [ha] at rest
          rcases invitationTreeAux_hist_suffix b order fuel (true :: hist) A rem rest with
            ⟨pre, hpre⟩
          exact ⟨pre ++ [true], by simpa [List.append_assoc] using hpre⟩
        | false =>
          simp only [ha] at rest
          rcases invitationTreeAux_hist_suffix b order fuel (false :: hist) (A \ {i}) _ rest with
            ⟨pre, hpre⟩
          exact ⟨pre ++ [false], by simpa [List.append_assoc] using hpre⟩
    · rw [if_neg hi] at p
      exact invitationTreeAux_hist_suffix b order fuel hist A rem p

private lemma eq_of_append_cons_eq {α : Type*} {l₁ l₂ s : List α} {x y : α}
    (h : l₁ ++ x :: s = l₂ ++ y :: s) : x = y := by
  have h1 : (l₁ ++ [x]) ++ s = (l₂ ++ [y]) ++ s := by simpa [List.append_assoc] using h
  have h2 : l₁ ++ [x] = l₂ ++ [y] := (List.append_inj_left' h1 rfl)
  have h3 := congrArg List.getLast? h2
  simpa using h3

/-- Perfect recall for `invitationTreeAux`. -/
theorem invitationTreeAux_perfectRecall {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V)
    (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V) :
    (invitationTreeAux b order fuel hist A rem).PerfectRecall := by
  induction fuel generalizing hist A rem with
  | zero =>
    intro _ _ _ _ p₁ _
    cases p₁
  | succ fuel ih =>
    cases rem with
    | nil =>
      by_cases hA : A.Nonempty
      · have htree : invitationTreeAux b order (fuel + 1) hist A [] =
            .term (some (b.contract A hA)) := by
          simp only [invitationTreeAux, dif_pos hA]
        intro I next₁ next₂ p₁ _
        rw [htree] at p₁
        cases p₁
      · have htree : invitationTreeAux b order (fuel + 1) hist A [] = .term none := by
          simp only [invitationTreeAux, dif_neg hA]
        intro I next₁ next₂ p₁ _
        rw [htree] at p₁
        cases p₁
    | cons i rem =>
      by_cases hi : i ∈ A
      · have htree : invitationTreeAux b order (fuel + 1) hist A (i :: rem) =
            .node (i := i) (hist, A, i :: rem) (fun accept ↦
              match accept.down with
              | true => invitationTreeAux b order fuel (true :: hist) A rem
              | false =>
                open scoped Classical in
                invitationTreeAux b order fuel (false :: hist) (A \ {i})
                  (order.filter (· ∈ A \ {i}))) := by
          simp only [invitationTreeAux, if_pos hi]
          rfl
        intro I next₁ next₂ p₁ p₂
        revert p₁ p₂
        rw [htree]
        intro p₁ p₂
        cases p₁ with
        | nil =>
          cases p₂ with
          | nil => rfl
          | cons a₂ r₂ =>
            cases ha₂ : a₂.down with
            | true =>
              simp only [ha₂] at r₂
              rcases invitationTreeAux_hist_suffix b order fuel (true :: hist) A rem r₂ with
                ⟨pre, hpre⟩
              have hlen := congrArg List.length hpre
              simp at hlen
              omega
            | false =>
              simp only [ha₂] at r₂
              rcases invitationTreeAux_hist_suffix b order fuel (false :: hist) (A \ {i}) _ r₂ with
                ⟨pre, hpre⟩
              have hlen := congrArg List.length hpre
              simp at hlen
              omega
        | cons a₁ r₁ =>
          cases p₂ with
          | nil =>
            cases ha₁ : a₁.down with
            | true =>
              simp only [ha₁] at r₁
              rcases invitationTreeAux_hist_suffix b order fuel (true :: hist) A rem r₁ with
                ⟨pre, hpre⟩
              have hlen := congrArg List.length hpre
              simp at hlen
              omega
            | false =>
              simp only [ha₁] at r₁
              rcases invitationTreeAux_hist_suffix b order fuel (false :: hist) (A \ {i}) _ r₁ with
                ⟨pre, hpre⟩
              have hlen := congrArg List.length hpre
              simp at hlen
              omega
          | cons a₂ r₂ =>
            have ha_eq : a₁ = a₂ := by
              rcases a₁ with ⟨b₁⟩
              rcases a₂ with ⟨b₂⟩
              congr 1
              have hs₁ : ∃ pre₁, I.1 = pre₁ ++ b₁ :: hist := by
                cases b₁
                · exact invitationTreeAux_hist_suffix b order fuel _ _ _ r₁
                · exact invitationTreeAux_hist_suffix b order fuel _ _ _ r₁
              have hs₂ : ∃ pre₂, I.1 = pre₂ ++ b₂ :: hist := by
                cases b₂
                · exact invitationTreeAux_hist_suffix b order fuel _ _ _ r₂
                · exact invitationTreeAux_hist_suffix b order fuel _ _ _ r₂
              rcases hs₁ with ⟨pre₁, h1⟩
              rcases hs₂ with ⟨pre₂, h2⟩
              exact eq_of_append_cons_eq (h1.symm.trans h2)
            subst ha_eq
            rcases a₁ with ⟨b₁⟩
            cases b₁ with
            | true =>
              have hih := ih (true :: hist) A rem I r₁ r₂
              simp only [TreePath.experience, hih]
            | false =>
              have hih := ih (false :: hist) (A \ {i}) _ I r₁ r₂
              simp only [TreePath.experience, hih]
      · have htree : invitationTreeAux b order (fuel + 1) hist A (i :: rem) =
            invitationTreeAux b order fuel hist A rem := by
          simp only [invitationTreeAux, if_neg hi]
        intro I next₁ next₂ p₁ p₂
        revert p₁ p₂
        rw [htree]
        exact fun p₁ p₂ ↦ ih hist A rem I p₁ p₂

/-- Perfect recall for `invitationTree`. -/
theorem invitationTree_perfectRecall {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (A₀ : Set V) (order : List V) :
    (invitationTree b A₀ order).PerfectRecall :=
  invitationTreeAux_perfectRecall b order (invitationFuel order) [] A₀ _

private lemma invitationTreeAux_play_subset {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V)
      (σ : StrategyProfile (invitationInfo V)) (c : Contract v),
      (invitationTreeAux b order fuel hist A rem).play σ = some c →
      ∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ c = b.contract T hT
  | 0, _, _, _, _, _, h => by simp [invitationTreeAux, GameTree.play] at h
  | _ + 1, _, A, [], _, c, h => by
    simp only [invitationTreeAux] at h
    split_ifs at h with hA
    · simp only [GameTree.play, Option.some.injEq] at h
      exact ⟨A, hA, Subset.rfl, h.symm⟩
    · simp [GameTree.play] at h
  | fuel + 1, hist, A, i :: rem, σ, c, h => by
    simp only [invitationTreeAux] at h
    by_cases hi : i ∈ A
    · rw [if_pos hi] at h
      simp only [GameTree.play] at h
      cases hb : (σ i (hist, A, i :: rem)).down with
      | true =>
        simp only [hb] at h
        exact invitationTreeAux_play_subset b order fuel (true :: hist) A rem σ c h
      | false =>
        simp only [hb] at h
        rcases invitationTreeAux_play_subset b order fuel (false :: hist) (A \ {i}) _ σ c h with
          ⟨T, hT, hTA, hEq⟩
        exact ⟨T, hT, hTA.trans sdiff_subset, hEq⟩
    · rw [if_neg hi] at h
      exact invitationTreeAux_play_subset b order fuel hist A rem σ c h

private lemma invitationTreeAux_path_term {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V) (c : Contract v),
      Nonempty (TreePath (invitationTreeAux b order fuel hist A rem) (.term (some c))) →
      ∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ c = b.contract T hT
  | 0, _, _, _, _, ⟨p⟩ => by cases p
  | _ + 1, _, A, [], c, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    split_ifs at p with hA
    · cases p
      exact ⟨A, hA, Subset.rfl, rfl⟩
    · cases p
  | fuel + 1, hist, A, i :: rem, c, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    by_cases hi : i ∈ A
    · rw [if_pos hi] at p
      cases p with
      | cons a rest =>
        cases ha : a.down with
        | true =>
          simp only [ha] at rest
          exact invitationTreeAux_path_term b order fuel (true :: hist) A rem c ⟨rest⟩
        | false =>
          simp only [ha] at rest
          rcases invitationTreeAux_path_term b order fuel (false :: hist) (A \ {i}) _ c ⟨rest⟩ with
            ⟨T, hT, hTA, hEq⟩
          exact ⟨T, hT, hTA.trans sdiff_subset, hEq⟩
    · rw [if_neg hi] at p
      exact invitationTreeAux_path_term b order fuel hist A rem c ⟨p⟩

open scoped Classical in
private lemma invitationTreeAux_node_spec {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) :
    ∀ (fuel : ℕ) (hist₀ : List Bool) (A₀ : Set V) (rem₀ : List V)
      {i : V} {I : (invitationInfo V).InfoSet i}
      {next : (invitationInfo V).Act I → GameTree (invitationInfo V) (Option (Contract v))},
      Nonempty (TreePath (invitationTreeAux b order fuel hist₀ A₀ rem₀) (.node I next)) →
      ∃ (fuel' : ℕ) (rem : List V),
        I.2.1 ⊆ A₀ ∧
        i ∈ I.2.1 ∧
        I.2.2 = i :: rem ∧
        next (ULift.up true) = invitationTreeAux b order fuel' (true :: I.1) I.2.1 rem ∧
        next (ULift.up false) =
          invitationTreeAux b order fuel' (false :: I.1) (I.2.1 \ {i})
            (order.filter (· ∈ I.2.1 \ {i}))
  | 0, _, _, _, _, _, _, ⟨p⟩ => by cases p
  | _ + 1, _, _, [], _, _, _, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    split_ifs at p <;> cases p
  | fuel + 1, hist₀, A₀, k :: rem₀, i, I, next, ⟨p⟩ => by
    simp only [invitationTreeAux] at p
    by_cases hk : k ∈ A₀
    · rw [if_pos hk] at p
      cases p with
      | nil => exact ⟨fuel, rem₀, Subset.rfl, hk, rfl, rfl, rfl⟩
      | cons a rest =>
        cases ha : a.down with
        | true =>
          simp only [ha] at rest
          exact invitationTreeAux_node_spec b order fuel (true :: hist₀) A₀ rem₀ ⟨rest⟩
        | false =>
          simp only [ha] at rest
          rcases invitationTreeAux_node_spec b order fuel (false :: hist₀) (A₀ \ {k}) _ ⟨rest⟩ with
            ⟨fuel', rem, hsub, hi, hrem, ht, hf⟩
          exact ⟨fuel', rem, hsub.trans sdiff_subset, hi, hrem, ht, hf⟩
    · rw [if_neg hk] at p
      exact invitationTreeAux_node_spec b order fuel hist₀ A₀ rem₀ ⟨p⟩

open scoped Classical in
private lemma invitationTreeAux_sincere_payoff_nonneg {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V)
    (i : V) (t : ℝ) (σ : StrategyProfile (invitationInfo V))
    (hσi : σ i = sincereInvitationStrategy b i t) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (i ∈ A → i ∉ rem → ∃ hA : A.Nonempty, t < b.payOf A hA i) →
      (∀ x ∈ A, x ∈ order) →
      0 ≤ memberPayoff ((invitationTreeAux b order fuel hist A rem).play σ) i t
  | 0, _, _, _, _, _ => by simp [invitationTreeAux, GameTree.play, memberPayoff]
  | _ + 1, _, A, [], hacc, _ => by
    simp only [invitationTreeAux]
    split_ifs with hA
    · simp only [GameTree.play, memberPayoff]
      rw [b.team_eq A hA]
      split_ifs with hiA
      · rcases hacc hiA (by simp) with ⟨hA', hlt⟩
        have hEq : b.payOf A hA' i = (b.contract A hA).pay i := rfl
        linarith
      · exact le_rfl
    · simp [GameTree.play, memberPayoff]
  | fuel + 1, hist, A, k :: rem, hacc, hord => by
    simp only [invitationTreeAux]
    by_cases hk : k ∈ A
    · rw [if_pos hk]
      simp only [GameTree.play]
      by_cases hki : k = i
      · subst hki
        rw [hσi]
        have hA : A.Nonempty := ⟨k, hk⟩
        simp only [sincereInvitationStrategy, dif_pos hA]
        by_cases hlt : t < b.payOf A hA k
        · simp only [decide_eq_true_eq.mpr hlt]
          exact invitationTreeAux_sincere_payoff_nonneg b order k t σ hσi fuel
            (true :: hist) A rem (fun _ _ ↦ ⟨hA, hlt⟩) hord
        · simp only [decide_eq_false hlt]
          exact invitationTreeAux_sincere_payoff_nonneg b order k t σ hσi fuel
            (false :: hist) (A \ {k}) (order.filter (· ∈ A \ {k}))
            (fun hmem _ ↦ False.elim (hmem.2 rfl)) (fun x hx ↦ hord x hx.1)
      · cases hb : (σ k (hist, A, k :: rem)).down with
        | true =>
          exact invitationTreeAux_sincere_payoff_nonneg b order i t σ hσi fuel
            (true :: hist) A rem
            (fun hiA hnot ↦ hacc hiA (by
              simp only [List.mem_cons, not_or]
              exact ⟨Ne.symm hki, hnot⟩))
            hord
        | false =>
          refine invitationTreeAux_sincere_payoff_nonneg b order i t σ hσi fuel
            (false :: hist) (A \ {k}) (order.filter (· ∈ A \ {k})) ?_
            (fun x hx ↦ hord x hx.1)
          intro hiA' hnot
          have hmem : i ∈ order.filter (· ∈ A \ {k}) := by
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨hord i hiA'.1, hiA'⟩
          exact False.elim (hnot hmem)
    · rw [if_neg hk]
      refine invitationTreeAux_sincere_payoff_nonneg b order i t σ hσi fuel hist A rem ?_ hord
      intro hiA hnot
      refine hacc hiA ?_
      simp only [List.mem_cons, not_or]
      exact ⟨fun hEq ↦ hk (hEq ▸ hiA), hnot⟩

open scoped Classical in
private lemma invitationTreeAux_voluntaryParticipation {V : Type*} {v : Set V → ℝ}
    (b : DivisionRule v) (order : List V) (e : V → ℝ) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      (∀ j ∈ A, j ∉ rem → ∃ hA : A.Nonempty, e j < b.payOf A hA j) →
      (∀ x ∈ A, x ∈ order) →
      ∀ c : Contract v,
        (invitationTreeAux b order fuel hist A rem).play
          (fun j ↦ sincereInvitationStrategy b j (e j)) = some c →
        c.IsViable e
  | 0, _, _, _, _, _, _, h => by simp [invitationTreeAux, GameTree.play] at h
  | _ + 1, _, A, [], hacc, _, c, h => by
    simp only [invitationTreeAux] at h
    split_ifs at h with hA
    · simp only [GameTree.play, Option.some.injEq] at h
      subst h
      intro j hj
      rw [b.team_eq A hA] at hj
      rcases hacc j hj (by simp) with ⟨hA', hlt⟩
      exact hlt
    · simp [GameTree.play] at h
  | fuel + 1, hist, A, i :: rem, hacc, hord, c, h => by
    simp only [invitationTreeAux] at h
    by_cases hi : i ∈ A
    · rw [if_pos hi] at h
      have hA : A.Nonempty := ⟨i, hi⟩
      simp only [GameTree.play, sincereInvitationStrategy, dif_pos hA] at h
      by_cases hlt : e i < b.payOf A hA i
      · simp only [decide_eq_true_eq.mpr hlt] at h
        refine invitationTreeAux_voluntaryParticipation b order e fuel
          (true :: hist) A rem ?_ hord c h
        intro j hjA hjnot
        by_cases hji : j = i
        · subst hji; exact ⟨hA, hlt⟩
        · exact hacc j hjA (by simp [hji, hjnot])
      · simp only [decide_eq_false hlt] at h
        refine invitationTreeAux_voluntaryParticipation b order e fuel
          (false :: hist) (A \ {i}) (order.filter (· ∈ A \ {i})) ?_
          (fun x hx ↦ hord x hx.1) c h
        intro j hjA' hjnot
        have hmem : j ∈ order.filter (· ∈ A \ {i}) := by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨hord j hjA'.1, hjA'⟩
        exact False.elim (hjnot hmem)
    · rw [if_neg hi] at h
      refine invitationTreeAux_voluntaryParticipation b order e fuel hist A rem ?_ hord c h
      intro j hjA hjnot
      exact hacc j hjA (by simp [show j ≠ i from fun hEq ↦ hi (hEq ▸ hjA), hjnot])

open scoped Classical in
private lemma invitationTreeAux_recruits_of_viable {V : Type*} [Finite V] {v : Set V → ℝ}
    (b : DivisionRule v) (hb_pm : IsRulePopMonotonic b) (order : List V) (e : V → ℝ) :
    ∀ (fuel : ℕ) (hist : List Bool) (A : Set V) (rem : List V),
      A.ncard * (order.length + 1) + rem.length + 1 ≤ fuel →
      (∃ (T : Set V) (hT : T.Nonempty), T ⊆ A ∧ (b.contract T hT).IsViable e) →
      ((invitationTreeAux b order fuel hist A rem).play
        (fun j ↦ sincereInvitationStrategy b j (e j))).isSome
  | 0, _, _, _, hfuel, _ => by omega
  | _ + 1, _, A, [], _, ⟨T, hT, hTA, _⟩ => by
    have hA : A.Nonempty := hT.mono hTA
    simp [invitationTreeAux, dif_pos hA, GameTree.play]
  | fuel + 1, hist, A, i :: rem, hfuel, ⟨T, hT, hTA, hviab⟩ => by
    simp only [List.length_cons] at hfuel
    simp only [invitationTreeAux]
    by_cases hi : i ∈ A
    · rw [if_pos hi]
      have hA : A.Nonempty := ⟨i, hi⟩
      simp only [GameTree.play, sincereInvitationStrategy, dif_pos hA]
      by_cases hlt : e i < b.payOf A hA i
      · simp only [decide_eq_true_eq.mpr hlt]
        exact invitationTreeAux_recruits_of_viable b hb_pm order e fuel (true :: hist) A rem
          (by omega) ⟨T, hT, hTA, hviab⟩
      · simp only [decide_eq_false hlt]
        have hi_not_T : i ∉ T := by
          intro hiT
          have hpm := hb_pm T A hT hA hTA i hiT
          have hv := hviab i (by rwa [b.team_eq T hT])
          exact hlt (hv.trans_le hpm)
        have hTA' : T ⊆ A \ {i} := fun j hjT ↦ ⟨hTA hjT, fun hji ↦ hi_not_T (hji ▸ hjT)⟩
        have hcard : (A \ {i}).ncard + 1 = A.ncard := ncard_sdiff_singleton_add_one hi
        have hfilt : (order.filter (· ∈ A \ {i})).length ≤ order.length :=
          List.length_filter_le _ order
        have hfuel' : (A \ {i}).ncard * (order.length + 1) +
            (order.filter (· ∈ A \ {i})).length + 1 ≤ fuel := by
          have h1 : (A \ {i}).ncard * (order.length + 1) + (order.length + 1) =
              A.ncard * (order.length + 1) := by
            rw [← hcard, Nat.add_mul, one_mul]
          omega
        exact invitationTreeAux_recruits_of_viable b hb_pm order e fuel (false :: hist)
          (A \ {i}) (order.filter (· ∈ A \ {i})) hfuel' ⟨T, hT, hTA', hviab⟩
    · rw [if_neg hi]
      exact invitationTreeAux_recruits_of_viable b hb_pm order e fuel hist A rem
        (by omega) ⟨T, hT, hTA, hviab⟩

/-- Sincere invitations procedure for division rule `b` on pool `A₀` in order `order`. -/
noncomputable def invitationsProcedure.{u} {V : Type u} {v : Set V → ℝ}
    (b : DivisionRule v) (A₀ : Set V) (order : List V) : Procedure.{u, u} V v where
  protocol :=
    { info := invitationInfo V
      tree := invitationTree b A₀ order
      finite_depth := ⟨invitationFuel order, invitationTree_boundedDepth b A₀ order⟩
      perfect_recall := invitationTree_perfectRecall b A₀ order }
  prescribed := sincereInvitationStrategy b

/-- Sincere answers to sequential invitations are obviously dominant for every population-monotonic
rule on any pool `A₀` covered by `order`. -/
theorem invitationTree_sincere_obviouslyDominant {V : Type*} [Finite V] {v : Set V → ℝ}
    (b : DivisionRule v) (hb_pm : IsRulePopMonotonic b)
    (A₀ : Set V) (order : List V) (hord : ∀ x ∈ A₀, x ∈ order) (i : V) (t : ℝ) :
    IsObviouslyDominant (invitationsProcedure b A₀ order).protocol
      (sincereInvitationStrategy b i t) t := by
  classical
  change IsObviouslyDominant
    ({ info := invitationInfo V
       tree := invitationTree b A₀ order
       finite_depth := ⟨invitationFuel order, invitationTree_boundedDepth b A₀ order⟩
       perfect_recall := invitationTree_perfectRecall b A₀ order } : Protocol V v)
    (sincereInvitationStrategy b i t) t
  rw [isObviouslyDominant_iff_forall]
  intro σi' I hdep next₁ next₂ hp₁ hp₂ σ₁ σ₂ hσ₁ hσ₂
  rcases invitationTreeAux_node_spec b order (invitationFuel order) [] A₀ _ hp₁ with
    ⟨fuel₁, rem₁, hsub₁, hiA, _, ht₁, hf₁⟩
  rcases invitationTreeAux_node_spec b order (invitationFuel order) [] A₀ _ hp₂ with
    ⟨fuel₂, rem₂, _, _, _, ht₂, hf₂⟩
  have hA : I.2.1.Nonempty := ⟨i, hiA⟩
  have hne : sincereInvitationStrategy b i t I ≠ σi' I := hdep.1
  have hfalse_zero : ∀ (fuel' : ℕ) (σ : StrategyProfile (invitationInfo V)),
      memberPayoff ((invitationTreeAux b order fuel' (false :: I.1) (I.2.1 \ {i})
        (order.filter (· ∈ I.2.1 \ {i}))).play σ) i t = 0 := by
    intro fuel' σ
    cases ho : (invitationTreeAux b order fuel' (false :: I.1) (I.2.1 \ {i})
        (order.filter (· ∈ I.2.1 \ {i}))).play σ with
    | none => simp [memberPayoff]
    | some c =>
      rcases invitationTreeAux_play_subset b order fuel' _ _ _ σ c ho with ⟨T, hT, hTA', rfl⟩
      have hiT : i ∉ (b.contract T hT).team := by
        rw [b.team_eq T hT]
        intro hiT
        exact (hTA' hiT).2 rfl
      simp [memberPayoff, if_neg hiT]
  by_cases hlt : t < b.payOf I.2.1 hA i
  · have h1_act : σ₁ i I = ULift.up true := by
      rw [hσ₁]; simp [sincereInvitationStrategy, dif_pos hA, hlt]; rfl
    have h2_act : σ₂ i I = ULift.up false := by
      rw [hσ₂]
      cases hval : (σi' I).down with
      | false => exact ULift.ext _ _ hval
      | true =>
        exfalso
        apply hne
        rw [← hσ₁, h1_act]
        exact ULift.ext _ _ hval.symm
    simp only [GameTree.play, h1_act, h2_act, ht₁, hf₂]
    rw [hfalse_zero fuel₂ σ₂]
    exact invitationTreeAux_sincere_payoff_nonneg b order i t σ₁ hσ₁ fuel₁
      (true :: I.1) I.2.1 rem₁ (fun _ _ ↦ ⟨hA, hlt⟩) (fun x hx ↦ hord x (hsub₁ hx))
  · have h1_act : σ₁ i I = ULift.up false := by
      rw [hσ₁]; simp [sincereInvitationStrategy, dif_pos hA, hlt]; rfl
    have h2_act : σ₂ i I = ULift.up true := by
      rw [hσ₂]
      cases hval : (σi' I).down with
      | true => exact ULift.ext _ _ hval
      | false =>
        exfalso
        apply hne
        rw [← hσ₁, h1_act]
        exact ULift.ext _ _ hval.symm
    simp only [GameTree.play, h1_act, h2_act, hf₁, ht₂]
    rw [hfalse_zero fuel₁ σ₁]
    cases ho : (invitationTreeAux b order fuel₂ (true :: I.1) I.2.1 rem₂).play σ₂ with
    | none => simp [memberPayoff]
    | some c =>
      rcases invitationTreeAux_play_subset b order fuel₂ _ _ _ σ₂ c ho with ⟨T, hT, hTA, rfl⟩
      simp only [memberPayoff, b.team_eq T hT]
      split_ifs with hiT
      · have hpm := hb_pm T I.2.1 hT hA hTA i hiT
        have hle : b.payOf I.2.1 hA i ≤ t := not_lt.mp hlt
        change b.payOf T hT i - t ≤ 0
        linarith
      · exact le_rfl

/-- **Reliable OSP implementation of population-monotonic rules**
(`propPopMonotonicInvitationsSpec`, `main.tex` §3). -/
theorem prop_pop_monotonic_invitations :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ) (b : DivisionRule v),
      IsRulePopMonotonic b →
        ∀ order : List V, IsOrderOf (univ : Set V) order →
          ∃ M : Procedure.{0, 0} V v,
            IsInvitationsProcedure b univ order M ∧
            IsOSPProcedure M ∧
            IsReliable M ∧
            ReliablyImplements M b := by
  intro V _ v b hb_pm order horder
  classical
  let M : Procedure.{0, 0} V v := invitationsProcedure b univ order
  have hord : ∀ x ∈ (univ : Set V), x ∈ order := fun x hx ↦ (horder.2 x).mpr hx
  have hVP : HasVoluntaryParticipation M := by
    intro e _ c hc
    dsimp only [M, prescribedOutcome, invitationsProcedure, invitationTree] at hc
    refine invitationTreeAux_voluntaryParticipation b order e (invitationFuel order)
      [] univ _ ?_ hord c hc
    intro j hj hjnot
    have hmem : j ∈ List.filter (fun x ↦ @decide (x ∈ (univ : Set V))
        (Classical.propDecidable _)) order := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hord j hj, hj⟩
    exact False.elim (hjnot hmem)
  have hOSP : IsOSPProcedure M :=
    ⟨fun i t _ ↦ invitationTree_sincere_obviouslyDominant b hb_pm univ order hord i t, hVP⟩
  have hMenu : M.menu ⊆ b.fullMenu := by
    intro c hc
    rcases invitationTreeAux_path_term b order (invitationFuel order) [] univ _ c hc with
      ⟨T, hT, _, hEq⟩
    exact ⟨T, hT, hEq⟩
  have hcard : (univ : Set V).ncard = order.length := by
    cases nonempty_fintype V
    have hset : order.toFinset = Finset.univ := by
      ext x
      simp [horder.2 x]
    rw [ncard_univ, Nat.card_eq_fintype_card, ← Finset.card_univ, ← hset,
      List.toFinset_card_of_nodup horder.1]
  have hImpl : ReliablyImplements M b := by
    refine ⟨hVP, hMenu, fun e _ ⟨c, ⟨T, hT, hc_eq⟩, hviab⟩ ↦ ?_⟩
    subst hc_eq
    dsimp only [M, prescribedOutcome, invitationsProcedure, invitationTree]
    refine invitationTreeAux_recruits_of_viable b hb_pm order e (invitationFuel order)
      [] univ _ ?_ ⟨T, hT, subset_univ T, hviab⟩
    have hfilt := List.length_filter_le
      (fun x ↦ @decide (x ∈ (univ : Set V)) (Classical.propDecidable _)) order
    rw [hcard, invitationFuel]
    nlinarith
  have hRel : IsReliable M :=
    fun e he ⟨c, hc_mem, hc_viab⟩ ↦ hImpl.2.2 e he ⟨c, hMenu hc_mem, hc_viab⟩
  exact ⟨M, ⟨rfl, rfl, fun _ _ ↦ rfl⟩, hOSP, hRel, hImpl⟩

/-! ## 6. Theorem C.1 (Population-Monotonic Shapley Value) (`§4`, `App. C.1`) -/

private lemma shapleyPlan_sum {V : Type*} [Finite V] {v : Set V → ℝ} (hv0 : v ∅ = 0)
    (σ : Fin (univ : Set V).ncard ≃ V) :
    (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ := by
  cases nonempty_fintype V
  let n := (univ : Set V).ncard
  let remNat : ℕ → Set V := fun m ↦ {j : V | m ≤ (σ.symm j : ℕ)}
  have hrem0 : remNat 0 = univ := by ext j; simp [remNat]
  have hremN : remNat n = ∅ := by
    ext j
    change n ≤ (σ.symm j : ℕ) ↔ False
    simp only [iff_false, not_le]
    exact (σ.symm j).2
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp σ]
  have hstep : ∀ k : Fin n,
      shapleyPlan v σ (σ k) =
        (- potential v (remNat (k.1 + 1))) - (- potential v (remNat k.1)) := by
    intro k
    have hk_mem : σ k ∈ remainingPool σ k := by simp [remainingPool]
    have hpool : remainingPool σ k = remNat k.1 := rfl
    have hsdiff : remainingPool σ k \ {σ k} = remNat (k.1 + 1) := by
      ext j
      change (k ≤ σ.symm j ∧ j ≠ σ k) ↔ k.1 + 1 ≤ (σ.symm j : ℕ)
      rw [Fin.le_def]
      refine ⟨fun ⟨hle, hne⟩ ↦ ?_, fun hle ↦ ⟨Nat.le_of_succ_le hle, ?_⟩⟩
      · refine Nat.succ_le_of_lt (lt_of_le_of_ne hle fun hEq ↦ hne ?_)
        have hfin : σ.symm j = k := Fin.ext hEq.symm
        exact σ.symm_apply_eq.mp hfin
      · rintro rfl
        rw [σ.symm_apply_apply] at hle
        exact absurd hle (Nat.not_succ_le_self k.1)
    simp only [shapleyPlan, σ.symm_apply_apply]
    rw [potential_identity v hv0 (remainingPool σ k) (σ k) hk_mem, hsdiff, hpool]
    ring
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ (- potential v (remNat (m + 1))) - (- potential v (remNat m))) n,
    Finset.sum_range_sub (fun m ↦ - potential v (remNat m)) n,
    hremN, hrem0, potential_empty]
  ring

private lemma potential_le_of_blocks_all_shapley {V : Type*} [Finite V] {v : Set V → ℝ}
    (hv0 : v ∅ = 0) {e : V → ℝ}
    (hblk : ∀ T : Set V, T.Nonempty → ∃ i ∈ T, shapleyShare v T i ≤ e i)
    (A : Set V) :
    potential v A ≤ ∑ᶠ i ∈ A, e i := by
  suffices h : ∀ n : ℕ, ∀ B : Set V, B.ncard = n → potential v B ≤ ∑ᶠ i ∈ B, e i from
    h A.ncard A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · rw [potential_empty, finsum_mem_empty]
    · rcases hblk B hB_ne with ⟨i, hiB, hle⟩
      have hlt : (B \ {i}).ncard < n := hcard ▸ ncard_sdiff_singleton_lt_of_mem hiB
      have hih := ih _ hlt (B \ {i}) rfl
      have hid := potential_identity v hv0 B i hiB
      have hsplit := finsum_mem_split_singleton hiB e
      linarith

/-- **Theorem C.1 (Population-monotonic Shapley value)** (`thmPopMonotonicOptSpec`,
`online_appendix.tex` App. C.1; yields Theorem 1 immediately on linear-quadratic networks). -/
theorem thm_pop_monotonic_opt :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ),
      v ∅ = 0 → (∀ i : V, 0 < v {i}) → IsShapleyPopMonotonic v →
        (∀ M : Procedure.{0, 0} V v, IsOSPProcedure M →
          (∃ e : V → ℝ, IsPlan e ∧ prescribedOutcome M e = none ∧
            (∑ᶠ i : V, e i) ≤ potential v univ) ∧
          stoppingCost M ≤ potential v univ) ∧
        (∃ b : DivisionRule v, IsFairDivisionRule v b ∧
          ∀ order : List V, IsOrderOf (univ : Set V) order →
            ∃ M : Procedure.{0, 0} V v,
              IsInvitationsProcedure b univ order M ∧
              IsOSPProcedure M ∧
              IsReliable M ∧
              IsLeast (stoppingCosts M) (potential v univ) ∧
              ∀ σ : Fin (univ : Set V).ncard ≃ V,
                IsPlan (shapleyPlan v σ) ∧
                prescribedOutcome M (shapleyPlan v σ) = none ∧
                (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ) := by
  intro V _ v hv0 hpos hpm
  have hsolo : ∀ i : V, 0 ≤ v {i} := fun i ↦ (hpos i).le
  have hsh_pos : ∀ (S : Set V), ∀ i ∈ S, 0 < shapleyShare v S i := by
    intro S i hi
    have h1 := hpm {i} S (singleton_subset_iff.mpr hi) i (mem_singleton i)
    rw [shapleyShare_singleton hv0 i] at h1
    exact (hpos i).trans_le h1
  refine ⟨?_, ?_⟩
  · intro M hOSP
    rcases bound_from_pool_box hv0 hsolo hpm hOSP univ (fun _ ↦ 0)
      (fun _ _ ↦ le_rfl) (fun _ _ _ c _ ↦ subset_univ c.team) with
      ⟨e, he_plan, -, -, he_none, he_sum⟩
    rw [finsum_mem_univ] at he_sum
    have hbdd : BddBelow (stoppingCosts M) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨e', he', _, rfl⟩
      rw [← finsum_mem_univ]
      exact finsum_mem_nonneg fun i _ ↦ he' i
    exact ⟨⟨e, he_plan, he_none, he_sum⟩,
      (csInf_le hbdd ⟨e, he_plan, he_none, rfl⟩).trans he_sum⟩
  · let b : DivisionRule v :=
      { contract := fun S hS ↦
          { team := S
            pay := shapleyShare v S
            nonempty := hS
            pay_pos := fun i hi ↦ hsh_pos S i hi
            pay_sum := shapleyShare_sum hv0 S
            pay_outside := fun i hi ↦ by simp [shapleyShare, dif_neg hi] }
        team_eq := fun _ _ ↦ rfl }
    have hb_fair : IsFairDivisionRule v b := fun _ _ _ _ ↦ rfl
    have hb_pm : IsRulePopMonotonic b := fun T A _ _ hTA i hi ↦ hpm T A hTA i hi
    refine ⟨b, hb_fair, fun order horder ↦ ?_⟩
    rcases prop_pop_monotonic_invitations V v b hb_pm order horder with
      ⟨M, hInv, hOSP, hRel, hImpl⟩
    have hσ_ok : ∀ σ : Fin (univ : Set V).ncard ≃ V,
        IsPlan (shapleyPlan v σ) ∧
        prescribedOutcome M (shapleyPlan v σ) = none ∧
        (∑ᶠ i : V, shapleyPlan v σ i) = potential v univ := by
      intro σ
      have hplan : IsPlan (shapleyPlan v σ) := by
        intro i
        exact (hsh_pos (remainingPool σ (σ.symm i)) i (by simp [remainingPool])).le
      have hnone : prescribedOutcome M (shapleyPlan v σ) = none := by
        cases ho : prescribedOutcome M (shapleyPlan v σ) with
        | none => rfl
        | some c =>
          have hc_viab : c.IsViable (shapleyPlan v σ) := hOSP.2 _ hplan c ho
          have hc_mem : c ∈ M.menu := by
            have hpm_path :=
              play_mem_path M.protocol.tree (fun j ↦ M.prescribed j (shapleyPlan v σ j))
            change Nonempty (TreePath M.protocol.tree
              (.term (prescribedOutcome M (shapleyPlan v σ)))) at hpm_path
            rwa [ho] at hpm_path
          rcases hImpl.2.1 hc_mem with ⟨S, hS, rfl⟩
          obtain ⟨i₀, hi₀S, hmin⟩ :=
            Set.exists_min_image S (fun j ↦ (σ.symm j : ℕ)) (toFinite S) hS
          have hS_sub : S ⊆ remainingPool σ (σ.symm i₀) := fun j hjS ↦
            Fin.le_def.mpr (hmin j hjS)
          have hle := hpm S (remainingPool σ (σ.symm i₀)) hS_sub i₀ hi₀S
          have hlt := hc_viab i₀ hi₀S
          exact absurd hlt (not_lt.mpr hle)
      exact ⟨hplan, hnone, shapleyPlan_sum hv0 σ⟩
    have hLeast : IsLeast (stoppingCosts M) (potential v univ) := by
      refine ⟨?_, ?_⟩
      · cases nonempty_fintype V
        have hcard : Fintype.card V = (univ : Set V).ncard := by
          rw [ncard_univ, Nat.card_eq_fintype_card]
        let σ : Fin (univ : Set V).ncard ≃ V := (Fintype.equivFinOfCardEq hcard).symm
        rcases hσ_ok σ with ⟨hplan, hnone, hsum⟩
        exact ⟨shapleyPlan v σ, hplan, hnone, hsum.symm⟩
      · rintro _ ⟨e, he, hnone, rfl⟩
        have hblk : ∀ T : Set V, T.Nonempty → ∃ i ∈ T, shapleyShare v T i ≤ e i := by
          intro T hT
          by_contra! hlt
          have hviab : (b.contract T hT).IsViable e := fun i hi ↦ hlt i hi
          have hsome := hImpl.2.2 e he ⟨b.contract T hT, ⟨T, hT, rfl⟩, hviab⟩
          rw [hnone] at hsome
          simp at hsome
        have hle := potential_le_of_blocks_all_shapley hv0 hblk univ
        rwa [finsum_mem_univ] at hle
    exact ⟨M, hInv, hOSP, hRel, hLeast, hσ_ok⟩

/-! ## 7. Reliable Rule Implementation and Theorem 2 (Essential Divisions) (`§5`) -/

/-- **Characterization of reliable rule implementation** (`propReliableRuleImplCharSpec`,
`main.tex` §5): a reliable procedure with voluntary participation whose menu follows rule `b`
reliably implements `b` iff `Γ(M)` contains every contract essential under `b`'s full menu. -/
theorem prop_reliable_rule_impl_char :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ) (b : DivisionRule v) (M : Procedure.{0, 0} V v),
      HasVoluntaryParticipation M → IsReliable M → M.menu ⊆ b.fullMenu →
        (ReliablyImplements M b ↔ ∀ c : Contract v, IsEssential b.fullMenu c → c ∈ M.menu) := by
  classical
  intro V _ v b M hVP hRel hSub
  have hrange_fin : (range v).Finite := (toFinite (univ : Set (Set V))).image v |>.subset
    (by rintro _ ⟨S, rfl⟩; exact ⟨S, mem_univ S, rfl⟩)
  refine ⟨fun hImpl c ⟨hc_full, e₀, he₀, hc_viab, hblk⟩ ↦ ?_, fun hEssIn ↦ ?_⟩
  · let B : ℝ := max 0 (sSup (range v)) + 1
    let e : V → ℝ := fun j ↦ if j ∈ c.team then e₀ j else B
    have he_plan : IsPlan e := by
      intro j
      by_cases hj : j ∈ c.team
      · simp only [e, if_pos hj]; exact he₀ j
      · simp only [e, if_neg hj]
        have : (0 : ℝ) ≤ max 0 (sSup (range v)) := le_max_left 0 _
        linarith
    have hc_viab_e : c.IsViable e := fun j hj ↦ by simp only [e, if_pos hj]; exact hc_viab j hj
    have hsome : (prescribedOutcome M e).isSome := hImpl.2.2 e he_plan ⟨c, hc_full, hc_viab_e⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
    have hc'_mem : c' ∈ M.menu := by
      have hp := play_mem_path M.protocol.tree (fun j ↦ M.prescribed j (e j))
      change Nonempty (TreePath M.protocol.tree (.term (prescribedOutcome M e))) at hp
      rwa [hc'] at hp
    have hc'_full : c' ∈ b.fullMenu := hSub hc'_mem
    have hc'_viab : c'.IsViable e := hVP e he_plan c' hc'
    have hc'_sub : c'.team ⊆ c.team := by
      intro j hj
      by_contra hjnot
      have hlt := hc'_viab j hj
      simp only [e, if_neg hjnot] at hlt
      have hpay : c'.pay j ≤ sSup (range v) :=
        (c'.pay_le_proceeds hj).trans (le_csSup hrange_fin.bddAbove ⟨c'.team, rfl⟩)
      have hleB : sSup (range v) ≤ max 0 (sSup (range v)) := le_max_right 0 _
      linarith
    have hc'_team : c'.team = c.team := by
      by_contra hne
      have hssub : c'.team ⊂ c.team := ⟨hc'_sub, fun h ↦ hne (Subset.antisymm hc'_sub h)⟩
      have hnot_viab := hblk c'.team c'.nonempty hssub c' hc'_full rfl
      refine hnot_viab fun j hj ↦ ?_
      have h := hc'_viab j hj
      simpa [e, if_pos (hc'_sub hj)] using h
    rcases hc_full with ⟨S₁, hS₁, rfl⟩
    rcases hc'_full with ⟨S₂, hS₂, hc'_eq⟩
    rw [hc'_eq, b.team_eq S₂ hS₂, b.team_eq S₁ hS₁] at hc'_team
    subst hc'_team
    rwa [← hc'_eq]
  · refine ⟨hVP, hSub, fun e he ⟨c₀, hc₀_mem, hc₀_viab⟩ ↦ ?_⟩
    rcases exists_essential_of_viable he hc₀_mem hc₀_viab with ⟨c, hc_ess, -, hc_viab⟩
    exact hRel e he ⟨c, hEssIn c hc_ess, hc_viab⟩

private lemma essential_divisions_unique {V : Type} [Finite V] {v : Set V → ℝ}
    {M : Procedure.{0, 0} V v} (hOSP : IsOSPProcedure M)
    {S : Set V} {c₁ c₂ : Contract v}
    (hc₁ : IsEssential M.menu c₁) (hc₂ : IsEssential M.menu c₂)
    (hS₁ : c₁.team = S) (hS₂ : c₂.team = S)
    (hrec : S = univ ∨ IsReliable M) :
    c₁ = c₂ := by
  classical
  by_contra hne
  have hrange_fin : (range v).Finite := (toFinite (univ : Set (Set V))).image v |>.subset
    (by rintro _ ⟨T, rfl⟩; exact ⟨T, mem_univ T, rfl⟩)
  let D : Set V := {j ∈ S | c₁.pay j ≠ c₂.pay j}
  have hD_ne : D.Nonempty := by
    by_contra hD_empty
    apply hne
    apply Contract.ext
    · exact hS₁.trans hS₂.symm
    · funext j
      by_cases hjS : j ∈ S
      · by_contra hpay_ne
        exact hD_empty ⟨j, hjS, hpay_ne⟩
      · rw [c₁.pay_outside j (hS₁ ▸ hjS), c₂.pay_outside j (hS₂ ▸ hjS)]
  have hS_ne : S.Nonempty := hS₁ ▸ c₁.nonempty
  have hS_pos : (0 : ℝ) < (S.ncard : ℝ) := Nat.cast_pos.mpr ((ncard_pos).mpr hS_ne)
  rcases hc₁ with ⟨hc₁_mem, e₁₀, he₁₀, hc₁_viab, hblk₁⟩
  rcases hc₂ with ⟨hc₂_mem, e₂₀, he₂₀, hc₂_viab, hblk₂⟩
  let posSet : Set ℝ :=
    (fun j ↦ c₁.pay j - e₁₀ j) '' S ∪
    (fun j ↦ c₂.pay j - e₂₀ j) '' S ∪
    (fun j ↦ |c₁.pay j - c₂.pay j| / (S.ncard : ℝ)) '' D
  have hpos_fin : posSet.Finite :=
    (((toFinite S).image _).union ((toFinite S).image _)).union ((toFinite D).image _)
  have hpos_ne : posSet.Nonempty := by
    rcases hS_ne with ⟨j, hjS⟩
    exact ⟨c₁.pay j - e₁₀ j, Or.inl (Or.inl ⟨j, hjS, rfl⟩)⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Set.exists_min_image posSet id hpos_fin hpos_ne
  have hm_pos : 0 < m := by
    rcases hm_mem with (⟨j, hjS, rfl⟩ | ⟨j, hjS, rfl⟩) | ⟨j, hjD, rfl⟩
    · linarith [hc₁_viab j (hS₁ ▸ hjS)]
    · linarith [hc₂_viab j (hS₂ ▸ hjS)]
    · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hjD.2)) hS_pos
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_lt : ε < m := by dsimp only [ε]; linarith
  have hε₁ : ∀ j ∈ S, e₁₀ j ≤ c₁.pay j - ε := fun j hjS ↦ by
    have hm_le : m ≤ c₁.pay j - e₁₀ j := hm_min _ (Or.inl (Or.inl ⟨j, hjS, rfl⟩))
    linarith
  have hε₂ : ∀ j ∈ S, e₂₀ j ≤ c₂.pay j - ε := fun j hjS ↦ by
    have hm_le : m ≤ c₂.pay j - e₂₀ j := hm_min _ (Or.inl (Or.inr ⟨j, hjS, rfl⟩))
    linarith
  have hε_sep : ∀ j ∈ D, (S.ncard : ℝ) * ε < |c₁.pay j - c₂.pay j| := by
    intro j hjD
    have hm_le : m ≤ |c₁.pay j - c₂.pay j| / (S.ncard : ℝ) :=
      hm_min _ (Or.inr ⟨j, hjD, rfl⟩)
    have hlt : ε < |c₁.pay j - c₂.pay j| / (S.ncard : ℝ) := by linarith
    exact (lt_div_iff₀' hS_pos).mp hlt
  let B : ℝ := max 0 (sSup (range v)) + 1
  let e₁ : V → ℝ := fun j ↦ if j ∈ S then c₁.pay j - ε else B
  let e₂ : V → ℝ := fun j ↦ if j ∈ S then c₂.pay j - ε else B
  have hB_nonneg : 0 ≤ B := by
    have : (0 : ℝ) ≤ max 0 (sSup (range v)) := le_max_left 0 _
    linarith
  have he₁_plan : IsPlan e₁ := fun j ↦ by
    by_cases hj : j ∈ S
    · simp only [e₁, if_pos hj]; linarith [he₁₀ j, hε₁ j hj]
    · simp only [e₁, if_neg hj]; exact hB_nonneg
  have he₂_plan : IsPlan e₂ := fun j ↦ by
    by_cases hj : j ∈ S
    · simp only [e₂, if_pos hj]; linarith [he₂₀ j, hε₂ j hj]
    · simp only [e₂, if_neg hj]; exact hB_nonneg
  have hc₁_viab_e₁ : c₁.IsViable e₁ := fun j hj ↦ by
    have hjS : j ∈ S := hS₁ ▸ hj
    simp only [e₁, if_pos hjS]; linarith
  have hc₂_viab_e₂ : c₂.IsViable e₂ := fun j hj ↦ by
    have hjS : j ∈ S := hS₂ ▸ hj
    simp only [e₂, if_pos hjS]; linarith
  have hrec₁ : (prescribedOutcome M e₁).isSome := by
    rcases hrec with rfl | hRel
    · exact lemma_full_team_recruitment V v M hOSP e₁ he₁_plan ⟨c₁, hc₁_mem, hS₁, hc₁_viab_e₁⟩
    · exact hRel e₁ he₁_plan ⟨c₁, hc₁_mem, hc₁_viab_e₁⟩
  have hrec₂ : (prescribedOutcome M e₂).isSome := by
    rcases hrec with rfl | hRel
    · exact lemma_full_team_recruitment V v M hOSP e₂ he₂_plan ⟨c₂, hc₂_mem, hS₂, hc₂_viab_e₂⟩
    · exact hRel e₂ he₂_plan ⟨c₂, hc₂_mem, hc₂_viab_e₂⟩
  obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp hrec₁
  obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp hrec₂
  have hteam_eq : ∀ (a : Contract v) (e : V → ℝ) (e₀ : V → ℝ),
      IsPlan e → prescribedOutcome M e = some a →
      (∀ j ∉ S, e j = B) → (∀ j ∈ S, e₀ j ≤ e j) →
      (∀ T, T.Nonempty → T ⊂ S → BlocksTeam M.menu e₀ T) →
      a.team = S := by
    intro a e e₀ he_pl ha he_out he_ge hblk
    have ha_mem : a ∈ M.menu := by
      have hp := play_mem_path M.protocol.tree (fun j ↦ M.prescribed j (e j))
      change Nonempty (TreePath M.protocol.tree (.term (prescribedOutcome M e))) at hp
      rwa [ha] at hp
    have ha_viab : a.IsViable e := hOSP.2 e he_pl a ha
    have ha_sub : a.team ⊆ S := by
      intro j hj
      by_contra hjS
      have hlt := ha_viab j hj
      rw [he_out j hjS] at hlt
      have hpay : a.pay j ≤ sSup (range v) :=
        (a.pay_le_proceeds hj).trans (le_csSup hrange_fin.bddAbove ⟨a.team, rfl⟩)
      have hleB : sSup (range v) ≤ max 0 (sSup (range v)) := le_max_right 0 _
      linarith
    by_contra hne_team
    have hssub : a.team ⊂ S := ⟨ha_sub, fun h ↦ hne_team (Subset.antisymm ha_sub h)⟩
    refine hblk a.team a.nonempty hssub a ha_mem rfl fun j hj ↦ ?_
    exact (he_ge j (ha_sub hj)).trans_lt (ha_viab j hj)
  have ha₁_team : a₁.team = S :=
    hteam_eq a₁ e₁ e₁₀ he₁_plan ha₁ (fun j hj ↦ by simp [e₁, hj])
      (fun j hj ↦ by simp only [e₁, if_pos hj]; exact hε₁ j hj) (hS₁ ▸ hblk₁)
  have ha₂_team : a₂.team = S :=
    hteam_eq a₂ e₂ e₂₀ he₂_plan ha₂ (fun j hj ↦ by simp [e₂, hj])
      (fun j hj ↦ by simp only [e₂, if_pos hj]; exact hε₂ j hj) (hS₂ ▸ hblk₂)
  have hpay_bounds : ∀ (a c : Contract v) (e : V → ℝ),
      IsPlan e → prescribedOutcome M e = some a →
      a.team = S → c.team = S → (∀ j ∈ S, e j = c.pay j - ε) →
      ∀ j ∈ S, c.pay j - ε < a.pay j ∧ a.pay j ≤ c.pay j + ((S.ncard : ℝ) - 1) * ε := by
    intro a c e he_pl ha ha_t hc_t he_in j hjS
    have ha_viab : a.IsViable e := hOSP.2 e he_pl a ha
    have hlow : ∀ k ∈ S, c.pay k - ε < a.pay k := fun k hk ↦ by
      rw [← he_in k hk]; exact ha_viab k (ha_t ▸ hk)
    refine ⟨hlow j hjS, ?_⟩
    have hsum_eq : (∑ᶠ k ∈ S, a.pay k) = ∑ᶠ k ∈ S, c.pay k := by
      rw [← ha_t, a.pay_sum, ha_t, ← hc_t, c.pay_sum]
    rw [← finsum_mem_split_singleton hjS a.pay, ← finsum_mem_split_singleton hjS c.pay] at hsum_eq
    have hrest_le : (∑ᶠ k ∈ S \ {j}, (c.pay k - ε)) ≤ ∑ᶠ k ∈ S \ {j}, a.pay k :=
      finsum_mem_le fun k hk ↦ (hlow k hk.1).le
    rw [finsum_mem_sub_distrib _ _ (toFinite (S \ {j})), finsum_mem_const (S \ {j}) ε] at hrest_le
    have hcard : ((S \ {j}).ncard : ℝ) = (S.ncard : ℝ) - 1 := by
      have hc : (S \ {j}).ncard + 1 = S.ncard := ncard_sdiff_singleton_add_one hjS
      have hc' : ((S \ {j}).ncard : ℝ) + 1 = (S.ncard : ℝ) := by exact_mod_cast hc
      linarith
    rw [hcard] at hrest_le
    linarith
  have ha₁_bds := hpay_bounds a₁ c₁ e₁ he₁_plan ha₁ ha₁_team hS₁ (fun j hj ↦ by simp [e₁, hj])
  have ha₂_bds := hpay_bounds a₂ c₂ e₂ he₂_plan ha₂ ha₂_team hS₂ (fun j hj ↦ by simp [e₂, hj])
  have hpay_ne_D : ∀ j ∈ D, a₁.pay j ≠ a₂.pay j := by
    intro j hjD hpay_eq
    have h1 := ha₁_bds j hjD.1
    have h2 := ha₂_bds j hjD.1
    have hsep := hε_sep j hjD
    have habs : |c₁.pay j - c₂.pay j| < (S.ncard : ℝ) * ε := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hout_ne : prescribedOutcome M e₁ ≠ prescribedOutcome M e₂ := by
    rcases hD_ne with ⟨k, hkD⟩
    intro hEq
    rw [ha₁, ha₂] at hEq
    injection hEq with ha_eq
    exact hpay_ne_D k hkD (congrArg (fun c : Contract v ↦ c.pay k) ha_eq)
  rcases exists_firstDisagreement_of_play_ne hout_ne with ⟨i, hi⟩
  rcases firstDisagreement_spec M.protocol.perfect_recall hi with
    ⟨I, _, _, _, _, hact_ne, -, -⟩
  have hei_ne : e₁ i ≠ e₂ i := fun hEq ↦ hact_ne (by simp [hEq])
  have hiS : i ∈ S := by
    by_contra hinot
    exact hei_ne (by simp [e₁, e₂, hinot])
  have hiD : i ∈ D := by
    refine ⟨hiS, fun hEq ↦ hei_ne ?_⟩
    simp [e₁, e₂, hiS, hEq]
  have hlem := (first_disagreement_payoffs hOSP he₁_plan he₂_plan hi).1 a₁ a₂ ha₁ ha₂
    (ha₁_team ▸ hiS) (ha₂_team ▸ hiS)
  exact hpay_ne_D i hiD hlem

/-- **Theorem 2 (Essential divisions)** (`thmEssentialDivisionsSpec`, `main.tex` §5): for any
technology `v` and any OSP procedure `M`, the full team has at most one essential division in
`Γ(M)`; if `M` is reliable, every team has at most one essential division in `Γ(M)`. -/
theorem thm_essential_divisions :
    ∀ (V : Type) [Finite V] (v : Set V → ℝ) (M : Procedure.{0, 0} V v),
      IsOSPProcedure M →
        (∀ c₁ c₂ : Contract v,
          IsEssential M.menu c₁ → IsEssential M.menu c₂ →
          c₁.team = univ → c₂.team = univ → c₁ = c₂) ∧
        (IsReliable M → ∀ (S : Set V) (c₁ c₂ : Contract v),
          IsEssential M.menu c₁ → IsEssential M.menu c₂ →
          c₁.team = S → c₂.team = S → c₁ = c₂) :=
  fun _ _ _ _ hOSP ↦
    ⟨fun _ _ hc₁ hc₂ h₁ h₂ ↦ essential_divisions_unique hOSP hc₁ hc₂ h₁ h₂ (Or.inl rfl),
     fun hRel _ _ _ hc₁ hc₂ h₁ h₂ ↦ essential_divisions_unique hOSP hc₁ hc₂ h₁ h₂ (Or.inr hRel)⟩

end Deterrence
