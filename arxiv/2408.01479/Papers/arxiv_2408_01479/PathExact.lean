module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong Huang, Yusuke Kobayashi, Yaping Mao,
   Bo Ning, Xiumin Wang, "On the two problems in Ramsey achievement games", arXiv:2408.01479,
   https://arxiv.org/abs/2408.01479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2408_01479.PathSmall
public import Papers.arxiv_2408_01479.TreeBounds

/-!
# Exact Path Achievement Numbers and Harary's Lower Conjecture

Formalization of Section 2.2 (`Paths`: Theorem `\label{thm:pn-1}`, Property `\label{p1}`,
Corollary `\label{cor-path}`, and Corollary `\label{cor3}`) from Huang–Kobayashi–Mao–Ning–Wang,
"On the two problems in Ramsey achievement games" (`arXiv:2408.01479`).

## Main declarations

- `Papers.arxiv_2408_01479.not_mem_graphAchievementFamily_pathGraph_of_card_lt`
- `Papers.arxiv_2408_01479.IsPathPrefixState`, `Papers.arxiv_2408_01479.isPathPrefixState_def`,
  `Papers.arxiv_2408_01479.isPathPrefixState_one`, `Papers.arxiv_2408_01479.path_prefix_step`,
  `Papers.arxiv_2408_01479.path_prefix_reachable`
- `Papers.arxiv_2408_01479.IsPathEndgameWinningSet`,
  `Papers.arxiv_2408_01479.isPathEndgameWinningSet_def`,
  `Papers.arxiv_2408_01479.copy_pathGraph_of_endgame_set`,
  `Papers.arxiv_2408_01479.path_k5_endgame_wins`
- `Papers.arxiv_2408_01479.path_strongGraphWins_of_ge_five`,
  `Papers.arxiv_2408_01479.achievementNum_pathGraph_of_ge_five`,
  `Papers.arxiv_2408_01479.path_achievementNum_exact`
- `Papers.arxiv_2408_01479.hararyTreeMinConjecture_proved`,
  `Papers.arxiv_2408_01479.hararyTreeMinConjecture_forall_type`
- `Papers.arxiv_2408_01479.path_equal_achievement`,
  `Papers.arxiv_2408_01479.path_equal_achievement_of_ge_three`

## Source correspondence & errata

- `main.tex` (`arXiv:2408.01479`, lines 486–613).
- None in theorem statements; in the last subcase of the `K_5` endgame (`f_{n-4} = t_3 t_4`,
  `f_{n-3} = t_1 t_3`), the source lists `t_1 t_3` among candidate edges `e_{n-1}` even though it is
  already red; the remaining candidate edges suffice.
-/

public section

namespace Papers.arxiv_2408_01479

open Combinatorics SimpleGraph

/-! ### 1. Preliminary Path Edge-Count Safety and Board Helpers -/

/-- Any edge set on `Fin N` with strictly fewer than `m - 1` edges cannot contain a copy of the
path `SimpleGraph.pathGraph m`. -/
theorem not_mem_graphAchievementFamily_pathGraph_of_card_lt {N m : ℕ}
    {C : Finset (Sym2 (Fin N))} (hCard : C.card < m - 1) :
    C ∉ graphAchievementFamily N (SimpleGraph.pathGraph m) := by
  intro hC; obtain ⟨f, hadj⟩ := exists_embedding_of_mem_graphAchievementFamily_pathGraph hC
  let eMap : Fin (m - 1) ↪ Sym2 (Fin N) :=
    ⟨fun i ↦ s(f ⟨i.1, by omega⟩, f ⟨i.1 + 1, by omega⟩), fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (Fin.mk.inj (f.injective h1))
      · have := Fin.mk.inj (f.injective h1); have := Fin.mk.inj (f.injective h2); omega⟩
  have hLe : ((Finset.univ : Finset (Fin (m - 1))).map eMap).card ≤ C.card :=
    Finset.card_le_card fun e he ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he; exact hadj i.1 (by omega)
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hLe; omega

private lemma sdiff_completeEdgeBoard_nonempty_of_card {n : ℕ} (hn : 6 ≤ n)
    {A C : Finset (Sym2 (Fin n))} (hSum : A.card + C.card ≤ 2 * n - 3) :
    (completeEdgeBoard n \ (A ∪ C)).Nonempty := by
  rw [← Finset.card_pos]
  have := Nat.mul_le_mul_right (n - 1) hn; have := Nat.div_add_mod (n * (n - 1)) 2
  have := Nat.mod_lt (n * (n - 1)) (by omega : 0 < 2)
  have := (card_completeEdgeBoard n).trans (Nat.choose_two_right n)
  have := Finset.card_union_le A C
  have := Finset.card_sdiff_add_card_inter (completeEdgeBoard n) (A ∪ C)
  have := Finset.card_le_card (Finset.inter_subset_right : completeEdgeBoard n ∩ (A ∪ C) ⊆ A ∪ C)
  omega

private lemma biasedStrongWins_now_singleton {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (e : X)
    (he : e ∈ B \ (A ∪ C)) (hWin : insert e A ∈ ℱ) : BiasedStrongWins 1 1 B ℱ A C :=
  BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e, he⟩)])
    (Finset.singleton_nonempty e) (by simpa [Finset.union_singleton] using hWin)

private lemma biasedStrongWins_step_singleton {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (e : X)
    (he : e ∈ B \ (A ∪ C)) (hne : (B \ (insert e A ∪ C)).Nonempty)
    (hSafe : ∀ f ∈ B \ (insert e A ∪ C), insert f C ∉ ℱ)
    (hNext : ∀ f ∈ B \ (insert e A ∪ C), BiasedStrongWins 1 1 B ℱ (insert e A) (insert f C)) :
    BiasedStrongWins 1 1 B ℱ A C := by
  have hne' : (B \ ((A ∪ {e}) ∪ C)).Nonempty := by simpa [Finset.union_singleton] using hne
  refine BiasedStrongWins.step (Finset.singleton_subset_iff.mpr he)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e, he⟩)])
    (Finset.singleton_nonempty e) hne' ?_ ?_ <;>
  · intro Q hQSub hQCard
    obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp
      (by rw [hQCard, min_eq_left (Finset.card_pos.mpr hne')])
    have hf : f ∈ B \ (insert e A ∪ C) := by
      simpa [Finset.union_singleton] using Finset.singleton_subset_iff.mp hQSub
    simpa [Finset.union_singleton] using (by first | exact hSafe f hf | exact hNext f hf)

private lemma sym2_pair_ne_right {α : Type*} {a b c : α} (hbc : b ≠ c) : s(a, b) ≠ s(a, c) :=
  fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨rfl, rfl⟩; exacts [hbc h2, hbc rfl]

private lemma sym2_map_injective {α β : Type*} {ι : α → β} (hι : Function.Injective ι) :
    Function.Injective (Sym2.map ι) := fun e₁ e₂ hEq ↦ by
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  rcases Sym2.eq_iff.mp (hEq : s(ι a, ι b) = s(ι c, ι d)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [by rw [hι h1, hι h2], by rw [hι h1, hι h2, Sym2.eq_swap]]

private lemma exists_mem_not_mem_filter {α : Type*} {H : Finset α} (P : α → Prop)
    [DecidablePred P] (hLt : (H.filter P).card < H.card) : ∃ w ∈ H, ¬ P w := by
  by_contra hAll; push Not at hAll
  rw [Finset.filter_true_of_mem hAll] at hLt; exact lt_irrefl _ hLt

private def consEmb {m : ℕ} {α : Type*} (w : α) (emb : Fin m ↪ α) (hw : ∀ k, emb k ≠ w) :
    Fin (m + 1) ↪ α :=
  ⟨Fin.cons w ⇑emb, fun i j hij ↦ by
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at hij
    exacts [rfl, absurd hij.symm (hw _), absurd hij (hw _),
      congrArg Fin.succ (emb.injective hij)]⟩
private lemma consEmb_zero {m : ℕ} {α : Type*} (w : α) (emb : Fin m ↪ α) (hw : ∀ k, emb k ≠ w) :
    consEmb w emb hw 0 = w := Fin.cons_zero (α := fun _ ↦ α) w ⇑emb
private lemma consEmb_succ {m : ℕ} {α : Type*} (w : α) (emb : Fin m ↪ α) (hw : ∀ k, emb k ≠ w)
    (k : Fin m) : consEmb w emb hw k.succ = emb k := Fin.cons_succ (α := fun _ ↦ α) w ⇑emb k
private lemma sdiff_map_consEmb {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : α)
    (emb : Fin m ↪ α) (hw : ∀ k, emb k ≠ w) : Finset.univ \ Finset.univ.map (consEmb w emb hw) =
      (Finset.univ \ Finset.univ.map emb).erase w := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, Finset.mem_erase,
    not_exists, Fin.forall_fin_succ, consEmb_zero, consEmb_succ]; tauto

private def snocEmb {m : ℕ} {α : Type*} (emb : Fin m ↪ α) (w : α) (hw : ∀ k, emb k ≠ w) :
    Fin (m + 1) ↪ α :=
  ⟨Fin.snoc ⇑emb w, fun i j hij ↦ by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
    exacts [rfl, absurd hij.symm (hw _), absurd hij (hw _),
      congrArg Fin.castSucc (emb.injective hij)]⟩
private lemma snocEmb_last {m : ℕ} {α : Type*} (emb : Fin m ↪ α) (w : α) (hw : ∀ k, emb k ≠ w) :
    snocEmb emb w hw (Fin.last m) = w := Fin.snoc_last (α := fun _ ↦ α) w ⇑emb
private lemma snocEmb_castSucc {m : ℕ} {α : Type*} (emb : Fin m ↪ α) (w : α)
    (hw : ∀ k, emb k ≠ w) (k : Fin m) : snocEmb emb w hw k.castSucc = emb k :=
  Fin.snoc_castSucc (α := fun _ ↦ α) w ⇑emb k
private lemma sdiff_map_snocEmb {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (emb : Fin m ↪ α)
    (w : α) (hw : ∀ k, emb k ≠ w) : Finset.univ \ Finset.univ.map (snocEmb emb w hw) =
      (Finset.univ \ Finset.univ.map emb).erase w := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, true_and, Finset.mem_erase,
    not_exists, Fin.forall_fin_succ', snocEmb_castSucc, snocEmb_last]; tauto

/-! ### 2. Property `\label{p1}`: Inductive Path-Prefix Invariant -/

/-- **Property state invariant**: `A` and `C` are disjoint edge sets on `Fin n`
of sizes `p` and `p - 1` containing a blue `P_{p+1}` with endpoints `u, v`, all blue edges
disjoint from the remaining vertex set `H`, `d_p^1 = 0` inside `H`, `b_p^1 = 0` from `v` to `H`,
and `a_p^1 ≤ 1` from `u` to `H`. -/
def IsPathPrefixState (n p : ℕ) (A C : Finset (Sym2 (Fin n))) : Prop :=
  A ⊆ completeEdgeBoard n ∧ C ⊆ completeEdgeBoard n ∧ Disjoint A C ∧ A.card = p ∧
  C.card = p - 1 ∧ ∃ emb : Fin (p + 1) ↪ Fin n,
    let H := Finset.univ \ Finset.univ.map emb
    (∀ i : ℕ, (hi : i + 1 < p + 1) → s(emb ⟨i, by omega⟩, emb ⟨i + 1, hi⟩) ∈ A) ∧
    (∀ e ∈ A, ∀ w ∈ H, w ∉ e) ∧ (∀ x ∈ H, ∀ y ∈ H, s(x, y) ∉ C) ∧
    (∀ w ∈ H, s(emb ⟨p, Nat.lt_succ_self p⟩, w) ∉ C) ∧ (H.filter fun w ↦ s(emb 0, w) ∈ C).card ≤ 1

/-- Definitional expansion of `IsPathPrefixState`. -/
lemma isPathPrefixState_def (n p : ℕ) (A C : Finset (Sym2 (Fin n))) :
    IsPathPrefixState n p A C =
      (A ⊆ completeEdgeBoard n ∧ C ⊆ completeEdgeBoard n ∧ Disjoint A C ∧ A.card = p ∧
      C.card = p - 1 ∧ ∃ emb : Fin (p + 1) ↪ Fin n,
        let VP : Finset (Fin n) := Finset.univ.map emb
        let H : Finset (Fin n) := Finset.univ \ VP
        let u : Fin n := emb 0; let v : Fin n := emb ⟨p, Nat.lt_succ_self p⟩
        (∀ i : ℕ, (hi : i + 1 < p + 1) → s(emb ⟨i, by omega⟩, emb ⟨i + 1, hi⟩) ∈ A) ∧
        (∀ e ∈ A, ∀ w ∈ H, w ∉ e) ∧ (∀ x ∈ H, ∀ y ∈ H, s(x, y) ∉ C) ∧
        (∀ w ∈ H, s(v, w) ∉ C) ∧ (H.filter fun w ↦ s(u, w) ∈ C).card ≤ 1) := by
  rw [IsPathPrefixState]

private def PathPrefixCore (n p : ℕ) (A C : Finset (Sym2 (Fin n)))
    (emb : Fin (p + 1) ↪ Fin n) : Prop :=
  A ⊆ completeEdgeBoard n ∧ C ⊆ completeEdgeBoard n ∧ Disjoint A C ∧ A.card = p ∧
  C.card = p - 1 ∧ (∀ i : ℕ, (hi : i + 1 < p + 1) → s(emb ⟨i, by omega⟩, emb ⟨i + 1, hi⟩) ∈ A) ∧
  (∀ e ∈ A, ∀ w ∈ Finset.univ \ Finset.univ.map emb, w ∉ e) ∧
  (∀ x ∈ Finset.univ \ Finset.univ.map emb, ∀ y ∈ Finset.univ \ Finset.univ.map emb, s(x, y) ∉ C) ∧
  (∀ w ∈ Finset.univ \ Finset.univ.map emb, s(emb ⟨p, Nat.lt_succ_self p⟩, w) ∉ C) ∧
  ((Finset.univ \ Finset.univ.map emb).filter fun w ↦ s(emb 0, w) ∈ C).card ≤ 1

/-- Base case `p = 1` of `IsPathPrefixState` after Alice's opening move `s(0, 1)`. -/
theorem isPathPrefixState_one {n : ℕ} (hn : 2 ≤ n) :
    IsPathPrefixState n 1 {s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩)} ∅ := by
  classical
  refine ⟨Finset.singleton_subset_iff.mpr (s_mem_completeEdgeBoard_iff.mpr fun h ↦ by
      simp [Fin.ext_iff] at h), Finset.empty_subset _, Finset.disjoint_empty_right _,
    Finset.card_singleton _, Finset.card_empty, Fin.castLEEmb hn,
    fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact Finset.mem_singleton.mpr rfl,
    fun e he w hw hwM ↦ ?_, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp, by simp⟩
  rw [Finset.mem_singleton] at he; subst he
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Fin.coe_castLEEmb,
    true_and, not_exists] at hw
  exact (Sym2.mem_iff.mp hwM).elim (fun h ↦ hw ⟨0, by omega⟩ (Fin.ext (congrArg Fin.val h.symm)))
    fun h ↦ hw ⟨1, by omega⟩ (Fin.ext (congrArg Fin.val h.symm))

private lemma step_prefix_pack {n p : ℕ} (hp : 1 ≤ p) {A C : Finset (Sym2 (Fin n))}
    {f : Sym2 (Fin n)} {emb : Fin (p + 1) ↪ Fin n} (hCore : PathPrefixCore n p A C emb)
    (hf : f ∈ completeEdgeBoard n \ (A ∪ C)) {endpt w : Fin n}
    (hendVP : endpt ∈ Finset.univ.map emb) (hwH : w ∈ Finset.univ \ Finset.univ.map emb)
    (heC : s(endpt, w) ∉ insert f C) (emb' : Fin (p + 2) ↪ Fin n)
    (hHEq : Finset.univ \ Finset.univ.map emb' = (Finset.univ \ Finset.univ.map emb).erase w)
    (hConsec' : ∀ i : ℕ, (hi : i + 1 < p + 2) →
      s(emb' ⟨i, by omega⟩, emb' ⟨i + 1, hi⟩) ∈ insert s(endpt, w) A)
    (hNoRedH' : ∀ x ∈ (Finset.univ \ Finset.univ.map emb).erase w,
      ∀ y ∈ (Finset.univ \ Finset.univ.map emb).erase w, s(x, y) ∉ insert f C)
    (hNoRedV' : ∀ z ∈ (Finset.univ \ Finset.univ.map emb).erase w,
      s(emb' ⟨p + 1, Nat.lt_succ_self (p + 1)⟩, z) ∉ insert f C)
    (hRedU' : (((Finset.univ \ Finset.univ.map emb).erase w).filter fun z ↦
      s(emb' 0, z) ∈ insert f C).card ≤ 1) :
    ∃ e ∈ completeEdgeBoard n \ (A ∪ insert f C),
      IsPathPrefixState n (p + 1) (insert e A) (insert f C) := by
  have heB : s(endpt, w) ∈ completeEdgeBoard n :=
    s_mem_completeEdgeBoard_iff.mpr fun h ↦ (Finset.mem_sdiff.mp hwH).2 (h ▸ hendVP)
  have heA : s(endpt, w) ∉ A := fun h ↦ hCore.2.2.2.2.2.2.1 _ h w hwH (Sym2.mem_mk_right _ _)
  have hfAC : f ∉ A ∪ C := (Finset.mem_sdiff.mp hf).2
  refine ⟨s(endpt, w), Finset.mem_sdiff.mpr ⟨heB, fun h ↦ (Finset.mem_union.mp h).elim heA heC⟩,
    Finset.insert_subset_iff.mpr ⟨heB, hCore.1⟩,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hf).1, hCore.2.1⟩,
    Finset.disjoint_insert_left.mpr ⟨heC, Finset.disjoint_insert_right.mpr
      ⟨fun h ↦ hfAC (Finset.mem_union_left C h), hCore.2.2.1⟩⟩,
    by rw [Finset.card_insert_of_notMem heA, hCore.2.2.2.1],
    by rw [Finset.card_insert_of_notMem (fun h ↦ hfAC (Finset.mem_union_right A h)),
      hCore.2.2.2.2.1]; omega,
    emb', hConsec', fun e he z hz hwM ↦ ?_, hHEq ▸ hNoRedH', hHEq ▸ hNoRedV', hHEq ▸ hRedU'⟩
  rw [hHEq] at hz; have hzH := Finset.erase_subset w _ hz
  rcases Finset.mem_insert.mp he with rfl | heA'
  · exact (Sym2.mem_iff.mp hwM).elim (fun h ↦ (Finset.mem_sdiff.mp hzH).2 (h ▸ hendVP))
      (Finset.mem_erase.mp hz).1
  · exact hCore.2.2.2.2.2.2.1 e heA' z hzH hwM

/-- **Property**: for `1 ≤ p` and `p + 1 ≤ n - 4`, every `IsPathPrefixState` at
`p` can be extended by one round against any Bob move `f` to an `IsPathPrefixState` at `p + 1`.
-/
theorem path_prefix_step {n p : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n - 4)
    {A C : Finset (Sym2 (Fin n))} (hSt : IsPathPrefixState n p A C)
    {f : Sym2 (Fin n)} (hf : f ∈ completeEdgeBoard n \ (A ∪ C)) :
    ∃ e ∈ completeEdgeBoard n \ (A ∪ insert f C),
      IsPathPrefixState n (p + 1) (insert e A) (insert f C) := by
  classical
  rcases hSt with ⟨hAB, hCB, hDisj, hACard, hCCard, emb, hConsec, hBlueH, hNoRedH, hNoRedV, hRedU⟩
  let hCore : PathPrefixCore n p A C emb :=
    ⟨hAB, hCB, hDisj, hACard, hCCard, hConsec, hBlueH, hNoRedH, hNoRedV, hRedU⟩
  let H := Finset.univ \ Finset.univ.map emb; let u := emb 0; let v := emb ⟨p, Nat.lt_succ_self p⟩
  change (H.filter fun w ↦ s(u, w) ∈ C).card ≤ 1 at hRedU
  have hHCard : H.card = n - (p + 1) := by simp [H, Finset.card_sdiff_of_subset]
  have huv : u ≠ v := fun h ↦ by have : (0 : ℕ) = p := congrArg Fin.val (emb.injective h); omega
  have hwVP_of : ∀ {w}, w ∈ H → ∀ k, emb k ≠ w := fun hw k hk ↦
    (Finset.mem_sdiff.mp hw).2 (hk ▸ Finset.mem_map_of_mem emb (Finset.mem_univ k))
  have huNotH : u ∉ H := fun h ↦ hwVP_of h 0 rfl
  by_cases hApp : u ∉ f ∧ v ∈ f
  · obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hApp.2
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp
      (by have := Finset.pred_card_le_card_erase (a := y) (s := H); omega : 0 < (H.erase y).card)
    have hwH := Finset.erase_subset y H hwE
    have hvVP : v ∈ Finset.univ.map emb := Finset.mem_map_of_mem emb (Finset.mem_univ _)
    have hFreeH : ∀ x ∈ H, ∀ y ∈ H, s(x, y) ∉ insert f C := fun x hx y hy hM ↦
      (Finset.mem_insert.mp hM).elim (fun hE ↦
        (Sym2.mem_iff.mp (hE ▸ hApp.2 : v ∈ s(x, y))).elim (hwVP_of hx _) (hwVP_of hy _))
        (hNoRedH x hx y hy)
    let emb' := snocEmb emb w (hwVP_of hwH)
    refine step_prefix_pack hp hCore hf hvVP hwH (fun h ↦ (Finset.mem_insert.mp h).elim
        (hy ▸ sym2_pair_ne_right (Finset.mem_erase.mp hwE).1) (hNoRedV w hwH))
      emb' (sdiff_map_snocEmb emb w _) (fun i hi ↦ ?_)
      (fun x hx y hy ↦ hFreeH x (Finset.erase_subset w H hx) y (Finset.erase_subset w H hy))
      (fun z hz ↦ (snocEmb_last emb w (hwVP_of hwH)).symm ▸
        hFreeH w hwH z (Finset.erase_subset w H hz)) ?_
    · by_cases hiLt : i < p
      · change s(emb' (Fin.castSucc ⟨i, by omega⟩), emb' (Fin.castSucc ⟨i + 1, by omega⟩)) ∈ _
        rw [snocEmb_castSucc, snocEmb_castSucc]
        exact Finset.mem_insert_of_mem (hConsec i (by omega))
      · rw [show (⟨i, by omega⟩ : Fin (p + 2)) = Fin.castSucc ⟨p, Nat.lt_succ_self p⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨i + 1, hi⟩ : Fin (p + 2)) = Fin.last (p + 1) from Fin.ext (by dsimp; omega),
          snocEmb_castSucc, snocEmb_last]; exact Finset.mem_insert_self _ _
    · rw [show emb' 0 = u from snocEmb_castSucc emb w _ 0]
      exact (Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.erase_subset w H
        (Finset.mem_filter.mp hz).1, (Finset.mem_insert.mp (Finset.mem_filter.mp hz).2).elim
          (fun h ↦ absurd (h ▸ Sym2.mem_mk_left u z) hApp.1) id⟩).trans hRedU
  · obtain ⟨w, hwH, hwC, hDNext⟩ : ∃ w ∈ H, s(u, w) ∉ insert f C ∧
        ∀ x ∈ H.erase w, ∀ y ∈ H.erase w, s(x, y) ≠ f := by
      by_cases huF : u ∈ f
      · have hF1 : (H.filter fun w ↦ s(u, w) = f).card ≤ 1 :=
          Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦ (Sym2.eq_iff.mp ((Finset.mem_filter.mp h₁).2.trans
            (Finset.mem_filter.mp h₂).2.symm)).elim (fun ⟨_, h⟩ ↦ h)
            (fun ⟨h, _⟩ ↦ absurd h fun h' ↦ huNotH (h' ▸ (Finset.mem_filter.mp h₂).1))
        have hSub : H.filter (fun w ↦ s(u, w) ∈ insert f C) ⊆
            H.filter (fun w ↦ s(u, w) = f) ∪ H.filter (fun w ↦ s(u, w) ∈ C) := fun w hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert] at hw ⊢; tauto
        have := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
        obtain ⟨w, hwH, hwNF⟩ := exists_mem_not_mem_filter _
          (by omega : (H.filter fun w ↦ s(u, w) ∈ insert f C).card < H.card)
        exact ⟨w, hwH, hwNF, fun x hx y hy hEq ↦ (Sym2.mem_iff.mp (hEq ▸ huF : u ∈ s(x, y))).elim
          (hwVP_of (Finset.erase_subset w H hx) 0) (hwVP_of (Finset.erase_subset w H hy) 0)⟩
      · induction f using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := s_mem_completeEdgeBoard_iff.mp (Finset.mem_sdiff.mp hf).1
        obtain ⟨w, hwH, hwNC, hD⟩ : ∃ w ∈ H, s(u, w) ∉ C ∧
            ∀ a ∈ H.erase w, ∀ b ∈ H.erase w, s(a, b) ≠ s(x, y) := by
          by_cases hBothH : x ∈ H ∧ y ∈ H
          · obtain ⟨w, hwH, hwXY, hwNC⟩ : ∃ w ∈ H, (w = x ∨ w = y) ∧ s(u, w) ∉ C := by
              by_cases hxC : s(u, x) ∈ C
              · refine ⟨y, hBothH.2, Or.inr rfl, fun hyC ↦ ?_⟩
                have hSub : ({x, y} : Finset (Fin n)) ⊆ H.filter fun w ↦ s(u, w) ∈ C := by
                  simp [Finset.insert_subset_iff, hBothH, hxC, hyC]
                have := (Finset.card_pair hxy).symm ▸ Finset.card_le_card hSub; omega
              · exact ⟨x, hBothH.1, Or.inl rfl, hxC⟩
            exact ⟨w, hwH, hwNC, fun a ha b hb hEq ↦ (Sym2.mem_iff.mp (hEq ▸ hwXY.elim
              (fun h ↦ h ▸ Sym2.mem_mk_left x y) (fun h ↦ h ▸ Sym2.mem_mk_right x y) :
              w ∈ s(a, b))).elim (fun h ↦ (Finset.mem_erase.mp ha).1 h.symm)
              (fun h ↦ (Finset.mem_erase.mp hb).1 h.symm)⟩
          · obtain ⟨w, hwH, hwNC⟩ := exists_mem_not_mem_filter _
              (by omega : (H.filter fun w ↦ s(u, w) ∈ C).card < H.card)
            exact ⟨w, hwH, hwNC, fun a ha b hb hEq ↦ (Sym2.eq_iff.mp hEq).elim
              (fun ⟨h1, h2⟩ ↦ hBothH ⟨h1 ▸ Finset.erase_subset w H ha,
                h2 ▸ Finset.erase_subset w H hb⟩)
              (fun ⟨h1, h2⟩ ↦ hBothH ⟨h2 ▸ Finset.erase_subset w H hb,
                h1 ▸ Finset.erase_subset w H ha⟩)⟩
        exact ⟨w, hwH, fun hM ↦ (Finset.mem_insert.mp hM).elim
          (fun hEq ↦ huF (hEq ▸ Sym2.mem_mk_left u w)) hwNC, hD⟩
    let emb' := consEmb w emb (hwVP_of hwH)
    refine step_prefix_pack hp hCore hf (Finset.mem_map_of_mem emb (Finset.mem_univ 0)) hwH hwC
      emb' (sdiff_map_consEmb w emb _) (fun i hi ↦ ?_)
      (fun x hx y hy hM ↦ (Finset.mem_insert.mp hM).elim (hDNext x hx y hy)
        (hNoRedH x (Finset.erase_subset w H hx) y (Finset.erase_subset w H hy)))
      (fun z hz hM ↦ ?_) ?_
    · rcases i with _ | i
      · change s(emb' 0, emb' (Fin.succ 0)) ∈ _; rw [consEmb_zero, consEmb_succ, Sym2.eq_swap]
        exact Finset.mem_insert_self _ _
      · change s(emb' (Fin.succ ⟨i, by omega⟩), emb' (Fin.succ ⟨i + 1, by omega⟩)) ∈ _
        rw [consEmb_succ, consEmb_succ]; exact Finset.mem_insert_of_mem (hConsec i (by omega))
    · change s(emb' (Fin.succ ⟨p, Nat.lt_succ_self p⟩), z) ∈ _ at hM; rw [consEmb_succ] at hM
      refine (Finset.mem_insert.mp hM).elim (fun hEq ↦ ?_) (hNoRedV z (Finset.erase_subset w H hz))
      have huF : u ∈ f := by by_contra huNF; exact hApp ⟨huNF, hEq ▸ Sym2.mem_mk_left v z⟩
      exact (Sym2.mem_iff.mp (hEq ▸ huF : u ∈ s(v, z))).elim
        huv (fun h ↦ huNotH (h ▸ Finset.erase_subset w H hz))
    · rw [show emb' 0 = w from consEmb_zero w emb _]
      refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have hEqOf : ∀ z ∈ (H.erase w).filter fun z ↦ s(w, z) ∈ insert f C, s(w, z) = f :=
        fun z hz ↦ (Finset.mem_insert.mp (Finset.mem_filter.mp hz).2).elim id fun h ↦
          absurd h (hNoRedH w hwH z (Finset.erase_subset w H (Finset.mem_filter.mp hz).1))
      rcases Sym2.eq_iff.mp ((hEqOf z₁ hz₁).trans (hEqOf z₂ hz₂).symm) with ⟨_, h⟩ | ⟨h, _⟩
      exacts [h, absurd h.symm (Finset.mem_erase.mp (Finset.mem_filter.mp hz₂).1).1]

/-- **Reachability of `P_{n-3}` from `(∅, ∅)`**: iterating `path_prefix_step` from `p = 1` to
`p = n - 4` yields a strong winning strategy on `K_n` (`n ≥ 6`) from any endgame solver at
`p = n - 4`. -/
theorem path_prefix_reachable (n : ℕ) (hn : 6 ≤ n)
    (hEnd : ∀ A C : Finset (Sym2 (Fin n)), IsPathPrefixState n (n - 4) A C →
      ∀ f ∈ completeEdgeBoard n \ (A ∪ C),
        BiasedStrongWins 1 1 (completeEdgeBoard n)
          (graphAchievementFamily n (SimpleGraph.pathGraph n)) A (insert f C)) :
    BiasedStrongWins 1 1 (completeEdgeBoard n)
      (graphAchievementFamily n (SimpleGraph.pathGraph n)) ∅ ∅ := by
  have hDown : ∀ k p : ℕ, 1 ≤ p → p + k = n - 4 →
      ∀ A C : Finset (Sym2 (Fin n)), IsPathPrefixState n p A C →
        ∀ f ∈ completeEdgeBoard n \ (A ∪ C), BiasedStrongWins 1 1 (completeEdgeBoard n)
          (graphAchievementFamily n (SimpleGraph.pathGraph n)) A (insert f C) := by
    intro k; induction k with
    | zero =>
      intro p _ _ A C hSt f hf; obtain rfl : p = n - 4 := (by omega); exact hEnd A C hSt f hf
    | succ k ih =>
      intro p hp hpk A C hSt f hf
      obtain ⟨e, he, hSt'⟩ := path_prefix_step hp (by omega) hSt hf
      have hACard' := hSt'.2.2.2.1; have hCCard' := hSt'.2.2.2.2.1
      refine biasedStrongWins_step_singleton e he
        (sdiff_completeEdgeBoard_nonempty_of_card hn (by omega))
        (fun f' _ ↦ not_mem_graphAchievementFamily_pathGraph_of_card_lt
          (by have := Finset.card_insert_le f' (insert f C); omega))
        fun f' hf' ↦ ih (p + 1) (by omega) (by omega) (insert e A) (insert f C) hSt' f' hf'
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  refine biasedStrongWins_step_singleton e₀ (Finset.mem_sdiff.mpr
      ⟨s_mem_completeEdgeBoard_iff.mpr fun h ↦ by simp [Fin.ext_iff] at h, by simp⟩)
    (sdiff_completeEdgeBoard_nonempty_of_card hn (by simp; omega))
    (fun _ _ ↦ not_mem_graphAchievementFamily_pathGraph_of_card_lt (by simp; omega)) fun f₁ hf₁ ↦ ?_
  rw [show insert e₀ (∅ : Finset (Sym2 (Fin n))) = {e₀} from rfl] at hf₁ ⊢
  exact hDown (n - 5) 1 (le_refl 1) (by omega) {e₀} ∅ (isPathPrefixState_one (by omega)) f₁ hf₁

/-! ### 3. `K_5` 5-Case Endgame -/

/-- Predicate on `S : Finset (Sym2 (Fin 5))` characterizing the 3-edge configurations on `K_5`
that complete an `(n - 3)`-vertex path with endpoints `0, 1` to a Hamiltonian path `P_n`. -/
def IsPathEndgameWinningSet (S : Finset (Sym2 (Fin 5))) : Prop :=
  ∃ x y a b c : Fin 5, ([x, y, a, b, c] : List (Fin 5)).Nodup ∧
    (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧
    ((s(y, a) ∈ S ∧ s(a, b) ∈ S ∧ s(b, c) ∈ S) ∨ (s(x, a) ∈ S ∧ s(y, b) ∈ S ∧ s(b, c) ∈ S))

/-- Definitional expansion of `IsPathEndgameWinningSet`. -/
lemma isPathEndgameWinningSet_def (S : Finset (Sym2 (Fin 5))) :
    IsPathEndgameWinningSet S =
      (∃ x y a b c : Fin 5, ([x, y, a, b, c] : List (Fin 5)).Nodup ∧
        (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧
        ((s(y, a) ∈ S ∧ s(a, b) ∈ S ∧ s(b, c) ∈ S) ∨
          (s(x, a) ∈ S ∧ s(y, b) ∈ S ∧ s(b, c) ∈ S))) := by rw [IsPathEndgameWinningSet]

private lemma copy_pathGraph_append {n : ℕ} {G : Finset (Sym2 (Fin n))} (base post : List (Fin n))
    (hLen : base.length + post.length = n) (hNd : (base ++ post).Nodup)
    (hBase : ∀ i : ℕ, (hi : i + 1 < base.length) → s(base[i]'(by omega), base[i + 1]'hi) ∈ G)
    (hJoin : ∀ (i : ℕ) (hi : i < base.length) (hp : 0 < post.length), i + 1 = base.length →
      s(base[i]'hi, post[0]'hp) ∈ G)
    (hPost : ∀ i : ℕ, (hi : i + 1 < post.length) → s(post[i]'(by omega), post[i + 1]'hi) ∈ G) :
    G ∈ graphAchievementFamily n (SimpleGraph.pathGraph n) := by
  let l := base ++ post; have hL : l.length = n := by rw [List.length_append, hLen]
  refine copy_pathGraph_of_embedding
    ⟨fun i ↦ l[i.1]'(by omega), fun _ _ hij ↦ Fin.ext (hNd.getElem_inj_iff.mp hij)⟩ fun i hi ↦ ?_
  change s(l[i]'(by omega), l[i + 1]'(by omega)) ∈ G; dsimp only [l]
  by_cases h1 : i + 1 < base.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hBase i h1
  · by_cases h2 : i < base.length
    · rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      simp only [show i + 1 - base.length = 0 from by omega]; exact hJoin i h2 (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [show i + 1 - base.length = i - base.length + 1 from by omega]
      exact hPost (i - base.length) (by omega)

/-- Any `P_{n-3}` embedding `emb` into `A` paired with `ι : Fin 5 ↪ Fin n` sending `{0, 1}` to
the path endpoints and `{2, 3, 4}` outside `range emb` embeds `P_n` into
`A ∪ S.image (Sym2.map ι)` whenever `IsPathEndgameWinningSet S`. -/
theorem copy_pathGraph_of_endgame_set {n : ℕ} (hn : 6 ≤ n)
    {A : Finset (Sym2 (Fin n))} (emb : Fin (n - 3) ↪ Fin n)
    (hEdges : ∀ i : ℕ, (hi : i + 1 < n - 3) → s(emb ⟨i, by omega⟩, emb ⟨i + 1, hi⟩) ∈ A)
    (ι : Fin 5 ↪ Fin n) (h0 : ι 0 = emb ⟨0, by omega⟩) (h1 : ι 1 = emb ⟨n - 4, by omega⟩)
    (hH : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → ι j ∉ Set.range emb)
    {S : Finset (Sym2 (Fin 5))} (hWin : IsPathEndgameWinningSet S) :
    A ∪ S.image (Sym2.map ι) ∈ graphAchievementFamily n (SimpleGraph.pathGraph n) := by
  classical
  rcases hWin with ⟨x, y, a, b, c, hNd, hx, hy, hShape⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNd
  obtain ⟨⟨hxy, hxa, hxb, hxc⟩, ⟨hya, hyb, hyc⟩, ⟨hab, hac⟩, hbc, _⟩ := hNd
  have hMem : ∀ u v : Fin 5, s(u, v) ∈ S → s(ι u, ι v) ∈ A ∪ S.image (Sym2.map ι) :=
    fun u v huv ↦ Finset.mem_union_right A (Finset.mem_image.mpr ⟨s(u, v), huv, rfl⟩)
  have hGo : ∀ (emb' : Fin (n - 3) ↪ Fin n), emb' ⟨0, by omega⟩ = ι x →
      emb' ⟨n - 4, by omega⟩ = ι y →
      (∀ i : ℕ, (hi : i + 1 < n - 3) → s(emb' ⟨i, by omega⟩, emb' ⟨i + 1, hi⟩) ∈ A) →
      (∀ z : Fin 5, z ≠ x → z ≠ y → ι z ∉ Set.range emb') →
      A ∪ S.image (Sym2.map ι) ∈ graphAchievementFamily n (SimpleGraph.pathGraph n) := by
    intro emb' hStart hEnd hEd hNR
    let base : List (Fin n) := List.ofFn ⇑emb'; have hB : base.length = n - 3 := List.length_ofFn
    have hDisj3 : ∀ z ∈ base, ∀ w ∈ [ι a, ι b, ι c], z ≠ w := fun z hz w hw hzw ↦ by
      rw [List.mem_ofFn, hzw] at hz
      rcases (by simpa using hw : w = ι a ∨ w = ι b ∨ w = ι c) with rfl | rfl | rfl
      exacts [hNR a (Ne.symm hxa) (Ne.symm hya) hz, hNR b (Ne.symm hxb) (Ne.symm hyb) hz,
        hNR c (Ne.symm hxc) (Ne.symm hyc) hz]
    have hBaseEd : ∀ i (hi : i + 1 < base.length),
        s(base[i]'(by omega), base[i + 1]'hi) ∈ A ∪ S.image (Sym2.map ι) := fun i hi ↦ by
      dsimp [base]; simp only [List.getElem_ofFn]; exact Finset.mem_union_left _ (hEd i (hB ▸ hi))
    have hBaseLast : ∀ (i : ℕ) (hi : i < base.length), i + 1 = base.length →
        base[i]'hi = ι y := fun i hi hEq ↦ by
      dsimp [base]; rw [List.getElem_ofFn]
      exact (congrArg emb' (Fin.ext (by simp [hB] at hEq; dsimp; omega))).trans hEnd
    rcases hShape with ⟨hyaS, habS, hbcS⟩ | ⟨hxaS, hybS, hbcS⟩
    · refine copy_pathGraph_append base [ι a, ι b, ι c] (by simp [hB]; omega)
        (List.nodup_append.mpr ⟨List.nodup_ofFn.mpr emb'.injective,
          by simp [ι.injective.ne hab, ι.injective.ne hac, ι.injective.ne hbc], hDisj3⟩)
        hBaseEd (fun i hi _ hEq ↦ hBaseLast i hi hEq ▸ hMem y a hyaS) fun i hi ↦ by
          rcases i with _ | _ | i
          exacts [hMem a b habS, hMem b c hbcS, (by dsimp at hi; omega)]
    · refine copy_pathGraph_append (ι a :: base) [ι b, ι c] (by simp [hB]; omega)
        (List.nodup_cons.mpr ⟨fun hM ↦ (List.mem_append.mp hM).elim
            (fun h ↦ hDisj3 _ h _ (by simp) rfl)
            (fun h ↦ by simp [ι.injective.eq_iff, hab, hac] at h),
          List.nodup_append.mpr ⟨List.nodup_ofFn.mpr emb'.injective,
            by simp [ι.injective.ne hbc],
            fun z hz w hw ↦ hDisj3 z hz w (List.mem_cons_of_mem _ hw)⟩⟩)
        (fun i hi ↦ by
          rcases i with _ | i
          · dsimp [base]; rw [List.getElem_ofFn, hStart, Sym2.eq_swap]; exact hMem x a hxaS
          · exact hBaseEd i (by simp only [List.length_cons] at hi; omega))
        (fun i hi _ hEq ↦ by
          rcases i with _ | i
          · simp [hB] at hEq; omega
          · exact hBaseLast i (by simp only [List.length_cons] at hi; omega)
              (by simp only [List.length_cons] at hEq; omega) ▸ hMem y b hybS)
        fun i hi ↦ by rcases i with _ | i <;> first | exact hMem b c hbcS | (dsimp at hi; omega)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hGo emb h0.symm h1.symm hEdges fun z h0' h1' ↦ hH z h0' h1'
  · let revEmb : Fin (n - 3) ↪ Fin n := ⟨fun i ↦ emb ⟨n - 4 - i.1, by omega⟩,
      fun _ _ hij ↦ Fin.ext (by have := Fin.mk.inj (emb.injective hij); omega)⟩
    refine hGo revEmb h1.symm ((congrArg emb (Fin.ext (by dsimp; omega))).trans h0.symm)
      (fun i hi ↦ ?_) fun z h1' h0' ⟨k, hk⟩ ↦ hH z h0' h1' ⟨⟨n - 4 - k.1, by omega⟩, hk⟩
    change s(emb ⟨n - 4 - i, by omega⟩, emb ⟨n - 4 - (i + 1), by omega⟩) ∈ A
    rw [Sym2.eq_swap, show (⟨n - 4 - (i + 1), by omega⟩ : Fin (n - 3)) = ⟨n - 5 - i, by omega⟩
      from Fin.ext (by dsimp; omega), show (⟨n - 4 - i, by omega⟩ : Fin (n - 3)) =
      ⟨(n - 5 - i) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hEdges (n - 5 - i) (by omega)
  · exact absurd rfl hxy

private lemma wa {e₁ e₂ e₃ : Sym2 (Fin 5)} (x y a b c : Fin 5)
    (h : ([x, y, a, b, c] : List (Fin 5)).Nodup ∧ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧
      (s(y, a) = e₁ ∨ s(y, a) = e₂ ∨ s(y, a) = e₃) ∧ (s(a, b) = e₁ ∨ s(a, b) = e₂ ∨ s(a, b) = e₃) ∧
      (s(b, c) = e₁ ∨ s(b, c) = e₂ ∨ s(b, c) = e₃) := by decide) :
    IsPathEndgameWinningSet {e₁, e₂, e₃} :=
  ⟨x, y, a, b, c, h.1, h.2.1, h.2.2.1, Or.inl (by simp [h.2.2.2])⟩

private lemma wb {e₁ e₂ e₃ : Sym2 (Fin 5)} (x y a b c : Fin 5)
    (h : ([x, y, a, b, c] : List (Fin 5)).Nodup ∧ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧
      (s(x, a) = e₁ ∨ s(x, a) = e₂ ∨ s(x, a) = e₃) ∧ (s(y, b) = e₁ ∨ s(y, b) = e₂ ∨ s(y, b) = e₃) ∧
      (s(b, c) = e₁ ∨ s(b, c) = e₂ ∨ s(b, c) = e₃) := by decide) :
    IsPathEndgameWinningSet {e₁, e₂, e₃} :=
  ⟨x, y, a, b, c, h.1, h.2.1, h.2.2.1, Or.inr (by simp [h.2.2.2])⟩

private def k5Emb {n : ℕ} (hn : 6 ≤ n) (emb : Fin (n - 4 + 1) ↪ Fin n) (t₃ t₄ t₅ : Fin n)
    (ht5H : t₅ ∈ Finset.univ \ Finset.univ.map emb)
    (ht3E : t₃ ∈ (Finset.univ \ Finset.univ.map emb).erase t₅)
    (ht4E : t₄ ∈ (Finset.univ \ Finset.univ.map emb).erase t₅) (ht34 : t₃ ≠ t₄) : Fin 5 ↪ Fin n :=
  let H := Finset.univ \ Finset.univ.map emb
  let u := emb 0; let v := emb ⟨n - 4, Nat.lt_succ_self (n - 4)⟩
  have hD : ∀ z ∈ H, z ≠ u ∧ z ≠ v := fun z hz ↦
    ⟨fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_map_of_mem emb (Finset.mem_univ 0)),
      fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_map_of_mem emb (Finset.mem_univ _))⟩
  have huv : u ≠ v := fun h ↦ by have : (0 : ℕ) = n - 4 := congrArg Fin.val (emb.injective h); omega
  have h3 := hD t₃ (Finset.erase_subset t₅ H ht3E)
  have h4 := hD t₄ (Finset.erase_subset t₅ H ht4E); have h5 := hD t₅ ht5H
  have hNd : ([u, v, t₃, t₄, t₅] : List (Fin n)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨huv, h3.1.symm, h4.1.symm, h5.1.symm⟩, ⟨h3.2.symm, h4.2.symm, h5.2.symm⟩,
      ⟨ht34, (Finset.mem_erase.mp ht3E).1⟩, (Finset.mem_erase.mp ht4E).1⟩
  ⟨fun j ↦ ([u, v, t₃, t₄, t₅] : List (Fin n))[j.1]'j.isLt,
    fun _ _ hij ↦ Fin.ext (hNd.getElem_inj_iff.mp hij)⟩

private lemma k5_endgame_run {n : ℕ} (hn : 6 ≤ n)
    {A C : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)}
    {emb : Fin (n - 4 + 1) ↪ Fin n} (hCore : PathPrefixCore n (n - 4) A C emb)
    {t₅ : Fin n} (ht5H : t₅ ∈ Finset.univ \ Finset.univ.map emb)
    (hNoRedU : ∀ w ∈ (Finset.univ \ Finset.univ.map emb).erase t₅, s(emb 0, w) ∉ C)
    {t₃ t₄ : Fin n} (ht3E : t₃ ∈ (Finset.univ \ Finset.univ.map emb).erase t₅)
    (ht4E : t₄ ∈ (Finset.univ \ Finset.univ.map emb).erase t₅) (ht34 : t₃ ≠ t₄)
    (e₁ e₂a d₀ d₁ e₂b c₀ c₁ c₂ : Sym2 (Fin 5))
    (hDiag : ∀ e ∈ [e₁, e₂a, d₀, d₁, e₂b, c₀, c₁, c₂], ¬ e.IsDiag ∧ e ≠ s(0, 1) ∧ e ≠ s(0, 4))
    (hNoF : ∀ e ∈ [e₁, e₂a, d₀, d₁, e₂b, c₀, c₁, c₂],
      e.map (k5Emb hn emb t₃ t₄ t₅ ht5H ht3E ht4E ht34) ≠ f)
    (hNe : e₁ ≠ e₂a ∧ e₁ ≠ e₂b ∧ e₂a ≠ e₂b ∧ d₀ ≠ d₁ ∧ d₀ ≠ e₁ ∧ d₀ ≠ e₂a ∧ d₀ ≠ e₂b ∧
      d₁ ≠ e₁ ∧ d₁ ≠ e₂a ∧ d₁ ≠ e₂b ∧ c₀ ≠ c₁ ∧ c₀ ≠ c₂ ∧ c₁ ≠ c₂ ∧ c₀ ≠ e₁ ∧ c₀ ≠ e₂b ∧
      c₁ ≠ e₁ ∧ c₁ ≠ e₂b ∧ c₂ ≠ e₁ ∧ c₂ ≠ e₂b)
    (hW1 : IsPathEndgameWinningSet {e₁, e₂a, d₀}) (hW2 : IsPathEndgameWinningSet {e₁, e₂a, d₁})
    (hW3 : IsPathEndgameWinningSet {e₁, e₂b, c₀}) (hW4 : IsPathEndgameWinningSet {e₁, e₂b, c₁})
    (hW5 : IsPathEndgameWinningSet {e₁, e₂b, c₂}) :
    BiasedStrongWins 1 1 (completeEdgeBoard n)
      (graphAchievementFamily n (SimpleGraph.pathGraph n)) A (insert f C) := by
  let ι := k5Emb hn emb t₃ t₄ t₅ ht5H ht3E ht4E ht34; let M := Sym2.map ι
  let H := Finset.univ \ Finset.univ.map emb; have hMInj := sym2_map_injective ι.injective
  have hACard := hCore.2.2.2.1; have hCCard := hCore.2.2.2.2.1
  have hC'Card : (insert f C).card ≤ n - 4 := (Finset.card_insert_le f C).trans (by omega)
  let emb' : Fin (n - 3) ↪ Fin n :=
    ⟨fun i ↦ emb ⟨i.1, by omega⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj (emb.injective hij))⟩
  have hH_of : ∀ k : Fin 5, 2 ≤ k.1 → ι k ∈ H := fun k hk ↦ by
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
    exacts [Finset.erase_subset t₅ H ht3E, Finset.erase_subset t₅ H ht4E, ht5H]
  have hH : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → ι j ∉ Set.range emb' := fun j hj0 hj1 ⟨k, hk⟩ ↦
    (Finset.mem_sdiff.mp (hH_of j (by omega))).2
      (hk ▸ Finset.mem_map_of_mem emb (Finset.mem_univ _))
  let L := [e₁, e₂a, d₀, d₁, e₂b, c₀, c₁, c₂]
  have hProp : ∀ e ∈ L, M e ∈ completeEdgeBoard n ∧ M e ∉ A ∧ M e ≠ f ∧ M e ∉ C := fun e he ↦ by
    obtain ⟨hND, h01, h04⟩ := hDiag e he; have hNF := hNoF e he
    induction e using Sym2.ind with | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hND
    refine ⟨s_mem_completeEdgeBoard_iff.mpr (ι.injective.ne hND), fun hA ↦ ?_, hNF, fun hC ↦ ?_⟩
    · rcases (by decide : ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(0, 1) → 2 ≤ a.1 ∨ 2 ≤ b.1)
        a b hND h01 with ha | hb
      exacts [hCore.2.2.2.2.2.2.1 _ hA (ι a) (hH_of a ha) (Sym2.mem_mk_left _ _),
        hCore.2.2.2.2.2.2.1 _ hA (ι b) (hH_of b hb) (Sym2.mem_mk_right _ _)]
    · change s(ι a, ι b) ∈ C at hC
      rcases (by decide : ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(0, 1) → s(a, b) ≠ s(0, 4) →
          ((a = 0 ∧ (b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 2 ∨ a = 3))) ∨
            ((a = 1 ∧ 2 ≤ b.1) ∨ (b = 1 ∧ 2 ≤ a.1)) ∨ (2 ≤ a.1 ∧ 2 ≤ b.1))
          a b hND h01 h04 with (⟨rfl, hb⟩ | ⟨rfl, ha⟩) | (⟨rfl, hb⟩ | ⟨rfl, ha⟩) | ⟨ha, hb⟩
      exacts [hNoRedU _ (hb.elim (fun h ↦ h ▸ ht3E) (fun h ↦ h ▸ ht4E)) hC,
        hNoRedU _ (ha.elim (fun h ↦ h ▸ ht3E) (fun h ↦ h ▸ ht4E)) (Sym2.eq_swap ▸ hC),
        hCore.2.2.2.2.2.2.2.2.1 _ (hH_of b hb) hC,
        hCore.2.2.2.2.2.2.2.2.1 _ (hH_of a ha) (Sym2.eq_swap ▸ hC),
        hCore.2.2.2.2.2.2.2.1 _ (hH_of a ha) _ (hH_of b hb) hC]
  let ℱ := graphAchievementFamily n (SimpleGraph.pathGraph n)
  have hNE : ∀ {A' C' : Finset (Sym2 (Fin n))}, A'.card ≤ n - 2 → C'.card ≤ n - 3 →
      (completeEdgeBoard n \ (A' ∪ C')).Nonempty :=
    fun hA hC ↦ sdiff_completeEdgeBoard_nonempty_of_card hn (by omega)
  have hSafeC : ∀ {C' : Finset (Sym2 (Fin n))} {g}, C'.card ≤ n - 3 → insert g C' ∉ ℱ :=
    fun {C' g} hC ↦ not_mem_graphAchievementFamily_pathGraph_of_card_lt
      (by have := Finset.card_insert_le g C'; omega)
  have hNow : ∀ {e₂ z : Sym2 (Fin 5)} {f₁ f₂ : Sym2 (Fin n)}, z ∈ L → z ≠ e₂ → z ≠ e₁ →
      M z ≠ f₁ → M z ≠ f₂ → IsPathEndgameWinningSet {e₁, e₂, z} → BiasedStrongWins 1 1
        (completeEdgeBoard n) ℱ (insert (M e₂) (insert (M e₁) A))
        (insert f₂ (insert f₁ (insert f C))) := fun {e₂ z f₁ f₂} hz hze2 hze1 hzf1 hzf2 hWin ↦
    let ⟨hzB, hzA, hzf, hzC⟩ := hProp z hz
    biasedStrongWins_now_singleton (M z) (Finset.mem_sdiff.mpr ⟨hzB, by
      simp only [Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨⟨hMInj.ne hze2, hMInj.ne hze1, hzA⟩, hzf2, hzf1, hzf, hzC⟩⟩) (by
      rw [show insert (M z) (insert (M e₂) (insert (M e₁) A)) =
          A ∪ ({e₁, e₂, z} : Finset (Sym2 (Fin 5))).image M by ext; simp [Finset.mem_insert]; tauto]
      exact copy_pathGraph_of_endgame_set hn emb' (fun i hi ↦ hCore.2.2.2.2.2.1 i (by omega))
        ι (congrArg emb (Fin.ext (Fin.val_zero _).symm)) rfl hH hWin)
  have hA1Card : (insert (M e₁) A).card ≤ n - 3 := (Finset.card_insert_le _ _).trans (by omega)
  have hStep2 : ∀ {e₂ : Sym2 (Fin 5)} {f₁ : Sym2 (Fin n)}, e₂ ∈ L → e₂ ≠ e₁ → M e₂ ≠ f₁ →
      (∀ f₂, BiasedStrongWins 1 1 (completeEdgeBoard n) ℱ
        (insert (M e₂) (insert (M e₁) A)) (insert f₂ (insert f₁ (insert f C)))) →
      BiasedStrongWins 1 1 (completeEdgeBoard n) ℱ
        (insert (M e₁) A) (insert f₁ (insert f C)) :=
    fun {e₂ f₁} he2 hne hf1 hCont ↦ let ⟨heB, heA, hef, heC⟩ := hProp e₂ he2
    biasedStrongWins_step_singleton (M e₂) (Finset.mem_sdiff.mpr ⟨heB, by
        simp only [Finset.mem_union, Finset.mem_insert, not_or]
        exact ⟨⟨hMInj.ne hne, heA⟩, hf1, hef, heC⟩⟩)
      (hNE ((Finset.card_insert_le _ _).trans (by omega))
        ((Finset.card_insert_le f₁ _).trans (by omega)))
      (fun _ _ ↦ hSafeC ((Finset.card_insert_le f₁ _).trans (by omega))) fun f₂ _ ↦ hCont f₂
  obtain ⟨hne1, hne2, hne3, hd01, hd0e1, hd0e2a, hd0e2b, hd1e1, hd1e2a, hd1e2b,
    hc01, hc02, hc12, hc0e1, hc0e2b, hc1e1, hc1e2b, hc2e1, hc2e2b⟩ := hNe
  refine biasedStrongWins_step_singleton (M e₁) (let ⟨hB, hA, hf', hC⟩ := hProp e₁ (by simp [L])
      Finset.mem_sdiff.mpr ⟨hB, by
        simp only [Finset.mem_union, Finset.mem_insert, not_or]; exact ⟨hA, hf', hC⟩⟩)
    (hNE (by omega) (by omega)) (fun _ _ ↦ hSafeC (by omega)) fun f₁ _ ↦ ?_
  by_cases hf1 : f₁ = M e₂b
  · refine hStep2 (by simp [L]) hne1.symm (hf1 ▸ hMInj.ne hne3) fun f₂ ↦ ?_
    by_cases hf2 : f₂ = M d₀
    · exact hNow (by simp [L]) hd1e2a hd1e1 (hf1 ▸ hMInj.ne hd1e2b) (hf2 ▸ hMInj.ne hd01.symm) hW2
    · exact hNow (by simp [L]) hd0e2a hd0e1 (hf1 ▸ hMInj.ne hd0e2b) (Ne.symm hf2) hW1
  · refine hStep2 (by simp [L]) hne2.symm (Ne.symm hf1) fun f₂ ↦ ?_
    by_cases hc0M : M c₀ ≠ f₁ ∧ M c₀ ≠ f₂
    · exact hNow (by simp [L]) hc0e2b hc0e1 hc0M.1 hc0M.2 hW3
    · by_cases hc1M : M c₁ ≠ f₁ ∧ M c₁ ≠ f₂
      · exact hNow (by simp [L]) hc1e2b hc1e1 hc1M.1 hc1M.2 hW4
      · have h0 : M c₀ = f₁ ∨ M c₀ = f₂ := by_contra fun h ↦ hc0M (not_or.mp h)
        have h1 : M c₁ = f₁ ∨ M c₁ = f₂ := by_contra fun h ↦ hc1M (not_or.mp h)
        have hP : ∀ g, g = f₁ ∨ g = f₂ → M c₂ ≠ g := fun g hg hEq ↦ by
          rcases h0 with ha | ha <;> rcases h1 with hb | hb <;> rcases hg with rfl | rfl <;>
            first | exact hMInj.ne hc01 (ha.trans hb.symm) |
              exact hMInj.ne hc02 (ha.trans hEq.symm) | exact hMInj.ne hc12 (hb.trans hEq.symm)
        exact hNow (by simp [L]) hc2e2b hc2e1 (hP f₁ (Or.inl rfl)) (hP f₂ (Or.inr rfl)) hW5

private lemma exists_erase_eq_pair {α : Type*} {S : Finset α} (hS : S.card = 2) {x : α}
    (hx : x ∈ S) : ∃ y ∈ S, y ≠ x := by
  classical
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx, hS])
  have hyE : y ∈ S.erase x := hy ▸ Finset.mem_singleton_self y
  exact ⟨y, Finset.erase_subset _ _ hyE, (Finset.mem_erase.mp hyE).1⟩

/-- **`K_5` endgame (`n ≥ 6`)**: from `IsPathPrefixState n (n - 4) A C` and any Bob reply `f`,
Alice forces `P_n` in three more rounds on `K_n`. -/
theorem path_k5_endgame_wins {n : ℕ} (hn : 6 ≤ n) {A C : Finset (Sym2 (Fin n))}
    (hSt : IsPathPrefixState n (n - 4) A C) {f : Sym2 (Fin n)}
    (hf : f ∈ completeEdgeBoard n \ (A ∪ C)) :
    BiasedStrongWins 1 1 (completeEdgeBoard n)
      (graphAchievementFamily n (SimpleGraph.pathGraph n)) A (insert f C) := by
  classical
  rcases hSt with ⟨hAB, hCB, hDisj, hACard, hCCard, emb, hConsec, hBlueH, hNoRedH, hNoRedV, hRedU⟩
  let hCore : PathPrefixCore n (n - 4) A C emb :=
    ⟨hAB, hCB, hDisj, hACard, hCCard, hConsec, hBlueH, hNoRedH, hNoRedV, hRedU⟩
  let H := Finset.univ \ Finset.univ.map emb
  let u := emb 0; let v := emb ⟨n - 4, Nat.lt_succ_self (n - 4)⟩
  have hHCard : H.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp; omega
  obtain ⟨t₅, ht5H, hNoRedU⟩ : ∃ t₅ ∈ H, ∀ w ∈ H.erase t₅, s(u, w) ∉ C := by
    by_cases hF : (H.filter fun w ↦ s(u, w) ∈ C).Nonempty
    · obtain ⟨t₅, ht₅⟩ := hF
      exact ⟨t₅, (Finset.mem_filter.mp ht₅).1, fun w hw hwC ↦ (Finset.mem_erase.mp hw).1
        (Finset.card_le_one.mp hRedU _
          (Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hw, hwC⟩) _ ht₅)⟩
    · obtain ⟨t₅, ht₅⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      exact ⟨t₅, ht₅, fun w hw hwC ↦
        hF ⟨w, Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hw, hwC⟩⟩⟩
  have hH2Card : (H.erase t₅).card = 2 := by rw [Finset.card_erase_of_mem ht5H, hHCard]
  let run {t₃ t₄ : Fin n} (ht3E : t₃ ∈ H.erase t₅) (ht4E : t₄ ∈ H.erase t₅) (ht34 : t₃ ≠ t₄) :=
    k5_endgame_run hn (f := f) hCore ht5H hNoRedU ht3E ht4E ht34
  have mkNoF : ∀ {t₃ t₄} (ht3E : t₃ ∈ H.erase t₅) (ht4E : t₄ ∈ H.erase t₅) (ht34 : t₃ ≠ t₄)
      (bad : Sym2 (Fin 5)) {L : List (Sym2 (Fin 5))},
      bad.map (k5Emb hn emb t₃ t₄ t₅ ht5H ht3E ht4E ht34) = f →
      (∀ e ∈ L, e ≠ bad) → ∀ e ∈ L, e.map (k5Emb hn emb t₃ t₄ t₅ ht5H ht3E ht4E ht34) ≠ f :=
    fun {t₃ t₄} ht3E ht4E ht34 _ {L} hB hNe e he hEq ↦ hNe e he
      (sym2_map_injective (k5Emb hn emb _ _ t₅ ht5H ht3E ht4E ht34).injective (hEq.trans hB.symm))
  by_cases hc3 : ∃ x ∈ H.erase t₅, f = s(u, x)
  · obtain ⟨t₃, ht3E, rfl⟩ := hc3; obtain ⟨t₄, ht4E, ht43⟩ := exists_erase_eq_pair hH2Card ht3E
    exact run ht3E ht4E ht43.symm s(2, 4) s(2, 3) s(0, 3) s(1, 3) s(3, 4) s(0, 3) s(1, 3) s(1, 2)
      (by decide) (mkNoF ht3E ht4E ht43.symm s(0, 2) rfl (by decide)) (by decide)
      (wa 1 0 3 2 4) (wa 0 1 3 2 4) (wa 1 0 3 4 2) (wa 0 1 3 4 2) (wa 0 1 2 4 3)
  · by_cases hc2 : ∃ x ∈ H.erase t₅, f = s(v, x)
    · obtain ⟨t₄, ht4E, rfl⟩ := hc2; obtain ⟨t₃, ht3E, ht34⟩ := exists_erase_eq_pair hH2Card ht4E
      exact run ht3E ht4E ht34 s(3, 4) s(2, 3) s(0, 2) s(1, 2) s(2, 4) s(0, 2) s(1, 2) s(0, 3)
        (by decide) (mkNoF ht3E ht4E ht34 s(1, 3) rfl (by decide)) (by decide)
        (wa 1 0 2 3 4) (wa 0 1 2 3 4) (wa 1 0 2 4 3) (wa 0 1 2 4 3) (wa 1 0 3 4 2)
    · by_cases hc4 : ∃ x ∈ H.erase t₅, f = s(x, t₅)
      · obtain ⟨t₃, ht3E, rfl⟩ := hc4; obtain ⟨t₄, ht4E, ht43⟩ := exists_erase_eq_pair hH2Card ht3E
        exact run ht3E ht4E ht43.symm
          s(3, 4) s(1, 2) s(0, 3) s(2, 3) s(0, 2) s(1, 3) s(1, 4) s(2, 3)
          (by decide) (mkNoF ht3E ht4E ht43.symm s(2, 4) rfl (by decide)) (by decide)
          (wb 1 0 2 3 4) (wa 0 1 2 3 4) (wb 0 1 2 3 4) (wb 0 1 2 4 3) (wa 1 0 2 3 4)
      · obtain ⟨t₃, t₄, ht34, hPair⟩ := Finset.card_eq_two.mp hH2Card
        have ht3E : t₃ ∈ H.erase t₅ := hPair ▸ Finset.mem_insert_self t₃ {t₄}
        have ht4E : t₄ ∈ H.erase t₅ :=
          hPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        by_cases hc5 : f = s(t₃, t₄)
        · exact run ht3E ht4E ht34 s(3, 4) s(2, 4) s(0, 3) s(1, 2) s(0, 2) s(1, 3) s(1, 4) s(2, 4)
            (by decide) (mkNoF ht3E ht4E ht34 s(2, 3) hc5.symm (by decide)) (by decide)
            (wa 1 0 3 4 2) (wa 0 1 2 4 3) (wb 0 1 2 3 4) (wb 0 1 2 4 3) (wa 1 0 2 4 3)
        · refine run ht3E ht4E ht34 s(3, 4) s(1, 2) s(0, 3) s(2, 3) s(2, 4) s(0, 3) s(1, 3) s(0, 2)
            (by decide) (fun e he hEq ↦ ?_) (by decide) (wb 1 0 2 3 4) (wa 0 1 2 3 4)
            (wa 1 0 3 4 2) (wa 0 1 3 4 2) (wa 1 0 2 4 3)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> change s(_, _) = f at hEq
          exacts [hc4 ⟨t₄, ht4E, hEq.symm⟩, hc2 ⟨t₃, ht3E, hEq.symm⟩, hc3 ⟨t₄, ht4E, hEq.symm⟩,
            hc5 hEq.symm, hc4 ⟨t₃, ht3E, hEq.symm⟩, hc3 ⟨t₄, ht4E, hEq.symm⟩,
            hc2 ⟨t₄, ht4E, hEq.symm⟩, hc3 ⟨t₃, ht3E, hEq.symm⟩]

/-! ### 4. Main Theorems -/

/-- For every `n ≥ 5`, Alice forces a strong `P_n` achievement win on `K_n`. -/
theorem path_strongGraphWins_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    BiasedStrongGraphWins 1 1 n (SimpleGraph.pathGraph n) := by
  rcases eq_or_lt_of_le hn with rfl | hGt
  · exact biasedStrongGraphWins_five_pathGraph_five
  · rw [biasedStrongGraphWins_def, ← completeEdgeBoard_def]
    exact path_prefix_reachable n hGt fun A C hSt f hf ↦ path_k5_endgame_wins hGt hSt hf

/-- **Theorem (`\label{thm:pn-1}`, `n ≥ 5`)**: for `n ≥ 5`, `a(P_n) = n`. -/
theorem achievementNum_pathGraph_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    achievementNum (SimpleGraph.pathGraph n) = n := by
  rw [achievementNum_def]; refine le_antisymm
    (biasedAchievementNum_le_of_wins (by omega) (path_strongGraphWins_of_ge_five hn)) ?_
  simpa [Fintype.card_fin] using card_le_biasedAchievementNum 1 1 (SimpleGraph.pathGraph n)

/-- **Theorem**: for `n ≥ 3`, `a(P_3) = 3`, `a(P_4) = 5`, and
`a(P_n) = n` for `n ≥ 5`. -/
theorem path_achievementNum_exact {n : ℕ} (hn : 3 ≤ n) :
    achievementNum (SimpleGraph.pathGraph n) =
      if n = 3 then 3 else if n = 4 then 5 else (n : ℕ∞) := by
  split_ifs with h3 h4
  · subst h3; exact achievementNum_pathGraph_three
  · subst h4; exact achievementNum_pathGraph_four
  · exact achievementNum_pathGraph_of_ge_five (by omega)

/-- **Corollary**: the lower-bound half of Harary's tree achievement
conjecture holds for all trees of order `n ≥ 2`, namely `a(P_n) ≤ a(T)`. -/
theorem hararyTreeMinConjecture_proved : Combinatorics.HararyTreeMinConjecture := by
  rw [Combinatorics.hararyTreeMinConjecture_iff]; intro n hn T hT
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | h5
  · exact Combinatorics.hararyTreeMinConjecture_at_two T hT
  · exact Combinatorics.hararyTreeMinConjecture_at_three T hT
  · rw [achievementNum_pathGraph_four, achievementNum_eq_five_of_isTree_fin_four T hT]
  · rw [achievementNum_pathGraph_of_ge_five h5, achievementNum_def]
    simpa [Fintype.card_fin] using card_le_biasedAchievementNum 1 1 T

/-- **Corollary (`\label{cor-path}`, general vertex-type form)**: for any finite vertex type
`V : Type u` with `2 ≤ Fintype.card V` and any tree `T : SimpleGraph V`,
`a(P_{|V|}) ≤ a(T)`. -/
theorem hararyTreeMinConjecture_forall_type.{u} {V : Type u} [Fintype V]
    (hCard : 2 ≤ Fintype.card V) (T : SimpleGraph V) (hT : T.IsTree) :
    achievementNum (SimpleGraph.pathGraph (Fintype.card V)) ≤ achievementNum T :=
  Combinatorics.hararyTreeMinConjecture_iff_forall_type.{u}.mp
    hararyTreeMinConjecture_proved hCard T hT

/-- **Corollary**: for every `n ≥ 5`, `a*(P_n) = a(P_n) = n` and `P_n` is a
Harary equal-achievement graph. -/
theorem path_equal_achievement {n : ℕ} (hn : 5 ≤ n) :
    weakAchievementNum (SimpleGraph.pathGraph n) = n ∧
      achievementNum (SimpleGraph.pathGraph n) = n ∧
      isHararyEqualAchievementGraph (SimpleGraph.pathGraph n) := by
  have hAch := achievementNum_pathGraph_of_ge_five hn
  have hWeak : weakAchievementNum (SimpleGraph.pathGraph n) = n := le_antisymm
    ((obs_weak_le_strong _).trans hAch.le)
    (by simpa [weakAchievementNum_def, Fintype.card_fin] using
      card_le_biasedWeakAchievementNum 1 1 (SimpleGraph.pathGraph n))
  refine ⟨hWeak, hAch, ?_⟩; rw [isHararyEqualAchievementGraph_iff, hWeak, hAch]

private lemma weakAchievementNum_pathGraph_four :
    weakAchievementNum (SimpleGraph.pathGraph 4) = 5 := by
  rw [weakAchievementNum_def, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl,
    biasedWeakAchievementNum_eq_coe_iff]
  refine ⟨by decide, biasedStrongGraphWins_five_pathGraph_four.to_biasedWeakGraphWins,
    fun m hm _ hWin ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hLt | rfl
  · exact not_biasedWeakGraphWins_of_lt_card (SimpleGraph.pathGraph 4)
      (by simpa [Fintype.card_fin] using hLt) hWin
  · exact not_biasedWeakGraphWins_four_pathGraph_four hWin

/-- For all `n ≥ 3`, `P_n` is a Harary equal-achievement graph (`a*(P_n) = a(P_n)`). -/
theorem path_equal_achievement_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    isHararyEqualAchievementGraph (SimpleGraph.pathGraph n) := by
  rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | h5
  · rw [isHararyEqualAchievementGraph_def]
    exact Combinatorics.isHararyEqualAchievementGraph_pathGraph_three
  · rw [isHararyEqualAchievementGraph_iff, weakAchievementNum_pathGraph_four,
      achievementNum_pathGraph_four]
  · exact (path_equal_achievement h5).2.2

end Papers.arxiv_2408_01479
