module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09683.BinaryTreeUpperBounds
public import Papers.arxiv_2409_09683.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Repeated Dot-Product Tree Lower Bounds in Euclidean Space

Formalizes the lower-bound constructions for repeated dot-product trees from `arXiv:2409.09683`
(`dpTree3arxiv.tex`):
- Leaf-peeling sequential vertex orderings and injective tree-embedding counting bounds
  (`SimpleGraph.IsTree.exists_sequential_ordering`,
  `SimpleGraph.IsTree.card_sequential_embeddings_ge`).
- The bipartite column-and-axis construction in `ℝ^d` (`d ≥ 2`) with strictly positive dot-product
  edge weights yielding `Ω(n ^ |U|)` and `Ω(n ^ ((k + 2) / 2))` unlabelled copies
  (`SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound`,
  `SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound`).
- Analysis of the rational lattice-and-hyperplane construction for unit dot-product trees:
  explicit proof that the literal range `j ∈ {1, …, q^2}` yields empty hyperplane intersections
  `h_f ∩ E = ∅` for all `d ≥ 3` (`prop_IS_literal_B_empty_of_three_le_d`), followed by the sharp
  repaired construction on the widened range yielding `Ω(n ^ (1 + k(d - 1)/(d + 1)))` unlabelled
  unit-weight copies for all `d ≥ 2` (`SimpleGraph.exists_unitDotProductTree_lowerBound`).
- The three-dimensional orthogonal-line construction in `ℝ^d` (`d ≥ 3`) yielding `Ω(n ^ (k + 1))`
  and `Ω(n ^ k)` positive-weight copies
  (`SimpleGraph.exists_repeatedDotProductTree_threeDim_lines`).
- The combined lower bound `Ω(max {n ^ (1 + k(d - 1)/(d + 1)), n ^ ((k + 2) / 2)})`
  (`SimpleGraph.exists_repeatedDotProductTree_max_bound`) and its planar specialization to
  `perfectBinaryTree h` (`SimpleGraph.exists_repeatedPerfectBinaryTree_two_pow_h`).

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Theorem 1.3 (`\label{main2}`, lines 94–98 and 261–275):
  `SimpleGraph.exists_repeatedDotProductTree_max_bound`,
  `SimpleGraph.exists_repeatedPerfectBinaryTree_two_pow_h`.
- Proposition 2.6 (`\label{KMSprop}`, lines 265–291) and Remark 2.8 (lines 289–291):
  `SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound`,
  `SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound`.
- Proposition 2.7 (`\label{ISprop}`, lines 271–273 and 293–317):
  `prop_IS_literal_B_empty_of_three_le_d`, `SimpleGraph.exists_unitDotProductTree_lowerBound`.
- Remark 2.9 (lines 318–323):
  `SimpleGraph.exists_repeatedDotProductTree_threeDim_lines`.

## Formalization Notes

In the proof of Proposition 2.7 (`dpTree3arxiv.tex`, line 300), the coordinate set `B` is written as
`{(q^2 + j) / (d^2 q^2) : j = 1, …, q^2}`. For every `d ≥ 3` and `q ≥ 1`, every point of the
resulting set `E` has `d`-th coordinate at most `2 / d^2`, whereas every hyperplane `h_f` (`f ∈ F`)
requires `x_d = ∑_{r=1}^{d-1} c_r x_r + b > (d - 1) / d^2 + 1 / d^2 = 1 / d > 2 / d^2`, so
`h_f ∩ E = ∅` and `⟪f, x⟫_ℝ ≠ 1` for all `f ∈ F` and `x ∈ E`
(`prop_IS_literal_B_empty_of_three_le_d`).
Widening the numerator index range in `B` to `O_k(d q^2)` restores the full `q^{d-1}` incidences per
step and yields the claimed `Ω(n ^ (1 + k(d - 1)/(d + 1)))` bound for all `d ≥ 2`
(`SimpleGraph.exists_unitDotProductTree_lowerBound`).
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Bipartitions, Leaf-Peeling Orderings, and Sequential Tree Embeddings -/

section SequentialTreeEmbedding

private lemma fin_two_ne_eq {a b c : Fin 2} (hab : b ≠ a) (hbc : b ≠ c) : c = a := by
  revert a b c; decide

private lemma card_vert_eq_card_edgeSet_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) : Fintype.card V = Nat.card T.edgeSet + 1 :=
  (by simpa [Set.ncard_def] using hT.ncard_edgeSet_add_one : Nat.card T.edgeSet + 1 = _).symm

private lemma isTree_induce_compl_of_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : V} (hdeg : T.degree u = 1) :
    (T.induce ({u}ᶜ : Set V)).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,
    hT.isAcyclic.comap (Embedding.induce ({u}ᶜ : Set V)).toHom Subtype.val_injective⟩

private lemma exists_sequential_ordering_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = k + 1 →
      ∃ (v : Fin (k + 1) ≃ V) (parent : Fin k → Fin (k + 1)), ∀ m : Fin k,
        (parent m).1 < m.1 + 1 ∧ T.Adj (v (parent m)) (v m.succ) ∧
        ∀ j : Fin (k + 1), j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m
  | 0, _, _, _, _, hcard =>
    ⟨(Fintype.equivFinOfCardEq hcard).symm, fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m⟩
  | k + 1, V, _, T, hT, hcard => by
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, huw, huniq_w⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hwu_ne : w ≠ u := (T.ne_of_adj huw).symm
    have hcard' : Fintype.card {x : V // x ≠ u} = k + 1 := by
      rw [Fintype.card_subtype_compl]; simp [hcard]
    obtain ⟨v', parent', hp'⟩ := exists_sequential_ordering_aux k
      (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_of_degree_eq_one hT hdeg) hcard'
    let eOpt : Option {x : V // x ≠ u} ≃ V :=
      { toFun := fun o ↦ o.elim u Subtype.val
        invFun := fun x ↦ if hx : x = u then none else some ⟨x, hx⟩
        left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2]
        right_inv := fun x ↦ by by_cases hx : x = u <;> simp [hx] }
    let eFin : Fin (k + 2) ≃ Option {x : V // x ≠ u} :=
      { toFun := fun i ↦ if hi : i.1 < k + 1 then some (v' ⟨i.1, hi⟩) else none
        invFun := fun o ↦ o.elim (Fin.last (k + 1)) fun x ↦ (v'.symm x).castSucc
        left_inv := fun i ↦ by
          by_cases hi : i.1 < k + 1 <;> simp only [hi, ↓reduceDIte, Option.elim] <;> ext
          · simp
          · dsimp; omega
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some x =>
            have hlt : ((v'.symm x).castSucc : Fin (k + 2)).1 < k + 1 := (v'.symm x).2
            simp only [Option.elim_some, hlt, ↓reduceDIte]
            exact congrArg some (v'.apply_symm_apply x) }
    let v : Fin (k + 2) ≃ V := eFin.trans eOpt
    have hv_castSucc : ∀ i : Fin (k + 1), v i.castSucc = (v' i).1 := fun i ↦ by
      change (if hi : (i.castSucc : Fin (k + 2)).1 < k + 1 then
        some (v' ⟨(i.castSucc : Fin (k + 2)).1, hi⟩) else none).elim u Subtype.val = (v' i).1
      simp [i.2]
    have hv_last : v (Fin.last (k + 1)) = u := by
      change (if hi : (Fin.last (k + 1)).1 < k + 1 then
        some (v' ⟨(Fin.last (k + 1)).1, hi⟩) else none).elim u Subtype.val = u
      simp
    let wIdx : Fin (k + 1) := v'.symm ⟨w, hwu_ne⟩
    let parent : Fin (k + 1) → Fin (k + 2) := fun m ↦
      if hm : m.1 < k then (parent' ⟨m.1, hm⟩).castSucc else wIdx.castSucc
    refine ⟨v, parent, fun m ↦ ?_⟩
    by_cases hm : m.1 < k
    · have hm_succ : m.succ = (⟨m.1 + 1, by omega⟩ : Fin (k + 1)).castSucc := by ext; rfl
      have hpar : parent m = (parent' ⟨m.1, hm⟩).castSucc := by simp [parent, hm]
      obtain ⟨hlt', hadj', huniq'⟩ := hp' ⟨m.1, hm⟩
      refine ⟨hpar ▸ hlt', by rwa [hpar, hm_succ, hv_castSucc, hv_castSucc], fun j hj hadj ↦ ?_⟩
      have hj_eq : j = (⟨j.1, by omega⟩ : Fin (k + 1)).castSucc := by ext; rfl
      rw [hj_eq, hm_succ, hv_castSucc, hv_castSucc] at hadj
      rw [hj_eq, hpar, huniq' ⟨j.1, by omega⟩ hj hadj]
    · have hm_succ : m.succ = Fin.last (k + 1) := by ext; dsimp; omega
      have hpar : parent m = wIdx.castSucc := by simp [parent, hm]
      refine ⟨by rw [hpar]; dsimp; omega, ?_, fun j hj hadj ↦ ?_⟩
      · rw [hpar, hm_succ, hv_castSucc, hv_last, show (v' wIdx).1 = w by simp [wIdx]]
        exact huw.symm
      · have hj_eq : j = (⟨j.1, by omega⟩ : Fin (k + 1)).castSucc := by ext; rfl
        rw [hj_eq, hm_succ, hv_castSucc, hv_last] at hadj
        have h_idx : (⟨j.1, by omega⟩ : Fin (k + 1)) = wIdx :=
          v'.injective ((Subtype.ext (huniq_w (v' ⟨j.1, by omega⟩).1 hadj.symm) :
            v' ⟨j.1, by omega⟩ = ⟨w, hwu_ne⟩).trans (by simp [wIdx]))
        rw [hj_eq, hpar, h_idx]

/-- Every finite tree `T` on `k = Nat.card T.edgeSet` edges admits a vertex ordering
`v : Fin (k + 1) ≃ V` in which every vertex `v (m + 1)` has a unique earlier neighbor
`v (parent m)` (`parent m < m + 1`). -/
theorem SimpleGraph.IsTree.exists_sequential_ordering {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (v : Fin (Nat.card T.edgeSet + 1) ≃ V)
      (parent : Fin (Nat.card T.edgeSet) → Fin (Nat.card T.edgeSet + 1)),
      ∀ m : Fin (Nat.card T.edgeSet),
        (parent m).1 < m.1 + 1 ∧
        T.Adj (v (parent m)) (v m.succ) ∧
        ∀ j : Fin (Nat.card T.edgeSet + 1),
          j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_sequential_ordering_aux (Nat.card T.edgeSet) T hT
    (card_vert_eq_card_edgeSet_add_one hT)

private noncomputable def ValidPartialMap {V α : Type*}
    (T : SimpleGraph V) (k : ℕ) (v : Fin (k + 1) ≃ V)
    (S : V → Finset α) (P : V → V → α → α → Prop)
    (r : ℕ) (hr : r ≤ k) : Finset (Fin (r + 1) → α) := by
  classical
  exact (Fintype.piFinset fun i : Fin (r + 1) ↦ S (v ⟨i.1, by omega⟩)).filter fun f ↦
    Function.Injective f ∧ ∀ (i j : Fin (r + 1)),
      T.Adj (v ⟨i.1, by omega⟩) (v ⟨j.1, by omega⟩) →
      P (v ⟨i.1, by omega⟩) (v ⟨j.1, by omega⟩) (f i) (f j)

private lemma mem_validPartialMap_iff {V α : Type*}
    {T : SimpleGraph V} {k : ℕ} {v : Fin (k + 1) ≃ V}
    {S : V → Finset α} {P : V → V → α → α → Prop}
    {r : ℕ} {hr : r ≤ k} {f : Fin (r + 1) → α} :
    f ∈ ValidPartialMap T k v S P r hr ↔
      (∀ i : Fin (r + 1), f i ∈ S (v ⟨i.1, by omega⟩)) ∧
      Function.Injective f ∧
      ∀ (i j : Fin (r + 1)),
        T.Adj (v ⟨i.1, by omega⟩) (v ⟨j.1, by omega⟩) →
        P (v ⟨i.1, by omega⟩) (v ⟨j.1, by omega⟩) (f i) (f j) := by
  classical
  simp [ValidPartialMap, Fintype.mem_piFinset]

private lemma card_validPartialMap_zero {V α : Type*}
    (T : SimpleGraph V) (k : ℕ) (v : Fin (k + 1) ≃ V)
    (S : V → Finset α) (P : V → V → α → α → Prop) :
    (ValidPartialMap T k v S P 0 (Nat.zero_le k)).card = (S (v 0)).card := by
  classical
  refine Finset.card_bij (fun f _ ↦ f 0)
    (fun f hf ↦ (mem_validPartialMap_iff.mp hf).1 0)
    (fun f₁ _ f₂ _ heq ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact heq) ?_
  intro y hy
  refine ⟨fun _ ↦ y, mem_validPartialMap_iff.mpr ⟨fun i ↦ by rw [Fin.eq_zero i]; exact hy,
    fun i j _ ↦ Fin.ext (by omega), fun i j hadj ↦ ?_⟩, rfl⟩
  rw [Fin.eq_zero i, Fin.eq_zero j] at hadj; exact False.elim (T.irrefl hadj)

private lemma card_validPartialMap_succ_ge {V α : Type*}
    {T : SimpleGraph V} {k : ℕ} {v : Fin (k + 1) ≃ V}
    {parent : Fin k → Fin (k + 1)}
    (hparent : ∀ m : Fin k,
      (parent m).1 < m.1 + 1 ∧
      T.Adj (v (parent m)) (v m.succ) ∧
      ∀ j : Fin (k + 1), j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m)
    {S : V → Finset α} {P : V → V → α → α → Prop}
    (hPsymm : ∀ u w x y, P u w x y → P w u y x) {D : ℕ}
    (hdeg : ∀ (m : Fin k) (x : α), x ∈ S (v (parent m)) →
      D + (m.1 + 1) ≤ (by
        classical
        exact ((S (v m.succ)).filter fun y ↦ P (v (parent m)) (v m.succ) x y).card))
    (r : ℕ) (hr : r < k) :
    (ValidPartialMap T k v S P r (Nat.le_of_lt hr)).card * D ≤
      (ValidPartialMap T k v S P (r + 1) hr).card := by
  classical
  let m : Fin k := ⟨r, hr⟩
  obtain ⟨hlt_p, _, huniq_p⟩ := hparent m
  let pIdx : Fin (r + 1) := ⟨(parent m).1, hlt_p⟩
  let extCands : (Fin (r + 1) → α) → Finset α := fun f ↦
    ((S (v m.succ)).filter fun y ↦ P (v (parent m)) (v m.succ) (f pIdx) y) \ (Finset.univ.image f)
  have hcand_card : ∀ f ∈ ValidPartialMap T k v S P r (Nat.le_of_lt hr),
      D ≤ (extCands f).card := by
    intro f hf; rw [mem_validPartialMap_iff] at hf
    have h1 := hdeg m (f pIdx) (hf.1 pIdx)
    have h2 : (Finset.univ.image f).card ≤ r + 1 := le_trans Finset.card_image_le (by simp)
    have h3 := Finset.le_card_sdiff (Finset.univ.image f)
      ((S (v m.succ)).filter fun y ↦ P (v (parent m)) (v m.succ) (f pIdx) y)
    dsimp only [extCands, m] at h1 h3 ⊢; omega
  have hpairs_card : (ValidPartialMap T k v S P r (Nat.le_of_lt hr)).card * D ≤
      ((ValidPartialMap T k v S P r (Nat.le_of_lt hr)).sigma extCands).card := by
    rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hcand_card
  refine le_trans hpairs_card (Finset.card_le_card_of_injOn (fun fy ↦ Fin.snoc fy.1 fy.2) ?_ ?_)
  · rintro ⟨f, y⟩ hfy
    rw [Finset.mem_coe, Finset.mem_sigma, mem_validPartialMap_iff] at hfy
    obtain ⟨⟨hf_mem, hf_inj, hf_adj⟩, hy_cand⟩ := hfy
    simp only [extCands, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, not_exists] at hy_cand
    obtain ⟨⟨hyS, hyP⟩, hy_fresh⟩ := hy_cand
    dsimp only; rw [Finset.mem_coe, mem_validPartialMap_iff]
    refine ⟨Fin.lastCases (by simpa [Fin.snoc_last, m] using hyS)
        (fun j ↦ by simpa [Fin.snoc_castSucc] using hf_mem j), ?_, ?_⟩
    · intro i₁ i₂ heq
      induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq; exact absurd heq.symm (hy_fresh _)
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq; exact absurd heq (hy_fresh _)
      · simp only [Fin.snoc_castSucc] at heq; exact congrArg Fin.castSucc (hf_inj heq)
    · intro i₁ i₂ hadj
      induction i₁ using Fin.lastCases with
      | last =>
        induction i₂ using Fin.lastCases with
        | last => exact False.elim (T.irrefl hadj)
        | cast j₂ =>
          have hj₂_eq : (⟨j₂.1, by omega⟩ : Fin (k + 1)) = parent m :=
            huniq_p ⟨j₂.1, by omega⟩ j₂.2 hadj.symm
          have hj₂_p : j₂ = pIdx := Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) hj₂_eq)
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hj₂_p]; exact hPsymm _ _ _ _ hyP
      | cast j₁ =>
        induction i₂ using Fin.lastCases with
        | last =>
          have hj₁_eq : (⟨j₁.1, by omega⟩ : Fin (k + 1)) = parent m :=
            huniq_p ⟨j₁.1, by omega⟩ j₁.2 hadj
          have hj₁_p : j₁ = pIdx := Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) hj₁_eq)
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hj₁_p]; exact hyP
        | cast j₂ => simp only [Fin.snoc_castSucc]; exact hf_adj j₁ j₂ hadj
  · rintro ⟨f₁, y₁⟩ _ ⟨f₂, y₂⟩ _ heq
    ext i
    · have h := congrFun heq i.castSucc; simpa [Fin.snoc_castSucc] using h
    · have h := congrFun heq (Fin.last (r + 1)); simpa [Fin.snoc_last] using h

/-- Sequential injective embedding bound along a tree's leaf-peeling order: if `v 0` has
`(S (v 0)).card` choices and each subsequent vertex `v (m + 1)` admits at least `D + (m + 1)`
compatible choices in `S (v (m + 1))` for every image of its unique earlier neighbor
`v (parent m)`, then there are at least `(S (v 0)).card * D ^ k` injective compatible maps
`V → α`. -/
theorem SimpleGraph.IsTree.card_sequential_embeddings_ge {V α : Type*} [Finite V]
    {T : SimpleGraph V} (_hT : T.IsTree)
    (v : Fin (Nat.card T.edgeSet + 1) ≃ V)
    (parent : Fin (Nat.card T.edgeSet) → Fin (Nat.card T.edgeSet + 1))
    (hparent : ∀ m : Fin (Nat.card T.edgeSet),
      (parent m).1 < m.1 + 1 ∧
      T.Adj (v (parent m)) (v m.succ) ∧
      ∀ j : Fin (Nat.card T.edgeSet + 1),
        j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m)
    (S : V → Finset α) (P : V → V → α → α → Prop)
    (hPsymm : ∀ u w x y, P u w x y → P w u y x) (D : ℕ)
    (hdeg : ∀ (m : Fin (Nat.card T.edgeSet)) (x : α), x ∈ S (v (parent m)) →
      D + (m.1 + 1) ≤ (by
        classical
        exact ((S (v m.succ)).filter fun y ↦ P (v (parent m)) (v m.succ) x y).card)) :
    (S (v 0)).card * D ^ (Nat.card T.edgeSet) ≤
      Nat.card {g : V → α // Function.Injective g ∧ (∀ u, g u ∈ S u) ∧
        (∀ u w, T.Adj u w → P u w (g u) (g w))} := by
  classical
  have := Fintype.ofFinite V
  have hstep : ∀ (r : ℕ) (hr : r ≤ Nat.card T.edgeSet),
      (S (v 0)).card * D ^ r ≤ (ValidPartialMap T (Nat.card T.edgeSet) v S P r hr).card := by
    intro r
    induction r with
    | zero => intro hr; rw [pow_zero, mul_one, card_validPartialMap_zero]
    | succ r ih =>
      intro hr
      calc (S (v 0)).card * D ^ (r + 1) = ((S (v 0)).card * D ^ r) * D := by
            rw [pow_succ, mul_assoc]
        _ ≤ (ValidPartialMap T (Nat.card T.edgeSet) v S P r (Nat.le_of_lt hr)).card * D :=
              Nat.mul_le_mul_right D (ih (Nat.le_of_lt hr))
        _ ≤ (ValidPartialMap T (Nat.card T.edgeSet) v S P (r + 1) hr).card :=
              card_validPartialMap_succ_ge hparent hPsymm hdeg r hr
  let Target := {g : V → α // Function.Injective g ∧ (∀ u, g u ∈ S u) ∧
    (∀ u w, T.Adj u w → P u w (g u) (g w))}
  have hfin : Finite Target :=
    Finite.of_injective (fun g : Target ↦ fun u : V ↦
      (⟨g.1 u, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, g.2.2.1 u⟩⟩ :
        ↥(Finset.univ.biUnion S)))
      fun _ _ heq ↦ Subtype.ext (funext fun u ↦ congrArg Subtype.val (congrFun heq u))
  let _ : Fintype Target := Fintype.ofFinite Target
  let toTarget : ValidPartialMap T (Nat.card T.edgeSet) v S P
      (Nat.card T.edgeSet) (le_refl _) → Target := fun f ↦
    ⟨fun u ↦ f.1 (v.symm u), by
      have hf := mem_validPartialMap_iff.mp f.2
      refine ⟨hf.2.1.comp v.symm.injective, fun u ↦ ?_, fun u w hadj ↦ ?_⟩
      · convert hf.1 (v.symm u) using 2; exact (v.apply_symm_apply u).symm
      · have hadj' : T.Adj (v ⟨(v.symm u).1, by omega⟩) (v ⟨(v.symm w).1, by omega⟩) := by
          simpa only [Fin.eta, Equiv.apply_symm_apply] using hadj
        simpa only [Fin.eta, Equiv.apply_symm_apply] using hf.2.2 (v.symm u) (v.symm w) hadj'⟩
  have htoTarget_inj : Function.Injective toTarget := fun ⟨f₁, _⟩ ⟨f₂, _⟩ heq ↦
    Subtype.ext (funext fun i ↦ by
      have h := congrFun (congrArg Subtype.val heq) (v i)
      simp only [toTarget, Equiv.symm_apply_apply] at h; exact h)
  rw [Nat.card_eq_fintype_card (α := Target)]
  calc (S (v 0)).card * D ^ (Nat.card T.edgeSet) ≤
        (ValidPartialMap T (Nat.card T.edgeSet) v S P (Nat.card T.edgeSet) (le_refl _)).card :=
      hstep (Nat.card T.edgeSet) (le_refl _)
    _ = Fintype.card (ValidPartialMap T (Nat.card T.edgeSet) v S P
          (Nat.card T.edgeSet) (le_refl _)) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card Target := Fintype.card_le_of_injective toTarget htoTarget_inj

end SequentialTreeEmbedding

/-! ### 2. Shared Disjoint-Fiber Tree Realization Counting Helper -/

section DisjointFiberHelper

private lemma finite_tree_realizations {V : Type*} [Finite V] {d : ℕ}
    (G : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : G.edgeSet → ℝ) :
    Finite {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} :=
  Finite.of_injective
    (fun f : {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization G E w f} ↦
      fun u : V ↦ (⟨f.1 u, f.2.2.1 u⟩ : ↥E))
    fun _f _g h ↦ Subtype.ext (funext fun u ↦ congrArg Subtype.val (congrFun h u))

private lemma disjoint_fiber_copy_bound {V : Type*} [Fintype V] {d : ℕ}
    (T : SimpleGraph V) (S : V → Finset (EuclideanSpace ℝ (Fin d)))
    (E_pad : Finset (EuclideanSpace ℝ (Fin d)))
    (hS_disj : ∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (S u₁) (S u₂))
    (hS_pad_disj : Disjoint (Finset.univ.biUnion S) E_pad)
    (f₀ : ∀ u : V, ↥(S u))
    (hconst : ∀ {u v : V}, T.Adj u v → ∀ p ∈ S u, ∀ q ∈ S v,
      ⟪p, q⟫_ℝ = ⟪(f₀ u).1, (f₀ v).1⟫_ℝ)
    (hpos : ∀ {u v : V}, T.Adj u v → 0 < ⟪(f₀ u).1, (f₀ v).1⟫_ℝ) :
    let E := (Finset.univ.biUnion S) ∪ E_pad
    let w := dotProductEdgeWeights T (fun u ↦ (f₀ u).1)
    E.card = (∑ u : V, (S u).card) + E_pad.card ∧
    (∀ e, 0 < w e) ∧
    (∏ u : V, (S u).card) ≤ labelledDotProductCopyCount T E w := by
  classical
  let E : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.univ.biUnion S) ∪ E_pad
  let w : T.edgeSet → ℝ := dotProductEdgeWeights T (fun u ↦ (f₀ u).1)
  have hE_card : E.card = (∑ u : V, (S u).card) + E_pad.card := by
    rw [Finset.card_union_of_disjoint hS_pad_disj,
      Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ hS_disj u₁ u₂ hne)]
  have hw_pos : ∀ e, 0 < w e := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v
    rw [show w ⟨s(u, v), he⟩ = dotProductEdgeWeights T (fun x ↦ (f₀ x).1) ⟨s(u, v), he⟩ from rfl,
      dotProductEdgeWeights_mk]
    exact hpos ((mem_edgeSet _).mp he)
  let fOf : (∀ u : V, ↥(S u)) → V → EuclideanSpace ℝ (Fin d) := fun g u ↦ (g u).1
  have hf_real : ∀ g : ∀ u : V, ↥(S u), IsDotProductRealization T E w (fOf g) := by
    intro g; rw [isDotProductRealization_iff]
    refine ⟨fun u₁ u₂ heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hS_disj u₁ u₂ hne) (g u₁).2
          ((congrArg (· ∈ S u₂) heq).mpr (g u₂).2),
      fun u ↦ Finset.mem_union_left E_pad
        (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, (g u).2⟩),
      ?_⟩
    ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v
    rw [dotProductEdgeWeights_mk]
    exact hconst ((mem_edgeSet _).mp he) (g u).1 (g u).2 (g v).1 (g v).2
  have hinj_g : Function.Injective (fun g : ∀ u : V, ↥(S u) ↦
      (⟨fOf g, hf_real g⟩ :
        {f : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization T E w f})) :=
    fun _ _ heq ↦ funext fun u ↦ Subtype.ext (congrFun (congrArg Subtype.val heq) u)
  have hfin := finite_tree_realizations T E w
  refine ⟨hE_card, hw_pos, ?_⟩
  rw [labelledDotProductCopyCount_eq_natCard]
  have hcard_dom : Nat.card (∀ u : V, ↥(S u)) = ∏ u : V, (S u).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]; simp
  rw [← hcard_dom]; exact @Nat.card_le_card_of_injective _ _ hfin _ hinj_g

private lemma unlabelled_pow_bound_of_div {V : Type*} [Fintype V] {d : ℕ}
    (T : SimpleGraph V) (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ)
    {k m e n : ℕ} (hV_card : Fintype.card V = k + 1) (hm : 0 < m)
    (hn_le : n ≤ 2 * (k + 1) * m)
    (hlab : m ^ e ≤ labelledDotProductCopyCount T E w) :
    (1 / (((k + 1).factorial : ℝ) * (((2 * (k + 1) : ℕ) : ℝ) ^ e))) * (n : ℝ) ^ e ≤
      (unlabelledDotProductCopyCount T E w : ℝ) := by
  have hlab_le := labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount T E w
  rw [hV_card] at hlab_le
  have hn_pow : (n : ℝ) ^ e ≤ (((2 * (k + 1) : ℕ) : ℝ) ^ e) * (m : ℝ) ^ e := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) e
  have hm_real :
      (m : ℝ) ^ e ≤ ((k + 1).factorial : ℝ) * (unlabelledDotProductCopyCount T E w : ℝ) := by
    exact_mod_cast le_trans hlab hlab_le
  have hden_pos : 0 < ((k + 1).factorial : ℝ) * (((2 * (k + 1) : ℕ) : ℝ) ^ e) := by
    have : 0 < m := hm; positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden_pos]
  calc
    (n : ℝ) ^ e ≤ (((2 * (k + 1) : ℕ) : ℝ) ^ e) * (m : ℝ) ^ e := hn_pow
    _ ≤ (((2 * (k + 1) : ℕ) : ℝ) ^ e) *
          (((k + 1).factorial : ℝ) * (unlabelledDotProductCopyCount T E w : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_real (by positivity)
    _ = (unlabelledDotProductCopyCount T E w : ℝ) *
          (((k + 1).factorial : ℝ) * (((2 * (k + 1) : ℕ) : ℝ) ^ e)) := by ring

private noncomputable def pt3D (d : ℕ) (x y z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    (fun i : Fin d ↦ if i.1 = 0 then x else if i.1 = 1 then y else if i.1 = 2 then z else 0)

private lemma pt3D_apply_zero {d : ℕ} (hd : 1 ≤ d) (x y z : ℝ) :
    (pt3D d x y z) ⟨0, by omega⟩ = x := by simp [pt3D]

private lemma pt3D_apply_one {d : ℕ} (hd : 2 ≤ d) (x y z : ℝ) :
    (pt3D d x y z) ⟨1, by omega⟩ = y := by simp [pt3D]

private lemma pt3D_apply_two {d : ℕ} (hd : 3 ≤ d) (x y z : ℝ) :
    (pt3D d x y z) ⟨2, by omega⟩ = z := by simp [pt3D]

private lemma pt3D_inj {d : ℕ} (hd : 3 ≤ d) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    pt3D d x₁ y₁ z₁ = pt3D d x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦
    ⟨by simpa [pt3D_apply_zero (by omega : 1 ≤ d)] using
        congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨0, by omega⟩) h,
      by simpa [pt3D_apply_one (by omega : 2 ≤ d)] using
        congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨1, by omega⟩) h,
      by simpa [pt3D_apply_two hd] using
        congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨2, by omega⟩) h⟩,
    fun ⟨hx, hy, hz⟩ ↦ by rw [hx, hy, hz]⟩

private lemma inner_pt3D {d : ℕ} (hd : 3 ≤ d) (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪pt3D d x₁ y₁ z₁, pt3D d x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_dotProduct, dotProduct]
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩; let i₂ : Fin d := ⟨2, by omega⟩
  have hi₀₁ : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
  have hi₀₁₂ : i₂ ∈ (Finset.univ.erase i₀).erase i₁ :=
    Finset.mem_erase.mpr ⟨by simp [i₁, i₂],
      Finset.mem_erase.mpr ⟨by simp [i₀, i₂], Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ hi₀₁, ← Finset.add_sum_erase _ _ hi₀₁₂]
  have hrest : ∑ i ∈ ((Finset.univ.erase i₀).erase i₁).erase i₂,
      (pt3D d x₁ y₁ z₁).ofLp i * (pt3D d x₂ y₂ z₂).ofLp i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hi
      dsimp [pt3D]; simp [show i.1 ≠ 0 from fun h ↦ hi.2.2.1 (Fin.ext h),
        show i.1 ≠ 1 from fun h ↦ hi.2.1 (Fin.ext h), show i.1 ≠ 2 from fun h ↦ hi.1 (Fin.ext h)]
  rw [hrest, add_zero, ← add_assoc]; simp [pt3D, i₀, i₁, i₂]

private lemma ptD_inj {d : ℕ} (hd : 2 ≤ d) {x₁ y₁ x₂ y₂ : ℝ} :
    pt3D d x₁ y₁ 0 = pt3D d x₂ y₂ 0 ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦
    ⟨by simpa [pt3D_apply_zero (by omega : 1 ≤ d)] using
        congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨0, by omega⟩) h,
      by simpa [pt3D_apply_one hd] using
        congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨1, by omega⟩) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

private lemma inner_ptD {d : ℕ} (hd : 2 ≤ d) (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪pt3D d x₁ y₁ 0, pt3D d x₂ y₂ 0⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_dotProduct, dotProduct]
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi₀₁]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      (pt3D d x₁ y₁ 0).ofLp i * (pt3D d x₂ y₂ 0).ofLp i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hi; dsimp [pt3D]
      simp [show i.1 ≠ 0 from fun h ↦ hi.2.1 (Fin.ext h),
        show i.1 ≠ 1 from fun h ↦ hi.1 (Fin.ext h)]
  rw [hrest, add_zero]; simp [pt3D, i₀, i₁]

private lemma bipartite_xCoord_fiber_bound {V : Type*} [Fintype V]
    (T : SimpleGraph V) {k d r : ℕ} (hd : 2 ≤ d)
    (xCoord : V → ℝ) (hx_pos : ∀ u, 1 ≤ xCoord u) (hx_le : ∀ u, xCoord u ≤ (k + 1 : ℕ))
    (hx_inj : Function.Injective xCoord) (S : V → Finset (EuclideanSpace ℝ (Fin d)))
    (hS_x : ∀ u p, p ∈ S u → p ⟨0, by omega⟩ = xCoord u) (f₀ : ∀ u : V, ↥(S u))
    (hconst : ∀ {u w_v : V}, T.Adj u w_v → ∀ p ∈ S u, ∀ q ∈ S w_v,
      ⟪p, q⟫_ℝ = ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ)
    (hinner : ∀ {u w_v : V}, T.Adj u w_v → ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ = xCoord u * xCoord w_v) :
    ((Finset.univ.biUnion S) ∪ (Finset.univ : Finset (Fin r)).image
        fun s ↦ pt3D d ((s.1 : ℝ) + ((k + 2 : ℕ) : ℝ)) 0 0).card = (∑ u : V, (S u).card) + r ∧
      (∀ e, 0 < dotProductEdgeWeights T (fun u ↦ (f₀ u).1) e) ∧
      ∏ u : V, (S u).card ≤ labelledDotProductCopyCount T
        ((Finset.univ.biUnion S) ∪ (Finset.univ : Finset (Fin r)).image
          fun s ↦ pt3D d ((s.1 : ℝ) + ((k + 2 : ℕ) : ℝ)) 0 0)
        (dotProductEdgeWeights T (fun u ↦ (f₀ u).1)) := by
  classical
  let E_pad : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin r)).image fun s ↦ pt3D d ((s.1 : ℝ) + ((k + 2 : ℕ) : ℝ)) 0 0
  obtain ⟨hE_raw, hw_pos, hprod_le⟩ := disjoint_fiber_copy_bound T S E_pad
    (fun _ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (hx_inj ((hS_x _ p hp₁).symm.trans (hS_x _ p hp₂))))
    (Finset.disjoint_left.mpr fun p hpS hpP ↦ by
      obtain ⟨u, _, hpu⟩ := Finset.mem_biUnion.mp hpS
      simp only [E_pad, Finset.mem_image, Finset.mem_univ, true_and] at hpP; obtain ⟨s, rfl⟩ := hpP
      have hx1 := hS_x u _ hpu; rw [pt3D_apply_zero (by omega)] at hx1; have hx2 := hx_le u
      have hlt : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (k + 1)
      linarith [show (0 : ℝ) ≤ (s.1 : ℝ) from Nat.cast_nonneg _])
    f₀ hconst fun hadj ↦ by
      rw [hinner hadj]
      exact mul_pos (lt_of_lt_of_le zero_lt_one (hx_pos _)) (lt_of_lt_of_le zero_lt_one (hx_pos _))
  have hE_pad_card : E_pad.card = r := by
    rw [Finset.card_image_of_injective _ fun _ _ heq ↦
      Fin.ext (Nat.cast_injective (add_right_cancel ((ptD_inj hd).mp heq).1))]; simp
  exact ⟨by rw [hE_raw, hE_pad_card], hw_pos, hprod_le⟩

end DisjointFiberHelper

/-! ### 3. Bipartition Column-and-Axis Lower Bound (Proposition 2.6 & Remark 2.8) -/

section BipartitionLowerBound

private lemma exists_major_coloringTwo {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ col : T.Coloring (Fin 2),
      (Finset.univ.filter fun u : V ↦ col u = 1).card ≤
        (Finset.univ.filter fun u : V ↦ col u = 0).card := by
  classical
  let col₀ : T.Coloring (Fin 2) := hT.coloringTwo
  let U₀ := Finset.univ.filter fun u : V ↦ col₀ u = 0
  let U₁ := Finset.univ.filter fun u : V ↦ col₀ u = 1
  by_cases hle : U₁.card ≤ U₀.card
  · exact ⟨col₀, hle⟩
  · let col₁ : T.Coloring (Fin 2) :=
      Coloring.mk (fun u ↦ Equiv.swap (0 : Fin 2) 1 (col₀ u))
        fun hadj ↦ (Equiv.swap (0 : Fin 2) 1).injective.ne (col₀.valid hadj)
    refine ⟨col₁, ?_⟩
    have h0 : (Finset.univ.filter fun u : V ↦ col₁ u = 0) = U₁ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, col₁, U₁, Coloring.mk]
      rcases Fin.exists_fin_two.mp ⟨col₀ u, rfl⟩ with h | h <;> simp [h]
    have h1 : (Finset.univ.filter fun u : V ↦ col₁ u = 1) = U₀ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, col₁, U₀, Coloring.mk]
      rcases Fin.exists_fin_two.mp ⟨col₀ u, rfl⟩ with h | h <;> simp [h]
    rw [h0, h1]; omega

private lemma coloringTwo_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (col : T.Coloring (Fin 2))
    (U Vpart : Finset V)
    (hU : U = Finset.univ.filter fun u : V ↦ col u = 0)
    (hV : Vpart = Finset.univ.filter fun u : V ↦ col u = 1) :
    Disjoint U Vpart ∧ (U ∪ Vpart = Finset.univ) ∧
      U.card + Vpart.card = Nat.card T.edgeSet + 1 := by
  subst hU hV
  have hdisj : Disjoint (Finset.univ.filter fun u : V ↦ col u = 0)
      (Finset.univ.filter fun u : V ↦ col u = 1) :=
    Finset.disjoint_left.mpr fun u hu hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [hu] at hv; exact absurd hv (by decide)
  have hunion : (Finset.univ.filter fun u : V ↦ col u = 0) ∪
      (Finset.univ.filter fun u : V ↦ col u = 1) = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Fin.exists_fin_two.mp ⟨col u, rfl⟩ with h | h <;> simp [h]
  refine ⟨hdisj, hunion, ?_⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    card_vert_eq_card_edgeSet_add_one hT]

private lemma bipartition_column_witness {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (col : T.Coloring (Fin 2))
    {d m r : ℕ} (hd : 2 ≤ d) (hm : 0 < m) :
    let U := Finset.univ.filter fun u : V ↦ col u = 0
    ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
      E.card = U.card * m + (Nat.card T.edgeSet + 1 - U.card) + r ∧
      (∀ e, 0 < w e) ∧
      m ^ U.card ≤ labelledDotProductCopyCount T E w := by
  classical
  set k : ℕ := Nat.card T.edgeSet
  let U : Finset V := Finset.univ.filter fun u ↦ col u = 0
  let Vpart : Finset V := Finset.univ.filter fun u ↦ col u = 1
  obtain ⟨hdisj_UV, hunion_UV, hk_sum⟩ := coloringTwo_split hT col U Vpart rfl rfl
  set k₁ : ℕ := U.card
  set k₂ : ℕ := Vpart.card
  let eU : ↥U ≃ Fin k₁ := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let eV : ↥Vpart ≃ Fin k₂ := Fintype.equivFinOfCardEq (Fintype.card_coe Vpart)
  have h_notU_memV : ∀ {u}, u ∉ U → u ∈ Vpart := fun {u} hu ↦
    (Finset.mem_union.mp (hunion_UV ▸ Finset.mem_univ u)).resolve_left hu
  let xCoord : V → ℝ := fun u ↦
    if hu : u ∈ U then ((eU ⟨u, hu⟩).1 : ℝ) + 1
    else ((eV ⟨u, h_notU_memV hu⟩).1 : ℝ) + ((k₁ + 1 : ℕ) : ℝ)
  have hxCoord_pos : ∀ u, 1 ≤ xCoord u := fun u ↦ by
    by_cases hu : u ∈ U <;> simp only [xCoord, hu, ↓reduceDIte]
    · linarith [show (0 : ℝ) ≤ ((eU ⟨u, hu⟩).1 : ℝ) from Nat.cast_nonneg _]
    · have : (1 : ℝ) ≤ ((k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k₁
      linarith [show (0 : ℝ) ≤ ((eV ⟨u, h_notU_memV hu⟩).1 : ℝ) from Nat.cast_nonneg _]
  have hxCoord_le : ∀ u, xCoord u ≤ (k + 1 : ℕ) := fun u ↦ by
    by_cases hu : u ∈ U <;> simp only [xCoord, hu, ↓reduceDIte]
    · exact_mod_cast (by have := (eU ⟨u, hu⟩).2; omega : (eU ⟨u, hu⟩).1 + 1 ≤ k + 1)
    · exact_mod_cast (by have := (eV ⟨u, h_notU_memV hu⟩).2; omega :
        (eV ⟨u, h_notU_memV hu⟩).1 + (k₁ + 1) ≤ k + 1)
  have hxCoord_inj : Function.Injective xCoord := fun u₁ u₂ heq ↦ by
    by_cases h₁ : u₁ ∈ U <;> by_cases h₂ : u₂ ∈ U <;>
      simp only [xCoord, h₁, h₂, ↓reduceDIte] at heq
    · exact congrArg Subtype.val
        (eU.injective (Fin.ext (Nat.cast_injective (add_right_cancel heq))))
    · have hlt : ((eU ⟨u₁, h₁⟩).1 : ℝ) + 1 < ((k₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_lt_succ (eU ⟨u₁, h₁⟩).2
      linarith [show (0 : ℝ) ≤ ((eV ⟨u₂, h_notU_memV h₂⟩).1 : ℝ) from Nat.cast_nonneg _]
    · have hlt : ((eU ⟨u₂, h₂⟩).1 : ℝ) + 1 < ((k₁ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_lt_succ (eU ⟨u₂, h₂⟩).2
      linarith [show (0 : ℝ) ≤ ((eV ⟨u₁, h_notU_memV h₁⟩).1 : ℝ) from Nat.cast_nonneg _]
    · exact congrArg Subtype.val
        (eV.injective (Fin.ext (Nat.cast_injective (add_right_cancel heq))))
  let S : V → Finset (EuclideanSpace ℝ (Fin d)) := fun u ↦
    if u ∈ U then (Finset.univ : Finset (Fin m)).image fun j ↦ pt3D d (xCoord u) ((j.1 : ℝ) + 1) 0
    else {pt3D d (xCoord u) 0 0}
  have hS_x : ∀ u p, p ∈ S u → p ⟨0, by omega⟩ = xCoord u := fun u p hp ↦ by
    by_cases hu : u ∈ U <;> simp only [S, hu, ↓reduceIte, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hp
    · obtain ⟨j, rfl⟩ := hp; exact pt3D_apply_zero (by omega) _ _ _
    · subst hp; exact pt3D_apply_zero (by omega) _ _ _
  have hS_card_U : ∀ u ∈ U, (S u).card = m := fun u hu ↦ by
    simp only [S, hu, ↓reduceIte]
    rw [Finset.card_image_of_injective _ fun _ _ heq ↦
      Fin.ext (Nat.cast_injective (add_right_cancel ((ptD_inj hd).mp heq).2))]; simp
  have hS_card_V : ∀ u ∉ U, (S u).card = 1 := fun u hu ↦ by simp [S, hu]
  let f₀ : ∀ u : V, ↥(S u) := fun u ↦
    if hu : u ∈ U then ⟨pt3D d (xCoord u) 1 0, by
      simp only [S, hu, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, hm⟩, by simp⟩⟩
    else ⟨pt3D d (xCoord u) 0 0, by simp [S, hu]⟩
  have hadj_U : ∀ {u w_v : V}, T.Adj u w_v → (u ∈ U ↔ w_v ∉ U) := fun {u w_v} hadj ↦ by
    have hcol_ne : col u ≠ col w_v := col.valid hadj
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu hw ↦ hcol_ne (hu.trans hw.symm), fun hw ↦ fin_two_ne_eq hw hcol_ne.symm⟩
  have hinner_S : ∀ {u w_v : V}, T.Adj u w_v → ∀ p ∈ S u, ∀ q ∈ S w_v,
      ⟪p, q⟫_ℝ = xCoord u * xCoord w_v := by
    intro u w_v hadj p hp q hq; by_cases hu : u ∈ U
    · have hw_v := (hadj_U hadj).mp hu
      simp only [S, hu, hw_v, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hp hq
      obtain ⟨_, rfl⟩ := hp; subst hq; rw [inner_ptD hd]; ring
    · have hw_v : w_v ∈ U := not_not.mp ((hadj_U hadj).not.mp hu)
      simp only [S, hu, hw_v, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hp hq
      subst hp; obtain ⟨_, rfl⟩ := hq; rw [inner_ptD hd]; ring
  have hinner_f₀ : ∀ {u w_v : V}, T.Adj u w_v →
      ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ = xCoord u * xCoord w_v := fun hadj ↦
    hinner_S hadj _ (f₀ _).2 _ (f₀ _).2
  have hconst : ∀ {u w_v : V}, T.Adj u w_v → ∀ p ∈ S u, ∀ q ∈ S w_v,
      ⟪p, q⟫_ℝ = ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ := fun hadj p hp q hq ↦
    (hinner_S hadj p hp q hq).trans (hinner_f₀ hadj).symm
  obtain ⟨hE_raw, hw_pos, hprod_le⟩ := bipartite_xCoord_fiber_bound T hd xCoord
    hxCoord_pos hxCoord_le hxCoord_inj S hS_x f₀ hconst hinner_f₀ (r := r)
  have hmemV : ∀ u ∈ Vpart, u ∉ U := fun u hu hU ↦ Finset.disjoint_left.mp hdisj_UV hU hu
  have hsum_S : ∑ u : V, (S u).card = k₁ * m + (k + 1 - k₁) := by
    rw [← hunion_UV, Finset.sum_union hdisj_UV, Finset.sum_congr rfl hS_card_U,
      Finset.sum_congr rfl (fun u hu ↦ hS_card_V u (hmemV u hu)),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    exact congrArg (k₁ * m + ·) (by omega : k₂ = k + 1 - k₁)
  have hprod_S : ∏ u : V, (S u).card = m ^ k₁ := by
    rw [← hunion_UV, Finset.prod_union hdisj_UV, Finset.prod_congr rfl hS_card_U,
      Finset.prod_congr rfl (fun u hu ↦ hS_card_V u (hmemV u hu)),
      Finset.prod_const, Finset.prod_const_one, mul_one]
  refine ⟨(Finset.univ.biUnion S) ∪ (Finset.univ : Finset (Fin r)).image
      fun s ↦ pt3D d ((s.1 : ℝ) + ((k + 2 : ℕ) : ℝ)) 0 0,
    dotProductEdgeWeights T (fun u ↦ (f₀ u).1), ?_, hw_pos, ?_⟩
  · rw [hE_raw, hsum_S]
  · rw [← hprod_S]; exact hprod_le

/-- **Remark 2.8 of `arXiv:2409.09683`**: For any finite tree `T` on `k` edges in `ℝ^d` (`d ≥ 2`),
there exists a bipartition color class `U` with `|U| ≥ (k + 2) / 2` and a constant `c > 0` such
that for every `n ≥ k + 1`, there exist an `n`-point set `E ⊆ ℝ^d` and strictly positive edge
weights `w` realizing at least `c * n ^ |U|` unlabelled copies of `T_w`. -/
theorem SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (U : Finset V) (c : ℝ),
      (Nat.card T.edgeSet + 2) / 2 ≤ U.card ∧ 0 < c ∧
      ∀ n : ℕ, Nat.card T.edgeSet + 1 ≤ n →
        ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
          E.card = n ∧ (∀ e, 0 < w e) ∧
          c * (n : ℝ) ^ U.card ≤ (unlabelledDotProductCopyCount T E w : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set k : ℕ := Nat.card T.edgeSet
  have hV_card : Fintype.card V = k + 1 := card_vert_eq_card_edgeSet_add_one hT
  obtain ⟨col, hcol_le⟩ := exists_major_coloringTwo hT
  let U : Finset V := Finset.univ.filter fun u ↦ col u = 0
  let Vpart : Finset V := Finset.univ.filter fun u ↦ col u = 1
  obtain ⟨_, _, hk_sum⟩ := coloringTwo_split hT col U Vpart rfl rfl
  set k₁ : ℕ := U.card
  set k₂ : ℕ := Vpart.card
  have hk2_le_k1 : k₂ ≤ k₁ := hcol_le
  have hk1_pos : 0 < k₁ := by omega
  let c : ℝ := 1 / (((k + 1).factorial : ℝ) * (((2 * (k + 1) : ℕ) : ℝ) ^ k₁))
  refine ⟨U, c, by omega, by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := (n - k₂) / k₁
  have hm_pos : 0 < m := Nat.div_pos (by omega) hk1_pos
  have hkm_le : k₁ * m + k₂ ≤ n := by
    have h1 : k₁ * m ≤ n - k₂ := Nat.mul_div_le (n - k₂) k₁; omega
  obtain ⟨E, w, hE_card_raw, hw_pos, hm_pow_le_lab⟩ :=
    bipartition_column_witness hT col (r := n - (k₁ * m + (k + 1 - k₁))) hd hm_pos
  have hE_card : E.card = n := by
    have hE_eq : E.card = k₁ * m + (k + 1 - k₁) + (n - (k₁ * m + (k + 1 - k₁))) := hE_card_raw
    rw [hE_eq]; omega
  have hn_le_mul_m : n ≤ 2 * (k + 1) * m := by
    have hrem : n - k₂ < k₁ * (m + 1) := by
      simpa [m, mul_comm] using Nat.lt_mul_div_succ (n - k₂) hk1_pos
    have h1 : n - k₂ ≤ 2 * k₁ * m := le_trans hrem.le
      (by simpa [Nat.mul_assoc, Nat.mul_left_comm] using
        Nat.mul_le_mul_left k₁ (by omega : m + 1 ≤ 2 * m))
    have h2 : k₂ ≤ k₂ * m := Nat.le_mul_of_pos_right k₂ hm_pos
    calc n = (n - k₂) + k₂ := by omega
      _ ≤ 2 * k₁ * m + k₂ * m := add_le_add h1 h2
      _ = (2 * k₁ + k₂) * m := by ring
      _ ≤ 2 * (k + 1) * m := Nat.mul_le_mul_right m (by omega)
  exact ⟨E, w, hE_card, hw_pos,
    unlabelled_pow_bound_of_div T E w hV_card hm_pos hn_le_mul_m hm_pow_le_lab⟩

/-- **Proposition 2.6 of `arXiv:2409.09683`**: For any finite tree `T` on
`k = Nat.card T.edgeSet` edges and ambient dimension `d ≥ 2`, there exists `c > 0` such that for
every `n ≥ k + 1`, there exist an `n`-point set `E ⊆ ℝ^d` and strictly positive dot-product edge
weights `w` realizing at least `c * n ^ ((k + 2) / 2)` unlabelled copies of `T_w`. -/
theorem SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Nat.card T.edgeSet + 1 ≤ n →
      ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
        E.card = n ∧ (∀ e, 0 < w e) ∧
        c * (n : ℝ) ^ ((Nat.card T.edgeSet + 2) / 2) ≤
          (unlabelledDotProductCopyCount T E w : ℝ) := by
  obtain ⟨U, c, hmaj, hc, hbound⟩ :=
    SimpleGraph.exists_repeatedDotProductTree_majorClass_lowerBound T hT hd
  refine ⟨c, hc, fun n hn ↦ ?_⟩; obtain ⟨E, w, hE, hw, hcnt⟩ := hbound n hn
  exact ⟨E, w, hE, hw, le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hmaj) hc.le) hcnt⟩

end BipartitionLowerBound

/-! ### 4. Unit Dot-Product Tree Construction (Proposition 2.7 & Erratum Witness) -/

section UnitDotProductLowerBound

private noncomputable def vecD (d : ℕ) (a : Fin (d - 1) → ℝ) (b : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if hi : i.1 < d - 1 then a ⟨i.1, hi⟩ else b)

private lemma vecD_apply_lt {d : ℕ} (a : Fin (d - 1) → ℝ) (b : ℝ)
    {i : Fin d} (hi : i.1 < d - 1) :
    (vecD d a b) i = a ⟨i.1, hi⟩ := by simp [vecD, hi]

private lemma vecD_apply_last {d : ℕ} (hd : 2 ≤ d) (a : Fin (d - 1) → ℝ) (b : ℝ) :
    (vecD d a b) ⟨d - 1, by omega⟩ = b := by simp [vecD]

private lemma vecD_inj {d : ℕ} (hd : 2 ≤ d) {a₁ a₂ : Fin (d - 1) → ℝ} {b₁ b₂ : ℝ} :
    vecD d a₁ b₁ = vecD d a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  refine ⟨funext fun r ↦ ?_, ?_⟩
  · have hr := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨r.1, by omega⟩) h
    rw [vecD_apply_lt (d := d) _ _ r.2, vecD_apply_lt (d := d) _ _ r.2] at hr; exact hr
  · have hb := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p ⟨d - 1, by omega⟩) h
    rw [vecD_apply_last hd, vecD_apply_last hd] at hb; exact hb

private lemma inner_vecD {d : ℕ} (hd : 2 ≤ d) (c a : Fin (d - 1) → ℝ) (b₁ b₂ : ℝ) :
    ⟪vecD d c b₁, vecD d a b₂⟫_ℝ = (∑ r : Fin (d - 1), c r * a r) + b₁ * b₂ := by
  rw [inner_eq_dotProduct, dotProduct]
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
  have hlast : (vecD d c b₁).ofLp lastIdx * (vecD d a b₂).ofLp lastIdx = b₁ * b₂ := by
    rw [vecD_apply_last hd, vecD_apply_last hd]
  rw [hlast, add_comm]
  congr 1; symm
  refine Finset.sum_bij (fun r _ ↦ (⟨r.1, by omega⟩ : Fin d)) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [lastIdx]; omega), Finset.mem_univ _⟩
  · intro _ _ _ _ heq; exact Fin.ext (Fin.mk.inj heq)
  · intro i hi
    rw [Finset.mem_erase] at hi
    exact ⟨⟨i.1, by have hne : i.1 ≠ d - 1 := fun h ↦ hi.1 (Fin.ext h); omega⟩,
      Finset.mem_univ _, Fin.ext rfl⟩
  · intro r _
    change c r * a r = (vecD d c b₁) ⟨r.1, by omega⟩ * (vecD d a b₂) ⟨r.1, by omega⟩
    rw [vecD_apply_lt (d := d) _ _ r.2, vecD_apply_lt (d := d) _ _ r.2]

/-- The literal first-coordinate set `A = {(q + i)/(d q) : 1 ≤ i ≤ q}` in Section 2.5.2 of
`arXiv:2409.09683`. -/
noncomputable def isPropLiteralA (d q : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Fin q)).image fun i ↦ ((q + i.1 + 1 : ℕ) : ℝ) / ((d * q : ℕ) : ℝ)

/-- The literal last-coordinate set `B = {(q^2 + j)/(d^2 q^2) : 1 ≤ j ≤ q^2}` printed in
line 300 of `arXiv:2409.09683`. -/
noncomputable def isPropLiteralB (d q : ℕ) : Finset ℝ :=
  (Finset.univ : Finset (Fin (q ^ 2))).image
    fun j ↦ ((q ^ 2 + j.1 + 1 : ℕ) : ℝ) / ((d ^ 2 * q ^ 2 : ℕ) : ℝ)

/-- The literal lattice `E = A^{d-1} × B` constructed from `isPropLiteralA` and
`isPropLiteralB`. -/
noncomputable def isPropLiteralE (d q : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Fintype.piFinset fun _ : Fin (d - 1) ↦ isPropLiteralA d q) ×ˢ isPropLiteralB d q).image
    fun ab ↦ WithLp.toLp 2 (fun i : Fin d ↦ if hi : i.1 < d - 1 then ab.1 ⟨i.1, hi⟩ else ab.2)

/-- The dual point set `F = {(-c_1/b, …, -c_{d-1}/b, 1/b) : c_r ∈ A, b ∈ B}` constructed from
`isPropLiteralA` and `isPropLiteralB`. -/
noncomputable def isPropLiteralF (d q : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Fintype.piFinset fun _ : Fin (d - 1) ↦ isPropLiteralA d q) ×ˢ isPropLiteralB d q).image
    fun cb ↦ WithLp.toLp 2
      (fun i : Fin d ↦ if hi : i.1 < d - 1 then -cb.1 ⟨i.1, hi⟩ / cb.2 else 1 / cb.2)

/-- The unit dot-product hyperplane `{x ∈ ℝ^d : ⟪f, x⟫_ℝ = 1}` associated to `f`. -/
def isPropHyperplane {d : ℕ} (f : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪f, x⟫_ℝ = 1}

/-- **Erratum witness for Proposition 2.7 (`dpTree3arxiv.tex`, line 300)**: With the literal range
`B = {(q^2 + j)/(d^2 q^2) : j = 1, …, q^2}`, for every dimension `d ≥ 3` and every `q ≥ 1`, every
point `x ∈ E` has last coordinate at most `2 / d^2`, whereas `∑_{r=1}^{d-1} c_r x_r + b > 1 / d >
2 / d^2` for all `f ∈ F`. Consequently `h_f ∩ E = ∅` and `⟪f, x⟫_ℝ ≠ 1` for every `f ∈ F` and
`x ∈ E`. -/
theorem prop_IS_literal_B_empty_of_three_le_d {d q : ℕ} (hd : 3 ≤ d) (hq : 1 ≤ q) :
    ∀ f ∈ isPropLiteralF d q,
      (isPropHyperplane f ∩ (isPropLiteralE d q : Set _) = ∅) ∧
      (∀ x ∈ isPropLiteralE d q, ⟪f, x⟫_ℝ ≠ 1) := by
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdq_pos : (0 : ℝ) < ((d * q : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact mul_pos hd_pos hq_pos
  have hd2q2_pos : (0 : ℝ) < ((d ^ 2 * q ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; positivity
  have hA_gt : ∀ a ∈ isPropLiteralA d q, 1 / (d : ℝ) < a := by
    intro a ha; simp only [isPropLiteralA, Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha; rw [div_lt_div_iff₀ hd_pos hdq_pos]; push_cast
    nlinarith [show (0 : ℝ) ≤ (i.1 : ℝ) from Nat.cast_nonneg _]
  have hB_bounds : ∀ b ∈ isPropLiteralB d q, 1 / (d : ℝ) ^ 2 < b ∧ b ≤ 2 / (d : ℝ) ^ 2 := by
    intro b hb; simp only [isPropLiteralB, Finset.mem_image, Finset.mem_univ, true_and] at hb
    obtain ⟨j, rfl⟩ := hb
    have hj_le : (j.1 : ℝ) + 1 ≤ (q : ℝ) ^ 2 := by
      have hcast : ((j.1 + 1 : ℕ) : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr j.2
      push_cast at hcast; exact hcast
    refine ⟨?_, ?_⟩
    · rw [div_lt_div_iff₀ (sq_pos_of_pos hd_pos) hd2q2_pos]; push_cast
      nlinarith [sq_pos_of_pos hd_pos, sq_pos_of_pos hq_pos,
        show (0 : ℝ) ≤ (j.1 : ℝ) from Nat.cast_nonneg _]
    · rw [div_le_div_iff₀ hd2q2_pos (sq_pos_of_pos hd_pos)]; push_cast
      nlinarith [sq_pos_of_pos hd_pos]
  have h_ne_one : ∀ f ∈ isPropLiteralF d q, ∀ x ∈ isPropLiteralE d q, ⟪f, x⟫_ℝ ≠ 1 := by
    intro f hf x hx
    simp only [isPropLiteralF, isPropLiteralE, Finset.mem_image, Finset.mem_product,
      Fintype.mem_piFinset] at hf hx
    obtain ⟨⟨c, b⟩, ⟨hcA, hbB⟩, rfl⟩ := hf; obtain ⟨⟨a, b'⟩, ⟨haA, hb'B⟩, rfl⟩ := hx
    change ⟪vecD d (fun r ↦ -c r / b) (1 / b), vecD d a b'⟫_ℝ ≠ 1; rw [inner_vecD hd2]
    obtain ⟨hb_gt, _⟩ := hB_bounds b hbB; obtain ⟨_, hb'_le⟩ := hB_bounds b' hb'B
    have hb_pos : 0 < b := lt_trans (by positivity) hb_gt
    have hsum_gt : ((d - 1 : ℕ) : ℝ) * (1 / (d : ℝ) ^ 2) < ∑ r : Fin (d - 1), c r * a r := by
      calc ((d - 1 : ℕ) : ℝ) * (1 / (d : ℝ) ^ 2) = ∑ _r : Fin (d - 1), 1 / (d : ℝ) ^ 2 := by simp
        _ < ∑ r : Fin (d - 1), c r * a r :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun r _ ↦ by
              calc 1 / (d : ℝ) ^ 2 = (1 / (d : ℝ)) * (1 / (d : ℝ)) := by ring
                _ < c r * a r := mul_lt_mul'' (hA_gt (c r) (hcA r)) (hA_gt (a r) (haA r))
                    (by positivity) (by positivity)
    have hthree : 2 / (d : ℝ) ^ 2 < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have htotal : b' < (∑ r : Fin (d - 1), c r * a r) + b := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)] at hsum_gt
      have h1d : ((d : ℝ) - 1) * (1 / (d : ℝ) ^ 2) + 1 / (d : ℝ) ^ 2 = 1 / (d : ℝ) := by
        field_simp; ring
      linarith
    have hneg : ∑ r : Fin (d - 1), (-c r / b) * a r = -(∑ r : Fin (d - 1), c r * a r) / b := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hneg, show -(∑ r : Fin (d - 1), c r * a r) / b + (1 / b) * b' =
      (b' - ((∑ r : Fin (d - 1), c r * a r) + b)) / b + 1 by field_simp; ring]
    linarith [div_neg_of_neg_of_pos (by linarith : b' - ((∑ r : Fin (d - 1), c r * a r) + b) < 0)
      hb_pos]
  refine fun f hf ↦ ⟨?_, h_ne_one f hf⟩
  ext x; simp only [Set.mem_inter_iff, isPropHyperplane, Set.mem_ofPred_eq, Finset.mem_coe,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h1 hx ↦ h_ne_one f hf x hx h1

private noncomputable def isBCoord (d q j : ℕ) : ℝ :=
  ((q ^ 2 + j + 1 : ℕ) : ℝ) / ((d ^ 2 * q ^ 2 : ℕ) : ℝ)

private lemma isBCoord_inj {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    Function.Injective (isBCoord d q) := fun _ _ heq ↦ by
  have hden : ((d ^ 2 * q ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < d ^ 2 * q ^ 2 := Nat.mul_pos (by positivity) (by positivity)
    exact_mod_cast hpos.ne'
  have hnat : q ^ 2 + _ + 1 = q ^ 2 + _ + 1 := Nat.cast_injective ((div_left_inj₀ hden).mp heq)
  omega

private noncomputable def isACoord (d q i : ℕ) : ℝ :=
  ((q + i + 1 : ℕ) : ℝ) / ((d * q : ℕ) : ℝ)

private lemma isACoord_inj {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    Function.Injective (isACoord d q) := fun _ _ heq ↦ by
  have hden : ((d * q : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < d * q := Nat.mul_pos (by omega) hq; exact_mod_cast hpos.ne'
  have hnat : q + _ + 1 = q + _ + 1 := Nat.cast_injective ((div_left_inj₀ hden).mp heq)
  omega

private lemma isACoord_pos {d q i : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) : 0 < isACoord d q i :=
  div_pos (by exact_mod_cast (by omega : 0 < q + i + 1))
    (by exact_mod_cast Nat.mul_pos (by omega : 0 < d) hq)

private lemma isACoord_le_one {d q i : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) (hi : i < q) :
    isACoord d q i ≤ 1 := by
  unfold isACoord; rw [div_le_one (by exact_mod_cast Nat.mul_pos (by omega : 0 < d) hq)]
  exact_mod_cast (by nlinarith : q + i + 1 ≤ d * q)

private lemma isBCoord_pos (d q j : ℕ) (hd : 2 ≤ d) (hq : 1 ≤ q) : 0 < isBCoord d q j :=
  div_pos (by exact_mod_cast (by omega : 0 < q ^ 2 + j + 1))
    (by exact_mod_cast Nat.mul_pos (by positivity : 0 < d ^ 2) (by positivity : 0 < q ^ 2))

private noncomputable def isLadderFinset (k s d q : ℕ) : Finset ℕ :=
  Finset.Ico (4 * (k - s) * (d - 1) * q ^ 2) (4 * (k + s + 1) * (d - 1) * q ^ 2)

private lemma isLadderFinset_subset_mono {k s₁ s₂ d q : ℕ} (hs : s₁ ≤ s₂) :
    isLadderFinset k s₁ d q ⊆ isLadderFinset k s₂ d q := by
  intro j hj; simp only [isLadderFinset, Finset.mem_Ico] at hj ⊢
  have h1 : 4 * (k - s₂) * (d - 1) * q ^ 2 ≤ 4 * (k - s₁) * (d - 1) * q ^ 2 := by gcongr
  have h2 : 4 * (k + s₁ + 1) * (d - 1) * q ^ 2 ≤ 4 * (k + s₂ + 1) * (d - 1) * q ^ 2 := by gcongr
  exact ⟨le_trans h1 hj.1, lt_of_lt_of_le hj.2 h2⟩

private noncomputable def isSetE (d k s q : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Fintype.piFinset fun _ : Fin (d - 1) ↦ (Finset.univ : Finset (Fin q))) ×ˢ
      isLadderFinset k s d q).image
    fun ij ↦ vecD d (fun r ↦ isACoord d q (ij.1 r).1) (isBCoord d q ij.2)

private noncomputable def isSetF (d k s q : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((Fintype.piFinset fun _ : Fin (d - 1) ↦ (Finset.univ : Finset (Fin q))) ×ˢ
      isLadderFinset k s d q).image
    fun ij ↦
      let b := isBCoord d q ij.2
      vecD d (fun r ↦ -isACoord d q (ij.1 r).1 / b) (1 / b)

private lemma isSetE_card {d : ℕ} (hd : 2 ≤ d) {k s q : ℕ} (hq : 1 ≤ q) :
    (isSetE d k s q).card = (isLadderFinset k s d q).card * q ^ (d - 1) := by
  rw [isSetE, Finset.card_image_of_injective _ fun _ _ heq ↦ by
    obtain ⟨ha, hb⟩ := (vecD_inj hd).mp heq
    exact Prod.ext (funext fun r ↦ Fin.ext (isACoord_inj hd hq (congrFun ha r)))
      (isBCoord_inj hd hq hb)]
  simp [mul_comm]

private lemma isSetF_card {d : ℕ} (hd : 2 ≤ d) {k s q : ℕ} (hq : 1 ≤ q) :
    (isSetF d k s q).card = (isLadderFinset k s d q).card * q ^ (d - 1) := by
  rw [isSetF, Finset.card_image_of_injective _ fun ⟨_, j₁⟩ ⟨_, j₂⟩ heq ↦ by
    obtain ⟨ha, hb⟩ := (vecD_inj hd).mp heq
    have hb2 : 0 < isBCoord d q j₂ := isBCoord_pos d q j₂ hd hq
    have hbeq : isBCoord d q j₁ = isBCoord d q j₂ := by
      simpa only [one_div, inv_inv] using congrArg Inv.inv hb
    refine Prod.ext (funext fun r ↦ Fin.ext (isACoord_inj hd hq ?_)) (isBCoord_inj hd hq hbeq)
    have hr := congrFun ha r; dsimp only at hr; rw [hbeq] at hr
    have := (div_left_inj₀ hb2.ne').mp hr; linarith]
  simp [mul_comm]

private lemma isSetE_subset_mono {d k s₁ s₂ q : ℕ} (hs : s₁ ≤ s₂) :
    isSetE d k s₁ q ⊆ isSetE d k s₂ q :=
  Finset.image_subset_image (Finset.product_subset_product_right (isLadderFinset_subset_mono hs))

private lemma isSetF_subset_mono {d k s₁ s₂ q : ℕ} (hs : s₁ ≤ s₂) :
    isSetF d k s₁ q ⊆ isSetF d k s₂ q :=
  Finset.image_subset_image (Finset.product_subset_product_right (isLadderFinset_subset_mono hs))

private lemma disjoint_isSetE_isSetF {d : ℕ} (hd : 2 ≤ d) {k s₁ s₂ q : ℕ} (hq : 1 ≤ q) :
    Disjoint (isSetE d k s₁ q) (isSetF d k s₂ q) := by
  rw [Finset.disjoint_left]; intro p hpE hpF
  simp only [isSetE, isSetF, Finset.mem_image, Finset.mem_product] at hpE hpF
  obtain ⟨⟨i₁, _⟩, _, rfl⟩ := hpE; obtain ⟨⟨i₂, j₂⟩, _, heq⟩ := hpF
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) heq
  rw [vecD_apply_lt (d := d) _ _ (show (0 : ℕ) < d - 1 by omega),
    vecD_apply_lt (d := d) _ _ (show (0 : ℕ) < d - 1 by omega)] at h0
  have ha1 : 0 < isACoord d q (i₁ ⟨0, by omega⟩).1 := isACoord_pos hd hq
  have hneg : -isACoord d q (i₂ ⟨0, by omega⟩).1 / isBCoord d q j₂ < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (isACoord_pos hd hq)) (isBCoord_pos d q j₂ hd hq)
  linarith

private lemma sum_prod_bounds {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (i m : Fin (d - 1) → Fin q) :
    1 ≤ ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1) ∧
    ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1) ≤ 4 * (d - 1) * q ^ 2 := by
  have hterm : ∀ r : Fin (d - 1),
      1 ≤ (q + (i r).1 + 1) * (q + (m r).1 + 1) ∧
      (q + (i r).1 + 1) * (q + (m r).1 + 1) ≤ 4 * q ^ 2 := fun r ↦
    ⟨by nlinarith [(i r).2, (m r).2], by nlinarith [(i r).2, (m r).2]⟩
  refine ⟨?_, ?_⟩
  · calc 1 ≤ d - 1 := by omega
      _ = ∑ _r : Fin (d - 1), 1 := by simp
      _ ≤ ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1) :=
          Finset.sum_le_sum fun r _ ↦ (hterm r).1
  · calc ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1)
          ≤ ∑ _r : Fin (d - 1), 4 * q ^ 2 := Finset.sum_le_sum fun r _ ↦ (hterm r).2
      _ = 4 * (d - 1) * q ^ 2 := by simp [mul_comm, mul_left_comm]

private lemma sum_isACoord_mul_eq {d q : ℕ} (i m : Fin (d - 1) → Fin q) (b : ℝ) :
    ∑ r : Fin (d - 1), (-isACoord d q (i r).1 / b) * isACoord d q (m r).1 =
      -((∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1) : ℕ) : ℝ) /
        ((d ^ 2 * q ^ 2 : ℕ) : ℝ) / b := by
  have hterm_eq : ∀ r : Fin (d - 1),
      (-isACoord d q (i r).1 / b) * isACoord d q (m r).1 =
        -(((q + (i r).1 + 1) * (q + (m r).1 + 1) : ℕ) : ℝ) /
          ((d ^ 2 * q ^ 2 : ℕ) : ℝ) / b := fun r ↦ by unfold isACoord; push_cast; ring
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm_eq r), ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  congr 2; push_cast; rfl

private lemma isSetF_neighbors_in_isSetE {d : ℕ} (hd : 2 ≤ d) {k s q : ℕ} (hq : 1 ≤ q)
    {f : EuclideanSpace ℝ (Fin d)} (hf : f ∈ isSetF d k s q) :
    q ^ (d - 1) ≤ ((isSetE d k (s + 1) q).filter fun e ↦ ⟪f, e⟫_ℝ = 1).card := by
  simp only [isSetF, Finset.mem_image, Finset.mem_product] at hf
  obtain ⟨⟨i, j⟩, ⟨_, hj⟩, rfl⟩ := hf; simp only [isLadderFinset, Finset.mem_Ico] at hj
  let candE : (Fin (d - 1) → Fin q) → EuclideanSpace ℝ (Fin d) := fun m ↦
    let S_im := ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1)
    vecD d (fun r ↦ isACoord d q (m r).1) (isBCoord d q (j + S_im))
  rw [← (by simp : (Finset.univ : Finset (Fin (d - 1) → Fin q)).card = q ^ (d - 1))]
  refine Finset.card_le_card_of_injOn candE (fun m _ ↦ ?_) fun _ _ _ _ heq ↦ by
    obtain ⟨ha, _⟩ := (vecD_inj hd).mp heq
    funext r; exact Fin.ext (isACoord_inj hd hq (congrFun ha r))
  set S_im := ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1)
  obtain ⟨_, hS_hi⟩ := sum_prod_bounds hd hq i m
  rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, ?_⟩
  · simp only [isSetE, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_univ, implies_true, true_and, isLadderFinset, Finset.mem_Ico]
    refine ⟨⟨m, j + S_im⟩, ⟨?_, ?_⟩, rfl⟩
    · have : 4 * (k - (s + 1)) * (d - 1) * q ^ 2 ≤ 4 * (k - s) * (d - 1) * q ^ 2 := by gcongr; omega
      omega
    · have : 4 * (k + s + 1) * (d - 1) * q ^ 2 + 4 * (d - 1) * q ^ 2 =
          4 * (k + (s + 1) + 1) * (d - 1) * q ^ 2 := by ring
      omega
  · dsimp only [candE]; rw [inner_vecD hd, sum_isACoord_mul_eq]; unfold isBCoord
    have hd2q2_ne : ((d ^ 2 * q ^ 2 : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < d ^ 2 * q ^ 2 := Nat.mul_pos (by positivity) (by positivity)
      exact_mod_cast hpos.ne'
    have hnum_ne : ((q ^ 2 + j + 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < q ^ 2 + j + 1 := by omega
      exact_mod_cast hpos.ne'
    have hnum_add : ((q ^ 2 + (j + S_im) + 1 : ℕ) : ℝ) =
        ((q ^ 2 + j + 1 : ℕ) : ℝ) + (S_im : ℝ) := by push_cast; ring
    rw [hnum_add]; field_simp; ring

private lemma isSetE_neighbors_in_isSetF {d : ℕ} (hd : 2 ≤ d) {k s q : ℕ}
    (hs : s < k) (hq : 1 ≤ q)
    {e : EuclideanSpace ℝ (Fin d)} (he : e ∈ isSetE d k s q) :
    q ^ (d - 1) ≤ ((isSetF d k (s + 1) q).filter fun f ↦ ⟪e, f⟫_ℝ = 1).card := by
  simp only [isSetE, Finset.mem_image, Finset.mem_product] at he
  obtain ⟨⟨m, j'⟩, ⟨_, hj'⟩, rfl⟩ := he; simp only [isLadderFinset, Finset.mem_Ico] at hj'
  let candF : (Fin (d - 1) → Fin q) → EuclideanSpace ℝ (Fin d) := fun i ↦
    let S_im := ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1)
    let b := isBCoord d q (j' - S_im)
    vecD d (fun r ↦ -isACoord d q (i r).1 / b) (1 / b)
  rw [← (by simp : (Finset.univ : Finset (Fin (d - 1) → Fin q)).card = q ^ (d - 1))]
  refine Finset.card_le_card_of_injOn candF (fun i _ ↦ ?_) fun i₁ _ i₂ _ heq ↦ by
    obtain ⟨ha, hb⟩ := (vecD_inj hd).mp heq
    have hb2 : 0 < isBCoord d q (j' - ∑ r, (q + (i₂ r).1 + 1) * (q + (m r).1 + 1)) :=
      isBCoord_pos d q _ hd hq
    have hbeq : isBCoord d q (j' - ∑ r, (q + (i₁ r).1 + 1) * (q + (m r).1 + 1)) =
        isBCoord d q (j' - ∑ r, (q + (i₂ r).1 + 1) * (q + (m r).1 + 1)) := by
      simpa only [one_div, inv_inv] using congrArg Inv.inv hb
    funext r; have hr := congrFun ha r; rw [hbeq] at hr
    exact Fin.ext (isACoord_inj hd hq (by have := (div_left_inj₀ hb2.ne').mp hr; linarith))
  set S_im := ∑ r : Fin (d - 1), (q + (i r).1 + 1) * (q + (m r).1 + 1)
  obtain ⟨_, hS_hi⟩ := sum_prod_bounds hd hq i m
  have hS_le_j' : S_im ≤ j' := by
    have h4 : 4 * (d - 1) * q ^ 2 ≤ 4 * (k - s) * (d - 1) * q ^ 2 := by
      nlinarith [show 1 ≤ k - s by omega]
    omega
  rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨?_, ?_⟩
  · simp only [isSetF, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_univ, implies_true, true_and, isLadderFinset, Finset.mem_Ico]
    refine ⟨⟨i, j' - S_im⟩, ⟨?_, ?_⟩, rfl⟩
    · have hstep : 4 * (k - s) * (d - 1) * q ^ 2 =
          4 * (k - (s + 1)) * (d - 1) * q ^ 2 + 4 * (d - 1) * q ^ 2 := by
        rw [show k - s = (k - (s + 1)) + 1 by omega]; ring
      omega
    · have : 4 * (k + s + 1) * (d - 1) * q ^ 2 ≤ 4 * (k + (s + 1) + 1) * (d - 1) * q ^ 2 := by
        gcongr; omega
      omega
  · dsimp only [candF]; rw [inner_vecD hd]
    have hcomm : ∀ r : Fin (d - 1),
        isACoord d q (m r).1 * (-isACoord d q (i r).1 / isBCoord d q (j' - S_im)) =
          (-isACoord d q (i r).1 / isBCoord d q (j' - S_im)) * isACoord d q (m r).1 :=
      fun _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl (fun r _ ↦ hcomm r), sum_isACoord_mul_eq]; unfold isBCoord
    have hd2q2_ne : ((d ^ 2 * q ^ 2 : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < d ^ 2 * q ^ 2 := Nat.mul_pos (by positivity) (by positivity)
      exact_mod_cast hpos.ne'
    have hnum_ne : ((q ^ 2 + (j' - S_im) + 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos : 0 < q ^ 2 + (j' - S_im) + 1 := by omega
      exact_mod_cast hpos.ne'
    have hnum_sub : ((q ^ 2 + (j' - S_im) + 1 : ℕ) : ℝ) + (S_im : ℝ) =
        ((q ^ 2 + j' + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q ^ 2 + (j' - S_im) + 1 + S_im = q ^ 2 + j' + 1)
    dsimp only [S_im] at hnum_sub ⊢; field_simp; linarith [hnum_sub]

private lemma unit_dot_product_witness {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d q r : ℕ} (hd : 2 ≤ d)
    (hq : 2 * Nat.card T.edgeSet + 2 ≤ q) :
    let k := Nat.card T.edgeSet
    ∃ E : Finset (EuclideanSpace ℝ (Fin d)),
      E.card = 8 * (2 * k + 1) * (d - 1) * q ^ (d + 1) + r ∧
      q ^ (d + 1) * (q ^ (d - 1) / 2) ^ k ≤ labelledDotProductCopyCount T E (fun _ ↦ 1) := by
  classical
  set k : ℕ := Nat.card T.edgeSet
  have hq_pos : 1 ≤ q := by omega
  generalize hcol_def : hT.coloringTwo = col
  obtain ⟨v, parent, hparent⟩ := SimpleGraph.IsTree.exists_sequential_ordering hT
  let S : V → Finset (EuclideanSpace ℝ (Fin d)) := fun u ↦
    if col u = col (v 0) then isSetF d k (v.symm u).1 q else isSetE d k (v.symm u).1 q
  let E_pad : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ : Finset (Fin r)).image fun t ↦ vecD d (fun _ ↦ (t.1 : ℝ) + 2) 0
  let E : Finset (EuclideanSpace ℝ (Fin d)) := (isSetE d k k q ∪ isSetF d k k q) ∪ E_pad
  have hdisj_EF : Disjoint (isSetE d k k q) (isSetF d k k q) := disjoint_isSetE_isSetF hd hq_pos
  have hdisj_EF_pad : Disjoint (isSetE d k k q ∪ isSetF d k k q) E_pad := by
    rw [Finset.disjoint_left]; intro p hpEF hpP
    simp only [E_pad, Finset.mem_image, Finset.mem_univ, true_and] at hpP; obtain ⟨t, rfl⟩ := hpP
    have hx_pad : (vecD d (fun _ : Fin (d - 1) ↦ (t.1 : ℝ) + 2) 0) ⟨0, by omega⟩ =
        (t.1 : ℝ) + 2 := vecD_apply_lt (d := d) _ _ (show (0 : ℕ) < d - 1 by omega)
    rcases Finset.mem_union.mp hpEF with hpE | hpF
    · simp only [isSetE, Finset.mem_image, Finset.mem_product] at hpE
      obtain ⟨⟨i, _⟩, _, heq⟩ := hpE
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) heq
      rw [vecD_apply_lt (d := d) _ _ (show (0 : ℕ) < d - 1 by omega), hx_pad] at h0
      linarith [isACoord_le_one hd hq_pos (i ⟨0, by omega⟩).2,
        show (0 : ℝ) ≤ (t.1 : ℝ) from Nat.cast_nonneg _]
    · simp only [isSetF, Finset.mem_image, Finset.mem_product] at hpF
      obtain ⟨⟨i, j⟩, _, heq⟩ := hpF
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, by omega⟩) heq
      rw [vecD_apply_lt (d := d) _ _ (show (0 : ℕ) < d - 1 by omega), hx_pad] at h0
      have hneg : -isACoord d q (i ⟨0, by omega⟩).1 / isBCoord d q j < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (isACoord_pos hd hq_pos))
          (isBCoord_pos d q j hd hq_pos)
      linarith [show (0 : ℝ) ≤ (t.1 : ℝ) from Nat.cast_nonneg _]
  have hE_pad_card : E_pad.card = r := by
    rw [Finset.card_image_of_injective _ fun t₁ t₂ heq ↦ by
      obtain ⟨ha, _⟩ := (vecD_inj hd).mp heq
      exact Fin.ext (Nat.cast_injective (add_right_cancel (congrFun ha ⟨0, by omega⟩)))]
    simp
  have hladder_k : (isLadderFinset k k d q).card = 4 * (2 * k + 1) * (d - 1) * q ^ 2 := by
    rw [isLadderFinset, Nat.card_Ico]
    simp only [Nat.sub_self, mul_zero, zero_mul, Nat.sub_zero]; ring
  have hpow_d : q ^ 2 * q ^ (d - 1) = q ^ (d + 1) := by rw [← pow_add]; congr 1; omega
  have hE_card : E.card = 8 * (2 * k + 1) * (d - 1) * q ^ (d + 1) + r := by
    rw [Finset.card_union_of_disjoint hdisj_EF_pad, Finset.card_union_of_disjoint hdisj_EF,
      isSetE_card hd hq_pos, isSetF_card hd hq_pos, hladder_k, hE_pad_card, ← hpow_d]; ring
  have hS_sub_E : ∀ u, S u ⊆ E := fun u ↦ by
    refine Finset.Subset.trans ?_ Finset.subset_union_left
    have hs_le : (v.symm u).1 ≤ k := Nat.lt_succ_iff.mp (v.symm u).2
    dsimp only [S]; by_cases hcol : col u = col (v 0)
    · simp only [hcol, ↓reduceIte]; exact (isSetF_subset_mono hs_le).trans Finset.subset_union_right
    · simp only [hcol, ↓reduceIte]; exact (isSetE_subset_mono hs_le).trans Finset.subset_union_left
  let D : ℕ := q ^ (d - 1) / 2
  have hq_le_pow : q ≤ q ^ (d - 1) := Nat.le_self_pow (by omega : d - 1 ≠ 0) q
  have hD_slack : D + k ≤ q ^ (d - 1) := by omega
  have hdeg : ∀ (m : Fin k) (x : EuclideanSpace ℝ (Fin d)), x ∈ S (v (parent m)) →
      D + (m.1 + 1) ≤ ((S (v m.succ)).filter fun y ↦ ⟪x, y⟫_ℝ = 1).card := by
    intro m x hx; obtain ⟨_, hadj_p, _⟩ := hparent m
    have hidx_p : (v.symm (v (parent m))).1 = (parent m).1 :=
      congrArg Fin.val (v.symm_apply_apply (parent m))
    have hidx_s : (v.symm (v m.succ)).1 = m.1 + 1 := congrArg Fin.val (v.symm_apply_apply m.succ)
    have hcol_ne : col (v (parent m)) ≠ col (v m.succ) := col.valid hadj_p
    have hbound_q : q ^ (d - 1) ≤ ((S (v m.succ)).filter fun y ↦ ⟪x, y⟫_ℝ = 1).card := by
      by_cases hcol_p : col (v (parent m)) = col (v 0)
      · have hcol_s : col (v m.succ) ≠ col (v 0) := fun h ↦ hcol_ne (hcol_p.trans h.symm)
        have hxF : x ∈ isSetF d k (parent m).1 q := by
          dsimp only [S] at hx; rwa [hidx_p, ite_eq_left_iff.mpr fun h ↦ absurd hcol_p h] at hx
        have hS_s : S (v m.succ) = isSetE d k (m.1 + 1) q := by
          dsimp only [S]; rw [hidx_s]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcol_s
        rw [hS_s]; exact isSetF_neighbors_in_isSetE hd hq_pos (isSetF_subset_mono (by omega) hxF)
      · have hcol_s : col (v m.succ) = col (v 0) := fin_two_ne_eq hcol_p hcol_ne
        have hxE : x ∈ isSetE d k (parent m).1 q := by
          dsimp only [S] at hx; rwa [hidx_p, ite_eq_right_iff.mpr fun h ↦ absurd h hcol_p] at hx
        have hS_s : S (v m.succ) = isSetF d k (m.1 + 1) q := by
          dsimp only [S]; rw [hidx_s]; exact ite_eq_left_iff.mpr fun h ↦ absurd hcol_s h
        rw [hS_s]
        exact isSetE_neighbors_in_isSetF hd m.2 hq_pos (isSetE_subset_mono (by omega) hxE)
    omega
  have hseq := SimpleGraph.IsTree.card_sequential_embeddings_ge hT v parent hparent S
    (fun _ _ x y ↦ ⟪x, y⟫_ℝ = 1) (fun _ _ x y h ↦ by rw [real_inner_comm]; exact h) D hdeg
  have hS0_card : q ^ (d + 1) ≤ (S (v 0)).card := by
    have hS0 : S (v 0) = isSetF d k 0 q := by
      dsimp only [S]; rw [congrArg Fin.val (v.symm_apply_apply 0)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hdiff : 4 * (k + 0 + 1) * (d - 1) * q ^ 2 - 4 * (k - 0) * (d - 1) * q ^ 2 =
        4 * (d - 1) * q ^ 2 := by
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [show 4 * (k + 1) * (d - 1) * q ^ 2 =
        4 * (d - 1) * q ^ 2 + 4 * k * (d - 1) * q ^ 2 by ring]
      exact Nat.add_sub_cancel_right _ _
    rw [hS0, isSetF_card hd hq_pos, isLadderFinset, Nat.card_Ico, hdiff]
    calc q ^ (d + 1) = 1 * (q ^ 2 * q ^ (d - 1)) := by rw [one_mul, hpow_d]
      _ ≤ (4 * (d - 1)) * (q ^ 2 * q ^ (d - 1)) :=
          Nat.mul_le_mul_right _ (by omega : 1 ≤ 4 * (d - 1))
      _ = 4 * (d - 1) * q ^ 2 * q ^ (d - 1) := by ring
  let RealSubtype := {g : V → EuclideanSpace ℝ (Fin d) // IsDotProductRealization T E (fun _ ↦ 1) g}
  let toReal : {g : V → EuclideanSpace ℝ (Fin d) // Function.Injective g ∧ (∀ u, g u ∈ S u) ∧
      (∀ u w, T.Adj u w → ⟪g u, g w⟫_ℝ = 1)} → RealSubtype :=
    fun g ↦ ⟨g.1, (isDotProductRealization_iff T E (fun _ ↦ 1) g.1).mpr
      ⟨g.2.1, fun u ↦ hS_sub_E u (g.2.2.1 u), by
        ext ⟨e, he⟩; induction e using Sym2.ind with | _ u w_v
        rw [dotProductEdgeWeights_mk]; exact g.2.2.2 u w_v ((mem_edgeSet _).mp he)⟩⟩
  have htoReal_inj : Function.Injective toReal := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : RealSubtype → V → EuclideanSpace ℝ (Fin d)) h)
  refine ⟨E, hE_card, ?_⟩
  rw [labelledDotProductCopyCount_eq_natCard]
  calc q ^ (d + 1) * D ^ k ≤ (S (v 0)).card * D ^ k := Nat.mul_le_mul_right _ hS0_card
    _ ≤ Nat.card {g : V → EuclideanSpace ℝ (Fin d) // Function.Injective g ∧ (∀ u, g u ∈ S u) ∧
          (∀ u w, T.Adj u w → ⟪g u, g w⟫_ℝ = 1)} := hseq
    _ ≤ Nat.card RealSubtype := @Nat.card_le_card_of_injective _ _
          (finite_tree_realizations T E (fun _ ↦ 1)) _ htoReal_inj

/-- **Proposition 2.7 of `arXiv:2409.09683` (repaired construction)**: For any
finite tree `T` on `k = Nat.card T.edgeSet` edges and ambient dimension `d ≥ 2`, there exist
`c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, there exists an `n`-point set `E ⊆ ℝ^d`
realizing at least `c * n ^ (1 + k(d - 1)/(d + 1))` unlabelled copies of `T` with all dot-product
edge weights equal to `1`. -/
theorem SimpleGraph.exists_unitDotProductTree_lowerBound {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ E : Finset (EuclideanSpace ℝ (Fin d)),
        E.card = n ∧
        c * (n : ℝ) ^ (1 + ((Nat.card T.edgeSet : ℝ) * ((d : ℝ) - 1)) / ((d : ℝ) + 1)) ≤
          (unlabelledDotProductCopyCount T E (fun _ ↦ 1) : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set k : ℕ := Nat.card T.edgeSet
  have hV_card : Fintype.card V = k + 1 := card_vert_eq_card_edgeSet_add_one hT
  set C₀ : ℕ := 8 * (2 * k + 1) * (d - 1) + 1
  set q₀ : ℕ := 2 * k + 2
  let α : ℝ := 1 + ((k : ℝ) * ((d : ℝ) - 1)) / ((d : ℝ) + 1)
  have hα_nonneg : 0 ≤ α := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    dsimp [α]; positivity
  let scale : ℝ := ((C₀ * 2 ^ (d + 1) : ℕ) : ℝ) ^ α
  refine ⟨1 / (((k + 1).factorial : ℝ) * (3 : ℝ) ^ k * scale), max (k + 1) (C₀ * q₀ ^ (d + 1)),
    by positivity, fun n hn ↦ ?_⟩
  let candQ : Finset ℕ := (Finset.range (n + 1)).filter fun q ↦ C₀ * q ^ (d + 1) ≤ n
  have hq₀_mem : q₀ ∈ candQ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by
      have := Nat.le_self_pow (by omega : d + 1 ≠ 0) q₀
      have := Nat.le_mul_of_pos_left (q₀ ^ (d + 1)) (by positivity : 0 < C₀)
      have := le_max_right (k + 1) (C₀ * q₀ ^ (d + 1)); omega), le_trans (le_max_right _ _) hn⟩
  set q : ℕ := candQ.max' ⟨q₀, hq₀_mem⟩
  have hq_bound : C₀ * q ^ (d + 1) ≤ n := (Finset.mem_filter.mp (Finset.max'_mem candQ _)).2
  have hq₀_le_q : q₀ ≤ q := Finset.le_max' candQ q₀ hq₀_mem
  have hq_lt_n : q < n := by
    have hC_ge : 9 ≤ C₀ := by
      have : 1 ≤ (2 * k + 1) * (d - 1) := Nat.mul_pos (by omega) (by omega)
      dsimp only [C₀]; nlinarith
    have := Nat.mul_le_mul hC_ge (Nat.le_self_pow (by omega : d + 1 ≠ 0) q); omega
  have hn_le_q : n ≤ (C₀ * 2 ^ (d + 1)) * q ^ (d + 1) := by
    have hn_lt : n < C₀ * (q + 1) ^ (d + 1) := by
      by_contra hle; push Not at hle
      have := Finset.le_max' candQ (q + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩); omega
    calc n ≤ C₀ * (q + 1) ^ (d + 1) := le_of_lt hn_lt
      _ ≤ C₀ * (2 * q) ^ (d + 1) := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) (d + 1))
      _ = (C₀ * 2 ^ (d + 1)) * q ^ (d + 1) := by rw [Nat.mul_pow, mul_assoc]
  have hbase_le_n : 8 * (2 * k + 1) * (d - 1) * q ^ (d + 1) ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hq_bound
  obtain ⟨E, hE_card_raw, hcount_nat⟩ :=
    unit_dot_product_witness hT hd hq₀_le_q (r := n - 8 * (2 * k + 1) * (d - 1) * q ^ (d + 1))
  have hlab_le_unlab :=
    labelledDotProductCopyCount_le_factorial_mul_unlabelledDotProductCopyCount T E (fun _ ↦ 1)
  rw [hV_card] at hlab_le_unlab
  have hpow_three : (q : ℝ) ^ (d - 1) ≤ 3 * ((q ^ (d - 1) / 2 : ℕ) : ℝ) := by
    have hge2 : 2 ≤ q ^ (d - 1) :=
      le_trans (by omega : 2 ≤ q) (Nat.le_self_pow (by omega : d - 1 ≠ 0) q)
    exact_mod_cast (by omega : q ^ (d - 1) ≤ 3 * (q ^ (d - 1) / 2))
  have hrpow_eq : ((q : ℝ) ^ (d + 1)) ^ α = (q : ℝ) ^ (d + 1) * ((q : ℝ) ^ (d - 1)) ^ k := by
    rw [← Real.rpow_natCast (q : ℝ) (d + 1), ← Real.rpow_mul (Nat.cast_nonneg q)]
    have hexp : ((d + 1 : ℕ) : ℝ) * α = ((d + 1 + (d - 1) * k : ℕ) : ℝ) := by
      dsimp [α]; have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith [show (0 : ℝ) < (d : ℝ) by positivity]
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ d)]; field_simp; ring
    rw [hexp, Real.rpow_natCast, pow_add, pow_mul, Real.rpow_natCast]
  have hn_rpow : (n : ℝ) ^ α ≤ scale * ((q : ℝ) ^ (d + 1) * ((q : ℝ) ^ (d - 1)) ^ k) := by
    calc (n : ℝ) ^ α ≤ (((C₀ * 2 ^ (d + 1) : ℕ) : ℝ) * (q : ℝ) ^ (d + 1)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_le_q) hα_nonneg
      _ = scale * ((q : ℝ) ^ (d + 1)) ^ α := Real.mul_rpow (by positivity) (by positivity)
      _ = scale * ((q : ℝ) ^ (d + 1) * ((q : ℝ) ^ (d - 1)) ^ k) := by rw [hrpow_eq]
  have hcount_real : (q : ℝ) ^ (d + 1) * (((q ^ (d - 1) / 2 : ℕ) : ℝ) ^ k) ≤
      ((k + 1).factorial : ℝ) * (unlabelledDotProductCopyCount T E (fun _ ↦ 1) : ℝ) := by
    exact_mod_cast le_trans hcount_nat hlab_le_unlab
  have hden_pos : 0 < ((k + 1).factorial : ℝ) * (3 : ℝ) ^ k * scale := by positivity
  refine ⟨E, hE_card_raw.trans (Nat.add_sub_of_le hbase_le_n), ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden_pos]
  calc (n : ℝ) ^ α ≤ scale * ((q : ℝ) ^ (d + 1) * ((q : ℝ) ^ (d - 1)) ^ k) := hn_rpow
    _ ≤ scale * ((q : ℝ) ^ (d + 1) * ((3 : ℝ) ^ k * (((q ^ (d - 1) / 2 : ℕ) : ℝ) ^ k))) := by
          gcongr; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpow_three k
    _ ≤ (3 : ℝ) ^ k * scale *
          (((k + 1).factorial : ℝ) * (unlabelledDotProductCopyCount T E (fun _ ↦ 1) : ℝ)) := by
        rw [show scale * ((q : ℝ) ^ (d + 1) * ((3 : ℝ) ^ k * (((q ^ (d - 1) / 2 : ℕ) : ℝ) ^ k))) =
          (3 : ℝ) ^ k * scale * ((q : ℝ) ^ (d + 1) * (((q ^ (d - 1) / 2 : ℕ) : ℝ) ^ k)) by ring]
        gcongr
    _ = (unlabelledDotProductCopyCount T E (fun _ ↦ 1) : ℝ) *
          (((k + 1).factorial : ℝ) * (3 : ℝ) ^ k * scale) := by ring

end UnitDotProductLowerBound

/-! ### 5. Three-Dimensional Orthogonal-Line Construction (Remark 2.9) -/

section ThreeDimLines

private lemma threeDim_lines_witness {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {d n : ℕ} (hd : 3 ≤ d)
    (hn : Nat.card T.edgeSet + 1 ≤ n) :
    let k := Nat.card T.edgeSet
    let c : ℝ := 1 / (((k + 1).factorial : ℝ) * (((2 * (k + 1) : ℕ) : ℝ) ^ (k + 1)))
    ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
      E.card = n ∧ (∀ e, 0 < w e) ∧
      c * (n : ℝ) ^ (k + 1) ≤ (unlabelledDotProductCopyCount T E w : ℝ) ∧
      c * (n : ℝ) ^ k ≤ (unlabelledDotProductCopyCount T E w : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set k : ℕ := Nat.card T.edgeSet
  have hV_card : Fintype.card V = k + 1 := card_vert_eq_card_edgeSet_add_one hT
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  let eV : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hV_card
  let xCoord : V → ℝ := fun u ↦ ((eV u).1 : ℝ) + 1
  have hxCoord_pos : ∀ u, 1 ≤ xCoord u := fun u ↦ by
    dsimp [xCoord]; linarith [show (0 : ℝ) ≤ ((eV u).1 : ℝ) from Nat.cast_nonneg _]
  have hxCoord_le : ∀ u, xCoord u ≤ (k + 1 : ℕ) := fun u ↦ by
    dsimp [xCoord]; exact_mod_cast (by have := (eV u).2; omega : (eV u).1 + 1 ≤ k + 1)
  have hxCoord_inj : Function.Injective xCoord := fun _ _ heq ↦
    eV.injective (Fin.ext (Nat.cast_injective (add_right_cancel heq)))
  let M : ℕ := n / (k + 1)
  have hM_pos : 0 < M := Nat.div_pos hn (Nat.succ_pos k)
  let r : ℕ := n - (k + 1) * M
  have hM_mul_le : (k + 1) * M ≤ n := Nat.mul_div_le n (k + 1)
  let S : V → Finset (EuclideanSpace ℝ (Fin d)) := fun u ↦
    if col u = 0 then
      (Finset.univ : Finset (Fin M)).image fun j ↦ pt3D d (xCoord u) ((j.1 : ℝ) + 1) 0
    else (Finset.univ : Finset (Fin M)).image fun j ↦ pt3D d (xCoord u) 0 ((j.1 : ℝ) + 1)
  have hS_x : ∀ u p, p ∈ S u → p ⟨0, by omega⟩ = xCoord u := fun u p hp ↦ by
    by_cases hcol : col u = 0 <;>
    · simp only [S, hcol, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨j, rfl⟩ := hp; exact pt3D_apply_zero (by omega) _ _ _
  have hS_card : ∀ u, (S u).card = M := fun u ↦ by
    by_cases hcol : col u = 0 <;> simp only [S, hcol, ↓reduceIte]
    · rw [Finset.card_image_of_injective _ fun _ _ heq ↦
        Fin.ext (Nat.cast_injective (add_right_cancel ((pt3D_inj hd).mp heq).2.1))]; simp
    · rw [Finset.card_image_of_injective _ fun _ _ heq ↦
        Fin.ext (Nat.cast_injective (add_right_cancel ((pt3D_inj hd).mp heq).2.2))]; simp
  let f₀ : ∀ u : V, ↥(S u) := fun u ↦
    if hcol : col u = 0 then ⟨pt3D d (xCoord u) 1 0, by
      simp only [S, hcol, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, hM_pos⟩, by simp⟩⟩
    else ⟨pt3D d (xCoord u) 0 1, by
      simp only [S, hcol, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, hM_pos⟩, by simp⟩⟩
  have hinner_S : ∀ {u w_v : V}, T.Adj u w_v → ∀ p ∈ S u, ∀ q ∈ S w_v,
      ⟪p, q⟫_ℝ = xCoord u * xCoord w_v := by
    intro u w_v hadj p hp q hq; have hcol_ne : col u ≠ col w_v := col.valid hadj
    by_cases hu : col u = 0
    · have hw_v : col w_v ≠ 0 := fun h ↦ hcol_ne (hu.trans h.symm)
      simp only [S, hu, hw_v, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
      obtain ⟨_, rfl⟩ := hp; obtain ⟨_, rfl⟩ := hq; rw [inner_pt3D hd]; ring
    · have hw_v : col w_v = 0 := fin_two_ne_eq hu hcol_ne
      simp only [S, hu, hw_v, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
      obtain ⟨_, rfl⟩ := hp; obtain ⟨_, rfl⟩ := hq; rw [inner_pt3D hd]; ring
  have hinner_f₀ : ∀ {u w_v : V}, T.Adj u w_v →
      ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ = xCoord u * xCoord w_v := fun hadj ↦
    hinner_S hadj _ (f₀ _).2 _ (f₀ _).2
  have hconst : ∀ {u w_v : V}, T.Adj u w_v → ∀ p ∈ S u, ∀ q ∈ S w_v,
      ⟪p, q⟫_ℝ = ⟪(f₀ u).1, (f₀ w_v).1⟫_ℝ := fun hadj p hp q hq ↦
    (hinner_S hadj p hp q hq).trans (hinner_f₀ hadj).symm
  obtain ⟨hE_raw, hw_pos, hprod_le⟩ := bipartite_xCoord_fiber_bound T (by omega : 2 ≤ d) xCoord
    hxCoord_pos hxCoord_le hxCoord_inj S hS_x f₀ hconst hinner_f₀ (r := r)
  set E : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.univ.biUnion S) ∪
    (Finset.univ : Finset (Fin r)).image fun s ↦ pt3D d ((s.1 : ℝ) + ((k + 2 : ℕ) : ℝ)) 0 0
  set w : T.edgeSet → ℝ := dotProductEdgeWeights T (fun u ↦ (f₀ u).1)
  have hE_card : E.card = n := by
    rw [hE_raw]; simp only [hS_card, Finset.sum_const, Finset.card_univ, hV_card, smul_eq_mul]
    dsimp [r]; omega
  have hlab_ge : M ^ (k + 1) ≤ labelledDotProductCopyCount T E w := by
    calc M ^ (k + 1) = ∏ _u : V, M := by simp [hV_card]
      _ = ∏ u : V, (S u).card := Finset.prod_congr rfl fun u _ ↦ (hS_card u).symm
      _ ≤ labelledDotProductCopyCount T E w := hprod_le
  have hn_le_M : n ≤ 2 * (k + 1) * M := by
    have hrem : n < (k + 1) * (M + 1) := by
      simpa [M, mul_comm] using Nat.lt_mul_div_succ n (Nat.succ_pos k)
    calc n ≤ (k + 1) * (M + 1) := le_of_lt hrem
      _ ≤ (k + 1) * (2 * M) := Nat.mul_le_mul_left (k + 1) (by omega : M + 1 ≤ 2 * M)
      _ = 2 * (k + 1) * M := by ring
  have hbound_k1 := unlabelled_pow_bound_of_div T E w hV_card hM_pos hn_le_M hlab_ge
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact ⟨E, w, hE_card, hw_pos, hbound_k1,
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (Nat.le_succ k)) (by positivity))
      hbound_k1⟩

/-- **Remark 2.9 of `arXiv:2409.09683`**: For any finite tree `T` on `k = Nat.card T.edgeSet`
edges in `ℝ^d` (`d ≥ 3`), placing `⌊n / (k + 1)⌋` points on each of `k + 1` orthogonal lines
`{(m + 1, y, 0, …)}` (for color `0`) and `{(m + 1, 0, z, …)}` (for color `1`) yields
`Ω(n ^ (k + 1))` (and hence `Ω(n ^ k)`) unlabelled copies of `T_w` with strictly positive
dot-product edge weights `w`. -/
theorem SimpleGraph.exists_repeatedDotProductTree_threeDim_lines {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Nat.card T.edgeSet + 1 ≤ n →
      ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
        E.card = n ∧ (∀ e, 0 < w e) ∧
        c * (n : ℝ) ^ (Nat.card T.edgeSet + 1) ≤ (unlabelledDotProductCopyCount T E w : ℝ) ∧
        c * (n : ℝ) ^ (Nat.card T.edgeSet) ≤ (unlabelledDotProductCopyCount T E w : ℝ) :=
  ⟨_, by positivity, fun _ hn ↦ threeDim_lines_witness hT hd hn⟩

end ThreeDimLines

/-! ### 6. Theorem 1.3 and Specialization to Perfect Binary Trees -/

section MainTheoremTwo

/-- **Theorem 1.3 of `arXiv:2409.09683`**: For every finite tree `T` on
`k = Nat.card T.edgeSet` edges and ambient dimension `d ≥ 2`, there exist `c > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, there exist an `n`-point set `E ⊆ ℝ^d` and dot-product edge weights
`w` realizing at least `c * max (n ^ (1 + k(d - 1)/(d + 1))) (n ^ ((k + 2) / 2))` unlabelled
copies of `T_w`. -/
theorem SimpleGraph.exists_repeatedDotProductTree_max_bound {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (E : Finset (EuclideanSpace ℝ (Fin d))) (w : T.edgeSet → ℝ),
        E.card = n ∧
        c * max
            ((n : ℝ) ^ (1 + ((Nat.card T.edgeSet : ℝ) * ((d : ℝ) - 1)) / ((d : ℝ) + 1)))
            ((n : ℝ) ^ ((Nat.card T.edgeSet + 2) / 2)) ≤
          (unlabelledDotProductCopyCount T E w : ℝ) := by
  obtain ⟨c₁, hc₁, hbound₁⟩ :=
    SimpleGraph.exists_repeatedDotProductTree_bipartition_lowerBound T hT hd
  obtain ⟨c₂, N₂, hc₂, hbound₂⟩ :=
    SimpleGraph.exists_unitDotProductTree_lowerBound T hT hd
  refine ⟨min c₁ c₂, max (Nat.card T.edgeSet + 1) N₂, lt_min hc₁ hc₂, fun n hn ↦ ?_⟩
  rcases le_total
      ((n : ℝ) ^ (1 + ((Nat.card T.edgeSet : ℝ) * ((d : ℝ) - 1)) / ((d : ℝ) + 1)))
      ((n : ℝ) ^ ((Nat.card T.edgeSet + 2) / 2)) with hAB | hBA
  · obtain ⟨E, w, hE, _, hcnt⟩ := hbound₁ n (le_trans (le_max_left _ _) hn)
    refine ⟨E, w, hE, ?_⟩; rw [max_eq_right hAB]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity)) hcnt
  · obtain ⟨E, hE, hcnt⟩ := hbound₂ n (le_trans (le_max_right _ _) hn)
    refine ⟨E, fun _ ↦ 1, hE, ?_⟩; rw [max_eq_left hBA]
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity)) hcnt

/-- **Specialization of Theorem 1.3 (`dpTree3arxiv.tex`, lines 100–101)**: For `d = 2` and the
perfect binary tree `perfectBinaryTree h` (`k = 2 ^ (h + 1) - 2`, `(k + 2) / 2 = 2 ^ h`), there
exist `c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, there exist `E ⊆ ℝ²` (`E.card = n`) and
`w` realizing at least `c * n ^ (2 ^ h)` unlabelled copies of `(perfectBinaryTree h)_w`. -/
theorem SimpleGraph.exists_repeatedPerfectBinaryTree_two_pow_h (h : ℕ) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (w : (perfectBinaryTree h).edgeSet → ℝ),
        E.card = n ∧
        c * (n : ℝ) ^ (2 ^ h) ≤ (unlabelledDotProductCopyCount (perfectBinaryTree h) E w : ℝ) := by
  obtain ⟨c, N₀, hc, hbound⟩ :=
    SimpleGraph.exists_repeatedDotProductTree_max_bound
      (perfectBinaryTree h) (perfectBinaryTree_isTree h) (le_rfl : 2 ≤ 2)
  have hk : (Nat.card (perfectBinaryTree h).edgeSet + 2) / 2 = 2 ^ h := by
    rw [card_edgeSet_perfectBinaryTree h]
    have hpow2 : 2 ≤ 2 ^ (h + 1) := Nat.le_self_pow (Nat.succ_ne_zero h) 2
    rw [show 2 ^ (h + 1) - 2 + 2 = 2 ^ h * 2 by rw [pow_succ]; omega,
      Nat.mul_div_cancel _ (by norm_num)]
  refine ⟨c, N₀, hc, fun n hn ↦ ?_⟩; obtain ⟨E, w, hE, hcnt⟩ := hbound n hn
  refine ⟨E, w, hE, le_trans ?_ hcnt⟩
  rw [← hk]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le

end MainTheoremTwo

end Papers.arxiv_2409_09683
