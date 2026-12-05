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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2409_09683.Defs

import Mathlib.Data.Finset.Sort

/-!
# Rooted Tree Decompositions, Leaf Gluing, and Radial-Line Embeddings

Supporting graph-theoretic and geometric embedding lemmas for Sections 2.4 of
`arXiv:2409.09683` (`dpTree3arxiv.tex`, lines 215–260): rooted sequential leaf-peeling
orderings, radial-line product-set lower bounds for pinned and unpinned trees, leaf-extension
gluing, and cut-edge tree decompositions.

## Main declarations

- `exists_sequential_ordering_with_root`: leaf-peeling sequential vertex ordering of a finite
  tree rooted at any chosen vertex `v₀` at index `0`.
- `card_realizedPinnedDotProductWeights_radialLine_ge`,
  `card_realizedPinnedDotProductWeights_radialLine_root_ge`, and
  `card_realizedDotProductWeights_radialLine_ge`: sequential radial-line embedding lower bounds.
- `card_realizedPinnedDotProductWeights_leaf_ge` and
  `card_realizedPinnedDotProductWeights_split_ge`: multiplicative weight-tuple gluing bounds
  under leaf deletion and cut-edge decomposition.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Inductive leaf/split decomposition and radial-line embedding steps in Section 2.4
  (lines 215–260).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open AffineSubspace SimpleGraph
open scoped InnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Rooted Leaf-Peeling Sequential Tree Orderings -/

section RootedSequentialOrdering

lemma card_vert_eq_edgeSet_add_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    Fintype.card V = Nat.card T.edgeSet + 1 := by
  have h1 : Nat.card T.edgeSet + 1 = Fintype.card V := by
    simpa [Set.ncard_def] using hT.ncard_edgeSet_add_one
  exact h1.symm

lemma isTree_induce_compl_of_degree_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : V} (hdeg : T.degree u = 1) :
    (T.induce ({u}ᶜ : Set V)).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,
    hT.isAcyclic.comap (Embedding.induce ({u}ᶜ : Set V)).toHom Subtype.val_injective⟩

private lemma exists_vert_degree_one_ne {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (v₀ : V) (hnt : Nontrivial V) :
    ∃ u : V, u ≠ v₀ ∧ T.degree u = 1 := by
  classical
  have hdeg_pos : ∀ x : V, 1 ≤ T.degree x := by
    intro x
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨w⟩ := hT.connected x y
    cases w with
    | nil => exact absurd rfl hyx
    | @cons _ z _ hadj _ => exact Finset.card_pos.mpr ⟨z, (T.mem_neighborFinset x z).mpr hadj⟩
  by_contra hno
  push Not at hno
  have hge2 : ∀ u ∈ Finset.univ.erase v₀, 2 ≤ T.degree u := by
    intro u hu
    have hne : u ≠ v₀ := (Finset.mem_erase.mp hu).1
    have h1 := hdeg_pos u; have hne1 := hno u hne; omega
  have hsum_ge : 2 * Fintype.card V - 1 ≤ ∑ x : V, T.degree x := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ T.degree x) (Finset.mem_univ v₀)]
    have h1 := hdeg_pos v₀
    have h2 : (Finset.univ.erase v₀).card * 2 ≤ ∑ u ∈ Finset.univ.erase v₀, T.degree u := by
      rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hge2
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at h2
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have hhandshake := T.sum_degrees_eq_twice_card_edges
  have hedge_card : T.edgeFinset.card = Nat.card T.edgeSet := by
    rw [← Set.ncard_coe_finset, T.coe_edgeFinset]; exact (Set.ncard_def T.edgeSet).symm
  have hvc := card_vert_eq_edgeSet_add_one hT
  omega

private lemma exists_sequential_ordering_with_root_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = k + 1 → ∀ v₀ : V,
      ∃ (v : Fin (k + 1) ≃ V) (parent : Fin k → Fin (k + 1)),
        v 0 = v₀ ∧
        ∀ m : Fin k,
          (parent m).1 < m.1 + 1 ∧
          T.Adj (v (parent m)) (v m.succ) ∧
          ∀ j : Fin (k + 1), j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m
  | 0, V, _, T, _, hcard, v₀ => by
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let v : Fin 1 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨v, fun m ↦ Fin.elim0 m, Subsingleton.elim (v 0) v₀, fun m ↦ Fin.elim0 m⟩
  | k + 1, V, _, T, hT, hcard, v₀ => by
    classical
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hu_ne, hdeg⟩ := exists_vert_degree_one_ne hT v₀ hnt
    obtain ⟨w, huw, huniq_w⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hwu_ne : w ≠ u := (T.ne_of_adj huw).symm
    have hcard' : Fintype.card {x : V // x ≠ u} = k + 1 := by
      rw [Fintype.card_subtype_compl]; simp [hcard]
    obtain ⟨v', parent', hv'0, hp'⟩ := exists_sequential_ordering_with_root_aux k
      (T.induce ({u}ᶜ : Set V)) (isTree_induce_compl_of_degree_eq_one hT hdeg)
      hcard' ⟨v₀, hu_ne.symm⟩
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
    have hv0 : v 0 = v₀ := by
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := by ext; rfl
      rw [h0, hv_castSucc, hv'0]
    let wIdx : Fin (k + 1) := v'.symm ⟨w, hwu_ne⟩
    let parent : Fin (k + 1) → Fin (k + 2) := fun m ↦
      if hm : m.1 < k then (parent' ⟨m.1, hm⟩).castSucc else wIdx.castSucc
    refine ⟨v, parent, hv0, fun m ↦ ?_⟩
    by_cases hm : m.1 < k
    · have hm_succ : m.succ = (⟨m.1 + 1, by omega⟩ : Fin (k + 1)).castSucc := by ext; rfl
      have hpar : parent m = (parent' ⟨m.1, hm⟩).castSucc := by simp [parent, hm]
      obtain ⟨hlt', hadj', huniq'⟩ := hp' ⟨m.1, hm⟩
      refine ⟨hpar ▸ hlt', by rwa [hpar, hm_succ, hv_castSucc, hv_castSucc], fun j hj hadj ↦ ?_⟩
      have hj_lt : j.1 < k + 1 := by omega
      have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc := by ext; rfl
      rw [hj_eq, hm_succ, hv_castSucc, hv_castSucc] at hadj
      rw [hj_eq, hpar, huniq' ⟨j.1, hj_lt⟩ hj hadj]
    · have hm_succ : m.succ = Fin.last (k + 1) := by ext; dsimp; omega
      have hpar : parent m = wIdx.castSucc := by simp [parent, hm]
      refine ⟨by rw [hpar]; dsimp; omega, ?_, fun j hj hadj ↦ ?_⟩
      · rw [hpar, hm_succ, hv_castSucc, hv_last, show (v' wIdx).1 = w by simp [wIdx]]
        exact huw.symm
      · have hj_lt : j.1 < k + 1 := by omega
        have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc := by ext; rfl
        rw [hj_eq, hm_succ, hv_castSucc, hv_last] at hadj
        have h_idx : (⟨j.1, hj_lt⟩ : Fin (k + 1)) = wIdx :=
          v'.injective ((Subtype.ext (huniq_w (v' ⟨j.1, hj_lt⟩).1 hadj.symm) :
            v' ⟨j.1, hj_lt⟩ = ⟨w, hwu_ne⟩).trans (by simp [wIdx]))
        rw [hj_eq, hpar, h_idx]

/-- Every finite tree `T` on `k = Nat.card T.edgeSet` edges admits a sequential vertex ordering
`v : Fin (k + 1) ≃ V` rooted at any chosen vertex `v₀` (`v 0 = v₀`) such that every subsequent
vertex `v (m + 1)` has a unique earlier neighbor `v (parent m)` (`parent m < m + 1`). -/
theorem exists_sequential_ordering_with_root {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V) :
    ∃ (v : Fin (Nat.card T.edgeSet + 1) ≃ V)
      (parent : Fin (Nat.card T.edgeSet) → Fin (Nat.card T.edgeSet + 1)),
      v 0 = v₀ ∧
      ∀ m : Fin (Nat.card T.edgeSet),
        (parent m).1 < m.1 + 1 ∧
        T.Adj (v (parent m)) (v m.succ) ∧
        ∀ j : Fin (Nat.card T.edgeSet + 1),
          j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_sequential_ordering_with_root_aux (Nat.card T.edgeSet) T hT
    (card_vert_eq_edgeSet_add_one hT) v₀

end RootedSequentialOrdering

/-! ### 2. Sequential Radial-Line Embeddings -/

section RadialLineEmbeddings

lemma exists_pairwiseDisjoint_subsets_of_card_ge {α : Type*}
    {A : Finset α} (m r : ℕ) (hm : m * r ≤ A.card) :
    ∃ S : Fin m → Finset α,
      (∀ i, S i ⊆ A) ∧
      (∀ i, (S i).card = r) ∧
      Pairwise fun i j ↦ Disjoint (S i) (S j) := by
  classical
  induction m generalizing A with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have hr_le : r ≤ A.card := by nlinarith [Nat.zero_le m]
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hr_le
    have hrem_card : m * r ≤ (A \ S₀).card := by
      rw [Finset.card_sdiff_of_subset hS₀_sub, hS₀_card]
      have : (m + 1) * r = m * r + r := by ring
      omega
    obtain ⟨S', hS'_sub, hS'_card, hS'_disj⟩ := ih hrem_card
    refine ⟨Fin.cases S₀ S', ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hS₀_sub
      | succ j => exact (hS'_sub j).trans Finset.sdiff_subset
    · intro i
      induction i using Fin.cases with
      | zero => exact hS₀_card
      | succ j => exact hS'_card j
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          exact Finset.disjoint_left.mpr fun x hx₀ hxj ↦
            (Finset.mem_sdiff.mp (hS'_sub j' hxj)).2 hx₀
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          exact Finset.disjoint_left.mpr fun x hxi hx₀ ↦
            (Finset.mem_sdiff.mp (hS'_sub i' hxi)).2 hx₀
        | succ j' =>
          exact hS'_disj fun h_eq ↦ hij (congrArg Fin.succ h_eq)

/-- Sequential radial-line embedding bound for pinned trees: if `x₀` is not orthogonal to `e₀ ≠ 0`
and `S 0, …, S (k - 1)` are pairwise disjoint subsets of `F \ {x₀}` consisting of nonzero scalar
multiples of `e₀`, then every choice `(y 0, …, y (k - 1)) ∈ ∏ i, S i` yields a distinct
edge-weight tuple for `(T, v 0)` pinned at `x₀`. -/
theorem card_realizedPinnedDotProductWeights_radialLine_ge {V : Type*} [Fintype V]
    {T : SimpleGraph V} (_hT : T.IsTree)
    (v : Fin (Nat.card T.edgeSet + 1) ≃ V)
    (parent : Fin (Nat.card T.edgeSet) → Fin (Nat.card T.edgeSet + 1))
    (hparent : ∀ m : Fin (Nat.card T.edgeSet),
      (parent m).1 < m.1 + 1 ∧
      T.Adj (v (parent m)) (v m.succ) ∧
      ∀ j : Fin (Nat.card T.edgeSet + 1),
        j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m)
    {e₀ x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀_inner : ⟪x₀, e₀⟫_ℝ ≠ 0)
    {F : Finset (EuclideanSpace ℝ (Fin 2))}
    (S : Fin (Nat.card T.edgeSet) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hS_sub : ∀ i, S i ⊆ F)
    (hS_notMem : ∀ i, x₀ ∉ S i)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_line : ∀ i, ∀ y ∈ S i, ∃ a : ℝ, a ≠ 0 ∧ y = a • e₀) :
    ∏ i : Fin (Nat.card T.edgeSet), (S i).card ≤
      (realizedPinnedDotProductWeights T (v 0) x₀ F).card := by
  classical
  have he₀_ne : e₀ ≠ 0 := fun h ↦ hx₀_inner (by rw [h, inner_zero_right])
  have he₀_sq : ⟪e₀, e₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr he₀_ne
  let embed : (∀ i : Fin (Nat.card T.edgeSet), ↥(S i)) → V → E2 := fun y z ↦
    Fin.cases x₀ (fun i ↦ (y i).1) (v.symm z)
  have hembed_real : ∀ y : (∀ i : Fin (Nat.card T.edgeSet), ↥(S i)),
      IsPinnedDotProductRealization T (v 0) x₀ F
        (dotProductEdgeWeights T (embed y)) (embed y) := by
    intro y
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro z₁ z₂ heq
      apply v.symm.injective
      dsimp only [embed] at heq
      generalize v.symm z₁ = i₁, v.symm z₂ = i₂ at heq
      induction i₁ using Fin.cases with
      | zero =>
        induction i₂ using Fin.cases with
        | zero => rfl
        | succ j₂ =>
          simp only [Fin.cases_zero, Fin.cases_succ] at heq
          exact False.elim (hS_notMem j₂ (heq ▸ (y j₂).2))
      | succ j₁ =>
        induction i₂ using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ] at heq
          exact False.elim (hS_notMem j₁ (heq.symm ▸ (y j₁).2))
        | succ j₂ =>
          simp only [Fin.cases_succ] at heq
          have hj_eq : j₁ = j₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hS_disj hne) (y j₁).2 (heq ▸ (y j₂).2)
          subst hj_eq; rfl
    · dsimp only [embed]; rw [v.symm_apply_apply, Fin.cases_zero]
    · intro z hz
      have hne0 : v.symm z ≠ 0 := fun h0 ↦ hz (v.symm.injective (by rw [h0, v.symm_apply_apply]))
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne0
      dsimp only [embed]; rw [← hi, Fin.cases_succ]
      exact hS_sub i (y i).2
  have hwt_inj : Function.Injective (fun y : (∀ i : Fin (Nat.card T.edgeSet), ↥(S i)) ↦
      dotProductEdgeWeights T (embed y)) := by
    intro y₁ y₂ hwt
    have hstep : ∀ (r : ℕ) (hr : r < Nat.card T.edgeSet), y₁ ⟨r, hr⟩ = y₂ ⟨r, hr⟩ := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        let m : Fin (Nat.card T.edgeSet) := ⟨r, hr⟩
        obtain ⟨hlt_p, hadj_p, _⟩ := hparent m
        have hedge_eq := congrFun hwt ⟨s(v (parent m), v m.succ), T.mem_edgeSet.mpr hadj_p⟩
        dsimp only at hedge_eq
        rw [dotProductEdgeWeights_mk, dotProductEdgeWeights_mk] at hedge_eq
        obtain ⟨a₁, _, ha₁_eq⟩ := hS_line m (y₁ m).1 (y₁ m).2
        obtain ⟨a₂, _, ha₂_eq⟩ := hS_line m (y₂ m).1 (y₂ m).2
        have hm_val₁ : embed y₁ (v m.succ) = a₁ • e₀ := by
          dsimp only [embed]; rw [v.symm_apply_apply, Fin.cases_succ, ha₁_eq]
        have hm_val₂ : embed y₂ (v m.succ) = a₂ • e₀ := by
          dsimp only [embed]; rw [v.symm_apply_apply, Fin.cases_succ, ha₂_eq]
        have ha_eq : a₁ = a₂ := by
          cases hp : parent m using Fin.cases with
          | zero =>
            have hp_val₁ : embed y₁ (v (parent m)) = x₀ := by
              dsimp only [embed]; rw [hp, v.symm_apply_apply, Fin.cases_zero]
            have hp_val₂ : embed y₂ (v (parent m)) = x₀ := by
              dsimp only [embed]; rw [hp, v.symm_apply_apply, Fin.cases_zero]
            rw [hp_val₁, hp_val₂, hm_val₁, hm_val₂,
              inner_smul_right, inner_smul_right] at hedge_eq
            exact mul_right_cancel₀ hx₀_inner hedge_eq
          | succ j =>
            have hp_val_eq : (parent m).1 = j.1 + 1 := congrArg Fin.val hp
            have hj_lt : j.1 < r := by change (parent m).1 < r + 1 at hlt_p; omega
            have hj_eq : y₁ j = y₂ j := ih j.1 hj_lt j.2
            obtain ⟨b, hb_ne, hb_eq⟩ := hS_line j (y₁ j).1 (y₁ j).2
            have hp_val₁ : embed y₁ (v (parent m)) = b • e₀ := by
              dsimp only [embed]; rw [hp, v.symm_apply_apply, Fin.cases_succ, hb_eq]
            have hp_val₂ : embed y₂ (v (parent m)) = b • e₀ := by
              dsimp only [embed]; rw [hp, v.symm_apply_apply, Fin.cases_succ, ← hj_eq, hb_eq]
            rw [hp_val₁, hp_val₂, hm_val₁, hm_val₂,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              starRingEnd_apply, star_trivial] at hedge_eq
            have hmul : (b * ⟪e₀, e₀⟫_ℝ) * a₁ = (b * ⟪e₀, e₀⟫_ℝ) * a₂ := by linarith
            exact mul_left_cancel₀ (mul_ne_zero hb_ne he₀_sq) hmul
        exact Subtype.ext (ha₁_eq.trans (ha_eq ▸ ha₂_eq.symm))
    funext i; exact hstep i.1 i.2
  have hcard_le := Fintype.card_le_of_injective
    (fun y : (∀ i : Fin (Nat.card T.edgeSet), ↥(S i)) ↦
      (⟨dotProductEdgeWeights T (embed y),
        (mem_realizedPinnedDotProductWeights_iff T (v 0) x₀ F _).mpr
          ⟨embed y, hembed_real y⟩⟩ : ↥(realizedPinnedDotProductWeights T (v 0) x₀ F)))
    (fun _ _ h ↦ hwt_inj (Subtype.ext_iff.mp h))
  simpa only [Fintype.card_pi, Fintype.card_coe] using hcard_le

/-- Rooted-at-any-vertex sequential radial-line embedding lower bound for pinned trees: for any
finite tree `T` and any chosen root vertex `v₀ : V`, if `⟪x₀, e₀⟫_ℝ ≠ 0` and `S 0, …, S (k - 1)`
are pairwise disjoint subsets of `F \ {x₀}` on `radialLine e₀ \ {0}`, then
`∏ i, (S i).card ≤ (realizedPinnedDotProductWeights T v₀ x₀ F).card`. -/
theorem card_realizedPinnedDotProductWeights_radialLine_root_ge {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (v₀ : V)
    {e₀ x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀_inner : ⟪x₀, e₀⟫_ℝ ≠ 0)
    {F : Finset (EuclideanSpace ℝ (Fin 2))}
    (S : Fin (Nat.card T.edgeSet) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hS_sub : ∀ i, S i ⊆ F)
    (hS_notMem : ∀ i, x₀ ∉ S i)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_line : ∀ i, ∀ y ∈ S i, ∃ a : ℝ, a ≠ 0 ∧ y = a • e₀) :
    ∏ i : Fin (Nat.card T.edgeSet), (S i).card ≤
      (realizedPinnedDotProductWeights T v₀ x₀ F).card := by
  obtain ⟨v, parent, hv0, hparent⟩ := exists_sequential_ordering_with_root hT v₀
  rw [← hv0]
  exact card_realizedPinnedDotProductWeights_radialLine_ge hT v parent hparent
    hx₀_inner S hS_sub hS_notMem hS_disj hS_line

/-- Sequential radial-line embedding bound for unpinned trees: given a sequential vertex
ordering `(v, parent)`, an anchor point `x₀ ∈ F` with `⟪x₀, e₀⟫_ℝ ≠ 0`, and pairwise disjoint
subsets `S 0, …, S (k - 1)` of `F \ {x₀}` consisting of nonzero scalar multiples of `e₀`,
`∏ i, (S i).card ≤ (realizedDotProductWeights T F).card`. -/
theorem card_realizedDotProductWeights_radialLine_ge {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (v : Fin (Nat.card T.edgeSet + 1) ≃ V)
    (parent : Fin (Nat.card T.edgeSet) → Fin (Nat.card T.edgeSet + 1))
    (hparent : ∀ m : Fin (Nat.card T.edgeSet),
      (parent m).1 < m.1 + 1 ∧
      T.Adj (v (parent m)) (v m.succ) ∧
      ∀ j : Fin (Nat.card T.edgeSet + 1),
        j.1 < m.1 + 1 → T.Adj (v j) (v m.succ) → j = parent m)
    {F : Finset (EuclideanSpace ℝ (Fin 2))}
    {e₀ x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀_mem : x₀ ∈ F) (hx₀_inner : ⟪x₀, e₀⟫_ℝ ≠ 0)
    (S : Fin (Nat.card T.edgeSet) → Finset (EuclideanSpace ℝ (Fin 2)))
    (hS_sub : ∀ i, S i ⊆ F)
    (hS_notMem : ∀ i, x₀ ∉ S i)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_line : ∀ i, ∀ y ∈ S i, ∃ a : ℝ, a ≠ 0 ∧ y = a • e₀) :
    ∏ i : Fin (Nat.card T.edgeSet), (S i).card ≤
      (realizedDotProductWeights T F).card :=
  (card_realizedPinnedDotProductWeights_radialLine_ge hT v parent hparent
    hx₀_inner S hS_sub hS_notMem hS_disj hS_line).trans
    (Finset.card_le_card (realizedPinnedDotProductWeights_subset T (v 0) hx₀_mem))

end RadialLineEmbeddings

/-! ### 3. Tree-Decomposition and Gluing Bounds -/

section TreeDecompositionAndGluing

lemma card_realizedPinnedDotProductWeights_leaf_ge {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v u : V} (hvu : T.Adj v u)
    (x : EuclideanSpace ℝ (Fin 2)) (F F_comp F₁ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hF_comp_sub : F_comp ⊆ F) (hx_notMem_comp : x ∉ F_comp)
    (hF₁_sub : F₁ ⊆ F_comp) (R : ℕ)
    (hR : ∀ y ∈ F₁, R ≤
      (realizedPinnedDotProductWeights (T.induce ({v}ᶜ : Set V))
        ⟨u, (T.ne_of_adj hvu).symm⟩ y F_comp).card) :
    (pinnedDotProducts x F₁).card * R ≤
      (realizedPinnedDotProductWeights T v x F).card := by
  classical
  let V' := {z : V // z ≠ v}
  let S : SimpleGraph V' := T.induce ({v}ᶜ : Set V)
  let u' : V' := ⟨u, (T.ne_of_adj hvu).symm⟩
  let chooseY : ↥(pinnedDotProducts x F₁) → E2 := fun α ↦
    Classical.choose ((mem_pinnedDotProducts_iff x F₁ α.1).mp α.2)
  have hchooseY_mem : ∀ α, chooseY α ∈ F₁ := fun α ↦
    (Classical.choose_spec ((mem_pinnedDotProducts_iff x F₁ α.1).mp α.2)).1
  have hchooseY_inner : ∀ α, ⟪x, chooseY α⟫_ℝ = α.1 := fun α ↦
    (Classical.choose_spec ((mem_pinnedDotProducts_iff x F₁ α.1).mp α.2)).2
  let sigmaSet := (pinnedDotProducts x F₁).attach.sigma fun α ↦
    realizedPinnedDotProductWeights S u' (chooseY α) F_comp
  have hSigma_card : (pinnedDotProducts x F₁).card * R ≤ sigmaSet.card := by
    rw [Finset.card_sigma, ← Finset.card_attach, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun α _ ↦ hR (chooseY α) (hchooseY_mem α)
  let gOf : ↥(pinnedDotProducts x F₁) → (S.edgeSet → ℝ) → V' → E2 := fun α wS ↦
    if h : wS ∈ realizedPinnedDotProductWeights S u' (chooseY α) F_comp then
      Classical.choose ((mem_realizedPinnedDotProductWeights_iff S u' (chooseY α) F_comp wS).mp h)
    else fun _ ↦ 0
  have hgOf_spec : ∀ α wS, wS ∈ realizedPinnedDotProductWeights S u' (chooseY α) F_comp →
      IsPinnedDotProductRealization S u' (chooseY α) F_comp wS (gOf α wS) := by
    intro α wS hwS; simp only [gOf, hwS, ↓reduceDIte]
    exact Classical.choose_spec
      ((mem_realizedPinnedDotProductWeights_iff S u' (chooseY α) F_comp wS).mp hwS)
  let extendReal : ↥(pinnedDotProducts x F₁) → (S.edgeSet → ℝ) → V → E2 := fun α wS z ↦
    if hz : z = v then x else gOf α wS ⟨z, hz⟩
  let Φ : (Σ _α : ↥(pinnedDotProducts x F₁), S.edgeSet → ℝ) → (T.edgeSet → ℝ) := fun p ↦
    dotProductEdgeWeights T (extendReal p.1 p.2)
  refine hSigma_card.trans (Finset.card_le_card_of_injOn Φ ?_ ?_)
  · rintro ⟨α, wS⟩ hp
    rw [Finset.mem_coe, Finset.mem_sigma] at hp
    obtain ⟨hg_inj, hg_u', hg_mem, _⟩ := hgOf_spec α wS hp.2
    have hnot_x : ∀ z (hz : z ≠ v), extendReal α wS z ≠ x := by
      intro z hz
      simp only [extendReal, hz, ↓reduceDIte]
      by_cases huz : (⟨z, hz⟩ : V') = u'
      · rw [huz, hg_u']; exact fun h ↦ hx_notMem_comp (h ▸ hF₁_sub (hchooseY_mem α))
      · exact fun h ↦ hx_notMem_comp (h ▸ hg_mem ⟨z, hz⟩ huz)
    rw [Finset.mem_coe, mem_realizedPinnedDotProductWeights_iff]
    refine ⟨extendReal α wS, ?_, ?_, ?_, rfl⟩
    · intro z₁ z₂ heq
      by_cases h₁ : z₁ = v <;> by_cases h₂ : z₂ = v
      · exact h₁.trans h₂.symm
      · exfalso; simp only [extendReal, h₁, ↓reduceDIte] at heq; exact hnot_x z₂ h₂ heq.symm
      · exfalso; simp only [extendReal, h₂, ↓reduceDIte] at heq; exact hnot_x z₁ h₁ heq
      · simp only [extendReal, h₁, h₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (hg_inj heq)
    · simp [extendReal]
    · intro z hz
      simp only [extendReal, hz, ↓reduceDIte]
      by_cases huz : (⟨z, hz⟩ : V') = u'
      · rw [huz, hg_u']; exact hF_comp_sub (hF₁_sub (hchooseY_mem α))
      · exact hF_comp_sub (hg_mem ⟨z, hz⟩ huz)
  · rintro ⟨α₁, w₁⟩ hp₁ ⟨α₂, w₂⟩ hp₂ hΦ
    rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    obtain ⟨_, hg₁_u', _, hg₁_wt⟩ := hgOf_spec α₁ w₁ hp₁.2
    obtain ⟨_, hg₂_u', _, hg₂_wt⟩ := hgOf_spec α₂ w₂ hp₂.2
    have hα_eq : α₁ = α₂ := by
      have h0 := congrFun hΦ ⟨s(v, u), T.mem_edgeSet.mpr hvu⟩
      dsimp only [Φ] at h0
      rw [dotProductEdgeWeights_mk, dotProductEdgeWeights_mk] at h0
      simp only [extendReal, ↓reduceDIte, (T.ne_of_adj hvu).symm] at h0
      dsimp only [u'] at hg₁_u' hg₂_u'
      rw [hg₁_u', hg₂_u', hchooseY_inner α₁, hchooseY_inner α₂] at h0
      exact Subtype.ext h0
    subst hα_eq
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ a b
    have he' : s(a.1, b.1) ∈ T.edgeSet :=
      T.mem_edgeSet.mpr (show T.Adj a.1 b.1 from S.mem_edgeSet.mp he)
    have h_ab := congrFun hΦ ⟨s(a.1, b.1), he'⟩
    dsimp only [Φ] at h_ab
    rw [dotProductEdgeWeights_mk, dotProductEdgeWeights_mk] at h_ab
    simp only [extendReal, a.2, b.2, ↓reduceDIte] at h_ab
    have ha_eta : (⟨a.1, a.2⟩ : V') = a := rfl
    have hb_eta : (⟨b.1, b.2⟩ : V') = b := rfl
    rw [ha_eta, hb_eta] at h_ab
    have h1 := (dotProductEdgeWeights_mk S (gOf α₁ w₁) he).symm.trans
      (congrFun hg₁_wt ⟨s(a, b), he⟩)
    have h2 := (dotProductEdgeWeights_mk S (gOf α₁ w₂) he).symm.trans
      (congrFun hg₂_wt ⟨s(a, b), he⟩)
    exact h1.symm.trans (h_ab.trans h2)

/-- Vertices reachable from `v` in `T \ {v, u₀}` (the `v`-side component of cutting edge
`{v, u₀}`). -/
def cutLeftSet {V : Type*} (T : SimpleGraph V) (v u₀ : V) : Set V :=
  {z : V | (T.deleteEdges {s(v, u₀)}).Reachable v z}

/-- `v` together with vertices not reachable from `v` in `T \ {v, u₀}` (the `u₀`-side component
plus `v`). -/
def cutRightSet {V : Type*} (T : SimpleGraph V) (v u₀ : V) : Set V :=
  {z : V | z = v ∨ ¬ (T.deleteEdges {s(v, u₀)}).Reachable v z}

/-- Subgraph of `T` induced on `cutLeftSet T v u₀`. -/
def cutLeftTree {V : Type*} (T : SimpleGraph V) (v u₀ : V) :
    SimpleGraph (cutLeftSet T v u₀) :=
  T.induce (cutLeftSet T v u₀)

/-- Subgraph of `T` induced on `cutRightSet T v u₀`. -/
def cutRightTree {V : Type*} (T : SimpleGraph V) (v u₀ : V) :
    SimpleGraph (cutRightSet T v u₀) :=
  T.induce (cutRightSet T v u₀)

/-- Root vertex `v` viewed in `cutLeftSet T v u₀`. -/
def cutLeftRoot {V : Type*} (T : SimpleGraph V) (v u₀ : V) : cutLeftSet T v u₀ :=
  ⟨v, Reachable.refl v⟩

/-- Root vertex `v` viewed in `cutRightSet T v u₀`. -/
def cutRightRoot {V : Type*} (T : SimpleGraph V) (v u₀ : V) : cutRightSet T v u₀ :=
  ⟨v, Or.inl rfl⟩

private lemma not_reachable_deleteEdges_of_isTree {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v u₀ : V} (hadj₀ : T.Adj v u₀) :
    ¬ (T.deleteEdges {s(v, u₀)}).Reachable v u₀ := by
  classical
  rintro ⟨w⟩
  let w' : T.Walk v u₀ := w.map (Hom.ofLE (T.deleteEdges_le _))
  have hnot_mem : ∀ {a b : V} (q : (T.deleteEdges {s(v, u₀)}).Walk a b),
      s(v, u₀) ∉ (q.map (Hom.ofLE (T.deleteEdges_le _))).edges := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y c hadj _ ih =>
      simp only [Walk.map_cons, Walk.edges_cons, List.mem_cons, not_or]
      exact ⟨fun h_eq ↦ hadj.2
        ((fromEdgeSet_adj _).2 ⟨Set.mem_singleton_iff.mpr h_eq.symm, T.ne_of_adj hadj.1⟩), ih⟩
  have hnot_path : s(v, u₀) ∉ (w'.toPath : T.Walk v u₀).edges :=
    fun hmem ↦ hnot_mem w (Walk.edges_toPath_subset_edges w' hmem)
  let p₀ : T.Path v u₀ :=
    ⟨Walk.cons hadj₀ Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj hadj₀])⟩
  have hpath_eq : w'.toPath = p₀ := (hT.isAcyclic.subsingleton_path v u₀).elim w'.toPath p₀
  have hmem_p₀ : s(v, u₀) ∈ (p₀ : T.Walk v u₀).edges := by simp [p₀]
  rw [← hpath_eq] at hmem_p₀
  exact hnot_path hmem_p₀

private lemma not_reachable_iff_reachable_adj_of_isTree {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v u₀ : V} (hadj₀ : T.Adj v u₀) (z : V) :
    ¬ (T.deleteEdges {s(v, u₀)}).Reachable v z ↔
      (T.deleteEdges {s(v, u₀)}).Reachable u₀ z := by
  classical
  set G' := T.deleteEdges {s(v, u₀)}
  have hnot0 : ¬ G'.Reachable v u₀ := not_reachable_deleteEdges_of_isTree hT hadj₀
  constructor
  · intro hnot
    obtain ⟨wT⟩ := hT.connected v z
    let p : T.Path v z := wT.toPath
    have liftWalk : ∀ {a b : V} (q : T.Walk a b), s(v, u₀) ∉ q.edges → G'.Reachable a b := by
      intro a b q hq
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y c hxy rest ih =>
        simp only [Walk.edges_cons, List.mem_cons, not_or] at hq
        have hxy' : G'.Adj x y :=
          ⟨hxy, fun h_mem ↦ hq.1 (Set.mem_singleton_iff.mp ((fromEdgeSet_adj _).1 h_mem).1).symm⟩
        exact (Adj.reachable hxy').trans (ih hq.2)
    have hmem_edge : s(v, u₀) ∈ (p : T.Walk v z).edges := by
      by_contra hnot_edge; exact hnot (liftWalk p.1 hnot_edge)
    cases hwalk : (p : T.Walk v z) with
    | nil => rw [hwalk] at hmem_edge; simp at hmem_edge
    | @cons _ w _ hvw q =>
      have hp_path : (Walk.cons hvw q).IsPath := hwalk ▸ p.2
      have hv_notMem : v ∉ q.support := (Walk.cons_isPath_iff hvw q).mp hp_path |>.2
      have hnot_q : s(v, u₀) ∉ q.edges := fun hmem ↦
        hv_notMem (Walk.fst_mem_support_of_mem_edges q hmem)
      rw [hwalk, Walk.edges_cons, List.mem_cons] at hmem_edge
      have hw_eq : w = u₀ := by
        rcases Sym2.eq_iff.mp (hmem_edge.resolve_right hnot_q) with ⟨_, h⟩ | ⟨_, h'⟩
        · exact h.symm
        · exact absurd h'.symm (T.ne_of_adj hadj₀)
      subst hw_eq; exact liftWalk q hnot_q
  · intro huz hvz; exact hnot0 (hvz.trans huz.symm)

lemma isTree_cutLeftTree {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v u₀ : V} (_hadj₀ : T.Adj v u₀) :
    (cutLeftTree T v u₀).IsTree := by
  set G' := T.deleteEdges {s(v, u₀)}
  refine ⟨?_, hT.isAcyclic.comap (Embedding.induce (cutLeftSet T v u₀)).toHom Subtype.val_injective⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨cutLeftRoot T v u₀, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨w⟩ := hz
  have hlift : ∀ {a b : V} (ha : G'.Reachable v a) (q : G'.Walk a b),
      (cutLeftTree T v u₀).Reachable ⟨a, ha⟩ ⟨b, ha.trans ⟨q⟩⟩ := by
    intro a b ha q
    induction q with
    | nil => exact Reachable.refl _
    | @cons x y c hxy rest ih =>
      have hy : G'.Reachable v y := ha.trans (Adj.reachable hxy)
      exact (Adj.reachable (show (cutLeftTree T v u₀).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy.1)).trans
        (ih hy)
  exact hlift (Reachable.refl v) w

lemma isTree_cutRightTree {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v u₀ : V} (hadj₀ : T.Adj v u₀) :
    (cutRightTree T v u₀).IsTree := by
  set G' := T.deleteEdges {s(v, u₀)}
  have hnot0 : ¬ G'.Reachable v u₀ := not_reachable_deleteEdges_of_isTree hT hadj₀
  refine ⟨?_, hT.isAcyclic.comap
    (Embedding.induce (cutRightSet T v u₀)).toHom Subtype.val_injective⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨cutRightRoot T v u₀, fun ⟨z, hz⟩ ↦ ?_⟩
  rcases hz with rfl | hnot_z
  · exact Reachable.refl _
  · obtain ⟨w⟩ := (not_reachable_iff_reachable_adj_of_isTree hT hadj₀ z).mp hnot_z
    have hlift : ∀ {a b : V} (ha : G'.Reachable u₀ a) (q : G'.Walk a b),
        (cutRightTree T v u₀).Reachable
          ⟨a, Or.inr ((not_reachable_iff_reachable_adj_of_isTree hT hadj₀ a).mpr ha)⟩
          ⟨b, Or.inr ((not_reachable_iff_reachable_adj_of_isTree hT hadj₀ b).mpr
            (ha.trans ⟨q⟩))⟩ := by
      intro a b ha q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y c hxy rest ih =>
        have hy : G'.Reachable u₀ y := ha.trans (Adj.reachable hxy)
        have hadj_xy : (cutRightTree T v u₀).Adj
            ⟨x, Or.inr ((not_reachable_iff_reachable_adj_of_isTree hT hadj₀ x).mpr ha)⟩
            ⟨y, Or.inr ((not_reachable_iff_reachable_adj_of_isTree hT hadj₀ y).mpr hy)⟩ := hxy.1
        exact (Adj.reachable hadj_xy).trans (ih hy)
    exact (Adj.reachable (show (cutRightTree T v u₀).Adj
      (cutRightRoot T v u₀) ⟨u₀, Or.inr hnot0⟩ from hadj₀)).trans (hlift (Reachable.refl u₀) w)

lemma card_edgeSet_cut_split {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v u₀ : V}
    (hadj₀ : T.Adj v u₀) (hdeg : 2 ≤ T.degree v) :
    1 ≤ Nat.card (cutLeftTree T v u₀).edgeSet ∧
    1 ≤ Nat.card (cutRightTree T v u₀).edgeSet ∧
    Nat.card (cutLeftTree T v u₀).edgeSet + Nat.card (cutRightTree T v u₀).edgeSet =
      Nat.card T.edgeSet := by
  classical
  have hT₁ := isTree_cutLeftTree hT hadj₀
  have hT₂ := isTree_cutRightTree hT hadj₀
  have hnot0 : ¬ (T.deleteEdges {s(v, u₀)}).Reachable v u₀ :=
    not_reachable_deleteEdges_of_isTree hT hadj₀
  have hu₀_ne : u₀ ≠ v := (T.ne_of_adj hadj₀).symm
  have hk₂_pos : 1 ≤ Nat.card (cutRightTree T v u₀).edgeSet := by
    have hcard₂ := card_vert_eq_edgeSet_add_one hT₂
    have hnt₂ : 1 < Fintype.card (cutRightSet T v u₀) := Fintype.one_lt_card_iff.mpr
      ⟨cutRightRoot T v u₀, ⟨u₀, Or.inr hnot0⟩, fun h ↦ hu₀_ne (congrArg Subtype.val h).symm⟩
    omega
  have hk₁_pos : 1 ≤ Nat.card (cutLeftTree T v u₀).edgeSet := by
    have hcard₁ := card_vert_eq_edgeSet_add_one hT₁
    obtain ⟨u₁, hu₁_mem, hu₁_ne_u₀⟩ := Finset.exists_mem_ne (show 1 < (T.neighborFinset v).card by
      change 2 ≤ (T.neighborFinset v).card at hdeg; omega) u₀
    have hadj₁ : T.Adj v u₁ := (T.mem_neighborFinset v u₁).mp hu₁_mem
    have hnot_s : s(v, u₁) ≠ s(v, u₀) := fun h_eq ↦ by
      rcases Sym2.eq_iff.mp h_eq with ⟨_, h⟩ | ⟨_, h'⟩
      · exact hu₁_ne_u₀ h
      · exact absurd h'.symm (T.ne_of_adj hadj₁)
    have hreach₁ : (T.deleteEdges {s(v, u₀)}).Reachable v u₁ :=
      Adj.reachable ⟨hadj₁, by simp [hnot_s]⟩
    have hnt₁ : 1 < Fintype.card (cutLeftSet T v u₀) := Fintype.one_lt_card_iff.mpr
      ⟨cutLeftRoot T v u₀, ⟨u₁, hreach₁⟩, fun h ↦ (T.ne_of_adj hadj₁) (congrArg Subtype.val h)⟩
    omega
  have hsum_verts : Fintype.card (cutLeftSet T v u₀) + Fintype.card (cutRightSet T v u₀) =
      Fintype.card V + 1 := by
    let P : V → Prop := fun z ↦ (T.deleteEdges {s(v, u₀)}).Reachable v z
    let Q : V → Prop := fun z ↦ z = v ∨ ¬ P z
    let S₁ : Finset V := Finset.univ.filter P
    let S₂ : Finset V := Finset.univ.filter Q
    have hcard₁ : Fintype.card (cutLeftSet T v u₀) = S₁.card :=
      Fintype.card_of_subtype S₁ (p := P) fun z ↦ by simp [S₁]
    have hcard₂ : Fintype.card (cutRightSet T v u₀) = S₂.card := by
      convert Fintype.card_of_subtype S₂ (p := Q) (fun z ↦ by simp [S₂])
      rfl
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext z; simp only [S₁, S₂, P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; tauto
    have hinter : S₁ ∩ S₂ = {v} := by
      ext z; simp only [S₁, S₂, P, Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right (fun hn ↦ hn h1),
        fun hzv ↦ hzv ▸ ⟨Reachable.refl z, Or.inl rfl⟩⟩
    have hui := Finset.card_union_add_card_inter S₁ S₂
    rw [hunion, hinter, Finset.card_univ, Finset.card_singleton] at hui; omega
  have hcT := card_vert_eq_edgeSet_add_one hT
  have hc₁ := card_vert_eq_edgeSet_add_one hT₁
  have hc₂ := card_vert_eq_edgeSet_add_one hT₂
  exact ⟨hk₁_pos, hk₂_pos, by omega⟩

lemma card_realizedPinnedDotProductWeights_split_ge {V : Type*} [Fintype V]
    (T : SimpleGraph V) (v u₀ : V)
    [Fintype (cutLeftSet T v u₀)] [Fintype (cutRightSet T v u₀)]
    (x : EuclideanSpace ℝ (Fin 2)) (F F₁ F₂ : Finset (EuclideanSpace ℝ (Fin 2)))
    (hF₁_sub : F₁ ⊆ F) (hF₂_sub : F₂ ⊆ F) (hdisj : Disjoint F₁ F₂) :
    (realizedPinnedDotProductWeights (cutLeftTree T v u₀) (cutLeftRoot T v u₀) x F₁).card *
      (realizedPinnedDotProductWeights (cutRightTree T v u₀) (cutRightRoot T v u₀) x F₂).card ≤
      (realizedPinnedDotProductWeights T v x F).card := by
  classical
  let T₁ := cutLeftTree T v u₀
  let T₂ := cutRightTree T v u₀
  let r₁ := cutLeftRoot T v u₀
  let r₂ := cutRightRoot T v u₀
  let P : V → Prop := fun z ↦ (T.deleteEdges {s(v, u₀)}).Reachable v z
  let f₁Of : (T₁.edgeSet → ℝ) → cutLeftSet T v u₀ → E2 := fun w₁ ↦
    if h : w₁ ∈ realizedPinnedDotProductWeights T₁ r₁ x F₁ then
      Classical.choose ((mem_realizedPinnedDotProductWeights_iff T₁ r₁ x F₁ w₁).mp h)
    else fun _ ↦ 0
  let f₂Of : (T₂.edgeSet → ℝ) → cutRightSet T v u₀ → E2 := fun w₂ ↦
    if h : w₂ ∈ realizedPinnedDotProductWeights T₂ r₂ x F₂ then
      Classical.choose ((mem_realizedPinnedDotProductWeights_iff T₂ r₂ x F₂ w₂).mp h)
    else fun _ ↦ 0
  have hf₁_spec : ∀ w₁ ∈ realizedPinnedDotProductWeights T₁ r₁ x F₁,
      IsPinnedDotProductRealization T₁ r₁ x F₁ w₁ (f₁Of w₁) := fun w₁ hw₁ ↦ by
    simp only [f₁Of, hw₁, ↓reduceDIte]
    exact Classical.choose_spec ((mem_realizedPinnedDotProductWeights_iff T₁ r₁ x F₁ w₁).mp hw₁)
  have hf₂_spec : ∀ w₂ ∈ realizedPinnedDotProductWeights T₂ r₂ x F₂,
      IsPinnedDotProductRealization T₂ r₂ x F₂ w₂ (f₂Of w₂) := fun w₂ hw₂ ↦ by
    simp only [f₂Of, hw₂, ↓reduceDIte]
    exact Classical.choose_spec ((mem_realizedPinnedDotProductWeights_iff T₂ r₂ x F₂ w₂).mp hw₂)
  let glueReal : (T₁.edgeSet → ℝ) → (T₂.edgeSet → ℝ) → V → E2 := fun w₁ w₂ z ↦
    if hz : P z then f₁Of w₁ ⟨z, hz⟩ else f₂Of w₂ ⟨z, Or.inr hz⟩
  let Φ : (T₁.edgeSet → ℝ) × (T₂.edgeSet → ℝ) → (T.edgeSet → ℝ) := fun p ↦
    dotProductEdgeWeights T (glueReal p.1 p.2)
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · rintro ⟨w₁, w₂⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    obtain ⟨h1_inj, h1_r, h1_mem, _⟩ := hf₁_spec w₁ hp.1
    obtain ⟨h2_inj, h2_r, h2_mem, _⟩ := hf₂_spec w₂ hp.2
    have hv_val : glueReal w₁ w₂ v = x := by
      simp only [glueReal, P, Reachable.refl v, ↓reduceDIte]; exact h1_r
    have hnot_v : ∀ z, z ≠ v → glueReal w₁ w₂ z ≠ x := fun z hz ↦ by
      by_cases hpz : P z <;> simp only [glueReal, hpz, ↓reduceDIte]
      · exact fun h ↦ hz (congrArg Subtype.val (h1_inj (h.trans h1_r.symm)))
      · exact fun h ↦ hz (congrArg Subtype.val (h2_inj (h.trans h2_r.symm)))
    rw [Finset.mem_coe, mem_realizedPinnedDotProductWeights_iff]
    refine ⟨glueReal w₁ w₂, ?_, hv_val, ?_, rfl⟩
    · intro z₁ z₂ heq
      by_cases hzv₁ : z₁ = v <;> by_cases hzv₂ : z₂ = v
      · exact hzv₁.trans hzv₂.symm
      · exfalso; rw [hzv₁, hv_val] at heq; exact hnot_v z₂ hzv₂ heq.symm
      · exfalso; rw [hzv₂, hv_val] at heq; exact hnot_v z₁ hzv₁ heq
      · by_cases hp₁ : P z₁ <;> by_cases hp₂ : P z₂ <;>
          simp only [glueReal, hp₁, hp₂, ↓reduceDIte] at heq
        · exact congrArg Subtype.val (h1_inj heq)
        · exact False.elim (Finset.disjoint_left.mp hdisj
            (h1_mem ⟨z₁, hp₁⟩ fun h ↦ hzv₁ (congrArg Subtype.val h))
            (heq ▸ h2_mem ⟨z₂, Or.inr hp₂⟩ fun h ↦ hzv₂ (congrArg Subtype.val h)))
        · exact False.elim (Finset.disjoint_left.mp hdisj
            (h1_mem ⟨z₂, hp₂⟩ fun h ↦ hzv₂ (congrArg Subtype.val h))
            (heq.symm ▸ h2_mem ⟨z₁, Or.inr hp₁⟩ fun h ↦ hzv₁ (congrArg Subtype.val h)))
        · exact congrArg Subtype.val (h2_inj heq)
    · intro z hz; by_cases hpz : P z <;> simp only [glueReal, hpz, ↓reduceDIte]
      · exact hF₁_sub (h1_mem ⟨z, hpz⟩ fun h ↦ hz (congrArg Subtype.val h))
      · exact hF₂_sub (h2_mem ⟨z, Or.inr hpz⟩ fun h ↦ hz (congrArg Subtype.val h))
  · rintro ⟨w₁, w₂⟩ hp ⟨w₁', w₂'⟩ hp' hΦ
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    obtain ⟨_, h1_r, _, h1_wt⟩ := hf₁_spec w₁ hp.1
    obtain ⟨_, h2_r, _, h2_wt⟩ := hf₂_spec w₂ hp.2
    obtain ⟨_, h1'_r, _, h1'_wt⟩ := hf₁_spec w₁' hp'.1
    obtain ⟨_, h2'_r, _, h2'_wt⟩ := hf₂_spec w₂' hp'.2
    have hw₁_eq : w₁ = w₁' := by
      ext ⟨e, he⟩; induction e using Sym2.ind with | _ a b
      have he' : s(a.1, b.1) ∈ T.edgeSet :=
        T.mem_edgeSet.mpr (show T.Adj a.1 b.1 from T₁.mem_edgeSet.mp he)
      have h_ab := congrFun hΦ ⟨s(a.1, b.1), he'⟩
      dsimp only [Φ] at h_ab; rw [dotProductEdgeWeights_mk, dotProductEdgeWeights_mk] at h_ab
      have ha : P a.1 := a.2; have hb : P b.1 := b.2
      simp only [glueReal, ha, hb, ↓reduceDIte] at h_ab
      exact ((dotProductEdgeWeights_mk T₁ (f₁Of w₁) he).symm.trans
        (congrFun h1_wt ⟨s(a, b), he⟩)).symm.trans
        (h_ab.trans ((dotProductEdgeWeights_mk T₁ (f₁Of w₁') he).symm.trans
          (congrFun h1'_wt ⟨s(a, b), he⟩)))
    have hw₂_eq : w₂ = w₂' := by
      ext ⟨e, he⟩; induction e using Sym2.ind with | _ a b
      have he' : s(a.1, b.1) ∈ T.edgeSet :=
        T.mem_edgeSet.mpr (show T.Adj a.1 b.1 from T₂.mem_edgeSet.mp he)
      have h_ab := congrFun hΦ ⟨s(a.1, b.1), he'⟩
      dsimp only [Φ] at h_ab; rw [dotProductEdgeWeights_mk, dotProductEdgeWeights_mk] at h_ab
      have evalRight : ∀ (wA : T₁.edgeSet → ℝ) (wB : T₂.edgeSet → ℝ)
          (h1r : f₁Of wA r₁ = x) (hBr : f₂Of wB r₂ = x) (c : cutRightSet T v u₀),
          glueReal wA wB c.1 = f₂Of wB c := by
        intro wA wB h1r hBr c; rcases c with ⟨zc, rfl | hzc⟩
        · simp only [glueReal, P, Reachable.refl zc, ↓reduceDIte]
          change f₁Of wA r₁ = f₂Of wB r₂; rw [h1r, hBr]
        · simp only [glueReal, P, hzc, ↓reduceDIte]
      rw [evalRight w₁ w₂ h1_r h2_r a, evalRight w₁ w₂ h1_r h2_r b,
        evalRight w₁' w₂' h1'_r h2'_r a, evalRight w₁' w₂' h1'_r h2'_r b] at h_ab
      exact ((dotProductEdgeWeights_mk T₂ (f₂Of w₂) he).symm.trans
        (congrFun h2_wt ⟨s(a, b), he⟩)).symm.trans
        (h_ab.trans ((dotProductEdgeWeights_mk T₂ (f₂Of w₂') he).symm.trans
          (congrFun h2'_wt ⟨s(a, b), he⟩)))
    exact Prod.ext hw₁_eq hw₂_eq

end TreeDecompositionAndGluing

end Papers.arxiv_2409_09683
