module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dohun Kim, Minyoung Kim, Sarah Meng Li,
   Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware", arXiv:2405.19891
   (v1), https://arxiv.org/abs/2405.19891. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19891.SteinerRouting

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Row Reduction and Recursive `PermRowCol` CNOT Synthesis

Formalization of row-reduction Steiner walks (`proc:row walk`, `eqn:cancellation`) and recursive
connectivity-aware CNOT circuit synthesis (`PermRowCol`) from Section 2.3.2 of Dohun Kim, Minyoung
Kim, Sarah Meng Li, and Michele Mosca, "Improving the Fidelity of CNOT Circuits on NISQ Hardware"
(`arXiv:2405.19891v1`), under standard Lean axioms.

## Main declarations

- **Row reduction walks**: `rowReductionTerminals`, `existsUnique_rowReductionTerminals`,
  `rowWalkPass1`, `rowWalkPass2`, `rowWalkOps`, `rowWalkOps_allowed`,
  `applyRowOpList_rowWalkPass2_root`, `rowWalkOps_cancellation`, `rowWalkOps_preserves_col`.
- **Recursive `PermRowCol` synthesis**: `IsPartiallyReduced`,
  `exists_perm_of_isPartiallyReduced_le_one`, `minEdgeSteinerTreeInActive`,
  `minEdgeSteinerTreeInActive_spec`, `PermRowColStep`, `PermRowColStep.ops`, `permRowColStep`,
  `permRowColStep_spec`, `permRowColLoop`, `permRowColOps`, `permRowColPerm`,
  `permRowCol_correct`, `permRowColMappedOps`, `permRowColMappedPerm`, `permRowCol_mapped_correct`.

## Source correspondence

Corresponds to `scripts/2-newprelim.tex` (`arXiv:2405.19891v1`, lines 788–828): `\label{proc:row
walk}`, and recursive `PermRowCol` synthesis up to a SWAP circuit.

## Formalization Notes

None.
-/

open scoped Matrix

namespace Papers.arxiv_2405_19891

open SimpleGraph Finset

public section

private noncomputable def vertsFilter {V : Type*} [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (P : T.verts → Prop) : Finset T.verts :=
  @Finset.filter T.verts P (Classical.decPred P) (@Finset.univ T.verts (Fintype.ofFinite T.verts))

@[simp] private lemma mem_vertsFilter {V : Type*} [Finite V] {G : SimpleGraph V} {T : G.Subgraph}
    {P : T.verts → Prop} {v : T.verts} : v ∈ vertsFilter T P ↔ P v :=
  (@Finset.mem_filter T.verts P (Classical.decPred P)
    (@Finset.univ T.verts (Fintype.ofFinite T.verts)) v).trans
    (and_iff_right (@Finset.mem_univ T.verts (Fintype.ofFinite T.verts) v))

/-! ### 6. Row Reduction Walks (`proc:row walk` and `eqn:cancellation`) -/

section RowReduction

variable {V W : Type*}

private lemma zmod2_eq_one_iff_ne_zero {x : ZMod 2} : x = 1 ↔ x ≠ 0 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> decide

private lemma zmod2_mul_eq_ite (a b : ZMod 2) : a * b = if a ≠ 0 then b else 0 := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) a with rfl | rfl <;> simp

/-- Terminal set $S_1 \subseteq \mathrm{active}$ solving
$\bigoplus_{k \in S_1} r_k = e_{\mathrm{col}}^\top$ for an invertible matrix `M`. -/
noncomputable def rowReductionTerminals [Fintype V] [DecidableEq V] (M : Matrix V V (ZMod 2))
    (active : Finset V) (col : V) : Finset V :=
  active.filter fun k ↦ M⁻¹ col k ≠ 0

lemma rowReductionTerminals_def [Fintype V] [DecidableEq V] (M : Matrix V V (ZMod 2))
    (active : Finset V) (col : V) :
    rowReductionTerminals M active col = active.filter fun k ↦ M⁻¹ col k ≠ 0 := by rfl

@[simp, grind =] lemma mem_rowReductionTerminals_iff [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} {active : Finset V} {col k : V} :
    k ∈ rowReductionTerminals M active col ↔ k ∈ active ∧ M⁻¹ col k ≠ 0 := Finset.mem_filter

/-- Existence and uniqueness of the row-reduction terminal set $S_1 \subseteq \mathrm{active}$
satisfying $\bigoplus_{k \in S_1} M_{k, j} = \mathbf{1}_{j = \mathrm{col}}$ (`eqn:cancellation`),
together with $r \in S_1$. -/
theorem existsUnique_rowReductionTerminals [Fintype V] [DecidableEq V]
    {M : Matrix V V (ZMod 2)} (hM : IsUnit M) {active activeCols : Finset V} {r col : V}
    (hcol_mem : col ∈ activeCols) (hcol : ∀ u : V, M u col = if u = r then 1 else 0)
    (hzero_out : ∀ u ∈ active, ∀ j ∉ activeCols, M u j = 0)
    (hzero_in : ∀ u ∉ active, ∀ j ∈ activeCols, M u j = 0) :
    let S₁ := rowReductionTerminals M active col
    (S₁ ⊆ active ∧ r ∈ S₁ ∧ ∀ j : V, ∑ k ∈ S₁, M k j = if j = col then 1 else 0) ∧
      ∀ S' : Finset V, (∀ j : V, ∑ k ∈ S', M k j = if j = col then 1 else 0) → S' = S₁ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hinvL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hinv_inact : ∀ u ∉ active, M⁻¹ col u = 0 := by
    let v : V → ZMod 2 := fun k ↦ if k ∉ active then M⁻¹ col k else 0
    have hvM : Matrix.vecMul v M = 0 := by
      ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      by_cases hj : j ∈ activeCols
      · exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k ∈ active
          · simp [v, hk]
          · simp [v, hk, hzero_in k hk j hj]
      · have hcol_ne : col ≠ j := fun h ↦ hj (h ▸ hcol_mem)
        have h0 : (M⁻¹ * M) col j = 0 := by rw [hinvL, Matrix.one_apply]; simp [hcol_ne]
        rw [Matrix.mul_apply] at h0; rw [← h0]
        exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : k ∈ active
          · simp [v, hk, hzero_out k hk j hj]
          · simp [v, hk]
    intro u hu
    have h := congr_fun (congrArg (Matrix.vecMul · M⁻¹) hvM) u
    rw [Matrix.vecMul_vecMul, hinvR, Matrix.vecMul_one, Matrix.zero_vecMul] at h
    simpa [v, hu] using h
  let S₁ := rowReductionTerminals M active col
  have hS₁_eq : S₁ = Finset.univ.filter fun k ↦ M⁻¹ col k ≠ 0 := by
    ext k; simp only [S₁, mem_rowReductionTerminals_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, and_iff_right_iff_imp]
    intro hk; by_contra hna; exact hk (hinv_inact k hna)
  have hsum : ∀ j : V, ∑ k ∈ S₁, M k j = if j = col then 1 else 0 := fun j ↦ by
    have h1 : (M⁻¹ * M) col j = if j = col then 1 else 0 := by
      rw [hinvL, Matrix.one_apply]; by_cases h : j = col
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [← h1, Matrix.mul_apply, hS₁_eq, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ (zmod2_mul_eq_ite _ _).symm
  have hrS₁ : r ∈ S₁ := by
    have h := hsum col; simp only [↓reduceIte, hcol] at h; by_contra hnr
    rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ r from fun e ↦ hnr (e ▸ hk)]] at h
    exact one_ne_zero h.symm
  refine ⟨⟨Finset.filter_subset _ _, hrS₁, hsum⟩, fun S' hS' ↦ ?_⟩
  change S' = S₁; rw [hS₁_eq]; ext u
  let w : V → ZMod 2 := fun k ↦ if k ∈ S' then 1 else 0
  have hwM : ∀ j : V, (Matrix.vecMul w M) j = if j = col then 1 else 0 := fun j ↦ by
    rw [← hS' j, show S' = Finset.univ.filter (· ∈ S') by ext; simp, Finset.sum_filter,
      Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ S' <;> simp [w, hk]
  have hwu : w u = M⁻¹ col u := by
    rw [show w u = (Matrix.vecMul (Matrix.vecMul w M) M⁻¹) u by
      rw [Matrix.vecMul_vecMul, hinvR, Matrix.vecMul_one], Matrix.vecMul, dotProduct]
    simp [hwM]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hwu, w]
  by_cases hu : u ∈ S' <;> simp [hu]

/-- First top-down traversal of row reduction (`proc:row walk`): traverse Steiner nodes
`v ∈ T.verts \ S₁` (`v ≠ r`) in nondecreasing depth order, emitting `(v, parent(v))`. -/
noncomputable def rowWalkPass1 [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  (treeNodesAsc T r (vertsFilter T fun v ↦ v.1 ∉ S₁ ∧ v ≠ r)).map fun v ↦
    (v.1, (hT.treeParent r v).1)

/-- Second bottom-up traversal of row reduction (`proc:row walk`): traverse all non-root nodes
`w ∈ T.verts \ {r}` in nonincreasing depth order, emitting `(w, parent(w))`. -/
noncomputable def rowWalkPass2 [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  (treeNodesDesc T r (vertsFilter T (· ≠ r))).map fun v ↦ (v.1, (hT.treeParent r v).1)

/-- Every row operation in `rowWalkPass1` acts along an edge of `T` (hence of `G`). -/
theorem rowWalkPass1_allowed [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : IsAllowedRowOps G (rowWalkPass1 S₁ T hT r) := by
  rw [isAllowedRowOps_iff]; intro p hp; rw [rowWalkPass1, List.mem_map] at hp
  rcases hp with ⟨v, hv, rfl⟩
  exact T.adj_sub (hT.adj_treeParent (by simpa using hv : v.1 ∉ S₁ ∧ v ≠ r).2).symm

lemma rowWalkPass1_endpoints_mem [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) :
    ∀ p ∈ rowWalkPass1 S₁ T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.1 ≠ r.1 := by
  intro p hp; rw [rowWalkPass1, List.mem_map] at hp; rcases hp with ⟨v, hv, rfl⟩
  have hv' : v.1 ∉ S₁ ∧ v ≠ r := by simpa using hv
  exact ⟨v.2, (hT.treeParent r v).2, fun h ↦ hv'.2 (Subtype.ext h)⟩

/-- Every row operation in `rowWalkPass2` acts along an edge of `T` (hence of `G`). -/
theorem rowWalkPass2_allowed [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : IsAllowedRowOps G (rowWalkPass2 T hT r) := by
  rw [isAllowedRowOps_iff]; intro p hp; rw [rowWalkPass2, List.mem_map] at hp
  rcases hp with ⟨v, hv, rfl⟩; exact T.adj_sub (hT.adj_treeParent (by simpa using hv)).symm

lemma rowWalkPass2_endpoints_mem [Finite V] {G : SimpleGraph V} (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) :
    ∀ p ∈ rowWalkPass2 T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.1 ≠ r.1 := by
  intro p hp; rw [rowWalkPass2, List.mem_map] at hp; rcases hp with ⟨v, hv, rfl⟩
  have hvr : v ≠ r := by simpa using hv
  exact ⟨v.2, (hT.treeParent r v).2, fun h ↦ hvr (Subtype.ext h)⟩

private lemma sum_rowOpMatrix_mul_of_mem [Fintype V] [DecidableEq V] {c t : V}
    {U : Finset V} (ht : t ∈ U) (N : Matrix V W (ZMod 2)) (j : W) :
    (∑ i ∈ U, (rowOpMatrix c t * N) i j) = (∑ i ∈ U, N i j) + N c j := by
  have hpt : ∀ i : V, (rowOpMatrix c t * N) i j = N i j + if i = t then N c j else 0 := fun i ↦ by
    rw [rowOpMatrix_mul_apply]; split_ifs with h <;> simp [h]
  simp [hpt, Finset.sum_add_distrib, ht]

private lemma sum_verts_rowWalkPass1_aux [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) [DecidablePred (· ∈ T.verts)] (hT : T.coe.IsTree) (r : T.verts)
    (L : List T.verts) (hno : ∀ v ∈ L, v ≠ r)
    (hasc : L.Pairwise fun u v ↦ T.coe.vertexLength r u ≤ T.coe.vertexLength r v)
    (N : Matrix V W (ZMod 2)) (j : W) :
    (∑ u ∈ Finset.univ.filter (· ∈ T.verts),
      applyRowOpList (L.map fun v ↦ (v.1, (hT.treeParent r v).1)) N u j) =
      (∑ u ∈ Finset.univ.filter (· ∈ T.verts), N u j) + (L.map fun v ↦ N v.1 j).sum := by
  induction L generalizing N with
  | nil => simp
  | cons v rest ih =>
    rw [List.pairwise_cons] at hasc
    have hvr : v ≠ r := hno v List.mem_cons_self
    have hrest_eq : (rest.map fun w ↦ (rowOpMatrix v.1 (hT.treeParent r v).1 * N) w.1 j) =
        rest.map fun w ↦ N w.1 j := List.map_congr_left fun w hw ↦ by
      have hlen_w := hasc.1 w hw; have hlen_p := hT.vertexLength_treeParent_add_one hvr
      simp [rowOpMatrix_mul_apply,
        show w.1 ≠ (hT.treeParent r v).1 from fun h ↦ by rw [Subtype.ext h] at hlen_w; omega]
    rw [List.map_cons, applyRowOpList_cons,
      ih (fun w hw ↦ hno w (List.mem_cons_of_mem v hw)) hasc.2, hrest_eq,
      sum_rowOpMatrix_mul_of_mem (by simp [(hT.treeParent r v).2]), List.map_cons,
      List.sum_cons, add_assoc]

private lemma applyRowOpList_child_to_parent_root [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts) (L : List T.verts)
    (hnd : L.Nodup) (hno : ∀ v ∈ L, v ≠ r)
    (hup : ∀ v ∈ L, hT.treeParent r v ≠ r → hT.treeParent r v ∈ L)
    (hdesc : L.Pairwise fun u v ↦ T.coe.vertexLength r v ≤ T.coe.vertexLength r u)
    (N : Matrix V W (ZMod 2)) (j : W) :
    applyRowOpList (L.map fun v ↦ (v.1, (hT.treeParent r v).1)) N r.1 j =
      ∑ u ∈ insert r.1 (L.map Subtype.val).toFinset, N u j := by
  induction L generalizing N with
  | nil => simp
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hdesc
    have hwr : w ≠ r := hno w List.mem_cons_self
    have hup_rest : ∀ v ∈ rest, hT.treeParent r v ≠ r → hT.treeParent r v ∈ rest :=
      fun v hv hp ↦ by
        rcases List.mem_cons.mp (hup v (List.mem_cons_of_mem w hv) hp) with h_eq | h_rest
        · have hlen_v := hdesc.1 v hv
          have hlen_p := hT.vertexLength_treeParent_add_one (hno v (List.mem_cons_of_mem w hv))
          rw [h_eq] at hlen_p; omega
        · exact h_rest
    have hp_mem : (hT.treeParent r w).1 ∈ insert r.1 (rest.map Subtype.val).toFinset := by
      by_cases hpr : hT.treeParent r w = r
      · simp [hpr]
      · have hpw_ne : hT.treeParent r w ≠ w := fun h ↦ by
          have := hT.vertexLength_treeParent_add_one hwr; rw [h] at this; omega
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
          (List.mem_map_of_mem (List.mem_of_ne_of_mem hpw_ne (hup w List.mem_cons_self hpr))))
    have hw_notMem : w.1 ∉ insert r.1 (rest.map Subtype.val).toFinset := by
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h ↦ hwr (Subtype.ext h), fun x hx hxw ↦ hnd.1 (Subtype.ext hxw ▸ hx)⟩
    rw [List.map_cons, applyRowOpList_cons, ih hnd.2
      (fun v hv ↦ hno v (List.mem_cons_of_mem w hv)) hup_rest hdesc.2,
      sum_rowOpMatrix_mul_of_mem hp_mem, add_comm,
      ← Finset.sum_insert (f := fun u ↦ N u j) hw_notMem,
      show insert w.1 (insert r.1 (rest.map Subtype.val).toFinset) =
        insert r.1 ((w :: rest).map Subtype.val).toFinset by ext x; simp [or_left_comm]]

/-- Subtree-sum theorem for `rowWalkPass2`: for any matrix `N`, `rowWalkPass2` accumulates the sum
of all rows in `T.verts` into the root row `r`. -/
theorem applyRowOpList_rowWalkPass2_root [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) [DecidablePred (· ∈ T.verts)] (hT : T.coe.IsTree) (r : T.verts)
    (N : Matrix V W (ZMod 2)) (j : W) :
    applyRowOpList (rowWalkPass2 T hT r) N r.1 j =
      ∑ u ∈ Finset.univ.filter (· ∈ T.verts), N u j := by
  unfold rowWalkPass2
  rw [applyRowOpList_child_to_parent_root T hT r _ (nodup_treeNodesDesc _ _ _)
    (fun v hv ↦ by simpa using hv) (fun v _ hp ↦ by simp [hp]) (pairwise_treeNodesDesc _ _ _) N j]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, mem_treeNodesDesc,
    mem_vertsFilter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun e ↦ e ▸ r.2) (fun ⟨v, _, e⟩ ↦ e ▸ v.2), fun hu ↦
    if hur : u = r.1 then Or.inl hur
    else Or.inr ⟨⟨u, hu⟩, fun h ↦ hur (congrArg Subtype.val h), rfl⟩⟩

/-- Combined row-reduction walk `ℓ₁` (`proc:row walk`): returns `[]` when `S₁.card ≤ 1` and
`rowWalkPass1 ++ rowWalkPass2` when `1 < S₁.card`. -/
noncomputable def rowWalkOps [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : List (V × V) :=
  if S₁.card ≤ 1 then [] else rowWalkPass1 S₁ T hT r ++ rowWalkPass2 T hT r

lemma rowWalkOps_def [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) :
    rowWalkOps S₁ T hT r =
      if S₁.card ≤ 1 then [] else rowWalkPass1 S₁ T hT r ++ rowWalkPass2 T hT r := by rfl

/-- Every row operation in `rowWalkOps` is allowed on hardware graph `G`. -/
theorem rowWalkOps_allowed [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) : IsAllowedRowOps G (rowWalkOps S₁ T hT r) := by
  unfold rowWalkOps; split_ifs
  · simp
  · exact isAllowedRowOps_append.mpr ⟨rowWalkPass1_allowed S₁ T hT r, rowWalkPass2_allowed T hT r⟩

lemma rowWalkOps_endpoints_mem [Finite V] {G : SimpleGraph V} (S₁ : Finset V) (T : G.Subgraph)
    (hT : T.coe.IsTree) (r : T.verts) :
    ∀ p ∈ rowWalkOps S₁ T hT r, p.1 ∈ T.verts ∧ p.2 ∈ T.verts ∧ p.1 ≠ r.1 := by
  unfold rowWalkOps; split_ifs
  · simp
  · intro p hp; rcases List.mem_append.mp hp with h1 | h2
    · exact rowWalkPass1_endpoints_mem S₁ T hT r p h1
    · exact rowWalkPass2_endpoints_mem T hT r p h2

/-- Cancellation correctness of `rowWalkOps` (`eqn:cancellation`): if `r ∈ S₁ ⊆ T.verts` and the
rows of `M` in `S₁` sum to `e_colᵀ`, then `rowWalkOps` reduces row `r` to `e_colᵀ`. -/
theorem rowWalkOps_cancellation [Fintype V] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts)
    (hrS : r.1 ∈ S₁) (hsub : (S₁ : Set V) ⊆ T.verts)
    (M : Matrix V W (ZMod 2)) (col : W)
    (hsum : ∀ j : W, ∑ k ∈ S₁, M k j = if j = col then 1 else 0) (j : W) :
    applyRowOpList (rowWalkOps S₁ T hT r) M r.1 j = if j = col then 1 else 0 := by
  classical
  unfold rowWalkOps
  by_cases hcard : S₁.card ≤ 1
  · simp only [hcard, ↓reduceIte, applyRowOpList_nil]
    have hS : S₁ = {r.1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hrS, fun x hx ↦
      Finset.card_le_one.mp hcard x hx r.1 hrS⟩
    simpa [hS] using hsum j
  · simp only [hcard, ↓reduceIte, applyRowOpList_append]
    rw [applyRowOpList_rowWalkPass2_root, ← hsum j]; unfold rowWalkPass1
    let L := treeNodesAsc T r (vertsFilter T fun v ↦ v.1 ∉ S₁ ∧ v ≠ r)
    rw [sum_verts_rowWalkPass1_aux T hT r L
      (fun v hv ↦ (by simpa [L] using hv : v.1 ∉ S₁ ∧ v ≠ r).2) (pairwise_treeNodesAsc _ _ _)]
    have hnd : (L.map Subtype.val).Nodup := (nodup_treeNodesAsc _ _ _).map Subtype.val_injective
    have hLsum : (L.map fun v ↦ M v.1 j).sum =
        ∑ u ∈ Finset.univ.filter (fun u : V ↦ u ∈ T.verts ∧ u ∉ S₁), M u j := by
      rw [show (L.map fun v ↦ M v.1 j) = (L.map Subtype.val).map (fun u ↦ M u j) by
        rw [List.map_map]; rfl, ← List.sum_toFinset _ hnd]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [List.mem_toFinset, List.mem_map, mem_treeNodesAsc, mem_vertsFilter,
        Finset.mem_filter, Finset.mem_univ, true_and, L]
      refine ⟨fun ⟨v, hv, e⟩ ↦ ⟨e ▸ v.2, e ▸ hv.1⟩, fun ⟨huT, huS⟩ ↦
        ⟨⟨u, huT⟩, ⟨huS, fun h ↦ huS ?_⟩, rfl⟩⟩
      have heq : u = r.1 := congrArg Subtype.val h
      exact heq.symm ▸ hrS
    have hsplit : Finset.univ.filter (· ∈ T.verts) =
        S₁ ∪ Finset.univ.filter (fun u : V ↦ u ∈ T.verts ∧ u ∉ S₁) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun hu ↦ if h : u ∈ S₁ then Or.inl h else Or.inr ⟨hu, h⟩,
        fun h ↦ h.elim (fun hs ↦ hsub hs) And.left⟩
    have hdisj : Disjoint S₁ (Finset.univ.filter fun u : V ↦ u ∈ T.verts ∧ u ∉ S₁) :=
      Finset.disjoint_left.mpr fun u huS huF ↦ (Finset.mem_filter.mp huF).2.2 huS
    rw [hLsum, hsplit, Finset.sum_union hdisj, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Column-preservation of `rowWalkOps`: because every source row in `rowWalkOps` is `≠ r`, the
already-reduced pivot column `col` (`e_r`) remains unchanged. -/
theorem rowWalkOps_preserves_col [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (S₁ : Finset V) (T : G.Subgraph) (hT : T.coe.IsTree) (r : T.verts)
    (M : Matrix V W (ZMod 2)) (col : W)
    (hcol : ∀ u : V, M u col = if u = r.1 then 1 else 0) (u : V) :
    applyRowOpList (rowWalkOps S₁ T hT r) M u col = if u = r.1 then 1 else 0 := by
  rw [applyRowOpList_col_eq_of_forall_fst_ne _ M
    (fun p hp ↦ (rowWalkOps_endpoints_mem S₁ T hT r p hp).2.2)
    (fun x hx ↦ by simp [hcol x, hx]), hcol u]

end RowReduction

/-! ### 7. Recursive `PermRowCol` Synthesis -/

section PermRowColSynthesis

/-- Invariant of recursive `PermRowCol` elimination on active rows `active` and active columns
`activeCols`: `M` is invertible, `activeCols.card = active.card`, active rows vanish outside
`activeCols`, inactive rows vanish inside `activeCols`, and every eliminated row outside `active`
has a unique `1` (located outside `activeCols`). -/
def IsPartiallyReduced {V : Type*} [Fintype V] [DecidableEq V]
    (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) : Prop :=
  IsUnit M ∧ activeCols.card = active.card ∧
    (∀ u ∈ active, ∀ j ∉ activeCols, M u j = 0) ∧
    (∀ u ∉ active, ∀ j ∈ activeCols, M u j = 0) ∧
    (∀ u ∉ active, ∃! j : V, j ∉ activeCols ∧ M u j = 1)

lemma isPartiallyReduced_def {V : Type*} [Fintype V] [DecidableEq V]
    (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) :
    IsPartiallyReduced active activeCols M =
      (IsUnit M ∧ activeCols.card = active.card ∧
        (∀ u ∈ active, ∀ j ∉ activeCols, M u j = 0) ∧
        (∀ u ∉ active, ∀ j ∈ activeCols, M u j = 0) ∧
        (∀ u ∉ active, ∃! j : V, j ∉ activeCols ∧ M u j = 1)) := by rfl

@[simp, grind =] lemma isPartiallyReduced_iff {V : Type*} [Fintype V] [DecidableEq V]
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)} :
    IsPartiallyReduced active activeCols M ↔
      IsUnit M ∧ activeCols.card = active.card ∧
        (∀ u ∈ active, ∀ j ∉ activeCols, M u j = 0) ∧
        (∀ u ∉ active, ∀ j ∈ activeCols, M u j = 0) ∧
        (∀ u ∉ active, ∃! j : V, j ∉ activeCols ∧ M u j = 1) := by rfl

/-- Base case `active.card ≤ 1` of `IsPartiallyReduced`: `M` is a permutation matrix. -/
theorem exists_perm_of_isPartiallyReduced_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {active activeCols : Finset V} {M : Matrix V V (ZMod 2)} (hcard : active.card ≤ 1)
    (hred : IsPartiallyReduced active activeCols M) :
    ∃ σ : Equiv.Perm V, ∀ u j : V, M u j = if σ u = j then 1 else 0 := by
  rcases hred with ⟨hM, hccard, hzero_out, hzero_in, hex_inact⟩
  have hex : ∀ u : V, ∃! j : V, M u j = 1 := fun u ↦ by
    by_cases hu : u ∈ active
    · obtain ⟨col, hcol⟩ := candidatePivotCols_nonempty_of_isUnit hM u
      have hcol_ne : M u col ≠ 0 := mem_candidatePivotCols_iff.mp hcol
      have hcol_mem : col ∈ activeCols := by by_contra hnc; exact hcol_ne (hzero_out u hu col hnc)
      refine ⟨col, zmod2_eq_one_iff_ne_zero.mpr hcol_ne, fun j hj ↦ ?_⟩
      have hj_mem : j ∈ activeCols := by
        by_contra hnj; exact one_ne_zero (hj.symm.trans (hzero_out u hu j hnj))
      exact Finset.card_le_one.mp (hccard ▸ hcard) j hj_mem col hcol_mem
    · rcases hex_inact u hu with ⟨j, ⟨_, hj1⟩, huniq⟩
      exact ⟨j, hj1, fun j' hj' ↦ huniq j'
        ⟨fun hj'm ↦ one_ne_zero (hj'.symm.trans (hzero_in u hu j' hj'm)), hj'⟩⟩
  let f : V → V := fun u ↦ (hex u).choose
  have hMf : ∀ u j : V, M u j = if f u = j then 1 else 0 := fun u j ↦ by
    by_cases hfj : f u = j
    · subst hfj; simp only [↓reduceIte]; exact (hex u).choose_spec.1
    · simp only [hfj, ↓reduceIte]; by_contra hne
      exact hfj ((hex u).choose_spec.2 j (zmod2_eq_one_iff_ne_zero.mpr hne)).symm
  have hinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hf_inj : Function.Injective f := fun u₁ u₂ hfu ↦ by
    have hrow : ∀ j : V, M u₁ j = M u₂ j := fun j ↦ by rw [hMf, hMf, hfu]
    have h12 : (M * M⁻¹) u₁ u₂ = (M * M⁻¹) u₂ u₂ := by simp only [Matrix.mul_apply, hrow]
    rw [hinvR, Matrix.one_apply, Matrix.one_apply_eq] at h12
    by_contra hne; simp [hne] at h12
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hMf⟩

private def liftSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : (G.induce s).Subgraph) : G.Subgraph where
  verts := Subtype.val '' T.verts
  Adj u v := ∃ hu : u ∈ s, ∃ hv : v ∈ s, T.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by rintro _ _ ⟨_, _, h⟩; exact T.adj_sub h
  edge_vert := by rintro u _ ⟨hu, _, h⟩; exact ⟨⟨u, hu⟩, T.edge_vert h, rfl⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩

private def liftSubgraphIso {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : (G.induce s).Subgraph) : T.coe ≃g (liftSubgraph G s T).coe where
  toFun u := ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
  invFun x :=
    ⟨⟨x.1, by rcases x.2 with ⟨w, _, hwx⟩; exact hwx ▸ w.2⟩,
      by rcases x.2 with ⟨w, hw, hwx⟩; exact (Subtype.ext hwx : w = (⟨x.1, hwx ▸ w.2⟩ : s)) ▸ hw⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' {a b} := ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.1.2, b.1.2, h⟩⟩

private def restrictSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : G.Subgraph) : (G.induce s).Subgraph :=
  ⟨Subtype.val ⁻¹' T.verts, fun u v ↦ T.Adj u.1 v.1, T.adj_sub, T.edge_vert, ⟨fun _ _ h ↦ h.symm⟩⟩

private def restrictSubgraphIso {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : G.Subgraph) (hsub : T.verts ⊆ s) : (restrictSubgraph G s T).coe ≃g T.coe :=
  ⟨⟨fun u ↦ ⟨u.1.1, u.2⟩, fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, Iff.rfl⟩

private lemma liftSubgraph_restrictSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V)
    (T : G.Subgraph) (hsub : T.verts ⊆ s) : liftSubgraph G s (restrictSubgraph G s T) = T := by
  ext u v
  · exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hu ↦ ⟨⟨u, hsub hu⟩, hu, rfl⟩⟩
  · exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hsub (T.edge_vert h), hsub (T.edge_vert h.symm), h⟩⟩

private lemma card_edgeFinset'_liftSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (active : Finset V) (T : (G.induce (active : Set V)).Subgraph) :
    (liftSubgraph G (active : Set V) T).edgeFinset'.card = T.edgeFinset'.card := by
  symm; refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he; rw [Subgraph.mem_edgeFinset'] at he ⊢
    induction e using Sym2.ind with | _ u v => exact ⟨u.2, v.2, (Subgraph.mem_edgeSet ..).mp he⟩
  · exact fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h
  · intro e he; rw [Subgraph.mem_edgeFinset'] at he
    induction e using Sym2.ind with | _ u v =>
    rcases he with ⟨hu, hv, hadj⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (Subgraph.mem_edgeFinset' ..).mpr hadj, rfl⟩

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G ≃g G.induce Set.univ :=
  ⟨⟨fun u ↦ ⟨u, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private def induceEraseIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (active : Finset V)
    (r : (active : Set V)) :
    (G.induce (active : Set V)).induce {u | u ≠ r} ≃g G.induce (active.erase r.1 : Set V) where
  toFun u := ⟨u.1.1, Finset.mem_coe.mpr
    (Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h), Finset.mem_coe.mp u.1.2⟩)⟩
  invFun x := ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp x.2))⟩,
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp x.2)).1 (congrArg Subtype.val h)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Minimum-edge Steiner tree spanning `S` inside `G.induce (active : Set V)`, lifted back to
`G.Subgraph` (defaulting to `⊥` if the active subgraph is disconnected). -/
noncomputable def minEdgeSteinerTreeInActive {V : Type*}
    (G : SimpleGraph V) (active S : Finset V) : G.Subgraph := by
  classical
  exact if hconn : (G.induce (active : Set V)).Connected then
    liftSubgraph G (active : Set V)
      (SimpleGraph.exists_isSteinerTree_attains_sInf hconn (Subtype.val ⁻¹' (S : Set V))
        (sym2Weight (fun _ _ : (active : Set V) ↦ (1 : ℝ)))).choose
  else ⊥

/-- Specification of `minEdgeSteinerTreeInActive`: whenever `G.induce active` is connected and
`S ⊆ active`, the returned subgraph is a Steiner tree for `S` inside `active` minimizing edge
count among all Steiner trees for `S` contained in `active`. -/
theorem minEdgeSteinerTreeInActive_spec {V : Type*} [Fintype V]
    {G : SimpleGraph V} {active S : Finset V}
    (hconn : (G.induce (active : Set V)).Connected) (hS : (S : Set V) ⊆ (active : Set V)) :
    let T := minEdgeSteinerTreeInActive G active S
    IsSteinerTreeSolution G (S : Set V) T ∧ T.verts ⊆ (active : Set V) ∧
      ∀ T' : G.Subgraph, T'.verts ⊆ (active : Set V) → IsSteinerTreeSolution G (S : Set V) T' →
        weightedSteinerCost (fun _ _ ↦ 1) T ≤ weightedSteinerCost (fun _ _ ↦ 1) T' := by
  classical
  dsimp only
  set hT := SimpleGraph.exists_isSteinerTree_attains_sInf hconn
    (Subtype.val ⁻¹' (S : Set V)) (sym2Weight (fun _ _ : (active : Set V) ↦ (1 : ℝ)))
  have hdef : minEdgeSteinerTreeInActive G active S = liftSubgraph G (active : Set V) hT.choose :=
    by unfold minEdgeSteinerTreeInActive; simp only [hconn, ↓reduceDIte]
  rw [hdef]; obtain ⟨hTsub_st, hTsub_min⟩ := hT.choose_spec
  refine ⟨isSteinerTreeSolution_iff.mpr (SimpleGraph.isSteinerTree_iff.mpr
    ⟨(liftSubgraphIso G (active : Set V) hT.choose).isTree_iff.mp hTsub_st.isTree,
     fun u hu ↦ ⟨⟨u, hS hu⟩, hTsub_st.subset_verts hu, rfl⟩⟩),
    by rintro _ ⟨w, _, rfl⟩; exact w.2, fun T' hT'_verts hT'_st ↦ ?_⟩
  have hT'_st' : (G.induce (active : Set V)).IsSteinerTree (Subtype.val ⁻¹' (S : Set V))
      (restrictSubgraph G (active : Set V) T') := SimpleGraph.isSteinerTree_iff.mpr
    ⟨(restrictSubgraphIso G (active : Set V) T' hT'_verts).isTree_iff.mpr
      (isSteinerTreeSolution_iff.mp hT'_st).isTree,
     Set.preimage_mono (isSteinerTreeSolution_iff.mp hT'_st).subset_verts⟩
  have hcost : ∀ U : (G.induce (active : Set V)).Subgraph,
      weightedSteinerCost (fun _ _ ↦ 1) (liftSubgraph G (active : Set V) U) =
        (G.induce (active : Set V)).steinerEdgeCost
          (sym2Weight (fun _ _ : (active : Set V) ↦ (1 : ℝ))) U := fun U ↦ by
    rw [weightedSteinerCost_unit, card_edgeFinset'_liftSubgraph,
      ← weightedSteinerCost_unit U, weightedSteinerCost_def]
  rw [hcost hT.choose, ← liftSubgraph_restrictSubgraph G (active : Set V) T' hT'_verts,
    hcost (restrictSubgraph G (active : Set V) T'), hTsub_min]
  refine csInf_le ⟨0, ?_⟩ ⟨restrictSubgraph G (active : Set V) T', hT'_st', rfl⟩
  rintro _ ⟨U, _, rfl⟩; rw [← weightedSteinerCost_def, weightedSteinerCost_unit]
  exact Nat.cast_nonneg _

/-- One recursive reduction step of `PermRowCol`, recording the minimum-weight non-cut pivot row,
minimum-weight pivot column, leaf-pruned minimum-edge column Steiner tree, minimum-edge row
Steiner tree, and emitted column- and row-reduction operations. -/
structure PermRowColStep (V : Type*) (G : SimpleGraph V) where
  /-- Selected minimum-weight non-cut pivot row vertex. -/
  pivotRow : V
  /-- Selected minimum-weight pivot column index. -/
  pivotCol : V
  /-- Leaf-pruned minimum-edge Steiner tree used for column reduction. -/
  colTree : G.Subgraph
  /-- Minimum-edge Steiner tree used for row reduction. -/
  rowTree : G.Subgraph
  /-- Row operations emitted by column reduction (`columnWalkOps`). -/
  colOps : List (V × V)
  /-- Row operations emitted by row reduction (`rowWalkOps`). -/
  rowOps : List (V × V)

/-- Combined row-operation list `colOps ++ rowOps` of a single `PermRowColStep`. -/
def PermRowColStep.ops {V : Type*} {G : SimpleGraph V} (s : PermRowColStep V G) : List (V × V) :=
  s.colOps ++ s.rowOps

lemma PermRowColStep.ops_def {V : Type*} {G : SimpleGraph V} (s : PermRowColStep V G) :
    s.ops = s.colOps ++ s.rowOps := by rfl

private lemma colOps_step_invariants {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.induce (active : Set V)).Connected) (hred : IsPartiallyReduced active activeCols M)
    {r col : V} (hr_act : r ∈ active) (hcol_nz : M r col ≠ 0) :
    let S₀ : Finset V := Finset.univ.filter fun u ↦ M u col ≠ 0
    let T₀ := pruneSteinerTree S₀ r (minEdgeSteinerTreeInActive G active S₀)
    col ∈ activeCols ∧ ∃ hp₀ : IsLeafPrunedSteinerTree G S₀ r T₀,
      let colOps := columnWalkOps S₀ r T₀ hp₀
      let M₁ := applyRowOpList colOps M
      let S₁ := rowReductionTerminals M₁ active col
      IsAllowedRowOps G colOps ∧ IsUnit M₁ ∧
        (∀ u : V, M₁ u col = if u = r then 1 else 0) ∧
        (∀ u ∉ active, ∀ j : V, M₁ u j = M u j) ∧
        (∀ j ∉ activeCols, ∀ u : V, M₁ u j = M u j) ∧
        (∀ u ∈ active, ∀ j ∉ activeCols, M₁ u j = 0) ∧
        (S₁ ⊆ active ∧ r ∈ S₁ ∧ ∀ j : V, ∑ k ∈ S₁, M₁ k j = if j = col then 1 else 0) := by
  have hcol_mem : col ∈ activeCols := by by_contra hnc; exact hcol_nz (hred.2.2.1 r hr_act col hnc)
  let S₀ : Finset V := Finset.univ.filter fun u ↦ M u col ≠ 0
  have hS₀ : (S₀ : Set V) ⊆ (active : Set V) := fun u hu ↦ by
    have hu' : M u col ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    by_contra hna; exact hu' (hred.2.2.2.1 u hna col hcol_mem)
  have hr_S₀ : r ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hcol_nz⟩
  obtain ⟨hT₀_raw, hT₀_raw_verts, _⟩ := minEdgeSteinerTreeInActive_spec hconn hS₀
  let T₀ := pruneSteinerTree S₀ r (minEdgeSteinerTreeInActive G active S₀)
  obtain ⟨hT₀_le, hp₀⟩ := pruneSteinerTree_isSteinerTree hT₀_raw (hT₀_raw.subset_verts hr_S₀)
  have hT₀_verts : T₀.verts ⊆ (active : Set V) := (Subgraph.verts_mono hT₀_le).trans hT₀_raw_verts
  let colOps := columnWalkOps S₀ r T₀ hp₀
  have hcol_allow : IsAllowedRowOps G colOps := columnWalkOps_allowed S₀ r T₀ hp₀
  have hcol_end : ∀ p ∈ colOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V) := fun p hp ↦
    let he := columnWalkOps_endpoints_mem S₀ r T₀ hp₀ p hp; ⟨hT₀_verts he.1, hT₀_verts he.2⟩
  let M₁ := applyRowOpList colOps M
  have hM₁_unit : IsUnit M₁ := isUnit_applyRowOpList colOps M hcol_allow.ne hred.1
  have hM₁_col : ∀ u : V, M₁ u col = if u = r then 1 else 0 :=
    columnWalkOps_correct S₀ r hr_S₀ T₀ hp₀ M col fun u ↦ by
      by_cases h : M u col ≠ 0
      · simp [S₀, zmod2_eq_one_iff_ne_zero.mpr h]
      · push Not at h; simp [S₀, h]
  have hM₁_inact_row : ∀ u ∉ active, ∀ j : V, M₁ u j = M u j := fun u hu j ↦
    applyRowOpList_row_eq_of_forall_snd_ne colOps M
      (fun p hp hpu ↦ hu (by rw [← hpu]; exact Finset.mem_coe.mp (hcol_end p hp).2)) j
  have hM₁_inact_col : ∀ j ∉ activeCols, ∀ u : V, M₁ u j = M u j := fun j hj u ↦
    applyRowOpList_col_eq_of_zero_on colOps M (active : Set V) hcol_end
      (fun x hx ↦ hred.2.2.1 x (Finset.mem_coe.mp hx) j hj) u
  have hM₁_zero_out : ∀ u ∈ active, ∀ j ∉ activeCols, M₁ u j = 0 := fun u hu j hj ↦ by
    rw [hM₁_inact_col j hj u]; exact hred.2.2.1 u hu j hj
  have hM₁_zero_in : ∀ u ∉ active, ∀ j ∈ activeCols, M₁ u j = 0 := fun u hu j hj ↦ by
    rw [hM₁_inact_row u hu j]; exact hred.2.2.2.1 u hu j hj
  exact ⟨hcol_mem, hp₀, hcol_allow, hM₁_unit, hM₁_col, hM₁_inact_row, hM₁_inact_col,
    hM₁_zero_out, (existsUnique_rowReductionTerminals hM₁_unit hcol_mem hM₁_col
      hM₁_zero_out hM₁_zero_in).1⟩

private lemma rowOps_step_isPartiallyReduced {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {active activeCols : Finset V} {M M₁ : Matrix V V (ZMod 2)}
    {r col : V} {S₁ : Finset V} {T₁ : G.Subgraph}
    (hred : IsPartiallyReduced active activeCols M) (hr_act : r ∈ active)
    (hcol_mem : col ∈ activeCols) (hM₁_unit : IsUnit M₁)
    (hM₁_col : ∀ u : V, M₁ u col = if u = r then 1 else 0)
    (hM₁_inact_row : ∀ u ∉ active, ∀ j : V, M₁ u j = M u j)
    (hM₁_inact_col : ∀ j ∉ activeCols, ∀ u : V, M₁ u j = M u j)
    (hM₁_zero_out : ∀ u ∈ active, ∀ j ∉ activeCols, M₁ u j = 0)
    (hrS₁ : r ∈ S₁) (hS₁_sum : ∀ j : V, ∑ k ∈ S₁, M₁ k j = if j = col then 1 else 0)
    (hT₁ : G.IsSteinerTree (S₁ : Set V) T₁) (hT₁_verts : T₁.verts ⊆ (active : Set V)) :
    let rowOps := rowWalkOps S₁ T₁ hT₁.isTree ⟨r, hT₁.subset_verts hrS₁⟩
    IsAllowedRowOps G rowOps ∧
      IsPartiallyReduced (active.erase r) (activeCols.erase col) (applyRowOpList rowOps M₁) := by
  have hr₁ : r ∈ T₁.verts := hT₁.subset_verts hrS₁
  let rowOps := rowWalkOps S₁ T₁ hT₁.isTree ⟨r, hr₁⟩
  have hrow_allow : IsAllowedRowOps G rowOps := rowWalkOps_allowed S₁ T₁ hT₁.isTree ⟨r, hr₁⟩
  have hrow_end : ∀ p ∈ rowOps, p.1 ∈ (active : Set V) ∧ p.2 ∈ (active : Set V) := fun p hp ↦
    let he := rowWalkOps_endpoints_mem S₁ T₁ hT₁.isTree ⟨r, hr₁⟩ p hp
    ⟨hT₁_verts he.1, hT₁_verts he.2.1⟩
  let M₂ := applyRowOpList rowOps M₁
  change IsAllowedRowOps G rowOps ∧ IsPartiallyReduced (active.erase r) (activeCols.erase col) M₂
  have hM₂_row_r : ∀ j : V, M₂ r j = if j = col then 1 else 0 :=
    rowWalkOps_cancellation S₁ T₁ hT₁.isTree ⟨r, hr₁⟩ hrS₁ hT₁.subset_verts M₁ col hS₁_sum
  have hM₂_col : ∀ u : V, M₂ u col = if u = r then 1 else 0 :=
    rowWalkOps_preserves_col S₁ T₁ hT₁.isTree ⟨r, hr₁⟩ M₁ col hM₁_col
  have hM₂_inact_row : ∀ u ∉ active, ∀ j : V, M₂ u j = M u j := fun u hu j ↦
    (applyRowOpList_row_eq_of_forall_snd_ne rowOps M₁
      (fun p hp hpu ↦ hu (by rw [← hpu]; exact Finset.mem_coe.mp (hrow_end p hp).2)) j).trans
      (hM₁_inact_row u hu j)
  have hM₂_inact_col : ∀ j ∉ activeCols, ∀ u : V, M₂ u j = M u j := fun j hj u ↦
    (applyRowOpList_col_eq_of_zero_on rowOps M₁ (active : Set V) hrow_end
      (fun x hx ↦ hM₁_zero_out x (Finset.mem_coe.mp hx) j hj) u).trans (hM₁_inact_col j hj u)
  refine ⟨hrow_allow, isUnit_applyRowOpList rowOps M₁ hrow_allow.ne hM₁_unit,
    by rw [Finset.card_erase_of_mem hcol_mem, Finset.card_erase_of_mem hr_act, hred.2.1],
    ?_, ?_, ?_⟩
  · intro u hu j hj; rcases Finset.mem_erase.mp hu with ⟨hur, hu_act⟩
    by_cases hjc : j = col
    · subst hjc; simp [hM₂_col u, hur]
    · have hj_out : j ∉ activeCols := fun hjm ↦ hj (Finset.mem_erase.mpr ⟨hjc, hjm⟩)
      rw [hM₂_inact_col j hj_out u]; exact hred.2.2.1 u hu_act j hj_out
  · intro u hu j hj; rcases Finset.mem_erase.mp hj with ⟨hjc, hj_act⟩
    by_cases hur : u = r
    · subst hur; simp [hM₂_row_r j, hjc]
    · have hu_out : u ∉ active := fun hum ↦ hu (Finset.mem_erase.mpr ⟨hur, hum⟩)
      rw [hM₂_inact_row u hu_out j]; exact hred.2.2.2.1 u hu_out j hj_act
  · intro u hu; by_cases hur : u = r
    · subst hur
      refine ⟨col, ⟨Finset.notMem_erase col activeCols, by simp [hM₂_row_r col]⟩, fun j hj ↦ ?_⟩
      have h1 := hj.2; rw [hM₂_row_r j] at h1; by_contra hjc; simp [hjc] at h1
    · have hu_out : u ∉ active := fun hum ↦ hu (Finset.mem_erase.mpr ⟨hur, hum⟩)
      rcases hred.2.2.2.2 u hu_out with ⟨j₀, ⟨hj₀_out, hj₀1⟩, huniq⟩
      refine ⟨j₀, ⟨fun h ↦ hj₀_out (Finset.mem_of_mem_erase h),
        by rw [hM₂_inact_row u hu_out j₀]; exact hj₀1⟩, fun j' ⟨_, hj'1⟩ ↦ ?_⟩
      rw [hM₂_inact_row u hu_out j'] at hj'1
      exact huniq j' ⟨fun hjm ↦ one_ne_zero (hj'1.symm.trans (hred.2.2.2.1 u hu_out j' hjm)),
        hj'1⟩

/-- Data-level single step of `PermRowCol`: selects a minimum-weight non-cut pivot row `r` and
minimum-weight pivot column `col`, builds the leaf-pruned minimum-edge column Steiner tree and
`columnWalkOps`, then builds `S₁`, its minimum-edge Steiner tree inside `active`, and
`rowWalkOps`. -/
noncomputable def permRowColStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) : PermRowColStep V G :=
  let rSub := (minWeightPivotRows_nonempty hconn (by simpa using hcard)
    (M.submatrix Subtype.val id)).choose
  let r : V := rSub.1
  let hcol_ex := minWeightPivotCols_nonempty_of_isUnit hred.1 r
  let col : V := hcol_ex.choose
  let S₀ : Finset V := Finset.univ.filter fun u ↦ M u col ≠ 0
  let T₀ := pruneSteinerTree S₀ r (minEdgeSteinerTreeInActive G active S₀)
  have hinv := colOps_step_invariants hconn hred (Finset.mem_coe.mp rSub.2)
    (mem_minWeightPivotCols_iff.mp hcol_ex.choose_spec).1
  let colOps := columnWalkOps S₀ r T₀ hinv.2.choose
  let S₁ := rowReductionTerminals (applyRowOpList colOps M) active col
  let T₁ := minEdgeSteinerTreeInActive G active S₁
  have hS₁_sub : (S₁ : Set V) ⊆ (active : Set V) := fun _ hu ↦
    Finset.mem_coe.mpr (hinv.2.choose_spec.2.2.2.2.2.2.1 (Finset.mem_coe.mp hu))
  have hT₁ := (minEdgeSteinerTreeInActive_spec hconn hS₁_sub).1
  ⟨r, col, T₀, T₁, colOps,
    rowWalkOps S₁ T₁ hT₁.isTree ⟨r, hT₁.subset_verts hinv.2.choose_spec.2.2.2.2.2.2.2.1⟩⟩

/-- Full faithfulness and invariant specification of `permRowColStep`: pivot optimality,
minimum-edge Steiner tree and walk constructions, hardware-allowed operations, connectivity
preservation, and `IsPartiallyReduced` preservation. -/
theorem permRowColStep_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {active activeCols : Finset V} {M : Matrix V V (ZMod 2)}
    (hconn : (G.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let step := permRowColStep G hconn hcard hred
    ∃ hr_act : step.pivotRow ∈ active,
      ⟨step.pivotRow, Finset.mem_coe.mpr hr_act⟩ ∈
        minWeightPivotRows (G.induce (active : Set V)) (M.submatrix Subtype.val id) ∧
      (step.pivotCol ∈ activeCols ∧ step.pivotCol ∈ minWeightPivotCols M step.pivotRow) ∧
      step.colTree = pruneSteinerTree (Finset.univ.filter fun u ↦ M u step.pivotCol ≠ 0)
        step.pivotRow
        (minEdgeSteinerTreeInActive G active
          (Finset.univ.filter fun u ↦ M u step.pivotCol ≠ 0)) ∧
      (∃ hp₀ : IsLeafPrunedSteinerTree G
          (Finset.univ.filter fun u ↦ M u step.pivotCol ≠ 0) step.pivotRow step.colTree,
        step.colOps = columnWalkOps _ step.pivotRow step.colTree hp₀) ∧
      (let M₁ := applyRowOpList step.colOps M
       let S₁ := rowReductionTerminals M₁ active step.pivotCol
       step.rowTree = minEdgeSteinerTreeInActive G active S₁ ∧
         ∃ (hT₁ : step.rowTree.coe.IsTree) (hr₁ : step.pivotRow ∈ step.rowTree.verts),
           step.rowOps = rowWalkOps S₁ step.rowTree hT₁ ⟨step.pivotRow, hr₁⟩) ∧
      IsAllowedRowOps G step.ops ∧
      (G.induce (active.erase step.pivotRow : Set V)).Connected ∧
      IsPartiallyReduced (active.erase step.pivotRow) (activeCols.erase step.pivotCol)
        (applyRowOpList step.ops M) := by
  intro step
  let hr_ex := minWeightPivotRows_nonempty hconn (by simpa using hcard)
    (M.submatrix Subtype.val id)
  let rSub := hr_ex.choose
  have hrSub_mem := hr_ex.choose_spec
  have hpr : step.pivotRow = rSub.1 := rfl
  let hcol_ex := minWeightPivotCols_nonempty_of_isUnit hred.1 rSub.1
  have hcol_min : hcol_ex.choose ∈ minWeightPivotCols M rSub.1 := hcol_ex.choose_spec
  have hpc : step.pivotCol = hcol_ex.choose := rfl
  have hr_act : rSub.1 ∈ active := Finset.mem_coe.mp rSub.2
  obtain ⟨hcol_mem, hp₀, hcol_allow, hM₁_unit, hM₁_col, hM₁_inact_row, hM₁_inact_col,
    hM₁_zero_out, hS₁_sub_fin, hrS₁, hS₁_sum⟩ :=
    colOps_step_invariants hconn hred hr_act (mem_minWeightPivotCols_iff.mp hcol_min).1
  let S₀ : Finset V := Finset.univ.filter fun u ↦ M u hcol_ex.choose ≠ 0
  let T₀ := pruneSteinerTree S₀ rSub.1 (minEdgeSteinerTreeInActive G active S₀)
  have hct : step.colTree = T₀ := rfl
  have hco : step.colOps = columnWalkOps S₀ rSub.1 T₀ hp₀ := rfl
  let M₁ := applyRowOpList (columnWalkOps S₀ rSub.1 T₀ hp₀) M
  let S₁ := rowReductionTerminals M₁ active hcol_ex.choose
  let T₁ := minEdgeSteinerTreeInActive G active S₁
  obtain ⟨hT₁, hT₁_verts, _⟩ := minEdgeSteinerTreeInActive_spec hconn
    (fun _ hu ↦ Finset.mem_coe.mpr (hS₁_sub_fin (Finset.mem_coe.mp hu)))
  have hrt : step.rowTree = T₁ := rfl
  have hro : step.rowOps = rowWalkOps S₁ T₁ hT₁.isTree ⟨rSub.1, hT₁.subset_verts hrS₁⟩ := rfl
  obtain ⟨hrow_allow, hred'⟩ := rowOps_step_isPartiallyReduced hred hr_act hcol_mem hM₁_unit
    hM₁_col hM₁_inact_row hM₁_inact_col hM₁_zero_out hrS₁ hS₁_sum
    (isSteinerTreeSolution_iff.mp hT₁) hT₁_verts
  have hallow : IsAllowedRowOps G step.ops := by
    rw [PermRowColStep.ops_def, hco, hro]; exact isAllowedRowOps_append.mpr ⟨hcol_allow, hrow_allow⟩
  have hconn' : (G.induce (active.erase step.pivotRow : Set V)).Connected := by
    rw [hpr]
    exact (induceEraseIso G active rSub).connected_iff.mp
      (isNonCutVertex_iff.mp (mem_minWeightPivotRows_iff.mp hrSub_mem).1)
  have hred'' : IsPartiallyReduced (active.erase step.pivotRow) (activeCols.erase step.pivotCol)
      (applyRowOpList step.ops M) := by
    rw [PermRowColStep.ops_def, hpr, hpc, hco, hro, applyRowOpList_append]; exact hred'
  refine ⟨hpr ▸ hr_act, ?_, ⟨hpc ▸ hcol_mem, hpr ▸ hpc ▸ hcol_min⟩,
    by rw [hpr, hpc, hct], ⟨by rw [hpr, hpc, hct]; exact hp₀, by rw [hco]; rfl⟩,
    ⟨by rw [hco, hpc, hrt], by rw [hrt]; exact hT₁.isTree,
      by rw [hpr, hrt]; exact hT₁.subset_verts hrS₁, by rw [hro]; rfl⟩,
    hallow, hconn', hred''⟩
  convert hrSub_mem using 1; exact Subtype.ext hpr

/-- Recursive `PermRowCol` elimination loop executing up to `k` data-level `permRowColStep`
iterations on active rows `active`, active columns `activeCols`, and parity matrix `M`. -/
noncomputable def permRowColLoop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ℕ → Finset V → Finset V → Matrix V V (ZMod 2) → List (V × V)
  | 0, _, _, _ => []
  | k + 1, active, activeCols, M => by
    classical
    exact if h : (G.induce (active : Set V)).Connected ∧ 2 ≤ active.card ∧
        IsPartiallyReduced active activeCols M then
      let step := permRowColStep G h.1 h.2.1 h.2.2
      step.ops ++ permRowColLoop G k (active.erase step.pivotRow)
        (activeCols.erase step.pivotCol) (applyRowOpList step.ops M)
    else []

@[simp] lemma permRowColLoop_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) :
    permRowColLoop G 0 active activeCols M = [] := by rfl

lemma permRowColLoop_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (active activeCols : Finset V) (M : Matrix V V (ZMod 2))
    (hconn : (G.induce (active : Set V)).Connected) (hcard : 2 ≤ active.card)
    (hred : IsPartiallyReduced active activeCols M) :
    let step := permRowColStep G hconn hcard hred
    permRowColLoop G (k + 1) active activeCols M = step.ops ++ permRowColLoop G k
      (active.erase step.pivotRow) (activeCols.erase step.pivotCol) (applyRowOpList step.ops M)
        := by
  rw [permRowColLoop]; split_ifs with h
  · rfl
  · exact absurd ⟨hconn, hcard, hred⟩ h

lemma permRowColLoop_succ_of_not {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (active activeCols : Finset V) (M : Matrix V V (ZMod 2))
    (h : ¬ ((G.induce (active : Set V)).Connected ∧ 2 ≤ active.card ∧
      IsPartiallyReduced active activeCols M)) :
    permRowColLoop G (k + 1) active activeCols M = [] := by
  rw [permRowColLoop]; split_ifs; rfl

/-- Correctness of `permRowColLoop`: whenever `active.card ≤ k + 1`, `G.induce active` is
connected, and `M` is partially reduced on `(active, activeCols)`, `permRowColLoop` emits
hardware-allowed operations reducing `M` to a permutation matrix. -/
theorem permRowColLoop_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (active activeCols : Finset V) (M : Matrix V V (ZMod 2)) (hk : active.card ≤ k + 1)
    (hconn : (G.induce (active : Set V)).Connected) (hred : IsPartiallyReduced active activeCols M)
      :
    let ops := permRowColLoop G k active activeCols M
    IsAllowedRowOps G ops ∧
      ∃ σ : Equiv.Perm V, ∀ u j : V, applyRowOpList ops M u j = if σ u = j then 1 else 0 := by
  induction k generalizing active activeCols M with
  | zero =>
    simpa [permRowColLoop_zero] using exists_perm_of_isPartiallyReduced_le_one (by omega) hred
  | succ k ih =>
    dsimp only; by_cases hcard : 2 ≤ active.card
    · rw [permRowColLoop_succ G k active activeCols M hconn hcard hred]
      set step := permRowColStep G hconn hcard hred
      obtain ⟨hr_act, _, _, _, _, _, hstep_allow, hconn', hred'⟩ :=
        permRowColStep_spec G hconn hcard hred
      have hk' : (active.erase step.pivotRow).card ≤ k + 1 := by
        rw [Finset.card_erase_of_mem hr_act]; omega
      obtain ⟨hrest_allow, σ, hσ⟩ := ih (active.erase step.pivotRow)
        (activeCols.erase step.pivotCol) (applyRowOpList step.ops M) hk' hconn' hred'
      exact ⟨isAllowedRowOps_append.mpr ⟨hstep_allow, hrest_allow⟩, σ, fun u j ↦ by
        rw [applyRowOpList_append]; exact hσ u j⟩
    · rw [permRowColLoop_succ_of_not G k active activeCols M (fun hc ↦ hcard hc.2.1)]
      simpa using exists_perm_of_isPartiallyReduced_le_one (by omega) hred

/-- Full `PermRowCol` row-operation list on physical hardware graph `G : SimpleGraph (Fin m)` for
logical parity matrix `A` under initial qubit map `Φ : QubitMap n (Fin m)`. -/
noncomputable def permRowColMappedOps {n m : ℕ} (G : SimpleGraph (Fin m))
    (Φ : QubitMap n (Fin m)) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : List (Fin m × Fin m) :=
  permRowColLoop G (Finset.univ.map Φ).card (Finset.univ.map Φ) (Finset.univ.map Φ)
    (mappedParityMatrix Φ A)

/-- Physical qubit permutation `σ : Equiv.Perm (Fin m)` to whose permutation matrix
`permRowColMappedOps G Φ A` reduces `mappedParityMatrix Φ A`. -/
noncomputable def permRowColMappedPerm {n m : ℕ} (G : SimpleGraph (Fin m))
    (Φ : QubitMap n (Fin m)) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Equiv.Perm (Fin m) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin m),
      applyRowOps m (permRowColMappedOps G Φ A) (mappedParityMatrix Φ A) = permMatrix m σ then
    h.choose else 1

/-- End-to-end correctness of `PermRowCol` under an arbitrary initial qubit mapping
`Φ : QubitMap n (Fin m)` whose image induces a connected subregion of `G`. -/
theorem permRowCol_mapped_correct {n m : ℕ} {G : SimpleGraph (Fin m)} {Φ : QubitMap n (Fin m)}
    (hΦ : Φ.IsConnectedSubregion G) {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G (permRowColMappedOps G Φ A) ∧
      IsAllowedCNOTCircuit G (synthesizeFromRowOps m (permRowColMappedOps G Φ A)) ∧
      applyRowOps m (permRowColMappedOps G Φ A) (mappedParityMatrix Φ A) =
        permMatrix m (permRowColMappedPerm G Φ A) ∧
      ∃ S : SWAPCircuit m, SWAPCircuit.IsValid S ∧
        parityMatrix m (swapCircuit m S) = permMatrix m (permRowColMappedPerm G Φ A) ∧
        parityMatrix m
          (synthesizeFromRowOps m (permRowColMappedOps G Φ A) ++ swapCircuit m S) =
            mappedParityMatrix Φ A ∧
        ∀ C : CNOTCircuit n, CNOTCircuit.IsValid C → parityMatrix n C = A →
          evalCNOTCircuit m
            (synthesizeFromRowOps m (permRowColMappedOps G Φ A) ++ swapCircuit m S) =
              evalCNOTCircuit m (mapCNOTCircuit Φ C) ∧
          cnotCircuitMatrix m
            (synthesizeFromRowOps m (permRowColMappedOps G Φ A) ++ swapCircuit m S) =
              cnotCircuitMatrix m (mapCNOTCircuit Φ C) := by
  have hcoe : ((Finset.univ.map Φ : Finset (Fin m)) : Set (Fin m)) = Set.range Φ := by ext; simp
  have hconn : (G.induce (Finset.univ.map Φ : Set (Fin m))).Connected := by
    rw [hcoe]; exact QubitMap.isConnectedSubregion_iff.mp hΦ
  have hred : IsPartiallyReduced (Finset.univ.map Φ) (Finset.univ.map Φ)
      (mappedParityMatrix Φ A) := by
    refine ⟨(isUnit_mappedParityMatrix_iff Φ A).mpr hA, rfl, ?_, ?_, ?_⟩
    · intro u hu j hj
      have hju : j ∉ Set.range Φ := fun h ↦ hj (by simpa using h)
      have hu' : u ∈ Set.range Φ := by simpa using hu
      rw [mappedParityMatrix_apply_notMem_right Φ A hju]
      simp [show u ≠ j from fun e ↦ hju (e ▸ hu')]
    · intro u hu j hj
      have hu' : u ∉ Set.range Φ := fun h ↦ hu (by simpa using h)
      have hj' : j ∈ Set.range Φ := by simpa using hj
      rw [mappedParityMatrix_apply_notMem_left Φ A hu']
      simp [show u ≠ j from fun e ↦ hu' (e.symm ▸ hj')]
    · intro u hu
      have hu' : u ∉ Set.range Φ := fun h ↦ hu (by simpa using h)
      refine ⟨u, ⟨hu, by simp [mappedParityMatrix_apply_notMem_left Φ A hu']⟩, fun j hj ↦ ?_⟩
      have h1 := hj.2; rw [mappedParityMatrix_apply_notMem_left Φ A hu'] at h1
      by_contra hju; simp [Ne.symm hju] at h1
  obtain ⟨hallow, σ₀, hσ₀⟩ := permRowColLoop_spec G (Finset.univ.map Φ).card
    (Finset.univ.map Φ) (Finset.univ.map Φ) (mappedParityMatrix Φ A) (by omega) hconn hred
  have hex : ∃ σ : Equiv.Perm (Fin m),
      applyRowOps m (permRowColMappedOps G Φ A) (mappedParityMatrix Φ A) = permMatrix m σ :=
    ⟨σ₀, by ext u j; rw [← applyRowOpList_fin_eq, permRowColMappedOps, hσ₀ u j, permMatrix_apply]⟩
  have hperm : applyRowOps m (permRowColMappedOps G Φ A) (mappedParityMatrix Φ A) =
      permMatrix m (permRowColMappedPerm G Φ A) := by
    unfold permRowColMappedPerm; split_ifs; exact hex.choose_spec
  obtain ⟨S, hS_val, hS_par⟩ :=
    exists_swapCircuit_parityMatrix_eq_permMatrix m (permRowColMappedPerm G Φ A)
  obtain ⟨_, hpar, hsem⟩ := reverse_engineering_cnot_synthesis_up_to_perm
    (permRowColMappedOps G Φ A) (mappedParityMatrix Φ A) S hS_val (hperm.trans hS_par.symm)
  exact ⟨hallow, (isAllowedRowOps_iff_isAllowedCNOTCircuit G _).mp hallow, hperm, S, hS_val,
    hS_par, hpar, fun C hC_val hCA ↦
      hsem (mapCNOTCircuit Φ C) ((parityMatrix_mapCNOTCircuit Φ hC_val).trans (hCA ▸ rfl))⟩

/-- Full `PermRowCol` row-operation list reducing `A` on hardware graph `G` to a permutation
matrix. -/
noncomputable def permRowColOps {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : List (Fin n × Fin n) :=
  permRowColLoop G n Finset.univ Finset.univ A

/-- Qubit permutation `σ : Equiv.Perm (Fin n)` to whose permutation matrix `permRowColOps G A`
reduces `A` (defaulting to `1` outside connected/invertible inputs). -/
noncomputable def permRowColPerm {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Equiv.Perm (Fin n) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin n), applyRowOps n (permRowColOps G A) A = permMatrix n σ then
    h.choose else 1

/-- End-to-end correctness of `PermRowCol` (`subsubsec:routewithSteiner`): on any connected
hardware graph `G : SimpleGraph (Fin n)` and invertible parity matrix `A`, `permRowColOps G A`
emits hardware-allowed row operations (synthesizing a hardware-allowed CNOT circuit) that reduce
`A` to `permMatrix n (permRowColPerm G A)` and recover `A` up to a valid `SWAPCircuit n`. -/
theorem permRowCol_correct {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : IsUnit A) :
    IsAllowedRowOps G (permRowColOps G A) ∧
      IsAllowedCNOTCircuit G (synthesizeFromRowOps n (permRowColOps G A)) ∧
      applyRowOps n (permRowColOps G A) A = permMatrix n (permRowColPerm G A) ∧
      ∃ S : SWAPCircuit n, SWAPCircuit.IsValid S ∧
        parityMatrix n (swapCircuit n S) = permMatrix n (permRowColPerm G A) ∧
        parityMatrix n (synthesizeFromRowOps n (permRowColOps G A) ++ swapCircuit n S) = A ∧
        ∀ C : CNOTCircuit n, parityMatrix n C = A →
          evalCNOTCircuit n (synthesizeFromRowOps n (permRowColOps G A) ++ swapCircuit n S) =
              evalCNOTCircuit n C ∧
            cnotCircuitMatrix n (synthesizeFromRowOps n (permRowColOps G A) ++ swapCircuit n S) =
              cnotCircuitMatrix n C := by
  have hconn : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Connected := by
    rw [Finset.coe_univ]; exact (induceUnivIso G).connected_iff.mp hG
  obtain ⟨hallow, σ₀, hσ₀⟩ := permRowColLoop_spec G n Finset.univ Finset.univ A
    (by simp) hconn ⟨hA, rfl, by simp, by simp, by simp⟩
  have hex : ∃ σ : Equiv.Perm (Fin n), applyRowOps n (permRowColOps G A) A = permMatrix n σ :=
    ⟨σ₀, by ext u j; rw [← applyRowOpList_fin_eq, permRowColOps, hσ₀ u j, permMatrix_apply]⟩
  have hperm : applyRowOps n (permRowColOps G A) A = permMatrix n (permRowColPerm G A) := by
    unfold permRowColPerm; split_ifs; exact hex.choose_spec
  obtain ⟨S, hS_val, hS_par⟩ :=
    exists_swapCircuit_parityMatrix_eq_permMatrix n (permRowColPerm G A)
  obtain ⟨_, hpar, hsem⟩ := reverse_engineering_cnot_synthesis_up_to_perm
    (permRowColOps G A) A S hS_val (hperm.trans hS_par.symm)
  exact ⟨hallow, (isAllowedRowOps_iff_isAllowedCNOTCircuit G _).mp hallow, hperm,
    S, hS_val, hS_par, hpar, hsem⟩

end PermRowColSynthesis

end

end Papers.arxiv_2405_19891
