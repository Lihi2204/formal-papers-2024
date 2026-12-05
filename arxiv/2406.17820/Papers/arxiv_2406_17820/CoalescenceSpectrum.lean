module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2406_17820.ExtremalGraphs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coalescence Characteristic Polynomial and Spectral Comparison Principles

This module proves Schwenk's characteristic polynomial identity for vertex coalescence
`coalesce G₁ G₂ u v` ($G_1 u v G_2$), establishes characteristic-polynomial sign and strict
Schur-complement inequalities above the vertex-deleted spectral radius, and formalizes the
repaired coalescence spectral comparison principles together with connected counterexamples to the
unamended statements under standard Lean axioms.

## Main declarations

* `charpoly_coalesce`: Schwenk's characteristic polynomial identity for `coalesce G₁ G₂ u v`.
* `adjSpectralRadius_isRoot_charpoly`, `lt_adjSpectralRadius_of_charpoly_eval_neg`,
  `charpoly_eval_pos_of_adjSpectralRadius_lt`, `charpoly_eval_sub_mul_induce_lt_zero`:
  characteristic-polynomial sign and strict Schur-complement inequalities.
* `adjSpectralRadius_coalesce_lt_of_charpoly_induce_lt`,
  `exists_connected_counterexample_lemma_2_5`: coalescence vertex comparison and counterexample.
* `adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le`,
  `exists_connected_counterexample_lemma_2_6`: coalescence graph comparison and counterexample.

## Source correspondence

* Section 2 and Section 4 of `arXiv:2406.17820`.

## Formalization Notes

* Section 2: $\rho(G_2 - v) < \rho(G_2 - w)$ does not imply
  $\rho(G_1 u w G_2) < \rho(G_1 u v G_2)$ for connected $G_1, G_2$
  (`exists_connected_counterexample_lemma_2_5`); repaired via
  $\varphi(G_2 - w, \rho(G_1 u w G_2)) < \varphi(G_2 - v, \rho(G_1 u w G_2))$ in
  `adjSpectralRadius_coalesce_lt_of_charpoly_induce_lt`.
* Section 2: $\rho(H_2) < \rho(H_1)$ and $\rho(H_1 - v_1) \le \rho(H_2 - v_2)$
  for equal-order connected $H_1, H_2$ do not imply $\rho(G u v_2 H_2) < \rho(G u v_1 H_1)$
  (`exists_connected_counterexample_lemma_2_6`); repaired via characteristic polynomials at
  $\rho(G u v_2 H_2)$ in `adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Schwenk's Coalescence Characteristic Polynomial Identity -/

private def vertexSplitEquiv {V : Type*} [DecidableEq V] (u : V) : V ≃ Unit ⊕ {x : V | x ≠ u} where
  toFun x := if h : x = u then Sum.inl () else Sum.inr ⟨x, h⟩
  invFun | .inl () => u | .inr x => x.1
  left_inv x := by by_cases h : x = u <;> simp [h]
  right_inv | .inl () => by simp | .inr ⟨x, hx⟩ => by have hne : x ≠ u := hx; simp [hne]

private lemma reindex_vertexSplit_diagonal_sub_adjMatrix {V R : Type*} [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (a : R) :
    Matrix.reindex (vertexSplitEquiv u) (vertexSplitEquiv u)
      (Matrix.diagonal (fun _ : V ↦ a) - G.adjMatrix R) =
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ a)
      (Matrix.replicateRow Unit (fun z : {z : V | z ≠ u} ↦ if G.Adj u z.1 then (-1 : R) else 0))
      (Matrix.replicateCol Unit (fun z : {z : V | z ≠ u} ↦ if G.Adj u z.1 then (-1 : R) else 0))
      (Matrix.diagonal (fun _ : {z : V | z ≠ u} ↦ a) -
        (G.induce {z : V | z ≠ u}).adjMatrix R) := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with ⟨⟩ | x <;> rcases j with ⟨⟩ | y
  · simp [vertexSplitEquiv]
  · by_cases hadj : G.Adj u y.1 <;>
      simp [vertexSplitEquiv, Matrix.diagonal_apply_ne _ (Ne.symm y.2), hadj]
  · by_cases hadj : G.Adj u x.1 <;>
      simp [vertexSplitEquiv, Matrix.diagonal_apply_ne _ x.2, G.adj_comm, hadj]
  · by_cases hxy : x = y
    · subst hxy; simp [vertexSplitEquiv]
    · simp [vertexSplitEquiv, hxy, show x.1 ≠ y.1 from fun h ↦ hxy (Subtype.ext h)]

private lemma charmatrix_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).charmatrix =
      Matrix.diagonal (fun _ : V ↦ (Polynomial.X : ℝ[X])) - G.adjMatrix ℝ[X] := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix]
  · by_cases hadj : G.Adj i j <;> simp [Matrix.charmatrix, hij, hadj]

private lemma border_quad_charmatrix_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    let ν : {x : V | x ≠ u} → ℝ[X] := fun x ↦ if G.Adj u x.1 then -1 else 0
    let B := ((G.induce {x : V | x ≠ u}).adjMatrix ℝ).charmatrix
    ν ⬝ᵥ (B.adjugate *ᵥ ν) =
      Polynomial.X * ((G.induce {x : V | x ≠ u}).adjMatrix ℝ).charpoly -
        (G.adjMatrix ℝ).charpoly := by
  intro ν B
  have hdet : (G.adjMatrix ℝ).charpoly =
      Polynomial.X * ((G.induce {x : V | x ≠ u}).adjMatrix ℝ).charpoly -
        ν ⬝ᵥ (B.adjugate *ᵥ ν) := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self (vertexSplitEquiv u), charmatrix_adjMatrix_eq,
      reindex_vertexSplit_diagonal_sub_adjMatrix, ← charmatrix_adjMatrix_eq,
      Matrix.det_fromBlocks_replicateRow_replicateCol_self]; rfl
  linear_combination hdet

/-- Schwenk's characteristic polynomial formula for the vertex coalescence `coalesce G₁ G₂ u v`:
$$\varphi(G_1 u v G_2, X) = \varphi(G_1, X)\,\varphi(G_2 - v, X)
  + \varphi(G_1 - u, X)\,\varphi(G_2, X) - X\,\varphi(G_1 - u, X)\,\varphi(G_2 - v, X).$$ -/
theorem charpoly_coalesce {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (u : V₁) (v : V₂) :
    ((coalesce G₁ G₂ u v).adjMatrix ℝ).charpoly =
      (G₁.adjMatrix ℝ).charpoly * ((G₂.induce {y : V₂ | y ≠ v}).adjMatrix ℝ).charpoly +
      ((G₁.induce {x : V₁ | x ≠ u}).adjMatrix ℝ).charpoly * (G₂.adjMatrix ℝ).charpoly -
      Polynomial.X * ((G₁.induce {x : V₁ | x ≠ u}).adjMatrix ℝ).charpoly *
        ((G₂.induce {y : V₂ | y ≠ v}).adjMatrix ℝ).charpoly := by
  let W₁ := {x : V₁ | x ≠ u}; let W₂ := {y : V₂ | y ≠ v}
  let ν₁ : W₁ → ℝ[X] := fun x ↦ if G₁.Adj u x.1 then -1 else 0
  let ν₂ : W₂ → ℝ[X] := fun y ↦ if G₂.Adj v y.1 then -1 else 0
  let B₁ := ((G₁.induce W₁).adjMatrix ℝ).charmatrix
  let B₂ := ((G₂.induce W₂).adjMatrix ℝ).charmatrix
  let subEqv : {y : V₂ // y ≠ v} ≃ W₂ :=
    ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : (V₁ ⊕ {y : V₂ // y ≠ v}) ≃ Unit ⊕ (W₁ ⊕ W₂) :=
    (Equiv.sumCongr (vertexSplitEquiv u) subEqv).trans (Equiv.sumAssoc Unit W₁ W₂)
  have hreind : Matrix.reindex e e ((coalesce G₁ G₂ u v).adjMatrix ℝ).charmatrix =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (Polynomial.X : ℝ[X]))
        (Matrix.replicateRow Unit (Sum.elim ν₁ ν₂)) (Matrix.replicateCol Unit (Sum.elim ν₁ ν₂))
        (Matrix.fromBlocks B₁ 0 0 B₂) := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with ⟨⟩ | (x₁ | y₁) <;> rcases b with ⟨⟩ | (x₂ | y₂)
    · simp [e, vertexSplitEquiv, Matrix.charmatrix]
    · by_cases hadj : G₁.Adj u x₂.1 <;>
        simp [e, vertexSplitEquiv, ν₁, Matrix.charmatrix, coalesce_adj_inl_inl, Ne.symm x₂.2, hadj]
    · by_cases hadj : G₂.Adj v y₂.1 <;>
        simp [e, subEqv, vertexSplitEquiv, ν₂, Matrix.charmatrix, coalesce_adj_inl_inr, hadj]
    · by_cases hadj : G₁.Adj u x₁.1 <;> simp [e, vertexSplitEquiv, ν₁, Matrix.charmatrix,
        coalesce_adj_inl_inl, G₁.adj_comm, show x₁.1 ≠ u from x₁.2, hadj]
    · by_cases hx : x₁ = x₂
      · subst hx; simp [e, vertexSplitEquiv, B₁, Matrix.charmatrix]
      · simp [e, vertexSplitEquiv, B₁, Matrix.charmatrix, coalesce_adj_inl_inl, hx,
          show x₁.1 ≠ x₂.1 from fun h ↦ hx (Subtype.ext h)]
    · simp [e, subEqv, vertexSplitEquiv, Matrix.charmatrix, coalesce_adj_inl_inr,
        show x₁.1 ≠ u from x₁.2]
    · by_cases hadj : G₂.Adj v y₁.1 <;> simp [e, subEqv, vertexSplitEquiv, ν₂, Matrix.charmatrix,
        coalesce_adj_inr_inl, G₂.adj_comm, hadj]
    · simp [e, subEqv, vertexSplitEquiv, Matrix.charmatrix, coalesce_adj_inr_inl,
        show x₂.1 ≠ u from x₂.2]
    · by_cases hy : y₁ = y₂
      · subst hy; simp [e, subEqv, B₂, Matrix.charmatrix]
      · simp [e, subEqv, B₂, Matrix.charmatrix, coalesce_adj_inr_inr, hy]
  have hdet : ((coalesce G₁ G₂ u v).adjMatrix ℝ).charpoly =
      Polynomial.X * B₁.det * B₂.det - (ν₁ ⬝ᵥ (B₁.adjugate *ᵥ ν₁)) * B₂.det -
        B₁.det * (ν₂ ⬝ᵥ (B₂.adjugate *ᵥ ν₂)) := by
    rw [Matrix.charpoly, ← Matrix.det_reindex_self e, hreind,
      Matrix.det_fromBlocks_replicateRow_replicateCol_fromBlocks_zero_self]
  rw [hdet, border_quad_charmatrix_adjMatrix G₁ u, border_quad_charmatrix_adjMatrix G₂ v]
  dsimp only [B₁, B₂, W₁, W₂, Matrix.charpoly]; ring

/-! ### 2. Characteristic Polynomial Positivity and Strict Schur-Complement Inequality -/

/-- On any nonempty finite graph `G`, `G.adjSpectralRadius` is a root of the characteristic
polynomial of `G.adjMatrix ℝ`. -/
theorem adjSpectralRadius_isRoot_charpoly {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ).charpoly).IsRoot G.adjSpectralRadius := by
  let hS := G.isSymm_adjMatrix (α := ℝ); let hH := Matrix.isHermitian_iff_isSymm.mpr hS
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hmax : G.adjSpectralRadius = hH.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by
    rw [G.adjSpectralRadius_eq_maxEigenvalue, hS.maxEigenvalue_eq_eigenvalues₀_zero]
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [Polynomial.IsRoot, hH.charpoly_eq, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (e ⟨0, Fintype.card_pos⟩)) (by simp [hmax])

private lemma eigenvalues_le_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i ≤
      G.adjSpectralRadius := by
  rw [G.adjSpectralRadius_def]
  exact (le_abs_self _).trans ((G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius i)

/-- For any finite simple graph `H` (including on an empty vertex type) and any real number
`x > H.adjSpectralRadius`, `(H.adjMatrix ℝ).charpoly` is strictly positive at `x`. -/
theorem charpoly_eval_pos_of_adjSpectralRadius_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x : ℝ} (hx : H.adjSpectralRadius < x) :
    0 < ((H.adjMatrix ℝ).charpoly).eval x := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix (α := ℝ))).charpoly_eq,
    Polynomial.eval_prod]
  refine Finset.prod_pos fun i _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]; linarith [eigenvalues_le_adjSpectralRadius H i]

/-- If `(G.adjMatrix ℝ).charpoly` evaluates to a strictly negative number at `x`, then
`x < G.adjSpectralRadius`. -/
theorem lt_adjSpectralRadius_of_charpoly_eval_neg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : ℝ}
    (h : ((G.adjMatrix ℝ).charpoly).eval x < 0) : x < G.adjSpectralRadius := by
  by_contra hle; have hge : G.adjSpectralRadius ≤ x := le_of_not_gt hle
  have hnn : 0 ≤ ((G.adjMatrix ℝ).charpoly).eval x := by
    rw [(Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).charpoly_eq,
      Polynomial.eval_prod]
    refine Finset.prod_nonneg fun i _ ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]; linarith [eigenvalues_le_adjSpectralRadius G i]
  linarith

private lemma charpoly_eval_eq_det_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : ℝ) : M.charpoly.eval x = (Matrix.diagonal (fun _ : ι ↦ x) - M).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.charmatrix, RingHom.mapMatrix_apply, hij]

/-- If vertex `u` has degree at least `1` in `G` and `x` strictly exceeds the spectral radius of
`G - u`, then $\varphi(G, x) - x\,\varphi(G - u, x) < 0$. -/
theorem charpoly_eval_sub_mul_induce_lt_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (hdeg : 1 ≤ G.degree u) {x : ℝ}
    (hx : (G.induce {z : V | z ≠ u}).adjSpectralRadius < x) :
    ((G.adjMatrix ℝ).charpoly).eval x -
      x * (((G.induce {z : V | z ≠ u}).adjMatrix ℝ).charpoly).eval x < 0 := by
  let W := {z : V | z ≠ u}; let H := G.induce W
  let B : Matrix W W ℝ := Matrix.diagonal (fun _ : W ↦ x) - H.adjMatrix ℝ
  let ν : W → ℝ := fun z ↦ if G.Adj u z.1 then -1 else 0
  have hBdet_eq : B.det = ((H.adjMatrix ℝ).charpoly).eval x := (charpoly_eval_eq_det_sub _ x).symm
  have hBdet_pos : 0 < B.det := hBdet_eq ▸ charpoly_eval_pos_of_adjSpectralRadius_lt hx
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet_pos.ne'
  have hschur : ((G.adjMatrix ℝ).charpoly).eval x = B.det * (x - ν ⬝ᵥ (B⁻¹ *ᵥ ν)) := by
    rw [charpoly_eval_eq_det_sub, ← Matrix.det_reindex_self (vertexSplitEquiv u),
      reindex_vertexSplit_diagonal_sub_adjMatrix,
      Matrix.det_fromBlocks_replicateRow_replicateCol_self_of_isUnit_det x ν hBunit]
  have hν_ne : ν ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp
      (show 0 < (G.neighborFinset u).card by rw [card_neighborFinset_eq_degree]; omega)
    have hadj : G.Adj u z₀ := (G.mem_neighborFinset u z₀).mp hz₀
    exact fun h0 ↦ by have hval := congrFun h0 ⟨z₀, hadj.ne.symm⟩; simp [ν, hadj] at hval
  let w : W → ℝ := B⁻¹ *ᵥ ν
  have hBw : B *ᵥ w = ν := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBunit, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hν_ne (by rw [← hBw, hw0, Matrix.mulVec_zero])
  have hww_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  have hrayleigh := H.adjSpectralRadius_dotProduct_mulVec_le w
  have hwBw : w ⬝ᵥ (B *ᵥ w) = x * (w ⬝ᵥ w) - w ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) := by
    have hdiag : Matrix.diagonal (fun _ : W ↦ x) *ᵥ w = x • w := by ext i; simp
    simp only [B, Matrix.sub_mulVec, hdiag, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hquad_pos : 0 < ν ⬝ᵥ (B⁻¹ *ᵥ ν) := by
    change 0 < ν ⬝ᵥ w; rw [← hBw, dotProduct_comm (B *ᵥ w) w, hwBw]
    linarith [mul_pos (sub_pos.mpr hx) hww_pos]
  rw [hschur, ← hBdet_eq]; linarith [mul_pos hBdet_pos hquad_pos]

/-! ### 3. Repaired Coalescence Vertex-Comparison Principle and Counterexample -/

private lemma adjSpectralRadius_induce_lt_coalesce {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {u : V₁} {w : V₂} [Fintype {y : V₂ // y ≠ w}]
    (hG₁ : G₁.Connected) (hdeg : 1 ≤ G₁.degree u) (hG₂ : G₂.Connected) :
    (G₁.induce {z : V₁ | z ≠ u}).adjSpectralRadius < (coalesce G₁ G₂ u w).adjSpectralRadius := by
  classical
  have hconn := (connected_coalesce_iff G₁ G₂ u w).mpr ⟨hG₁, hG₂⟩
  let S : Set (V₁ ⊕ {y : V₂ // y ≠ w}) := {a | ∃ z : V₁, z ≠ u ∧ a = Sum.inl z}
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp
    (show 0 < (G₁.neighborFinset u).card by rw [card_neighborFinset_eq_degree]; omega)
  have hSne : S.Nonempty := ⟨Sum.inl z₀, z₀, ((G₁.mem_neighborFinset u z₀).mp hz₀).ne.symm, rfl⟩
  have hSlt : S ≠ Set.univ := fun huniv ↦ by
    rcases (huniv ▸ Set.mem_univ (Sum.inl u) : Sum.inl u ∈ S) with ⟨z, hzu, heq⟩
    exact hzu (Sum.inl.inj heq).symm
  let iso : G₁.induce {z : V₁ | z ≠ u} ≃g (coalesce G₁ G₂ u w).induce S :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨Sum.inl z, z, hz, rfl⟩
      invFun := fun ⟨a, ha⟩ ↦ match a, ha with
        | .inl z, ha => ⟨z, by rcases ha with ⟨z', hz', heq⟩; exact Sum.inl.inj heq ▸ hz'⟩
        | .inr _, ha => False.elim (by rcases ha with ⟨_, _, heq⟩; cases heq)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨a, ha⟩ ↦ by
        rcases a with _ | _; · rfl
        rcases ha with ⟨_, _, heq⟩; cases heq
      map_rel_iff' := coalesce_adj_inl_inl G₁ G₂ u w }
  rw [iso.adjSpectralRadius_eq]; exact hconn.adjSpectralRadius_induce_lt_of_ssubset hSne hSlt

/-- Characteristic-polynomial coalescence vertex comparison: if `G₁` is connected with
`1 ≤ G₁.degree u`, `G₂` is connected, and at `x = (coalesce G₁ G₂ u w).adjSpectralRadius` one has
$\varphi(G_2 - w, x) < \varphi(G_2 - v, x)$, then
`(coalesce G₁ G₂ u w).adjSpectralRadius < (coalesce G₁ G₂ u v).adjSpectralRadius`. -/
theorem adjSpectralRadius_coalesce_lt_of_charpoly_induce_lt {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {u : V₁} {v w : V₂} (hG₁ : G₁.Connected)
    (hdeg : 1 ≤ G₁.degree u) (hG₂ : G₂.Connected)
    (hchar : (((G₂.induce {y : V₂ | y ≠ w}).adjMatrix ℝ).charpoly).eval
        ((coalesce G₁ G₂ u w).adjSpectralRadius) <
      (((G₂.induce {y : V₂ | y ≠ v}).adjMatrix ℝ).charpoly).eval
        ((coalesce G₁ G₂ u w).adjSpectralRadius)) :
    (coalesce G₁ G₂ u w).adjSpectralRadius < (coalesce G₁ G₂ u v).adjSpectralRadius := by
  let x := (coalesce G₁ G₂ u w).adjSpectralRadius
  have : Nonempty (V₁ ⊕ {y : V₂ // y ≠ w}) := ⟨Sum.inl u⟩
  have hroot : (((coalesce G₁ G₂ u w).adjMatrix ℝ).charpoly).eval x = 0 :=
    adjSpectralRadius_isRoot_charpoly (coalesce G₁ G₂ u w)
  have hschur_neg := charpoly_eval_sub_mul_induce_lt_zero hdeg
    (adjSpectralRadius_induce_lt_coalesce (w := w) hG₁ hdeg hG₂)
  have hdiff : (((coalesce G₁ G₂ u v).adjMatrix ℝ).charpoly).eval x =
      (((G₁.adjMatrix ℝ).charpoly).eval x -
          x * (((G₁.induce {z : V₁ | z ≠ u}).adjMatrix ℝ).charpoly).eval x) *
        ((((G₂.induce {y : V₂ | y ≠ v}).adjMatrix ℝ).charpoly).eval x -
          (((G₂.induce {y : V₂ | y ≠ w}).adjMatrix ℝ).charpoly).eval x) := by
    have h1 := congrArg (Polynomial.eval x) (charpoly_coalesce G₁ G₂ u v)
    have h2 := congrArg (Polynomial.eval x) (charpoly_coalesce G₁ G₂ u w)
    rw [hroot] at h2
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X] at h1 h2
    linear_combination h1 - h2
  exact lt_adjSpectralRadius_of_charpoly_eval_neg
    (hdiff ▸ mul_neg_of_neg_of_pos hschur_neg (sub_pos.mpr hchar))

/-! #### Block-partition characteristic polynomial helpers for counterexamples -/

private lemma adjSpectralRadius_lt_of_eval_add_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℝ}
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < ((G.adjMatrix ℝ).charpoly).eval (t + r)) :
    G.adjSpectralRadius < r := by
  by_contra hge
  have h := hpos (G.adjSpectralRadius - r) (sub_nonneg.mpr (le_of_not_gt hge))
  rw [sub_add_cancel] at h; exact h.ne' (adjSpectralRadius_isRoot_charpoly G)

private lemma charpoly_adjMatrix_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  have hmat : Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply]
    exact if_congr e.symm.map_adj_iff rfl rfl
  rw [← hmat, Matrix.charpoly_reindex]

private noncomputable def induceSuccAboveIso {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (v₀ : Fin (n + 1)) : G.induce {y : Fin (n + 1) | y ≠ v₀} ≃g G.comap v₀.succAbove :=
  ({ toEquiv := Equiv.ofBijective
       (fun i : Fin n ↦ (⟨v₀.succAbove i, v₀.succAbove_ne i⟩ : {y : Fin (n + 1) | y ≠ v₀}))
       ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
         fun ⟨_, hy⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hy; ⟨i, Subtype.ext hi⟩⟩
     map_rel_iff' := Iff.rfl } :
    G.comap v₀.succAbove ≃g G.induce {y : Fin (n + 1) | y ≠ v₀}).symm

private lemma charpoly_eval_of_block_partition {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (π : V → Fin k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hcard : ∀ i, (Finset.univ.filter (fun u : V ↦ π u = i)).card = p i)
    (c : Fin k → ℕ) (b : Fin k → Fin k → ℕ) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hb : ∀ i j, b i j = 0 ∨ b i j = 1)
    (hadj : ∀ u v : V, u ≠ v →
      (H.Adj u v ↔ (if π u = π v then c (π u) = 1 else b (π u) (π v) = 1))) (x : ℝ) :
    ((H.adjMatrix ℝ).charpoly).eval x =
      (Matrix.diagonal (fun _ : Fin k ↦ x) - Matrix.shiftedBlockEquitableQuotient p 0
          (fun i ↦ (c i : ℝ)) (Matrix.of fun i j ↦ (b i j : ℝ))).det *
        ∏ i : Fin k, (x + (c i : ℝ)) ^ (p i - 1) := by
  let efib : V ≃ Σ i : Fin k, {u : V // π u = i} :=
    ⟨fun u ↦ ⟨π u, ⟨u, rfl⟩⟩, fun ⟨_, u, _⟩ ↦ u, fun _ ↦ rfl, fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩
  let e : V ≃ Σ i : Fin k, Fin (p i) := efib.trans (Equiv.sigmaCongrRight fun i ↦
    Fintype.equivOfCardEq ((Fintype.card_subtype _).trans
      ((hcard i).trans (Fintype.card_fin _).symm)))
  have hπ_symm : ∀ u : Σ i : Fin k, Fin (p i), π (e.symm u) = u.1 := fun u ↦ by
    have he : (e (e.symm u)).1 = π (e.symm u) := rfl
    simpa only [Equiv.apply_symm_apply] using he.symm
  let cR : Fin k → ℝ := fun i ↦ (c i : ℝ)
  let bR : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ (b i j : ℝ)
  have hmat : Matrix.reindex e e (H.adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix p 0 cR bR := by
    ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply,
      Matrix.shiftedBlockEquitableMatrix_apply, Pi.zero_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hiff := hadj (e.symm u) (e.symm v) (fun h ↦ huv (e.symm.injective h))
      rw [hπ_symm u, hπ_symm v] at hiff; simp only [huv, ↓reduceIte]
      by_cases hfst : u.1 = v.1
      · simp only [hfst, ↓reduceIte] at hiff ⊢; rcases hc v.1 with h0 | h1 <;> simp [cR, *]
      · simp only [hfst, ↓reduceIte] at hiff ⊢; rcases hb u.1 v.1 with h0 | h1 <;> simp [bR, *]
  rw [← Matrix.charpoly_reindex e (H.adjMatrix ℝ), hmat,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp 0 cR bR, Polynomial.eval_mul,
    charpoly_eval_eq_det_sub, Polynomial.eval_prod]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by dsimp only [cR]; simp)

private lemma charpoly_eval_top_fin {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (((⊤ : SimpleGraph (Fin m)).adjMatrix ℝ).charpoly).eval x =
      (x - ((m : ℝ) - 1)) * (x + 1) ^ (m - 1) := by
  rw [charpoly_eval_of_block_partition (k := 1) (⊤ : SimpleGraph (Fin m)) (fun _ ↦ 0) (fun _ ↦ m)
    (fun _ ↦ hm) (fun i ↦ by rw [Subsingleton.elim i 0]; simp) (fun _ ↦ 1) (fun _ _ ↦ 0)
    (fun _ ↦ Or.inr rfl) (fun _ _ ↦ Or.inl rfl) (fun u v huv ↦ by simp [huv]) x,
    Matrix.det_fin_one, Fin.prod_univ_one]
  simp [Nat.cast_sub hm]

private lemma charpoly_eval_coalesce_top_fin (k : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (y : W) (x : ℝ) :
    (((coalesce (⊤ : SimpleGraph (Fin (k + 2))) H 0 y).adjMatrix ℝ).charpoly).eval x =
      (x + 1) ^ k * ((x - (k : ℝ)) * ((H.adjMatrix ℝ).charpoly).eval x -
        ((k : ℝ) + 1) * (((H.induce {z : W | z ≠ y}).adjMatrix ℝ).charpoly).eval x) := by
  have h1 := congrArg (Polynomial.eval x)
    (charpoly_coalesce (⊤ : SimpleGraph (Fin (k + 2))) H 0 y)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at h1
  let isoTop : (⊤ : SimpleGraph (Fin (k + 2))).comap (0 : Fin (k + 2)).succAbove ≃g
      (⊤ : SimpleGraph (Fin (k + 1))) := ⟨Equiv.refl _, Fin.succAbove_right_injective.ne_iff.symm⟩
  have hind_cp : ((((⊤ : SimpleGraph (Fin (k + 2))).induce
      {z : Fin (k + 2) | z ≠ 0}).adjMatrix ℝ).charpoly).eval x =
        (x - (((k + 1 : ℕ) : ℝ) - 1)) * (x + 1) ^ k := by
    rw [charpoly_adjMatrix_eq_of_iso
        ((induceSuccAboveIso (⊤ : SimpleGraph (Fin (k + 2))) 0).trans isoTop),
      charpoly_eval_top_fin (by omega)]; rfl
  rw [h1, charpoly_eval_top_fin (by omega), hind_cp]; push_cast; ring

private lemma det_sub_fin_two (x : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.diagonal (fun _ : Fin 2 ↦ x) - M).det = (x - M 0 0) * (x - M 1 1) - M 0 1 * M 1 0 := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.diagonal_apply, Fin.isValue,
    ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]; ring

private lemma det_sub_fin_three (x : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.diagonal (fun _ : Fin 3 ↦ x) - M).det =
      (x - M 0 0) * ((x - M 1 1) * (x - M 2 2) - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * (x - M 2 2) + M 1 2 * M 2 0) -
      M 0 2 * (M 1 0 * M 2 1 + (x - M 1 1) * M 2 0) := by
  rw [Matrix.det_fin_three]; simp only [Matrix.sub_apply, Matrix.diagonal_apply, Fin.isValue,
    ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring

private lemma det_sub_fin_four_tridiag (x : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0)
    (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) (h31 : M 3 1 = 0) :
    (Matrix.diagonal (fun _ : Fin 4 ↦ x) - M).det =
      (x - M 0 0) * ((x - M 1 1) * ((x - M 2 2) * (x - M 3 3) - M 2 3 * M 3 2) -
        M 1 2 * M 2 1 * (x - M 3 3)) -
      M 0 1 * M 1 0 * ((x - M 2 2) * (x - M 3 3) - M 2 3 * M 3 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two,
    even_two.neg_one_pow, Fin.isValue, show (3 : Fin 4).1 = 3 from rfl, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = 3 from rfl, Fin.succAbove_zero,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    h02, h03, h13, h20, h30, h31]; ring

private def ceTridiagC : Fin 4 → ℕ | 0 => 1 | _ => 0
private def ceTridiagB : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1 | _, _ => 0

private lemma charpoly_eval_of_tridiag_four {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (π : V → Fin 4) (p₀ p₃ : ℕ)
    (hp : ∀ i, 1 ≤ (![p₀, 1, 1, p₃] : Fin 4 → ℕ) i)
    (hcard : ∀ i, (Finset.univ.filter (fun u : V ↦ π u = i)).card = (![p₀, 1, 1, p₃] : Fin 4 → ℕ) i)
    (hadj : ∀ u v : V, u ≠ v →
      (H.Adj u v ↔ (if π u = π v then ceTridiagC (π u) = 1 else ceTridiagB (π u) (π v) = 1)))
    (x : ℝ) : ((H.adjMatrix ℝ).charpoly).eval x =
      ((x - ((p₀ - 1 : ℕ) : ℝ)) * (x * (x ^ 2 - (p₃ : ℝ)) - x) -
        (p₀ : ℝ) * (x ^ 2 - (p₃ : ℝ))) * ((x + 1) ^ (p₀ - 1) * x ^ (p₃ - 1)) := by
  rw [charpoly_eval_of_block_partition H π ![p₀, 1, 1, p₃] hp hcard ceTridiagC ceTridiagB
      (by decide) (by decide) hadj x,
    det_sub_fin_four_tridiag _ _ (by simp [ceTridiagB]) (by simp [ceTridiagB])
      (by simp [ceTridiagB]) (by simp [ceTridiagB]) (by simp [ceTridiagB]) (by simp [ceTridiagB]),
    Fin.prod_univ_four]
  simp only [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Fin.isValue, ↓reduceIte, ceTridiagC, ceTridiagB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring

private lemma charpoly_eval_of_clique_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (π : V → Fin 2) (m : ℕ)
    (hp : ∀ i, 1 ≤ (![4, m + 1] : Fin 2 → ℕ) i)
    (hcard : ∀ i, (Finset.univ.filter (fun u : V ↦ π u = i)).card = (![4, m + 1] : Fin 2 → ℕ) i)
    (hadj : ∀ u v : V, u ≠ v →
      (H.Adj u v ↔ (if π u = π v then (![1, 0] : Fin 2 → ℕ) (π u) = 1 else False))) (x : ℝ) :
    ((H.adjMatrix ℝ).charpoly).eval x = (x - 3) * (x + 1) ^ 3 * x ^ (m + 1) := by
  rw [charpoly_eval_of_block_partition H π ![4, m + 1] hp hcard ![1, 0] (fun _ _ ↦ 0)
      (by decide) (fun _ _ ↦ Or.inl rfl) (fun u v huv ↦ by simpa using hadj u v huv) x,
    det_sub_fin_two, Fin.prod_univ_two]
  simp only [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_sub_cancel]
  push_cast; ring

private lemma adjSpectralRadius_eq_three_of_charpoly_eval {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hcp : ∀ x : ℝ, ((G.adjMatrix ℝ).charpoly).eval x = (x - 3) * (x + 1) ^ 3 * x ^ m) :
    G.adjSpectralRadius = 3 := by
  have hgt2 : 2 < G.adjSpectralRadius := lt_adjSpectralRadius_of_charpoly_eval_neg (x := 2) (by
    rw [hcp 2]; have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    linarith)
  have hroot : ((G.adjMatrix ℝ).charpoly).eval G.adjSpectralRadius = 0 :=
    adjSpectralRadius_isRoot_charpoly G
  rw [hcp] at hroot; set ρ := G.adjSpectralRadius
  have hρ : 0 < ρ := by linarith
  have hpos : 0 < (ρ + 1) ^ 3 * ρ ^ m := by positivity
  rcases mul_eq_zero.mp (by linear_combination hroot : (ρ - 3) * ((ρ + 1) ^ 3 * ρ ^ m) = 0)
    with hsub | hp <;> linarith

/-! #### Clique-star family and Counterexample 2.5 -/

private def cliqueStarAdj {n : ℕ} (a b : Fin n) : Bool :=
  (a != b) && ((decide (a.1 ≤ 3) && decide (b.1 ≤ 3)) ||
    (decide (a.1 = 4) && decide (3 ≤ b.1)) || (decide (b.1 = 4) && decide (3 ≤ a.1)))

private def cliqueStarGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := cliqueStarAdj a b = true
  symm := ⟨fun a b h ↦ by
    simp only [cliqueStarAdj, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
      decide_eq_true_eq] at h ⊢; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun a h ↦ by simp [cliqueStarAdj] at h⟩

private instance instDecidableRelCliqueStarAdj (n : ℕ) : DecidableRel (cliqueStarGraph n).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (cliqueStarAdj a b = true))

private lemma connected_cliqueStarGraph {n : ℕ} (hn : 5 ≤ n) : (cliqueStarGraph n).Connected := by
  let v0 : Fin n := ⟨0, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩; let v4 : Fin n := ⟨4, by omega⟩
  have h03 : (cliqueStarGraph n).Adj v0 v3 := by simp [cliqueStarGraph, cliqueStarAdj, v0, v3]
  have h34 : (cliqueStarGraph n).Adj v3 v4 := by simp [cliqueStarGraph, cliqueStarAdj, v3, v4]
  have h04 : (cliqueStarGraph n).Reachable v0 v4 := h03.reachable.trans h34.reachable
  have h0 : ∀ x : Fin n, (cliqueStarGraph n).Reachable v0 x := fun x ↦ by
    by_cases hx0 : x = v0; · subst hx0; exact Reachable.refl v0
    by_cases hx3 : x.1 ≤ 3
    · exact Adj.reachable (by simp [cliqueStarGraph, cliqueStarAdj, v0, Ne.symm hx0, hx3])
    · by_cases hx4 : x = v4; · subst hx4; exact h04
      exact h04.trans (Adj.reachable (by
        have h3x : 3 ≤ x.1 := by omega
        simp [cliqueStarGraph, cliqueStarAdj, v4, Ne.symm hx4, h3x]))
  have : Nonempty (Fin n) := ⟨v0⟩; exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private lemma charpoly_eval_ce25G2 (x : ℝ) : (((cliqueStarGraph 9).adjMatrix ℝ).charpoly).eval x =
    (x ^ 4 - 2 * x ^ 3 - 8 * x ^ 2 + 10 * x + 12) * ((x + 1) ^ 2 * x ^ 3) := by
  rw [charpoly_eval_of_tridiag_four (cliqueStarGraph 9) ![0, 0, 0, 1, 2, 3, 3, 3, 3] 3 4
    (by decide) (by decide) (by decide) x]; push_cast; ring

private lemma charpoly_eval_ce25G2_sub_v (x : ℝ) :
    ((((cliqueStarGraph 9).induce {y : Fin 9 | y ≠ 0}).adjMatrix ℝ).charpoly).eval x =
      (x ^ 4 - x ^ 3 - 7 * x ^ 2 + 5 * x + 8) * ((x + 1) * x ^ 3) := by
  rw [charpoly_adjMatrix_eq_of_iso (induceSuccAboveIso (cliqueStarGraph 9) 0),
    charpoly_eval_of_tridiag_four ((cliqueStarGraph 9).comap (0 : Fin 9).succAbove)
      ![0, 0, 1, 2, 3, 3, 3, 3] 2 4 (by decide) (by decide) (by decide) x]; push_cast; ring

private lemma charpoly_eval_ce25G2_sub_w (x : ℝ) :
    ((((cliqueStarGraph 9).induce {y : Fin 9 | y ≠ 4}).adjMatrix ℝ).charpoly).eval x =
      (x - 3) * (x + 1) ^ 3 * x ^ 4 :=
  charpoly_eval_of_clique_isolated ((cliqueStarGraph 9).comap (4 : Fin 9).succAbove)
      ![0, 0, 0, 0, 1, 1, 1, 1] 3 (by decide) (by decide) (by decide) x ▸
    congrArg (Polynomial.eval x) (charpoly_adjMatrix_eq_of_iso (induceSuccAboveIso _ 4))

/-- Connected counterexample showing that the unamended inequality
`(G₂ - v).adjSpectralRadius < (G₂ - w).adjSpectralRadius` does not imply
`(coalesce G₁ G₂ u w).adjSpectralRadius < (coalesce G₁ G₂ u v).adjSpectralRadius`, even when both
`G₁` (`K_6` on `Fin 6`) and `G₂` (on `Fin 9`) are connected. -/
theorem exists_connected_counterexample_lemma_2_5 :
    ∃ (G₁ : SimpleGraph (Fin 6)) (G₂ : SimpleGraph (Fin 9))
      (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj) (u : Fin 6) (v w : Fin 9),
      G₁.Connected ∧ G₂.Connected ∧
        @SimpleGraph.adjSpectralRadius _ _ (G₂.induce {y : Fin 9 | y ≠ v}) (fun a b ↦ d₂ a.1 b.1) <
          @SimpleGraph.adjSpectralRadius _ _ (G₂.induce {y : Fin 9 | y ≠ w})
            (fun a b ↦ d₂ a.1 b.1) ∧
        @SimpleGraph.adjSpectralRadius _ _ (coalesce G₁ G₂ u v)
            (@instDecidableRelCoalesceAdj _ _ G₁ G₂ u v _ d₁ d₂) <
          @SimpleGraph.adjSpectralRadius _ _ (coalesce G₁ G₂ u w)
            (@instDecidableRelCoalesceAdj _ _ G₁ G₂ u w _ d₁ d₂) := by
  refine ⟨⊤, cliqueStarGraph 9, inferInstance, instDecidableRelCliqueStarAdj 9, 0, 0, 4,
    connected_top, connected_cliqueStarGraph (by decide), ?_, ?_⟩
  · have : Nonempty {y : Fin 9 | y ≠ 4} := ⟨⟨0, by decide⟩⟩
    have : Nonempty {y : Fin 9 | y ≠ 0} := ⟨⟨1, by decide⟩⟩
    have hw_eq3 : ((cliqueStarGraph 9).induce {y : Fin 9 | y ≠ 4}).adjSpectralRadius = 3 :=
      adjSpectralRadius_eq_three_of_charpoly_eval charpoly_eval_ce25G2_sub_w
    have hv_lt3 : ((cliqueStarGraph 9).induce {y : Fin 9 | y ≠ 0}).adjSpectralRadius < 3 :=
      adjSpectralRadius_lt_of_eval_add_pos fun t ht ↦ by
        rw [charpoly_eval_ce25G2_sub_v]
        convert (show (0 : ℝ) < (14 + 44 * t + 38 * t ^ 2 + 11 * t ^ 3 + t ^ 4) *
            ((t + 4) * (t + 3) ^ 3) by positivity) using 1; ring
    exact (adjSpectralRadius_congr _ _).trans_lt
      (hv_lt3.trans_eq (hw_eq3.symm.trans (adjSpectralRadius_congr _ _).symm))
  · have : Nonempty (Fin 6 ⊕ {y : Fin 9 // y ≠ 0}) := ⟨Sum.inl 0⟩
    refine lt_trans (adjSpectralRadius_lt_of_eval_add_pos fun t ht ↦ ?_)
      (lt_adjSpectralRadius_of_charpoly_eval_neg (x := 519 / 100) (by
        rw [charpoly_eval_coalesce_top_fin 4 (cliqueStarGraph 9) 4 (519 / 100),
          charpoly_eval_ce25G2, charpoly_eval_ce25G2_sub_w]; norm_num))
    rw [charpoly_eval_coalesce_top_fin 4 (cliqueStarGraph 9) 0 (t + 519 / 100),
      charpoly_eval_ce25G2, charpoly_eval_ce25G2_sub_v]
    convert (show (0 : ℝ) < (t + 619 / 100) ^ 5 * (t + 519 / 100) ^ 3 *
        (12581747483381 / 1000000000000 + 12546903454547 / 5000000000 * t +
          57927833963 / 20000000 * t ^ 2 + 63390109 / 50000 * t ^ 3 +
          526583 / 2000 * t ^ 4 + 1307 / 50 * t ^ 5 + t ^ 6) by positivity) using 1
    push_cast; ring

/-! ### 4. Repaired Coalescence Graph-Comparison Principle and Counterexample -/

/-- Characteristic-polynomial coalescence graph comparison: if `G` is connected with
`1 ≤ G.degree u`, `H₂` is connected, and at `x = (coalesce G H₂ u v₂).adjSpectralRadius` one has
$\varphi(H_1, x) < \varphi(H_2, x)$ and $\varphi(H_2 - v_2, x) \le \varphi(H_1 - v_1, x)$, then
`(coalesce G H₂ u v₂).adjSpectralRadius < (coalesce G H₁ u v₁).adjSpectralRadius`. -/
theorem adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le {V W₁ W₂ : Type*} [Fintype V]
    [DecidableEq V] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj] {u : V} {v₁ : W₁} {v₂ : W₂}
    (hG : G.Connected) (hdeg : 1 ≤ G.degree u) (hH₂ : H₂.Connected)
    (hchar : ((H₁.adjMatrix ℝ).charpoly).eval ((coalesce G H₂ u v₂).adjSpectralRadius) <
      ((H₂.adjMatrix ℝ).charpoly).eval ((coalesce G H₂ u v₂).adjSpectralRadius))
    (hind : (((H₂.induce {y : W₂ | y ≠ v₂}).adjMatrix ℝ).charpoly).eval
        ((coalesce G H₂ u v₂).adjSpectralRadius) ≤
      (((H₁.induce {y : W₁ | y ≠ v₁}).adjMatrix ℝ).charpoly).eval
        ((coalesce G H₂ u v₂).adjSpectralRadius)) :
    (coalesce G H₂ u v₂).adjSpectralRadius < (coalesce G H₁ u v₁).adjSpectralRadius := by
  let x := (coalesce G H₂ u v₂).adjSpectralRadius
  have : Nonempty (V ⊕ {y : W₂ // y ≠ v₂}) := ⟨Sum.inl u⟩
  have hroot : (((coalesce G H₂ u v₂).adjMatrix ℝ).charpoly).eval x = 0 :=
    adjSpectralRadius_isRoot_charpoly (coalesce G H₂ u v₂)
  have hx_gt : (G.induce {z : V | z ≠ u}).adjSpectralRadius < x :=
    adjSpectralRadius_induce_lt_coalesce hG hdeg hH₂
  have hdiff : (((coalesce G H₁ u v₁).adjMatrix ℝ).charpoly).eval x =
      (((G.induce {z : V | z ≠ u}).adjMatrix ℝ).charpoly).eval x *
          (((H₁.adjMatrix ℝ).charpoly).eval x - ((H₂.adjMatrix ℝ).charpoly).eval x) +
        (((G.adjMatrix ℝ).charpoly).eval x -
            x * (((G.induce {z : V | z ≠ u}).adjMatrix ℝ).charpoly).eval x) *
          ((((H₁.induce {y : W₁ | y ≠ v₁}).adjMatrix ℝ).charpoly).eval x -
            (((H₂.induce {y : W₂ | y ≠ v₂}).adjMatrix ℝ).charpoly).eval x) := by
    have h1 := congrArg (Polynomial.eval x) (charpoly_coalesce G H₁ u v₁)
    have h2 := congrArg (Polynomial.eval x) (charpoly_coalesce G H₂ u v₂)
    rw [hroot] at h2
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X] at h1 h2; linear_combination h1 - h2
  exact lt_adjSpectralRadius_of_charpoly_eval_neg (by
    rw [hdiff]
    linarith [mul_neg_of_pos_of_neg (charpoly_eval_pos_of_adjSpectralRadius_lt hx_gt)
        (sub_neg.mpr hchar),
      mul_nonpos_of_nonpos_of_nonneg (charpoly_eval_sub_mul_induce_lt_zero hdeg hx_gt).le
        (sub_nonneg.mpr hind)])

/-! #### Concrete 8-vertex graphs and Counterexample 2.6 -/

private def ce26AdjH1 (a b : Fin 8) : Bool :=
  (a != b) && ((decide (a.1 ≤ 3) && decide (b.1 ≤ 3)) ||
    (a == 0 && decide (4 ≤ b.1)) || (b == 0 && decide (4 ≤ a.1)))
private def ce26H1 : SimpleGraph (Fin 8) :=
  { Adj := fun a b ↦ ce26AdjH1 a b = true, symm := ⟨by decide⟩, loopless := ⟨by decide⟩ }
private instance instDecidableRelCe26H1Adj : DecidableRel ce26H1.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (ce26AdjH1 a b = true))

private lemma connected_ce26H1 : ce26H1.Connected := by
  have h0 : ∀ x : Fin 8, ce26H1.Reachable 0 x := fun x ↦ by
    fin_cases x; · exact Reachable.refl 0
    all_goals exact Adj.reachable (by decide)
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private def ce26CH1 : Fin 3 → ℕ | 1 => 1 | _ => 0
private def ce26BH1 : Fin 3 → Fin 3 → ℕ | 0, 1 | 0, 2 | 1, 0 | 2, 0 => 1 | _, _ => 0

private lemma charpoly_eval_of_ce26_three {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (π : V → Fin 3) (p₁ : ℕ)
    (hp : ∀ i, 1 ≤ (![1, p₁, 4] : Fin 3 → ℕ) i)
    (hcard : ∀ i, (Finset.univ.filter (fun u : V ↦ π u = i)).card = (![1, p₁, 4] : Fin 3 → ℕ) i)
    (hadj : ∀ u v : V, u ≠ v →
      (H.Adj u v ↔ (if π u = π v then ce26CH1 (π u) = 1 else ce26BH1 (π u) (π v) = 1))) (x : ℝ) :
    ((H.adjMatrix ℝ).charpoly).eval x = (x * (x * (x - ((p₁ - 1 : ℕ) : ℝ))) - (p₁ : ℝ) * x -
      4 * (x - ((p₁ - 1 : ℕ) : ℝ))) * ((x + 1) ^ (p₁ - 1) * x ^ 3) := by
  rw [charpoly_eval_of_block_partition H π ![1, p₁, 4] hp hcard ce26CH1 ce26BH1
      (by decide) (by decide) hadj x, det_sub_fin_three, Fin.prod_univ_three]
  simp only [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Fin.isValue, ↓reduceIte, ce26CH1, ce26BH1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring

private lemma charpoly_eval_ce26H1 (x : ℝ) : ((ce26H1.adjMatrix ℝ).charpoly).eval x =
    (x ^ 3 - 2 * x ^ 2 - 7 * x + 8) * ((x + 1) ^ 2 * x ^ 3) := by
  rw [charpoly_eval_of_ce26_three ce26H1 ![0, 1, 1, 1, 2, 2, 2, 2] 3
    (by decide) (by decide) (by decide) x]; push_cast; ring

private lemma charpoly_eval_ce26H1_sub (x : ℝ) :
    (((ce26H1.induce {y : Fin 8 | y ≠ 3}).adjMatrix ℝ).charpoly).eval x =
      (x ^ 3 - x ^ 2 - 6 * x + 4) * ((x + 1) * x ^ 3) := by
  rw [charpoly_adjMatrix_eq_of_iso (induceSuccAboveIso ce26H1 3),
    charpoly_eval_of_ce26_three (ce26H1.comap (3 : Fin 8).succAbove) ![0, 1, 1, 2, 2, 2, 2] 2
      (by decide) (by decide) (by decide) x]; push_cast; ring

private lemma charpoly_eval_ce26H2 (x : ℝ) : (((cliqueStarGraph 8).adjMatrix ℝ).charpoly).eval x =
    (x ^ 4 - 2 * x ^ 3 - 7 * x ^ 2 + 8 * x + 9) * ((x + 1) ^ 2 * x ^ 2) := by
  rw [charpoly_eval_of_tridiag_four (cliqueStarGraph 8) ![0, 0, 0, 1, 2, 3, 3, 3] 3 3
    (by decide) (by decide) (by decide) x]; push_cast; ring

private lemma charpoly_eval_ce26H2_sub (x : ℝ) :
    ((((cliqueStarGraph 8).induce {y : Fin 8 | y ≠ 4}).adjMatrix ℝ).charpoly).eval x =
      (x - 3) * (x + 1) ^ 3 * x ^ 3 :=
  charpoly_eval_of_clique_isolated ((cliqueStarGraph 8).comap (4 : Fin 8).succAbove)
      ![0, 0, 0, 0, 1, 1, 1] 2 (by decide) (by decide) (by decide) x ▸
    congrArg (Polynomial.eval x) (charpoly_adjMatrix_eq_of_iso (induceSuccAboveIso _ 4))

/-- Connected counterexample showing that for connected graphs `G` (`K_{10}` on `Fin 10`) and
equal-order connected graphs `H₁, H₂` (both on `Fin 8`), the unamended spectral conditions
`H₂.adjSpectralRadius < H₁.adjSpectralRadius` and
`(H₁ - v₁).adjSpectralRadius ≤ (H₂ - v₂).adjSpectralRadius` do not imply
`(coalesce G H₂ u v₂).adjSpectralRadius < (coalesce G H₁ u v₁).adjSpectralRadius`. -/
theorem exists_connected_counterexample_lemma_2_6 :
    ∃ (G : SimpleGraph (Fin 10)) (H₁ H₂ : SimpleGraph (Fin 8))
      (dG : DecidableRel G.Adj) (d₁ : DecidableRel H₁.Adj) (d₂ : DecidableRel H₂.Adj)
      (u : Fin 10) (v₁ v₂ : Fin 8),
      G.Connected ∧ H₁.Connected ∧ H₂.Connected ∧
        @SimpleGraph.adjSpectralRadius _ _ H₂ d₂ < @SimpleGraph.adjSpectralRadius _ _ H₁ d₁ ∧
        @SimpleGraph.adjSpectralRadius _ _ (H₁.induce {y : Fin 8 | y ≠ v₁}) (fun a b ↦ d₁ a.1 b.1) ≤
          @SimpleGraph.adjSpectralRadius _ _ (H₂.induce {y : Fin 8 | y ≠ v₂})
            (fun a b ↦ d₂ a.1 b.1) ∧
        @SimpleGraph.adjSpectralRadius _ _ (coalesce G H₁ u v₁)
            (@instDecidableRelCoalesceAdj _ _ G H₁ u v₁ _ dG d₁) <
          @SimpleGraph.adjSpectralRadius _ _ (coalesce G H₂ u v₂)
            (@instDecidableRelCoalesceAdj _ _ G H₂ u v₂ _ dG d₂) := by
  refine ⟨⊤, ce26H1, cliqueStarGraph 8, inferInstance, instDecidableRelCe26H1Adj,
    instDecidableRelCliqueStarAdj 8, 0, 3, 4, connected_top, connected_ce26H1,
    connected_cliqueStarGraph (by decide), ?_, ?_, ?_⟩
  · refine lt_trans (adjSpectralRadius_lt_of_eval_add_pos fun t ht ↦ ?_)
      (lt_adjSpectralRadius_of_charpoly_eval_neg (x := 16 / 5) (by
        rw [charpoly_eval_ce26H1]; norm_num))
    rw [charpoly_eval_ce26H2]
    convert (show (0 : ℝ) < (1401 / 625 + 4104 / 125 * t + 881 / 25 * t ^ 2 +
        54 / 5 * t ^ 3 + t ^ 4) * ((t + 21 / 5) ^ 2 * (t + 16 / 5) ^ 2) by positivity) using 1
    ring
  · have : Nonempty {y : Fin 8 | y ≠ 4} := ⟨⟨0, by decide⟩⟩
    have : Nonempty {y : Fin 8 | y ≠ 3} := ⟨⟨0, by decide⟩⟩
    have hH2s_eq3 : ((cliqueStarGraph 8).induce {y : Fin 8 | y ≠ 4}).adjSpectralRadius = 3 :=
      adjSpectralRadius_eq_three_of_charpoly_eval charpoly_eval_ce26H2_sub
    have hH1s_lt3 : (ce26H1.induce {y : Fin 8 | y ≠ 3}).adjSpectralRadius < 3 :=
      adjSpectralRadius_lt_of_eval_add_pos fun t ht ↦ by
        rw [charpoly_eval_ce26H1_sub]
        convert (show (0 : ℝ) < (4 + 15 * t + 8 * t ^ 2 + t ^ 3) * ((t + 4) * (t + 3) ^ 3)
            by positivity) using 1; ring
    exact ((adjSpectralRadius_congr _ _).trans_lt
      (hH1s_lt3.trans_eq (hH2s_eq3.symm.trans (adjSpectralRadius_congr _ _).symm))).le
  · have : Nonempty (Fin 10 ⊕ {y : Fin 8 // y ≠ 3}) := ⟨Sum.inl 0⟩
    refine lt_trans (adjSpectralRadius_lt_of_eval_add_pos fun t ht ↦ ?_)
      (lt_adjSpectralRadius_of_charpoly_eval_neg (x := 4523 / 500) (by
        rw [charpoly_eval_coalesce_top_fin 8 (cliqueStarGraph 8) 4 (4523 / 500),
          charpoly_eval_ce26H2, charpoly_eval_ce26H2_sub]; norm_num))
    rw [charpoly_eval_coalesce_top_fin 8 ce26H1 3 (t + 4523 / 500), charpoly_eval_ce26H1,
      charpoly_eval_ce26H1_sub]
    convert (show (0 : ℝ) < (t + 5023 / 500) ^ 9 * (t + 4523 / 500) ^ 3 *
        (132029416574343 / 31250000000000 + 73937646084641 / 12500000000 * t +
          34926825367 / 12500000 * t ^ 2 + 12066129 / 25000 * t ^ 3 +
          3623 / 100 * t ^ 4 + t ^ 5) by positivity) using 1
    push_cast; ring

end Papers.arxiv_2406_17820

end
