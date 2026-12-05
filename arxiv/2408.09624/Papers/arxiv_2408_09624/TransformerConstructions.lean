module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09624.TransformerDefs
public import Papers.arxiv_2408_09624.VeroneseAndPB
public import Papers.arxiv_2408_09624.OneLayerBlocks

import Mathlib.Basic.Real.Basic

/-!
# Transformer Constructions for Quadratic and Iterated Veronese Maps (`arXiv:2408.09624v1`, §4.3)

This module formalizes Lemma `\label{lem:main2}` and its
autoregressive counterpart from Section 4.3 of Lai, Lim,
and Liu (*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`):

- **Quadratic Veronese map as a 2-layer encoder and decoder (`quadVeronese_is_twoLayerEncoder`,
  `quadVeronese_is_twoLayerDecoder`)**:
  The quadratic Veronese map `v_2 : ℝ^{n × p} → ℝ^{N(np, 2)}` is realized in block-diagonal
  column form by a 2-layer ReLU encoder (and causally by a 2-layer ReLU decoder) with
  one-hidden-layer feed-forward networks.
- **Iterated quadratic Veronese map (`iterQuadVeronese_is_encoder`,
  `iterQuadVeronese_is_decoder`)**:
  Iterating the 2-layer quadratic Veronese block `t` times yields a `(2t)`-layer ReLU encoder
  (and decoder) realizing `v_2^[t]` in block-diagonal column form.

## Source correspondence

- `\label{lem:main2}`, `\label{cor:auto}`:
  `quadVeronese_is_twoLayerEncoder`, `quadVeronese_is_twoLayerDecoder`,
  `iterQuadVeronese_is_encoder`, `iterQuadVeronese_is_decoder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NeuralNetwork NeuralNetwork.ANN

/-! ### Lemma `lem:main2`: Quadratic and Iterated Veronese Maps as Encoders & Decoders -/

section QuadraticVeroneseEncoder

/-- Output row dimension `N(n * p, 2) * p` of the block-diagonal quadratic Veronese matrix. -/
abbrev quadVeroneseOutDim (n p : ℕ) : ℕ :=
  Fintype.card (MonomialExp (Fin (n * p)) 2) * p

/-- Block-diagonal matrix placing `v_2(X)` in each column `j`. -/
noncomputable def quadVeroneseMat (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (quadVeroneseOutDim n p)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let rc := finProdFinEquiv.symm idx
    if rc.2 = j then
      let e := Fintype.equivFin (MonomialExp (Fin (n * p)) 2)
      veroneseMat n p 2 X (e.symm rc.1)
    else 0

/-- Causally-masked block-diagonal matrix placing all monomials of degree `≤ 2` in entries
`X_{i, j'}` with `j' ≤ j` into column `j`. -/
noncomputable def causalQuadVeroneseMat (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (quadVeroneseOutDim n p)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let rc := finProdFinEquiv.symm idx
    if rc.2 = j then
      let e := Fintype.equivFin (MonomialExp (Fin (n * p)) 2)
      let X_le : Matrix (Fin n) (Fin p) ℝ :=
        Matrix.of fun i c ↦ if c ≤ j then X i c else 0
      veroneseMat n p 2 X_le (e.symm rc.1)
    else 0

private inductive MonomialTwoForm (σ : Type*)
  | one
  | single (r : σ)
  | pair (r q : σ)

private noncomputable def classifyMonomialExpTwo {σ : Type*} [Fintype σ] [DecidableEq σ]
    (α : MonomialExp σ 2) : MonomialTwoForm σ :=
  let S := Finset.univ.filter (fun s : σ ↦ 0 < (α.1 s).val)
  if hS0 : S = ∅ then .one
  else if hS1 : ∃ r : σ, S = {r} then
    let r := Classical.choose hS1
    if (α.1 r).val = 1 then .single r else .pair r r
  else
    let r := Classical.choose (Finset.nonempty_iff_ne_empty.mpr hS0)
    let S' := S.erase r
    have hS'ne : S'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hS1
      refine ⟨r, ?_⟩
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs
        by_contra hsr
        have : s ∈ S' := Finset.mem_erase.mpr ⟨hsr, hs⟩
        rw [hemp] at this
        exact Finset.notMem_empty s this
      · rintro rfl
        exact Classical.choose_spec (Finset.nonempty_iff_ne_empty.mpr hS0)
    .pair r (Classical.choose hS'ne)

private lemma veroneseOn_two_eq_classify {σ : Type*} [Fintype σ] [DecidableEq σ]
    (α : MonomialExp σ 2) (x : σ → ℝ) :
    veroneseOn σ 2 x α =
      match classifyMonomialExpTwo α with
      | .one => 1
      | .single r => x r
      | .pair r q => x r * x q := by
  dsimp only [classifyMonomialExpTwo]
  rw [veroneseOn_def]
  dsimp only
  set S := Finset.univ.filter (fun s : σ ↦ 0 < (α.1 s).val)
  split_ifs with hS0 hS1 h1
  · refine Finset.prod_eq_one fun s _ ↦ ?_
    have hs : s ∉ S := by dsimp [S]; rw [hS0]; exact Finset.notMem_empty s
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hs
    simp [hs]
  · set r := Classical.choose hS1
    have hrS : S = {r} := Classical.choose_spec hS1
    rw [Finset.prod_eq_single r]
    · simp [h1]
    · intro s _ hsr
      have hs : s ∉ S := by simp [hrS, hsr]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hs
      simp [hs]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · set r := Classical.choose hS1
    have hrS : S = {r} := Classical.choose_spec hS1
    have hr_in : r ∈ S := by simp [hrS]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr_in
    have hr_lt : (α.1 r).val < 3 := (α.1 r).isLt
    have hr2 : (α.1 r).val = 2 := by omega
    rw [Finset.prod_eq_single r]
    · simp [hr2, sq]
    · intro s _ hsr
      have hs : s ∉ S := by simp [hrS, hsr]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hs
      simp [hs]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · set r := Classical.choose (Finset.nonempty_iff_ne_empty.mpr hS0)
    have hrS : r ∈ S := Classical.choose_spec (Finset.nonempty_iff_ne_empty.mpr hS0)
    set S' := S.erase r
    have hS'ne : S'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hS1
      refine ⟨r, ?_⟩
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hs
        by_contra hsr
        have : s ∈ S' := Finset.mem_erase.mpr ⟨hsr, hs⟩
        rw [hemp] at this
        exact Finset.notMem_empty s this
      · rintro rfl; exact hrS
    set q := Classical.choose hS'ne
    have hqS' : q ∈ S' := Classical.choose_spec hS'ne
    have hqr : q ≠ r := (Finset.mem_erase.mp hqS').1
    have hqS : q ∈ S := (Finset.mem_erase.mp hqS').2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hrS hqS
    have hsum2 : (α.1 r).val + (α.1 q).val ≤ ∑ s : σ, (α.1 s).val := by
      have hsub : ({r, q} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : σ ↦ (α.1 s).val) hsub
        (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hqr.symm] at hle
      exact hle
    have hdeg := α.2
    have hr1 : (α.1 r).val = 1 := by omega
    have hq1 : (α.1 q).val = 1 := by omega
    have hother : ∀ s : σ, s ≠ r → s ≠ q → (α.1 s).val = 0 := by
      intro s hsr hsq
      by_contra hs0
      have hsub : ({r, q, s} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : σ ↦ (α.1 s).val) hsub
        (fun _ _ _ ↦ Nat.zero_le _)
      have hs_notin : s ∉ ({r, q} : Finset σ) := by simp [hsr, hsq]
      have hqr_notin : r ∉ ({q} : Finset σ) := by simp [hqr.symm]
      have hsum3 : ∑ u ∈ ({r, q, s} : Finset σ), (α.1 u).val =
          (α.1 s).val + ((α.1 r).val + (α.1 q).val) := by
        have heq : ({r, q, s} : Finset σ) = insert s (insert r {q}) := by
          ext u; simp [or_comm, or_left_comm]
        rw [heq, Finset.sum_insert hs_notin, Finset.sum_insert hqr_notin, Finset.sum_singleton]
      omega
    have hpair_prod : (∏ s : σ, x s ^ (α.1 s).val) =
        ∏ s ∈ ({r, q} : Finset σ), x s ^ (α.1 s).val := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp [hother s hs.1 hs.2]
    rw [hpair_prod, Finset.prod_pair hqr.symm, hr1, hq1, pow_one, pow_one]

private noncomputable def twoLayerQuadHeads1 (n p : ℕ) :
    MultiHeadAttention ((n * p) * p + p) n p p 1 :=
  ⟨fun idx ↦
    match finSumFinEquiv.symm idx with
    | .inl a =>
      let p1 := finProdFinEquiv.symm a
      let ij₀ := finProdFinEquiv.symm p1.1
      entrySelectorHead n p ij₀.1 ij₀.2 p1.2
    | .inr j₁ =>
      constOneSelectorHead n p j₁⟩

private noncomputable def twoLayerQuadM₁ (h₁ : ℕ) :
    Matrix (Fin (2 * (h₁ * 1))) (Fin (h₁ * 1)) ℝ :=
  Matrix.of fun idx r ↦
    let s := finProdFinEquiv.symm idx
    if s.2 = r then (if s.1 = 0 then 1 else -1) else 0

private noncomputable def twoLayerQuadFFN1 (n p : ℕ) : NeuralNetwork.ANN :=
  oneLayerLinearNN (twoLayerQuadM₁ ((n * p) * p + p)) 0

private noncomputable def twoLayerQuadHeads2 (n p : ℕ) :
    MultiHeadAttention ((2 * (((n * p) * p + p) * 1)) * (2 * (((n * p) * p + p) * 1)) * p)
      (2 * (((n * p) * p + p) * 1)) p p 1 :=
  ⟨fun idx ↦
    let p1 := finProdFinEquiv.symm idx
    let p2 := finProdFinEquiv.symm p1.1
    quadReluSelectorHead (2 * (((n * p) * p + p) * 1)) p p2.1 p2.2 p1.2⟩

private def quadIdxConst (n p : ℕ) (j₁ : Fin p) : Fin (((n * p) * p + p) * 1) :=
  finProdFinEquiv (finSumFinEquiv (Sum.inr j₁), (0 : Fin 1))

private def quadIdxEntry (n p : ℕ) (r : Fin (n * p)) (j₁ : Fin p) :
    Fin (((n * p) * p + p) * 1) :=
  finProdFinEquiv (finSumFinEquiv (Sum.inl (finProdFinEquiv (r, j₁))), (0 : Fin 1))

private def quadPosRow (h₁ : ℕ) (k : Fin (h₁ * 1)) : Fin (2 * (h₁ * 1)) :=
  finProdFinEquiv ((0 : Fin 2), k)

private def quadNegRow (h₁ : ℕ) (k : Fin (h₁ * 1)) : Fin (2 * (h₁ * 1)) :=
  finProdFinEquiv ((1 : Fin 2), k)

private def quadIdxQuad (h₁ p : ℕ) (i₁ i₂ : Fin (2 * (h₁ * 1))) (j₁ : Fin p) :
    Fin (((2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p) * 1) :=
  finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (i₁, i₂), j₁), (0 : Fin 1))

private noncomputable def twoLayerQuadM₂ (n p : ℕ) :
    Matrix (Fin (quadVeroneseOutDim n p))
      (Fin (((2 * (((n * p) * p + p) * 1)) * (2 * (((n * p) * p + p) * 1)) * p) * 1)) ℝ :=
  let h₁ := (n * p) * p + p
  let eVer := Fintype.equivFin (MonomialExp (Fin (n * p)) 2)
  Matrix.of fun outIdx colIdx ↦
    let rc := finProdFinEquiv.symm outIdx
    let α := eVer.symm rc.1
    let j₁ := rc.2
    match classifyMonomialExpTwo α with
    | .one =>
      if colIdx = quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxConst n p j₁))
          (quadPosRow h₁ (quadIdxConst n p j₁)) j₁ then 1 else 0
    | .single r =>
      if colIdx = quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
          (quadPosRow h₁ (quadIdxConst n p j₁)) j₁ then 1 else 0
    | .pair r q =>
      (if colIdx = quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
          (quadPosRow h₁ (quadIdxEntry n p q j₁)) j₁ then 1 else 0) +
      (if colIdx = quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
          (quadNegRow h₁ (quadIdxEntry n p q j₁)) j₁ then -1 else 0)

private noncomputable def twoLayerQuadFFN2 (n p : ℕ) : NeuralNetwork.ANN :=
  oneLayerLinearNN (twoLayerQuadM₂ n p) 0

private lemma matrix_of_cast_refl {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (Matrix.of fun i j ↦ M (Fin.cast rfl i) j) = M := by
  ext i j; rfl

private lemma eval_twoLayerQuad_common (n p : ℕ) (isMasked : Bool)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    let h₁ := (n * p) * p + p
    let h₂ := (2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p
    let A₁ : Matrix (Fin (h₁ * 1)) (Fin p) ℝ :=
      if isMasked then (twoLayerQuadHeads1 n p).evalMaskedRelu X
      else (twoLayerQuadHeads1 n p).evalRelu X
    let Z₁ : Matrix (Fin (2 * (h₁ * 1))) (Fin p) ℝ :=
      Matrix.of fun i j ↦ matRealizeANN (twoLayerQuadFFN1 n p) A₁ i j
    let A₂ : Matrix (Fin (h₂ * 1)) (Fin p) ℝ :=
      if isMasked then (twoLayerQuadHeads2 n p).evalMaskedRelu Z₁
      else (twoLayerQuadHeads2 n p).evalRelu Z₁
    let Z₂ : Matrix (Fin (quadVeroneseOutDim n p)) (Fin p) ℝ :=
      Matrix.of fun i j ↦ matRealizeANN (twoLayerQuadFFN2 n p) A₂ i j
    Z₂ = if isMasked then causalQuadVeroneseMat n p X else quadVeroneseMat n p X := by
  intro h₁ h₂ A₁ Z₁ A₂ Z₂
  let flatX (j : Fin p) (r : Fin (n * p)) : ℝ :=
    let ij := finProdFinEquiv.symm r
    if isMasked then (if ij.2 ≤ j then X ij.1 ij.2 else 0) else X ij.1 ij.2
  have hA₁_const : ∀ (j₁ j : Fin p), A₁ (quadIdxConst n p j₁) j = if j = j₁ then 1 else 0 := by
    intro j₁ j
    dsimp only [A₁, quadIdxConst]
    cases isMasked
    · simp only [Bool.false_eq_true, ↓reduceIte, MultiHeadAttention.evalRelu_apply,
        twoLayerQuadHeads1, Equiv.symm_apply_apply, evalRelu_constOneSelectorHead]
    · simp only [↓reduceIte, MultiHeadAttention.evalMaskedRelu_apply,
        twoLayerQuadHeads1, Equiv.symm_apply_apply, evalMaskedRelu_constOneSelectorHead]
  have hA₁_entry : ∀ (r : Fin (n * p)) (j₁ j : Fin p),
      A₁ (quadIdxEntry n p r j₁) j = if j = j₁ then flatX j₁ r else 0 := by
    intro r j₁ j
    dsimp only [A₁, quadIdxEntry, flatX]
    cases isMasked
    · simp only [Bool.false_eq_true, ↓reduceIte, MultiHeadAttention.evalRelu_apply,
        twoLayerQuadHeads1, Equiv.symm_apply_apply, evalRelu_entrySelectorHead]
    · simp only [↓reduceIte, MultiHeadAttention.evalMaskedRelu_apply,
        twoLayerQuadHeads1, Equiv.symm_apply_apply, evalMaskedRelu_entrySelectorHead]
      by_cases hj : j = j₁
      · subst hj; simp only [↓reduceIte, and_true]
      · simp only [hj, ↓reduceIte, and_false]
  have hZ₁_pos : ∀ (k : Fin (h₁ * 1)) (j : Fin p), Z₁ (quadPosRow h₁ k) j = A₁ k j := by
    intro k j
    refine (realizeAt_oneLayerLinearNN (twoLayerQuadM₁ h₁) 0 (fun a ↦ A₁ a j)
      (quadPosRow h₁ k)).trans ?_
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
      twoLayerQuadM₁, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp only [quadPosRow, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
    · intro s _ hs
      have hne : (finProdFinEquiv.symm (quadPosRow h₁ k)).2 ≠ s := by
        simp only [quadPosRow, Equiv.symm_apply_apply]; exact Ne.symm hs
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ₁_neg : ∀ (k : Fin (h₁ * 1)) (j : Fin p), Z₁ (quadNegRow h₁ k) j = -A₁ k j := by
    intro k j
    refine (realizeAt_oneLayerLinearNN (twoLayerQuadM₁ h₁) 0 (fun a ↦ A₁ a j)
      (quadNegRow h₁ k)).trans ?_
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
      twoLayerQuadM₁, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp only [quadNegRow, Equiv.symm_apply_apply, ↓reduceIte, one_ne_zero, neg_one_mul]
    · intro s _ hs
      have hne : (finProdFinEquiv.symm (quadNegRow h₁ k)).2 ≠ s := by
        simp only [quadNegRow, Equiv.symm_apply_apply]; exact Ne.symm hs
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA₂_quad : ∀ (i₁ i₂ : Fin (2 * (h₁ * 1))) (j₁ j : Fin p),
      A₂ (quadIdxQuad h₁ p i₁ i₂ j₁) j =
        if isMasked then (if j₁ ≤ j then Z₁ i₁ j₁ * relu (Z₁ i₂ j) else 0)
        else Z₁ i₁ j₁ * relu (Z₁ i₂ j) := by
    intro i₁ i₂ j₁ j
    dsimp only [A₂, quadIdxQuad]
    cases isMasked
    · simp only [Bool.false_eq_true, ↓reduceIte, MultiHeadAttention.evalRelu_apply,
        twoLayerQuadHeads2, Equiv.symm_apply_apply, evalRelu_quadReluSelectorHead]
    · simp only [↓reduceIte, MultiHeadAttention.evalMaskedRelu_apply,
        twoLayerQuadHeads2, Equiv.symm_apply_apply, evalMaskedRelu_quadReluSelectorHead]
  ext outIdx j
  let rc := finProdFinEquiv.symm outIdx
  let eVer := Fintype.equivFin (MonomialExp (Fin (n * p)) 2)
  let α := eVer.symm rc.1
  let j₁ := rc.2
  have hrhs : (if isMasked then causalQuadVeroneseMat n p X else quadVeroneseMat n p X) outIdx j =
      if j = j₁ then veroneseOn (Fin (n * p)) 2 (flatX j₁) α else 0 := by
    cases isMasked
    · simp only [Bool.false_eq_true, ↓reduceIte, quadVeroneseMat, Matrix.of_apply,
        veroneseMat_def, veronese_def, flatX, rc, j₁, α, eVer]
      by_cases hj : j = (finProdFinEquiv.symm outIdx).2
      · subst hj; simp only [↓reduceIte]
      · have h2 : (finProdFinEquiv.symm outIdx).2 ≠ j := Ne.symm hj
        simp only [hj, h2, ↓reduceIte]
    · simp only [↓reduceIte, causalQuadVeroneseMat, Matrix.of_apply,
        veroneseMat_def, veronese_def, flatX, rc, j₁, α, eVer]
      by_cases hj : j = (finProdFinEquiv.symm outIdx).2
      · subst hj; simp only [↓reduceIte]
      · have h2 : (finProdFinEquiv.symm outIdx).2 ≠ j := Ne.symm hj
        simp only [hj, h2, ↓reduceIte]
  rw [hrhs]
  refine (realizeAt_oneLayerLinearNN (twoLayerQuadM₂ n p) 0
    (fun colIdx ↦ A₂ colIdx j) outIdx).trans ?_
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
    twoLayerQuadM₂, Matrix.of_apply]
  cases hcls : classifyMonomialExpTwo α with
  | one =>
    rw [Finset.sum_eq_single (quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxConst n p j₁))
        (quadPosRow h₁ (quadIdxConst n p j₁)) j₁)]
    · simp only [↓reduceIte, one_mul, hA₂_quad, hZ₁_pos, hA₁_const]
      by_cases hj : j = j₁
      · rw [hj, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        have h1 : veroneseOn (Fin (n * p)) 2 (flatX j₁) α = 1 := by
          rw [veroneseOn_two_eq_classify, hcls]
        simp [h1, relu_def]
      · cases isMasked <;> simp [hj, relu_def]
    · intro colIdx _ hne
      dsimp only
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | single r =>
    rw [Finset.sum_eq_single (quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
        (quadPosRow h₁ (quadIdxConst n p j₁)) j₁)]
    · simp only [↓reduceIte, hA₂_quad, hZ₁_pos, hA₁_entry, hA₁_const]
      by_cases hj : j = j₁
      · rw [hj, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        have h1 : veroneseOn (Fin (n * p)) 2 (flatX j₁) α = flatX j₁ r := by
          rw [veroneseOn_two_eq_classify, hcls]
        simp [h1, relu_def]
      · cases isMasked <;> simp [hj, relu_def]
    · intro colIdx _ hne
      dsimp only
      rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | pair r q =>
    let cPos := quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
      (quadPosRow h₁ (quadIdxEntry n p q j₁)) j₁
    let cNeg := quadIdxQuad h₁ p (quadPosRow h₁ (quadIdxEntry n p r j₁))
      (quadNegRow h₁ (quadIdxEntry n p q j₁)) j₁
    have hsum_pair : (∑ colIdx : Fin (h₂ * 1),
        ((if colIdx = cPos then (1 : ℝ) else 0) + (if colIdx = cNeg then -1 else 0)) *
          A₂ colIdx j) = A₂ cPos j - A₂ cNeg j := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have s1 : (∑ colIdx : Fin (h₂ * 1),
          (if colIdx = cPos then (1 : ℝ) else 0) * A₂ colIdx j) = A₂ cPos j := by
        rw [Finset.sum_eq_single cPos]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : (∑ colIdx : Fin (h₂ * 1),
          (if colIdx = cNeg then (-1 : ℝ) else 0) * A₂ colIdx j) = -A₂ cNeg j := by
        rw [Finset.sum_eq_single cNeg]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2]
      ring
    rw [hsum_pair]
    simp only [cPos, cNeg, hA₂_quad, hZ₁_pos, hZ₁_neg, hA₁_entry]
    by_cases hj : j = j₁
    · rw [hj]
      have h1 : veroneseOn (Fin (n * p)) 2 (flatX j₁) α = flatX j₁ r * flatX j₁ q := by
        rw [veroneseOn_two_eq_classify, hcls]
      rw [h1]
      simp only [↓reduceIte, le_refl]
      have hrelu_id : relu (flatX j₁ q) - relu (-flatX j₁ q) = flatX j₁ q := by
        simp only [relu_def]
        by_cases hq : 0 ≤ flatX j₁ q
        · have hq' : -flatX j₁ q ≤ 0 := neg_nonpos.mpr hq
          rw [max_eq_left hq, max_eq_right hq']; ring
        · push Not at hq
          have hq' : 0 ≤ -flatX j₁ q := neg_nonneg.mpr hq.le
          rw [max_eq_right hq.le, max_eq_left hq']; ring
      cases isMasked <;> simp <;> linear_combination flatX j₁ r * hrelu_id
    · cases isMasked <;> simp [hj, relu_def]

/-- Lemma `\label{lem:main2}`: for any `n, p ∈ ℕ`, the quadratic Veronese
map `v_2 : ℝ^{n × p} → ℝ^{N(np, 2)}` in block-diagonal column form `quadVeroneseMat n p` is
realized by a `2`-layer ReLU encoder `ε_2 = φ_2 ∘ α_2 ∘ φ_1 ∘ α_1` with one-hidden-layer
feed-forward networks. -/
theorem quadVeronese_is_twoLayerEncoder (n p : ℕ) :
    ∃ E : ReluEncoder 2 p n (quadVeroneseOutDim n p),
      E.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ, E.eval X = quadVeroneseMat n p X := by
  let h₁ := (n * p) * p + p
  let h₂ := (2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p
  let B₁ : ReluEncoderBlock p n (2 * (h₁ * 1)) :=
    ⟨h₁, p, 1, twoLayerQuadHeads1 n p, twoLayerQuadFFN1 n p, rfl, rfl⟩
  let B₂ : ReluEncoderBlock p (2 * (h₁ * 1)) (quadVeroneseOutDim n p) :=
    ⟨h₂, p, 1, twoLayerQuadHeads2 n p, twoLayerQuadFFN2 n p, rfl, rfl⟩
  refine ⟨ReluEncoder.cons B₂ (ReluEncoder.cons B₁ ReluEncoder.nil),
    ⟨rfl, rfl, trivial⟩, fun X ↦ ?_⟩
  have hcomm := eval_twoLayerQuad_common n p false X
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hcomm
  exact hcomm

/-- Masked counterpart of `quadVeronese_is_twoLayerEncoder`: for any
`n, p ∈ ℕ`, the causal quadratic Veronese map `causalQuadVeroneseMat n p` is realized by a
`2`-layer ReLU decoder `δ_2 = φ_2 ∘ β_2 ∘ φ_1 ∘ β_1` with one-hidden-layer feed-forward
networks. -/
theorem quadVeronese_is_twoLayerDecoder (n p : ℕ) :
    ∃ D : ReluDecoder 2 p n (quadVeroneseOutDim n p),
      D.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ, D.eval X = causalQuadVeroneseMat n p X := by
  let h₁ := (n * p) * p + p
  let h₂ := (2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p
  let B₁ : ReluDecoderBlock p n (2 * (h₁ * 1)) :=
    ⟨h₁, p, 1, twoLayerQuadHeads1 n p, twoLayerQuadFFN1 n p, rfl, rfl⟩
  let B₂ : ReluDecoderBlock p (2 * (h₁ * 1)) (quadVeroneseOutDim n p) :=
    ⟨h₂, p, 1, twoLayerQuadHeads2 n p, twoLayerQuadFFN2 n p, rfl, rfl⟩
  refine ⟨ReluDecoder.cons B₂ (ReluDecoder.cons B₁ ReluDecoder.nil),
    ⟨rfl, rfl, trivial⟩, fun X ↦ ?_⟩
  have hcomm := eval_twoLayerQuad_common n p true X
  dsimp only [↓reduceIte] at hcomm
  exact hcomm

/-- Block-diagonal matrix placing `v_2^[t](X)` in each column `j`. -/
noncomputable def iterQuadVeroneseMat (n p t : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (iterQuadVeroneseDim (n * p) t * p)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let rc := finProdFinEquiv.symm idx
    if rc.2 = j then
      iterQuadVeronese (n * p) t
        (fun r ↦ let ij := finProdFinEquiv.symm r; X ij.1 ij.2) rc.1
    else 0

lemma iterQuadVeroneseMat_def (n p t : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    iterQuadVeroneseMat n p t X =
      Matrix.of fun idx j ↦
        let rc := finProdFinEquiv.symm idx
        if rc.2 = j then
          iterQuadVeronese (n * p) t
            (fun r ↦ let ij := finProdFinEquiv.symm r; X ij.1 ij.2) rc.1
        else 0 :=
  rfl

/-- Causally-masked block-diagonal matrix placing `v_2^[t](X_{·, ≤ j})` in each column `j`. -/
noncomputable def causalIterQuadVeroneseMat (n p t : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (iterQuadVeroneseDim (n * p) t * p)) (Fin p) ℝ :=
  Matrix.of fun idx j ↦
    let rc := finProdFinEquiv.symm idx
    if rc.2 = j then
      iterQuadVeronese (n * p) t
        (fun r ↦ let ij := finProdFinEquiv.symm r; if ij.2 ≤ j then X ij.1 ij.2 else 0) rc.1
    else 0

lemma causalIterQuadVeroneseMat_def (n p t : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    causalIterQuadVeroneseMat n p t X =
      Matrix.of fun idx j ↦
        let rc := finProdFinEquiv.symm idx
        if rc.2 = j then
          iterQuadVeronese (n * p) t
            (fun r ↦ let ij := finProdFinEquiv.symm r; if ij.2 ≤ j then X ij.1 ij.2 else 0) rc.1
        else 0 :=
  rfl

private def liftColMonomialExp (d p : ℕ) (j : Fin p)
    (γ : MonomialExp (Fin d) 2) : MonomialExp (Fin (d * p)) 2 :=
  ⟨fun idx ↦
      let uc := finProdFinEquiv.symm idx
      if uc.2 = j then γ.1 uc.1 else 0, by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun uc : Fin d × Fin p ↦ (if uc.2 = j then γ.1 uc.1 else (0 : Fin 3)).val)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ u : Fin d,
        (∑ c : Fin p, (if c = j then γ.1 u else (0 : Fin 3)).val) = (γ.1 u).val := by
      intro u
      rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum]
    exact γ.2⟩

private lemma veroneseMat_liftColMonomialExp {d p : ℕ} (j : Fin p)
    (γ : MonomialExp (Fin d) 2) (y : Fin d → ℝ) :
    let Y : Matrix (Fin d) (Fin p) ℝ :=
      Matrix.of fun u c ↦ if c = j then y u else 0
    veroneseMat d p 2 Y (liftColMonomialExp d p j γ) = veronese d 2 y γ := by
  intro Y
  dsimp only [liftColMonomialExp]
  rw [veroneseMat_def, veronese_def, veroneseOn_def]
  dsimp only
  rw [Fintype.prod_equiv finProdFinEquiv.symm _
    (fun uc : Fin d × Fin p ↦
      (Y uc.1 uc.2) ^ (if uc.2 = j then γ.1 uc.1 else (0 : Fin 3)).val)
    (fun idx ↦ by simp)]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Finset.prod_eq_single j]
  · simp [Y]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma veroneseMat_liftColMonomialExp_any {d p : ℕ} (j : Fin p)
    (γ : MonomialExp (Fin d) 2) (Z : Matrix (Fin d) (Fin p) ℝ) :
    veroneseMat d p 2 Z (liftColMonomialExp d p j γ) = veronese d 2 (fun u ↦ Z u j) γ := by
  have heq : veroneseMat d p 2 Z (liftColMonomialExp d p j γ) =
      veroneseMat d p 2 (Matrix.of fun u c ↦ if c = j then Z u j else 0)
        (liftColMonomialExp d p j γ) := by
    dsimp only [liftColMonomialExp]
    rw [veroneseMat_def, veroneseMat_def, veronese_def, veronese_def,
      veroneseOn_def, veroneseOn_def]
    dsimp only
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    simp only [finProdFinEquiv_symm_apply, Matrix.of_apply]
    by_cases hc : idx.modNat = j
    · simp [hc]
    · simp [hc]
  rw [heq]
  exact veroneseMat_liftColMonomialExp j γ (fun u ↦ Z u j)

private lemma cast_relEncoder_hasOneLayerFFNs {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (E : ReluEncoder t₁ p d_in d_out) (hE : E.HasOneLayerFFNs) :
    (h ▸ E).HasOneLayerFFNs := by
  subst h; exact hE

private lemma cast_relDecoder_hasOneLayerFFNs {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (D : ReluDecoder t₁ p d_in d_out) (hD : D.HasOneLayerFFNs) :
    (h ▸ D).HasOneLayerFFNs := by
  subst h; exact hD

private lemma matRealizeANN_oneLayerLinearNN_mul {a b c p : ℕ}
    (M₁ : Matrix (Fin a) (Fin b) ℝ) (M₂ : Matrix (Fin b) (Fin c) ℝ)
    (A : Matrix (Fin c) (Fin p) ℝ) :
    (Matrix.of fun i j ↦ matRealizeANN (oneLayerLinearNN (M₁ * M₂) 0) A i j) =
      M₁ * (Matrix.of (fun k j ↦ matRealizeANN (oneLayerLinearNN M₂ 0) A k j) :
        Matrix (Fin b) (Fin p) ℝ) := by
  ext (i : Fin a) (j : Fin p)
  refine (realizeAt_oneLayerLinearNN (M₁ * M₂) 0 (fun colIdx ↦ A colIdx j) i).trans ?_
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hinner : ∀ k : Fin b,
      matRealizeANN (oneLayerLinearNN M₂ 0) A k j =
      ∑ colIdx : Fin c, M₂ k colIdx * A colIdx j := fun k ↦ by
    refine (realizeAt_oneLayerLinearNN M₂ 0 (fun colIdx ↦ A colIdx j) k).trans ?_
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, hinner]
  have hassoc : ∀ colIdx : Fin c,
      (∑ k : Fin b, M₁ i k * M₂ k colIdx) * A colIdx j =
      ∑ k : Fin b, M₁ i k * (M₂ k colIdx * A colIdx j) := by
    intro colIdx; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hassoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]

/-- Iterated quadratic Veronese encoder: for every `t ≥ 1`, there is a
`(2 * t)`-layer ReLU encoder with one-hidden-layer feed-forward networks realizing
`iterQuadVeroneseMat n p t`. -/
theorem iterQuadVeronese_is_encoder (n p : ℕ) :
    ∀ t : ℕ, 1 ≤ t →
      ∃ E : ReluEncoder (2 * t) p n (iterQuadVeroneseDim (n * p) t * p),
        E.HasOneLayerFFNs ∧
        ∀ X : Matrix (Fin n) (Fin p) ℝ, E.eval X = iterQuadVeroneseMat n p t X
  | 0, ht => by omega
  | 1, _ => by
    rcases quadVeronese_is_twoLayerEncoder n p with ⟨E, hE1, hEeval⟩
    refine ⟨E, hE1, fun X ↦ ?_⟩
    ext idx j
    exact (congrFun (congrFun (hEeval X) idx) j).trans rfl
  | t + 2, _ => by
    rcases iterQuadVeronese_is_encoder n p (t + 1) (by omega) with ⟨E_prev, hE_prev1, hE_preveval⟩
    let d := iterQuadVeroneseDim (n * p) (t + 1)
    let ePrev := Fintype.equivFin (MonomialExp (Fin d) 2)
    let eStep := Fintype.equivFin (MonomialExp (Fin ((d * p) * p)) 2)
    let lift2 (j : Fin p) (γ : MonomialExp (Fin d) 2) : MonomialExp (Fin ((d * p) * p)) 2 :=
      liftColMonomialExp (d * p) p j (liftColMonomialExp d p j γ)
    let M_proj : Matrix (Fin (iterQuadVeroneseDim (n * p) (t + 2) * p))
        (Fin (quadVeroneseOutDim (d * p) p)) ℝ :=
      Matrix.of fun outIdx inIdx ↦
        let outRC := finProdFinEquiv.symm outIdx
        let inRC := finProdFinEquiv.symm inIdx
        if outRC.2 = inRC.2 ∧
            inRC.1 = eStep (lift2 outRC.2 (ePrev.symm outRC.1)) then
          1
        else 0
    let h₁ := ((d * p) * p) * p + p
    let h₂ := (2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p
    let B₁' : ReluEncoderBlock p (d * p) (2 * (h₁ * 1)) :=
      ⟨h₁, p, 1, twoLayerQuadHeads1 (d * p) p, twoLayerQuadFFN1 (d * p) p, rfl, rfl⟩
    let B₂' : ReluEncoderBlock p (2 * (h₁ * 1)) (iterQuadVeroneseDim (n * p) (t + 2) * p) :=
      ⟨h₂, p, 1, twoLayerQuadHeads2 (d * p) p,
        oneLayerLinearNN (M_proj * twoLayerQuadM₂ (d * p) p) 0, rfl, rfl⟩
    have hstep'_eval : ∀ Y : Matrix (Fin (d * p)) (Fin p) ℝ,
        B₂'.eval (B₁'.eval Y) = M_proj * quadVeroneseMat (d * p) p Y := by
      intro Y
      have hcomm := eval_twoLayerQuad_common (d * p) p false Y
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hcomm
      have h1 := matRealizeANN_oneLayerLinearNN_mul M_proj (twoLayerQuadM₂ (d * p) p)
        ((twoLayerQuadHeads2 (d * p) p).evalRelu
          (Matrix.of fun r c ↦ matRealizeANN (twoLayerQuadFFN1 (d * p) p)
            ((twoLayerQuadHeads1 (d * p) p).evalRelu Y) r c))
      exact h1.trans (congrArg (M_proj * ·) hcomm)
    have hmul_eq : (2 * (t + 1) + 1) + 1 = 2 * (t + 2) := by ring
    refine ⟨hmul_eq ▸ ReluEncoder.cons B₂' (ReluEncoder.cons B₁' E_prev),
      cast_relEncoder_hasOneLayerFFNs hmul_eq _ ⟨rfl, rfl, hE_prev1⟩, fun X ↦ ?_⟩
    have heval_cast : (hmul_eq ▸ ReluEncoder.cons B₂' (ReluEncoder.cons B₁' E_prev)).eval X =
        B₂'.eval (B₁'.eval (E_prev.eval X)) := by
      cases hmul_eq; rfl
    rw [heval_cast, hE_preveval X, hstep'_eval]
    ext outIdx j
    let outRC := finProdFinEquiv.symm outIdx
    simp only [M_proj, Matrix.mul_apply, Matrix.of_apply, iterQuadVeroneseMat,
      quadVeroneseMat]
    let targetIn : Fin (quadVeroneseOutDim (d * p) p) :=
      finProdFinEquiv (eStep (lift2 outRC.2 (ePrev.symm outRC.1)), outRC.2)
    rw [Finset.sum_eq_single targetIn]
    · simp only [targetIn, eStep, Equiv.symm_apply_apply, true_and, ↓reduceIte, one_mul, outRC]
      by_cases hj : (finProdFinEquiv.symm outIdx).2 = j
      · subst hj
        simp only [↓reduceIte, d, ePrev, lift2]
        rw [veroneseMat_liftColMonomialExp_any]
        simp only [Matrix.of_apply]
        have hcol_eq : (fun r : Fin (d * p) ↦
            if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm outIdx).2 then
              iterQuadVeronese (n * p) (t + 1)
                (fun s ↦ X (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2)
                (finProdFinEquiv.symm r).1
            else 0) =
            fun r : Fin (d * p) ↦
              (Matrix.of fun (u : Fin d) (c : Fin p) ↦
                if c = (finProdFinEquiv.symm outIdx).2 then
                  iterQuadVeronese (n * p) (t + 1)
                    (fun s ↦ X (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2) u
                else 0) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by
          funext r; simp
        rw [hcol_eq]
        exact veroneseMat_liftColMonomialExp _ _ _
      · simp only [hj, ↓reduceIte]
    · intro inIdx _ hne
      have hcond : ¬ ((finProdFinEquiv.symm outIdx).2 = (finProdFinEquiv.symm inIdx).2 ∧
          (finProdFinEquiv.symm inIdx).1 =
            eStep (lift2 (finProdFinEquiv.symm outIdx).2
              (ePrev.symm (finProdFinEquiv.symm outIdx).1))) := by
        rintro ⟨h1, h2⟩
        apply hne
        apply finProdFinEquiv.symm.injective
        simp only [targetIn, Equiv.symm_apply_apply]
        exact Prod.ext h2 h1.symm
      simp only [hcond, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Iterated causal quadratic Veronese decoder: for every `t ≥ 1`, there is a
`(2 * t)`-layer ReLU decoder with one-hidden-layer feed-forward networks realizing
`causalIterQuadVeroneseMat n p t`. -/
theorem iterQuadVeronese_is_decoder (n p : ℕ) :
    ∀ t : ℕ, 1 ≤ t →
      ∃ D : ReluDecoder (2 * t) p n (iterQuadVeroneseDim (n * p) t * p),
        D.HasOneLayerFFNs ∧
        ∀ X : Matrix (Fin n) (Fin p) ℝ, D.eval X = causalIterQuadVeroneseMat n p t X
  | 0, ht => by omega
  | 1, _ => by
    rcases quadVeronese_is_twoLayerDecoder n p with ⟨D, hD1, hDeval⟩
    refine ⟨D, hD1, fun X ↦ ?_⟩
    ext idx j
    exact congrFun (congrFun (hDeval X) idx) j
  | t + 2, _ => by
    rcases iterQuadVeronese_is_decoder n p (t + 1) (by omega) with ⟨D_prev, hD_prev1, hD_preveval⟩
    let d := iterQuadVeroneseDim (n * p) (t + 1)
    let ePrev := Fintype.equivFin (MonomialExp (Fin d) 2)
    let eStep := Fintype.equivFin (MonomialExp (Fin ((d * p) * p)) 2)
    let lift2 (j : Fin p) (γ : MonomialExp (Fin d) 2) : MonomialExp (Fin ((d * p) * p)) 2 :=
      liftColMonomialExp (d * p) p j (liftColMonomialExp d p j γ)
    let M_proj : Matrix (Fin (iterQuadVeroneseDim (n * p) (t + 2) * p))
        (Fin (quadVeroneseOutDim (d * p) p)) ℝ :=
      Matrix.of fun outIdx inIdx ↦
        let outRC := finProdFinEquiv.symm outIdx
        let inRC := finProdFinEquiv.symm inIdx
        if outRC.2 = inRC.2 ∧
            inRC.1 = eStep (lift2 outRC.2 (ePrev.symm outRC.1)) then
          1
        else 0
    let h₁ := ((d * p) * p) * p + p
    let h₂ := (2 * (h₁ * 1)) * (2 * (h₁ * 1)) * p
    let B₁' : ReluDecoderBlock p (d * p) (2 * (h₁ * 1)) :=
      ⟨h₁, p, 1, twoLayerQuadHeads1 (d * p) p, twoLayerQuadFFN1 (d * p) p, rfl, rfl⟩
    let B₂' : ReluDecoderBlock p (2 * (h₁ * 1)) (iterQuadVeroneseDim (n * p) (t + 2) * p) :=
      ⟨h₂, p, 1, twoLayerQuadHeads2 (d * p) p,
        oneLayerLinearNN (M_proj * twoLayerQuadM₂ (d * p) p) 0, rfl, rfl⟩
    have hstep'_eval : ∀ Y : Matrix (Fin (d * p)) (Fin p) ℝ,
        B₂'.eval (B₁'.eval Y) = M_proj * causalQuadVeroneseMat (d * p) p Y := by
      intro Y
      have hcomm := eval_twoLayerQuad_common (d * p) p true Y
      dsimp only [↓reduceIte] at hcomm
      have h1 := matRealizeANN_oneLayerLinearNN_mul M_proj (twoLayerQuadM₂ (d * p) p)
        ((twoLayerQuadHeads2 (d * p) p).evalMaskedRelu
          (Matrix.of fun r c ↦ matRealizeANN (twoLayerQuadFFN1 (d * p) p)
            ((twoLayerQuadHeads1 (d * p) p).evalMaskedRelu Y) r c))
      exact h1.trans (congrArg (M_proj * ·) hcomm)
    have hmul_eq : (2 * (t + 1) + 1) + 1 = 2 * (t + 2) := by ring
    refine ⟨hmul_eq ▸ ReluDecoder.cons B₂' (ReluDecoder.cons B₁' D_prev),
      cast_relDecoder_hasOneLayerFFNs hmul_eq _ ⟨rfl, rfl, hD_prev1⟩, fun X ↦ ?_⟩
    have heval_cast : (hmul_eq ▸ ReluDecoder.cons B₂' (ReluDecoder.cons B₁' D_prev)).eval X =
        B₂'.eval (B₁'.eval (D_prev.eval X)) := by
      cases hmul_eq; rfl
    rw [heval_cast, hD_preveval X, hstep'_eval]
    ext outIdx j
    let outRC := finProdFinEquiv.symm outIdx
    simp only [M_proj, Matrix.mul_apply, Matrix.of_apply, causalIterQuadVeroneseMat,
      causalQuadVeroneseMat]
    let targetIn : Fin (quadVeroneseOutDim (d * p) p) :=
      finProdFinEquiv (eStep (lift2 outRC.2 (ePrev.symm outRC.1)), outRC.2)
    rw [Finset.sum_eq_single targetIn]
    · simp only [targetIn, eStep, Equiv.symm_apply_apply, true_and, ↓reduceIte, one_mul, outRC]
      by_cases hj : (finProdFinEquiv.symm outIdx).2 = j
      · subst hj
        simp only [↓reduceIte, d, ePrev, lift2]
        rw [veroneseMat_liftColMonomialExp_any]
        simp only [Matrix.of_apply, le_refl, ↓reduceIte]
        have hcol_eq : (fun r : Fin (d * p) ↦
            if (finProdFinEquiv.symm r).2 = (finProdFinEquiv.symm outIdx).2 then
              iterQuadVeronese (n * p) (t + 1)
                (fun s ↦
                  if (finProdFinEquiv.symm s).2 ≤ (finProdFinEquiv.symm outIdx).2 then
                    X (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
                  else 0)
                (finProdFinEquiv.symm r).1
            else 0) =
            fun r : Fin (d * p) ↦
              (Matrix.of fun (u : Fin d) (c : Fin p) ↦
                if c = (finProdFinEquiv.symm outIdx).2 then
                  iterQuadVeronese (n * p) (t + 1)
                    (fun s ↦
                      if (finProdFinEquiv.symm s).2 ≤ (finProdFinEquiv.symm outIdx).2 then
                        X (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
                      else 0) u
                else 0) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := by
          funext r; simp
        rw [hcol_eq]
        exact veroneseMat_liftColMonomialExp _ _ _
      · simp only [hj, ↓reduceIte]
    · intro inIdx _ hne
      have hcond : ¬ ((finProdFinEquiv.symm outIdx).2 = (finProdFinEquiv.symm inIdx).2 ∧
          (finProdFinEquiv.symm inIdx).1 =
            eStep (lift2 (finProdFinEquiv.symm outIdx).2
              (ePrev.symm (finProdFinEquiv.symm outIdx).1))) := by
        rintro ⟨h1, h2⟩
        apply hne
        apply finProdFinEquiv.symm.injective
        simp only [targetIn, Equiv.symm_apply_apply]
        exact Prod.ext h2 h1.symm
      simp only [hcond, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

end QuadraticVeroneseEncoder

end Papers.arxiv_2408_09624
