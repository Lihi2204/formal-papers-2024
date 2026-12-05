module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.Puzzle
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import Mathlib.Tactic

/-!
# Monomial Matrix Full-Rank Lemma and Section VI Interference Alignment Subspaces

This module formalizes Section VI of `arXiv:2402.02189v1`, including:

1. **Lemma 1 (`\label{lma:lemma1}`, Cadambe–Jafar Monomial Matrix Full-Rank Lemma)**:
   - `monomialEntry`, `monomialMatrix` (`\label{eq:lemma1_A}`, line 616), and
     `tallMonomialMatrix`.
   - `measure_sum_monomialEntry_eq_zero`: any nontrivial linear combination of monomials with
     pairwise distinct exponent vectors vanishes on a set of product measure zero under
     independent atomless probability measures on $\mathbb{C}^L$.
   - `lemma1_monomialMatrix_det_ne_zero_ae`: an $M \times M$ monomial matrix whose row exponents
     are column-wise distinct has non-zero determinant (and injective `mulVec`) almost surely.
   - `tallMonomialMatrix_mulVec_injective_ae`: a $T \times C$ monomial matrix with $C \le T$ and
     pairwise distinct column exponents has full column rank (`Function.Injective mulVec`) almost
     surely.
2. **Section VI Interference Alignment Subspaces and Property 1**:
   - `conflictLinks` ($\mathcal{H}_g$, `\label{eq:set_H}`, line 544) and Property 1
     (`property1_notMem_conflictLinks`, `\label{pro:signal_subspace_index}`).
   - The precoding matrices $\mathbf{U}_g$ (`matrixU`, `\label{eq:U_i}`, line 537) and
     alignment target matrices $\mathbf{W}_g$ (`matrixW`, `\label{eq:W_i}`, line 555),
     together with the column-space inclusion
     $\mathrm{span}(\mathbf{H}_{p, q} \mathbf{U}_g) \subseteq \mathrm{span}(\mathbf{W}_g)$
     for every $(p, q) \in \mathcal{H}_g$ (`colSpan_diagH_mul_matrixU_le_colSpan_matrixW`).
   - The signal subspace matrix $\mathbf{D}_p$ (`matrixD`), interference subspace matrix
     $\mathbf{I}_p$ (`matrixI`), and combined signal-and-interference matrix
     $\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$ (`lambdaMatrix`,
     `\label{eq:signal_interference2}`, line 566).
   - The 3-case column-exponent distinctness theorem (`lambdaColumnExponent_injective`, lines
     609–613) and almost-sure full column rank of $\boldsymbol{\Lambda}_p$
     (`lambdaMatrix_mulVec_injective_ae`).

## Main declarations

- `Papers.«arxiv-2402.02189».monomialEntry`, `Papers.«arxiv-2402.02189».monomialMatrix`,
  `Papers.«arxiv-2402.02189».tallMonomialMatrix`
- `Papers.«arxiv-2402.02189».measure_sum_monomialEntry_eq_zero`,
  `Papers.«arxiv-2402.02189».lemma1_monomialMatrix_det_eq_zero_measure_zero`,
  `Papers.«arxiv-2402.02189».lemma1_monomialMatrix_det_ne_zero_ae`,
  `Papers.«arxiv-2402.02189».tallMonomialMatrix_mulVec_injective_ae`
- `Papers.«arxiv-2402.02189».conflictLinks`,
  `Papers.«arxiv-2402.02189».property1_notMem_conflictLinks`
- `Papers.«arxiv-2402.02189».diagH`, `Papers.«arxiv-2402.02189».matrixU`,
  `Papers.«arxiv-2402.02189».matrixW`, `Papers.«arxiv-2402.02189».diagH_mul_matrixU_apply`,
  `Papers.«arxiv-2402.02189».colSpan_diagH_mul_matrixU_le_colSpan_matrixW`
- `Papers.«arxiv-2402.02189».matrixD`, `Papers.«arxiv-2402.02189».matrixI`,
  `Papers.«arxiv-2402.02189».lambdaMatrix`,
  `Papers.«arxiv-2402.02189».lambdaColumnExponent_injective`,
  `Papers.«arxiv-2402.02189».lambdaMatrix_mulVec_injective_ae`

## Source correspondence

In `conference_isit_sudoku_verlong.tex` (`arXiv:2402.02189v1`):
- Section VI, `\label{eq:U_i}` (lines 537–541): `uColumnExponent`, `matrixU`
- Section VI, `\label{eq:set_H}` (lines 544–547): `conflictLinks`
- Section VI, `\label{eq:W_i}` (lines 555–562): `wColumnExponent`, `matrixW`,
  `diagH_mul_matrixU_apply`, `colSpan_diagH_mul_matrixU_le_colSpan_matrixW`
- Section VI, `\label{eq:signal_interference2}` (lines 566–576): `matrixD`, `matrixI`,
  `lambdaMatrix`, `card_lambdaColIndex`
- Section VI, Property 1, `\label{pro:signal_subspace_index}` (lines 588–593):
  `property1_notMem_conflictLinks`
- Section VI, 3-case exponent analysis and full column rank (lines 606–614):
  `lambdaColumnExponent_injective`, `lambdaMatrix_mulVec_injective_ae`
- Section VI, Lemma 1, `\label{lma:lemma1}`, `\label{eq:lemma1_A}` (lines 615–629):
  `monomialMatrix`, `lemma1_monomialMatrix_det_eq_zero_measure_zero`,
  `lemma1_monomialMatrix_det_ne_zero_ae`, `tallMonomialMatrix_mulVec_injective_ae`
-/

@[expose] public section

namespace Papers.arxiv_2402_02189

open MeasureTheory
open scoped BigOperators

/-! ### 1. Lemma 1: Cadambe–Jafar Monomial Matrix Full-Rank Lemma (`\label{lma:lemma1}`) -/

section MonomialMatrix

/-- A single multivariate monomial $\prod_{\ell \in [L]} x_\ell^{\alpha_\ell}$ over $\mathbb{C}$
appearing in `\label{eq:lemma1_A}` (line 616). -/
def monomialEntry {L : ℕ} (x : Fin L → ℂ) (α : Fin L → ℕ) : ℂ :=
  ∏ ℓ : Fin L, (x ℓ) ^ (α ℓ)

/-- Definitional unfolding of `monomialEntry`. -/
lemma monomialEntry_def {L : ℕ} (x : Fin L → ℂ) (α : Fin L → ℕ) :
    monomialEntry x α = ∏ ℓ : Fin L, (x ℓ) ^ (α ℓ) := rfl

/-- At dimension `L = 0`, every monomial entry equals `1`. -/
@[simp]
theorem monomialEntry_zero (x : Fin 0 → ℂ) (α : Fin 0 → ℕ) :
    monomialEntry x α = 1 := by
  simp [monomialEntry_def]

/-- Head-tail decomposition of `monomialEntry` on `Fin (L + 1)`. -/
theorem monomialEntry_succ {L : ℕ} (x : Fin (L + 1) → ℂ) (α : Fin (L + 1) → ℕ) :
    monomialEntry x α =
      (x 0) ^ (α 0) * monomialEntry (fun ℓ : Fin L ↦ x ℓ.succ) (fun ℓ : Fin L ↦ α ℓ.succ) := by
  rw [monomialEntry_def, Fin.prod_univ_succ, monomialEntry_def]

/-- **Section VI (`\label{eq:lemma1_A}`, line 616)**: The $M \times M$ monomial matrix $\mathbf{A}$
with $(i, j)$-entry $a_{i, j} = \prod_{\ell=1}^L (X_i^{[\ell]})^{\alpha_{i, j}^{[\ell]}}$. -/
def monomialMatrix {M L : ℕ} (X : Fin M → Fin L → ℂ) (α : Fin M → Fin M → Fin L → ℕ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ monomialEntry (X i) (α i j)

/-- Entry evaluation of `monomialMatrix`. -/
@[simp, grind =]
theorem monomialMatrix_apply {M L : ℕ} (X : Fin M → Fin L → ℂ)
    (α : Fin M → Fin M → Fin L → ℕ) (i j : Fin M) :
    monomialMatrix X α i j = monomialEntry (X i) (α i j) := rfl

/-- A rectangular $T \times C$ monomial matrix whose $t$-th row uses random vector
$X_t \in \mathbb{C}^L$ and whose $j$-th column has exponent vector $\alpha_j \in \mathbb{N}^L$
(line 606). -/
def tallMonomialMatrix {T C L : ℕ} (X : Fin T → Fin L → ℂ) (α : Fin C → Fin L → ℕ) :
    Matrix (Fin T) (Fin C) ℂ :=
  Matrix.of fun t j ↦ monomialEntry (X t) (α j)

/-- Entry evaluation of `tallMonomialMatrix`. -/
@[simp, grind =]
theorem tallMonomialMatrix_apply {T C L : ℕ} (X : Fin T → Fin L → ℂ)
    (α : Fin C → Fin L → ℕ) (t : Fin T) (j : Fin C) :
    tallMonomialMatrix X α t j = monomialEntry (X t) (α j) := rfl

private lemma measurableSet_prod_poly_eq_zero {L : ℕ} {J : Type*} [Fintype J]
    (α : J → Fin (L + 1) → ℕ) (c : J → ℂ) :
    MeasurableSet {p : ℂ × (Fin L → ℂ) |
      ∑ j : J, (c j * monomialEntry p.2 (fun ℓ ↦ α j ℓ.succ)) * p.1 ^ (α j 0) = 0} := by
  have hcont : Continuous (fun p : ℂ × (Fin L → ℂ) ↦
      ∑ j : J, (c j * monomialEntry p.2 (fun ℓ ↦ α j ℓ.succ)) * p.1 ^ (α j 0)) := by
    unfold monomialEntry; fun_prop
  exact (isClosed_eq hcont continuous_const).measurableSet

/-- **Single-row distinct monomial linear independence a.e.**: For any finite index type `J`,
injective exponent map `α : J → Fin L → ℕ`, coefficients `c : J → ℂ` not all zero, and independent
atomless probability measures `μ : Fin L → Measure ℂ`, the zero locus
$\{x \in \mathbb{C}^L : \sum_{j \in J} c_j \prod_{\ell=1}^L x_\ell^{\alpha_{j, \ell}} = 0\}$ has
product measure zero. -/
theorem measure_sum_monomialEntry_eq_zero :
    ∀ {L : ℕ} {J : Type*} [Fintype J] {α : J → Fin L → ℕ} (_hα : Function.Injective α)
      {c : J → ℂ} (_hc : ∃ j₀ : J, c j₀ ≠ 0) (μ : Fin L → Measure ℂ)
      [∀ ℓ, IsProbabilityMeasure (μ ℓ)] [∀ ℓ, NullSingletonClass (μ ℓ)],
      (Measure.pi μ) {x : Fin L → ℂ | ∑ j : J, c j * monomialEntry x (α j) = 0} = 0
  | 0, J, _, α, hα, c, ⟨j₀, hj₀⟩, μ, _, _ => by
      have hEmpty : {x : Fin 0 → ℂ | ∑ j : J, c j * monomialEntry x (α j) = 0} = ∅ := by
        ext x
        simp only [Set.mem_ofPred, monomialEntry_zero, mul_one, Set.mem_empty_iff_false, iff_false]
        have hsub : ∀ j : J, j = j₀ := fun j ↦ hα (Subsingleton.elim (α j) (α j₀))
        rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (hsub j) hj)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)]
        exact hj₀
      rw [hEmpty, measure_empty]
  | L + 1, J, _, α, hα, c, ⟨j₀, hj₀⟩, μ, _, _ => by
      classical
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) ↦ ℂ) 0
      let ν : Measure (Fin L → ℂ) := Measure.pi fun ℓ : Fin L ↦ μ ℓ.succ
      let S : Set (ℂ × (Fin L → ℂ)) :=
        {p | ∑ j : J, (c j * monomialEntry p.2 (fun ℓ ↦ α j ℓ.succ)) * p.1 ^ (α j 0) = 0}
      have hpre :
          {x : Fin (L + 1) → ℂ | ∑ j : J, c j * monomialEntry x (α j) = 0} = e ⁻¹' S := by
        ext x
        simp only [Set.mem_ofPred, Set.mem_preimage, S, monomialEntry_succ]
        refine Eq.congr (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
        change c j * (x 0 ^ α j 0 * monomialEntry (fun ℓ ↦ x ℓ.succ) (fun ℓ ↦ α j ℓ.succ)) =
          c j * monomialEntry (fun ℓ ↦ x ℓ.succ) (fun ℓ ↦ α j ℓ.succ) * x 0 ^ α j 0
        ring
      rw [hpre, (measurePreserving_piFinSuccAbove μ 0).measure_preimage_equiv S]
      change ((μ 0).prod ν) S = 0
      rw [Measure.prod_apply_symm (measurableSet_prod_poly_eq_zero α c)]
      let J₀ := {j : J // α j 0 = α j₀ 0}
      let α' : J₀ → Fin L → ℕ := fun j ℓ ↦ α j.1 ℓ.succ
      have hα' : Function.Injective α' := fun j₁ j₂ h12 ↦ Subtype.ext <| hα <|
        funext fun ℓ ↦ Fin.cases (j₁.2.trans j₂.2.symm) (fun k ↦ congrFun h12 k) ℓ
      have hIH : ν {y : Fin L → ℂ | ∑ j : J₀, c j.1 * monomialEntry y (α' j) = 0} = 0 :=
        measure_sum_monomialEntry_eq_zero hα' ⟨⟨j₀, rfl⟩, hj₀⟩ (fun ℓ : Fin L ↦ μ ℓ.succ)
      have hae : (fun y : Fin L → ℂ ↦ (μ 0) ((fun z : ℂ ↦ (z, y)) ⁻¹' S)) =ᵐ[ν] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun y hy ↦ ?_) hIH
        simp only [Set.mem_ofPred, Pi.zero_apply] at hy ⊢
        by_contra hcoeff
        let P : Polynomial ℂ :=
          ∑ j : J, Polynomial.monomial (α j 0) (c j * monomialEntry y (fun ℓ ↦ α j ℓ.succ))
        have hPcoeff : P.coeff (α j₀ 0) = ∑ j : J₀, c j.1 * monomialEntry y (α' j) := by
          simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype (Finset.univ.filter fun j : J ↦ α j 0 = α j₀ 0)
            (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
            (fun j ↦ c j * monomialEntry y (fun ℓ ↦ α j ℓ.succ))
        have hPne : P ≠ 0 := fun hP0 ↦ hcoeff (by rw [← hPcoeff, hP0, Polynomial.coeff_zero])
        have hsub : ((fun z : ℂ ↦ (z, y)) ⁻¹' S) ⊆ (P.roots.toFinset : Set ℂ) := by
          intro z hz
          simp only [Set.mem_preimage, S, Set.mem_ofPred] at hz
          have heval : P.eval z = 0 := by
            rw [← Polynomial.coe_evalRingHom]
            simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, hz]
          rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hy (measure_mono_null hsub (Finset.measure_zero P.roots.toFinset (μ 0)))
      rw [lintegral_congr_ae hae]; simp

private lemma measurableSet_prod_monomialMatrix_det_eq_zero {M L : ℕ}
    (α : Fin (M + 1) → Fin (M + 1) → Fin L → ℕ) :
    MeasurableSet {p : (Fin L → ℂ) × (Fin M → Fin L → ℂ) |
      ∑ j : Fin (M + 1),
        ((-1 : ℂ) ^ (j : ℕ) *
          (monomialMatrix p.2 (fun i k : Fin M ↦ α i.succ (j.succAbove k))).det) *
          monomialEntry p.1 (α 0 j) = 0} := by
  have hcont : Continuous (fun p : (Fin L → ℂ) × (Fin M → Fin L → ℂ) ↦
      ∑ j : Fin (M + 1),
        ((-1 : ℂ) ^ (j : ℕ) *
          (monomialMatrix p.2 (fun i k : Fin M ↦ α i.succ (j.succAbove k))).det) *
          monomialEntry p.1 (α 0 j)) := by
    simp only [Matrix.det_apply, monomialMatrix_apply, monomialEntry_def]; fun_prop
  exact (isClosed_eq hcont continuous_const).measurableSet

/-- **Lemma 1 (`\label{lma:lemma1}`, lines 615–629)**: Let $\mathbf{A}$ be an $M \times M$
monomial matrix whose entries $a_{i, j} = \prod_{\ell=1}^L (X_i^{[\ell]})^{\alpha_{i, j}^{[\ell]}}$
have pairwise distinct exponent vectors along each row ($\alpha_{i, j} \neq \alpha_{i, j'}$ for
$j \neq j'$), and let $\{X_i^{[\ell]}\}$ be independent complex random variables with atomless
probability distributions. Then $\det(\mathbf{A}) = 0$ has probability $0$. -/
theorem lemma1_monomialMatrix_det_eq_zero_measure_zero :
    ∀ {M L : ℕ} {α : Fin M → Fin M → Fin L → ℕ}
      (_hα : ∀ i : Fin M, Function.Injective (α i))
      (μ : Fin M → Fin L → Measure ℂ)
      [∀ i ℓ, IsProbabilityMeasure (μ i ℓ)] [∀ i ℓ, NullSingletonClass (μ i ℓ)],
      (Measure.pi fun i : Fin M ↦ Measure.pi (μ i))
        {X : Fin M → Fin L → ℂ | (monomialMatrix X α).det = 0} = 0
  | 0, L, α, _, μ, _, _ => by
      have hEmpty : {X : Fin 0 → Fin L → ℂ | (monomialMatrix X α).det = 0} = ∅ := by ext X; simp
      rw [hEmpty, measure_empty]
  | M + 1, L, α, hα, μ, _, _ => by
      let rowMeas : Fin (M + 1) → Measure (Fin L → ℂ) := fun i ↦ Measure.pi (μ i)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Fin L → ℂ) 0
      let ν : Measure (Fin M → Fin L → ℂ) := Measure.pi fun i : Fin M ↦ rowMeas i.succ
      let αSub (j : Fin (M + 1)) : Fin M → Fin M → Fin L → ℕ :=
        fun i k ↦ α i.succ (j.succAbove k)
      let S : Set ((Fin L → ℂ) × (Fin M → Fin L → ℂ)) :=
        {p | ∑ j : Fin (M + 1),
          ((-1 : ℂ) ^ (j : ℕ) * (monomialMatrix p.2 (αSub j)).det) *
            monomialEntry p.1 (α 0 j) = 0}
      have hpre :
          {X : Fin (M + 1) → Fin L → ℂ | (monomialMatrix X α).det = 0} = e ⁻¹' S := by
        ext X
        simp only [Set.mem_ofPred, Set.mem_preimage, S]
        rw [Matrix.det_succ_row_zero]
        refine Eq.congr (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
        have hsub : (monomialMatrix X α).submatrix Fin.succ j.succAbove =
            monomialMatrix (fun i : Fin M ↦ X i.succ) (αSub j) := rfl
        rw [hsub, monomialMatrix_apply]
        change (-1 : ℂ) ^ (j : ℕ) * monomialEntry (X 0) (α 0 j) *
            (monomialMatrix (fun i : Fin M ↦ X i.succ) (αSub j)).det =
          (-1 : ℂ) ^ (j : ℕ) * (monomialMatrix (fun i : Fin M ↦ X i.succ) (αSub j)).det *
            monomialEntry (X 0) (α 0 j)
        ring
      rw [hpre, (measurePreserving_piFinSuccAbove rowMeas 0).measure_preimage_equiv S]
      change ((rowMeas 0).prod ν) S = 0
      rw [Measure.prod_apply_symm (measurableSet_prod_monomialMatrix_det_eq_zero α)]
      have hα0 : ∀ i : Fin M, Function.Injective (αSub 0 i) :=
        fun i _ _ hk ↦ Fin.succAbove_right_injective (hα i.succ hk)
      have hIH : ν {Y : Fin M → Fin L → ℂ | (monomialMatrix Y (αSub 0)).det = 0} = 0 :=
        lemma1_monomialMatrix_det_eq_zero_measure_zero hα0 (fun i : Fin M ↦ μ i.succ)
      have hae :
          (fun Y : Fin M → Fin L → ℂ ↦ (rowMeas 0) ((fun x₀ : Fin L → ℂ ↦ (x₀, Y)) ⁻¹' S)) =ᵐ[ν]
            0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun Y hY ↦ ?_) hIH
        simp only [Set.mem_ofPred, Pi.zero_apply] at hY ⊢
        by_contra hdet0
        have hc0 : ∃ j₀ : Fin (M + 1), (-1 : ℂ) ^ (j₀ : ℕ) * (monomialMatrix Y (αSub j₀)).det ≠ 0 :=
          ⟨0, by simpa using hdet0⟩
        exact hY (measure_sum_monomialEntry_eq_zero (hα 0) hc0 (μ 0))
      rw [lintegral_congr_ae hae]; simp

/-- **Lemma 1 (`\label{lma:lemma1}`, lines 615–629)**: Under independent atomless probability
measures on $\mathbb{C}^{M \times L}$ and row-wise distinct column exponents, the monomial matrix
$\mathbf{A} = \mathrm{monomialMatrix}\ X\ \alpha$ has non-zero determinant and injective `mulVec`
almost surely. -/
theorem lemma1_monomialMatrix_det_ne_zero_ae {M L : ℕ} {α : Fin M → Fin M → Fin L → ℕ}
    (hα : ∀ i : Fin M, ∀ j j' : Fin M, j ≠ j' → α i j ≠ α i j')
    (μ : Fin M → Fin L → Measure ℂ)
    [∀ i ℓ, IsProbabilityMeasure (μ i ℓ)] [∀ i ℓ, NullSingletonClass (μ i ℓ)] :
    ∀ᵐ X ∂(Measure.pi fun i : Fin M ↦ Measure.pi (μ i)),
      (monomialMatrix X α).det ≠ 0 ∧ Function.Injective (monomialMatrix X α).mulVec := by
  have hα_inj : ∀ i : Fin M, Function.Injective (α i) :=
    fun i _ _ hjj' ↦ Classical.byContradiction fun hne ↦ hα i _ _ hne hjj'
  have hae : ∀ᵐ X ∂(Measure.pi fun i : Fin M ↦ Measure.pi (μ i)), (monomialMatrix X α).det ≠ 0 := by
    simpa [ae_iff] using lemma1_monomialMatrix_det_eq_zero_measure_zero hα_inj μ
  filter_upwards [hae] with X hdet
  exact ⟨hdet, Matrix.mulVec_injective_of_det_ne_zero hdet⟩

private def finCastLEEquivSubtype {C T : ℕ} (hCT : C ≤ T) : Fin C ≃ {t : Fin T // t.1 < C} where
  toFun i := ⟨Fin.castLE hCT i, i.2⟩
  invFun t := ⟨t.1.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma measurePreserving_restrict_castLE {C T : ℕ} (hCT : C ≤ T)
    {Y : Type*} [MeasurableSpace Y] (ν : Fin T → Measure Y) [∀ t, IsProbabilityMeasure (ν t)] :
    MeasurePreserving (fun (X : Fin T → Y) (i : Fin C) ↦ X (Fin.castLE hCT i))
      (Measure.pi ν) (Measure.pi fun i : Fin C ↦ ν (Fin.castLE hCT i)) := by
  let p : Fin T → Prop := fun t ↦ t.1 < C
  have hp1 := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin T ↦ Y) ν p
  have hp2 : MeasurePreserving Prod.fst
      ((Measure.pi fun i : Subtype p ↦ ν i.1).prod
        (Measure.pi fun i : {t : Fin T // ¬p t} ↦ ν i.1))
      (Measure.pi fun i : Subtype p ↦ ν i.1) := measurePreserving_fst
  have hp3 := measurePreserving_piCongrLeft (α := fun _ : Fin C ↦ Y)
    (fun i : Fin C ↦ ν (Fin.castLE hCT i)) (finCastLEEquivSubtype hCT).symm
  exact hp3.comp (hp2.comp hp1)

/-- **Full column rank of a tall monomial matrix (line 606)**: For $C \le T$, injective column
exponents $\alpha : \mathrm{Fin}\ C \to \mathrm{Fin}\ L \to \mathbb{N}$, and independent atomless
probability measures on $\mathbb{C}^{T \times L}$, the $T \times C$ monomial matrix
`tallMonomialMatrix X α` has injective `mulVec` (full column rank) almost surely. -/
theorem tallMonomialMatrix_mulVec_injective_ae {T C L : ℕ} (hCT : C ≤ T)
    {α : Fin C → Fin L → ℕ} (hα : Function.Injective α)
    (μ : Fin T → Fin L → Measure ℂ)
    [∀ t ℓ, IsProbabilityMeasure (μ t ℓ)] [∀ t ℓ, NullSingletonClass (μ t ℓ)] :
    ∀ᵐ X ∂(Measure.pi fun t : Fin T ↦ Measure.pi (μ t)),
      Function.Injective (tallMonomialMatrix X α).mulVec := by
  let rowMeas : Fin T → Measure (Fin L → ℂ) := fun t ↦ Measure.pi (μ t)
  let αSq : Fin C → Fin C → Fin L → ℕ := fun _ j ↦ α j
  have hnullSq := lemma1_monomialMatrix_det_eq_zero_measure_zero (α := αSq) (fun _ ↦ hα)
    (fun i : Fin C ↦ μ (Fin.castLE hCT i))
  have hnullTop : (Measure.pi rowMeas)
      {X : Fin T → Fin L → ℂ |
        (monomialMatrix (fun i : Fin C ↦ X (Fin.castLE hCT i)) αSq).det = 0} = 0 :=
    (measurePreserving_restrict_castLE hCT rowMeas).preimage_null hnullSq
  have haeTop : ∀ᵐ X ∂(Measure.pi rowMeas),
      (monomialMatrix (fun i : Fin C ↦ X (Fin.castLE hCT i)) αSq).det ≠ 0 := by
    simpa [ae_iff] using hnullTop
  filter_upwards [haeTop] with X hdet v₁ v₂ hv
  exact Matrix.mulVec_injective_of_det_ne_zero hdet (funext fun i ↦ congrFun hv (Fin.castLE hCT i))

end MonomialMatrix

/-! ### 2. Section VI Conflict Sets $\mathcal{H}_g$, Property 1, and Signal-Interference Matrices -/

section InterferenceAlignment

variable {K : ℕ}

/-- **Section VI (`\label{eq:set_H}`, line 544)**: The set $\mathcal{H}_g$ of channel links $(p, q)$
at which precoding matrix $\mathbf{U}_g$ arrives as interference:
$$\mathcal{H}_g \triangleq \{(p, q) \in [\mathsf{K}]^2 :
  \mathbf{N}[p, q] = 1 \text{ and } \exists p' \in [\mathsf{K}] \setminus \{p\},\
  \mathbf{G}[p', q] = g\}.$$ -/
def conflictLinks (N G : Matrix (Fin K) (Fin K) ℕ) (g : ℕ) : Finset (Fin K × Fin K) :=
  Finset.univ.filter fun pq ↦ N pq.1 pq.2 = 1 ∧ ∃ p' : Fin K, p' ≠ pq.1 ∧ G p' pq.2 = g

/-- Definitional unfolding of `conflictLinks`. -/
lemma conflictLinks_def (N G : Matrix (Fin K) (Fin K) ℕ) (g : ℕ) :
    conflictLinks N G g =
      Finset.univ.filter fun pq ↦ N pq.1 pq.2 = 1 ∧ ∃ p' : Fin K, p' ≠ pq.1 ∧ G p' pq.2 = g := rfl

/-- Membership characterization for `conflictLinks N G g`. -/
@[simp, grind =]
theorem mem_conflictLinks_iff {N G : Matrix (Fin K) (Fin K) ℕ} {g : ℕ} {p q : Fin K} :
    (p, q) ∈ conflictLinks N G g ↔ N p q = 1 ∧ ∃ p' : Fin K, p' ≠ p ∧ G p' q = g := by
  simp [conflictLinks_def]

/-- Every interference link $(p, q)$ at receiver $p$ carrying symbol $g = \mathbf{G}[p', q] > 0$
from a transmitter $q$ with $\mathbf{N}[p, q] = 1$ and $p' \neq p$ belongs to
$\mathrm{conflictLinks}\ N\ G\ g$ and satisfies $g \in \mathrm{submatrixSymbols}\ N\ G\ p$. -/
theorem mem_conflictLinks_and_submatrixSymbols_of_interference
    {N G : Matrix (Fin K) (Fin K) ℕ} {p p' q : Fin K} (hN : N p q = 1) (hne : p' ≠ p)
    (hpos : 0 < G p' q) :
    (p, q) ∈ conflictLinks N G (G p' q) ∧ G p' q ∈ submatrixSymbols N G p :=
  ⟨mem_conflictLinks_iff.mpr ⟨hN, p', hne, rfl⟩,
    mem_submatrixSymbols_iff.mpr ⟨hpos, p', hne, q, hN, rfl⟩⟩

/-- **Property 1 (`\label{pro:signal_subspace_index}`, lines 588–593)**: For any valid precoding
index matrix $\mathbf{G} \in \mathcal{G}_{\mathbf{M}}$ and any active desired signal entry
$\mathbf{G}[p, q] > 0$ in the signal subspace $\mathbf{D}_p$, the direct channel link $(p, q)$
never belongs to the interference conflict set $\mathcal{H}_{\mathbf{G}[p, q]}$. -/
theorem property1_notMem_conflictLinks {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {p q : Fin K} (hpos : 0 < G p q) :
    (p, q) ∉ conflictLinks N G (G p q) := by
  rw [mem_conflictLinks_iff]
  rintro ⟨-, p', hne, heq⟩
  exact hne (hG.eq_of_pos_of_eq hpos heq.symm).symm

/-- Strict upper bound `max_entries(G) + 1` on all entries of `G`, used to index the finite set of
precoding symbols $\{0, 1, \dots, g_{\max}\}$. -/
def maxSymbol (G : Matrix (Fin K) (Fin K) ℕ) : ℕ :=
  (Finset.univ : Finset (Fin K × Fin K)).sup (fun pq ↦ G pq.1 pq.2) + 1

/-- Every entry `G p q` is strictly less than `maxSymbol G`. -/
theorem entry_lt_maxSymbol (G : Matrix (Fin K) (Fin K) ℕ) (p q : Fin K) :
    G p q < maxSymbol G :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun pq : Fin K × Fin K ↦ G pq.1 pq.2)
    (Finset.mem_univ (p, q)))

/-- Every symbol `g ∈ submatrixSymbols N G p` is strictly less than `maxSymbol G`. -/
theorem submatrixSymbol_lt_maxSymbol {N G : Matrix (Fin K) (Fin K) ℕ} {p : Fin K}
    {g : ℕ} (hg : g ∈ submatrixSymbols N G p) : g < maxSymbol G := by
  rcases (mem_submatrixSymbols_iff.mp hg).2 with ⟨p', -, q, -, rfl⟩
  exact entry_lt_maxSymbol G p' q

/-- The finite index type of slot-$t$ random variables in Section VI (line 608 and Footnote 1 on
line 548): channel coefficients `.inl (r, q)`, Footnote-1 auxiliary padding entries
`.inr (.inl (g, γ))`, and random precoding seed vector entries `.inr (.inr g)`. -/
abbrev IAVar (K Γ S : ℕ) : Type :=
  (Fin K × Fin K) ⊕ (Fin S × Fin Γ) ⊕ Fin S

/-- The $T \times T$ diagonal channel matrix
$\mathbf{H}_{p, q} = \mathrm{diag}(H_{p, q}(1), \dots, H_{p, q}(\mathsf{T}))$ (line 532) extracted
from the slot-wise random variable realization `X : Fin T → IAVar K Γ S → ℂ`. -/
def diagH {T Γ S : ℕ} (X : Fin T → IAVar K Γ S → ℂ) (p q : Fin K) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.diagonal fun t ↦ X t (.inl (p, q))

/-- Entry evaluation of `diagH`. -/
@[simp]
theorem diagH_apply_same {T Γ S : ℕ} (X : Fin T → IAVar K Γ S → ℂ) (p q : Fin K) (t : Fin T) :
    diagH X p q t t = X t (.inl (p, q)) :=
  Matrix.diagonal_apply_eq _ t

/-- Base monomial exponent vector on `IAVar K Γ (maxSymbol G)` for precoding symbol `g` and
$\Gamma$-tuple of positive powers `α : Fin Γ → ℕ`. -/
def iaBaseExponent {Γ : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (g : Fin (maxSymbol G)) (α : Fin Γ → ℕ) : IAVar K Γ (maxSymbol G) → ℕ
  | .inl pq => if h : pq ∈ conflictLinks N G g.1 then α (ι g.1 ⟨pq, h⟩) else 0
  | .inr (.inl (g', γ)) => if g' = g ∧ ∀ h : conflictLinks N G g.1, ι g.1 h ≠ γ then α γ else 0
  | .inr (.inr g') => if g' = g then 1 else 0

/-- Column exponent vector of column `α : Fin Γ → Fin η` of $\mathbf{U}_g$ (`\label{eq:U_i}`,
line 537), where powers run over $\{1, \dots, \eta\}$. -/
def uColumnExponent {Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (g : Fin (maxSymbol G)) (α : Fin Γ → Fin η) : IAVar K Γ (maxSymbol G) → ℕ :=
  iaBaseExponent N G ι g (fun γ ↦ (α γ).1 + 1)

/-- Column exponent vector of column `β : Fin Γ → Fin (η + 1)` of $\mathbf{W}_g$ (`\label{eq:W_i}`,
line 555), where powers run over $\{1, \dots, \eta + 1\}$. -/
def wColumnExponent {Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (g : Fin (maxSymbol G)) (β : Fin Γ → Fin (η + 1)) : IAVar K Γ (maxSymbol G) → ℕ :=
  iaBaseExponent N G ι g (fun γ ↦ (β γ).1 + 1)

/-- **Section VI (`\label{eq:U_i}`, line 537)**: The $\mathsf{T} \times \eta^\Gamma$ precoding
matrix $\mathbf{U}_g$ whose columns are all power products (with powers in $\{1, \dots, \eta\}$) of
the conflict channel matrices in $\mathcal{H}_g$ (padded to size $\Gamma$ via Footnote 1) applied to
the random vector $\boldsymbol{\Xi}_g$. -/
def matrixU {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G)) :
    Matrix (Fin T) (Fin Γ → Fin η) ℂ :=
  Matrix.of fun t α ↦ ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (uColumnExponent N G ι g α v)

/-- Definitional unfolding of `matrixU`. -/
lemma matrixU_def {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G)) :
    matrixU (η := η) N G ι X g =
      Matrix.of fun t α ↦
        ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (uColumnExponent N G ι g α v) := rfl

/-- Entry evaluation of `matrixU`. -/
@[simp, grind =]
theorem matrixU_apply {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G))
    (t : Fin T) (α : Fin Γ → Fin η) :
    matrixU N G ι X g t α =
      ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (uColumnExponent N G ι g α v) := rfl

/-- **Section VI (`\label{eq:W_i}`, line 555)**: The $\mathsf{T} \times (\eta + 1)^\Gamma$
interference alignment target matrix $\mathbf{W}_g$ whose columns are all power products (with
powers in $\{1, \dots, \eta + 1\}$) of the conflict channel matrices in $\mathcal{H}_g$ applied to
$\boldsymbol{\Xi}_g$. -/
def matrixW {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G)) :
    Matrix (Fin T) (Fin Γ → Fin (η + 1)) ℂ :=
  Matrix.of fun t β ↦ ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (wColumnExponent N G ι g β v)

/-- Definitional unfolding of `matrixW`. -/
lemma matrixW_def {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G)) :
    matrixW (η := η) N G ι X g =
      Matrix.of fun t β ↦
        ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (wColumnExponent N G ι g β v) := rfl

/-- Entry evaluation of `matrixW`. -/
@[simp, grind =]
theorem matrixW_apply {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G))
    (t : Fin T) (β : Fin Γ → Fin (η + 1)) :
    matrixW N G ι X g t β =
      ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (wColumnExponent N G ι g β v) := rfl

/-- Shifting an exponent tuple `α : Fin Γ → Fin η` by $+1$ at slot `ι g h` (for an interference
link $h \in \mathcal{H}_g$) embeds $[\eta]^\Gamma$ into $[\eta + 1]^\Gamma$. -/
def shiftExponent {Γ η : ℕ} {N G : Matrix (Fin K) (Fin K) ℕ}
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) {g : ℕ}
    (h : conflictLinks N G g) (α : Fin Γ → Fin η) : Fin Γ → Fin (η + 1) :=
  fun γ ↦ if γ = ι g h then (α γ).succ else (α γ).castSucc

/-- Multiplying a column of $\mathbf{U}_g$ by an interference channel matrix
$\mathbf{H}_{p, q} \in \mathcal{H}_g$ increases the exponent of $H_{p, q}$ by $1$, yielding the
`shiftExponent`-indexed column of $\mathbf{W}_g$. -/
theorem wColumnExponent_shiftExponent {Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (g : Fin (maxSymbol G))
    {p q : Fin K} (hpq : (p, q) ∈ conflictLinks N G g.1)
    (α : Fin Γ → Fin η) (v : IAVar K Γ (maxSymbol G)) :
    wColumnExponent N G ι g (shiftExponent ι ⟨(p, q), hpq⟩ α) v =
      uColumnExponent N G ι g α v + (if v = .inl (p, q) then 1 else 0) := by
  rcases v with pq | ⟨⟨g', γ⟩ | g'⟩
  · simp only [wColumnExponent, uColumnExponent, iaBaseExponent, shiftExponent, Sum.inl.injEq]
    by_cases h : pq ∈ conflictLinks N G g.1
    · rw [dite_eq_left h, dite_eq_left h]
      by_cases heq : pq = (p, q)
      · subst heq; simp
      · have hne : ι g.1 ⟨pq, h⟩ ≠ ι g.1 ⟨(p, q), hpq⟩ :=
          fun h0 ↦ heq (congrArg Subtype.val ((ι g.1).injective h0))
        rw [ite_eq_right hne, ite_eq_right heq, Fin.val_castSucc, add_zero]
    · have hne : pq ≠ (p, q) := fun heq ↦ h (heq ▸ hpq)
      rw [dite_eq_right h, dite_eq_right h, ite_eq_right hne]
  · simp only [wColumnExponent, uColumnExponent, iaBaseExponent, shiftExponent, reduceCtorEq,
      ite_false, add_zero]
    by_cases h : g' = g ∧ ∀ h0 : conflictLinks N G g.1, ι g.1 h0 ≠ γ
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (h.2 ⟨(p, q), hpq⟩).symm, Fin.val_castSucc]
    · rw [ite_eq_right h, ite_eq_right h]
  · simp [wColumnExponent, uColumnExponent, iaBaseExponent]

private lemma prod_pow_add_ite_eq {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℂ) (f : V → ℕ) (v₀ : V) :
    (∏ v : V, x v ^ (f v + if v = v₀ then 1 else 0)) = x v₀ * ∏ v : V, x v ^ f v := by
  simp only [pow_add, Finset.prod_mul_distrib]
  have h1 : (∏ v : V, x v ^ if v = v₀ then 1 else 0) = x v₀ := by
    rw [Finset.prod_eq_single v₀]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  rw [h1, mul_comm]

/-- **Subspace alignment at interference links (line 562)**: For every conflict channel link
$(p, q) \in \mathcal{H}_g$, multiplying the $\boldsymbol{\alpha}$-th column of $\mathbf{U}_g$ by
$\mathbf{H}_{p, q}$ produces the `shiftExponent`-th column of $\mathbf{W}_g$. -/
theorem diagH_mul_matrixU_apply {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G))
    {p q : Fin K} (hpq : (p, q) ∈ conflictLinks N G g.1)
    (t : Fin T) (α : Fin Γ → Fin η) :
    (diagH X p q * matrixU N G ι X g) t α =
      matrixW N G ι X g t (shiftExponent ι ⟨(p, q), hpq⟩ α) := by
  rw [diagH, Matrix.diagonal_mul, matrixU, matrixW, Matrix.of_apply, Matrix.of_apply]
  simp_rw [wColumnExponent_shiftExponent N G ι g hpq α]
  exact (prod_pow_add_ite_eq (X t) (uColumnExponent N G ι g α) (Sum.inl (p, q))).symm

/-- **Interference alignment inclusion (line 562)**:
For every $(p, q) \in \mathcal{H}_g$, the column span of $\mathbf{H}_{p, q} \mathbf{U}_g$ is
contained in the column span of $\mathbf{W}_g$. -/
theorem colSpan_diagH_mul_matrixU_le_colSpan_matrixW {T Γ η : ℕ}
    (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (g : Fin (maxSymbol G))
    {p q : Fin K} (hpq : (p, q) ∈ conflictLinks N G g.1) :
    Submodule.span ℂ (Set.range (diagH X p q * matrixU (η := η) N G ι X g).transpose) ≤
      Submodule.span ℂ (Set.range (matrixW (η := η) N G ι X g).transpose) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, rfl⟩
  exact ⟨shiftExponent ι ⟨(p, q), hpq⟩ α, funext fun t ↦
    (diagH_mul_matrixU_apply N G ι X g hpq t α).symm⟩

/-- Column index type of the desired signal subspace matrix $\mathbf{D}_p$ (line 571). -/
abbrev SignalColIndex (G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) : Type :=
  {q : Fin K // 0 < G p q} × (Fin Γ → Fin η)

/-- Column index type of the interference subspace matrix $\mathbf{I}_p$ (line 575). -/
abbrev InterferenceColIndex (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) : Type :=
  (submatrixSymbols N G p) × (Fin Γ → Fin (η + 1))

/-- Column index type of the combined signal-and-interference matrix
$\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$ (`\label{eq:signal_interference2}`,
line 566). -/
abbrev LambdaColIndex (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) : Type :=
  SignalColIndex G p Γ η ⊕ InterferenceColIndex N G p Γ η

/-- The number of columns of $\mathbf{D}_p$ equals $\|\mathbf{G}[p, :]\|_0 \cdot \eta^\Gamma$. -/
theorem card_signalColIndex (G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) :
    Fintype.card (SignalColIndex G p Γ η) = rowL0Norm G p * η ^ Γ := by
  rw [Fintype.card_prod, Fintype.card_subtype, ← rowL0Norm_def, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The number of columns of $\mathbf{I}_p$ equals $g^{(p)} \cdot (\eta + 1)^\Gamma$. -/
theorem card_interferenceColIndex (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) :
    Fintype.card (InterferenceColIndex N G p Γ η) = gCount N G p * (η + 1) ^ Γ := by
  rw [Fintype.card_prod, Fintype.card_coe, ← gCount_def, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- The total number of columns of $\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$ equals
$\|\mathbf{G}[p, :]\|_0 \cdot \eta^\Gamma + g^{(p)} \cdot (\eta + 1)^\Gamma$
(lines 514, 566–576). -/
theorem card_lambdaColIndex (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) (Γ η : ℕ) :
    Fintype.card (LambdaColIndex N G p Γ η) =
      rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ := by
  rw [Fintype.card_sum, card_signalColIndex, card_interferenceColIndex]

/-- **Section VI (line 571)**: The desired signal subspace matrix
$\mathbf{D}_p = [\mathbf{H}_{p, q} \mathbf{U}_{\mathbf{G}[p, q]} : \mathbf{G}[p, q] > 0]$ at
receiver $p$. -/
def matrixD {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (p : Fin K) :
    Matrix (Fin T) (SignalColIndex G p Γ η) ℂ :=
  Matrix.of fun t qα ↦
    (diagH X p qα.1.1 * matrixU N G ι X ⟨G p qα.1.1, entry_lt_maxSymbol G p qα.1.1⟩) t qα.2

/-- **Section VI (line 575)**: The interference subspace matrix
$\mathbf{I}_p = [\mathbf{W}_g : g \in \mathrm{submatrixSymbols}\ N\ G\ p]$ at receiver $p$. -/
def matrixI {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (p : Fin K) :
    Matrix (Fin T) (InterferenceColIndex N G p Γ η) ℂ :=
  Matrix.of fun t gβ ↦
    matrixW N G ι X ⟨gβ.1.1, submatrixSymbol_lt_maxSymbol gβ.1.2⟩ t gβ.2

/-- **Section VI (`\label{eq:signal_interference2}`, line 566)**: The combined
signal-and-interference matrix $\boldsymbol{\Lambda}_p \triangleq [\mathbf{D}_p, \mathbf{I}_p]$ at
receiver $p$. -/
def lambdaMatrix {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (p : Fin K) :
    Matrix (Fin T) (LambdaColIndex N G p Γ η) ℂ :=
  Matrix.of fun t c ↦ Sum.elim (matrixD N G ι X p t) (matrixI N G ι X p t) c

/-- Monomial exponent vector of column `c : LambdaColIndex N G p Γ η` of
$\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$. -/
def lambdaColumnExponent {Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (p : Fin K) :
    LambdaColIndex N G p Γ η → IAVar K Γ (maxSymbol G) → ℕ
  | .inl (q, α), v =>
      uColumnExponent N G ι ⟨G p q.1, entry_lt_maxSymbol G p q.1⟩ α v +
        (if v = .inl (p, q.1) then 1 else 0)
  | .inr (g, β), v =>
      wColumnExponent N G ι ⟨g.1, submatrixSymbol_lt_maxSymbol g.2⟩ β v

/-- Every entry of $\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$ is the exact monomial
product $\prod_{v} X_{t, v}^{\mathrm{lambdaColumnExponent}(c, v)}$ (line 608). -/
theorem lambdaMatrix_apply_eq_prod {T Γ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    (X : Fin T → IAVar K Γ (maxSymbol G) → ℂ) (p : Fin K)
    (t : Fin T) (c : LambdaColIndex N G p Γ η) :
    lambdaMatrix N G ι X p t c =
      ∏ v : IAVar K Γ (maxSymbol G), (X t v) ^ (lambdaColumnExponent N G ι p c v) := by
  rcases c with ⟨q, α⟩ | ⟨g, β⟩
  · simp only [lambdaMatrix, Sum.elim_inl, matrixD, Matrix.of_apply, diagH,
      Matrix.diagonal_mul, matrixU, lambdaColumnExponent]
    exact (prod_pow_add_ite_eq (X t)
      (uColumnExponent N G ι ⟨G p q.1, entry_lt_maxSymbol G p q.1⟩ α) (Sum.inl (p, q.1))).symm
  · rfl

private lemma uColumnExponent_direct_zero {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {Γ η : ℕ} (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    {p q q' : Fin K} (hpos : 0 < G p q) (heq : G p q' = G p q) (α : Fin Γ → Fin η) :
    uColumnExponent N G ι ⟨G p q', entry_lt_maxSymbol G p q'⟩ α (.inl (p, q)) = 0 := by
  have hnot : (p, q) ∉ conflictLinks N G (G p q') := heq ▸ property1_notMem_conflictLinks hG hpos
  simp [uColumnExponent, iaBaseExponent, hnot]

private lemma wColumnExponent_direct_zero {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {Γ η : ℕ} (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ)
    {p q : Fin K} (hpos : 0 < G p q) {g : submatrixSymbols N G p} (heq : g.1 = G p q)
    (β : Fin Γ → Fin (η + 1)) :
    wColumnExponent N G ι ⟨g.1, submatrixSymbol_lt_maxSymbol g.2⟩ β (.inl (p, q)) = 0 := by
  have hnot : (p, q) ∉ conflictLinks N G g.1 := heq ▸ property1_notMem_conflictLinks hG hpos
  simp [wColumnExponent, iaBaseExponent, hnot]

/-- **Three-case column-exponent distinctness of $\boldsymbol{\Lambda}_p$
(Section VI, lines 609–613)**: For any valid precoding index matrix
$\mathbf{G} \in \mathcal{G}_{\mathbf{M}}$, any two distinct columns of
$\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$ have distinct monomial exponent vectors. -/
theorem lambdaColumnExponent_injective {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {Γ η : ℕ}
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (p : Fin K) :
    Function.Injective (lambdaColumnExponent N G ι p (η := η)) := by
  intro c₁ c₂ h12
  rcases c₁ with ⟨q₁, α₁⟩ | ⟨g₁, β₁⟩ <;> rcases c₂ with ⟨q₂, α₂⟩ | ⟨g₂, β₂⟩
  · have hXi := congrFun h12 (.inr (.inr ⟨G p q₁.1, entry_lt_maxSymbol G p q₁.1⟩))
    simp only [lambdaColumnExponent, uColumnExponent, iaBaseExponent, ↓reduceIte,
      reduceCtorEq, add_zero, Fin.ext_iff] at hXi
    have hGeq : G p q₁.1 = G p q₂.1 := by by_contra hne; simp [hne] at hXi
    have hHpq := congrFun h12 (.inl (p, q₁.1))
    simp only [lambdaColumnExponent, uColumnExponent_direct_zero hG ι q₁.2 rfl α₁,
      uColumnExponent_direct_zero hG ι q₁.2 hGeq.symm α₂, zero_add, ↓reduceIte,
      Sum.inl.injEq, Prod.mk.injEq, true_and] at hHpq
    have hq : q₁ = q₂ := by ext1; by_contra hne; simp [hne] at hHpq
    subst hq
    refine congrArg Sum.inl (Prod.ext rfl (funext fun γ ↦ Fin.ext ?_)); dsimp only
    by_cases hγ : ∃ h : conflictLinks N G (G p q₁.1), ι (G p q₁.1) h = γ
    · rcases hγ with ⟨⟨pq, hpq⟩, rfl⟩
      have hpq_ne : pq ≠ (p, q₁.1) := fun heq ↦ property1_notMem_conflictLinks hG q₁.2 (heq ▸ hpq)
      have hval := congrFun h12 (.inl pq)
      simp only [lambdaColumnExponent, uColumnExponent, iaBaseExponent, dite_eq_left hpq,
        Sum.inl.injEq, ite_eq_right hpq_ne, add_zero] at hval
      exact Nat.succ.inj hval
    · push Not at hγ
      have hval := congrFun h12 (.inr (.inl (⟨G p q₁.1, entry_lt_maxSymbol G p q₁.1⟩, γ)))
      simp only [lambdaColumnExponent, uColumnExponent, iaBaseExponent, true_and,
        ite_eq_left hγ, reduceCtorEq, ite_false, add_zero] at hval
      exact Nat.succ.inj hval
  · have hXi := congrFun h12 (.inr (.inr ⟨G p q₁.1, entry_lt_maxSymbol G p q₁.1⟩))
    simp only [lambdaColumnExponent, uColumnExponent, wColumnExponent, iaBaseExponent,
      ↓reduceIte, reduceCtorEq, add_zero, Fin.ext_iff] at hXi
    have hGeq : g₂.1 = G p q₁.1 := by by_contra hne; simp [Ne.symm hne] at hXi
    have hHpq := congrFun h12 (.inl (p, q₁.1))
    simp only [lambdaColumnExponent, uColumnExponent_direct_zero hG ι q₁.2 rfl α₁,
      wColumnExponent_direct_zero hG ι q₁.2 hGeq β₂, ↓reduceIte] at hHpq
    exact absurd hHpq one_ne_zero
  · have hXi := congrFun h12 (.inr (.inr ⟨G p q₂.1, entry_lt_maxSymbol G p q₂.1⟩))
    simp only [lambdaColumnExponent, uColumnExponent, wColumnExponent, iaBaseExponent,
      ↓reduceIte, reduceCtorEq, add_zero, Fin.ext_iff] at hXi
    have hGeq : g₁.1 = G p q₂.1 := by by_contra hne; simp [Ne.symm hne] at hXi
    have hHpq := congrFun h12 (.inl (p, q₂.1))
    simp only [lambdaColumnExponent, uColumnExponent_direct_zero hG ι q₂.2 rfl α₂,
      wColumnExponent_direct_zero hG ι q₂.2 hGeq β₁, ↓reduceIte] at hHpq
    exact absurd hHpq zero_ne_one
  · have hXi := congrFun h12 (.inr (.inr ⟨g₁.1, submatrixSymbol_lt_maxSymbol g₁.2⟩))
    simp only [lambdaColumnExponent, wColumnExponent, iaBaseExponent, ↓reduceIte,
       Fin.ext_iff] at hXi
    have hgeq : g₁ = g₂ := by ext1; by_contra hne; simp [hne] at hXi
    subst hgeq
    refine congrArg Sum.inr (Prod.ext rfl (funext fun γ ↦ Fin.ext ?_)); dsimp only
    by_cases hγ : ∃ h : conflictLinks N G g₁.1, ι g₁.1 h = γ
    · rcases hγ with ⟨⟨pq, hpq⟩, rfl⟩
      have hval := congrFun h12 (.inl pq)
      simp only [lambdaColumnExponent, wColumnExponent, iaBaseExponent, dite_eq_left hpq] at hval
      exact Nat.succ.inj hval
    · push Not at hγ
      have hval := congrFun h12 (.inr (.inl (⟨g₁.1, submatrixSymbol_lt_maxSymbol g₁.2⟩, γ)))
      simp only [lambdaColumnExponent, wColumnExponent, iaBaseExponent, true_and,
        ite_eq_left hγ] at hval
      exact Nat.succ.inj hval

/-- **Almost-sure full column rank of $\boldsymbol{\Lambda}_p = [\mathbf{D}_p, \mathbf{I}_p]$
(Section VI, lines 595, 606–614)**: For any valid precoding index matrix
$\mathbf{G} \in \mathcal{G}_{\mathbf{M}}$, block length
$\mathsf{T} \ge \|\mathbf{G}[p, :]\|_0 \cdot \eta^\Gamma + g^{(p)} \cdot (\eta + 1)^\Gamma$
(in particular for line 514), and independent atomless probability distributions on
the channel coefficients and random precoding seed vectors, $\boldsymbol{\Lambda}_p$ has full column
rank (`Function.Injective (lambdaMatrix ...).mulVec`) almost surely. -/
theorem lambdaMatrix_mulVec_injective_ae {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {T Γ η : ℕ}
    (ι : ∀ g : ℕ, conflictLinks N G g ↪ Fin Γ) (p : Fin K)
    (hT : rowL0Norm G p * η ^ Γ + gCount N G p * (η + 1) ^ Γ ≤ T)
    (μ : Fin T → IAVar K Γ (maxSymbol G) → Measure ℂ)
    [∀ t v, IsProbabilityMeasure (μ t v)] [∀ t v, NullSingletonClass (μ t v)] :
    ∀ᵐ X ∂(Measure.pi fun t : Fin T ↦ Measure.pi (μ t)),
      Function.Injective (lambdaMatrix N G ι X p (η := η)).mulVec := by
  let V := IAVar K Γ (maxSymbol G)
  let Col := LambdaColIndex N G p Γ η
  let L := Fintype.card V
  let C := Fintype.card Col
  let eV : Fin L ≃ V := (Fintype.equivFin V).symm
  let eC : Fin C ≃ Col := (Fintype.equivFin Col).symm
  have hCT : C ≤ T := by dsimp [C, Col]; rwa [card_lambdaColIndex]
  let αFin : Fin C → Fin L → ℕ := fun j ℓ ↦ lambdaColumnExponent N G ι p (eC j) (eV ℓ)
  have hαFin : Function.Injective αFin := fun j₁ j₂ h12 ↦ eC.injective <|
    lambdaColumnExponent_injective hG ι p <| funext fun v ↦ by
      simpa [αFin] using congrFun h12 (eV.symm v)
  let μFin : Fin T → Fin L → Measure ℂ := fun t ℓ ↦ μ t (eV ℓ)
  have hmpRow : ∀ t : Fin T,
      MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ ℂ) eV.symm)
        (Measure.pi (μ t)) (Measure.pi (μFin t)) := fun t ↦ by
    have h := measurePreserving_piCongrLeft (α := fun _ : Fin L ↦ ℂ) (μFin t) eV.symm
    have hμ : (fun v : V ↦ μFin t (eV.symm v)) = μ t := by ext v; simp [μFin]
    rwa [hμ] at h
  have hmp : MeasurePreserving
      (fun (X : Fin T → V → ℂ) (t : Fin T) ↦
        MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ ℂ) eV.symm (X t))
      (Measure.pi fun t : Fin T ↦ Measure.pi (μ t))
      (Measure.pi fun t : Fin T ↦ Measure.pi (μFin t)) :=
    measurePreserving_pi _ _ hmpRow
  have hae := hmp.quasiMeasurePreserving.tendsto_ae.eventually
    (tallMonomialMatrix_mulVec_injective_ae hCT hαFin μFin)
  filter_upwards [hae] with X hXinj w₁ w₂ hw
  have hmul : ∀ w : Col → ℂ, (lambdaMatrix N G ι X p).mulVec w =
      (tallMonomialMatrix
        (fun (t : Fin T) ↦ MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ ℂ) eV.symm (X t))
        αFin).mulVec (w ∘ eC) := fun w ↦ funext fun t ↦ by
    simp only [Matrix.mulVec, dotProduct]; rw [← eC.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [lambdaMatrix_apply_eq_prod, tallMonomialMatrix_apply, monomialEntry_def, ← eV.prod_comp]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by
      simp [αFin, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have heq : w₁ ∘ eC = w₂ ∘ eC := hXinj (by rw [← hmul w₁, ← hmul w₂, hw])
  ext c; simpa using congrFun heq (eC.symm c)

end InterferenceAlignment

end Papers.arxiv_2402_02189
