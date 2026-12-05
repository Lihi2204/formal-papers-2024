module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Papers.arxiv_2401_12844.ProgenyClosedForm

import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import Mathlib.Topology.Algebra.Monoid

/-!
# Simplex Carriers, Column Rates, and Principal-Minor Poisson Factorization

Convexity and compactness of the closed and open probability simplices, strict positivity of
column offspring rates for irreducible kernels, and exact $(m - 1) \times (m - 1)$ principal-minor
Poisson factorization of total progeny probabilities (`arXiv:2401.12844v1`, Section 3.4).

## Main declarations

* `Papers.«arxiv-2401.12844».colRate_eq_sum`,
  `Papers.«arxiv-2401.12844».colRate_nat_eq_coagColRate`,
  `Papers.«arxiv-2401.12844».colRate_pos_of_pos`,
  `Papers.«arxiv-2401.12844».coagColRate_pos_of_pos`: explicit coordinate formulas and strict
  positivity of column offspring rates.
* `Papers.«arxiv-2401.12844».convex_probSimplex`,
  `Papers.«arxiv-2401.12844».convex_posProbSimplex`,
  `Papers.«arxiv-2401.12844».isClosed_probSimplex`,
  `Papers.«arxiv-2401.12844».isCompact_probSimplex`: convexity, closedness, and compactness of the
  closed and open probability simplices.
* `Papers.«arxiv-2401.12844».coagStepMatrix`,
  `Papers.«arxiv-2401.12844».coagStepMatrix_smul_pos`,
  `Papers.«arxiv-2401.12844».det_one_sub_coagStepMatrix_submatrix_pos`,
  `Papers.«arxiv-2401.12844».coagProgenyProb_eq_minor_mul_poisson`,
  `Papers.«arxiv-2401.12844».coagProgenyProb_pos_of_pos`: normalized branching step matrix,
  principal-minor determinant positivity, exact minor-Poisson product expansion of
  $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$, and strict positivity on $\mathbb{N}_{>0}^m$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (eq. (2.10), lines 249–251) and Section 3.4
(eqs. (3.28)–(3.39), lines 476–532).
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix Nat Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Simplex Carriers, Column Rates, and Symmetric Specialization -/

section SimplexAndColRates

/-- Coordinate sum formula for the column offspring rate $((A P)^T \boldsymbol{\rho})_l =
\sum_{k=1}^m \rho_k A_{kl} p_l$. -/
theorem colRate_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p ρ : Fin m → ℝ) (l : Fin m) :
    ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l = ∑ k : Fin m, ρ k * A k l * p l := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Identification of the column rate on a natural-number cluster vector with
`coagColRate A p n l`. -/
theorem colRate_nat_eq_coagColRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (n : Fin m → ℕ) (l : Fin m) :
    ((A * Matrix.diagonal p)ᵀ *ᵥ fun k ↦ (n k : ℝ)) l = coagColRate A p n l := by
  rw [colRate_eq_sum, coagColRate_def]

/-- The closed probability simplex `probSimplex m` is convex. -/
theorem convex_probSimplex (m : ℕ) : Convex ℝ (probSimplex m) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [mem_probSimplex_iff] at hρ₁ hρ₂ ⊢
  refine ⟨fun l ↦ add_nonneg (mul_nonneg ha (hρ₁.1 l)) (mul_nonneg hb (hρ₂.1 l)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hρ₁.2, hρ₂.2, mul_one]
  exact hab

/-- The open probability simplex `posProbSimplex m` is convex. -/
theorem convex_posProbSimplex (m : ℕ) : Convex ℝ (posProbSimplex m) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [mem_posProbSimplex_iff] at hρ₁ hρ₂ ⊢
  refine ⟨fun l ↦ ?_, ?_⟩
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1
      simpa using hρ₂.1 l
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hρ₁.1 l)) (mul_nonneg hb (hρ₂.1 l).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hρ₁.2, hρ₂.2, mul_one]
    exact hab

/-- The closed probability simplex `probSimplex m` is closed in `Fin m → ℝ`. -/
theorem isClosed_probSimplex (m : ℕ) : IsClosed (probSimplex m) := by
  have heq : probSimplex m = (⋂ l : Fin m, {ρ : Fin m → ℝ | 0 ≤ ρ l}) ∩
      {ρ : Fin m → ℝ | ∑ l : Fin m, ρ l = 1} := by
    ext ρ
    simp [mem_probSimplex_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun l ↦ ?_) (isClosed_eq ?_ continuous_const)
  · exact isClosed_le continuous_const (continuous_apply l)
  · exact continuous_finsetSum _ fun l _ ↦ continuous_apply l

/-- The closed probability simplex `probSimplex m` is compact in `Fin m → ℝ`. -/
theorem isCompact_probSimplex (m : ℕ) : IsCompact (probSimplex m) := by
  have hsub : probSimplex m ⊆ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
    intro ρ hρ l _
    rw [mem_probSimplex_iff] at hρ
    exact ⟨hρ.1 l, hρ.2 ▸ Finset.single_le_sum (fun j _ ↦ hρ.1 j) (Finset.mem_univ l)⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_probSimplex m) hsub

/-- Every column offspring rate $((A P)^T \boldsymbol{\rho})_l$ is strictly positive when $A$ is
irreducible and both $p$ and $\boldsymbol{\rho}$ are entrywise strictly positive. -/
theorem colRate_pos_of_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p ρ : Fin m → ℝ}
    (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j) (hρ : ∀ k : Fin m, 0 < ρ k)
    (l : Fin m) :
    0 < ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l := by
  rw [colRate_eq_sum]
  obtain ⟨_, hex⟩ :=
    (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hA.transpose.nonneg).mp
      hA.transpose
  obtain ⟨k, hk⟩ := hex l
  refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (mul_nonneg (hρ r).le (hA.nonneg r l)) (hp l).le)
    ⟨k, Finset.mem_univ k, mul_pos (mul_pos (hρ k) hk) (hp l)⟩

/-- Every integer-indexed column offspring rate `coagColRate A p n l` is strictly positive when
$A$ is irreducible, $p > 0$, and $n_k > 0$ for all $k$. -/
theorem coagColRate_pos_of_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j) {n : Fin m → ℕ}
    (hn : ∀ k : Fin m, 0 < n k) (l : Fin m) :
    0 < coagColRate A p n l := by
  rw [← colRate_nat_eq_coagColRate]
  exact colRate_pos_of_pos hA hp (fun k ↦ Nat.cast_pos.mpr (hn k)) l

end SimplexAndColRates

/-! ### 2. Exact Principal-Minor Poisson Factorization of Progeny Probabilities -/

section PrincipalMinorFactorization

/-- Normalized branching step matrix $M(\boldsymbol{\rho})_{kl} = \rho_k A_{kl} p_l /
((A P)^T \boldsymbol{\rho})_k$ associated with direction $\boldsymbol{\rho}$. -/
def coagStepMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p ρ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l ↦ ρ k * A k l * p l / ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k

theorem coagStepMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p ρ : Fin m → ℝ) :
    coagStepMatrix A p ρ =
      Matrix.of fun k l ↦ ρ k * A k l * p l / ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k := (rfl)

@[simp]
theorem coagStepMatrix_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p ρ : Fin m → ℝ)
    (k l : Fin m) :
    coagStepMatrix A p ρ k l = ρ k * A k l * p l / ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k := (rfl)

/-- Scale invariance of the normalized branching step matrix `coagStepMatrix` under nonzero
scalar multiples of $\boldsymbol{\rho}$. -/
theorem coagStepMatrix_smul_pos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p ρ : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    coagStepMatrix A p (c • ρ) = coagStepMatrix A p ρ := by
  ext k l
  simp only [coagStepMatrix_apply, colRate_eq_sum, Pi.smul_apply, smul_eq_mul]
  have hsumk : (∑ r : Fin m, c * ρ r * A r k * p k) = c * ∑ r : Fin m, ρ r * A r k * p k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsumk]
  calc
    c * ρ k * A k l * p l / (c * ∑ r : Fin m, ρ r * A r k * p k)
      = (c * (ρ k * A k l * p l)) / (c * ∑ r : Fin m, ρ r * A r k * p k) := by ring
    _ = ρ k * A k l * p l / ∑ r : Fin m, ρ r * A r k * p k :=
        mul_div_mul_left _ _ hc

private lemma coagStepMatrix_transpose_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p ρ : Fin m → ℝ) :
    (coagStepMatrix A p ρ)ᵀ =
      Matrix.diagonal p * Aᵀ *
        Matrix.diagonal (fun k ↦ ρ k / ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k) := by
  ext l k
  simp [coagStepMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private lemma isIrreducible_coagStepMatrix_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p ρ : Fin m → ℝ} (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hρ : ∀ k : Fin m, 0 < ρ k) :
    (coagStepMatrix A p ρ)ᵀ.IsIrreducible := by
  rw [coagStepMatrix_transpose_eq]
  refine Matrix.isIrreducible_mul_diagonal_of_pos
    (Matrix.isIrreducible_diagonal_mul_of_pos hA.transpose hp) fun k ↦ ?_
  exact div_pos (hρ k) (colRate_pos_of_pos hA hp hρ k)

private lemma coagStepMatrix_transpose_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p ρ : Fin m → ℝ} (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hρ : ∀ k : Fin m, 0 < ρ k) :
    (coagStepMatrix A p ρ)ᵀ *ᵥ (fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l) =
      fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coagStepMatrix_apply]
  have hne : ∀ k : Fin m, ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k ≠ 0 := fun k ↦
    (colRate_pos_of_pos hA hp hρ k).ne'
  calc
    ∑ k : Fin m,
        (ρ k * A k l * p l / ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k) *
          ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) k
      = ∑ k : Fin m, ρ k * A k l * p l := by
          refine Finset.sum_congr rfl fun k _ ↦ div_mul_cancel₀ _ (hne k)
    _ = ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) l := (colRate_eq_sum A p ρ l).symm

/-- Strict positivity of every $(m - 1) \times (m - 1)$ principal minor
$\det(I_{\{j \ne i\}} - M(\boldsymbol{\rho})_{\{j \ne i\}})$ for irreducible $A$, $p > 0$,
and entrywise strictly positive $\boldsymbol{\rho}$. -/
theorem det_one_sub_coagStepMatrix_submatrix_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p ρ : Fin m → ℝ} (hA : A.IsIrreducible) (hp : ∀ j : Fin m, 0 < p j)
    (hρ : ∀ k : Fin m, 0 < ρ k) (i : Fin m) :
    0 < ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
      Matrix.submatrixClass (coagStepMatrix A p ρ) {j : Fin m | j ≠ i}).det := by
  have hQ := isIrreducible_coagStepMatrix_transpose hA hp hρ
  have hQσ := coagStepMatrix_transpose_mulVec hA hp hρ
  have hpos := Matrix.det_one_sub_submatrix_pos_of_isIrreducible hQ
    (fun l ↦ colRate_pos_of_pos hA hp hρ l) hQσ i
  have htr : ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
      Matrix.submatrixClass (coagStepMatrix A p ρ) {j : Fin m | j ≠ i})ᵀ =
      (1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
        Matrix.submatrixClass (coagStepMatrix A p ρ)ᵀ {j : Fin m | j ≠ i} := by
    ext a b
    simp [Matrix.submatrixClass_apply, Matrix.one_apply, eq_comm]
  rwa [← Matrix.det_transpose, htr]

private lemma det_one_sub_weighted_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (x : Fin m → ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.of fun k j ↦ x k * (t * A k j * p j)).det =
      ∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, x k := by
  let B : Matrix (Fin m) (Fin m) ℝ :=
    (1 : Matrix (Fin m) (Fin m) ℝ) - Matrix.of fun k j ↦ x k * (t * A k j * p j)
  have hentry : ∀ k j : Fin m,
      Bᵀ j k = (-(x k * (t * A k j * p j))) + (if k = j then (1 : ℝ) else 0) := fun k j ↦ by
    simp only [B, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    rw [eq_comm]
    ring
  change B.det = _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have hdet_eq :
      (∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin m, Bᵀ (σ k) k) =
      ∑ σ : Equiv.Perm (Fin m), ∑ I : Finset (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ k ∈ I, -(x k * (t * A k (σ k) * p (σ k)))) *
            ∏ k ∈ Finset.univ \ I, (if k = σ k then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hp_eq : (∏ k : Fin m, Bᵀ (σ k) k) =
        ∏ k : Fin m, ((-(x k * (t * A k (σ k) * p (σ k)))) +
          (if k = σ k then (1 : ℝ) else 0)) :=
      Finset.prod_congr rfl fun k _ ↦ hentry k (σ k)
    rw [hp_eq, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
  rw [hdet_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [coagJacSubsetCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : ∀ k ∉ I, σ k = k
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hσ).elim)]
    have hdiag : (∏ k ∈ Finset.univ \ I, (if k = σ k then (1 : ℝ) else 0)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      exact ite_eq_left_iff.mpr (fun h ↦ (h (hσ k (Finset.mem_sdiff.mp hk).2).symm).elim)
    have hoff : (∏ k ∈ I, -(x k * (t * A k (σ k) * p (σ k)))) =
        (-1 : ℝ) ^ I.card * (∏ k ∈ I, (t * A k (σ k) * p (σ k))) * ∏ k ∈ I, x k := by
      rw [Finset.prod_neg]
      simp_rw [mul_comm (x _) (t * A _ _ * p _), Finset.prod_mul_distrib]
      ring
    rw [hdiag, mul_one, hoff]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim), zero_mul]
    push Not at hσ
    obtain ⟨k₀, hk₀I, hk₀ne⟩ := hσ
    have hdiag0 : (∏ k ∈ Finset.univ \ I, (if k = σ k then (1 : ℝ) else 0)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₀, hk₀I⟩) ?_
      exact ite_eq_right_iff.mpr (fun h ↦ (hk₀ne h.symm).elim)
    rw [hdiag0, mul_zero, mul_zero]

private lemma det_one_sub_update_zero_eq_submatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (hrow : ∀ j : Fin m, M i j = 0) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - M).det =
      ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
        Matrix.submatrixClass M {j : Fin m | j ≠ i}).det := by
  rcases m with _ | m'
  · exact Fin.elim0 i
  · rw [Matrix.det_succ_row _ i]
    have hsum : (∑ j : Fin (m' + 1), (-1 : ℝ) ^ (i + j : ℕ) *
        ((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) - M) i j *
        (((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) - M).submatrix
          i.succAbove j.succAbove).det) =
        (((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) - M).submatrix
          i.succAbove i.succAbove).det := by
      rw [Finset.sum_eq_single i]
      · have hii : ((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) - M) i i = 1 := by
          simp [hrow i]
        have hpow : (-1 : ℝ) ^ (i + i : ℕ) = 1 := by
          rw [show (i : ℕ) + (i : ℕ) = 2 * (i : ℕ) by ring, pow_mul]
          norm_num
        rw [hii, hpow, one_mul, one_mul]
      · intro j _ hji
        have hij : ((1 : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ) - M) i j = 0 := by
          simp [hji.symm, hrow j]
        simp [hij]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum]
    let f : Fin m' → {j : Fin (m' + 1) // j ≠ i} := fun a ↦ ⟨i.succAbove a, Fin.succAbove_ne i a⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · exact Fin.succAbove_right_injective (congrArg Subtype.val hab)
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨a, rfl⟩
    let e : Fin m' ≃ {j : Fin (m' + 1) // j ≠ i} := Equiv.ofBijective f hf_bij
    rw [← Matrix.det_reindex_self e]
    congr 1
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.submatrixClass_apply]
    have he_eq : (e.symm a = e.symm b) ↔ (a = b) := e.symm.apply_eq_iff_eq
    have hsa : i.succAbove (e.symm a) = a.1 := by
      have ha := e.apply_symm_apply a
      exact congrArg Subtype.val ha
    have hsb : i.succAbove (e.symm b) = b.1 := by
      have hb := e.apply_symm_apply b
      exact congrArg Subtype.val hb
    have hab_iff : (a.1 = b.1) ↔ (a = b) := Subtype.val_injective.eq_iff
    simp [hsa, hsb, hab_iff]

private lemma poisson_shift_one {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 0 < n) :
    Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ) =
      ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / (n ! : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((k ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_succ]
  field_simp [hlam, hne, hfac]

private lemma poisson_shift_two {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 0 < n) :
    (if 2 ≤ n then Real.exp (-lam) * lam ^ (n - 2) / ((n - 2)! : ℝ) else 0) =
      (((n : ℝ) / lam) ^ 2 - ((n : ℝ) / lam) ^ 2 / (n : ℝ)) *
        (Real.exp (-lam) * lam ^ n / (n ! : ℝ)) := by
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
    simp only [Nat.add_sub_cancel]
    have hfac2 : ((k + 2)! : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_add]
      push_cast
      ring
    have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hfac : ((k ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hfac2, Nat.cast_add]
    push_cast
    rw [show lam ^ (k + 2) = lam ^ k * lam * lam by ring]
    field_simp [hlam, hne1, hne2, hfac]
    ring
  · have hn1 : n = 1 := by omega
    subst hn1
    simp

/-- **Exact principal-minor Poisson product formula**: for $t > 0$, irreducible $A$, $p > 0$,
and strictly positive cluster counts $\mathbf{n} \in \mathbb{N}_{>0}^m$, the total progeny
probability $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ equals the $(m - 1) \times (m - 1)$
principal minor $\frac{1}{\lambda_i} \det(I_{\{j \neq i\}} - M_{\{j \neq i\}})$ multiplied by the
independent Poisson product $\prod_{l=1}^m e^{-\lambda_l} \lambda_l^{n_l} / n_l!$, where
$\lambda_l = t \sigma_l(\mathbf{n})$. -/
theorem coagProgenyProb_eq_minor_mul_poisson {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 < t) (hA : A.IsIrreducible)
    (hp : ∀ j : Fin m, 0 < p j) (i : Fin m) {n : Fin m → ℕ} (hn : ∀ l : Fin m, 0 < n l) :
    coagProgenyProb A p t i n =
      ((t * coagColRate A p n i)⁻¹ *
        ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
          Matrix.submatrixClass (coagStepMatrix A p (fun l ↦ (n l : ℝ)))
            {j : Fin m | j ≠ i}).det) *
        ∏ l : Fin m,
          Real.exp (-(t * coagColRate A p n l)) *
            (t * coagColRate A p n l) ^ n l / (n l)! := by
  have hσ_pos : ∀ l : Fin m, 0 < coagColRate A p n l := coagColRate_pos_of_pos hA hp hn
  have hlam_pos : ∀ l : Fin m, 0 < t * coagColRate A p n l := fun l ↦ mul_pos ht (hσ_pos l)
  let lam : Fin m → ℝ := fun l ↦ t * coagColRate A p n l
  let r : Fin m → ℝ := fun l ↦ (n l : ℝ) / lam l
  let P : Fin m → ℕ → ℝ := fun l k ↦ Real.exp (-lam l) * lam l ^ k / (k ! : ℝ)
  have hterm_eq : ∀ I : Finset (Fin m),
      (if ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l then
        coagJacSubsetCoeff A p t I *
          ∏ l : Fin m,
            P l (n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0)))
      else 0) =
      coagJacSubsetCoeff A p t I *
        (r i * (∏ k ∈ I, r k) -
          (if i ∈ I then (r i / (n i : ℝ)) * (∏ k ∈ I, r k) else 0)) *
        (∏ l : Fin m, P l (n l)) := by
    intro I
    by_cases hiI : i ∈ I
    · have hprod_split : (∏ k ∈ I, r k) = r i * ∏ k ∈ I.erase i, r k :=
        (Finset.mul_prod_erase I r hiI).symm
      by_cases h2 : 2 ≤ n i
      · have hcond : ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l := by
          intro l
          by_cases hli : l = i
          · subst hli; simp [hiI, h2]
          · have hnl := hn l
            by_cases hlI : l ∈ I
            · simpa [hli, hlI] using Nat.succ_le_of_lt hnl
            · simp [hli, hlI]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hiI).elim)]
        have hPi : P i (n i - ((if i = i then 1 else 0) + (if i ∈ I then 1 else 0))) =
            (r i ^ 2 - r i ^ 2 / (n i : ℝ)) * P i (n i) := by
          have hsub : (if i = i then 1 else 0) + (if i ∈ I then 1 else 0) = 2 := by
            simp [hiI]
          rw [hsub]
          have h2eq := poisson_shift_two (hlam_pos i).ne' (hn i)
          simpa [P, r, ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)] using h2eq
        have hPne : ∀ l ∈ Finset.univ.erase i,
            P l (n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))) =
              (if l ∈ I then r l else 1) * P l (n l) := by
          intro l hl
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          by_cases hlI : l ∈ I
          · have hsub : (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) = 1 := by
              simp [hli, hlI]
            rw [hsub, ite_eq_left_iff.mpr (fun h ↦ (h hlI).elim)]
            exact poisson_shift_one (hlam_pos l).ne' (hn l)
          · have hsub : (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) = 0 := by
              simp [hli, hlI]
            rw [hsub, Nat.sub_zero, ite_eq_right_iff.mpr (fun h ↦ (hlI h).elim), one_mul]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun l ↦ P l (n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))))
          (Finset.mem_univ i),
          Finset.prod_congr rfl hPne, hPi]
        have hprod_rest : (∏ l ∈ Finset.univ.erase i, (if l ∈ I then r l else 1) * P l (n l)) =
            (∏ l ∈ I.erase i, r l) * ∏ l ∈ Finset.univ.erase i, P l (n l) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
          have hinter : (Finset.univ.erase i ∩ I) = I.erase i := by
            ext l; simp [Finset.mem_erase]
          rw [hinter]
        rw [hprod_rest,
          ← Finset.mul_prod_erase Finset.univ (fun l ↦ P l (n l)) (Finset.mem_univ i),
          hprod_split]
        have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
        field_simp [hni_ne]
      · have hnot : ¬ ∀ l : Fin m,
            (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l := by
          intro h
          have hi := h i
          simp only [↓reduceIte, hiI] at hi
          exact h2 hi
        have hni1 : n i = 1 := by have := hn i; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hiI).elim), hni1]
        simp
    · have hcond : ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l := by
        intro l
        by_cases hli : l = i
        · subst hli; have hni := hn l; simp [hiI]; omega
        · have hnl := hn l
          by_cases hlI : l ∈ I
          · simpa [hli, hlI] using Nat.succ_le_of_lt hnl
          · simp [hli, hlI]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hiI h).elim), sub_zero]
      have hPi : P i (n i - ((if i = i then 1 else 0) + (if i ∈ I then 1 else 0))) =
          r i * P i (n i) := by
        have hsub : (if i = i then 1 else 0) + (if i ∈ I then 1 else 0) = 1 := by
          simp [hiI]
        rw [hsub]
        exact poisson_shift_one (hlam_pos i).ne' (hn i)
      have hPne : ∀ l ∈ Finset.univ.erase i,
          P l (n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))) =
            (if l ∈ I then r l else 1) * P l (n l) := by
        intro l hl
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        by_cases hlI : l ∈ I
        · have hsub : (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) = 1 := by
            simp [hli, hlI]
          rw [hsub, ite_eq_left_iff.mpr (fun h ↦ (h hlI).elim)]
          exact poisson_shift_one (hlam_pos l).ne' (hn l)
        · have hsub : (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) = 0 := by
            simp [hli, hlI]
          rw [hsub, Nat.sub_zero, ite_eq_right_iff.mpr (fun h ↦ (hlI h).elim), one_mul]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun l ↦ P l (n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))))
        (Finset.mem_univ i),
        Finset.prod_congr rfl hPne, hPi]
      have hprod_rest : (∏ l ∈ Finset.univ.erase i, (if l ∈ I then r l else 1) * P l (n l)) =
          (∏ l ∈ I, r l) * ∏ l ∈ Finset.univ.erase i, P l (n l) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]
        have hinter : Finset.univ.erase i ∩ I = I := by
          ext l
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
            and_iff_right_iff_imp]
          exact fun hlI hli ↦ hiI (hli ▸ hlI)
        rw [hinter]
      rw [hprod_rest, ← Finset.mul_prod_erase Finset.univ (fun l ↦ P l (n l)) (Finset.mem_univ i)]
      ring
  have hM_eq : (Matrix.of fun k j : Fin m ↦ r k * (t * A k j * p j)) =
      coagStepMatrix A p (fun l ↦ (n l : ℝ)) := by
    ext k j
    simp only [r, lam, coagStepMatrix_apply, colRate_nat_eq_coagColRate, Matrix.of_apply]
    have ht_ne : t ≠ 0 := ht.ne'
    have hσ_ne : coagColRate A p n k ≠ 0 := (hσ_pos k).ne'
    field_simp [ht_ne, hσ_ne]
  have hdet_full : (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k) = 0 := by
    rw [← det_one_sub_weighted_eq_sum A p t r, hM_eq, ← Matrix.det_transpose]
    refine Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨fun l ↦ coagColRate A p n l, fun h ↦ (hσ_pos i).ne' (congrFun h i), ?_⟩
    have htr : ((1 : Matrix (Fin m) (Fin m) ℝ) -
        coagStepMatrix A p (fun l ↦ (n l : ℝ)))ᵀ *ᵥ
        (fun l ↦ coagColRate A p n l) = 0 := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
      have hmul := coagStepMatrix_transpose_mulVec hA hp (fun l ↦ Nat.cast_pos.mpr (hn l))
      have hcol_eq : (fun l ↦ ((A * Matrix.diagonal p)ᵀ *ᵥ fun k ↦ (n k : ℝ)) l) =
          fun l ↦ coagColRate A p n l :=
        funext (colRate_nat_eq_coagColRate A p n)
      rw [hcol_eq] at hmul
      rw [hmul, sub_self]
    exact htr
  let r' : Fin m → ℝ := Function.update r i 0
  have hdet_upd : -(∑ I : Finset (Fin m),
      (if i ∈ I then coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k else 0)) =
      ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
        Matrix.submatrixClass (coagStepMatrix A p (fun l ↦ (n l : ℝ)))
          {j : Fin m | j ≠ i}).det := by
    have hsum_upd : (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, r' k) =
        ∑ I : Finset (Fin m),
          (if i ∈ I then 0 else coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hiI : i ∈ I
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hiI).elim),
          Finset.prod_eq_zero hiI (Function.update_self i 0 r), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hiI h).elim)]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        exact Function.update_of_ne (ne_of_mem_of_not_mem hk hiI) 0 r
    have hsplit : (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k) =
        (∑ I : Finset (Fin m),
          (if i ∈ I then coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k else 0)) +
        (∑ I : Finset (Fin m),
          (if i ∈ I then 0 else coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hiI : i ∈ I <;> simp [hiI]
    have hneg : -(∑ I : Finset (Fin m),
        (if i ∈ I then coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k else 0)) =
        ∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, r' k := by
      rw [hsum_upd]
      linarith [hdet_full, hsplit]
    rw [hneg, ← det_one_sub_weighted_eq_sum A p t r']
    let M' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ r' k * (t * A k j * p j)
    have hM'_det : ((1 : Matrix (Fin m) (Fin m) ℝ) - M').det =
        ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
          Matrix.submatrixClass M' {j : Fin m | j ≠ i}).det :=
      det_one_sub_update_zero_eq_submatrix M' i (fun j ↦ by simp [M', r'])
    rw [hM'_det]
    congr 2
    ext a b
    simp only [Matrix.submatrixClass_apply, M', Matrix.of_apply, r',
      Function.update_of_ne a.2]
    exact congrFun (congrFun hM_eq a.1) b.1
  rw [coagProgenyProb_eq_closedForm ht.le hA.nonneg (fun j ↦ (hp j).le),
    coagProgenyClosedForm_def]
  rw [Finset.sum_congr rfl fun I _ ↦ hterm_eq I]
  rw [← Finset.sum_mul]
  have hsum_fac : (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I *
      (r i * ∏ k ∈ I, r k - if i ∈ I then r i / ↑(n i) * ∏ k ∈ I, r k else 0)) =
      r i * (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k) -
      (r i / ↑(n i)) * (∑ I : Finset (Fin m),
        if i ∈ I then coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k else 0) := by
    calc
      (∑ I : Finset (Fin m), coagJacSubsetCoeff A p t I *
          (r i * ∏ k ∈ I, r k - if i ∈ I then r i / ↑(n i) * ∏ k ∈ I, r k else 0))
        = ∑ I : Finset (Fin m),
            (r i * (coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k) -
              (r i / ↑(n i)) *
                (if i ∈ I then coagJacSubsetCoeff A p t I * ∏ k ∈ I, r k else 0)) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            split_ifs <;> ring
      _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_fac, hdet_full, mul_zero, zero_sub, ← mul_neg, hdet_upd]
  congr 1
  dsimp only [r, lam]
  have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  rw [div_div_cancel_left₀ hni_ne]

/-- Strict positivity of `coagProgenyProb A p t i n` for $t > 0$, irreducible $A$, $p > 0$,
and strictly positive cluster counts $\mathbf{n} \in \mathbb{N}_{>0}^m$. -/
theorem coagProgenyProb_pos_of_pos {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 < t) (hA : A.IsIrreducible)
    (hp : ∀ j : Fin m, 0 < p j) (i : Fin m) {n : Fin m → ℕ} (hn : ∀ l : Fin m, 0 < n l) :
    0 < coagProgenyProb A p t i n := by
  rw [coagProgenyProb_eq_minor_mul_poisson ht hA hp i hn]
  have hlam : ∀ l : Fin m, 0 < t * coagColRate A p n l := fun l ↦
    mul_pos ht (coagColRate_pos_of_pos hA hp hn l)
  have hminor : 0 < ((1 : Matrix {j : Fin m // j ≠ i} {j : Fin m // j ≠ i} ℝ) -
      Matrix.submatrixClass (coagStepMatrix A p (fun l ↦ (n l : ℝ)))
        {j : Fin m | j ≠ i}).det :=
    det_one_sub_coagStepMatrix_submatrix_pos hA hp (fun l ↦ Nat.cast_pos.mpr (hn l)) i
  refine mul_pos (mul_pos (inv_pos.mpr (hlam i)) hminor) (Finset.prod_pos fun l _ ↦ ?_)
  have hlam_l := hlam l
  positivity

end PrincipalMinorFactorization

end Papers.arxiv_2401_12844
