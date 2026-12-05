module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RealNormalSchur
public import PaperLib.Analysis.Matrix.RealSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.MetricProjection
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Normed.BestApproximation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Normal Eigenvalue Preliminaries, Invariance Groups, and Even-Odd Permutation

Core definitions and preliminary results from Section 2 and Appendix A of Mataigne and Gallivan
(`arXiv:2410.12421v1`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

* `2 × 2` real Schur-to-EVD similarity (`eq:RSDtoEVD`), complex eigenvectors from real Schur vector
  pairs, permuted real normal Schur decomposition (`property:schur` / `eq:schur_form`) and its
  symmetric/skew-symmetric special cases, and real normal matrix logarithms (`eq:log_normal`).
* Invariance groups `invarianceGroup A = {Q ∈ O(n) | Q * A * Qᵀ = A}` (`def:oic`,
  `eq:invariance_group`), additivity `lem:oic_linearity`, conjugation invariance `lem:permute`,
  ortho-symplectic characterization `lem:invariance_Im`, and a genuine `4 × 4` counterexample plus
  sharp `|σ i| ≠ |σ j|` repair for `lem:Invariance_lambda`.
* Frobenius distance to the orthogonal group `distToOrthogonal` (`eq:dist_to_orthogonality`) and
  equivalence with `‖Qᵀ * Q - 1‖` (`lem:ortho_measures`).
* Even-odd permutation `evenOddPerm` and skew-symmetric tridiagonal-to-bidiagonal reduction
  (`prop:even_odd_T`, `eq:even_odd`).

## Main declarations

* `Papers.arxiv_2410_12421.planarRotScaleBlock`,
  `Papers.arxiv_2410_12421.planarRotScaleBlock_eq_evd`,
  `Papers.arxiv_2410_12421.eigenvector_complex_of_rsd_pair`,
  `Papers.arxiv_2410_12421.exists_realNormalSchurDecomp`,
  `Papers.arxiv_2410_12421.exp_realNormalSchurBlock`,
  `Papers.arxiv_2410_12421.eq_exp_of_realNormalSchur`,
  `Papers.arxiv_2410_12421.eq_exp_of_orthogonalSchur`.
* `Papers.arxiv_2410_12421.invarianceGroup`,
  `Papers.arxiv_2410_12421.invarianceSubgroup`,
  `Papers.arxiv_2410_12421.invarianceGroup_inter_subset_add`,
  `Papers.arxiv_2410_12421.conj_mem_invarianceGroup`,
  `Papers.arxiv_2410_12421.skewDiagBlock`, `Papers.arxiv_2410_12421.rotDiagBlock`,
  `Papers.arxiv_2410_12421.invarianceGroup_signed_diag_counterexample`,
  `Papers.arxiv_2410_12421.mem_invarianceGroup_skewDiagBlock_iff`,
  `Papers.arxiv_2410_12421.mem_invarianceGroup_symplecticJ_iff`.
* `Papers.arxiv_2410_12421.distToOrthogonal`,
  `Papers.arxiv_2410_12421.exists_mem_orthogonalGroup_dist_eq`,
  `Papers.arxiv_2410_12421.distToOrthogonal_le_norm_transpose_mul_sub_one`,
  `Papers.arxiv_2410_12421.norm_transpose_mul_sub_one_le_distToOrthogonal`.
* `Papers.arxiv_2410_12421.evenOddEquiv`, `Papers.arxiv_2410_12421.evenOddPerm`,
  `Papers.arxiv_2410_12421.evenOddPerm_conj_skewTridiagonal`.

## Source correspondence

- `ELA9957.tex`, Section 2 and Appendix A:
  - `\label{eq:RSDtoEVD}`: `planarRotScaleBlock`, `planarRotScaleBlock_eq_evd`.
  - Section 2.1 Remark: `eigenvector_complex_of_rsd_pair`.
  - `\label{property:schur}`, `\label{eq:schur_form}`: `exists_realNormalSchurDecomp`,
    `rsd_isSymm_iff`, `rsd_isSkewSymm_iff`.
  - `\label{eq:log_normal}`: `exp_realNormalSchurBlock`, `eq_exp_of_realNormalSchur`,
    `eq_exp_of_orthogonalSchur`.
  - `\label{def:oic}`, `\label{eq:invariance_group}`: `invarianceGroup`, `invarianceSubgroup`,
    `rsd_mul_mem_of_mem_invarianceGroup`, `invarianceGroup_planarRotScaleBlock`,
    `invarianceGroup_smul_one`.
  - `\label{lem:oic_linearity}`: `invarianceGroup_inter_subset_add`.
  - `\label{lem:permute}`: `conj_mem_invarianceGroup`.
  - `\label{lem:Invariance_lambda}`, `\label{eq:invariance_sigma}`:
    `invarianceGroup_signed_diag_counterexample`, `mem_invarianceGroup_skewDiagBlock_iff`.
  - `\label{lem:invariance_Im}`, `\label{eq:invariance}`: `mem_invarianceGroup_symplecticJ_iff`.
  - `\label{eq:dist_to_orthogonality}`, `\label{lem:ortho_measures}`: `distToOrthogonal`,
    `exists_mem_orthogonalGroup_dist_eq`, `distToOrthogonal_le_norm_transpose_mul_sub_one`,
    `norm_transpose_mul_sub_one_le_distToOrthogonal`.
  - `\label{prop:even_odd_T}`, `\label{eq:even_odd}`: `evenOddEquiv`, `evenOddPerm`,
    `evenOddPerm_conj_skewTridiagonal`.

## Formalization Notes

- Lemma `\label{lem:Invariance_lambda}` (`ELA9957.tex`, lines 1455–1471) assumes only that the
  diagonal entries of `Σ` are nonzero and pairwise distinct, which fails when opposite-signed
  entries `±σ` appear; `invarianceGroup_signed_diag_counterexample` exhibits a `4 × 4`
  counterexample for `Σ = diag(1, -1)`, and `mem_invarianceGroup_skewDiagBlock_iff` proves the
  sharp repair requiring pairwise distinct absolute values (`Function.Injective fun i ↦ |σ i|`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix

/-! ### 1. Real Schur Blocks, Complex EVD Transition, and Matrix Logarithm -/

section RealSchurAndLog

/-- Planar `2 × 2` rotation-scaling block `λ * [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
def planarRotScaleBlock (lam θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lam * Real.cos θ, -(lam * Real.sin θ)], ![lam * Real.sin θ, lam * Real.cos θ]]

/-- Definitional expansion of `planarRotScaleBlock`. -/
theorem planarRotScaleBlock_def (lam θ : ℝ) :
    planarRotScaleBlock lam θ =
      Matrix.of ![![lam * Real.cos θ, -(lam * Real.sin θ)],
        ![lam * Real.sin θ, lam * Real.cos θ]] := by rfl

@[simp] theorem planarRotScaleBlock_zero_zero (lam θ : ℝ) :
    planarRotScaleBlock lam θ 0 0 = lam * Real.cos θ := by rfl

@[simp] theorem planarRotScaleBlock_zero_one (lam θ : ℝ) :
    planarRotScaleBlock lam θ 0 1 = -(lam * Real.sin θ) := by rfl

@[simp] theorem planarRotScaleBlock_one_zero (lam θ : ℝ) :
    planarRotScaleBlock lam θ 1 0 = lam * Real.sin θ := by rfl

@[simp] theorem planarRotScaleBlock_one_one (lam θ : ℝ) :
    planarRotScaleBlock lam θ 1 1 = lam * Real.cos θ := by rfl

/-- Complex `2 × 2` real-Schur-to-EVD similarity (`eq:RSDtoEVD`) and comparison with
`Matrix.rotScale2Unitary`. -/
theorem planarRotScaleBlock_eq_evd (lam θ : ℝ) :
    (planarRotScaleBlock lam θ).map Complex.ofReal =
      ((2⁻¹ : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![Complex.I, -Complex.I]]) *
        diagonal ![((lam : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))),
          ((lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))] *
        Matrix.of ![![(1 : ℂ), -Complex.I], ![1, Complex.I]] ∧
    star rotScale2Unitary * (planarRotScaleBlock lam θ).map Complex.ofReal * rotScale2Unitary =
      diagonal ![(lam : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)),
        (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)] := by
  have hexp_neg : Complex.exp (-((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_pos : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarRotScaleBlock, hexp_neg, hexp_pos, Matrix.mul_apply, Fin.sum_univ_two,
        vecMul, dotProduct] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  · have hmat : (planarRotScaleBlock lam θ).map Complex.ofReal =
        Matrix.of ![![((lam * Real.cos θ : ℝ) : ℂ), -((lam * Real.sin θ : ℝ) : ℂ)],
          ![((lam * Real.sin θ : ℝ) : ℂ), ((lam * Real.cos θ : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [planarRotScaleBlock]
    rw [hmat]
    simpa [neg_mul] using star_rotScale2Unitary_mul_polar_mul lam θ

/-- If a pair of vectors `(q₁, q₂)` satisfies `A *ᵥ q₁ = a • q₁ + b • q₂` and
`A *ᵥ q₂ = (-b) • q₁ + a • q₂` (the `2 × 2` real Schur invariant plane equations), then
`c • (q₁ + I • q₂)` and `c • (q₁ - I • q₂)` are complex eigenvectors of `A` with eigenvalues
`a - I * b` and `a + I * b` (`Remark` in Section 2.1). -/
theorem eigenvector_complex_of_rsd_pair {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {q₁ q₂ : n → ℝ} {a b : ℝ} (c : ℂ)
    (hq₁ : A *ᵥ q₁ = a • q₁ + b • q₂) (hq₂ : A *ᵥ q₂ = (-b) • q₁ + a • q₂) :
    let AC : Matrix n n ℂ := A.map Complex.ofReal
    let u₁ : n → ℂ := c • ((fun i ↦ (q₁ i : ℂ)) + Complex.I • fun i ↦ (q₂ i : ℂ))
    let u₂ : n → ℂ := c • ((fun i ↦ (q₁ i : ℂ)) - Complex.I • fun i ↦ (q₂ i : ℂ))
    AC *ᵥ u₁ = ((a : ℂ) - Complex.I * (b : ℂ)) • u₁ ∧
      AC *ᵥ u₂ = ((a : ℂ) + Complex.I * (b : ℂ)) • u₂ := by
  have hmul : ∀ v : n → ℝ, A.map Complex.ofReal *ᵥ (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((A *ᵥ v) i : ℂ) := by
    intro v; ext i; simp [mulVec, dotProduct]
  refine ⟨?_, ?_⟩ <;> ext i <;>
    simp only [mulVec_smul, mulVec_add, mulVec_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul]
  · change c * ((A.map Complex.ofReal *ᵥ (fun j ↦ (q₁ j : ℂ))) i +
        Complex.I * (A.map Complex.ofReal *ᵥ (fun j ↦ (q₂ j : ℂ))) i) =
      ((a : ℂ) - Complex.I * (b : ℂ)) * (c * ((q₁ i : ℂ) + Complex.I * (q₂ i : ℂ)))
    rw [hmul q₁, hmul q₂, hq₁, hq₂]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring_nf; simp [Complex.I_sq]
  · change c * ((A.map Complex.ofReal *ᵥ (fun j ↦ (q₁ j : ℂ))) i -
        Complex.I * (A.map Complex.ofReal *ᵥ (fun j ↦ (q₂ j : ℂ))) i) =
      ((a : ℂ) + Complex.I * (b : ℂ)) * (c * ((q₁ i : ℂ) - Complex.I * (q₂ i : ℂ)))
    rw [hmul q₁, hmul q₂, hq₁, hq₂]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring_nf; simp [Complex.I_sq]

/-- Permuted real Schur decomposition (`property:schur` / `eq:schur_form`) for any finite real
normal matrix `A : Matrix n n ℝ`, forwarded directly from `PaperLib`'s `RealNormalSchur`. -/
theorem exists_realNormalSchurDecomp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsStarNormal A) :
    ∃ (p r : ℕ) (_ : 2 * p + r = Fintype.card n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
      (Q : Matrix n n ℝ) (lam θ : Fin p → ℝ) (μ : Fin r → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧
      (∀ j : Fin p, 0 < lam j) ∧
      (∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi) ∧
      A = Q *
        (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
          (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ ∧
      A.charpoly.roots = Multiset.map μ Finset.univ.val :=
  exists_mem_orthogonalGroup_realNormalSchurBlock A hA

/-- Special case 1 of `property:schur`: `A` is symmetric if and only if `r = Fintype.card n` (all
`n` eigenvalues are real, `p = 0`). -/
theorem rsd_isSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (hpr : 2 * p + r = Fintype.card n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {Q A : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    A.IsSymm ↔ r = Fintype.card n := by
  rw [isSymm_iff_realNormalSchur_zero_complex e hQ hlam hθ hA]
  omega

/-- Special case 2 of `property:schur`: `A` is skew-symmetric if and only if every planar angle
equals `π / 2` (so `cos (θ j) = 0`) and every real eigenvalue equals `0`. -/
theorem rsd_isSkewSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    Aᵀ = -A ↔ (∀ j : Fin p, Real.cos (θ j) = 0) ∧ (∀ k : Fin r, μ k = 0) := by
  rw [transpose_eq_neg_realNormalSchurBlock_iff e hQ hlam hθ hA]
  refine and_congr_left' (forall_congr' fun j ↦ ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩)
  exact Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (hθ j))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by rw [h, Real.cos_pi_div_two])

private lemma realNormalSchurBlock_skew_pow_even {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : ι → ℝ) :
    ∀ k : ℕ, (realNormalSchurBlock (0 : ι → ℝ) b (0 : κ → ℝ)) ^ (2 * k) =
      realNormalSchurBlock (fun j ↦ (-1 : ℝ) ^ k * b j ^ (2 * k)) 0
        (if k = 0 then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    ext (i | k | i) (j | l | j) <;>
      simp [Matrix.one_apply, diagonal_apply]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, pow_two,
      realNormalSchurBlock_mul, realNormalSchurBlock_mul]
    congr 1
    · ext j; dsimp; simp [pow_succ]; ring
    · ext j; simp
    · ext m; simp

private lemma realNormalSchurBlock_skew_pow_odd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : ι → ℝ) (k : ℕ) :
    (realNormalSchurBlock (0 : ι → ℝ) b (0 : κ → ℝ)) ^ (2 * k + 1) =
      realNormalSchurBlock 0 (fun j ↦ (-1 : ℝ) ^ k * b j ^ (2 * k + 1)) 0 := by
  rw [pow_succ, realNormalSchurBlock_skew_pow_even b k, realNormalSchurBlock_mul]
  congr 1
  · ext j; simp
  · ext j; simp [pow_succ]; ring
  · ext m; simp

private lemma realNormalSchurBlock_exp_skew {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (θ : ι → ℝ) :
    NormedSpace.exp (realNormalSchurBlock (0 : ι → ℝ) θ (0 : κ → ℝ)) =
      realNormalSchurBlock (fun j ↦ Real.cos (θ j)) (fun j ↦ Real.sin (θ j)) (fun _ ↦ 1) := by
  let B : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ := realNormalSchurBlock 0 θ 0
  have hcos : ∀ j : ι,
      HasSum (fun m : ℕ ↦ ((2 * m).factorial⁻¹ : ℚ) • ((-1 : ℝ) ^ m * θ j ^ (2 * m)))
        (Real.cos (θ j)) := fun j ↦ by
    simpa [Rat.smul_def, div_eq_inv_mul, mul_assoc] using Real.hasSum_cos (θ j)
  have hsin : ∀ j : ι,
      HasSum (fun m : ℕ ↦ ((2 * m + 1).factorial⁻¹ : ℚ) • ((-1) ^ m * θ j ^ (2 * m + 1)))
        (Real.sin (θ j)) := fun j ↦ by
    simpa [Rat.smul_def, div_eq_inv_mul, mul_assoc] using Real.hasSum_sin (θ j)
  have hz : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  have hone : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  ext x y
  have hexp := Matrix.exp_series_hasSum_exp_apply B x y
  rcases x with i | k | i <;> rcases y with j | l | j <;>
    simp only [realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr]
  · by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [← add_zero (Real.cos (θ i))]
      refine hexp.unique (HasSum.even_add_odd ?_ ?_)
      · convert hcos i using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_even]
      · convert hz using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_odd]
    · simp only [diagonal_apply_ne _ hij]
      refine hexp.unique ?_
      convert hz using 1; ext p
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even, hij]
      · simp [B, realNormalSchurBlock_skew_pow_odd, hij]
  · refine hexp.unique ?_
    convert hz using 1; ext p
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even]
    · simp [B, realNormalSchurBlock_skew_pow_odd]
  · by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [← zero_add (-Real.sin (θ i))]
      refine hexp.unique (HasSum.even_add_odd ?_ ?_)
      · convert hz using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_even]
      · convert (hsin i).neg using 1
        ext m; simp [B, realNormalSchurBlock_skew_pow_odd, smul_neg]
    · simp only [diagonal_apply_ne _ hij, neg_zero]
      refine hexp.unique ?_
      convert hz using 1; ext p
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even, hij]
      · simp [B, realNormalSchurBlock_skew_pow_odd, hij]
  · refine hexp.unique ?_
    convert hz using 1; ext p
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even]
    · simp [B, realNormalSchurBlock_skew_pow_odd]
  · by_cases hkl : k = l
    · subst hkl
      simp only [diagonal_apply_eq]
      refine hexp.unique ?_
      convert hone using 1
      ext p
      cases p with
      | zero => simp [B]
      | succ q =>
        rcases Nat.even_or_odd (q + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm0 : m ≠ 0 := by omega
          rw [hm, ← two_mul, realNormalSchurBlock_skew_pow_even]; simp [hm0]
        · rw [hm, realNormalSchurBlock_skew_pow_odd]; simp
    · simp only [diagonal_apply_ne _ hkl]
      refine hexp.unique ?_
      convert hz using 1; ext p
      cases p with
      | zero => simp [hkl]
      | succ q =>
        rcases Nat.even_or_odd (q + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm, ← two_mul, realNormalSchurBlock_skew_pow_even]; simp [hkl]
        · rw [hm, realNormalSchurBlock_skew_pow_odd]; simp
  · refine hexp.unique ?_
    convert hz using 1; ext p
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even]
    · simp [B, realNormalSchurBlock_skew_pow_odd]
  · by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [← zero_add (Real.sin (θ i))]
      refine hexp.unique (HasSum.even_add_odd ?_ ?_)
      · convert hz using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_even]
      · convert hsin i using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_odd]
    · simp only [diagonal_apply_ne _ hij]
      refine hexp.unique ?_
      convert hz using 1; ext p
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even, hij]
      · simp [B, realNormalSchurBlock_skew_pow_odd, hij]
  · refine hexp.unique ?_
    convert hz using 1; ext p
    rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even]
    · simp [B, realNormalSchurBlock_skew_pow_odd]
  · by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq]
      rw [← add_zero (Real.cos (θ i))]
      refine hexp.unique (HasSum.even_add_odd ?_ ?_)
      · convert hcos i using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_even]
      · convert hz using 1; ext m; simp [B, realNormalSchurBlock_skew_pow_odd]
    · simp only [diagonal_apply_ne _ hij]
      refine hexp.unique ?_
      convert hz using 1; ext p
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [← two_mul, B, realNormalSchurBlock_skew_pow_even, hij]
      · simp [B, realNormalSchurBlock_skew_pow_odd, hij]

/-- Exponential of a split real normal Schur block matrix (`eq:log_normal`). -/
theorem exp_realNormalSchurBlock {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a θ : ι → ℝ) (logμ : κ → ℝ) :
    NormedSpace.exp (realNormalSchurBlock a θ logμ) =
      realNormalSchurBlock (fun j ↦ Real.exp (a j) * Real.cos (θ j))
        (fun j ↦ Real.exp (a j) * Real.sin (θ j)) (fun k ↦ Real.exp (logμ k)) := by
  let D : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ := realNormalSchurBlock a 0 logμ
  let B : Matrix (ι ⊕ κ ⊕ ι) (ι ⊕ κ ⊕ ι) ℝ := realNormalSchurBlock 0 θ 0
  have hsplit : realNormalSchurBlock a θ logμ = D + B := by
    ext (i | k | i) (j | l | j) <;> simp [D, B]
  have hcomm : Commute D B := by
    change D * B = B * D
    dsimp [D, B]
    rw [realNormalSchurBlock_mul, realNormalSchurBlock_mul]
    congr 1
    · ext j; simp
    · ext j; simp; ring
    · ext m; simp
  have hD_diag : D = diagonal (Sum.elim a (Sum.elim logμ a)) := by
    ext (i | k | i) (j | l | j) <;> simp [D, diagonal_apply]
  have hexpD : NormedSpace.exp D =
      realNormalSchurBlock (fun j ↦ Real.exp (a j)) 0 (fun k ↦ Real.exp (logμ k)) := by
    rw [hD_diag, Matrix.exp_diagonal]
    ext (i | k | i) (j | l | j) <;> simp [diagonal_apply, Real.exp_eq_exp_ℝ]
  have hexp_add : NormedSpace.exp (D + B) = NormedSpace.exp D * NormedSpace.exp B :=
    Matrix.exp_add_of_commute D B hcomm
  rw [hsplit, hexp_add, hexpD, realNormalSchurBlock_exp_skew, realNormalSchurBlock_mul]
  congr 1
  · ext j; simp
  · ext j; simp
  · ext k; simp

private lemma submatrix_equiv_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℝ) (k : ℕ) :
    (A.submatrix e.symm e.symm) ^ k = (A ^ k).submatrix e.symm e.symm := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, submatrix_mul_equiv _ A e.symm e.symm e.symm]

private lemma submatrix_equiv_exp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℝ) :
    (NormedSpace.exp A).submatrix e.symm e.symm =
      NormedSpace.exp (A.submatrix e.symm e.symm) := by
  ext i j
  have h1 := Matrix.exp_series_hasSum_exp_apply A (e.symm i) (e.symm j)
  have h2 := Matrix.exp_series_hasSum_exp_apply (A.submatrix e.symm e.symm) i j
  have hterm : (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (A ^ k) (e.symm i) (e.symm j)) =
      (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • ((A.submatrix e.symm e.symm) ^ k) i j) := by
    ext k; rw [submatrix_equiv_pow]; rfl
  rw [hterm] at h1
  exact h1.unique h2

/-- Matrix logarithm verification (`eq:log_normal`): if `A` has real normal Schur decomposition
`A = Q * S * Qᵀ` with `0 < lam j` and `exp (logμ k) = μ k`, then exponentiating
`Q * log(S) * Qᵀ` reconstructs `A`. -/
theorem eq_exp_of_realNormalSchur {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {lam θ : Fin p → ℝ} {μ logμ : Fin r → ℝ}
    (hlam : ∀ j : Fin p, 0 < lam j) (hlogμ : ∀ k : Fin r, Real.exp (logμ k) = μ k)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    A = NormedSpace.exp
      (Q * (realNormalSchurBlock (fun j ↦ Real.log (lam j)) θ logμ).submatrix
        e.symm e.symm * Qᵀ) := by
  let L₀ : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ :=
    realNormalSchurBlock (fun j ↦ Real.log (lam j)) θ logμ
  let L : Matrix n n ℝ := L₀.submatrix e.symm e.symm
  have hQ_inv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv ((mem_orthogonalGroup_iff' _ _).mp hQ)
  have hQ_unit : IsUnit Q := (isUnit_iff_isUnit_det Q).mpr <| by
    have hd := congrArg det ((mem_orthogonalGroup_iff _ _).mp hQ)
    simp only [det_mul, det_transpose, det_one] at hd
    rw [← sq] at hd
    rcases sq_eq_one_iff.mp hd with h1 | h1 <;> simp [h1]
  have hconj : NormedSpace.exp (Q * L * Qᵀ) = Q * NormedSpace.exp L * Qᵀ := by
    have h1 := Matrix.exp_units_conj hQ_unit.unit L
    simpa [IsUnit.unit_spec, hQ_inv] using h1
  rw [hconj]
  change A = Q * NormedSpace.exp (L₀.submatrix e.symm e.symm) * Qᵀ
  rw [← submatrix_equiv_exp e L₀, exp_realNormalSchurBlock]
  have hlam_cos : (fun j ↦ Real.exp (Real.log (lam j)) * Real.cos (θ j)) =
      fun j ↦ lam j * Real.cos (θ j) := funext fun j ↦ by rw [Real.exp_log (hlam j)]
  have hlam_sin : (fun j ↦ Real.exp (Real.log (lam j)) * Real.sin (θ j)) =
      fun j ↦ lam j * Real.sin (θ j) := funext fun j ↦ by rw [Real.exp_log (hlam j)]
  have hμ_exp : (fun k ↦ Real.exp (logμ k)) = μ := funext hlogμ
  rw [hlam_cos, hlam_sin, hμ_exp, ← hA]

/-- Special case of `eq:log_normal` for orthogonal matrices (`lam = 1`, `Real.log 1 = 0`), plus
the real logarithm `NormedSpace.exp (rotGen2 Real.pi) = -1` of `-I₂`. -/
theorem eq_exp_of_orthogonalSchur {n : Type*} [Fintype n] [DecidableEq n]
    {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n) {Q A : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {θ : Fin p → ℝ} {μ logμ : Fin r → ℝ}
    (hlogμ : ∀ k : Fin r, Real.exp (logμ k) = μ k)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ Real.cos (θ j))
        (fun j ↦ Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ) :
    A = NormedSpace.exp
      (Q * (realNormalSchurBlock 0 θ logμ).submatrix e.symm e.symm * Qᵀ) ∧
    NormedSpace.exp (rotGen2 Real.pi) = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, exp_rotGen2_pi⟩
  have hA' : A = Q *
      (realNormalSchurBlock (fun j ↦ (1 : ℝ) * Real.cos (θ j))
        (fun j ↦ (1 : ℝ) * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ := by
    simpa using hA
  have hzero : (fun _ : Fin p ↦ Real.log 1) = 0 := by ext j; simp
  have hres := eq_exp_of_realNormalSchur e hQ (fun _ ↦ one_pos) hlogμ hA'
  rwa [hzero] at hres

end RealSchurAndLog

/-! ### 2. Invariance Groups (`§2.3` and `Appendix A`) -/

section InvarianceGroups

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hQ

/-- The invariance group `ig(A) = {Q ∈ O(n) | Q * A * Qᵀ = A}` (`def:oic`,
`eq:invariance_group`). -/
def invarianceGroup {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Set (Matrix n n ℝ) :=
  {Q | Q ∈ orthogonalGroup n ℝ ∧ Q * A * Qᵀ = A}

/-- Definitional characterization of `invarianceGroup`. -/
theorem invarianceGroup_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    invarianceGroup A = {Q | Q ∈ orthogonalGroup n ℝ ∧ Q * A * Qᵀ = A} := by rfl

@[simp]
theorem mem_invarianceGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} :
    Q ∈ invarianceGroup A ↔ Q ∈ orthogonalGroup n ℝ ∧ Q * A * Qᵀ = A := by rfl

/-- Orthogonal conjugation `Q * A * Qᵀ = A` is equivalent to commutation `Q * A = A * Q`. -/
theorem mem_invarianceGroup_iff_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℝ} :
    Q ∈ invarianceGroup A ↔ Q ∈ orthogonalGroup n ℝ ∧ Commute Q A := by
  rw [mem_invarianceGroup_iff]
  refine and_congr_right fun hQ ↦ ?_
  have hQTQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hQQT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change Q * A = A * Q
    calc Q * A = Q * A * (Qᵀ * Q) := by rw [hQTQ, Matrix.mul_one]
      _ = (Q * A * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
      _ = A * Q := by rw [h]
  · rw [h.eq, Matrix.mul_assoc, hQQT, Matrix.mul_one]

/-- `invarianceGroup A` as a `Subgroup` of `Matrix.orthogonalGroup n ℝ`. -/
def invarianceSubgroup {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Subgroup (orthogonalGroup n ℝ) where
  carrier := {Q | (Q : Matrix n n ℝ) ∈ invarianceGroup A}
  mul_mem' := by
    rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ h₁ h₂
    have hc₁ := (mem_invarianceGroup_iff_commute.mp h₁).2
    have hc₂ := (mem_invarianceGroup_iff_commute.mp h₂).2
    exact mem_invarianceGroup_iff_commute.mpr ⟨mul_mem hQ₁ hQ₂, hc₁.mul_left hc₂⟩
  one_mem' := mem_invarianceGroup_iff_commute.mpr ⟨one_mem _, Commute.one_left A⟩
  inv_mem' := by
    rintro ⟨Q, hQ⟩ h
    have hconj : Q * A * Qᵀ = A := (mem_invarianceGroup_iff.mp h).2
    have hinv : ((⟨Q, hQ⟩⁻¹ : orthogonalGroup n ℝ) : Matrix n n ℝ) = Qᵀ := by
      have hU : (⟨Q, hQ⟩ : unitaryGroup n ℝ)⁻¹ = star ⟨Q, hQ⟩ := rfl
      exact congrArg Subtype.val hU
    refine mem_invarianceGroup_iff.mpr ⟨transpose_mem_orthogonalGroup hQ |> fun _ ↦
      (⟨Q, hQ⟩⁻¹ : orthogonalGroup n ℝ).2, ?_⟩
    rw [hinv, transpose_transpose]
    have hQTQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
    calc Qᵀ * A * Q = Qᵀ * (Q * A * Qᵀ) * Q := by rw [hconj]
      _ = (Qᵀ * Q) * A * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]

@[simp]
theorem mem_invarianceSubgroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (Q : orthogonalGroup n ℝ) :
    Q ∈ invarianceSubgroup A ↔ (Q : Matrix n n ℝ) ∈ invarianceGroup A := by rfl

/-- If `A = Q * S * Qᵀ` is a real Schur decomposition and `R ∈ ig(S)`, then `Q * R` also
satisfies `A = (Q * R) * S * (Q * R)ᵀ` (`§2.3`). -/
theorem rsd_mul_mem_of_mem_invarianceGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A Q S R : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hA : A = Q * S * Qᵀ)
    (hR : R ∈ invarianceGroup S) :
    Q * R ∈ orthogonalGroup n ℝ ∧ A = (Q * R) * S * (Q * R)ᵀ := by
  refine ⟨mul_mem hQ hR.1, ?_⟩
  rw [transpose_mul, Matrix.mul_assoc Q R S, Matrix.mul_assoc Q (R * S) (Rᵀ * Qᵀ),
    ← Matrix.mul_assoc (R * S) Rᵀ Qᵀ, hR.2, ← Matrix.mul_assoc, hA]

/-- For `λ * sin θ ≠ 0`, `ig([[λ cos θ, -λ sin θ], [λ sin θ, λ cos θ]]) = SO(2)` (`§2.3`). -/
theorem invarianceGroup_planarRotScaleBlock {lam θ : ℝ} (hb : lam * Real.sin θ ≠ 0) :
    invarianceGroup (planarRotScaleBlock lam θ) =
      (specialOrthogonalGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext Q
  rw [mem_invarianceGroup_iff_commute, SetLike.mem_coe, mem_specialOrthogonalGroup_iff]
  refine and_congr_right fun hQ ↦ ?_
  have hQTQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ
  have hQ00 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hQTQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two] using h
  have hQ01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
    have h := congrFun (congrFun hQTQ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hQ11 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hQTQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two] using h
  refine ⟨fun hc ↦ ?_, fun hdet ↦ ?_⟩
  · have hc00 := congrFun (congrFun hc.eq 0) 0
    have hc10 := congrFun (congrFun hc.eq 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, planarRotScaleBlock_zero_zero,
      planarRotScaleBlock_zero_one, planarRotScaleBlock_one_zero,
      planarRotScaleBlock_one_one] at hc00 hc10
    have h1 : (Q 0 1 + Q 1 0) * (lam * Real.sin θ) = 0 := by linarith
    have h2 : (Q 0 0 - Q 1 1) * (lam * Real.sin θ) = 0 := by linarith
    have hQ10 : Q 0 1 = -Q 1 0 := by linarith [(mul_eq_zero.mp h1).resolve_right hb]
    have hQ11' : Q 0 0 = Q 1 1 := by linarith [(mul_eq_zero.mp h2).resolve_right hb]
    rw [det_fin_two, ← hQ11', hQ10]; linarith
  · rw [det_fin_two] at hdet
    have hdiff0 : (Q 0 0 - Q 1 1) ^ 2 + (Q 0 1 + Q 1 0) ^ 2 = 0 := by
      calc (Q 0 0 - Q 1 1) ^ 2 + (Q 0 1 + Q 1 0) ^ 2
          = (Q 0 0 ^ 2 + Q 1 0 ^ 2) + (Q 0 1 ^ 2 + Q 1 1 ^ 2) -
              2 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by ring
        _ = 1 + 1 - 2 * 1 := by rw [hQ00, hQ11, hdet]
        _ = 0 := by ring
    have hpair := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hdiff0
    have hQ11' : Q 0 0 = Q 1 1 := by nlinarith [hpair.1]
    have hQ10 : Q 0 1 = -Q 1 0 := by nlinarith [hpair.2]
    change Q * planarRotScaleBlock lam θ = planarRotScaleBlock lam θ * Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hQ11', hQ10] <;> ring

/-- For any scalar `c : ℝ`, `ig(c • 1) = O(m)` (`§2.3`). -/
theorem invarianceGroup_smul_one {m : Type*} [Fintype m] [DecidableEq m] (c : ℝ) :
    invarianceGroup (c • (1 : Matrix m m ℝ)) = (orthogonalGroup m ℝ : Set (Matrix m m ℝ)) := by
  ext Q
  rw [mem_invarianceGroup_iff_commute, SetLike.mem_coe]
  exact and_iff_left (Commute.smul_right (Commute.one_right Q) c)

/-- Linearity inclusion for invariance groups (`lem:oic_linearity`): `ig(A) ∩ ig(B) ⊆ ig(A + B)`. -/
theorem invarianceGroup_inter_subset_add {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    invarianceGroup A ∩ invarianceGroup B ⊆ invarianceGroup (A + B) := by
  rintro Q ⟨⟨hQ, hA⟩, ⟨_, hB⟩⟩
  refine ⟨hQ, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, hA, hB]

/-- Conjugation invariance (`lem:permute`): if `Q ∈ ig(A)` and `V ∈ O(n)`, then
`V * Q * Vᵀ ∈ ig(V * A * Vᵀ)`. -/
theorem conj_mem_invarianceGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A Q V : Matrix n n ℝ} (hQ : Q ∈ invarianceGroup A) (hV : V ∈ orthogonalGroup n ℝ) :
    V * Q * Vᵀ ∈ invarianceGroup (V * A * Vᵀ) := by
  have hVV : V * Vᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV
  have hVTV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' _ _).mp hV
  refine ⟨?_, ?_⟩
  · refine (mem_orthogonalGroup_iff _ _).mpr ?_
    rw [transpose_mul, transpose_mul, transpose_transpose]
    calc V * Q * Vᵀ * (V * (Qᵀ * Vᵀ))
        = V * Q * (Vᵀ * V) * Qᵀ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Q * Qᵀ) * Vᵀ := by rw [hVTV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [(mem_orthogonalGroup_iff _ _).mp hQ.1, Matrix.mul_one]
      _ = 1 := hVV
  · rw [transpose_mul, transpose_mul, transpose_transpose]
    calc (V * Q * Vᵀ) * (V * A * Vᵀ) * (V * (Qᵀ * Vᵀ))
        = V * Q * (Vᵀ * V) * A * (Vᵀ * V) * Qᵀ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Q * A * Qᵀ) * Vᵀ := by
          rw [hVTV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * A * Vᵀ := by rw [hQ.2]

/-- Skew block `[[0, -diagonal σ], [diagonal σ, 0]]` on `ι ⊕ ι`. -/
def skewDiagBlock {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 (-diagonal σ) (diagonal σ) 0

/-- Blockwise cos/sin rotation `[[diagonal (cos ∘ Φ), -diagonal (sin ∘ Φ)], [diagonal (sin ∘ Φ),
diagonal (cos ∘ Φ)]]` on `ι ⊕ ι`. -/
def rotDiagBlock {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (diagonal (Real.cos ∘ Φ)) (-diagonal (Real.sin ∘ Φ))
    (diagonal (Real.sin ∘ Φ)) (diagonal (Real.cos ∘ Φ))

theorem skewDiagBlock_def {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) :
    skewDiagBlock σ = fromBlocks 0 (-diagonal σ) (diagonal σ) 0 := by rfl

theorem rotDiagBlock_def {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) :
    rotDiagBlock Φ = fromBlocks (diagonal (Real.cos ∘ Φ)) (-diagonal (Real.sin ∘ Φ))
      (diagonal (Real.sin ∘ Φ)) (diagonal (Real.cos ∘ Φ)) := by rfl

@[simp] theorem skewDiagBlock_inl_inl {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (i j : ι) :
    skewDiagBlock σ (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp] theorem skewDiagBlock_inl_inr {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (i j : ι) :
    skewDiagBlock σ (Sum.inl i) (Sum.inr j) = -diagonal σ i j := by rfl

@[simp] theorem skewDiagBlock_inr_inl {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (i j : ι) :
    skewDiagBlock σ (Sum.inr i) (Sum.inl j) = diagonal σ i j := by rfl

@[simp] theorem skewDiagBlock_inr_inr {ι : Type*} [DecidableEq ι] (σ : ι → ℝ) (i j : ι) :
    skewDiagBlock σ (Sum.inr i) (Sum.inr j) = 0 := by rfl

@[simp] theorem rotDiagBlock_inl_inl {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) (i j : ι) :
    rotDiagBlock Φ (Sum.inl i) (Sum.inl j) = diagonal (Real.cos ∘ Φ) i j := by rfl

@[simp] theorem rotDiagBlock_inl_inr {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) (i j : ι) :
    rotDiagBlock Φ (Sum.inl i) (Sum.inr j) = -diagonal (Real.sin ∘ Φ) i j := by rfl

@[simp] theorem rotDiagBlock_inr_inl {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) (i j : ι) :
    rotDiagBlock Φ (Sum.inr i) (Sum.inl j) = diagonal (Real.sin ∘ Φ) i j := by rfl

@[simp] theorem rotDiagBlock_inr_inr {ι : Type*} [DecidableEq ι] (Φ : ι → ℝ) (i j : ι) :
    rotDiagBlock Φ (Sum.inr i) (Sum.inr j) = diagonal (Real.cos ∘ Φ) i j := by rfl

/-- **Erratum counterexample for literal `lem:Invariance_lambda`**: assuming only that the
diagonal entries of `σ` are nonzero and pairwise distinct is insufficient when `σ` contains
opposite-signed entries `±s`. For `p = 2` and `σ = ![1, -1]`, there exists an orthogonal
block-antidiagonal matrix in `ig(skewDiagBlock σ)` that is not of the form `rotDiagBlock Φ`. -/
theorem invarianceGroup_signed_diag_counterexample :
    let σ : Fin 2 → ℝ := ![1, -1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks A 0 0 (-A)
    (∀ i : Fin 2, σ i ≠ 0) ∧ Function.Injective σ ∧
      Q ∈ invarianceGroup (skewDiagBlock σ) ∧
      ∀ Φ : Fin 2 → ℝ, Q ≠ rotDiagBlock Φ := by
  intro σ A Q
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [σ], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢ <;> norm_num at hij, ?_, ?_⟩
  · refine mem_invarianceGroup_iff_commute.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Q, A, Matrix.mul_apply, Fin.sum_univ_two]
    · change Q * skewDiagBlock σ = skewDiagBlock σ * Q
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Q, A, σ, skewDiagBlock, Matrix.mul_apply, Fin.sum_univ_two]
  · intro Φ hEq
    have h00 := congrFun (congrFun hEq (Sum.inl 0)) (Sum.inl 1)
    simp [Q, A, rotDiagBlock] at h00

private lemma exists_cos_sin_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ φ : ℝ, x = Real.cos φ ∧ y = Real.sin φ := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      linarith [sq x, sq y]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z])
  refine ⟨z.arg, ?_, ?_⟩
  · have := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rw [hz_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at this
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using this.symm
  · have := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rw [hz_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at this
    simpa [z, Complex.sin_ofReal_re, Complex.cos_ofReal_im] using this.symm

/-- **Sharp repair of `lem:Invariance_lambda` (`eq:invariance_sigma`)**: assuming all diagonal
entries of `σ` are nonzero and have pairwise distinct absolute values (`|σ i| ≠ |σ j|` for
`i ≠ j`), `Q ∈ ig(skewDiagBlock σ)` if and only if `Q = rotDiagBlock Φ` for some `Φ : ι → ℝ`. -/
theorem mem_invarianceGroup_skewDiagBlock_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ι → ℝ} (hσ_ne : ∀ i : ι, σ i ≠ 0) (hσ_abs : Function.Injective (fun i ↦ |σ i|))
    {Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} :
    Q ∈ invarianceGroup (skewDiagBlock σ) ↔ ∃ Φ : ι → ℝ, Q = rotDiagBlock Φ := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · rcases mem_invarianceGroup_iff_commute.mp hQ with ⟨hQ_orth, hcomm⟩
    have hQTQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' _ _).mp hQ_orth
    let A := Q.toBlocks₁₁
    let C := Q.toBlocks₁₂
    let B := Q.toBlocks₂₁
    let D := Q.toBlocks₂₂
    have hQblk : Q = fromBlocks A C B D := Q.fromBlocks_toBlocks.symm
    have hcomm_blk : fromBlocks A C B D * fromBlocks 0 (-diagonal σ) (diagonal σ) 0 =
        fromBlocks 0 (-diagonal σ) (diagonal σ) 0 * fromBlocks A C B D := by
      simpa [← hQblk, skewDiagBlock_def] using hcomm.eq
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add,
      Matrix.zero_mul, Matrix.neg_mul, fromBlocks_inj] at hcomm_blk
    rcases hcomm_blk with ⟨hCB, hAD, hDA, hBC⟩
    have hAD' : A * diagonal σ = diagonal σ * D := neg_inj.mp hAD
    have hBC' : B * diagonal σ = -(diagonal σ * C) := neg_eq_iff_eq_neg.mp hBC
    have hA_sq : A * diagonal (fun i ↦ σ i ^ 2) = diagonal (fun i ↦ σ i ^ 2) * A := by
      calc A * diagonal (fun i ↦ σ i ^ 2)
          = (A * diagonal σ) * diagonal σ := by
            rw [Matrix.mul_assoc, diagonal_mul_diagonal]
            congr 1; ext i; simp [pow_two]
        _ = diagonal σ * (D * diagonal σ) := by rw [hAD', Matrix.mul_assoc]
        _ = (diagonal σ * diagonal σ) * A := by rw [hDA, ← Matrix.mul_assoc]
        _ = diagonal (fun i ↦ σ i ^ 2) * A := by
            rw [diagonal_mul_diagonal]
            congr 1; ext i; simp [pow_two]
    have hB_sq : B * diagonal (fun i ↦ σ i ^ 2) = diagonal (fun i ↦ σ i ^ 2) * B := by
      calc B * diagonal (fun i ↦ σ i ^ 2)
          = (B * diagonal σ) * diagonal σ := by
            rw [Matrix.mul_assoc, diagonal_mul_diagonal]
            congr 1; ext i; simp [pow_two]
        _ = -(diagonal σ * C) * diagonal σ := by rw [hBC']
        _ = -(diagonal σ * (C * diagonal σ)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
        _ = (diagonal σ * diagonal σ) * B := by
            rw [hCB, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
        _ = diagonal (fun i ↦ σ i ^ 2) * B := by
            rw [diagonal_mul_diagonal]
            congr 1; ext i; simp [pow_two]
    have off_zero : ∀ M : Matrix ι ι ℝ,
        M * diagonal (fun i ↦ σ i ^ 2) = diagonal (fun i ↦ σ i ^ 2) * M →
        ∀ i j : ι, i ≠ j → M i j = 0 := by
      intro M hM i j hij
      have he := congrFun (congrFun hM i) j
      simp only [mul_diagonal, diagonal_mul] at he
      have hsq_ne : σ j ^ 2 ≠ σ i ^ 2 := fun hsq ↦ by
        rw [← sq_abs (σ j), ← sq_abs (σ i)] at hsq
        have habs : |σ j| = |σ i| :=
          (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq
        exact hij (hσ_abs habs).symm
      exact mul_left_cancel₀ (sub_ne_zero.mpr hsq_ne) (by linarith)
    have hA_off : ∀ i j, i ≠ j → A i j = 0 := off_zero A hA_sq
    have hB_off : ∀ i j, i ≠ j → B i j = 0 := off_zero B hB_sq
    have hD_off : ∀ i j, i ≠ j → D i j = 0 := by
      intro i j hij
      have h1 := congrFun (congrFun hDA i) j
      simp only [mul_diagonal, diagonal_mul, hA_off i j hij, mul_zero] at h1
      exact mul_right_cancel₀ (hσ_ne j) (by simpa using h1)
    have hC_off : ∀ i j, i ≠ j → C i j = 0 := by
      intro i j hij
      have h1 := congrFun (congrFun hCB i) j
      simp only [mul_diagonal, diagonal_mul, Matrix.neg_apply, hB_off i j hij, mul_zero,
        neg_zero] at h1
      exact mul_right_cancel₀ (hσ_ne j) (by simpa using h1)
    have hAD_diag : ∀ i, A i i = D i i := fun i ↦ by
      have h1 := congrFun (congrFun hAD' i) i
      simp only [mul_diagonal, diagonal_mul] at h1
      exact mul_right_cancel₀ (hσ_ne i) (by linarith)
    have hBC_diag : ∀ i, B i i = -C i i := fun i ↦ by
      have h1 := congrFun (congrFun hCB i) i
      simp only [mul_diagonal, diagonal_mul, Matrix.neg_apply] at h1
      exact mul_right_cancel₀ (hσ_ne i) (by linarith)
    have hunit : ∀ i : ι, A i i ^ 2 + B i i ^ 2 = 1 := fun i ↦ by
      have h0 := congrFun (congrFun hQTQ (Sum.inl i)) (Sum.inl i)
      simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, one_apply_eq] at h0
      have hQ_A : ∀ k, Q (Sum.inl k) (Sum.inl i) = A k i := fun _ ↦ rfl
      have hQ_B : ∀ k, Q (Sum.inr k) (Sum.inl i) = B k i := fun _ ↦ rfl
      simp only [hQ_A, hQ_B] at h0
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by rw [hA_off k i hki, mul_zero]) (by simp),
        Finset.sum_eq_single i (fun k _ hki ↦ by rw [hB_off k i hki, mul_zero]) (by simp)] at h0
      linarith [sq (A i i), sq (B i i)]
    choose Φ hΦ_cos hΦ_sin using fun i ↦ exists_cos_sin_of_sq_add_sq_eq_one (hunit i)
    refine ⟨Φ, ?_⟩
    rw [hQblk]
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [diagonal_apply_eq, hΦ_cos i]
      · simp [diagonal_apply_ne _ hij, hA_off i j hij]
    · by_cases hij : i = j
      · subst hij
        have hCii : C i i = -Real.sin (Φ i) := by linarith [hBC_diag i, hΦ_sin i]
        simp [diagonal_apply_eq, hCii]
      · simp [diagonal_apply_ne _ hij, hC_off i j hij]
    · by_cases hij : i = j
      · subst hij; simp [diagonal_apply_eq, hΦ_sin i]
      · simp [diagonal_apply_ne _ hij, hB_off i j hij]
    · by_cases hij : i = j
      · subst hij; simp [diagonal_apply_eq, ← hAD_diag i, hΦ_cos i]
      · simp [diagonal_apply_ne _ hij, hD_off i j hij]
  · rintro ⟨Φ, rfl⟩
    refine mem_invarianceGroup_iff_commute.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr ?_, ?_⟩
    · ext (i | i) (j | j) <;>
        simp [rotDiagBlock_def, fromBlocks_transpose, fromBlocks_multiply,
          diagonal_mul_diagonal, Matrix.one_apply] <;>
        by_cases hij : i = j <;> simp [hij, mul_comm] <;>
        nlinarith [Real.cos_sq_add_sin_sq (Φ j)]
    · change rotDiagBlock Φ * skewDiagBlock σ = skewDiagBlock σ * rotDiagBlock Φ
      ext (i | i) (j | j) <;>
        simp [rotDiagBlock_def, skewDiagBlock_def, fromBlocks_multiply,
          diagonal_mul_diagonal] <;>
        by_cases hij : i = j <;> simp [hij, mul_comm]

/-- Ortho-symplectic invariance group characterization (`lem:invariance_Im`, `eq:invariance`):
`Q ∈ ig([[0, -I_m], [I_m, 0]])` if and only if `Q ∈ O(2m)` with `Q.toBlocks₁₁ = Q.toBlocks₂₂` and
`Q.toBlocks₂₁ = -Q.toBlocks₁₂`. -/
theorem mem_invarianceGroup_symplecticJ_iff {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    Q ∈ invarianceGroup (fromBlocks 0 (-1) 1 0) ↔
      Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧
        Q.toBlocks₁₁ = Q.toBlocks₂₂ ∧ Q.toBlocks₂₁ = -Q.toBlocks₁₂ := by
  rw [mem_invarianceGroup_iff_commute]
  refine and_congr_right fun _ ↦ ?_
  have hQ_blk : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₁ Q.toBlocks₂₂ :=
    Q.fromBlocks_toBlocks.symm
  change Q * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * Q ↔ _
  conv_lhs => rw [hQ_blk]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, add_zero,
    zero_add, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, fromBlocks_inj]
  exact ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨neg_inj.mp h2, neg_eq_iff_eq_neg.mp h1.symm⟩,
    fun ⟨h11, h21⟩ ↦ ⟨by rw [h21, neg_neg], by rw [h11], h11.symm, by rw [h21, neg_neg]⟩⟩

/-- Scaled version of `lem:invariance_Im` for nonzero `σ`: `Q ∈ ig(σ • [[0, -I_m], [I_m, 0]])`
iff `Q ∈ O(2m)` with `Q.toBlocks₁₁ = Q.toBlocks₂₂` and `Q.toBlocks₂₁ = -Q.toBlocks₁₂`. -/
theorem mem_invarianceGroup_smul_symplecticJ_iff {m : Type*} [Fintype m] [DecidableEq m]
    {σ : ℝ} (hσ : σ ≠ 0) {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    Q ∈ invarianceGroup (σ • fromBlocks 0 (-1) 1 0) ↔
      Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧
        Q.toBlocks₁₁ = Q.toBlocks₂₂ ∧ Q.toBlocks₂₁ = -Q.toBlocks₁₂ := by
  rw [← mem_invarianceGroup_symplecticJ_iff]
  simp only [mem_invarianceGroup_iff, Matrix.mul_smul, Matrix.smul_mul]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ smul_right_injective _ hσ h, fun h ↦ by rw [h]⟩

end InvarianceGroups

/-! ### 3. Distance to the Orthogonal Group (`eq:dist_to_orthogonality`, `lem:ortho_measures`) -/

section DistToOrthogonal

open scoped Matrix.Norms.Frobenius

/-- Frobenius distance `d_{O(n)}(V) = inf_{Q ∈ O(n)} ‖Q - V‖_F` (`eq:dist_to_orthogonality`). -/
def distToOrthogonal {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) : ℝ :=
  Metric.infDist V (orthogonalGroup n ℝ : Set (Matrix n n ℝ))

theorem distToOrthogonal_def {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) :
    distToOrthogonal V = Metric.infDist V (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by rfl

@[simp]
theorem distToOrthogonal_nonneg {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) :
    0 ≤ distToOrthogonal V := Metric.infDist_nonneg

@[simp]
theorem distToOrthogonal_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) :
    distToOrthogonal Q = 0 :=
  Metric.infDist_zero_of_mem hQ

theorem distToOrthogonal_le_norm_sub {n : Type*} [Fintype n] [DecidableEq n]
    {V Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) :
    distToOrthogonal V ≤ ‖V - Q‖ := by
  simpa [distToOrthogonal_def, dist_eq_norm] using Metric.infDist_le_dist_of_mem hQ

/-- Compactness of `Matrix.orthogonalGroup n ℝ` yields a closest orthogonal matrix attaining
`distToOrthogonal V`. -/
theorem exists_mem_orthogonalGroup_dist_eq {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) :
    ∃ Q ∈ orthogonalGroup n ℝ, ‖Q - V‖ = distToOrthogonal V := by
  have hst : (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) = stiefelMatrixSet n n := by
    ext Q; rw [SetLike.mem_coe, mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
      mem_orthogonalGroup_iff']
  have hne : (orthogonalGroup n ℝ : Set (Matrix n n ℝ)).Nonempty := ⟨1, one_mem _⟩
  have hcomp : IsCompact (orthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
    rw [hst]; exact isCompact_stiefelMatrixSet n n
  rcases NormedSpace.isProximinal_iff.mp (hcomp.isProximinal hne) V with ⟨Q, hQ_mem, hQ_dist⟩
  exact ⟨Q, hQ_mem, by simpa [dist_eq_norm, norm_sub_rev, distToOrthogonal_def] using hQ_dist⟩

private lemma frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_transpose, trace_mul_comm]

private lemma frobenius_norm_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hA : ‖A‖ ^ 2 = ∑ i : m, ∑ p : n, A i p ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
    rw [Finset.sum_comm]
  have hB : ‖B‖ ^ 2 = ∑ p : n, ∑ j : k, B p j ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
    rw [Finset.sum_comm]
  have hAB : ‖A * B‖ ^ 2 = ∑ i : m, ∑ j : k, (∑ p : n, A i p * B p j) ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
    rw [Finset.sum_comm]
  rw [hAB, mul_pow, hA, hB]
  calc ∑ i : m, ∑ j : k, (∑ p : n, A i p * B p j) ^ 2
      ≤ ∑ i : m, ∑ j : k, (∑ p : n, A i p ^ 2) * (∑ p : n, B p j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ A i p) (fun p ↦ B p j)
    _ = (∑ i : m, ∑ p : n, A i p ^ 2) * (∑ j : k, ∑ p : n, B p j ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = (∑ i : m, ∑ p : n, A i p ^ 2) * (∑ p : n, ∑ j : k, B p j ^ 2) := by
        congr 1
        rw [Finset.sum_comm]

private lemma frobenius_norm_orthogonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (A : Matrix n n ℝ) :
    ‖U * A‖ = ‖A‖ :=
  frobenius_norm_unitary_mul (𝕜 := ℝ) ⟨U, hU⟩ A

private lemma frobenius_norm_mul_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) :
    ‖A * V‖ = ‖A‖ :=
  frobenius_norm_mul_unitary (𝕜 := ℝ) A ⟨V, hV⟩

/-- Lower bound of `lem:ortho_measures`: `d_{O(n)}(Q) ≤ ‖Qᵀ * Q - 1‖_F`. -/
theorem distToOrthogonal_le_norm_transpose_mul_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) :
    distToOrthogonal Q ≤ ‖Qᵀ * Q - 1‖ := by
  obtain ⟨U, V, σ, hU, hV, hσ, hQ⟩ := exists_real_svd Q
  have hU_mem : U ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff' _ _).mpr hU
  have hV_mem : V ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff' _ _).mpr hV
  have hVT_mem : Vᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact hV
  have hUVT_mem : U * Vᵀ ∈ orthogonalGroup n ℝ := mul_mem hU_mem hVT_mem
  have h_le : distToOrthogonal Q ≤ ‖Q - U * Vᵀ‖ := distToOrthogonal_le_norm_sub hUVT_mem
  have hdiff : Q - U * Vᵀ = U * diagonal (fun i ↦ σ i - 1) * Vᵀ := by
    rw [hQ]
    calc U * diagonal σ * Vᵀ - U * Vᵀ
        = U * diagonal σ * Vᵀ - U * (1 : Matrix n n ℝ) * Vᵀ := by rw [Matrix.mul_one]
      _ = U * (diagonal σ - 1) * Vᵀ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * diagonal (fun i ↦ σ i - 1) * Vᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hgram : Qᵀ * Q - 1 = V * diagonal (fun i ↦ σ i ^ 2 - 1) * Vᵀ := by
    have hVVT : V * Vᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV_mem
    rw [hQ, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    calc V * (diagonal σ * Uᵀ) * (U * diagonal σ * Vᵀ) - 1
        = V * diagonal σ * (Uᵀ * U) * diagonal σ * Vᵀ - V * (1 : Matrix n n ℝ) * Vᵀ := by
          simp only [Matrix.mul_assoc, Matrix.mul_one, hVVT]
      _ = V * (diagonal σ * diagonal σ - 1) * Vᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i ↦ σ i ^ 2 - 1) * Vᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hn1 : ‖Q - U * Vᵀ‖ ^ 2 = ∑ i : n, (σ i - 1) ^ 2 := by
    rw [hdiff, frobenius_norm_mul_orthogonal _ hVT_mem,
      frobenius_norm_orthogonal_mul hU_mem, frobenius_norm_sq_eq_trace_transpose_mul_self,
      diagonal_transpose, diagonal_mul_diagonal, Matrix.trace]
    simp [sq]
  have hn2 : ‖Qᵀ * Q - 1‖ ^ 2 = ∑ i : n, (σ i ^ 2 - 1) ^ 2 := by
    rw [hgram, frobenius_norm_mul_orthogonal _ hVT_mem,
      frobenius_norm_orthogonal_mul hV_mem, frobenius_norm_sq_eq_trace_transpose_mul_self,
      diagonal_transpose, diagonal_mul_diagonal, Matrix.trace]
    simp [sq]
  have hsq : ‖Q - U * Vᵀ‖ ^ 2 ≤ ‖Qᵀ * Q - 1‖ ^ 2 := by
    rw [hn1, hn2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnonneg : 0 ≤ σ i := hσ i
    have hmul : (σ i - 1) ^ 2 * (1 - (σ i + 1) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
    linarith [show (σ i ^ 2 - 1) ^ 2 - (σ i - 1) ^ 2 =
      -((σ i - 1) ^ 2 * (1 - (σ i + 1) ^ 2)) by ring]
  exact h_le.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

/-- Upper bound of `lem:ortho_measures`: `‖Qᵀ * Q - 1‖_F ≤ 2 * d_{O(n)}(Q) + d_{O(n)}(Q)^2`. -/
theorem norm_transpose_mul_sub_one_le_distToOrthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) :
    ‖Qᵀ * Q - 1‖ ≤ 2 * distToOrthogonal Q + distToOrthogonal Q ^ 2 := by
  obtain ⟨R, hR_mem, hR_dist⟩ := exists_mem_orthogonalGroup_dist_eq Q
  let D : Matrix n n ℝ := Q - R
  have hQ_eq : Q = D + R := by simp [D]
  have hRTR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).mp hR_mem
  have hRT_mem : Rᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact hRTR
  have hexp : Qᵀ * Q - 1 = Dᵀ * R + Rᵀ * D + Dᵀ * D := by
    rw [hQ_eq, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hRTR]
    abel
  have hD_norm : ‖D‖ = distToOrthogonal Q := by
    simpa [D, norm_sub_rev] using hR_dist
  have h1 : ‖Dᵀ * R‖ = distToOrthogonal Q := by
    rw [frobenius_norm_mul_orthogonal Dᵀ hR_mem, frobenius_norm_transpose, hD_norm]
  have h2 : ‖Rᵀ * D‖ = distToOrthogonal Q := by
    rw [frobenius_norm_orthogonal_mul hRT_mem D, hD_norm]
  have h3 : ‖Dᵀ * D‖ ≤ distToOrthogonal Q ^ 2 := by
    calc ‖Dᵀ * D‖ ≤ ‖Dᵀ‖ * ‖D‖ := frobenius_norm_mul_le Dᵀ D
      _ = distToOrthogonal Q ^ 2 := by rw [frobenius_norm_transpose, hD_norm, sq]
  calc ‖Qᵀ * Q - 1‖ = ‖Dᵀ * R + Rᵀ * D + Dᵀ * D‖ := by rw [hexp]
    _ ≤ ‖Dᵀ * R + Rᵀ * D‖ + ‖Dᵀ * D‖ := norm_add_le _ _
    _ ≤ ‖Dᵀ * R‖ + ‖Rᵀ * D‖ + ‖Dᵀ * D‖ := by linarith [norm_add_le (Dᵀ * R) (Rᵀ * D)]
    _ ≤ distToOrthogonal Q + distToOrthogonal Q + distToOrthogonal Q ^ 2 := by linarith [h1, h2, h3]
    _ = 2 * distToOrthogonal Q + distToOrthogonal Q ^ 2 := by ring

end DistToOrthogonal

/-! ### 4. Even-Odd Permutation and Bidiagonal Reduction (`§2.4`) -/

section EvenOddPermutation

/-- Index equivalence `Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n` mapping `Sum.inl j ↦ 2 * j`
(the 1-based odd / 0-based even entries) and `Sum.inr i ↦ 2 * i + 1` (the 1-based even /
0-based odd entries), matching Definition 2.4 (`P_eo`). -/
def evenOddEquiv (n : ℕ) : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun i ↦ ⟨2 * i.1 + 1, by omega⟩)
  invFun k := if h : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by
    rcases x with j | i
    · simp [show (2 * j.1) % 2 = 0 by omega, show (2 * j.1) / 2 = j.1 by omega]
    · simp [show (2 * i.1 + 1) / 2 = i.1 by omega]
  right_inv k := by
    dsimp; split_ifs with h
    · ext; simp; omega
    · ext; simp; omega

theorem evenOddEquiv_inl {n : ℕ} (j : Fin ((n + 1) / 2)) :
    evenOddEquiv n (Sum.inl j) = ⟨2 * j.1, by omega⟩ := by rfl

theorem evenOddEquiv_inr {n : ℕ} (i : Fin (n / 2)) :
    evenOddEquiv n (Sum.inr i) = ⟨2 * i.1 + 1, by omega⟩ := by rfl

/-- Even-odd permutation matrix `P_eo : Matrix (Fin n) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ`
(`§2.4`). -/
def evenOddPerm (n : ℕ) : Matrix (Fin n) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
  Matrix.of fun r c ↦ if r = evenOddEquiv n c then 1 else 0

theorem evenOddPerm_def (n : ℕ) :
    evenOddPerm n = Matrix.of fun r c ↦ if r = evenOddEquiv n c then 1 else 0 := by rfl

@[simp]
theorem evenOddPerm_apply (n : ℕ) (r : Fin n) (c : Fin ((n + 1) / 2) ⊕ Fin (n / 2)) :
    evenOddPerm n r c = if r = evenOddEquiv n c then 1 else 0 := by rfl

@[simp]
theorem transpose_evenOddPerm_mul_self (n : ℕ) :
    (evenOddPerm n)ᵀ * evenOddPerm n = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, transpose_apply, evenOddPerm_apply, Matrix.one_apply]
  have h : ∑ r : Fin n, (if r = evenOddEquiv n c₁ then (1 : ℝ) else 0) *
      (if r = evenOddEquiv n c₂ then 1 else 0) =
      if evenOddEquiv n c₁ = evenOddEquiv n c₂ then 1 else 0 := by
    rw [Finset.sum_eq_single (evenOddEquiv n c₁)]
    · by_cases heq : evenOddEquiv n c₁ = evenOddEquiv n c₂ <;> simp [heq]
    · intro r _ hr; simp [hr]
    · simp
  rw [h]
  by_cases hc : c₁ = c₂
  · subst hc; simp
  · have hne : evenOddEquiv n c₁ ≠ evenOddEquiv n c₂ :=
      fun heq ↦ hc ((evenOddEquiv n).injective heq)
    simp [hc, hne]

@[simp]
theorem evenOddPerm_mul_transpose (n : ℕ) :
    evenOddPerm n * (evenOddPerm n)ᵀ = 1 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, transpose_apply, evenOddPerm_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((evenOddEquiv n).symm r₁)]
  · simp [eq_comm]
  · intro c _ hc
    have hne : r₁ ≠ evenOddEquiv n c := fun heq ↦ hc ((evenOddEquiv n).symm_apply_eq.mpr heq).symm
    simp [hne]
  · simp

/-- Action of `evenOddPerm n` on row vectors (`§2.4` Definition). -/
theorem vecMul_evenOddPerm {n : ℕ} (a : Fin n → ℝ) :
    vecMul a (evenOddPerm n) =
      Sum.elim (fun j : Fin ((n + 1) / 2) ↦ a ⟨2 * j.1, by omega⟩)
        (fun i : Fin (n / 2) ↦ a ⟨2 * i.1 + 1, by omega⟩) := by
  ext (j | i) <;>
    simp [vecMul, dotProduct, evenOddPerm_apply, evenOddEquiv_inl, evenOddEquiv_inr]

/-- Reduction of any skew-symmetric tridiagonal matrix `T : Matrix (Fin n) (Fin n) ℝ` via
`P_eoᵀ * T * P_eo = [[0, -Bᵀ], [B, 0]]` with `B : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ`
upper bidiagonal (`prop:even_odd_T`, `eq:even_odd`). -/
theorem evenOddPerm_conj_skewTridiagonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT_skew : Tᵀ = -T) (hT_tri : T.IsTridiagonal) :
    ∃ B : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ,
      B.IsUpperBidiagonal ∧
      (evenOddPerm n)ᵀ * T * evenOddPerm n = fromBlocks 0 (-Bᵀ) B 0 := by
  let B : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ :=
    Matrix.of fun i j ↦ T (evenOddEquiv n (Sum.inr i)) (evenOddEquiv n (Sum.inl j))
  have hB : B.IsUpperBidiagonal := by
    rw [isUpperBidiagonal_iff]
    intro i j ⟨hne0, hne1⟩
    simp only [B, Matrix.of_apply, evenOddEquiv_inr, evenOddEquiv_inl]
    apply hT_tri
    dsimp; omega
  have hdiag : ∀ k : Fin n, T k k = 0 := fun k ↦ by
    have hk := congrFun (congrFun hT_skew k) k
    simp only [transpose_apply, Matrix.neg_apply] at hk
    linarith
  have hconj : ∀ c₁ c₂,
      ((evenOddPerm n)ᵀ * T * evenOddPerm n) c₁ c₂ =
        T (evenOddEquiv n c₁) (evenOddEquiv n c₂) := by
    intro c₁ c₂
    simp only [Matrix.mul_apply, transpose_apply, evenOddPerm_apply]
    rw [Finset.sum_eq_single (evenOddEquiv n c₂)]
    · rw [Finset.sum_eq_single (evenOddEquiv n c₁)]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    · intro s _ hs; simp [hs]
    · simp
  refine ⟨B, hB, ?_⟩
  ext (i | i) (j | j) <;> rw [hconj]
  · simp only [fromBlocks_apply₁₁, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; exact hdiag _
    · apply hT_tri
      simp only [evenOddEquiv_inl]
      omega
  · simp only [fromBlocks_apply₁₂, Matrix.neg_apply, transpose_apply, B, Matrix.of_apply]
    have hsk :=
      congrFun (congrFun hT_skew (evenOddEquiv n (Sum.inr j))) (evenOddEquiv n (Sum.inl i))
    simpa [transpose_apply, Matrix.neg_apply] using hsk
  · simp [B]
  · simp only [fromBlocks_apply₂₂, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; exact hdiag _
    · apply hT_tri
      simp only [evenOddEquiv_inr]
      omega

end EvenOddPermutation

end Papers.arxiv_2410_12421
