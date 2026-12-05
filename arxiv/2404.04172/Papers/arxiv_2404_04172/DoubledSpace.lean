module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.AreaLaw
public import Papers.arxiv_2404_04172.ClusterLemma

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Analysis.Matrix.SchattenNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Doubled-Space Lifts, Exponentials, Loewner Trace Bound, and Schatten Estimates

This module proves the doubled-Hilbert-space operator-norm bounds, exponential factorization,
correlation–trace representation, Loewner trace-exponential bound realizing the Golden–Thompson
step in SM Section `sec3` of `Thermal_area_main.tex`, and Schatten-1 trace-norm estimate from
Kim–Kuwahara–Saito (*Thermal Area Law in Long-Range Interacting Systems*, `arXiv:2404.04172v3`,
PRL 134, 020402 (2025)), using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».l2_opNorm_kronecker_one`, `l2_opNorm_one_kronecker`,
  `l2_opNorm_liftLeft_le`, `l2_opNorm_liftRight_le`, `l2_opNorm_liftPlus_le`,
  `l2_opNorm_liftMinus_le`: Kronecker and doubled-space lift operator-norm bounds.
- `Papers.«arxiv-2404.04172».exp_liftLeft`, `exp_liftRight`, `exp_liftPlus`: doubled-space
  exponential factorization `exp (liftPlus A) = exp A ⊗ₖ exp A`.
- `Papers.«arxiv-2404.04172».corFun_gibbsDensity_eq_trace_liftPlus_exp`,
  `corFun_gibbsDensity_zero_of_disjoint`: correlation–trace identity and `β = 0` vanishing.
- `Papers.«arxiv-2404.04172».isHermitian_le_smul_one_of_norm_le`,
  `re_trace_exp_liftPlus_sdiff_le`, `norm_trace_prod_exp_liftLeft_liftMinus_le`: Loewner
  trace-exponential bound and Schatten-1 trace-norm estimate.

## Source correspondence

`Thermal_area_main.tex` (`v3`, SM Section `sec3`):
- Doubled-space representation (Eq. `def_copy_op`): `exp_liftPlus`,
  `corFun_gibbsDensity_eq_trace_liftPlus_exp`.
- Complement exponential trace bound and Schatten trace-norm bound (`correlation_up_cluster`,
  `decomp_cl_and_cl-co`): `re_trace_exp_liftPlus_sdiff_le`,
  `norm_trace_prod_exp_liftLeft_liftMinus_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

/-! ### Section 1: Kronecker Norm Bounds and Exponential Factorization -/

section KroneckerAndExp

private lemma isHermitian_smul_real {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma l2_opNorm_kronecker_one_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) :
    ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  set T := (toEuclideanLin (𝕜 := ℂ) (m := m × n) (n := m × n)).trans
    LinearMap.toContinuousLinearMap (A ⊗ₖ (1 : Matrix n n ℂ))
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg A) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type_right]
  have hcol (j : n) :
      ∑ i : m, ‖(T v).ofLp (i, j)‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i' : m, ‖v.ofLp (i', j)‖ ^ 2 := by
    let w : EuclideanSpace ℂ m := WithLp.toLp 2 fun i' ↦ v.ofLp (i', j)
    let lhs : EuclideanSpace ℂ m := WithLp.toLp 2 fun i ↦ (T v).ofLp (i, j)
    have hmul : lhs = (EuclideanSpace.equiv m ℂ).symm (A *ᵥ w.ofLp) := by
      ext i
      change ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v.ofLp) (i, j) = (A *ᵥ w.ofLp) i
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [kroneckerMap_apply, w]
      · intro j' _ hj'; simp [kroneckerMap_apply, hj'.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hvec := A.l2_opNorm_mulVec w
    rw [← hmul] at hvec
    have hsq : ‖lhs‖ ^ 2 ≤ (‖A‖ * ‖w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg w))).mpr hvec
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    exact hsq
  calc ∑ j : n, ∑ i : m, ‖(T v).ofLp (i, j)‖ ^ 2
      ≤ ∑ j : n, ‖A‖ ^ 2 * ∑ i' : m, ‖v.ofLp (i', j)‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖A‖ ^ 2 * ∑ j : n, ∑ i' : m, ‖v.ofLp (i', j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm

private lemma l2_opNorm_one_kronecker_aux {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  set T := (toEuclideanLin (𝕜 := ℂ) (m := m × n) (n := m × n)).trans
    LinearMap.toContinuousLinearMap ((1 : Matrix m m ℂ) ⊗ₖ B)
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg B) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg v))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type]
  have hrow (i : m) :
      ∑ j : n, ‖(T v).ofLp (i, j)‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑ j' : n, ‖v.ofLp (i, j')‖ ^ 2 := by
    let w : EuclideanSpace ℂ n := WithLp.toLp 2 fun j' ↦ v.ofLp (i, j')
    let lhs : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (T v).ofLp (i, j)
    have hmul : lhs = (EuclideanSpace.equiv n ℂ).symm (B *ᵥ w.ofLp) := by
      ext j
      change (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ v.ofLp) (i, j) = (B *ᵥ w.ofLp) j
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [kroneckerMap_apply, w]
      · intro i' _ hi'; simp [kroneckerMap_apply, hi'.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hvec := B.l2_opNorm_mulVec w
    rw [← hmul] at hvec
    have hsq : ‖lhs‖ ^ 2 ≤ (‖B‖ * ‖w‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg w))).mpr hvec
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    exact hsq
  calc ∑ i : m, ∑ j : n, ‖(T v).ofLp (i, j)‖ ^ 2
      ≤ ∑ i : m, ‖B‖ ^ 2 * ∑ j' : n, ‖v.ofLp (i, j')‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ‖B‖ ^ 2 * ∑ i : m, ∑ j' : n, ‖v.ofLp (i, j')‖ ^ 2 := (Finset.mul_sum _ _ _).symm

/-- Operator norm bound for left Kronecker padding: `‖A ⊗ₖ 1‖ ≤ ‖A‖`. -/
theorem l2_opNorm_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) :
    ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ :=
  l2_opNorm_kronecker_one_aux A

/-- Operator norm bound for right Kronecker padding: `‖1 ⊗ₖ B‖ ≤ ‖B‖`. -/
theorem l2_opNorm_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ :=
  l2_opNorm_one_kronecker_aux B

/-- Doubled-space left-lift operator norm bound: `‖liftLeft A‖ ≤ ‖A‖`. -/
theorem l2_opNorm_liftLeft_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖liftLeft A‖ ≤ ‖A‖ := by
  rw [liftLeft_def]; exact l2_opNorm_kronecker_one A

/-- Doubled-space right-lift operator norm bound: `‖liftRight A‖ ≤ ‖A‖`. -/
theorem l2_opNorm_liftRight_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖liftRight A‖ ≤ ‖A‖ := by
  rw [liftRight_def]; exact l2_opNorm_one_kronecker A

/-- Doubled-space symmetric lift norm bound: `‖liftPlus A‖ ≤ 2 * ‖A‖`. -/
theorem l2_opNorm_liftPlus_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖liftPlus A‖ ≤ 2 * ‖A‖ := by
  rw [liftPlus_def]
  exact (norm_add_le _ _).trans (by linarith [l2_opNorm_liftLeft_le A, l2_opNorm_liftRight_le A])

/-- Doubled-space antisymmetric lift norm bound: `‖liftMinus A‖ ≤ 2 * ‖A‖`. -/
theorem l2_opNorm_liftMinus_le {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖liftMinus A‖ ≤ 2 * ‖A‖ := by
  rw [liftMinus_def]
  exact (norm_sub_le _ _).trans (by linarith [l2_opNorm_liftLeft_le A, l2_opNorm_liftRight_le A])

private lemma pow_liftLeft {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ∀ k : ℕ, (liftLeft A) ^ k = liftLeft (A ^ k)
  | 0 => by simp [liftLeft_def]
  | k + 1 => by
    rw [pow_succ, pow_liftLeft A k, pow_succ, liftLeft_def, liftLeft_def, liftLeft_def,
      ← Matrix.mul_kronecker_mul, one_mul]

private lemma pow_liftRight {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    ∀ k : ℕ, (liftRight A) ^ k = liftRight (A ^ k)
  | 0 => by simp [liftRight_def]
  | k + 1 => by
    rw [pow_succ, pow_liftRight A k, pow_succ, liftRight_def, liftRight_def, liftRight_def,
      ← Matrix.mul_kronecker_mul, one_mul]

/-- Exponential commutes with `liftLeft`: `exp (liftLeft A) = liftLeft (exp A)`. -/
theorem exp_liftLeft {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    NormedSpace.exp (liftLeft A) = liftLeft (NormedSpace.exp A) := by
  ext p q
  by_cases hpq : p.2 = q.2
  · conv_rhs => rw [liftLeft_def, kroneckerMap_apply, hpq, Matrix.one_apply_eq, mul_one]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (liftLeft A) A p q p.1 q.1 fun k ↦ by
      rw [pow_liftLeft, liftLeft_def, kroneckerMap_apply, hpq, Matrix.one_apply_eq, mul_one]
  · conv_rhs => rw [liftLeft_def, kroneckerMap_apply, Matrix.one_apply_ne hpq, mul_zero]
    have hsum := Matrix.exp_series_hasSum_exp_apply (liftLeft A) p q
    have hzero : ∀ k : ℕ, (k.factorial⁻¹ : ℚ) • (((liftLeft A) ^ k) p q) = 0 := fun k ↦ by
      rw [pow_liftLeft, liftLeft_def, kroneckerMap_apply, Matrix.one_apply_ne hpq, mul_zero,
        smul_zero]
    simp_rw [hzero] at hsum
    exact hsum.unique hasSum_zero

/-- Exponential commutes with `liftRight`: `exp (liftRight A) = liftRight (exp A)`. -/
theorem exp_liftRight {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    NormedSpace.exp (liftRight A) = liftRight (NormedSpace.exp A) := by
  ext p q
  by_cases hpq : p.1 = q.1
  · conv_rhs => rw [liftRight_def, kroneckerMap_apply, hpq, Matrix.one_apply_eq, one_mul]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (liftRight A) A p q p.2 q.2 fun k ↦ by
      rw [pow_liftRight, liftRight_def, kroneckerMap_apply, hpq, Matrix.one_apply_eq, one_mul]
  · conv_rhs => rw [liftRight_def, kroneckerMap_apply, Matrix.one_apply_ne hpq, zero_mul]
    have hsum := Matrix.exp_series_hasSum_exp_apply (liftRight A) p q
    have hzero : ∀ k : ℕ, (k.factorial⁻¹ : ℚ) • (((liftRight A) ^ k) p q) = 0 := fun k ↦ by
      rw [pow_liftRight, liftRight_def, kroneckerMap_apply, Matrix.one_apply_ne hpq, zero_mul,
        smul_zero]
    simp_rw [hzero] at hsum
    exact hsum.unique hasSum_zero

/-- Doubled-space exponential factorization:
`exp (liftPlus A) = exp A ⊗ₖ exp A`. -/
theorem exp_liftPlus {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {Λ : Finset L} (A : Matrix (Λ → S) (Λ → S) ℂ) :
    NormedSpace.exp (liftPlus A) = NormedSpace.exp A ⊗ₖ NormedSpace.exp A := by
  rw [liftPlus_def, Matrix.exp_add_of_commute _ _ (commute_liftLeft_liftRight A A),
    exp_liftLeft, exp_liftRight, liftLeft_def, liftRight_def, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one]

private lemma trace_eq_re_of_isHermitian {m : Type*} [Fintype m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    M.trace = (Complex.re M.trace : ℂ) := by
  have htr : star M.trace = M.trace := by
    rw [← Matrix.trace_conjTranspose, hM.eq]
  refine Complex.ext (by simp) ?_
  have him := congrArg Complex.im htr
  simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢
  linarith

/-- Doubled-space correlation–trace representation (SM Section `sec3` of `Thermal_area_main.tex`):
for Hermitian `H` on nonempty local spin space `S`, `corFun Λ (gibbsDensity H β⁻¹) OX OY` equals
`(re Tr(exp(-β H)))⁻² * Tr(exp(-β H^{(+)}) OX^{(0)} OY^{(1)})`. -/
theorem corFun_gibbsDensity_eq_trace_liftPlus_exp {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {Λ : Finset L}
    {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian) (β : ℝ)
    (OX OY : Matrix (Λ → S) (Λ → S) ℂ) :
    corFun Λ (Matrix.gibbsDensity H β⁻¹) OX OY =
      (((Complex.re (NormedSpace.exp (-((β : ℝ) • H))).trace) ^ 2 : ℝ) : ℂ)⁻¹ *
        (NormedSpace.exp (-((β : ℝ) • liftPlus H)) * liftLeft OX * liftMinus OY).trace := by
  let _ : NormedAlgebra ℝ (Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  set A : Matrix (Λ → S) (Λ → S) ℂ := -((β : ℝ) • H)
  set Z : ℝ := Complex.re (NormedSpace.exp A).trace
  have hA : A.IsHermitian := (isHermitian_smul_real hH β).neg
  have hExpA : (NormedSpace.exp A).IsHermitian := hA.exp
  have htrA : (NormedSpace.exp A).trace = (Z : ℂ) := trace_eq_re_of_isHermitian hExpA
  have hZ_ne : (Z : ℂ) ≠ 0 := by exact_mod_cast (Matrix.re_trace_exp_pos hA).ne'
  have hArg : -((β : ℝ) • liftPlus H) = liftPlus A := by
    ext p q
    simp [A, liftPlus_def, liftLeft_def, liftRight_def, kroneckerMap_apply]
    ring
  rw [hArg, exp_liftPlus]
  have hTrace :
      ((NormedSpace.exp A ⊗ₖ NormedSpace.exp A) * liftLeft OX * liftMinus OY).trace =
        (NormedSpace.exp A * OX * OY).trace * (Z : ℂ) -
          (NormedSpace.exp A * OX).trace * (NormedSpace.exp A * OY).trace := by
    rw [liftLeft_def, liftMinus_def, liftLeft_def, liftRight_def,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_sub,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_kronecker,
      Matrix.trace_kronecker, htrA]
  rw [hTrace, corFun_def, Matrix.gibbsDensity_def, inv_inv]
  change (Z⁻¹ • NormedSpace.exp A * OX * OY).trace -
      (Z⁻¹ • NormedSpace.exp A * OX).trace * (Z⁻¹ • NormedSpace.exp A * OY).trace =
    (((Z ^ 2 : ℝ) : ℂ)⁻¹) *
      ((NormedSpace.exp A * OX * OY).trace * (Z : ℂ) -
        (NormedSpace.exp A * OX).trace * (NormedSpace.exp A * OY).trace)
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  field_simp [hZ_ne]

/-- At `β = 0`, the Gibbs correlation between any disjoint local observables vanishes identically.
-/
theorem corFun_gibbsDensity_zero_of_disjoint {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {Λ X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hXY : Disjoint X Y) {H : Matrix (Λ → S) (Λ → S) ℂ} (hH : H.IsHermitian)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    corFun Λ (Matrix.gibbsDensity H (0 : ℝ)⁻¹)
      (inclusion hX OX) (inclusion hY OY) = 0 := by
  rw [corFun_gibbsDensity_eq_trace_liftPlus_exp hH 0]
  have h0 : -((0 : ℝ) • liftPlus H) = 0 := by simp
  rw [h0, NormedSpace.exp_zero, one_mul]
  have hcl := cluster_lemma_of_subset (Λ := Λ) (X := X) (Y := Y) (U₁ := X) (m := 0)
    (Z := Fin.elim0) hX hY (fun r ↦ Fin.elim0 r) OX OY (fun r ↦ Fin.elim0 r)
    Finset.Subset.rfl hXY.symm (fun r ↦ Fin.elim0 r)
  simp only [List.ofFn_zero, List.prod_nil, one_mul] at hcl
  rw [hcl, mul_zero]

end KroneckerAndExp

/-! ### Section 2: Loewner Trace-Exponential Bound and Schatten Trace-Norm Estimate -/

section LoewnerSchatten

/-- Spectrum-norm Loewner bound: any Hermitian matrix `M` with `‖M‖ ≤ c` satisfies
`M ≤ c • (1 : Matrix n n ℂ)`. -/
theorem isHermitian_le_smul_one_of_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {c : ℝ} (hc : ‖M‖ ≤ c) :
    M ≤ c • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff]
  have hfin := M.finite_real_spectrum
  have hcfc : c • (1 : Matrix n n ℂ) - M = cfc (fun x : ℝ ↦ c - x) M := by
    rw [cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
      cfc_const c M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
      cfc_id' ℝ M hM.isSelfAdjoint]
  rw [hcfc]
  refine Matrix.posSemidef_cfc_of_nonneg fun t ht ↦ ?_
  rw [hM.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  have hle : |hM.eigenvalues i| ≤ c := by
    calc |hM.eigenvalues i|
        ≤ ‖hM.eigenvalues‖ := norm_le_pi_norm hM.eigenvalues i
      _ = ‖M‖ := hM.l2_opNorm_eq_norm_eigenvalues.symm
      _ ≤ c := hc
  linarith [(abs_le.mp hle).2]

/-- Loewner trace-exponential bound for arbitrary excluded subsets `V` (matching the valid
Golden–Thompson step in SM Section `sec3` of `Thermal_area_main.tex` while accounting explicitly
for the excluded region `V`, which in the cluster expansion must be
`clusterSpan X f₁ = X ∪ V_{w_cl}`): for `0 ≤ β`, `0 ≤ g`, and `HasPowerLawDecay Φ Λ g α`,
`Re Tr(exp(-β H^{(+)}_{Λ \ V})) ≤ (Re Tr(exp(-β H)))^2 * exp(2 * β * g * |V|)`. -/
theorem re_trace_exp_liftPlus_sdiff_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ V : Finset (Site D)}
    {g α β : ℝ} (hg : 0 ≤ g) (hβ : 0 ≤ β) (hDecay : HasPowerLawDecay Φ Λ g α) :
    Complex.re (NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
        (Φ.localHamiltonian (Λ \ V)))))).trace ≤
      (Complex.re (NormedSpace.exp (-((β : ℝ) • Φ.localHamiltonian Λ))).trace) ^ 2 *
        Real.exp (2 * β * g * (V.card : ℝ)) := by
  let _ : NormedAlgebra ℝ (Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Λ → S) (Λ → S) ℂ) := Matrix.l2OpNormedAlgebraReal
  let H := Φ.localHamiltonian Λ
  let H_V := inclusion Finset.sdiff_subset (Φ.localHamiltonian (Λ \ V))
  let A : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ := -((β : ℝ) • liftPlus H_V)
  let c : ℝ := 2 * β * g * (V.card : ℝ)
  let B : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ :=
    -((β : ℝ) • liftPlus H) + c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ)
  have hH : H.IsHermitian := Φ.isHermitian_localHamiltonian Λ
  have hHV : H_V.IsHermitian :=
    ((Φ.isHermitian_localHamiltonian (Λ \ V)).isSelfAdjoint.map
      (inclusion Finset.sdiff_subset : _ →⋆ₐ[ℂ] _)).isHermitian
  have hA : A.IsHermitian := (isHermitian_smul_real (isHermitian_liftPlus hHV) β).neg
  have hDiff_herm : ((β : ℝ) • liftPlus (H - H_V)).IsHermitian :=
    isHermitian_smul_real (isHermitian_liftPlus (hH.sub hHV)) β
  have hDiff_norm : ‖(β : ℝ) • liftPlus (H - H_V)‖ ≤ c := by
    rw [norm_smul, Real.norm_of_nonneg hβ]
    calc β * ‖liftPlus (H - H_V)‖
        ≤ β * (2 * ‖H - H_V‖) := mul_le_mul_of_nonneg_left (l2_opNorm_liftPlus_le _) hβ
      _ = 2 * β * ‖boundaryInteraction Φ Λ V‖ := by
          rw [localHamiltonian_sub_sdiff]; ring
      _ ≤ 2 * β * (g * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (norm_boundaryInteraction_le_of_nonneg hg hDecay) (by positivity)
      _ = c := by ring
  have hAB : A ≤ B := by
    rw [Matrix.le_iff]
    have hBA : B - A = c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) -
        (β : ℝ) • liftPlus (H - H_V) := by
      ext p q
      simp [A, B, H, H_V, liftPlus_def, liftLeft_def, liftRight_def, kroneckerMap_apply]
      ring
    rw [hBA]
    exact Matrix.le_iff.mp (isHermitian_le_smul_one_of_norm_le hDiff_herm hDiff_norm)
  have hMono := Matrix.re_trace_exp_le_of_le hA hAB
  simp only [RCLike.re_eq_complex_re] at hMono
  have hComm : Commute (-((β : ℝ) • liftPlus H))
      (c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ)) :=
    (Commute.one_right _).smul_right c
  have hExpC : NormedSpace.exp
      (c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ)) =
      Real.exp c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) := by
    have h1 : c • (1 : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ) =
        algebraMap ℝ _ c := (Algebra.algebraMap_eq_smul_one c).symm
    rw [h1, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one]
  have hExpB : NormedSpace.exp B =
      Real.exp c • NormedSpace.exp (-((β : ℝ) • liftPlus H)) := by
    dsimp [B]
    rw [Matrix.exp_add_of_commute _ _ hComm, hExpC, mul_smul_comm, Matrix.mul_one]
  have hExpH : -((β : ℝ) • liftPlus H) = liftPlus (-((β : ℝ) • H)) := by
    ext p q
    simp [liftPlus_def, liftLeft_def, liftRight_def, kroneckerMap_apply]
    ring
  have hTrH : (NormedSpace.exp (-((β : ℝ) • liftPlus H))).trace =
      ((Complex.re (NormedSpace.exp (-((β : ℝ) • H))).trace) ^ 2 : ℝ) := by
    rw [hExpH, exp_liftPlus, Matrix.trace_kronecker, ← sq]
    have hHermExp : (NormedSpace.exp (-((β : ℝ) • H))).IsHermitian :=
      (isHermitian_smul_real hH β).neg.exp
    conv_lhs => rw [trace_eq_re_of_isHermitian hHermExp]
    rw [← Complex.ofReal_pow]
  rw [hExpB, Matrix.trace_smul, hTrH, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    at hMono
  exact hMono.trans_eq (mul_comm _ _)

/-- Schatten-1 trace-norm bound (`correlation_up_cluster` in SM Section `sec3` of
`Thermal_area_main.tex`) for a single cluster-expansion summand. -/
theorem norm_trace_prod_exp_liftLeft_liftMinus_le {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ X Y : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (P : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ)
    {K : Matrix ((Λ → S) × (Λ → S)) ((Λ → S) × (Λ → S)) ℂ} (hK : K.IsHermitian)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖(P * NormedSpace.exp K * liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace‖ ≤
      2 * ‖OX‖ * ‖OY‖ * ‖P‖ * Complex.re (NormedSpace.exp K).trace := by
  let A := liftLeft (inclusion hX OX)
  let B := liftMinus (inclusion hY OY)
  have htr : ‖(P * NormedSpace.exp K * A * B).trace‖ ≤
      Matrix.schattenNorm 1 (P * NormedSpace.exp K * A * B) :=
    Matrix.norm_trace_le_schattenNorm_one _
  have hs1 : Matrix.schattenNorm 1 (P * NormedSpace.exp K * A * B) ≤
      Matrix.schattenNorm 1 (P * NormedSpace.exp K * A) * ‖B‖ :=
    Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one _ _
  have hs2 : Matrix.schattenNorm 1 (P * NormedSpace.exp K * A) ≤
      Matrix.schattenNorm 1 (P * NormedSpace.exp K) * ‖A‖ :=
    Matrix.schattenNorm_mul_le_mul_l2_opNorm zero_lt_one _ _
  have hs3 : Matrix.schattenNorm 1 (P * NormedSpace.exp K) ≤
      ‖P‖ * Matrix.schattenNorm 1 (NormedSpace.exp K) :=
    Matrix.schattenNorm_mul_le_l2_opNorm_mul zero_lt_one _ _
  have hS_exp : Matrix.schattenNorm 1 (NormedSpace.exp K) =
      Complex.re (NormedSpace.exp K).trace := by
    have h := Matrix.schattenNorm_exp_smul_eq hK (t := 1) zero_lt_one
    simpa only [div_one, one_smul, Real.rpow_one, RCLike.re_eq_complex_re] using h
  have hA : ‖A‖ ≤ ‖OX‖ := (l2_opNorm_liftLeft_le _).trans (l2_opNorm_inclusion_le hX OX)
  have hB : ‖B‖ ≤ 2 * ‖OY‖ :=
    (l2_opNorm_liftMinus_le _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_inclusion_le hY OY) zero_le_two)
  have hS_nn : 0 ≤ Matrix.schattenNorm 1 (NormedSpace.exp K) := Matrix.schattenNorm_nonneg 1 _
  calc ‖(P * NormedSpace.exp K * A * B).trace‖
      ≤ Matrix.schattenNorm 1 (P * NormedSpace.exp K * A) * ‖B‖ := htr.trans hs1
    _ ≤ (Matrix.schattenNorm 1 (P * NormedSpace.exp K) * ‖A‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)
    _ ≤ (‖P‖ * Matrix.schattenNorm 1 (NormedSpace.exp K) * ‖A‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs3 (norm_nonneg _)) (norm_nonneg _)
    _ ≤ (‖P‖ * Complex.re (NormedSpace.exp K).trace * ‖OX‖) * (2 * ‖OY‖) := by
        rw [hS_exp] at hS_nn ⊢
        gcongr
    _ = 2 * ‖OX‖ * ‖OY‖ * ‖P‖ * Complex.re (NormedSpace.exp K).trace := by ring

end LoewnerSchatten

end Papers.arxiv_2404_04172
