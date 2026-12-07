module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12611.MoccaAndSense

/-!
# Singular-Vector Nullspaces and Variational SENSE Equivalence

Variational characterizations of the regularized SENSE least-squares subproblem, Rayleigh-quotient
nullspace equivalences, and full-sampling diagonal reduction:

1. **Nullspace and singular vectors**: `rayleighNormSq`, equivalence of `A *ᵥ v = 0` and
   `(Aᴴ * A) *ᵥ v = 0` (Remark 3.3 item 1), kernel equality `ker_conjTranspose_mul_self`, and
   singular-value Rayleigh identity `rayleighNormSq_of_conjTranspose_mul_self_eigenvector`.
2. **Variational SENSE objectives**: `senseLeastSquaresObj`, generalized regularized objective
   `genSenseRegObj`, transform-domain $\ell^1$ penalty `transformL1Penalty` (Remark 3.3 item 6),
   equivalence `senseRegMatrix_mulVec_eq_iff_isMin_senseLeastSquaresObj` (Remark 3.3 item 5),
   and strict minimality under invertibility or $\beta > 0$.
3. **Full-sampling reduction**: diagonal normal-matrix identity `senseNormalMatrix_univ`,
   unit-normalized reduction `senseNormalMatrix_univ_of_coilSumSq_eq_one`, and closed-form
   solution `senseNormalMatrix_univ_solve` (Remark 3.3 item 4).

## Main declarations

- `Papers.«arxiv-2403.12611».rayleighNormSq`,
  `Papers.«arxiv-2403.12611».mulVec_eq_zero_iff_conjTranspose_mul_self_mulVec_eq_zero`,
  `Papers.«arxiv-2403.12611».ker_conjTranspose_mul_self`,
  `Papers.«arxiv-2403.12611».rayleighNormSq_of_conjTranspose_mul_self_eigenvector`.
- `Papers.«arxiv-2403.12611».senseLeastSquaresObj`,
  `Papers.«arxiv-2403.12611».genSenseRegObj`,
  `Papers.«arxiv-2403.12611».transformL1Penalty`,
  `Papers.«arxiv-2403.12611».genSenseRegObj_half_l2_eq`,
  `Papers.«arxiv-2403.12611».senseLeastSquaresObj_add`,
  `Papers.«arxiv-2403.12611».senseRegMatrix_mulVec_eq_iff_isMin_senseLeastSquaresObj`,
  `Papers.«arxiv-2403.12611».senseLeastSquaresObj_lt_of_isUnit`,
  `Papers.«arxiv-2403.12611».senseLeastSquaresObj_lt_of_pos`.
- `Papers.«arxiv-2403.12611».senseNormalMatrix_univ`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_univ_of_coilSumSq_eq_one`,
  `Papers.«arxiv-2403.12611».senseNormalMatrix_univ_solve`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 3.1: equations (`\label{minm}`), (`\label{lins}`),
  (`\label{riesig}`), and Remark 3.3 items 1, 4, 5, and 6 (`\label{mingen}`).
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2403_12611

private lemma norm_sq_eq_star_mul {z : ℂ} : (‖z‖ : ℂ) ^ 2 = star z * z := by
  rw [RCLike.star_def, RCLike.conj_mul]; rfl

/-! ### 1. Singular-Vector Nullspaces and Variational SENSE Equivalence -/

section VariationalSENSE

/-- Squared Euclidean norm $\|A v\|_2^2 = \sum_i |(A v)_i|^2$. -/
noncomputable def rayleighNormSq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) : ℝ :=
  ∑ i : α, ‖(A *ᵥ v) i‖ ^ 2

lemma rayleighNormSq_def {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    rayleighNormSq A v = ∑ i : α, ‖(A *ᵥ v) i‖ ^ 2 := by rfl

lemma rayleighNormSq_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) : 0 ≤ rayleighNormSq A v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing of `rayleighNormSq A v` characterizes the nullspace of `A`. -/
theorem rayleighNormSq_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) : rayleighNormSq A v = 0 ↔ A *ᵥ v = 0 := by
  rw [rayleighNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Complex inner product identity $v^* (A^* A v) = \|A v\|_2^2$. -/
theorem dotProduct_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = (rayleighNormSq A v : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    dotProduct, rayleighNormSq_def]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ norm_sq_eq_star_mul.symm

/-- Rayleigh identity $\mathrm{Re}(v^* (A^* A v)) = \|A v\|_2^2$. -/
theorem rayleighNormSq_eq_re_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    rayleighNormSq A v = RCLike.re (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)) := by
  rw [dotProduct_conjTranspose_mul_self]
  exact (RCLike.ofReal_re _).symm

/-- Remark 3.3(1): `A *ᵥ v = 0` holds if and only if `(Aᴴ * A) *ᵥ v = 0`. -/
theorem mulVec_eq_zero_iff_conjTranspose_mul_self_mulVec_eq_zero
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) (v : β → ℂ) :
    A *ᵥ v = 0 ↔ (Aᴴ * A) *ᵥ v = 0 := by
  rw [← (Matrix.posSemidef_conjTranspose_mul_self A).dotProduct_mulVec_zero_iff,
    dotProduct_conjTranspose_mul_self, Complex.ofReal_eq_zero, rayleighNormSq_eq_zero_iff]

/-- The kernel of $A^* A$ coincides with the kernel of $A$. -/
theorem ker_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) :
    LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (mulVec_eq_zero_iff_conjTranspose_mul_self_mulVec_eq_zero A v).symm

/-- Remark 3.3(1): an eigenvector of $A^* A$ for eigenvalue $\sigma^2$ satisfies
$\|A v\|_2^2 = \sigma^2 \|v\|_2^2$. -/
theorem rayleighNormSq_of_conjTranspose_mul_self_eigenvector
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℂ) (v : β → ℂ) (σ : ℝ)
    (heig : (Aᴴ * A) *ᵥ v = ((σ ^ 2 : ℝ) : ℂ) • v) :
    rayleighNormSq A v = σ ^ 2 * ∑ j : β, ‖v j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← dotProduct_conjTranspose_mul_self, heig, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 1
  rw [dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ norm_sq_eq_star_mul.symm

/-- Regularized multi-coil SENSE least-squares objective
$\sum_{j=0}^{N_c-1} \|\mathcal{P} y^{(j)} - \mathbf{B}^{(j)} w\|_2^2 + \beta \|w\|_2^2$. -/
noncomputable def senseLeastSquaresObj {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) : ℝ :=
  (∑ j : Fin Nc, ∑ ν : Grid2D N,
    ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2) +
    β * ∑ n : Grid2D N, ‖w n‖ ^ 2

lemma senseLeastSquaresObj_def {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    senseLeastSquaresObj β ΛP sTil yP w =
      (∑ j : Fin Nc, ∑ ν : Grid2D N,
        ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2) +
        β * ∑ n : Grid2D N, ‖w n‖ ^ 2 := by rfl

lemma senseLeastSquaresObj_nonneg {N Nc : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    0 ≤ senseLeastSquaresObj β ΛP sTil yP w :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Generalized regularized image reconstruction objective from Remark 3.3(6) (`\label{mingen}`):
$\sum_{j=0}^{N_c-1} \frac{1}{2} \|\mathcal{P} y^{(j)} - \mathbf{B}^{(j)} w\|_2^2 +
\lambda \Phi(w)$. -/
noncomputable def genSenseRegObj {N Nc : ℕ} (lam : ℝ) (Phi : (Grid2D N → ℂ) → ℝ)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) : ℝ :=
  (∑ j : Fin Nc, (1 / 2 : ℝ) * ∑ ν : Grid2D N,
    ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2) + lam * Phi w

lemma genSenseRegObj_def {N Nc : ℕ} (lam : ℝ) (Phi : (Grid2D N → ℂ) → ℝ)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    genSenseRegObj lam Phi ΛP sTil yP w =
      (∑ j : Fin Nc, (1 / 2 : ℝ) * ∑ ν : Grid2D N,
        ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ w) ν‖ ^ 2) +
        lam * Phi w := by rfl

/-- Transform-domain $\ell^1$ penalty $\Phi(w) = \|T w\|_1$ from Remark 3.3(6). -/
noncomputable def transformL1Penalty {ι : Type*} [Fintype ι] {N : ℕ}
    (T : Matrix ι (Grid2D N) ℂ) (w : Grid2D N → ℂ) : ℝ :=
  ∑ i : ι, ‖(T *ᵥ w) i‖

lemma transformL1Penalty_def {ι : Type*} [Fintype ι] {N : ℕ}
    (T : Matrix ι (Grid2D N) ℂ) (w : Grid2D N → ℂ) :
    transformL1Penalty T w = ∑ i : ι, ‖(T *ᵥ w) i‖ := by rfl

/-- Taking $\Phi(w) = \frac{1}{2} \|w\|_2^2$ and $\lambda = \beta$ recovers half of
`senseLeastSquaresObj`. -/
theorem genSenseRegObj_half_l2_eq {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (w : Grid2D N → ℂ) :
    2 * genSenseRegObj β (fun u ↦ (1 / 2 : ℝ) * ∑ n : Grid2D N, ‖u n‖ ^ 2) ΛP sTil yP w =
      senseLeastSquaresObj β ΛP sTil yP w := by
  rw [genSenseRegObj_def, senseLeastSquaresObj_def, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · ring

private lemma re_star_mul_self (z : ℂ) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
  rw [← norm_sq_eq_star_mul, ← Complex.ofReal_pow]; exact RCLike.ofReal_re _

private lemma complex_norm_sq_sub {a b : ℂ} :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * RCLike.re (star b * a) + ‖b‖ ^ 2 := by
  have hexp : star (a - b) * (a - b) =
      star a * a - (star b * a + star (star b * a)) + star b * b := by
    have hstar : star (star b * a) = star a * b := by rw [star_mul, star_star, mul_comm]
    rw [hstar, star_sub]; ring
  have hre := congrArg RCLike.re hexp
  rw [map_add, map_sub, map_add, re_star_mul_self, re_star_mul_self, re_star_mul_self] at hre
  have hconj : RCLike.re (star (star b * a)) = RCLike.re (star b * a) := by
    rw [RCLike.star_def]; exact Complex.conj_re _
  linarith

private lemma complex_norm_sq_add {a b : ℂ} :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (star b * a) + ‖b‖ ^ 2 := by
  have h := complex_norm_sq_sub (a := a) (b := -b)
  simp only [sub_neg_eq_add, star_neg, neg_mul, map_neg, norm_neg] at h
  linarith

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
  simp

private lemma re_dotProduct_senseRegMatrix_self {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil : Fin Nc → Grid2D N → ℂ) (h : Grid2D N → ℂ) :
    RCLike.re (star h ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ h)) =
      (∑ j : Fin Nc, ∑ ν : Grid2D N, ‖(senseCoilMatrix ΛP (sTil j) *ᵥ h) ν‖ ^ 2) +
        β * ∑ n : Grid2D N, ‖h n‖ ^ 2 := by
  rw [senseRegMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, senseNormalMatrix_mulVec, dotProduct_sum,
    map_add, map_sum, re_ofReal_mul_complex, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Pi.star_apply, re_star_mul_self]
  · congr 1
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Pi.star_apply, re_star_mul_self]

/-- Exact quadratic expansion of `senseLeastSquaresObj` around `u`. -/
theorem senseLeastSquaresObj_add {N Nc : ℕ} (β : ℝ) (ΛP : Finset (Grid2D N))
    (sTil yP : Fin Nc → Grid2D N → ℂ) (u h : Grid2D N → ℂ) :
    senseLeastSquaresObj β ΛP sTil yP (u + h) =
      senseLeastSquaresObj β ΛP sTil yP u +
        2 * RCLike.re (star h ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ u - senseRHS ΛP sTil yP)) +
        ((∑ j : Fin Nc, ∑ ν : Grid2D N, ‖(senseCoilMatrix ΛP (sTil j) *ᵥ h) ν‖ ^ 2) +
          β * ∑ n : Grid2D N, ‖h n‖ ^ 2) := by
  have hterm1 : (∑ j : Fin Nc, ∑ ν : Grid2D N,
      ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ (u + h)) ν‖ ^ 2) =
      (∑ j : Fin Nc, ∑ ν : Grid2D N,
        ‖(samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ u) ν‖ ^ 2) +
      2 * RCLike.re (star h ⬝ᵥ (senseNormalMatrix ΛP sTil *ᵥ u - senseRHS ΛP sTil yP)) +
      (∑ j : Fin Nc, ∑ ν : Grid2D N, ‖(senseCoilMatrix ΛP (sTil j) *ᵥ h) ν‖ ^ 2) := by
    have hsub : ∀ j ν,
        (samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ (u + h)) ν =
          (samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ u) ν -
            (senseCoilMatrix ΛP (sTil j) *ᵥ h) ν := fun j ν ↦ by
      simp only [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
    simp_rw [hsub, complex_norm_sq_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← map_sum]
    have hcross :
        (∑ j : Fin Nc, ∑ ν : Grid2D N,
          star ((senseCoilMatrix ΛP (sTil j) *ᵥ h) ν) *
            (samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ u) ν) =
          -(star h ⬝ᵥ (senseNormalMatrix ΛP sTil *ᵥ u - senseRHS ΛP sTil yP)) := by
      have hj : ∀ j : Fin Nc,
          (∑ ν : Grid2D N, star ((senseCoilMatrix ΛP (sTil j) *ᵥ h) ν) *
            (samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ u) ν) =
          -(star h ⬝ᵥ ((senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (senseCoilMatrix ΛP (sTil j) *ᵥ u) -
            (senseCoilMatrix ΛP (sTil j))ᴴ *ᵥ (samplingProj ΛP *ᵥ yP j))) := fun j ↦ by
        change star (senseCoilMatrix ΛP (sTil j) *ᵥ h) ⬝ᵥ
            (samplingProj ΛP *ᵥ yP j - senseCoilMatrix ΛP (sTil j) *ᵥ u) = _
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, ← neg_sub,
          dotProduct_neg]
      simp_rw [hj, Finset.sum_neg_distrib, ← dotProduct_sum, Finset.sum_sub_distrib,
        ← senseNormalMatrix_mulVec, ← senseRHS_def]
    rw [hcross, map_neg]; ring
  have hterm2 : β * (∑ n : Grid2D N, ‖(u + h) n‖ ^ 2) =
      β * (∑ n : Grid2D N, ‖u n‖ ^ 2) +
        2 * RCLike.re (star h ⬝ᵥ ((β : ℂ) • u)) +
        β * (∑ n : Grid2D N, ‖h n‖ ^ 2) := by
    have hsum : (∑ n : Grid2D N, ‖(u + h) n‖ ^ 2) =
        (∑ n : Grid2D N, ‖u n‖ ^ 2) + 2 * RCLike.re (star h ⬝ᵥ u) +
          (∑ n : Grid2D N, ‖h n‖ ^ 2) := by
      simp_rw [Pi.add_apply, complex_norm_sq_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← map_sum]
      congr 1
    rw [hsum, dotProduct_smul, smul_eq_mul, re_ofReal_mul_complex]
    ring
  rw [senseLeastSquaresObj_def, senseLeastSquaresObj_def, hterm1, hterm2]
  have hres :
      RCLike.re (star h ⬝ᵥ (senseNormalMatrix ΛP sTil *ᵥ u - senseRHS ΛP sTil yP)) +
        RCLike.re (star h ⬝ᵥ ((β : ℂ) • u)) =
      RCLike.re (star h ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ u - senseRHS ΛP sTil yP)) := by
    rw [← map_add, ← dotProduct_add, senseRegMatrix_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    congr 2; ext n; simp; ring
  linarith

/-- Variational characterization of the regularized SENSE normal equations (`\label{minm}`,
`\label{riesig}`, Remark 3.3(5)): for $\beta \ge 0$, `mSol` solves the normal system if and
only if it globally minimizes `senseLeastSquaresObj`. -/
theorem senseRegMatrix_mulVec_eq_iff_isMin_senseLeastSquaresObj {N Nc : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ)
    (mSol : Grid2D N → ℂ) :
    senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP ↔
      ∀ w : Grid2D N → ℂ,
        senseLeastSquaresObj β ΛP sTil yP mSol ≤ senseLeastSquaresObj β ΛP sTil yP w := by
  constructor
  · intro heq w
    have hsplit : w = mSol + (w - mSol) := (add_sub_cancel mSol w).symm
    rw [hsplit, senseLeastSquaresObj_add, heq, sub_self, dotProduct_zero, map_zero, mul_zero,
      add_zero]
    have hq : 0 ≤ (∑ j : Fin Nc, ∑ ν : Grid2D N,
        ‖(senseCoilMatrix ΛP (sTil j) *ᵥ (w - mSol)) ν‖ ^ 2) +
        β * ∑ n : Grid2D N, ‖(w - mSol) n‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    linarith
  · intro hmin
    let r := senseRegMatrix β ΛP sTil *ᵥ mSol - senseRHS ΛP sTil yP
    by_contra hne
    have hA_pos : 0 < ∑ n : Grid2D N, ‖r n‖ ^ 2 := by
      have hne0 : ∃ n, r n ≠ 0 := by
        by_contra hzero
        push Not at hzero
        exact hne (sub_eq_zero.mp (funext hzero))
      rcases hne0 with ⟨n₀, hn₀⟩
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨n₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hn₀)⟩
    let A : ℝ := ∑ n : Grid2D N, ‖r n‖ ^ 2
    let B : ℝ := (∑ j : Fin Nc, ∑ ν : Grid2D N, ‖(senseCoilMatrix ΛP (sTil j) *ᵥ r) ν‖ ^ 2) +
      β * ∑ n : Grid2D N, ‖r n‖ ^ 2
    have hB_nonneg : 0 ≤ B := add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    let t : ℝ := -A / (B + 1)
    have hle := hmin (mSol + (t : ℂ) • r)
    rw [senseLeastSquaresObj_add] at hle
    have hcross : RCLike.re (star ((t : ℂ) • r) ⬝ᵥ r) = t * A := by
      have hstar : star ((t : ℂ) • r) = (t : ℂ) • star r := by
        ext n; simp [RCLike.star_def, Complex.conj_ofReal]
      rw [hstar, smul_dotProduct, smul_eq_mul, re_ofReal_mul_complex]
      congr 1
      rw [dotProduct, map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [Pi.star_apply, re_star_mul_self]
    have hquad :
        (∑ j : Fin Nc, ∑ ν : Grid2D N, ‖(senseCoilMatrix ΛP (sTil j) *ᵥ ((t : ℂ) • r)) ν‖ ^ 2) +
          β * ∑ n : Grid2D N, ‖((t : ℂ) • r) n‖ ^ 2 = t ^ 2 * B := by
      simp_rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
      ring
    rw [hcross, hquad] at hle
    have hneg : 2 * t * A + t ^ 2 * B = -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by
      dsimp only [t]; field_simp [show B + 1 ≠ 0 by linarith]; ring
    have hneg_lt : -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by linarith))
      exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hA_pos) (by linarith))
    linarith

/-- Strict minimality in `senseLeastSquaresObj` whenever `senseRegMatrix` is invertible. -/
theorem senseLeastSquaresObj_lt_of_isUnit {N Nc : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) {mSol w : Grid2D N → ℂ}
    (hunit : IsUnit (senseRegMatrix β ΛP sTil))
    (hsol : senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP) (hne : w ≠ mSol) :
    senseLeastSquaresObj β ΛP sTil yP mSol < senseLeastSquaresObj β ΛP sTil yP w := by
  have hle := (senseRegMatrix_mulVec_eq_iff_isMin_senseLeastSquaresObj hβ ΛP sTil yP mSol).mp
    hsol w
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsplit : w = mSol + (w - mSol) := (add_sub_cancel mSol w).symm
  rw [hsplit, senseLeastSquaresObj_add, hsol, sub_self, dotProduct_zero, map_zero, mul_zero,
    add_zero, ← re_dotProduct_senseRegMatrix_self] at heq
  have hre0 : RCLike.re (star (w - mSol) ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ (w - mSol))) = 0 :=
    by linarith
  have hnonneg : (0 : ℂ) ≤ star (w - mSol) ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ (w - mSol)) :=
    (posSemidef_senseRegMatrix hβ ΛP sTil).dotProduct_mulVec_nonneg (w - mSol)
  have him0 : RCLike.im (star (w - mSol) ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ (w - mSol))) = 0 :=
    (Complex.le_def.mp hnonneg).2.symm
  have hdot : star (w - mSol) ⬝ᵥ (senseRegMatrix β ΛP sTil *ᵥ (w - mSol)) = 0 :=
    Complex.ext hre0 him0
  have hker := (posSemidef_senseRegMatrix hβ ΛP sTil).dotProduct_mulVec_zero_iff.mp hdot
  exact sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    (hker.trans (Matrix.mulVec_zero _).symm))

/-- Strict minimality in `senseLeastSquaresObj` for strictly positive $\beta > 0$. -/
theorem senseLeastSquaresObj_lt_of_pos {N Nc : ℕ} {β : ℝ} (hβ : 0 < β)
    (ΛP : Finset (Grid2D N)) (sTil yP : Fin Nc → Grid2D N → ℂ) {mSol w : Grid2D N → ℂ}
    (hsol : senseRegMatrix β ΛP sTil *ᵥ mSol = senseRHS ΛP sTil yP) (hne : w ≠ mSol) :
    senseLeastSquaresObj β ΛP sTil yP mSol < senseLeastSquaresObj β ΛP sTil yP w :=
  senseLeastSquaresObj_lt_of_isUnit hβ.le ΛP sTil yP (isUnit_senseRegMatrix hβ ΛP sTil) hsol hne

/-- Full-grid SENSE normal matrix identity (Remark 3.3(4)): for $\Lambda_P = \Lambda_N$,
$\sum_j (\mathbf{B}^{(j)})^* \mathbf{B}^{(j)} =
N^2 \mathrm{diag}(\sum_j |\tilde{s}_n^{(j)}|^2)$. -/
theorem senseNormalMatrix_univ {N Nc : ℕ} [NeZero N] (sTil : Fin Nc → Grid2D N → ℂ) :
    senseNormalMatrix (Finset.univ : Finset (Grid2D N)) sTil =
      ((N : ℂ) ^ 2) • Matrix.diagonal (fun n : Grid2D N ↦ (coilSumSq sTil n : ℂ)) := by
  rw [senseNormalMatrix_def]
  have hterm : ∀ j : Fin Nc,
      (senseCoilMatrix (Finset.univ : Finset (Grid2D N)) (sTil j))ᴴ *
        senseCoilMatrix (Finset.univ : Finset (Grid2D N)) (sTil j) =
      ((N : ℂ) ^ 2) • Matrix.diagonal (fun n : Grid2D N ↦ (‖sTil j n‖ ^ 2 : ℂ)) := fun j ↦ by
    rw [senseCoilMatrix_def, samplingProj_univ, Matrix.one_mul, Matrix.conjTranspose_mul,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (centeredDFT2D N)ᴴ (centeredDFT2D N),
      conjTranspose_centeredDFT2D_mul_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext n n'
    by_cases hnn : n = n'
    · subst hnn
      simp only [Pi.star_apply, Matrix.diagonal_apply_eq]
      exact norm_sq_eq_star_mul.symm
    · simp [hnn]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1; ext n n'
  rw [Matrix.sum_apply]
  by_cases hnn : n = n'
  · subst hnn; simp [coilSumSq_def]
  · simp [hnn]

/-- For full sampling $\Lambda_P = \Lambda_N$ and unit-normalized sensitivities, the unregularized
SENSE normal matrix equals $N^2 \mathbf{I}_{N^2}$. -/
theorem senseNormalMatrix_univ_of_coilSumSq_eq_one {N Nc : ℕ} [NeZero N]
    {sTil : Fin Nc → Grid2D N → ℂ} (hnorm : ∀ n, coilSumSq sTil n = 1) :
    senseNormalMatrix (Finset.univ : Finset (Grid2D N)) sTil = ((N : ℂ) ^ 2) • 1 := by
  rw [senseNormalMatrix_univ]
  congr 1; ext n n'
  by_cases hnn : n = n' <;> simp [hnn, hnorm, Matrix.one_apply]

/-- Remark 3.3(4): explicit closed-form solution for completely acquired $k$-space data
($\Lambda_P = \Lambda_N$) and unit-normalized coil sensitivities. -/
theorem senseNormalMatrix_univ_solve {N Nc : ℕ} [NeZero N]
    {sTil : Fin Nc → Grid2D N → ℂ} (hnorm : ∀ n, coilSumSq sTil n = 1)
    (yP : Fin Nc → Grid2D N → ℂ) :
    let mSol := ∑ j : Fin Nc, star (sTil j) * (centeredIDFT2D N *ᵥ yP j)
    mSol = ((N : ℂ) ^ 2)⁻¹ • senseRHS Finset.univ sTil yP ∧
      senseNormalMatrix Finset.univ sTil *ᵥ mSol = senseRHS Finset.univ sTil yP := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  intro mSol
  have hm : mSol = ((N : ℂ) ^ 2)⁻¹ • senseRHS Finset.univ sTil yP := by
    rw [senseRHS_eq_smul_sum_idft, samplingProj_univ, smul_smul, inv_mul_cancel₀ hN2, one_smul]
    simp only [mSol, Matrix.one_mulVec]
  refine ⟨hm, ?_⟩
  rw [senseNormalMatrix_univ_of_coilSumSq_eq_one hnorm, Matrix.smul_mulVec, Matrix.one_mulVec,
    hm, smul_smul, mul_inv_cancel₀ hN2, one_smul]

end VariationalSENSE

end Papers.arxiv_2403_12611
