module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerWirtinger
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Determinant Lemma, Euler's Theorem, Wirtinger Chain Rule, and Gradient $L^1$ Functional Equation

Foundational linear-algebraic and differential-calculus identities used in arXiv:2412.19778v1
(*"Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau
Hypersurfaces"*, Viktor Mirjanić and Challenger Mishra):

## Source correspondence (`arXiv:2412.19778v1`)

1. **Matrix Determinant Lemma and Sherman–Morrison Formula** (Appendix A.1, Lemma A.1):
   rank-one determinant and inverse updates `A + u vᵀ` and conjugate-transpose updates `A + u v†`.
2. **Euler's Homogeneous Function Theorem** (Appendix A.1, Lemma A.2):
   the Euler radial derivative identity for homogeneous multivariate polynomials and complex
   differentiable homogeneous functions, together with Cauchy–Riemann vanishing of `∂ / ∂Z̄ᵢ`.
3. **Second-Order Mixed Wirtinger Chain Rule** (Appendix E, `\label{sec:chain_rule}`, Lemma E.1,
   and Section 3.2): partial derivatives `realPartDeriv`, first- and second-order mixed Wirtinger
   chain rules for real-valued feature maps `g ∘ f`, and the Hermitian matrix formula for
   `i∂∂̄ (g ∘ f)`.
4. **Gradient $L^1$-Norm Functional Equation** (Section 5.2, Proposition 5.2,
   `\label{prop:sqrt_ansatz}`): explicit radial feature-space ansatz `sqrtAnsatzFun` solving
   `‖∇f‖₁ = α f⁻ⁿ` on the simplex `∑ i, xᵢ = 1`.

## Main declarations

- `Papers.«arxiv-2412.19778».det_add_vecMulVec_of_isUnit`,
  `Papers.«arxiv-2412.19778».det_add_vecMulVec_star`,
  `Papers.«arxiv-2412.19778».isUnit_add_vecMulVec_star_iff`,
  `Papers.«arxiv-2412.19778».inv_add_vecMulVec_star`.
- `Papers.«arxiv-2412.19778».sum_X_mul_pderiv_of_isHomogeneous`,
  `Papers.«arxiv-2412.19778».sum_mul_eval_pderiv_of_isHomogeneous`,
  `Papers.«arxiv-2412.19778».wirtDel_eq_fderiv_single_of_differentiableAt`,
  `Papers.«arxiv-2412.19778».wirtDelBar_eq_zero_of_differentiableAt`,
  `Papers.«arxiv-2412.19778».euler_homogeneous_holomorphic`.
- `Papers.«arxiv-2412.19778».realPartDeriv`,
  `Papers.«arxiv-2412.19778».realPartDeriv_def`,
  `Papers.«arxiv-2412.19778».realPartDeriv_const`,
  `Papers.«arxiv-2412.19778».realPartDeriv_proj`,
  `Papers.«arxiv-2412.19778».realPartDeriv_congr_of_eventuallyEq`,
  `Papers.«arxiv-2412.19778».realPartDeriv_add`,
  `Papers.«arxiv-2412.19778».realPartDeriv_const_mul`,
  `Papers.«arxiv-2412.19778».contDiffAt_realPartDeriv`,
  `Papers.«arxiv-2412.19778».wirtDel_comp_ofReal`,
  `Papers.«arxiv-2412.19778».wirtDelBar_comp_ofReal`,
  `Papers.«arxiv-2412.19778».wirtDelBar_wirtDel_comp_ofReal`,
  `Papers.«arxiv-2412.19778».hermMat_realIDelDelBar_comp`.
- `Papers.«arxiv-2412.19778».sqrtAnsatzFun`,
  `Papers.«arxiv-2412.19778».sqrtAnsatzFun_def`,
  `Papers.«arxiv-2412.19778».sqrtAnsatzFun_pos`,
  `Papers.«arxiv-2412.19778».realPartDeriv_sqrtAnsatzFun`,
  `Papers.«arxiv-2412.19778».l1GradNorm_sqrtAnsatzFun`,
  `Papers.«arxiv-2412.19778».sqrtAnsatzFun_solves_pde`,
  `Papers.«arxiv-2412.19778».sqrtAnsatzFun_solves_pde_div`.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2412_19778

/-! ### Part 1: Matrix Determinant Lemma and Sherman–Morrison Formula -/

section RankOneUpdates

/-- **Matrix Determinant Lemma** over a commutative ring: for an invertible matrix `A` and
column/row vectors `u, v`, `det (A + u vᵀ) = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) * det A`. -/
theorem det_add_vecMulVec_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (hA : IsUnit A) (u v : n → R) :
    (A + Matrix.vecMulVec u v).det = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) * A.det := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).1 hA
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_add_replicateCol_mul_replicateRow hd, mul_comm]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol,
    Matrix.det_unique]
  simp

/-- **Matrix Determinant Lemma** for conjugate-transpose rank-one updates `A + u v†` over a
field with involution (`StarRing`), such as `ℂ`. -/
theorem det_add_vecMulVec_star {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]
    (A : Matrix n n K) (hA : IsUnit A) (u v : n → K) :
    (A + Matrix.vecMulVec u (star v)).det = (1 + star v ⬝ᵥ (A⁻¹ *ᵥ u)) * A.det :=
  det_add_vecMulVec_of_isUnit A hA u (star v)

/-- Invertibility criterion for a conjugate-transpose rank-one update `A + u v†` over a field
with involution. -/
theorem isUnit_add_vecMulVec_star_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [StarRing K] (A : Matrix n n K) (hA : IsUnit A) (u v : n → K) :
    IsUnit (A + Matrix.vecMulVec u (star v)) ↔ 1 + star v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 := by
  rw [Matrix.isUnit_add_vecMulVec_iff A hA u (star v), isUnit_iff_ne_zero]

/-- **Sherman–Morrison Formula** for conjugate-transpose rank-one updates `A + u v†` over a
field with involution (`StarRing`), such as `ℂ`. -/
theorem inv_add_vecMulVec_star {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]
    (A : Matrix n n K) (hA : IsUnit A) (u v : n → K)
    (hd : 1 + star v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u (star v))⁻¹ =
      A⁻¹ - (1 + star v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (star v ᵥ* A⁻¹) := by
  rw [Matrix.inv_add_vecMulVec A hA u (star v) (isUnit_iff_ne_zero.mpr hd),
    Ring.inverse_eq_inv']

end RankOneUpdates

/-! ### Part 2: Euler's Homogeneous Function Theorem -/

section EulerHomogeneous

/-- **Euler's Homogeneous Function Theorem** for multivariate polynomials: a homogeneous
polynomial `p` of degree `d` satisfies `∑ i, X_i * ∂p/∂X_i = d * p`. -/
theorem sum_X_mul_pderiv_of_isHomogeneous {m d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin m) R} (hp : p.IsHomogeneous d) :
    ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.pderiv i p =
      (d : MvPolynomial (Fin m) R) * p := by
  rw [hp.sum_X_mul_pderiv, nsmul_eq_mul]

/-- Pointwise evaluation of Euler's identity for a homogeneous multivariate polynomial `p` of
degree `d` at any coordinate tuple `Z : Fin m → R`. -/
theorem sum_mul_eval_pderiv_of_isHomogeneous {m d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin m) R} (hp : p.IsHomogeneous d) (Z : Fin m → R) :
    ∑ i : Fin m, Z i * MvPolynomial.eval Z (MvPolynomial.pderiv i p) =
      (d : R) * MvPolynomial.eval Z p := by
  have h := congrArg (MvPolynomial.eval Z) (sum_X_mul_pderiv_of_isHomogeneous hp)
  simpa only [map_sum, map_mul, MvPolynomial.eval_X, map_natCast] using h

private lemma fderiv_real_of_differentiableAt_complex {m : ℕ} {u : (Fin m → ℂ) → ℂ}
    {Z : Fin m → ℂ} (hu : DifferentiableAt ℂ u Z) (v : Fin m → ℂ) :
    fderiv ℝ u Z v = fderiv ℂ u Z v := by
  rw [hu.fderiv_restrictScalars ℝ]
  rfl

/-- For a complex-differentiable function `u : (Fin m → ℂ) → ℂ`, the holomorphic Wirtinger
derivative `∂u / ∂Zᵢ` agrees with the complex Fréchet derivative along the `i`-th basis vector. -/
theorem wirtDel_eq_fderiv_single_of_differentiableAt {m : ℕ} {u : (Fin m → ℂ) → ℂ}
    {Z : Fin m → ℂ} (hu : DifferentiableAt ℂ u Z) (i : Fin m) :
    TauCeti.wirtDel u Z i = fderiv ℂ u Z (Pi.single i 1) := by
  have hvec : TauCeti.stdReVec i = Pi.single i (1 : ℂ) := by
    ext k
    simp [TauCeti.stdReVec_apply, Pi.single_apply]
  rw [TauCeti.wirtDel_def, fderiv_real_of_differentiableAt_complex hu,
    fderiv_real_of_differentiableAt_complex hu, ← TauCeti.I_smul_stdReVec i,
    ContinuousLinearMap.map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul, hvec]
  norm_num

/-- **Cauchy–Riemann equation**: for a complex-differentiable function `u : (Fin m → ℂ) → ℂ`,
every antiholomorphic Wirtinger derivative `∂u / ∂Z̄ᵢ` vanishes. -/
theorem wirtDelBar_eq_zero_of_differentiableAt {m : ℕ} {u : (Fin m → ℂ) → ℂ}
    {Z : Fin m → ℂ} (hu : DifferentiableAt ℂ u Z) (i : Fin m) :
    TauCeti.wirtDelBar u Z i = 0 := by
  rw [TauCeti.wirtDelBar_def, fderiv_real_of_differentiableAt_complex hu,
    fderiv_real_of_differentiableAt_complex hu, ← TauCeti.I_smul_stdReVec i,
    ContinuousLinearMap.map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
    smul_zero]

/-- **Euler's Homogeneous Function Theorem** for complex-differentiable homogeneous functions:
if `u` is `ℂ`-differentiable at `Z` and `u (t • Z) = t ^ d * u Z` for all `t : ℂ`, then
`∑ i, Zᵢ * ∂u/∂Zᵢ(Z) = d * u(Z)`. -/
theorem euler_homogeneous_holomorphic {m d : ℕ} {u : (Fin m → ℂ) → ℂ} {Z : Fin m → ℂ}
    (hu : DifferentiableAt ℂ u Z) (hhom : ∀ t : ℂ, u (t • Z) = t ^ d * u Z) :
    ∑ i : Fin m, Z i * TauCeti.wirtDel u Z i = (d : ℂ) * u Z := by
  have hray : HasDerivAt (fun t : ℂ ↦ t • Z) Z 1 := by
    have h := (hasDerivAt_id (1 : ℂ)).smul_const Z
    rwa [one_smul] at h
  have hu1 : HasFDerivAt u (fderiv ℂ u Z) ((1 : ℂ) • Z) := by
    rw [one_smul]
    exact hu.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℂ ↦ u (t • Z)) (fderiv ℂ u Z Z) 1 :=
    hu1.comp_hasDerivAt 1 hray
  have h2 : HasDerivAt (fun t : ℂ ↦ t ^ d * u Z) ((d : ℂ) * u Z) 1 := by
    have h := (hasDerivAt_pow d (1 : ℂ)).mul_const (u Z)
    rwa [one_pow, mul_one] at h
  have hfun : (fun t : ℂ ↦ u (t • Z)) = fun t : ℂ ↦ t ^ d * u Z := funext hhom
  rw [hfun] at h1
  have heuler : fderiv ℂ u Z Z = (d : ℂ) * u Z := h1.unique h2
  have hdecomp : Z = ∑ i : Fin m, Z i • Pi.single i (1 : ℂ) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne hik.symm]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hlin : fderiv ℂ u Z Z = ∑ i : Fin m, Z i * TauCeti.wirtDel u Z i := by
    rw [congrArg (fderiv ℂ u Z) hdecomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul,
      wirtDel_eq_fderiv_single_of_differentiableAt hu i]
  rw [← hlin, heuler]

end EulerHomogeneous

/-! ### Part 3: Second-Order Mixed Wirtinger Chain Rule and Metric Ansatz -/

section WirtingerChainRule

/-- Coordinate partial derivative `∂g / ∂yᵢ` of a real-valued function `g : (Fin m → ℝ) → ℝ`. -/
def realPartDeriv {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  fderiv ℝ g y (Pi.single i 1)

/-- Definitional unfolding of `realPartDeriv`. -/
theorem realPartDeriv_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    realPartDeriv g y i = fderiv ℝ g y (Pi.single i 1) := rfl

/-- Coordinate partial derivatives of a constant function vanish. -/
@[simp] theorem realPartDeriv_const {m : ℕ} (c : ℝ) (y : Fin m → ℝ) (i : Fin m) :
    realPartDeriv (fun _ ↦ c) y i = 0 := by
  simp [realPartDeriv]

/-- Coordinate partial derivative of the `k`-th coordinate projection is Kronecker delta `δ_{k i}`.
-/
@[simp] theorem realPartDeriv_proj {m : ℕ} (k : Fin m) (y : Fin m → ℝ) (i : Fin m) :
    realPartDeriv (fun x : Fin m → ℝ ↦ x k) y i = if k = i then 1 else 0 := by
  have hp : fderiv ℝ (fun x : Fin m → ℝ ↦ x k) y =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt.fderiv
  rw [realPartDeriv_def, hp, ContinuousLinearMap.proj_apply, Pi.single_apply]

/-- Local congruence for `realPartDeriv`. -/
theorem realPartDeriv_congr_of_eventuallyEq {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ}
    (h : g₁ =ᶠ[nhds y] g₂) (i : Fin m) :
    realPartDeriv g₁ y i = realPartDeriv g₂ y i := by
  simp only [realPartDeriv_def, h.fderiv_eq]

/-- Additivity of `realPartDeriv` for differentiable functions. -/
theorem realPartDeriv_add {m : ℕ} {g₁ g₂ : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ}
    (hg₁ : DifferentiableAt ℝ g₁ y) (hg₂ : DifferentiableAt ℝ g₂ y) (i : Fin m) :
    realPartDeriv (fun x ↦ g₁ x + g₂ x) y i = realPartDeriv g₁ y i + realPartDeriv g₂ y i := by
  simp only [realPartDeriv_def, fderiv_fun_add hg₁ hg₂, add_apply]

/-- Scalar multiplication rule for `realPartDeriv`. -/
theorem realPartDeriv_const_mul {m : ℕ} (c : ℝ) {g : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g y) (i : Fin m) :
    realPartDeriv (fun x ↦ c * g x) y i = c * realPartDeriv g y i := by
  simp only [realPartDeriv_def, fderiv_const_mul hg, smul_apply, smul_eq_mul]

/-- Smoothness of `realPartDeriv g · i` when `g` is `C^{k+1}`. -/
theorem contDiffAt_realPartDeriv {m : ℕ} {g : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ} {k : ℕ∞ω}
    (hg : ContDiffAt ℝ (k + 1) g y) (i : Fin m) :
    ContDiffAt ℝ k (fun x ↦ realPartDeriv g x i) y :=
  (hg.fderiv_right le_rfl).clm_apply contDiffAt_const

private lemma fderiv_ofReal_comp_apply {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ} {z : Fin n → ℂ}
    (hf : ∀ i, DifferentiableAt ℝ (fun w ↦ f w i) z) (hg : DifferentiableAt ℝ g (f z))
    (v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ (g (f w) : ℂ)) z v =
      ∑ i : Fin m, (realPartDeriv g (f z) i : ℂ) * fderiv ℝ (fun w ↦ (f w i : ℂ)) z v := by
  have hf_vec : DifferentiableAt ℝ f z := differentiableAt_pi.mpr hf
  have hcomp : fderiv ℝ (fun w ↦ g (f w)) z v = fderiv ℝ g (f z) (fderiv ℝ f z v) := by
    have h := fderiv_comp z hg hf_vec
    exact congrArg (fun L ↦ L v) h
  have hcoord (i : Fin m) : (fderiv ℝ f z v) i = fderiv ℝ (fun w ↦ f w i) z v := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp
      z hf_vec.hasFDerivAt
    exact (congrArg (fun L ↦ L v) hp.fderiv).symm
  have hdecomp : fderiv ℝ f z v = ∑ i : Fin m, ((fderiv ℝ f z v) i) • Pi.single i (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Pi.single_eq_of_ne hik.symm]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  have hof : fderiv ℝ (fun w ↦ (g (f w) : ℂ)) z v = (fderiv ℝ (fun w ↦ g (f w)) z v : ℂ) :=
    TauCeti.fderiv_ofReal_apply (hg.comp z hf_vec) v
  rw [hof, hcomp]
  conv_lhs => rw [hdecomp]
  rw [map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, hcoord i, ← realPartDeriv_def,
    Complex.ofReal_mul, TauCeti.fderiv_ofReal_apply (hf i) v, mul_comm]

/-- First-order holomorphic Wirtinger chain rule for a real-valued composite `g ∘ f`. -/
theorem wirtDel_comp_ofReal {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ} {z : Fin n → ℂ}
    (hf : ∀ i, DifferentiableAt ℝ (fun w ↦ f w i) z) (hg : DifferentiableAt ℝ g (f z))
    (j : Fin n) :
    TauCeti.wirtDel (fun w ↦ (g (f w) : ℂ)) z j =
      ∑ i : Fin m, (realPartDeriv g (f z) i : ℂ) * TauCeti.wirtDel (fun w ↦ (f w i : ℂ)) z j := by
  rw [TauCeti.wirtDel_def, fderiv_ofReal_comp_apply hf hg, fderiv_ofReal_comp_apply hf hg, smul_sub]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.wirtDel_def]
  simp only [smul_eq_mul]
  ring

/-- First-order antiholomorphic Wirtinger chain rule for a real-valued composite `g ∘ f`. -/
theorem wirtDelBar_comp_ofReal {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ} {z : Fin n → ℂ}
    (hf : ∀ i, DifferentiableAt ℝ (fun w ↦ f w i) z) (hg : DifferentiableAt ℝ g (f z))
    (j : Fin n) :
    TauCeti.wirtDelBar (fun w ↦ (g (f w) : ℂ)) z j =
      ∑ i : Fin m,
        (realPartDeriv g (f z) i : ℂ) * TauCeti.wirtDelBar (fun w ↦ (f w i : ℂ)) z j := by
  rw [TauCeti.wirtDelBar_def, fderiv_ofReal_comp_apply hf hg, fderiv_ofReal_comp_apply hf hg,
    smul_add]
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.wirtDelBar_def]
  simp only [smul_eq_mul]
  ring

/-- **Chain Rule for Second-Order Mixed Wirtinger Derivatives**: for `C²` maps `f : ℂⁿ → ℝᵐ`
and `g : ℝᵐ → ℝ`,
`∂²(g ∘ f) / (∂z_j ∂z̄_k) = ∑_{i,l} (∂²g / ∂f_i ∂f_l) (∂f_i / ∂z_j) (∂f_l / ∂z̄_k) +
  ∑_i (∂g / ∂f_i) (∂²f_i / ∂z_j ∂z̄_k)`. -/
theorem wirtDelBar_wirtDel_comp_ofReal {n m : ℕ} {f : (Fin n → ℂ) → (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g (f z)) (j k : Fin n) :
    TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (g (f u) : ℂ)) w j) z k =
      ∑ i : Fin m, ∑ l : Fin m,
        (realPartDeriv (fun y ↦ realPartDeriv g y i) (f z) l : ℂ) *
          TauCeti.wirtDel (fun w ↦ (f w i : ℂ)) z j *
          TauCeti.wirtDelBar (fun w ↦ (f w l : ℂ)) z k +
      ∑ i : Fin m,
        (realPartDeriv g (f z) i : ℂ) *
          TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (f u i : ℂ)) w j) z k := by
  have hf_ev : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 f w :=
    hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
  have hg_ev : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 g (f w) :=
    hf.continuousAt.eventually (hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞))
  have hcomp_ev : (fun w ↦ TauCeti.wirtDel (fun u ↦ (g (f u) : ℂ)) w j) =ᶠ[nhds z]
      fun w ↦ ∑ i : Fin m,
        (realPartDeriv g (f w) i : ℂ) * TauCeti.wirtDel (fun u ↦ (f u i : ℂ)) w j := by
    filter_upwards [hf_ev, hg_ev] with w hfw hgw
    have hfi : ∀ i : Fin m, DifferentiableAt ℝ (fun u ↦ f u i) w := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).differentiableAt).comp
        w (hfw.differentiableAt (by simp))
    exact wirtDel_comp_ofReal hfi (hgw.differentiableAt (by simp)) j
  rw [TauCeti.wirtDelBar_congr_of_eventuallyEq hcomp_ev k]
  have hf_diff : DifferentiableAt ℝ f z := hf.differentiableAt (by simp)
  have hf_coord_diff : ∀ i : Fin m, DifferentiableAt ℝ (fun w ↦ f w i) z := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).differentiableAt).comp
      z hf_diff
  have hd_g : ∀ i : Fin m, DifferentiableAt ℝ (fun w ↦ (realPartDeriv g (f w) i : ℂ)) z :=
    fun i ↦ Complex.ofRealCLM.differentiableAt.comp z
      (((contDiffAt_realPartDeriv (k := 1) hg i).differentiableAt (by simp)).comp z hf_diff)
  have hd_f : ∀ i : Fin m,
      DifferentiableAt ℝ (fun w ↦ TauCeti.wirtDel (fun u ↦ (f u i : ℂ)) w j) z := by
    intro i
    have hfi2 : ContDiffAt ℝ 2 (fun u ↦ (f u i : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).contDiff.contDiffAt.comp
          z hf)
    exact (TauCeti.contDiffAt_wirtDel (k := 1) hfi2 j).differentiableAt (by simp)
  rw [TauCeti.wirtDelBar_sum Finset.univ (fun i _ ↦ (hd_g i).fun_mul (hd_f i)) k,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.wirtDelBar_mul (hd_g i) (hd_f i) k,
    wirtDelBar_comp_ofReal hf_coord_diff
      ((contDiffAt_realPartDeriv (k := 1) hg i).differentiableAt (by simp)) k,
    Finset.sum_mul]
  refine congrArg (· + (realPartDeriv g (f z) i : ℂ) *
      TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (f u i : ℂ)) w j) z k) ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Hermitian matrix representation of `i∂∂̄ (g ∘ f)` in local holomorphic coordinates on an open
subset `U ⊆ ℂⁿ`, bridging `TauCeti.hermMat_realIDelDelBar` with `wirtDelBar_wirtDel_comp_ofReal`. -/
theorem hermMat_realIDelDelBar_comp {n m : ℕ} {U : Opens (Fin n → ℂ)}
    (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, Fin m → ℝ), Fin m → ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, Fin m → ℝ), Fin m → ℝ; 𝓘(ℝ, ℝ), ℝ⟯)
    (z : U) (k j : Fin n) :
    TauCeti.hermMat (TauCeti.realIDelDelBar (Fin n → ℂ) (g.comp f)) z k j =
      2 * (∑ i : Fin m, ∑ l : Fin m,
          (realPartDeriv (fun y ↦ realPartDeriv g y i) (f z) l : ℂ) *
            TauCeti.wirtDel (fun w ↦ (TauCeti.extZero (F := ℝ) (fun u : U ↦ f u i) w : ℂ))
              z.1 j *
            TauCeti.wirtDelBar (fun w ↦ (TauCeti.extZero (F := ℝ) (fun u : U ↦ f u l) w : ℂ))
              z.1 k +
        ∑ i : Fin m,
          (realPartDeriv g (f z) i : ℂ) *
            TauCeti.wirtDelBar
              (fun w ↦ TauCeti.wirtDel
                (fun u ↦ (TauCeti.extZero (F := ℝ) (fun v : U ↦ f v i) u : ℂ)) w j) z.1 k) := by
  let fExt : (Fin n → ℂ) → (Fin m → ℝ) := TauCeti.extZero (F := Fin m → ℝ) (f : U → Fin m → ℝ)
  have hf_ext : ContDiffAt ℝ 2 fExt z.1 :=
    (TauCeti.contDiffAt_extZero_of_contMDiffAt (f.contMDiff.contMDiffAt (x := z))).of_le
      (by simp)
  have hf_val : fExt z.1 = f z := TauCeti.extZero_coe (f : U → Fin m → ℝ) z
  have hg_cd : ContDiffAt ℝ 2 g (fExt z.1) := by
    rw [hf_val]
    exact (contMDiffAt_iff_contDiffAt.mp (g.contMDiff.contMDiffAt (x := f z))).of_le (by simp)
  have hcoord_ev (i : Fin m) {w : Fin n → ℂ} (hw : w ∈ U) :
      (fun u : Fin n → ℂ ↦ (TauCeti.extZero (F := ℝ) (fun v : U ↦ f v i) u : ℂ)) =ᶠ[nhds w]
        fun u ↦ (fExt u i : ℂ) := by
    filter_upwards [U.isOpen.mem_nhds hw] with u hu
    dsimp only [fExt]
    rw [TauCeti.extZero_of_mem (fun v : U ↦ f v i) hu,
      TauCeti.extZero_of_mem (f : U → Fin m → ℝ) hu]
  have hdel_eq (i : Fin m) :
      TauCeti.wirtDel (fun u ↦ (fExt u i : ℂ)) z.1 j =
        TauCeti.wirtDel (fun u ↦ (TauCeti.extZero (F := ℝ) (fun v : U ↦ f v i) u : ℂ)) z.1 j :=
    (TauCeti.wirtDel_congr_of_eventuallyEq (hcoord_ev i z.2) j).symm
  have hdelBar_eq (l : Fin m) :
      TauCeti.wirtDelBar (fun u ↦ (fExt u l : ℂ)) z.1 k =
        TauCeti.wirtDelBar (fun u ↦ (TauCeti.extZero (F := ℝ) (fun v : U ↦ f v l) u : ℂ)) z.1 k :=
    (TauCeti.wirtDelBar_congr_of_eventuallyEq (hcoord_ev l z.2) k).symm
  have hdelBar_del_eq (i : Fin m) :
      TauCeti.wirtDelBar (fun w ↦ TauCeti.wirtDel (fun u ↦ (fExt u i : ℂ)) w j) z.1 k =
        TauCeti.wirtDelBar
          (fun w ↦ TauCeti.wirtDel
            (fun u ↦ (TauCeti.extZero (F := ℝ) (fun v : U ↦ f v i) u : ℂ)) w j) z.1 k := by
    refine (TauCeti.wirtDelBar_congr_of_eventuallyEq ?_ k).symm
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    exact TauCeti.wirtDel_congr_of_eventuallyEq (hcoord_ev i hw) j
  have hev : (fun w ↦ TauCeti.wirtDel
      (fun u ↦ (TauCeti.extZero (F := ℝ) ((g.comp f) : U → ℝ) u : ℂ)) w j) =ᶠ[nhds z.1]
      fun w ↦ TauCeti.wirtDel (fun u ↦ (g (fExt u) : ℂ)) w j := by
    filter_upwards [U.isOpen.mem_nhds z.2] with w hw
    refine TauCeti.wirtDel_congr_of_eventuallyEq ?_ j
    filter_upwards [U.isOpen.mem_nhds hw] with u hu
    dsimp only [fExt]
    rw [TauCeti.extZero_of_mem ((g.comp f) : U → ℝ) hu,
      TauCeti.extZero_of_mem (f : U → Fin m → ℝ) hu]
    rfl
  rw [TauCeti.hermMat_realIDelDelBar (g.comp f) z k j,
    TauCeti.wirtDelBar_congr_of_eventuallyEq hev k,
    wirtDelBar_wirtDel_comp_ofReal hf_ext hg_cd j k]
  simp only [hf_val, hdel_eq, hdelBar_eq, hdelBar_del_eq]

end WirtingerChainRule

/-! ### Part 4: Gradient $L^1$-Norm Functional Equation -/

section SqrtAnsatz

/-- Feature-space radial ansatz `f(x) = (α * ((n + 1) / 2) * ∑ i, xᵢ²) ^ (1 / (n + 1))`
solving the gradient `L¹`-norm functional equation `‖∇f‖₁ = α f⁻ⁿ` on the simplex
`∑ i, xᵢ = 1`. -/
def sqrtAnsatzFun (α : ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (α * ((n + 1 : ℝ) / 2) * ∑ i : Fin m, (x i) ^ 2) ^ ((1 : ℝ) / (n + 1 : ℝ))

/-- Definitional unfolding of `sqrtAnsatzFun`. -/
theorem sqrtAnsatzFun_def (α : ℝ) (n : ℕ) {m : ℕ} (x : Fin m → ℝ) :
    sqrtAnsatzFun α n x =
      (α * ((n + 1 : ℝ) / 2) * ∑ i : Fin m, (x i) ^ 2) ^ ((1 : ℝ) / (n + 1 : ℝ)) := rfl

private lemma sqrtAnsatzBase_pos_of_nonempty {α : ℝ} {n m : ℕ} {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) (hne : Nonempty (Fin m)) :
    0 < α * ((n + 1 : ℝ) / 2) * ∑ i : Fin m, (x i) ^ 2 := by
  have hsum : 0 < ∑ i : Fin m, (x i) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hx i)) Finset.univ_nonempty
  have hn : 0 < (n + 1 : ℝ) / 2 := by positivity
  exact mul_pos (mul_pos hα hn) hsum

/-- Strict positivity of `sqrtAnsatzFun α n x` on the positive orthant `(ℝ⁺)^m` for `m ≠ 0`. -/
theorem sqrtAnsatzFun_pos {α : ℝ} {n m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) :
    0 < sqrtAnsatzFun α n x :=
  Real.rpow_pos_of_pos (sqrtAnsatzBase_pos_of_nonempty hα hx inferInstance) _

/-- Partial derivative identity `∂f / ∂xᵢ = α xᵢ f⁻ⁿ` for `sqrtAnsatzFun`. -/
theorem realPartDeriv_sqrtAnsatzFun {α : ℝ} {n m : ℕ} {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) (i : Fin m) :
    realPartDeriv (sqrtAnsatzFun α n) x i =
      α * x i * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) := by
  let c : ℝ := α * ((n + 1 : ℝ) / 2)
  let q : (Fin m → ℝ) → ℝ := fun y ↦ c * ∑ k : Fin m, (y k) ^ 2
  let p : ℝ := (1 : ℝ) / (n + 1 : ℝ)
  have hqx : 0 < q x := sqrtAnsatzBase_pos_of_nonempty hα hx ⟨i⟩
  have hterm (k : Fin m) :
      HasFDerivAt (fun y : Fin m → ℝ ↦ (y k) ^ 2)
        ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) x := by
    have hpow := (hasDerivAt_pow 2 (x k)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt
    rw [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hpow
    exact hpow
  have hq : HasFDerivAt q
      (c • ∑ k : Fin m, (2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k)
      x :=
    (HasFDerivAt.fun_sum fun k _ ↦ hterm k).const_mul c
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (q x) ^ (p - 1)) (q x) :=
    Real.hasDerivAt_rpow_const (Or.inl hqx.ne')
  have hf : HasFDerivAt (sqrtAnsatzFun α n)
      ((p * (q x) ^ (p - 1)) •
        (c • ∑ k : Fin m,
          (2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k)) x :=
    hrpow.comp_hasFDerivAt x hq
  rw [realPartDeriv_def, hf.fderiv]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, mul_one]
    have hexp : p - 1 = p * (-(n : ℝ)) := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [p]
      field_simp
      ring
    have hrpow_eq : (q x) ^ (p - 1) = (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) := by
      rw [hexp, Real.rpow_mul hqx.le]
      rfl
    have hcoeff : p * (c * (2 * x i)) = α * x i := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [p, c]
      field_simp
    have hrearr : p * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) * (c * (2 * x i)) =
        p * (c * (2 * x i)) * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) := by ring
    rw [hrpow_eq, hrearr, hcoeff]
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Exact `L¹` gradient norm `∑ i, |∂f / ∂xᵢ| = α f⁻ⁿ ∑ i, xᵢ` on the positive orthant `(ℝ⁺)^m`. -/
theorem l1GradNorm_sqrtAnsatzFun {α : ℝ} {n m : ℕ} {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) :
    ∑ i : Fin m, |realPartDeriv (sqrtAnsatzFun α n) x i| =
      α * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) * ∑ i : Fin m, x i := by
  calc
    ∑ i : Fin m, |realPartDeriv (sqrtAnsatzFun α n) x i|
      = ∑ i : Fin m, |α * x i * (sqrtAnsatzFun α n x) ^ (-(n : ℝ))| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [realPartDeriv_sqrtAnsatzFun hα hx i]
    _ = ∑ i : Fin m, α * x i * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_of_pos ?_
          have hpos : 0 < sqrtAnsatzFun α n x :=
            Real.rpow_pos_of_pos (sqrtAnsatzBase_pos_of_nonempty hα hx ⟨i⟩) _
          exact mul_pos (mul_pos hα (hx i)) (Real.rpow_pos_of_pos hpos _)
    _ = α * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) * ∑ i : Fin m, x i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- **Gradient $L^1$-Norm Functional Equation**: conditioned on `∑ i, xᵢ = 1` in `(ℝ⁺)^m`,
`sqrtAnsatzFun α n` satisfies `‖∇f‖₁ = α f⁻ⁿ`. -/
theorem sqrtAnsatzFun_solves_pde {α : ℝ} {n m : ℕ} {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) (hsum : ∑ i : Fin m, x i = 1) :
    ∑ i : Fin m, |realPartDeriv (sqrtAnsatzFun α n) x i| =
      α * (sqrtAnsatzFun α n x) ^ (-(n : ℝ)) := by
  rw [l1GradNorm_sqrtAnsatzFun hα hx, hsum, mul_one]

/-- Natural-exponent division form `‖∇f‖₁ = α / fⁿ` of `sqrtAnsatzFun_solves_pde`. -/
theorem sqrtAnsatzFun_solves_pde_div {α : ℝ} {n m : ℕ} {x : Fin m → ℝ}
    (hα : 0 < α) (hx : ∀ i, 0 < x i) (hsum : ∑ i : Fin m, x i = 1) :
    ∑ i : Fin m, |realPartDeriv (sqrtAnsatzFun α n) x i| =
      α / (sqrtAnsatzFun α n x) ^ n := by
  have hnonneg : 0 ≤ sqrtAnsatzFun α n x := by
    by_cases hm : Nonempty (Fin m)
    · exact (Real.rpow_pos_of_pos (sqrtAnsatzBase_pos_of_nonempty hα hx hm) _).le
    · exfalso
      have h0 : ∑ i : Fin m, x i = 0 := Finset.sum_eq_zero fun i _ ↦ (hm ⟨i⟩).elim
      linarith
  rw [sqrtAnsatzFun_solves_pde hα hx hsum, Real.rpow_neg hnonneg, Real.rpow_natCast,
    div_eq_mul_inv]

end SqrtAnsatz

end Papers.arxiv_2412_19778
