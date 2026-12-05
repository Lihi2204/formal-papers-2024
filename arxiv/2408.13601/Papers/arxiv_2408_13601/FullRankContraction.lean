module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Alfio Borzì, Denis Janković,
   Jean-Gabriel Hartmann, Paul-Antoine Hervieux, "Full- and Low-Rank Exponential Euler
   Integrators for the Lindblad Equation", arXiv:2408.13601, https://arxiv.org/abs/2408.13601,
   DOI: https://doi.org/10.1137/24m1690795. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_13601.ColumnCompression
public import Papers.arxiv_2408_13601.LindbladFree
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Dissipative Semigroup Contractions, Quadrature Bounds, and Error Constants for FREE

Formalization in Lean 4 under standard Lean axioms of the analytical preliminaries in Section 4
(and the right-endpoint exponential quadrature estimate used in Section 5) of Chen, Borzì,
Janković, Hartmann, and Hervieux, *Full- and Low-Rank Exponential Euler Integrators for the
Lindblad Equation* (`arXiv:2408.13601`).

We establish the dissipative Euclidean operator-norm contraction $\|\mathrm{e}^{t A}\| \le 1$ of the
effective non-Hermitian generator semigroup, the first-order integral Taylor expansion of
$\mathrm{e}^{(\tau - s) A}$, the Schatten-$1$ non-expansiveness of both the homogeneous propagator
$\varrho \mapsto \mathrm{e}^{t A}\varrho\,\mathrm{e}^{t A^\dagger}$ and the single-step
Full-Rank Exponential Euler (FREE) superoperator `freeStep` on Hermitian matrices, the
right-endpoint exponential quadrature error bound for
$\int_0^\tau \mathrm{e}^{s A}\varrho\,\mathrm{e}^{s A^\dagger}\,\mathrm{d}s$, and the structural
error constants $C_1, C_2, c_1$ together with the dissipated quadrature bound
`traceNorm_freeStep_sub_quadrature_le`.

All matrix operator norms, derivatives, exponentials, and Bochner interval integrals on
`Matrix n n ℂ` use `Matrix.Norms.L2Operator` uniformly.

## Main declarations

- `l2_opNorm_exp_smul_effGen_le_one`, `l2_opNorm_exp_smul_conjTranspose_effGen_le_one`,
  `l2_opNorm_conjTranspose_exp_smul_effGen_le_one`: Euclidean $\ell^2$ operator-norm contraction
  $\|\mathrm{e}^{t A}\| \le 1$ and $\|\mathrm{e}^{t A^\dagger}\| \le 1$ for $t \ge 0$.
- `exp_sub_smul_eq_one_add_integral`, `conjTranspose_exp_sub_smul_eq_one_add_integral`,
  `conjTranspose_exp_sub_smul_eq_one_add_integral_mul`, `traceNorm_integral_effGen_mul_exp_le`,
  `traceNorm_integral_conjTranspose_effGen_mul_exp_le`: first-order exponential remainder identities
  and Schatten-$1$ estimates.
- `traceNorm_exp_effGen_conj_le`, `traceNorm_exp_effGen_conj_le_any`, `traceNorm_freeStep_le`:
  Schatten-$1$ non-expansiveness of
  $\varrho \mapsto \mathrm{e}^{t A}\varrho\,\mathrm{e}^{t A^\dagger}$ and `freeStep H γ L t` on
  Hermitian matrices for $t \ge 0$.
- `exp_smul_conj_eq_sub_integral`, `traceNorm_integral_exp_effGen_conj_sub_smul_le`,
  `traceNorm_freeLyapunovIntegral_sub_smul_le`, `traceNorm_freeStep_sub_quadrature_le`:
  right-endpoint exponential quadrature Taylor identity and $O(\tau^2)$ trace-norm error bounds.
- `jumpTraceNormConst`, `effGenTraceNormConst`, `freeErrorConst`: structural constants $C_1$,
  $C_2$, and $c_1 = \frac{1}{2}C_1^2 + C_1 C_2 + \frac{1}{3}C_1 C_2^2 T$.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Section 4 (lines 282–369) and
the quadrature estimate in Section 5 (lines 547–563):
- `\label{lem4.2}` (lines 285–307): `traceNorm_mul_conjTranspose_le_matrixModulus` (exported from
  `Papers.arxiv_2408_13601.ColumnCompression`).
- `\label{lem4.1}` (lines 309–326): `traceNorm_exp_effGen_conj_le`.
- `\label{lem4.3}`, `\label{equ4.1}` (lines 329–353): `traceNorm_freeStep_le`.
- Section 4 constants (lines 355–356, 413): `jumpTraceNormConst`, `effGenTraceNormConst`,
  `freeErrorConst`.
- First-order exponential Taylor expansion (lines 365–368): `exp_sub_smul_eq_one_add_integral`,
  `conjTranspose_exp_sub_smul_eq_one_add_integral`, `traceNorm_integral_effGen_mul_exp_le`.
- Section 5 quadrature estimate `\label{equ5.7d}` (lines 547–563): `exp_smul_conj_eq_sub_integral`,
  `traceNorm_integral_exp_effGen_conj_sub_smul_le`, `traceNorm_freeStep_sub_quadrature_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2408_13601

/-! ### 1. Dissipative Operator-Norm Contraction and First-Order Exponential Remainder -/

section DissipativeSemigroupAndTaylor

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma continuous_exp_smul_local (M : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
  (differentiable_exp_smul_const ℝ M).continuous

private lemma conjTranspose_intervalIntegral_local {f : ℝ → Matrix n n ℂ}
    (hf : Continuous f) (a b : ℝ) : (∫ s in a..b, f s)ᴴ = ∫ s in a..b, (f s)ᴴ := by
  let starLin : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by simp }
  exact ((LinearMap.toContinuousLinearMap starLin).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma re_dotProduct_conjTranspose_mul_self_mulVec {m : Type*} [Fintype m]
    (E : Matrix m m ℂ) (v : m → ℂ) :
    (star v ⬝ᵥ ((Eᴴ * E) *ᵥ v)).re = ∑ i : m, ‖(E *ᵥ v) i‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]; simp [← Complex.ofReal_pow]

private lemma posSemidef_sum_dissipator {m : Type*} [Fintype m] {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix m m ℂ) : (∑ k : κ, (γ k : ℂ) • ((L k)ᴴ * L k)).PosSemidef := by
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hsmul : (γ k : ℂ) • ((L k)ᴴ * L k) = γ k • ((L k)ᴴ * L k) := by
    ext i j; exact Complex.real_smul.symm
  rw [hsmul]; exact (Matrix.posSemidef_conjTranspose_mul_self (L k)).smul (hγ k)

private lemma l2_opNorm_exp_smul_le_one_of_dissipative {M G : Matrix n n ℂ}
    (hMG : M + Mᴴ = -G) (hG : G.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • M)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (t • M))).opNorm_le_bound
    zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let v : n → ℂ := x.ofLp
  let quadLin : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (star v ⬝ᵥ (X *ᵥ v)).re
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  let φ : Matrix n n ℂ →L[ℝ] ℝ := quadLin.toContinuousLinearMap
  have hφ_apply (X : Matrix n n ℂ) : φ X = (star v ⬝ᵥ (X *ᵥ v)).re := rfl
  let P : ℝ → Matrix n n ℂ :=
    fun u ↦ NormedSpace.exp (u • Mᴴ) * (1 : Matrix n n ℂ) * (NormedSpace.exp (u • Mᴴ))ᴴ
  let P' : ℝ → Matrix n n ℂ :=
    fun u ↦ NormedSpace.exp (u • Mᴴ) * (Mᴴ * 1 + 1 * (Mᴴ)ᴴ) * (NormedSpace.exp (u • Mᴴ))ᴴ
  have hP_eq (u : ℝ) : P u = (NormedSpace.exp (u • M))ᴴ * NormedSpace.exp (u • M) := by
    simp [P, ← conjTranspose_exp_smul]
  have hP'_cont : Continuous fun u : ℝ ↦ φ (P' u) :=
    φ.continuous.comp (((continuous_exp_smul_local Mᴴ).mul continuous_const).mul
      (continuous_star.comp (continuous_exp_smul_local Mᴴ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ φ.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_conj (Mᴴ) 1 u))
    (hP'_cont.intervalIntegrable 0 t)
  have hnonpos (u : ℝ) : φ (P' u) ≤ 0 := by
    have hM_sum : Mᴴ * (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) * (Mᴴ)ᴴ = -G := by
      rw [Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_conjTranspose, add_comm, hMG]
    have hQ_eq : P' u = -(NormedSpace.exp (u • Mᴴ) * G * (NormedSpace.exp (u • Mᴴ))ᴴ) := by
      dsimp only [P']; rw [hM_sum, Matrix.mul_neg, Matrix.neg_mul]
    have hQ_nn : 0 ≤ φ (NormedSpace.exp (u • Mᴴ) * G * (NormedSpace.exp (u • Mᴴ))ᴴ) := by
      rw [hφ_apply]
      exact (Complex.nonneg_iff.mp
        ((hG.mul_mul_conjTranspose_same (NormedSpace.exp (u • Mᴴ))).dotProduct_mulVec_nonneg v)).1
    rw [hQ_eq, map_neg]; linarith
  have hint_le : ∫ u in (0 : ℝ)..t, φ (P' u) ≤ 0 :=
    (intervalIntegral.integral_mono_on ht (hP'_cont.intervalIntegrable 0 t)
      intervalIntegrable_const fun u _ ↦ hnonpos u).trans_eq intervalIntegral.integral_zero
  have hPt_val :
      φ (P t) = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (t • M)) x‖ ^ 2 := by
    rw [hP_eq, hφ_apply, re_dotProduct_conjTranspose_mul_self_mulVec,
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp (t • M)) x).norm_sq_eq]; rfl
  have hP0_val : φ (P 0) = ‖x‖ ^ 2 := by
    rw [hP_eq, zero_smul, NormedSpace.exp_zero, hφ_apply,
      re_dotProduct_conjTranspose_mul_self_mulVec, x.norm_sq_eq]; simp [v]
  change (∫ u in (0 : ℝ)..t, φ (P' u)) = φ (P t) - φ (P 0) at hftc
  linarith

/-- Dissipative Euclidean $\ell^2$ operator-norm contraction of the effective generator semigroup:
when $H$ is Hermitian, $\gamma_k \ge 0$ for all $k$, and $t \ge 0$,
$\|\mathrm{e}^{t A}\| \le 1$ with $A = \mathrm{effGen}(H, \gamma, L)$. -/
theorem l2_opNorm_exp_smul_effGen_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • effGen H γ L)‖ ≤ 1 :=
  l2_opNorm_exp_smul_le_one_of_dissipative (effGen_add_conjTranspose hH γ L)
    (posSemidef_sum_dissipator hγ L) ht

/-- Euclidean $\ell^2$ operator-norm contraction of the adjoint effective generator semigroup:
when $H$ is Hermitian, $\gamma_k \ge 0$ for all $k$, and $t \ge 0$,
$\|\mathrm{e}^{t A^\dagger}\| \le 1$. -/
theorem l2_opNorm_exp_smul_conjTranspose_effGen_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (effGen H γ L)ᴴ)‖ ≤ 1 := by
  rw [← conjTranspose_exp_smul, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_exp_smul_effGen_le_one hH hγ L ht

/-- Euclidean $\ell^2$ operator-norm contraction of $(\mathrm{e}^{t A})^\dagger$ for $t \ge 0$. -/
theorem l2_opNorm_conjTranspose_exp_smul_effGen_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(NormedSpace.exp (t • effGen H γ L))ᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_exp_smul_effGen_le_one hH hγ L ht

/-- Any square matrix $M$ commutes with $\mathrm{e}^{u M}$ for every $u \in \mathbb{R}$. -/
theorem commute_exp_smul (M : Matrix n n ℂ) (u : ℝ) :
    M * NormedSpace.exp (u • M) = NormedSpace.exp (u • M) * M :=
  ((Commute.refl M).smul_right u).exp_right

/-- Exact first-order Taylor expansion of $\mathrm{e}^{(\tau - s) M}$ around $s = \tau$ with
integral remainder:
$\mathrm{e}^{(\tau - s) M} = I + \int_s^\tau M \mathrm{e}^{(\tau - v) M}\,\mathrm{d}v$. -/
theorem exp_sub_smul_eq_one_add_integral (M : Matrix n n ℂ) (s τ : ℝ) :
    NormedSpace.exp ((τ - s) • M) =
      1 + ∫ v in s..τ, M * NormedSpace.exp ((τ - v) • M) := by
  let E : ℝ → Matrix n n ℂ := fun v ↦ NormedSpace.exp ((τ - v) • M)
  let G : ℝ → Matrix n n ℂ := fun v ↦ M * NormedSpace.exp ((τ - v) • M)
  have hE_deriv (v : ℝ) : HasDerivAt E (-(G v)) v := by
    convert (hasDerivAt_exp_smul_const' M (τ - v)).scomp v ((hasDerivAt_id v).const_sub τ) using 1
    · rfl
    · simp [G]
  have hG_cont : Continuous G :=
    continuous_const.mul ((continuous_exp_smul_local M).comp (continuous_const.sub continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hE_deriv v) (hG_cont.neg.intervalIntegrable s τ)
  have hEτ : E τ = 1 := by simp [E, sub_self, NormedSpace.exp_zero]
  rw [intervalIntegral.integral_neg, hEτ] at hftc
  have hval : ∫ v in s..τ, G v = E s - 1 := by
    calc ∫ v in s..τ, G v = -(-(∫ v in s..τ, G v)) := (neg_neg _).symm
      _ = -(1 - E s) := by rw [hftc]
      _ = E s - 1 := neg_sub 1 (E s)
  dsimp only [E, G] at hval; rw [hval]; abel

/-- Adjoint first-order Taylor expansion in left-generator form:
$(\mathrm{e}^{(\tau - s) M})^\dagger = I + \int_s^\tau M^\dagger \mathrm{e}^{(\tau - v) M^\dagger}
\,\mathrm{d}v$. -/
theorem conjTranspose_exp_sub_smul_eq_one_add_integral (M : Matrix n n ℂ) (s τ : ℝ) :
    (NormedSpace.exp ((τ - s) • M))ᴴ =
      1 + ∫ v in s..τ, Mᴴ * NormedSpace.exp ((τ - v) • Mᴴ) := by
  rw [conjTranspose_exp_smul, exp_sub_smul_eq_one_add_integral (Mᴴ) s τ]

/-- Adjoint first-order Taylor expansion in right-generator form:
$(\mathrm{e}^{(\tau - s) M})^\dagger = I + \int_s^\tau (\mathrm{e}^{(\tau - v) M})^\dagger
M^\dagger\,\mathrm{d}v$. -/
theorem conjTranspose_exp_sub_smul_eq_one_add_integral_mul (M : Matrix n n ℂ) (s τ : ℝ) :
    (NormedSpace.exp ((τ - s) • M))ᴴ =
      1 + ∫ v in s..τ, (NormedSpace.exp ((τ - v) • M))ᴴ * Mᴴ := by
  rw [conjTranspose_exp_sub_smul_eq_one_add_integral]
  congr 1; refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [commute_exp_smul (Mᴴ) (τ - v), conjTranspose_exp_smul]

/-- Trace-norm bound on the exponential Taylor remainder factor for `effGen H γ L`: when $H$ is
Hermitian, $\gamma_k \ge 0$ for all $k$, and $s \le \tau$,
$\bigl\|\int_s^\tau A \mathrm{e}^{(\tau - v) A}\,\mathrm{d}v\bigr\|_1 \le \|A\|_1 (\tau - s)$. -/
theorem traceNorm_integral_effGen_mul_exp_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) {s τ : ℝ} (hsτ : s ≤ τ) :
    (∫ v in s..τ, effGen H γ L * NormedSpace.exp ((τ - v) • effGen H γ L)).traceNorm ≤
      (effGen H γ L).traceNorm * (τ - s) := by
  let A := effGen H γ L
  let F : ℝ → Matrix n n ℂ := fun v ↦ A * NormedSpace.exp ((τ - v) • A)
  have hF_cont : Continuous F :=
    continuous_const.mul ((continuous_exp_smul_local A).comp (continuous_const.sub continuous_id))
  calc (∫ v in s..τ, F v).traceNorm
      ≤ ∫ v in s..τ, (F v).traceNorm := traceNorm_intervalIntegral_le_of_continuous hsτ hF_cont
    _ ≤ ∫ _ in s..τ, A.traceNorm := by
        refine intervalIntegral.integral_mono_on hsτ
          ((continuous_traceNorm.comp hF_cont).intervalIntegrable s τ)
          intervalIntegrable_const fun v hv ↦ ?_
        exact (traceNorm_mul_le_mul_l2_opNorm A _).trans ((mul_le_mul_of_nonneg_left
          (l2_opNorm_exp_smul_effGen_le_one hH hγ L (sub_nonneg.mpr hv.2))
          A.traceNorm_nonneg).trans_eq (mul_one _))
    _ = A.traceNorm * (τ - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Adjoint trace-norm bound on the exponential Taylor remainder factor for `(effGen H γ L)ᴴ`:
when $H$ is Hermitian, $\gamma_k \ge 0$ for all $k$, and $s \le \tau$,
$\bigl\|\int_s^\tau A^\dagger \mathrm{e}^{(\tau - v) A^\dagger}\,\mathrm{d}v\bigr\|_1 \le
\|A\|_1 (\tau - s)$. -/
theorem traceNorm_integral_conjTranspose_effGen_mul_exp_le {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {s τ : ℝ} (hsτ : s ≤ τ) :
    (∫ v in s..τ, (effGen H γ L)ᴴ * NormedSpace.exp ((τ - v) • (effGen H γ L)ᴴ)).traceNorm ≤
      (effGen H γ L).traceNorm * (τ - s) := by
  let A := effGen H γ L
  have hF_cont : Continuous fun v : ℝ ↦ A * NormedSpace.exp ((τ - v) • A) :=
    continuous_const.mul ((continuous_exp_smul_local A).comp (continuous_const.sub continuous_id))
  have heq : (∫ v in s..τ, Aᴴ * NormedSpace.exp ((τ - v) • Aᴴ)) =
      (∫ v in s..τ, A * NormedSpace.exp ((τ - v) • A))ᴴ := by
    rw [conjTranspose_intervalIntegral_local hF_cont s τ]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [Matrix.conjTranspose_mul, conjTranspose_exp_smul, commute_exp_smul (Aᴴ) (τ - v)]
  rw [heq, Matrix.traceNorm_conjTranspose]; exact traceNorm_integral_effGen_mul_exp_le hH hγ L hsτ

end DissipativeSemigroupAndTaylor

/-! ### 2. Schatten-1 Contraction Lemmas and Right-Endpoint Quadrature Error -/

section ContractionAndQuadrature

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma traceNorm_sum_le_local {ι m q : Type*} [Fintype m] [Fintype q]
    (s : Finset ι) (f : ι → Matrix m q ℂ) :
    (∑ i ∈ s, f i).traceNorm ≤ ∑ i ∈ s, (f i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma continuous_freeStep_jump_local (A Lk ϱ : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦
      Lk * (NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) * Lkᴴ :=
  (continuous_const.mul ((((differentiable_exp_smul_const ℝ A).continuous).mul
    continuous_const).mul (continuous_star.comp
      (differentiable_exp_smul_const ℝ A).continuous))).mul continuous_const

private lemma re_trace_dissipative_integral_eq_sum_traceNorm (A : Matrix n n ℂ)
    (γ : κ → ℝ) (L : κ → Matrix n n ℂ) {P : Matrix n n ℂ} (hP : P.PosSemidef) (t : ℝ) :
    (∑ k : κ, (γ k : ℂ) •
      ∫ s in (0 : ℝ)..t,
        L k * (NormedSpace.exp (s • A) * P * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ).trace.re =
      ∑ k : κ, γ k *
        ∫ s in (0 : ℝ)..t,
          (L k * (NormedSpace.exp (s • A) * P * (NormedSpace.exp (s • A))ᴴ) *
            (L k)ᴴ).traceNorm := by
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let F : ℝ → Matrix n n ℂ := fun s ↦
    L k * (NormedSpace.exp (s • A) * P * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ
  let reTrLin : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X.trace.re
      map_add' := fun X Y ↦ by rw [Matrix.trace_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] }
  have hre_int : (∫ s in (0 : ℝ)..t, F s).trace.re = ∫ s in (0 : ℝ)..t, (F s).trace.re :=
    (reTrLin.toContinuousLinearMap.intervalIntegral_comp_comm
      ((continuous_freeStep_jump_local A (L k) P).intervalIntegrable 0 t)).symm
  have hpt : ∫ s in (0 : ℝ)..t, (F s).trace.re = ∫ s in (0 : ℝ)..t, (F s).traceNorm :=
    intervalIntegral.integral_congr fun s _ ↦
      ((hP.mul_mul_conjTranspose_same (NormedSpace.exp (s • A))).mul_mul_conjTranspose_same
        (L k)).traceNorm_eq_re_trace.symm
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hre_int, hpt]

/-- Schatten-$1$ non-expansiveness of $\varrho \mapsto \mathrm{e}^{t A}\varrho\,
\mathrm{e}^{t A^\dagger}$ on Hermitian matrices: for Hermitian $H$, nonnegative decay rates
$\gamma_k \ge 0$, Hermitian $\varrho$, and $t \ge 0$,
$\|\mathrm{e}^{t A} \varrho \mathrm{e}^{t A^\dagger}\|_1 \le \|\varrho\|_1$. -/
theorem traceNorm_exp_effGen_conj_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • effGen H γ L) * ϱ *
      (NormedSpace.exp (t • effGen H γ L))ᴴ).traceNorm ≤ ϱ.traceNorm := by
  let A := effGen H γ L
  have hmod_psd := posSemidef_matrixModulus ϱ
  have hterm_psd := hmod_psd.mul_mul_conjTranspose_same (NormedSpace.exp (t • A))
  have htr_eq : (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).trace.re +
      (∑ k : κ, (γ k : ℂ) •
        ∫ s in (0 : ℝ)..t,
          L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
            (L k)ᴴ).trace.re = ϱ.traceNorm := by
    have hstep := congrArg Complex.re (trace_freeStep hH γ L ht (matrixModulus ϱ))
    rw [freeStep_def] at hstep; dsimp only at hstep
    rwa [Matrix.trace_add, Complex.add_re, re_trace_matrixModulus_eq_traceNorm] at hstep
  have hdiss_nn : 0 ≤ (∑ k : κ, (γ k : ℂ) •
      ∫ s in (0 : ℝ)..t,
        L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
          (L k)ᴴ).trace.re := by
    rw [re_trace_dissipative_integral_eq_sum_traceNorm A γ L hmod_psd t]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ k)
      (intervalIntegral.integral_nonneg ht fun s _ ↦ Matrix.traceNorm_nonneg _)
  calc (NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ).traceNorm
      ≤ (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).traceNorm :=
        traceNorm_mul_conjTranspose_le_matrixModulus (NormedSpace.exp (t • A)) hϱ
    _ = (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).trace.re := by
        rw [hterm_psd.traceNorm_eq_re_trace, RCLike.re_to_complex]
    _ ≤ ϱ.traceNorm := by linarith

/-- Schatten-$1$ non-expansiveness of $\mathrm{e}^{t A} X \mathrm{e}^{t A^\dagger}$ for an
arbitrary (not necessarily Hermitian) matrix $X \in M_n(\mathbb{C})$ when $H$ is Hermitian,
$\gamma_k \ge 0$ for all $k$, and $t \ge 0$. -/
theorem traceNorm_exp_effGen_conj_le_any {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    (X : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • effGen H γ L) * X *
      (NormedSpace.exp (t • effGen H γ L))ᴴ).traceNorm ≤ X.traceNorm := by
  let A := effGen H γ L
  calc (NormedSpace.exp (t • A) * X * (NormedSpace.exp (t • A))ᴴ).traceNorm
      ≤ (NormedSpace.exp (t • A) * X).traceNorm * ‖(NormedSpace.exp (t • A))ᴴ‖ :=
        traceNorm_mul_le_mul_l2_opNorm _ _
    _ ≤ (NormedSpace.exp (t • A) * X).traceNorm * 1 :=
        mul_le_mul_of_nonneg_left
          (l2_opNorm_conjTranspose_exp_smul_effGen_le_one hH hγ L ht) (Matrix.traceNorm_nonneg _)
    _ = (NormedSpace.exp (t • A) * X).traceNorm := mul_one _
    _ ≤ ‖NormedSpace.exp (t • A)‖ * X.traceNorm := traceNorm_mul_le_l2_opNorm_mul _ _
    _ ≤ 1 * X.traceNorm :=
        mul_le_mul_of_nonneg_right (l2_opNorm_exp_smul_effGen_le_one hH hγ L ht) X.traceNorm_nonneg
    _ = X.traceNorm := one_mul _

/-- Schatten-$1$ non-expansiveness of the single-step FREE superoperator `freeStep` on Hermitian
matrices: for Hermitian $H$, nonnegative decay rates $\gamma_k \ge 0$, Hermitian $\varrho$, and
$t \ge 0$, $\|\mathrm{freeStep}(H, \gamma, L, t, \varrho)\|_1 \le \|\varrho\|_1$. -/
theorem traceNorm_freeStep_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    (freeStep H γ L t ϱ).traceNorm ≤ ϱ.traceNorm := by
  let A := effGen H γ L
  have hmod_psd := posSemidef_matrixModulus ϱ
  have hterm_psd := hmod_psd.mul_mul_conjTranspose_same (NormedSpace.exp (t • A))
  have hsum_le :
      (∑ k : κ, (γ k : ℂ) •
        ∫ s in (0 : ℝ)..t,
          L k * (NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) *
            (L k)ᴴ).traceNorm ≤
      ∑ k : κ, γ k *
        ∫ s in (0 : ℝ)..t,
          (L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
            (L k)ᴴ).traceNorm := by
    refine (traceNorm_sum_le_local Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg (hγ k)]
    refine mul_le_mul_of_nonneg_left ?_ (hγ k)
    have hF1 := continuous_freeStep_jump_local A (L k) ϱ
    have hF2 := continuous_freeStep_jump_local A (L k) (matrixModulus ϱ)
    refine (traceNorm_intervalIntegral_le_of_continuous ht hF1).trans
      (intervalIntegral.integral_mono_on ht ((continuous_traceNorm.comp hF1).intervalIntegrable 0 t)
        ((continuous_traceNorm.comp hF2).intervalIntegrable 0 t) fun s _ ↦ ?_)
    have hassoc (X : Matrix n n ℂ) :
        L k * (NormedSpace.exp (s • A) * X * (NormedSpace.exp (s • A))ᴴ) * (L k)ᴴ =
          (L k * NormedSpace.exp (s • A)) * X * (L k * NormedSpace.exp (s • A))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hassoc ϱ, hassoc (matrixModulus ϱ)]
    exact traceNorm_mul_conjTranspose_le_matrixModulus (L k * NormedSpace.exp (s • A)) hϱ
  have htr_eq : (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).trace.re +
      ∑ k : κ, γ k *
        ∫ s in (0 : ℝ)..t,
          (L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
            (L k)ᴴ).traceNorm = ϱ.traceNorm := by
    have hstep := congrArg Complex.re (trace_freeStep hH γ L ht (matrixModulus ϱ))
    rw [freeStep_def] at hstep; dsimp only at hstep
    rwa [Matrix.trace_add, Complex.add_re,
      re_trace_dissipative_integral_eq_sum_traceNorm A γ L hmod_psd t,
      re_trace_matrixModulus_eq_traceNorm] at hstep
  rw [freeStep_def]; dsimp only
  calc (NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ +
          ∑ k : κ, (γ k : ℂ) •
            ∫ s in (0 : ℝ)..t,
              L k * (NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) *
                (L k)ᴴ).traceNorm
      ≤ (NormedSpace.exp (t • A) * ϱ * (NormedSpace.exp (t • A))ᴴ).traceNorm +
          (∑ k : κ, (γ k : ℂ) •
            ∫ s in (0 : ℝ)..t,
              L k * (NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) *
                (L k)ᴴ).traceNorm := Matrix.traceNorm_add_le _ _
    _ ≤ (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).traceNorm +
          ∑ k : κ, γ k *
            ∫ s in (0 : ℝ)..t,
              (L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
                (L k)ᴴ).traceNorm :=
        add_le_add (traceNorm_mul_conjTranspose_le_matrixModulus _ hϱ) hsum_le
    _ = (NormedSpace.exp (t • A) * matrixModulus ϱ * (NormedSpace.exp (t • A))ᴴ).trace.re +
          ∑ k : κ, γ k *
            ∫ s in (0 : ℝ)..t,
              (L k * (NormedSpace.exp (s • A) * matrixModulus ϱ * (NormedSpace.exp (s • A))ᴴ) *
                (L k)ᴴ).traceNorm := by
        rw [hterm_psd.traceNorm_eq_re_trace, RCLike.re_to_complex]
    _ = ϱ.traceNorm := htr_eq

/-- Exact Taylor expansion of $\mathrm{e}^{s M} \varrho \mathrm{e}^{s M^\dagger}$ around the right
endpoint $\tau$:
$\mathrm{e}^{s M} \varrho \mathrm{e}^{s M^\dagger} = \mathrm{e}^{\tau M} \varrho
\mathrm{e}^{\tau M^\dagger} - \int_s^\tau \mathrm{e}^{\mu M}(M\varrho + \varrho M^\dagger)
\mathrm{e}^{\mu M^\dagger}\,\mathrm{d}\mu$. -/
theorem exp_smul_conj_eq_sub_integral (M ϱ : Matrix n n ℂ) (s τ : ℝ) :
    NormedSpace.exp (s • M) * ϱ * (NormedSpace.exp (s • M))ᴴ =
      NormedSpace.exp (τ • M) * ϱ * (NormedSpace.exp (τ • M))ᴴ -
        ∫ μ in s..τ, NormedSpace.exp (μ • M) * (M * ϱ + ϱ * Mᴴ) * (NormedSpace.exp (μ • M))ᴴ := by
  let g : ℝ → Matrix n n ℂ :=
    fun μ ↦ NormedSpace.exp (μ • M) * (M * ϱ + ϱ * Mᴴ) * (NormedSpace.exp (μ • M))ᴴ
  have hg_cont : Continuous g :=
    (((differentiable_exp_smul_const ℝ M).continuous).mul continuous_const).mul
      (continuous_star.comp (differentiable_exp_smul_const ℝ M).continuous)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun μ _ ↦ hasDerivAt_exp_smul_conj M ϱ μ) (hg_cont.intervalIntegrable s τ)
  change NormedSpace.exp (s • M) * ϱ * (NormedSpace.exp (s • M))ᴴ =
    NormedSpace.exp (τ • M) * ϱ * (NormedSpace.exp (τ • M))ᴴ - ∫ μ in s..τ, g μ
  rw [hftc]; abel

private lemma integral_tau_sub_eq (τ : ℝ) : ∫ s in (0 : ℝ)..τ, (τ - s) = τ ^ 2 / 2 := by
  let F : ℝ → ℝ := fun s ↦ -(τ - s) ^ 2 / 2
  have hderiv (s : ℝ) : HasDerivAt F (τ - s) s := by
    have hsub : HasDerivAt (fun u : ℝ ↦ τ - u) (-1 : ℝ) s := (hasDerivAt_id s).const_sub τ
    convert ((hsub.pow 2).neg.div_const 2) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 τ)]
  simp only [F]; ring

/-- Right-endpoint quadrature error bound in the Schatten-$1$ norm: for Hermitian $H$, nonnegative
decay rates $\gamma_k \ge 0$, Hermitian $\varrho$, and $\tau \ge 0$,
$\bigl\|\int_0^\tau \mathrm{e}^{s A}\varrho\,\mathrm{e}^{s A^\dagger}\,\mathrm{d}s -
\tau \mathrm{e}^{\tau A}\varrho\,\mathrm{e}^{\tau A^\dagger}\bigr\|_1 \le
\|A\|_1 \tau^2 \|\varrho\|_1$. -/
theorem traceNorm_integral_exp_effGen_conj_sub_smul_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((∫ s in (0 : ℝ)..τ,
        NormedSpace.exp (s • effGen H γ L) * ϱ * (NormedSpace.exp (s • effGen H γ L))ᴴ) -
      (τ : ℂ) • (NormedSpace.exp (τ • effGen H γ L) * ϱ *
        (NormedSpace.exp (τ • effGen H γ L))ᴴ)).traceNorm ≤
      (effGen H γ L).traceNorm * τ ^ 2 * ϱ.traceNorm := by
  let A := effGen H γ L
  let K : Matrix n n ℂ := A * ϱ + ϱ * Aᴴ
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hϱ.eq, add_comm]
  have hK_tn : K.traceNorm ≤ 2 * A.traceNorm * ϱ.traceNorm := by
    calc (A * ϱ + ϱ * Aᴴ).traceNorm
        ≤ (A * ϱ).traceNorm + (ϱ * Aᴴ).traceNorm := Matrix.traceNorm_add_le _ _
      _ ≤ A.traceNorm * ϱ.traceNorm + ϱ.traceNorm * Aᴴ.traceNorm :=
          add_le_add (traceNorm_mul_le A ϱ) (traceNorm_mul_le ϱ Aᴴ)
      _ = 2 * A.traceNorm * ϱ.traceNorm := by rw [Matrix.traceNorm_conjTranspose]; ring
  let g : ℝ → Matrix n n ℂ :=
    fun μ ↦ NormedSpace.exp (μ • A) * K * (NormedSpace.exp (μ • A))ᴴ
  have hg_cont : Continuous g :=
    (((differentiable_exp_smul_const ℝ A).continuous).mul continuous_const).mul
      (continuous_star.comp (differentiable_exp_smul_const ℝ A).continuous)
  let Φ : ℝ → Matrix n n ℂ := fun s ↦ ∫ μ in s..τ, g μ
  have hΦ_eq : Φ = fun s ↦
      NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ -
        NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ := by
    funext s; have hexp := exp_smul_conj_eq_sub_integral A ϱ s τ; dsimp only [Φ, g, K]
    rw [hexp]; abel
  have hΦ_cont : Continuous Φ := by
    rw [hΦ_eq]; exact continuous_const.sub ((((differentiable_exp_smul_const ℝ A).continuous).mul
      continuous_const).mul (continuous_star.comp (differentiable_exp_smul_const ℝ A).continuous))
  have hdiff_eq :
      (∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ) -
        (τ : ℂ) • (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) =
      -(∫ s in (0 : ℝ)..τ, Φ s) := by
    have hint_sub :
        ∫ s in (0 : ℝ)..τ, Φ s =
          (∫ _ in (0 : ℝ)..τ, NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) -
          ∫ s in (0 : ℝ)..τ, NormedSpace.exp (s • A) * ϱ * (NormedSpace.exp (s • A))ᴴ := by
      rw [hΦ_eq]
      exact intervalIntegral.integral_sub intervalIntegrable_const
        (((((differentiable_exp_smul_const ℝ A).continuous).mul continuous_const).mul
          (continuous_star.comp (differentiable_exp_smul_const ℝ A).continuous)).intervalIntegrable
          0 τ)
    have hconst :
        (∫ _ in (0 : ℝ)..τ, NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) =
          (τ : ℂ) • (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) := by
      rw [intervalIntegral.integral_const, sub_zero]; ext i j; exact Complex.real_smul
    rw [hint_sub, hconst, neg_sub]
  have hΦ_bound (s : ℝ) (hs : s ∈ Set.Icc 0 τ) :
      (Φ s).traceNorm ≤ (τ - s) * (2 * A.traceNorm * ϱ.traceNorm) := by
    calc (∫ μ in s..τ, g μ).traceNorm
        ≤ ∫ μ in s..τ, (g μ).traceNorm := traceNorm_intervalIntegral_le_of_continuous hs.2 hg_cont
      _ ≤ ∫ _ in s..τ, (2 * A.traceNorm * ϱ.traceNorm) := by
          refine intervalIntegral.integral_mono_on hs.2
            ((continuous_traceNorm.comp hg_cont).intervalIntegrable s τ)
            intervalIntegrable_const fun μ hμ ↦ ?_
          exact (traceNorm_exp_effGen_conj_le hH hγ L hK_herm (hs.1.trans hμ.1)).trans hK_tn
      _ = (τ - s) * (2 * A.traceNorm * ϱ.traceNorm) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hdiff_eq, Matrix.traceNorm_neg]
  calc (∫ s in (0 : ℝ)..τ, Φ s).traceNorm
      ≤ ∫ s in (0 : ℝ)..τ, (Φ s).traceNorm := traceNorm_intervalIntegral_le_of_continuous hτ hΦ_cont
    _ ≤ ∫ s in (0 : ℝ)..τ, (τ - s) * (2 * A.traceNorm * ϱ.traceNorm) :=
        intervalIntegral.integral_mono_on hτ
          ((continuous_traceNorm.comp hΦ_cont).intervalIntegrable 0 τ)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 τ)
          fun s hs ↦ hΦ_bound s hs
    _ = (∫ s in (0 : ℝ)..τ, (τ - s)) * (2 * A.traceNorm * ϱ.traceNorm) := by
        rw [intervalIntegral.integral_mul_const]
    _ = A.traceNorm * τ ^ 2 * ϱ.traceNorm := by rw [integral_tau_sub_eq τ]; ring

/-- Reformulation of `traceNorm_integral_exp_effGen_conj_sub_smul_le` in terms of
`freeLyapunovIntegral`. -/
theorem traceNorm_freeLyapunovIntegral_sub_smul_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    (freeLyapunovIntegral (effGen H γ L) τ ϱ -
      (τ : ℂ) • (NormedSpace.exp (τ • effGen H γ L) * ϱ *
        (NormedSpace.exp (τ • effGen H γ L))ᴴ)).traceNorm ≤
      (effGen H γ L).traceNorm * τ ^ 2 * ϱ.traceNorm := by
  rw [freeLyapunovIntegral_def]
  exact traceNorm_integral_exp_effGen_conj_sub_smul_le hH hγ L hϱ hτ

end ContractionAndQuadrature

/-! ### 3. Structural Error Constants $C_1$, $C_2$, and $c_1$ -/

section ErrorConstants

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- Weighted jump-operator Schatten-$1$ constant $C_1 := \sum_{k \in \kappa} \gamma_k \|L_k\|_1^2$.
-/
def jumpTraceNormConst (γ : κ → ℝ) (L : κ → Matrix n n ℂ) : ℝ :=
  ∑ k : κ, γ k * (L k).traceNorm ^ 2

/-- Definitional expansion of `jumpTraceNormConst`. -/
theorem jumpTraceNormConst_def (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    jumpTraceNormConst γ L = ∑ k : κ, γ k * (L k).traceNorm ^ 2 := by rfl

@[simp, grind =]
theorem jumpTraceNormConst_zero_left (L : κ → Matrix n n ℂ) :
    jumpTraceNormConst (fun _ ↦ 0) L = 0 := by simp [jumpTraceNormConst]

@[simp, grind =]
theorem jumpTraceNormConst_zero_right (γ : κ → ℝ) :
    jumpTraceNormConst γ (fun _ ↦ (0 : Matrix n n ℂ)) = 0 := by simp [jumpTraceNormConst]

/-- Nonnegativity of $C_1 = \mathrm{jumpTraceNormConst}(\gamma, L)$ when $\gamma_k \ge 0$ for all
$k$. -/
theorem jumpTraceNormConst_nonneg {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ) :
    0 ≤ jumpTraceNormConst γ L :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hγ k) (sq_nonneg _)

/-- Effective-generator Schatten-$1$ constant $C_2 := \|A\|_1 =
\|\mathrm{effGen}(H, \gamma, L)\|_1$. -/
def effGenTraceNormConst (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) : ℝ :=
  (effGen H γ L).traceNorm

/-- Definitional expansion of `effGenTraceNormConst`. -/
theorem effGenTraceNormConst_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    effGenTraceNormConst H γ L = (effGen H γ L).traceNorm := by rfl

/-- Nonnegativity of $C_2 = \mathrm{effGenTraceNormConst}(H, \gamma, L)$. -/
theorem effGenTraceNormConst_nonneg (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) :
    0 ≤ effGenTraceNormConst H γ L :=
  Matrix.traceNorm_nonneg _

/-- Sharp global error constant
$c_1 := \frac{1}{2} C_1^2 + C_1 C_2 + \frac{1}{3} C_1 C_2^2 T$ of the Full-Rank Exponential Euler
scheme on $[0, T]$. -/
def freeErrorConst (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * jumpTraceNormConst γ L ^ 2 +
    jumpTraceNormConst γ L * effGenTraceNormConst H γ L +
    (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T

/-- Definitional expansion of `freeErrorConst`. -/
theorem freeErrorConst_def (H : Matrix n n ℂ) (γ : κ → ℝ) (L : κ → Matrix n n ℂ) (T : ℝ) :
    freeErrorConst H γ L T =
      (1 / 2 : ℝ) * jumpTraceNormConst γ L ^ 2 +
        jumpTraceNormConst γ L * effGenTraceNormConst H γ L +
        (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T := by rfl

/-- Nonnegativity of $c_1 = \mathrm{freeErrorConst}(H, \gamma, L, T)$ for $\gamma_k \ge 0$ and
$T \ge 0$. -/
theorem freeErrorConst_nonneg (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ freeErrorConst H γ L T := by
  have hC₁ := jumpTraceNormConst_nonneg hγ L
  have hC₂ := effGenTraceNormConst_nonneg H γ L
  rw [freeErrorConst_def]; positivity

/-- Strict positivity of $c_1 = \mathrm{freeErrorConst}(H, \gamma, L, T)$ whenever $C_1 > 0$ and
$T \ge 0$. -/
theorem freeErrorConst_pos (H : Matrix n n ℂ) {γ : κ → ℝ} (L : κ → Matrix n n ℂ)
    (hC₁ : 0 < jumpTraceNormConst γ L) {T : ℝ} (hT : 0 ≤ T) :
    0 < freeErrorConst H γ L T := by
  have hC₂ := effGenTraceNormConst_nonneg H γ L
  rw [freeErrorConst_def]; positivity

/-- Monotonicity of `freeErrorConst H γ L T` with respect to the time horizon $T$ when
$\gamma_k \ge 0$. -/
theorem freeErrorConst_mono_right (H : Matrix n n ℂ) {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (L : κ → Matrix n n ℂ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    freeErrorConst H γ L T₁ ≤ freeErrorConst H γ L T₂ := by
  have hC₁ := jumpTraceNormConst_nonneg hγ L
  rw [freeErrorConst_def, freeErrorConst_def]
  have hmul : (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T₁ ≤
      (1 / 3 : ℝ) * jumpTraceNormConst γ L * effGenTraceNormConst H γ L ^ 2 * T₂ :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  linarith

end ErrorConstants

section DissipatedQuadrature

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Dissipated right-endpoint quadrature error bound: for Hermitian $H$, nonnegative decay rates
$\gamma_k \ge 0$, Hermitian $\varrho$, and $\tau \ge 0$, replacing the Lyapunov integral in
`freeStep` by $\tau \mathrm{e}^{\tau A}\varrho\,\mathrm{e}^{\tau A^\dagger}$ incurs Schatten-$1$
error at most $C_1 C_2 \tau^2 \|\varrho\|_1$. -/
theorem traceNorm_freeStep_sub_quadrature_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) (L : κ → Matrix n n ℂ)
    {ϱ : Matrix n n ℂ} (hϱ : ϱ.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    (freeStep H γ L τ ϱ -
      (NormedSpace.exp (τ • effGen H γ L) * ϱ * (NormedSpace.exp (τ • effGen H γ L))ᴴ +
        ∑ k : κ, ((τ : ℂ) * (γ k : ℂ)) •
          (L k * (NormedSpace.exp (τ • effGen H γ L) * ϱ *
            (NormedSpace.exp (τ • effGen H γ L))ᴴ) * (L k)ᴴ))).traceNorm ≤
      jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 * ϱ.traceNorm := by
  let A := effGen H γ L
  let ω := freeLyapunovIntegral A τ ϱ -
    (τ : ℂ) • (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ)
  have hsub_eq :
      freeStep H γ L τ ϱ -
        (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ +
          ∑ k : κ, ((τ : ℂ) * (γ k : ℂ)) •
            (L k * (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) * (L k)ᴴ)) =
      ∑ k : κ, (γ k : ℂ) • (L k * ω * (L k)ᴴ) := by
    rw [freeStep_eq_freeLyapunovIntegral H γ L τ ϱ]
    change (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, (γ k : ℂ) • (L k * freeLyapunovIntegral A τ ϱ * (L k)ᴴ)) -
      (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ +
        ∑ k : κ, ((τ : ℂ) * (γ k : ℂ)) •
          (L k * (NormedSpace.exp (τ • A) * ϱ * (NormedSpace.exp (τ • A))ᴴ) * (L k)ᴴ)) = _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [ω]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul, mul_comm (γ k : ℂ) (τ : ℂ)]
  have hω : ω.traceNorm ≤ effGenTraceNormConst H γ L * τ ^ 2 * ϱ.traceNorm := by
    rw [effGenTraceNormConst_def]; exact traceNorm_freeLyapunovIntegral_sub_smul_le hH hγ L hϱ hτ
  rw [hsub_eq]
  calc (∑ k : κ, (γ k : ℂ) • (L k * ω * (L k)ᴴ)).traceNorm
      ≤ ∑ k : κ, ((γ k : ℂ) • (L k * ω * (L k)ᴴ)).traceNorm := traceNorm_sum_le_local Finset.univ _
    _ ≤ ∑ k : κ, (γ k * (L k).traceNorm ^ 2) * ω.traceNorm := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_of_nonneg (hγ k)]
        calc γ k * (L k * ω * (L k)ᴴ).traceNorm
            ≤ γ k * ((L k).traceNorm ^ 2 * ω.traceNorm) :=
              mul_le_mul_of_nonneg_left (traceNorm_conj_le (L k) ω) (hγ k)
          _ = (γ k * (L k).traceNorm ^ 2) * ω.traceNorm := by ring
    _ = jumpTraceNormConst γ L * ω.traceNorm := by rw [← Finset.sum_mul, jumpTraceNormConst_def]
    _ ≤ jumpTraceNormConst γ L * (effGenTraceNormConst H γ L * τ ^ 2 * ϱ.traceNorm) :=
        mul_le_mul_of_nonneg_left hω (jumpTraceNormConst_nonneg hγ L)
    _ = jumpTraceNormConst γ L * effGenTraceNormConst H γ L * τ ^ 2 * ϱ.traceNorm := by ring

end DissipatedQuadrature

end Papers.arxiv_2408_13601
