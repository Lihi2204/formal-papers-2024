module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Meixia Tao, Yaping
   Sun, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "MambaJSCC: Adaptive Deep Joint Source-Channel
   Coding with Generalized State Space Model", arXiv:2409.16592 (v1),
   https://arxiv.org/abs/2409.16592v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2409_16592.ContinuousAndDiscreteSSM
public import Papers.arxiv_2409_16592.GssmAndGlobalCapture

import PaperLib.Analysis.Matrix.RealExponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mamba Selective Parameterization, CSI Forgetting, and CSI-ReST Channel Adaptation

This module formalizes the selective Mamba state-space parameterization, exponential CSI
forgetting analysis, the zero-parameter / zero-MAC CSI-ReST residual-state refresh mechanism, and
the full bidirectional two-GSSM module from Wu et al., *MambaJSCC: Adaptive Deep Joint
Source-Channel Coding with Generalized State Space Model* (`arXiv:2409.16592v1`), in Lean with
standard axioms:

1. **Mamba selective parameterization and ZOH discretization**: parameter record `MambaSsmParams`,
   data-dependent step size `mambaDelta` (positivity and continuity), and discrete coefficient
   constructor `mambaDiscretize` (invertibility, positive determinant, and `(0, 1)` diagonal
   forgetting factors).
2. **CSI forgetting analysis**: `L^∞` operator-norm bound on `ssmTransitionProd`, exponential
   decay of initial-state response `ssmInitResponse` (`abs_ssmInitResponse_le`,
   `tendsto_ssmInitResponse_zero`), and explicit rational bounds on `500`-step forgetting factors.
3. **CSI-ReST coordinate refresh and anti-forgetting guarantee**: coordinate injection
   `injectCsiCoord`, recurrent update `csiRestStep`, hidden-state trajectory `csiRestState`,
   sequence operator `csiRestSsmOp`, periodic refresh identity `csiRestState_zero_idx_eq_snr`,
   no-refresh equivalence `csiRestSsmOp_eq_ssmOp_of_no_refresh`, joint linearity and affine
   decomposition `csiRestSsmOp_affine_decomp`, and the uniform horizon-independent lower bound
   `csiRestState_zero_idx_ge` and `csiRestSsmOp_ge`.
4. **Full two-GSSM with CSI-ReST, zero overhead, and source erratum witness**: `csiRestGssm`,
   `csiRestBiGssm`, `csiRestBiGssmIdRev`, parameter and MAC counts (`mambaSsmParamCount`,
   `biGssmParamCount`, `biGssmMacCount`) proving zero extra parameters and zero extra MACs across
   all refresh intervals `l_s`, and a concrete counterexample for the duplicate-subscript typo
   together with a non-vacuity witness.

## Main declarations

- `Papers.arxiv_2409_16592.MambaSsmParams`, `Papers.arxiv_2409_16592.mambaDelta`,
  `Papers.arxiv_2409_16592.mambaDiscretize`,
  `Papers.arxiv_2409_16592.isUnit_mambaDiscretize_A`,
  `Papers.arxiv_2409_16592.det_mambaDiscretize_A_pos`,
  `Papers.arxiv_2409_16592.mambaDiscretize_A_diagonal`,
  `Papers.arxiv_2409_16592.mambaDiscretize_A_diagonal_forgetting`.
- `Papers.arxiv_2409_16592.ssmInitResponse`,
  `Papers.arxiv_2409_16592.linfty_opNorm_ssmTransitionProd_le`,
  `Papers.arxiv_2409_16592.abs_ssmInitResponse_le`,
  `Papers.arxiv_2409_16592.tendsto_ssmInitResponse_zero`,
  `Papers.arxiv_2409_16592.forgetting_095_097_pow_500_lt`,
  `Papers.arxiv_2409_16592.forgetting_mid_pow_500_bounds`.
- `Papers.arxiv_2409_16592.injectCsiCoord`, `Papers.arxiv_2409_16592.csiRestStep`,
  `Papers.arxiv_2409_16592.csiRestState`, `Papers.arxiv_2409_16592.csiRestSsmOp`,
  `Papers.arxiv_2409_16592.csiRestState_zero_idx_eq_snr`,
  `Papers.arxiv_2409_16592.csiRestSsmOp_eq_ssmOp_of_no_refresh`,
  `Papers.arxiv_2409_16592.csiRestSsmOp_affine_decomp`,
  `Papers.arxiv_2409_16592.csiRestState_zero_idx_ge`,
  `Papers.arxiv_2409_16592.csiRestSsmOp_ge`.
- `Papers.arxiv_2409_16592.csiRestGssm`, `Papers.arxiv_2409_16592.csiRestBiGssm`,
  `Papers.arxiv_2409_16592.csiRestBiGssmIdRev`,
  `Papers.arxiv_2409_16592.mambaSsmParamCount`,
  `Papers.arxiv_2409_16592.biGssmParamCount`, `Papers.arxiv_2409_16592.biGssmMacCount`,
  `Papers.arxiv_2409_16592.csiRestPeriodicRefreshCount`,
  `Papers.arxiv_2409_16592.csiRestRefreshCount_zero`,
  `Papers.arxiv_2409_16592.csiRestPeriodicRefreshCount_zero`,
  `Papers.arxiv_2409_16592.csiRestRefreshCount_eq_one_add_periodic`,
  `Papers.arxiv_2409_16592.csiRestBiGssm_eq_sum_scanRecover`,
  `Papers.arxiv_2409_16592.erratum2_duplicate_y_kappa1_ne`,
  `Papers.arxiv_2409_16592.exists_nontrivial_csiRest_mamba_witness`.

## Source correspondence

From `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section III.B (initial-state expansion, Remark 2,
  Remark 3): `ssmInitResponse`, `linfty_opNorm_ssmTransitionProd_le`, `abs_ssmInitResponse_le`,
  `tendsto_ssmInitResponse_zero`, `forgetting_095_097_pow_500_lt`,
  `forgetting_mid_pow_500_bounds`, `injectCsiCoord`, `csiRestStep`, `csiRestState`,
  `csiRestSsmOp`, `csiRestState_zero_idx_eq_snr`, `csiRestSsmOp_eq_ssmOp_of_no_refresh`,
  `csiRestSsmOp_affine_decomp`, `csiRestState_zero_idx_ge`, `csiRestSsmOp_ge`.
- Section III.C (Algorithm 1 and Mamba discretization equations): `MambaSsmParams`,
  `mambaDelta`, `mambaDiscretize`, `csiRestGssm`, `csiRestBiGssm`, `csiRestBiGssmIdRev`,
  `mambaSsmParamCount`, `biGssmParamCount`, `biGssmMacCount`,
  `csiRestBiGssm_eq_sum_scanRecover`, `erratum2_duplicate_y_kappa1_ne`.

## Formalization Notes

In `arXiv:2409.16592v1`, both line 14 of Algorithm 1 and the
corresponding display equation in Section III.C print
$\mathbf{u}_i = \mathbf{y}_i^{\kappa_1} + \mathbf{y}_i^{\kappa_1} =
\mathbf{R}_{\kappa_1}^{-1}\mathbf{y}_i^1 + \mathbf{R}_{\kappa_2}^{-1}\mathbf{y}_i^2$,
repeating $\mathbf{y}_i^{\kappa_1}$ on the middle expression whereas the right-hand side and
Fig. 2(b) combine $\mathbf{y}_i^{\kappa_1} + \mathbf{y}_i^{\kappa_2}$. The theorem
`erratum2_duplicate_y_kappa1_ne` exhibits non-degenerate Mamba parameters where
$\mathbf{y}_i^{\kappa_1} + \mathbf{y}_i^{\kappa_1} \ne
\mathbf{y}_i^{\kappa_1} + \mathbf{y}_i^{\kappa_2}$, and `csiRestBiGssm_eq_sum_scanRecover`
formalizes the intended sum.
-/

namespace Papers.arxiv_2409_16592

public section

open Matrix

/-! ### Mamba selective parameterization and ZOH discretization -/

section MambaParams

/-- Learnable parameters of a single selective Mamba GSSM module with parameter-generation space
dimension $O$ and latent state dimension $N$:
$\mathbf{G} \in \mathbb{R}^{1 \times O}$, $\mathbf{H}_d \in \mathbb{R}^{O \times 1}$,
$\delta \in \mathbb{R}$, $\mathbf{H}_b, \mathbf{H}_c \in \mathbb{R}^{N \times 1}$, and
$\tilde{\mathbf{A}} \in \mathbb{R}^{N \times N}$. -/
@[ext]
structure MambaSsmParams (O N : ℕ) where
  /-- Input-to-step projection row vector $\mathbf{G} \in \mathbb{R}^{1 \times O}$. -/
  G : Fin O → ℝ
  /-- Step-size projection column vector $\mathbf{H}_d \in \mathbb{R}^{O \times 1}$. -/
  Hd : Fin O → ℝ
  /-- Scalar step-size bias $\delta \in \mathbb{R}$. -/
  delta : ℝ
  /-- Input-matrix projection vector $\mathbf{H}_b \in \mathbb{R}^N$. -/
  Hb : Fin N → ℝ
  /-- Output-matrix projection vector $\mathbf{H}_c \in \mathbb{R}^N$. -/
  Hc : Fin N → ℝ
  /-- Continuous-time state matrix $\tilde{\mathbf{A}} \in \mathbb{R}^{N \times N}$. -/
  Atilde : Matrix (Fin N) (Fin N) ℝ

/-- Selective Mamba discretization step size
$\Delta(x) = \mathrm{softplus}(x (\mathbf{G} \cdot \mathbf{H}_d) + \delta)$. -/
noncomputable def mambaDelta {O N : ℕ} (θ : MambaSsmParams O N) (x : ℝ) : ℝ :=
  Real.softplus (x * (θ.G ⬝ᵥ θ.Hd) + θ.delta)

/-- Definitional unfolding of `mambaDelta`. -/
theorem mambaDelta_def {O N : ℕ} (θ : MambaSsmParams O N) (x : ℝ) :
    mambaDelta θ x = Real.softplus (x * (θ.G ⬝ᵥ θ.Hd) + θ.delta) := by rfl

/-- The selective step size `mambaDelta θ x` is strictly positive everywhere. -/
theorem mambaDelta_pos {O N : ℕ} (θ : MambaSsmParams O N) (x : ℝ) : 0 < mambaDelta θ x :=
  Real.softplus_pos _

/-- The selective step size map $x \mapsto \Delta(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_mambaDelta {O N : ℕ} (θ : MambaSsmParams O N) : Continuous (mambaDelta θ) :=
  Real.continuous_softplus.comp ((continuous_id.mul continuous_const).add continuous_const)

/-- Zero-order hold (ZOH) selective discretization mapping `MambaSsmParams O N` and input
sequence `x : Fin T → ℝ` to discrete SSM coefficients with
$\mathbf{A}_t = \exp(\Delta_t \tilde{\mathbf{A}})$,
$\mathbf{B}_t = (\Delta_t x_t) \mathbf{H}_b$, and $\mathbf{C}_t = x_t \mathbf{H}_c$. -/
noncomputable def mambaDiscretize {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ) :
    DiscreteSsmCoeffs ℝ T N where
  A t := NormedSpace.exp (mambaDelta θ (x t) • θ.Atilde)
  B t := (mambaDelta θ (x t) * x t) • θ.Hb
  C t := x t • θ.Hc

/-- Definitional record unfolding of `mambaDiscretize`. -/
theorem mambaDiscretize_def {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ) :
    mambaDiscretize θ x =
      { A := fun t ↦ NormedSpace.exp (mambaDelta θ (x t) • θ.Atilde)
        B := fun t ↦ (mambaDelta θ (x t) * x t) • θ.Hb
        C := fun t ↦ x t • θ.Hc } := by rfl

/-- Step-`t` state matrix of `mambaDiscretize θ x`. -/
@[simp, grind =]
lemma mambaDiscretize_A {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ) (t : Fin T) :
    (mambaDiscretize θ x).A t = NormedSpace.exp (mambaDelta θ (x t) • θ.Atilde) := by rfl

/-- Step-`t` input vector of `mambaDiscretize θ x`. -/
@[simp, grind =]
lemma mambaDiscretize_B {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ) (t : Fin T) :
    (mambaDiscretize θ x).B t = (mambaDelta θ (x t) * x t) • θ.Hb := by rfl

/-- Step-`t` output vector of `mambaDiscretize θ x`. -/
@[simp, grind =]
lemma mambaDiscretize_C {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ) (t : Fin T) :
    (mambaDiscretize θ x).C t = x t • θ.Hc := by rfl

/-- Every ZOH-discretized state matrix `(mambaDiscretize θ x).A t` is invertible (`IsUnit`). -/
theorem isUnit_mambaDiscretize_A {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ)
    (t : Fin T) : IsUnit ((mambaDiscretize θ x).A t) :=
  Matrix.isUnit_exp _

/-- Every ZOH-discretized state matrix `(mambaDiscretize θ x).A t` has strictly positive
determinant. -/
theorem det_mambaDiscretize_A_pos {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ)
    (t : Fin T) : 0 < ((mambaDiscretize θ x).A t).det :=
  Matrix.det_exp_pos _

/-- Diagonal evaluation of `(mambaDiscretize θ x).A t` when `θ.Atilde = Matrix.diagonal d`. -/
theorem mambaDiscretize_A_diagonal {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ)
    {d : Fin N → ℝ} (hA : θ.Atilde = Matrix.diagonal d) (t : Fin T) :
    (mambaDiscretize θ x).A t = Matrix.diagonal fun i ↦ Real.exp (mambaDelta θ (x t) * d i) := by
  have hsmul : mambaDelta θ (x t) • θ.Atilde =
      Matrix.diagonal fun i ↦ mambaDelta θ (x t) * d i := by
    rw [hA]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [mambaDiscretize_A, hsmul, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- When `θ.Atilde = Matrix.diagonal d` with strictly negative diagonal entries `d i < 0`, every
diagonal entry of `(mambaDiscretize θ x).A t` is a forgetting factor strictly in `(0, 1)`. -/
theorem mambaDiscretize_A_diagonal_forgetting {T O N : ℕ} (θ : MambaSsmParams O N)
    (x : Fin T → ℝ) {d : Fin N → ℝ} (hA : θ.Atilde = Matrix.diagonal d) (hd : ∀ i, d i < 0)
    (t : Fin T) (i : Fin N) :
    0 < (mambaDiscretize θ x).A t i i ∧ (mambaDiscretize θ x).A t i i < 1 := by
  rw [mambaDiscretize_A_diagonal θ x hA t, Matrix.diagonal_apply_eq]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact mul_neg_of_pos_of_neg (mambaDelta_pos θ (x t)) (hd i)

/-- When `θ.Atilde = Matrix.diagonal d`, every entry of `(mambaDiscretize θ x).A t` is
nonnegative. -/
lemma mambaDiscretize_A_diagonal_nonneg {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ)
    {d : Fin N → ℝ} (hA : θ.Atilde = Matrix.diagonal d) (t : Fin T) (i j : Fin N) :
    0 ≤ (mambaDiscretize θ x).A t i j := by
  rw [mambaDiscretize_A_diagonal θ x hA t, Matrix.diagonal_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- When `∀ i, 0 ≤ θ.Hb i`, every forcing coordinate `(x t • (mambaDiscretize θ x).B t) i` is
nonnegative for arbitrary real input `x`. -/
lemma mambaDiscretize_B_smul_nonneg {T O N : ℕ} (θ : MambaSsmParams O N) (x : Fin T → ℝ)
    (hHb : ∀ i, 0 ≤ θ.Hb i) (t : Fin T) (i : Fin N) :
    0 ≤ (x t • (mambaDiscretize θ x).B t) i := by
  rw [Pi.smul_apply, mambaDiscretize_B, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hmul : x t * (mambaDelta θ (x t) * x t * θ.Hb i) =
      mambaDelta θ (x t) * (x t ^ 2) * θ.Hb i := by ring
  rw [hmul]
  exact mul_nonneg (mul_nonneg (mambaDelta_pos θ (x t)).le (sq_nonneg _)) (hHb i)

end MambaParams

/-! ### CSI forgetting bounds -/

section CsiForgetting

open scoped Matrix.Norms.Operator

/-- Under the $L^\infty$ operator norm, a Mamba discretization with negative diagonal
`θ.Atilde = Matrix.diagonal d` has strict contraction factor `‖(mambaDiscretize θ x).A t‖ < 1`
when `0 < N`. -/
theorem linfty_opNorm_mambaDiscretize_A_diagonal_lt_one {T O N : ℕ} (hN : 0 < N)
    (θ : MambaSsmParams O N) (x : Fin T → ℝ) {d : Fin N → ℝ} (hA : θ.Atilde = Matrix.diagonal d)
    (hd : ∀ i, d i < 0) (t : Fin T) :
    ‖(mambaDiscretize θ x).A t‖ < 1 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [mambaDiscretize_A_diagonal θ x hA t, Matrix.linfty_opNorm_diagonal, pi_norm_lt_iff
    zero_lt_one]
  intro i
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (mambaDelta_pos θ (x t)) (hd i))

/-- Under the $L^\infty$ operator norm, if `θ.Atilde = Matrix.diagonal d` and each diagonal
exponential entry is bounded above by `ρ` (`0 ≤ ρ`), then `‖(mambaDiscretize θ x).A t‖ ≤ ρ`. -/
theorem linfty_opNorm_mambaDiscretize_A_diagonal_le {T O N : ℕ} (θ : MambaSsmParams O N)
    (x : Fin T → ℝ) {d : Fin N → ℝ} (hA : θ.Atilde = Matrix.diagonal d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (t : Fin T) (hbound : ∀ i, Real.exp (mambaDelta θ (x t) * d i) ≤ ρ) :
    ‖(mambaDiscretize θ x).A t‖ ≤ ρ := by
  rw [mambaDiscretize_A_diagonal θ x hA t, Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg
    hρ]
  intro i
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound i

/-- Initial-state contribution $\mathbf{C}_{t+1} \cdot (\mathbf{A}^\times_{(t+1):0} \mathbf{h}_0)$
to the discrete SSM output at step `t`. -/
def ssmInitResponse {R : Type*} [CommRing R] {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (h₀ : Fin N → R) (t : Fin T) : R :=
  P.C t ⬝ᵥ (ssmTransitionProd P (t.1 + 1) 0 *ᵥ h₀)

/-- Definitional formula for `ssmInitResponse`. -/
theorem ssmInitResponse_def {R : Type*} [CommRing R] {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    (h₀ : Fin N → R) (t : Fin T) :
    ssmInitResponse P h₀ t = P.C t ⬝ᵥ (ssmTransitionProd P (t.1 + 1) 0 *ᵥ h₀) := by rfl

/-- `ssmInitResponse` equals the difference between the full SSM output `ssmOp P h₀ x` and the
zero-initial-state output `ssmOp P 0 x`. -/
theorem ssmInitResponse_eq_ssmOp_sub {R : Type*} [CommRing R] {T N : ℕ}
    (P : DiscreteSsmCoeffs R T N) (h₀ : Fin N → R) (x : Fin T → R) (t : Fin T) :
    ssmInitResponse P h₀ t = ssmOp P h₀ x t - ssmOp P 0 x t := by
  rw [ssmInitResponse_def P, ssmOp_eq_ssmMatrix_mulVec_add_init P,
    ssmOp_zero_eq_ssmMatrix_mulVec P]
  ring

/-- Submultiplicative $L^\infty$ operator-norm decay bound on the cumulative transition product:
for `0 < N`, `s ≤ t ≤ T`, `0 ≤ ρ`, and `∀ k, ‖P.A k‖ ≤ ρ`,
`‖ssmTransitionProd P t s‖ ≤ ρ ^ (t - s)`. -/
theorem linfty_opNorm_ssmTransitionProd_le {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs ℝ T N)
    {s t : ℕ} (hst : s ≤ t) (htT : t ≤ T) {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ k, ‖P.A k‖ ≤ ρ) :
    ‖ssmTransitionProd P t s‖ ≤ ρ ^ (t - s) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  simp only [ssmTransitionProd_def, hst, ↓reduceIte]
  have hmain : ∀ d : ℕ, s + d ≤ T → ‖ssmForwardProd P s d‖ ≤ ρ ^ d := by
    intro d hdT
    induction d with
    | zero =>
      rw [ssmForwardProd_zero, pow_zero, norm_one]
    | succ d ih =>
      have hsd : s + d < T := by omega
      simp only [ssmForwardProd_succ, hsd, ↓reduceDIte]
      refine (Matrix.linfty_opNorm_mul _ _).trans ?_
      rw [pow_succ']
      exact mul_le_mul (hA ⟨s + d, hsd⟩) (ih (by omega)) (norm_nonneg _) hρ
  exact hmain (t - s) (by omega)

/-- Decay bound for the initial-state output response in terms of the $\ell_1$ norm of
`P.C t`, `‖h₀‖`, and `ρ ^ (t.1 + 1)`. -/
theorem abs_ssmInitResponse_le {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs ℝ T N)
    (h₀ : Fin N → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ k, ‖P.A k‖ ≤ ρ) (t : Fin T) :
    |ssmInitResponse P h₀ t| ≤ (∑ i : Fin N, |P.C t i|) * ‖h₀‖ * ρ ^ (t.1 + 1) := by
  rw [ssmInitResponse_def]
  set v : Fin N → ℝ := ssmTransitionProd P (t.1 + 1) 0 *ᵥ h₀
  have hdot : |P.C t ⬝ᵥ v| ≤ (∑ i : Fin N, |P.C t i|) * ‖v‖ := by
    calc
      |P.C t ⬝ᵥ v| = |∑ i : Fin N, P.C t i * v i| := rfl
      _ ≤ ∑ i : Fin N, |P.C t i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N, |P.C t i| * |v i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin N, |P.C t i| * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
      _ = (∑ i : Fin N, |P.C t i|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hv : ‖v‖ ≤ ρ ^ (t.1 + 1) * ‖h₀‖ := by
    calc
      ‖v‖ ≤ ‖ssmTransitionProd P (t.1 + 1) 0‖ * ‖h₀‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ρ ^ (t.1 + 1) * ‖h₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa using linfty_opNorm_ssmTransitionProd_le hN P (Nat.zero_le _) t.isLt hρ hA
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, |P.C t i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc
    |P.C t ⬝ᵥ v| ≤ (∑ i : Fin N, |P.C t i|) * ‖v‖ := hdot
    _ ≤ (∑ i : Fin N, |P.C t i|) * (ρ ^ (t.1 + 1) * ‖h₀‖) :=
      mul_le_mul_of_nonneg_left hv hsum_nonneg
    _ = (∑ i : Fin N, |P.C t i|) * ‖h₀‖ * ρ ^ (t.1 + 1) := by ring

/-- Decay bound for `|ssmInitResponse P h₀ t|` using the sup-norm `‖P.C t‖`. -/
theorem abs_ssmInitResponse_le_norm {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs ℝ T N)
    (h₀ : Fin N → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ k, ‖P.A k‖ ≤ ρ) (t : Fin T) :
    |ssmInitResponse P h₀ t| ≤ (N : ℝ) * ‖P.C t‖ * ‖h₀‖ * ρ ^ (t.1 + 1) := by
  have hCsum : ∑ i : Fin N, |P.C t i| ≤ (N : ℝ) * ‖P.C t‖ := by
    calc
      ∑ i : Fin N, |P.C t i| ≤ ∑ _i : Fin N, ‖P.C t‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm (P.C t) i
      _ = (N : ℝ) * ‖P.C t‖ := by simp
  have hmul_nonneg : 0 ≤ ‖h₀‖ * ρ ^ (t.1 + 1) := mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)
  calc
    |ssmInitResponse P h₀ t| ≤ (∑ i : Fin N, |P.C t i|) * ‖h₀‖ * ρ ^ (t.1 + 1) :=
      abs_ssmInitResponse_le hN P h₀ hρ hA t
    _ = (∑ i : Fin N, |P.C t i|) * (‖h₀‖ * ρ ^ (t.1 + 1)) := mul_assoc _ _ _
    _ ≤ ((N : ℝ) * ‖P.C t‖) * (‖h₀‖ * ρ ^ (t.1 + 1)) :=
      mul_le_mul_of_nonneg_right hCsum hmul_nonneg
    _ = (N : ℝ) * ‖P.C t‖ * ‖h₀‖ * ρ ^ (t.1 + 1) := by ring

/-- Truncation of infinite discrete-time SSM coefficient sequences `(A, B, C)` to horizon `T`. -/
@[expose] def prefixSsmCoeffs {R : Type*} {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) R)
    (B C : ℕ → Fin N → R) (T : ℕ) : DiscreteSsmCoeffs R T N where
  A t := A t.1
  B t := B t.1
  C t := C t.1

/-- Step-`t` state matrix of `prefixSsmCoeffs`. -/
@[simp, grind =]
lemma prefixSsmCoeffs_A {R : Type*} {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) R)
    (B C : ℕ → Fin N → R) (T : ℕ) (t : Fin T) : (prefixSsmCoeffs A B C T).A t = A t.1 := by rfl

/-- Step-`t` input vector of `prefixSsmCoeffs`. -/
@[simp, grind =]
lemma prefixSsmCoeffs_B {R : Type*} {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) R)
    (B C : ℕ → Fin N → R) (T : ℕ) (t : Fin T) : (prefixSsmCoeffs A B C T).B t = B t.1 := by rfl

/-- Step-`t` output vector of `prefixSsmCoeffs`. -/
@[simp, grind =]
lemma prefixSsmCoeffs_C {R : Type*} {N : ℕ} (A : ℕ → Matrix (Fin N) (Fin N) R)
    (B C : ℕ → Fin N → R) (T : ℕ) (t : Fin T) : (prefixSsmCoeffs A B C T).C t = C t.1 := by rfl

/-- Asymptotic CSI forgetting: when `0 < N`, `0 ≤ ρ < 1`, `∀ k, ‖A k‖ ≤ ρ`, and
`∀ t, ‖C t‖ ≤ cBound`, the initial-state output response tends to `0` as `t → ∞`. -/
theorem tendsto_ssmInitResponse_zero {N : ℕ} (hN : 0 < N)
    (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (B C : ℕ → Fin N → ℝ) (h₀ : Fin N → ℝ)
    {ρ cBound : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA : ∀ k, ‖A k‖ ≤ ρ)
    (hC : ∀ t, ‖C t‖ ≤ cBound) :
    Filter.Tendsto
      (fun t : ℕ ↦ ssmInitResponse (prefixSsmCoeffs A B C (t + 1)) h₀ ⟨t, Nat.lt_succ_self t⟩)
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun t : ℕ ↦ (N : ℝ) * cBound * ‖h₀‖ * ρ ^ (t + 1))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa using ht.const_mul ((N : ℝ) * cBound * ‖h₀‖)
  refine squeeze_zero_norm (fun t ↦ ?_) hpow
  have hbound := abs_ssmInitResponse_le_norm hN (prefixSsmCoeffs A B C (t + 1)) h₀ hρ0
    (fun k ↦ hA k.1) ⟨t, Nat.lt_succ_self t⟩
  have hCt : ‖(prefixSsmCoeffs A B C (t + 1)).C ⟨t, Nat.lt_succ_self t⟩‖ ≤ cBound := hC t
  have hNh0 : 0 ≤ (N : ℝ) * ‖h₀‖ * ρ ^ (t + 1) := by positivity
  calc
    ‖ssmInitResponse (prefixSsmCoeffs A B C (t + 1)) h₀ ⟨t, Nat.lt_succ_self t⟩‖
        = |ssmInitResponse (prefixSsmCoeffs A B C (t + 1)) h₀ ⟨t, Nat.lt_succ_self t⟩| := rfl
    _ ≤ (N : ℝ) * ‖(prefixSsmCoeffs A B C (t + 1)).C ⟨t, Nat.lt_succ_self t⟩‖ * ‖h₀‖ *
          ρ ^ (t + 1) := hbound
    _ = ‖(prefixSsmCoeffs A B C (t + 1)).C ⟨t, Nat.lt_succ_self t⟩‖ *
          ((N : ℝ) * ‖h₀‖ * ρ ^ (t + 1)) := by ring
    _ ≤ cBound * ((N : ℝ) * ‖h₀‖ * ρ ^ (t + 1)) := mul_le_mul_of_nonneg_right hCt hNh0
    _ = (N : ℝ) * cBound * ‖h₀‖ * ρ ^ (t + 1) := by ring

/-- Uniform horizon-independent decay threshold: for any `ε > 0`, `0 ≤ ρ < 1`, and output bound
`cBound`, there exists `T₀ : ℕ` beyond which `|ssmInitResponse P h₀ t| < ε` for every horizon `T`
and every `DiscreteSsmCoeffs ℝ T N` obeying `‖P.A k‖ ≤ ρ` and `‖P.C s‖ ≤ cBound`. -/
theorem abs_ssmInitResponse_lt_of_ge {N : ℕ} (hN : 0 < N) (h₀ : Fin N → ℝ)
    {ρ cBound ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ (T : ℕ) (P : DiscreteSsmCoeffs ℝ T N) (t : Fin T),
      (∀ k, ‖P.A k‖ ≤ ρ) → (∀ s, ‖P.C s‖ ≤ cBound) → T₀ ≤ t.1 →
        |ssmInitResponse P h₀ t| < ε := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (N : ℝ) * cBound * ‖h₀‖ * ρ ^ (n + 1))
      Filter.atTop (nhds 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa using ht.const_mul ((N : ℝ) * cBound * ‖h₀‖)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨T₀, fun T P t hA hC ht ↦ ?_⟩
  have hbound := abs_ssmInitResponse_le_norm hN P h₀ hρ0 hA t
  have hNh0 : 0 ≤ (N : ℝ) * ‖h₀‖ * ρ ^ (t.1 + 1) := by positivity
  calc
    |ssmInitResponse P h₀ t| ≤ (N : ℝ) * ‖P.C t‖ * ‖h₀‖ * ρ ^ (t.1 + 1) := hbound
    _ = ‖P.C t‖ * ((N : ℝ) * ‖h₀‖ * ρ ^ (t.1 + 1)) := by ring
    _ ≤ cBound * ((N : ℝ) * ‖h₀‖ * ρ ^ (t.1 + 1)) := mul_le_mul_of_nonneg_right (hC t) hNh0
    _ = (N : ℝ) * cBound * ‖h₀‖ * ρ ^ (t.1 + 1) := by ring
    _ < ε := hT₀ t.1 ht

private lemma pow_500_lt {r a b c d : ℝ} (hr : 0 ≤ r) (ha : r ^ 10 < a) (hb : a ^ 5 < b)
    (hc : b ^ 5 < c) (hd : c ^ 2 < d) : r ^ 500 < d := by
  have h1 : (r ^ 10) ^ 5 < a ^ 5 := pow_lt_pow_left₀ ha (pow_nonneg hr 10) (by norm_num)
  have h2 : (r ^ 10) ^ 5 < b := h1.trans hb
  have h3 : ((r ^ 10) ^ 5) ^ 5 < b ^ 5 :=
    pow_lt_pow_left₀ h2 (pow_nonneg (pow_nonneg hr 10) 5) (by norm_num)
  have h4 : ((r ^ 10) ^ 5) ^ 5 < c := h3.trans hc
  have h5 : (((r ^ 10) ^ 5) ^ 5) ^ 2 < c ^ 2 :=
    pow_lt_pow_left₀ h4 (pow_nonneg (pow_nonneg (pow_nonneg hr 10) 5) 5) (by norm_num)
  have h500 : r ^ 500 = (((r ^ 10) ^ 5) ^ 5) ^ 2 := by ring
  exact h500 ▸ h5.trans hd

private lemma lt_pow_500 {r a b c d : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a < r ^ 10) (hb : b < a ^ 5) (hc : c < b ^ 5) (hd : d < c ^ 2) : d < r ^ 500 := by
  have h1 : b < (r ^ 10) ^ 5 := hb.trans (pow_lt_pow_left₀ ha ha0 (by norm_num))
  have h2 : c < ((r ^ 10) ^ 5) ^ 5 := hc.trans (pow_lt_pow_left₀ h1 hb0 (by norm_num))
  have h3 : d < (((r ^ 10) ^ 5) ^ 5) ^ 2 := hd.trans (pow_lt_pow_left₀ h2 hc0 (by norm_num))
  have h500 : r ^ 500 = (((r ^ 10) ^ 5) ^ 5) ^ 2 := by ring
  exact h500 ▸ h3

/-- Explicit $500$-step forgetting upper bounds at gate endpoints $0.95$ and $0.97$:
$(95/100)^{500} < 10^{-11}$ and $(97/100)^{500} < 10^{-6}$. -/
theorem forgetting_095_097_pow_500_lt :
    (95 / 100 : ℝ) ^ (5 * 100) < (1 : ℝ) / 10 ^ 11 ∧
      (97 / 100 : ℝ) ^ (5 * 100) < (1 : ℝ) / 10 ^ 6 :=
  ⟨pow_500_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (a := (1497 / 2500 : ℝ)) (b := (7699 / 100000 : ℝ)) (c := (7 / 2500000 : ℝ)),
    pow_500_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (a := (74 / 100 : ℝ)) (b := (222 / 1000 : ℝ)) (c := (54 / 100000 : ℝ))⟩

/-- Explicit $500$-step forgetting bracket for $\rho = 0.954131 \in [0.95, 0.97]$, showing
$6.3 \times 10^{-11} < (0.954131)^{500} < 6.45 \times 10^{-11}$ (centered near
$6.37 \times 10^{-11}$). -/
theorem forgetting_mid_pow_500_bounds :
    (954131 / 1000000 : ℝ) ∈ Set.Icc (0.95 : ℝ) 0.97 ∧
      (63 / 10 ^ 12 : ℝ) < (954131 / 1000000 : ℝ) ^ (5 * 100) ∧
      (954131 / 1000000 : ℝ) ^ (5 * 100) < (645 / 10 ^ 13 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact lt_pow_500 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (a := (1954 / 3125 : ℝ)) (b := (4779 / 50000 : ℝ)) (c := (797 / 100000000 : ℝ))
  · exact pow_500_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (a := (62529 / 100000 : ℝ)) (b := (9559 / 100000 : ℝ)) (c := (799 / 100000000 : ℝ))

end CsiForgetting

/-! ### CSI-ReST coordinate refresh and anti-forgetting guarantee -/

section CsiRest

section

variable {R : Type*}

/-- Overwrite coordinate `0` of hidden state `h : Fin N → R` with `snr`, leaving all remaining
coordinates `i.1 ≠ 0` unchanged. -/
def injectCsiCoord {N : ℕ} (h : Fin N → R) (snr : R) : Fin N → R :=
  fun i ↦ if i.1 = 0 then snr else h i

/-- Definitional formula for `injectCsiCoord`. -/
theorem injectCsiCoord_def {N : ℕ} (h : Fin N → R) (snr : R) :
    injectCsiCoord h snr = fun i ↦ if i.1 = 0 then snr else h i := by rfl

/-- Coordinatewise evaluation of `injectCsiCoord`. -/
@[simp, grind =]
lemma injectCsiCoord_apply {N : ℕ} (h : Fin N → R) (snr : R) (i : Fin N) :
    injectCsiCoord h snr i = if i.1 = 0 then snr else h i := by rfl

/-- When `0 < N`, coordinate `0` of `injectCsiCoord h snr` equals `snr`. -/
lemma injectCsiCoord_zero_idx {N : ℕ} (hN : 0 < N) (h : Fin N → R) (snr : R) :
    injectCsiCoord h snr ⟨0, hN⟩ = snr := by simp

/-- On every coordinate `i` with `0 < i.1`, `injectCsiCoord h snr` preserves `h i`. -/
lemma injectCsiCoord_pos_idx {N : ℕ} (h : Fin N → R) (snr : R) {i : Fin N} (hi : 0 < i.1) :
    injectCsiCoord h snr i = h i := by simp [hi.ne']

end

variable {R : Type*} [CommRing R]

/-- Additivity of `injectCsiCoord` in both state vector and `snr`. -/
lemma injectCsiCoord_add {N : ℕ} (h₁ h₂ : Fin N → R) (snr₁ snr₂ : R) :
    injectCsiCoord (h₁ + h₂) (snr₁ + snr₂) =
      injectCsiCoord h₁ snr₁ + injectCsiCoord h₂ snr₂ := by
  ext i
  simp only [injectCsiCoord_apply, Pi.add_apply]
  split_ifs <;> rfl

/-- Scalar homogeneity of `injectCsiCoord` in both state vector and `snr`. -/
lemma injectCsiCoord_smul {N : ℕ} (c : R) (h : Fin N → R) (snr : R) :
    injectCsiCoord (c • h) (c * snr) = c • injectCsiCoord h snr := by
  ext i
  simp only [injectCsiCoord_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- Single-step CSI-ReST transition: compute $\mathbf{A} \mathbf{h} + x \mathbf{B}$, then
refresh coordinate `0` to `snr` whenever `step % l_s = 0`. -/
def csiRestStep {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (B : Fin N → R) (l_s : ℕ)
    (snr x : R) (step : ℕ) (h : Fin N → R) : Fin N → R :=
  let hNext := A *ᵥ h + x • B
  if step % l_s = 0 then injectCsiCoord hNext snr else hNext

/-- Definitional formula for `csiRestStep`. -/
theorem csiRestStep_def {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (B : Fin N → R) (l_s : ℕ)
    (snr x : R) (step : ℕ) (h : Fin N → R) :
    csiRestStep A B l_s snr x step h =
      let hNext := A *ᵥ h + x • B
      if step % l_s = 0 then injectCsiCoord hNext snr else hNext := by rfl

/-- Evaluation of `csiRestStep` at a refresh step `step % l_s = 0`. -/
@[simp, grind =]
lemma csiRestStep_of_mod_eq_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (B : Fin N → R)
    (l_s : ℕ) (snr x : R) {step : ℕ} (hmod : step % l_s = 0) (h : Fin N → R) :
    csiRestStep A B l_s snr x step h = injectCsiCoord (A *ᵥ h + x • B) snr := by
  simp [csiRestStep_def, hmod]

/-- Evaluation of `csiRestStep` at a non-refresh step `step % l_s ≠ 0`. -/
@[simp, grind =]
lemma csiRestStep_of_mod_ne_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (B : Fin N → R)
    (l_s : ℕ) (snr x : R) {step : ℕ} (hmod : step % l_s ≠ 0) (h : Fin N → R) :
    csiRestStep A B l_s snr x step h = A *ᵥ h + x • B := by
  simp [csiRestStep_def, hmod]

/-- Hidden-state trajectory under CSI-ReST starting from `injectCsiCoord 0 snr` and refreshing
coordinate `0` to `snr` at every step `t + 1` satisfying `(t + 1) % l_s = 0`. -/
def csiRestState {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R) (x : Fin T → R) :
    Fin (T + 1) → (Fin N → R) :=
  Fin.induction (injectCsiCoord 0 snr)
    (fun t prev ↦ csiRestStep (P.A t) (P.B t) l_s snr (x t) (t.1 + 1) prev)

/-- Definitional recursion formula for `csiRestState`. -/
theorem csiRestState_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) :
    csiRestState P l_s snr x =
      Fin.induction (injectCsiCoord 0 snr)
        (fun t prev ↦ csiRestStep (P.A t) (P.B t) l_s snr (x t) (t.1 + 1) prev) := by rfl

/-- Initial hidden state of `csiRestState` equals `injectCsiCoord 0 snr`. -/
@[simp, grind =]
lemma csiRestState_zero {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) :
    csiRestState P l_s snr x 0 = injectCsiCoord 0 snr :=
  Fin.induction_zero (motive := fun _ ↦ Fin N → R) (injectCsiCoord 0 snr)
    (fun t prev ↦ csiRestStep (P.A t) (P.B t) l_s snr (x t) (t.1 + 1) prev)

/-- One-step state recurrence for `csiRestState`. -/
@[simp, grind =]
lemma csiRestState_succ {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) (t : Fin T) :
    csiRestState P l_s snr x t.succ =
      csiRestStep (P.A t) (P.B t) l_s snr (x t) (t.1 + 1)
        (csiRestState P l_s snr x t.castSucc) :=
  Fin.induction_succ (motive := fun _ ↦ Fin N → R) (injectCsiCoord 0 snr)
    (fun s prev ↦ csiRestStep (P.A s) (P.B s) l_s snr (x s) (s.1 + 1) prev) t

/-- Discrete SSM output sequence operator equipped with CSI-ReST coordinate refresh. -/
def csiRestSsmOp {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R) (x : Fin T → R) :
    Fin T → R :=
  fun t ↦ P.C t ⬝ᵥ csiRestState P l_s snr x t.succ

/-- Definitional expression for `csiRestSsmOp`. -/
theorem csiRestSsmOp_def {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) :
    csiRestSsmOp P l_s snr x = fun t ↦ P.C t ⬝ᵥ csiRestState P l_s snr x t.succ := by rfl

/-- Pointwise evaluation of `csiRestSsmOp`. -/
@[simp, grind =]
lemma csiRestSsmOp_apply {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) (t : Fin T) :
    csiRestSsmOp P l_s snr x t = P.C t ⬝ᵥ csiRestState P l_s snr x t.succ := by rfl

/-- At every refresh index `k : Fin (T + 1)` satisfying `k.1 % l_s = 0`, coordinate `0` of
`csiRestState` equals `snr`. -/
theorem csiRestState_zero_idx_eq_snr {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs R T N)
    (l_s : ℕ) (snr : R) (x : Fin T → R) (k : Fin (T + 1)) (hk : k.1 % l_s = 0) :
    csiRestState P l_s snr x k ⟨0, hN⟩ = snr := by
  induction k using Fin.cases with
  | zero => simp
  | succ t =>
    have hmod : (t.1 + 1) % l_s = 0 := by simpa using hk
    rw [csiRestState_succ, csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, injectCsiCoord_zero_idx]

/-- When `l_s = 0 ∨ T < l_s`, no step `t : Fin T` triggers periodic refresh, so `csiRestState`
agrees with `ssmState` starting from `injectCsiCoord 0 snr`. -/
theorem csiRestState_eq_ssmState_of_no_refresh {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    {l_s : ℕ} (hl : l_s = 0 ∨ T < l_s) (snr : R) (x : Fin T → R) :
    csiRestState P l_s snr x = ssmState P (injectCsiCoord 0 snr) x := by
  funext k
  induction k using Fin.induction with
  | zero => simp only [csiRestState_zero P, ssmState_zero P]
  | succ t ih =>
    have hmod : (t.1 + 1) % l_s ≠ 0 := by
      rcases hl with rfl | hTl
      · simp
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, ssmState_succ, ih]

/-- When `l_s = 0 ∨ T < l_s`, `csiRestSsmOp` agrees with `ssmOp` starting from initial state
`injectCsiCoord 0 snr`. -/
theorem csiRestSsmOp_eq_ssmOp_of_no_refresh {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    {l_s : ℕ} (hl : l_s = 0 ∨ T < l_s) (snr : R) (x : Fin T → R) :
    csiRestSsmOp P l_s snr x = ssmOp P (injectCsiCoord 0 snr) x := by
  ext t
  rw [csiRestSsmOp_apply, ssmOp_apply, csiRestState_eq_ssmState_of_no_refresh P hl snr x]

/-- When `l_s = 0 ∨ T < l_s` and `snr = 0`, `csiRestSsmOp` reduces to the zero-initial-state
`ssmOp P 0 x`. -/
theorem csiRestSsmOp_zero_snr_of_no_refresh {T N : ℕ} (P : DiscreteSsmCoeffs R T N)
    {l_s : ℕ} (hl : l_s = 0 ∨ T < l_s) (x : Fin T → R) :
    csiRestSsmOp P l_s 0 x = ssmOp P 0 x := by
  rw [csiRestSsmOp_eq_ssmOp_of_no_refresh P hl 0 x]
  have hzero : injectCsiCoord (0 : Fin N → R) 0 = 0 := by
    ext i
    simp [injectCsiCoord_apply]
  rw [hzero]

/-- Joint additivity of `csiRestState` in `(snr, x)`. -/
theorem csiRestState_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr₁ snr₂ : R)
    (x y : Fin T → R) :
    csiRestState P l_s (snr₁ + snr₂) (x + y) =
      csiRestState P l_s snr₁ x + csiRestState P l_s snr₂ y := by
  funext k
  induction k using Fin.induction with
  | zero =>
    rw [Pi.add_apply, csiRestState_zero, csiRestState_zero, csiRestState_zero,
      ← zero_add (0 : Fin N → R), injectCsiCoord_add, zero_add]
  | succ t ih =>
    simp only [Pi.add_apply, csiRestState_succ, ih]
    by_cases hmod : (t.1 + 1) % l_s = 0
    · simp only [csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, Matrix.mulVec_add, add_smul,
        ← injectCsiCoord_add]
      congr 1
      abel
    · simp only [csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, Matrix.mulVec_add, add_smul]
      abel

/-- Joint scalar homogeneity of `csiRestState` in `(snr, x)`. -/
theorem csiRestState_smul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (c snr : R)
    (x : Fin T → R) :
    csiRestState P l_s (c • snr) (c • x) = c • csiRestState P l_s snr x := by
  funext k
  induction k using Fin.induction with
  | zero =>
    rw [Pi.smul_apply, csiRestState_zero, csiRestState_zero, smul_eq_mul, ← smul_zero c,
      injectCsiCoord_smul, smul_zero]
  | succ t ih =>
    rw [Pi.smul_apply, csiRestState_succ, csiRestState_succ, ih]
    by_cases hmod : (t.1 + 1) % l_s = 0
    · rw [csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, Pi.smul_apply,
        csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_smul, ← smul_add, ← injectCsiCoord_smul]
    · rw [csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, Pi.smul_apply,
        csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, mul_smul, smul_add]

/-- Joint additivity of `csiRestSsmOp` in `(snr, x)`. -/
theorem csiRestSsmOp_add {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr₁ snr₂ : R)
    (x y : Fin T → R) :
    csiRestSsmOp P l_s (snr₁ + snr₂) (x + y) =
      csiRestSsmOp P l_s snr₁ x + csiRestSsmOp P l_s snr₂ y := by
  ext t
  simp only [csiRestSsmOp_apply P, Pi.add_apply, csiRestState_add P, dotProduct_add]

/-- Joint scalar homogeneity of `csiRestSsmOp` in `(snr, x)`. -/
theorem csiRestSsmOp_smul {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (c snr : R)
    (x : Fin T → R) :
    csiRestSsmOp P l_s (c • snr) (c • x) = c • csiRestSsmOp P l_s snr x := by
  ext t
  simp only [csiRestSsmOp_apply P, Pi.smul_apply, csiRestState_smul P, dotProduct_smul]

/-- Affine decomposition of `csiRestSsmOp` into zero-CSI input response and unit-CSI response
scaled by `snr`:
$\mathrm{CSIReST\_SSM}(P, l_s, \mathrm{snr}, x) =
\mathrm{CSIReST\_SSM}(P, l_s, 0, x) + \mathrm{snr} \cdot \mathrm{CSIReST\_SSM}(P, l_s, 1, 0)$. -/
theorem csiRestSsmOp_affine_decomp {T N : ℕ} (P : DiscreteSsmCoeffs R T N) (l_s : ℕ) (snr : R)
    (x : Fin T → R) :
    csiRestSsmOp P l_s snr x = csiRestSsmOp P l_s 0 x + snr • csiRestSsmOp P l_s 1 0 := by
  have h1 : snr = 0 + snr • (1 : R) := by simp
  have h2 : x = x + snr • (0 : Fin T → R) := by simp
  conv_lhs => rw [h1, h2]
  rw [csiRestSsmOp_add P, csiRestSsmOp_smul P]

end CsiRest

section CsiRestAntiForgetting

/-- Coordinatewise nonnegativity of `csiRestState` over `ℝ` under nonnegative `snr`, transition
matrices `P.A t`, and forcing terms `x t • P.B t`. -/
theorem csiRestState_nonneg {T N : ℕ} (P : DiscreteSsmCoeffs ℝ T N) (l_s : ℕ) (snr : ℝ)
    (hsnr : 0 ≤ snr) (x : Fin T → ℝ) (hA : ∀ t i j, 0 ≤ P.A t i j)
    (hB : ∀ t i, 0 ≤ (x t • P.B t) i) (k : Fin (T + 1)) (i : Fin N) :
    0 ≤ csiRestState P l_s snr x k i := by
  induction k using Fin.induction generalizing i with
  | zero =>
    simp only [csiRestState_zero, injectCsiCoord_apply, Pi.zero_apply]
    split_ifs
    · exact hsnr
    · exact le_rfl
  | succ t ih =>
    have hnext : 0 ≤ (P.A t *ᵥ csiRestState P l_s snr x t.castSucc + x t • P.B t) i := by
      refine add_nonneg ?_ (hB t i)
      change 0 ≤ ∑ j : Fin N, P.A t i j * csiRestState P l_s snr x t.castSucc j
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA t i j) (ih j)
    rw [csiRestState_succ]
    by_cases hmod : (t.1 + 1) % l_s = 0
    · rw [csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod, injectCsiCoord_apply]
      split_ifs
      · exact hsnr
      · exact hnext
    · rw [csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod]
      exact hnext

private lemma mod_succ_eq_mod_add_one {n l : ℕ} (hl : 0 < l) (h : (n + 1) % l ≠ 0) :
    (n + 1) % l = n % l + 1 := by
  have hlt : n % l < l := Nat.mod_lt n hl
  have hlt1 : n % l + 1 < l := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
    · exact hlt'
    · exfalso
      apply h
      have hdiv := Nat.div_add_mod n l
      have hn1 : n + 1 = l * (n / l + 1) := by rw [mul_add, mul_one]; omega
      rw [hn1, Nat.mul_mod_right]
  have hdiv := Nat.div_add_mod n l
  have hmod : n + 1 = l * (n / l) + (n % l + 1) := by omega
  rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]

/-- **CSI-ReST uniform anti-forgetting lower bound**: when `0 < N`, `0 < l_s`, `0 ≤ α ≤ 1`,
`0 ≤ snr`, `P.A t` has nonnegative entries with `α ≤ P.A t ⟨0, hN⟩ ⟨0, hN⟩`, and
`0 ≤ (x t • P.B t) i`, coordinate `0` of `csiRestState` stays bounded below by
`snr * α ^ (l_s - 1)` at every step `k : Fin (T + 1)`, independently of the sequence length
`T`. -/
theorem csiRestState_zero_idx_ge {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs ℝ T N)
    {l_s : ℕ} (hls : 0 < l_s) {α snr : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsnr : 0 ≤ snr)
    (x : Fin T → ℝ) (hA : ∀ t i j, 0 ≤ P.A t i j) (hA0 : ∀ t, α ≤ P.A t ⟨0, hN⟩ ⟨0, hN⟩)
    (hB : ∀ t i, 0 ≤ (x t • P.B t) i) (k : Fin (T + 1)) :
    snr * α ^ (l_s - 1) ≤ csiRestState P l_s snr x k ⟨0, hN⟩ := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hphase : ∀ m : Fin (T + 1), snr * α ^ (m.1 % l_s) ≤ csiRestState P l_s snr x m i₀ := by
    intro m
    induction m using Fin.induction with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mod, pow_zero, mul_one, csiRestState_zero]
      rw [injectCsiCoord_zero_idx hN]
    | succ t ih =>
      by_cases hmod : (t.1 + 1) % l_s = 0
      · rw [csiRestState_succ, csiRestStep_of_mod_eq_zero _ _ _ _ _ hmod,
          injectCsiCoord_zero_idx hN]
        simp [Fin.val_succ, hmod]
      · rw [Fin.val_succ, mod_succ_eq_mod_add_one hls hmod, csiRestState_succ,
          csiRestStep_of_mod_ne_zero _ _ _ _ _ hmod, Pi.add_apply]
        have hnonneg : ∀ j : Fin N, 0 ≤ csiRestState P l_s snr x t.castSucc j :=
          csiRestState_nonneg P l_s snr hsnr x hA hB t.castSucc
        have hterm : P.A t i₀ i₀ * csiRestState P l_s snr x t.castSucc i₀ ≤
            (P.A t *ᵥ csiRestState P l_s snr x t.castSucc) i₀ := by
          change P.A t i₀ i₀ * csiRestState P l_s snr x t.castSucc i₀ ≤
            ∑ j : Fin N, P.A t i₀ j * csiRestState P l_s snr x t.castSucc j
          exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA t i₀ j) (hnonneg j))
            (Finset.mem_univ i₀)
        have hstep : snr * α ^ (t.1 % l_s + 1) ≤
            P.A t i₀ i₀ * csiRestState P l_s snr x t.castSucc i₀ := by
          calc
            snr * α ^ (t.1 % l_s + 1) = α * (snr * α ^ (t.1 % l_s)) := by rw [pow_succ]; ring
            _ ≤ P.A t i₀ i₀ * csiRestState P l_s snr x t.castSucc i₀ :=
              mul_le_mul (hA0 t) ih (mul_nonneg hsnr (pow_nonneg hα0 _))
                (hα0.trans (hA0 t))
        have hB0 : 0 ≤ (x t • P.B t) i₀ := hB t i₀
        linarith [hterm, hstep]
  have hmod_le : k.1 % l_s ≤ l_s - 1 := Nat.le_pred_of_lt (Nat.mod_lt k.1 hls)
  have hpow_le : α ^ (l_s - 1) ≤ α ^ (k.1 % l_s) := pow_le_pow_of_le_one hα0 hα1 hmod_le
  exact (mul_le_mul_of_nonneg_left hpow_le hsnr).trans (hphase k)

/-- **CSI-ReST output anti-forgetting lower bound**: under the same nonnegativity assumptions as
`csiRestState_zero_idx_ge`, if `0 ≤ P.C t i` for all `i` and `0 ≤ c₀ ≤ P.C t ⟨0, hN⟩`, then
`c₀ * snr * α ^ (l_s - 1) ≤ csiRestSsmOp P l_s snr x t` for every `t : Fin T`. -/
theorem csiRestSsmOp_ge {T N : ℕ} (hN : 0 < N) (P : DiscreteSsmCoeffs ℝ T N)
    {l_s : ℕ} (hls : 0 < l_s) {α snr c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsnr : 0 ≤ snr)
    (hc₀ : 0 ≤ c₀) (x : Fin T → ℝ) (hA : ∀ t i j, 0 ≤ P.A t i j)
    (hA0 : ∀ t, α ≤ P.A t ⟨0, hN⟩ ⟨0, hN⟩) (hB : ∀ t i, 0 ≤ (x t • P.B t) i)
    (hC : ∀ t i, 0 ≤ P.C t i) (hC0 : ∀ t, c₀ ≤ P.C t ⟨0, hN⟩) (t : Fin T) :
    c₀ * snr * α ^ (l_s - 1) ≤ csiRestSsmOp P l_s snr x t := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [csiRestSsmOp_apply]
  have hnonneg : ∀ i : Fin N, 0 ≤ csiRestState P l_s snr x t.succ i :=
    csiRestState_nonneg P l_s snr hsnr x hA hB t.succ
  have hterm : P.C t i₀ * csiRestState P l_s snr x t.succ i₀ ≤
      P.C t ⬝ᵥ csiRestState P l_s snr x t.succ := by
    change P.C t i₀ * csiRestState P l_s snr x t.succ i₀ ≤
      ∑ i : Fin N, P.C t i * csiRestState P l_s snr x t.succ i
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hC t i) (hnonneg i))
      (Finset.mem_univ i₀)
  have hstate := csiRestState_zero_idx_ge hN P hls hα0 hα1 hsnr x hA hA0 hB t.succ
  have hprod : c₀ * (snr * α ^ (l_s - 1)) ≤
      P.C t i₀ * csiRestState P l_s snr x t.succ i₀ :=
    mul_le_mul (hC0 t) hstate (mul_nonneg hsnr (pow_nonneg hα0 _)) (hc₀.trans (hC0 t))
  calc
    c₀ * snr * α ^ (l_s - 1) = c₀ * (snr * α ^ (l_s - 1)) := mul_assoc _ _ _
    _ ≤ P.C t i₀ * csiRestState P l_s snr x t.succ i₀ := hprod
    _ ≤ P.C t ⬝ᵥ csiRestState P l_s snr x t.succ := hterm

/-- Specialization of `csiRestSsmOp_ge` to selective Mamba discretization `mambaDiscretize θ x`
with diagonal state matrix `θ.Atilde = Matrix.diagonal d`, nonnegative `θ.Hb`, and nonnegative
`θ.Hc`. -/
theorem mambaDiscretize_csiRestSsmOp_ge {T O N : ℕ} (hN : 0 < N) (θ : MambaSsmParams O N)
    {d : Fin N → ℝ} (hAtilde : θ.Atilde = Matrix.diagonal d)
    {l_s : ℕ} (hls : 0 < l_s) {α snr c₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsnr : 0 ≤ snr)
    (hc₀ : 0 ≤ c₀) (x : Fin T → ℝ) (hHb : ∀ i, 0 ≤ θ.Hb i) (hHc : ∀ i, 0 ≤ θ.Hc i)
    (hx : ∀ t, 0 ≤ x t) (hA0 : ∀ t, α ≤ Real.exp (mambaDelta θ (x t) * d ⟨0, hN⟩))
    (hC0 : ∀ t, c₀ ≤ x t * θ.Hc ⟨0, hN⟩) (t : Fin T) :
    c₀ * snr * α ^ (l_s - 1) ≤ csiRestSsmOp (mambaDiscretize θ x) l_s snr x t := by
  refine csiRestSsmOp_ge hN (mambaDiscretize θ x) hls hα0 hα1 hsnr hc₀ x
    (mambaDiscretize_A_diagonal_nonneg θ x hAtilde) ?_
    (mambaDiscretize_B_smul_nonneg θ x hHb) ?_ ?_ t
  · intro s
    rw [mambaDiscretize_A_diagonal θ x hAtilde s, Matrix.diagonal_apply_eq]
    exact hA0 s
  · intro s i
    rw [mambaDiscretize_C, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hx s) (hHc i)
  · intro s
    rw [mambaDiscretize_C, Pi.smul_apply, smul_eq_mul]
    exact hC0 s

end CsiRestAntiForgetting

/-! ### Full two-GSSM with CSI-ReST, zero overhead, and source erratum witness -/

section FullBiGssm

/-- Single selective Mamba GSSM branch equipped with scan matrix `Rκ` and CSI-ReST refresh
interval `l_s` and signal-to-noise ratio `snr`. -/
noncomputable def csiRestGssm {T O N : ℕ} (θ : MambaSsmParams O N)
    (Rκ : Matrix (Fin T) (Fin T) ℝ) (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) : Fin T → ℝ :=
  let x := scanExchange Rκ z
  scanRecover Rκ (csiRestSsmOp (mambaDiscretize θ x) l_s snr x)

/-- Definitional formula for `csiRestGssm`. -/
theorem csiRestGssm_def {T O N : ℕ} (θ : MambaSsmParams O N)
    (Rκ : Matrix (Fin T) (Fin T) ℝ) (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) :
    csiRestGssm θ Rκ l_s snr z =
      let x := scanExchange Rκ z
      scanRecover Rκ (csiRestSsmOp (mambaDiscretize θ x) l_s snr x) := by rfl

/-- Full two-GSSM module with CSI-ReST combining two selective Mamba branches with scan matrices
`Rκ₁` and `Rκ₂`. -/
noncomputable def csiRestBiGssm {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (Rκ₁ Rκ₂ : Matrix (Fin T) (Fin T) ℝ) (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) : Fin T → ℝ :=
  csiRestGssm θ₁ Rκ₁ l_s snr z + csiRestGssm θ₂ Rκ₂ l_s snr z

/-- Definitional expansion of `csiRestBiGssm`. -/
theorem csiRestBiGssm_def {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (Rκ₁ Rκ₂ : Matrix (Fin T) (Fin T) ℝ) (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) :
    csiRestBiGssm θ₁ θ₂ Rκ₁ Rκ₂ l_s snr z =
      csiRestGssm θ₁ Rκ₁ l_s snr z + csiRestGssm θ₂ Rκ₂ l_s snr z := by rfl

/-- Exact sum-of-recovered-branches representation of `csiRestBiGssm`:
$\mathbf{u} = \mathbf{R}_{\kappa_1}^{-1}\mathbf{y}^1 + \mathbf{R}_{\kappa_2}^{-1}\mathbf{y}^2$. -/
theorem csiRestBiGssm_eq_sum_scanRecover {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (Rκ₁ Rκ₂ : Matrix (Fin T) (Fin T) ℝ) (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) :
    csiRestBiGssm θ₁ θ₂ Rκ₁ Rκ₂ l_s snr z =
      scanRecover Rκ₁
          (csiRestSsmOp (mambaDiscretize θ₁ (scanExchange Rκ₁ z)) l_s snr
            (scanExchange Rκ₁ z)) +
        scanRecover Rκ₂
          (csiRestSsmOp (mambaDiscretize θ₂ (scanExchange Rκ₂ z)) l_s snr
            (scanExchange Rκ₂ z)) := by rfl

/-- Bidirectional two-GSSM module with CSI-ReST instantiated at the canonical forward
`idScanMatrix` and reverse `revScanMatrix` scan matrices. -/
noncomputable def csiRestBiGssmIdRev {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) : Fin T → ℝ :=
  csiRestBiGssm θ₁ θ₂ idScanMatrix revScanMatrix l_s snr z

/-- Definitional expression for `csiRestBiGssmIdRev`. -/
theorem csiRestBiGssmIdRev_def {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (l_s : ℕ) (snr : ℝ) (z : Fin T → ℝ) :
    csiRestBiGssmIdRev θ₁ θ₂ l_s snr z =
      csiRestBiGssm θ₁ θ₂ idScanMatrix revScanMatrix l_s snr z := by rfl

/-- At `l_s = 0` and `snr = 0`, `csiRestBiGssmIdRev` reduces exactly to the zero-initial-state
bidirectional operator `biGssmOp`. -/
theorem csiRestBiGssmIdRev_zero_zero_eq_biGssmOp {T O N : ℕ} (θ₁ θ₂ : MambaSsmParams O N)
    (z : Fin T → ℝ) :
    csiRestBiGssmIdRev θ₁ θ₂ 0 0 z =
      biGssmOp (mambaDiscretize θ₁ (scanExchange idScanMatrix z))
        (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 0 0 z := by
  rw [csiRestBiGssmIdRev_def, csiRestBiGssm_eq_sum_scanRecover, biGssmOp_def,
    gssmOp_def, gssmOp_def,
    csiRestSsmOp_zero_snr_of_no_refresh _ (Or.inl rfl),
    csiRestSsmOp_zero_snr_of_no_refresh _ (Or.inl rfl)]

/-- Scalar learnable parameter count of a single `MambaSsmParams O N`:
$O + O + 1 + N + N + N^2$ entries across $(\mathbf{G}, \mathbf{H}_d, \delta, \mathbf{H}_b,
\mathbf{H}_c, \tilde{\mathbf{A}})$. -/
def mambaSsmParamCount (O N : ℕ) : ℕ :=
  O + O + 1 + N + N + N * N

/-- Definitional formula for `mambaSsmParamCount`. -/
theorem mambaSsmParamCount_def (O N : ℕ) :
    mambaSsmParamCount O N = O + O + 1 + N + N + N * N := by rfl

/-- `mambaSsmParamCount O N` matches the sum of index cardinalities of the six fields of
`MambaSsmParams O N`. -/
theorem mambaSsmParamCount_eq_fin_card (O N : ℕ) :
    mambaSsmParamCount O N =
      Fintype.card (Fin O) + Fintype.card (Fin O) + 1 + Fintype.card (Fin N) +
        Fintype.card (Fin N) + Fintype.card (Fin N × Fin N) := by
  simp [mambaSsmParamCount_def]

/-- Total parameter count for the two-GSSM module parameterized by periodic CSI-ReST interval
`l_s` and auxiliary CSI parameter cost `csiParamCost` (which is `0` for `csiRestBiGssm`).
The `if 0 < l_s then 1 else 0` gate reflects whether periodic (`1 ≤ k ≤ T`) CSI-ReST refreshes
are active (`csiRestPeriodicRefreshCount`); see `BiGssmGraph.paramCount` for the graph-level
semantics including the initial `k = 0` injection. -/
def biGssmParamCountWithCsiCost (O N l_s csiParamCost : ℕ) : ℕ :=
  2 * mambaSsmParamCount O N + (if 0 < l_s then 1 else 0) * csiParamCost

/-- Definitional unfolding of `biGssmParamCountWithCsiCost`. -/
theorem biGssmParamCountWithCsiCost_def (O N l_s csiParamCost : ℕ) :
    biGssmParamCountWithCsiCost O N l_s csiParamCost =
      2 * mambaSsmParamCount O N + (if 0 < l_s then 1 else 0) * csiParamCost := by rfl

/-- Parameter count of `csiRestBiGssm` with zero-parameter CSI-ReST (`csiParamCost = 0`). -/
def biGssmParamCount (O N l_s : ℕ) : ℕ :=
  biGssmParamCountWithCsiCost O N l_s 0

/-- Definitional unfolding of `biGssmParamCount`. -/
theorem biGssmParamCount_def (O N l_s : ℕ) :
    biGssmParamCount O N l_s = biGssmParamCountWithCsiCost O N l_s 0 := by rfl

/-- **Zero parameter overhead**: `biGssmParamCount` is independent of `l_s` and equals
`biGssmParamCount O N 0` (twice `mambaSsmParamCount O N`). -/
theorem biGssmParamCount_eq_zero_refresh (O N l_s : ℕ) :
    biGssmParamCount O N l_s = biGssmParamCount O N 0 := by
  simp [biGssmParamCount_def, biGssmParamCountWithCsiCost]

/-- `biGssmParamCount O N l_s` equals `2 * mambaSsmParamCount O N` for every `l_s`. -/
theorem biGssmParamCount_eq_two_mul (O N l_s : ℕ) :
    biGssmParamCount O N l_s = 2 * mambaSsmParamCount O N := by
  simp [biGssmParamCount_def, biGssmParamCountWithCsiCost]

/-- Number of CSI-ReST coordinate injections $k \in \{0, \dots, T\}$ with $k \equiv 0
\pmod{l_s}$ (including initial `k = 0` injection, so at `l_s = 0` this equals `1`). -/
@[expose] def csiRestRefreshCount (T l_s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ k.1 % l_s = 0).card

/-- Number of strictly positive periodic CSI-ReST refresh steps $k \in \{1, \dots, T\}$ with
$k \equiv 0 \pmod{l_s}$ (equals `0` when `l_s = 0`). -/
@[expose] def csiRestPeriodicRefreshCount (T l_s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ 0 < k.1 ∧ k.1 % l_s = 0).card

/-- At `l_s = 0`, `csiRestRefreshCount T 0 = 1` counts solely the initial `k = 0` injection. -/
theorem csiRestRefreshCount_zero (T : ℕ) : csiRestRefreshCount T 0 = 1 := by
  have h : ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ k.1 % 0 = 0) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_zero, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero]
  rw [csiRestRefreshCount, h, Finset.card_singleton]

/-- At `l_s = 0`, no strictly positive step triggers periodic refresh. -/
theorem csiRestPeriodicRefreshCount_zero (T : ℕ) : csiRestPeriodicRefreshCount T 0 = 0 := by
  have h : ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ 0 < k.1 ∧ k.1 % 0 = 0) = ∅ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_zero, Finset.notMem_empty,
      iff_false, not_and]
    intro hk; exact hk.ne'
  rw [csiRestPeriodicRefreshCount, h, Finset.card_empty]

/-- Decomposition of total `csiRestRefreshCount` into the initial `k = 0` injection plus
`csiRestPeriodicRefreshCount`. -/
theorem csiRestRefreshCount_eq_one_add_periodic (T l_s : ℕ) :
    csiRestRefreshCount T l_s = 1 + csiRestPeriodicRefreshCount T l_s := by
  have huniv : ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ k.1 % l_s = 0) =
      insert (0 : Fin (T + 1))
        ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ 0 < k.1 ∧ k.1 % l_s = 0) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hk
      rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr ⟨hpos, hk⟩
    · rintro (h0 | ⟨_, hk⟩)
      · rw [h0]; simp
      · exact hk
  have hnot : (0 : Fin (T + 1)) ∉
      ((Finset.univ : Finset (Fin (T + 1))).filter fun k ↦ 0 < k.1 ∧ k.1 % l_s = 0) := by
    simp
  rw [csiRestRefreshCount, huniv, Finset.card_insert_of_notMem hnot, csiRestPeriodicRefreshCount,
    Nat.add_comm]

/-- Multiply-accumulate (MAC) count for the two-GSSM module with CSI-ReST parameterized by a
per-refresh assignment MAC cost `refreshCost`: per step in each of the two branches, `O + 1` MACs
form $\Delta_t$, $3 N$ form $\tilde{\mathbf{B}}_t, \mathbf{B}_t, \mathbf{C}_t$, $N^2$ scale
$\tilde{\mathbf{A}}$, $N^2 + N$ update $\mathbf{h}_t$, and $N$ form $y_t$, plus `T` branch-sum
operations and `2 * csiRestRefreshCount T l_s * refreshCost` refresh MACs. -/
def biGssmMacCountWithRefreshCost (T O N l_s refreshCost : ℕ) : ℕ :=
  2 * (T * (O + 1 + 5 * N + 2 * (N * N)) + csiRestRefreshCount T l_s * refreshCost) + T

/-- Definitional unfolding of `biGssmMacCountWithRefreshCost`. -/
theorem biGssmMacCountWithRefreshCost_def (T O N l_s refreshCost : ℕ) :
    biGssmMacCountWithRefreshCost T O N l_s refreshCost =
      2 * (T * (O + 1 + 5 * N + 2 * (N * N)) + csiRestRefreshCount T l_s * refreshCost) + T := by
  rfl

/-- MAC count of `csiRestBiGssm` where coordinate assignment `injectCsiCoord` incurs
`refreshCost = 0` MACs. -/
def biGssmMacCount (T O N l_s : ℕ) : ℕ :=
  biGssmMacCountWithRefreshCost T O N l_s 0

/-- Definitional unfolding of `biGssmMacCount`. -/
theorem biGssmMacCount_def (T O N l_s : ℕ) :
    biGssmMacCount T O N l_s = biGssmMacCountWithRefreshCost T O N l_s 0 := by rfl

/-- Closed-form MAC count of `csiRestBiGssm`, independent of `l_s`. -/
theorem biGssmMacCount_eq (T O N l_s : ℕ) :
    biGssmMacCount T O N l_s = 2 * (T * (O + 1 + 5 * N + 2 * (N * N))) + T := by
  simp [biGssmMacCount_def, biGssmMacCountWithRefreshCost_def]

/-- **Zero computational (MAC) overhead**: for every sequence length `T`, dimensions `O, N`, and
refresh interval `l_s`, `biGssmMacCount T O N l_s` equals the no-refresh count
`biGssmMacCount T O N 0`. -/
theorem biGssmMacCount_eq_zero_refresh (T O N l_s : ℕ) :
    biGssmMacCount T O N l_s = biGssmMacCount T O N 0 := by
  simp [biGssmMacCount_def, biGssmMacCountWithRefreshCost]

/-- Concrete counterexample for the duplicate-subscript typo $\mathbf{y}_i^{\kappa_1} +
\mathbf{y}_i^{\kappa_1}$ versus the true two-GSSM output $\mathbf{y}_i^{\kappa_1} +
\mathbf{y}_i^{\kappa_2}$ on non-degenerate Mamba parameters ($O = 1, N = 2, T = 2, l_s = 2,
\mathrm{snr} = 1$). -/
theorem erratum2_duplicate_y_kappa1_ne :
    ∃ (θ₁ θ₂ : MambaSsmParams 1 2) (z : Fin 2 → ℝ),
      θ₁ ≠ θ₂ ∧
      (θ₁.G ≠ 0 ∧ θ₁.Hd ≠ 0 ∧ θ₁.Hb ≠ 0 ∧ θ₁.Hc ≠ 0 ∧ θ₁.Atilde ≠ 0) ∧
      (θ₂.G ≠ 0 ∧ θ₂.Hd ≠ 0 ∧ θ₂.Hb ≠ 0 ∧ θ₂.Hc ≠ 0 ∧ θ₂.Atilde ≠ 0) ∧
      z ≠ 0 ∧
      let x₁ := scanExchange idScanMatrix z
      let x₂ := scanExchange revScanMatrix z
      let y₁ := csiRestSsmOp (mambaDiscretize θ₁ x₁) 2 1 x₁
      let y₂ := csiRestSsmOp (mambaDiscretize θ₂ x₂) 2 1 x₂
      let yκ₁ := scanRecover idScanMatrix y₁
      let yκ₂ := scanRecover revScanMatrix y₂
      yκ₁ + yκ₁ ≠ yκ₁ + yκ₂ ∧ yκ₁ + yκ₂ = csiRestBiGssmIdRev θ₁ θ₂ 2 1 z := by
  let θ₁ : MambaSsmParams 1 2 :=
    { G := ![1]
      Hd := ![1]
      delta := 0
      Hb := ![1, 1]
      Hc := ![1, 1]
      Atilde := Matrix.diagonal ![-1, -2] }
  let θ₂ : MambaSsmParams 1 2 :=
    { G := ![1]
      Hd := ![1]
      delta := 0
      Hb := ![1, 1]
      Hc := ![1, 1]
      Atilde := Matrix.diagonal ![-1, -3] }
  let z : Fin 2 → ℝ := ![1, 0]
  refine ⟨θ₁, θ₂, z, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun θ ↦ θ.Atilde 1 1) h
    norm_num [θ₁, θ₂] at h0
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; norm_num [θ₁] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₁] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₁] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₁] at h0
    · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [θ₁] at h0
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; norm_num [θ₂] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₂] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₂] at h0
    · intro h; have h0 := congrFun h 0; norm_num [θ₂] at h0
    · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [θ₂] at h0
  · intro h; have h0 := congrFun h 0; norm_num [z] at h0
  · dsimp only
    constructor
    · intro heq
      have hcoord : scanRecover idScanMatrix
          (csiRestSsmOp (mambaDiscretize θ₁ (scanExchange idScanMatrix z)) 2 1
            (scanExchange idScanMatrix z)) 0 =
          scanRecover revScanMatrix
          (csiRestSsmOp (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
            (scanExchange revScanMatrix z)) 0 :=
        congrFun (add_left_cancel heq) 0
      set Δ : ℝ := mambaDelta θ₁ 1
      have hΔ1 : 1 < Δ := by
        have hexp : Real.exp 1 < 1 + Real.exp 1 := by linarith
        have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
        rw [Real.log_exp] at hlog
        simpa [Δ, mambaDelta_def, Real.softplus_def, θ₁, dotProduct] using hlog
      have hx₁0 : scanExchange idScanMatrix z 0 = 1 := by
        simp [scanExchange_apply, idScanMatrix_def, z]
      have hyκ₁0 : scanRecover idScanMatrix
          (csiRestSsmOp (mambaDiscretize θ₁ (scanExchange idScanMatrix z)) 2 1
            (scanExchange idScanMatrix z)) 0 = Real.exp (-Δ) + 2 * Δ := by
        have hs1 : csiRestState (mambaDiscretize θ₁ (scanExchange idScanMatrix z)) 2 1
            (scanExchange idScanMatrix z) (0 : Fin 2).succ =
            ![Real.exp (-Δ) + Δ, Δ] := by
          rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ (by decide),
            show (0 : Fin 2).castSucc = 0 from rfl, csiRestState_zero]
          have hA : (mambaDiscretize θ₁ (scanExchange idScanMatrix z)).A 0 =
              Matrix.diagonal ![Real.exp (-Δ), Real.exp (-2 * Δ)] := by
            rw [mambaDiscretize_A_diagonal θ₁ _ rfl 0, hx₁0]
            congr 1
            ext i
            fin_cases i <;> simp [θ₁, Δ]; ring_nf
          rw [hA, mambaDiscretize_B, hx₁0]
          ext i
          fin_cases i <;>
            simp [Matrix.mulVec_diagonal, injectCsiCoord_apply, θ₁, Δ]
        have hid : ∀ v : Fin 2 → ℝ, scanRecover idScanMatrix v 0 = v 0 := fun v ↦ by
          rw [scanRecover_def, idScanMatrix_inv, idScanMatrix_def, Matrix.one_mulVec]
        rw [hid, csiRestSsmOp_apply, hs1, mambaDiscretize_C, hx₁0]
        simp only [θ₁, Pi.smul_apply, smul_eq_mul, one_mul, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hx₂0 : scanExchange revScanMatrix z 0 = 0 := by
        simp [scanExchange_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, z]
      have hx₂1 : scanExchange revScanMatrix z 1 = 1 := by
        simp [scanExchange_apply, Matrix.mulVec, dotProduct, z]
      have hΔ₂1 : mambaDelta θ₂ (scanExchange revScanMatrix z 1) = Δ := by
        rw [hx₂1]
        simp [mambaDelta_def, Δ, θ₁, θ₂, dotProduct]
      have hyκ₂0 : scanRecover revScanMatrix
          (csiRestSsmOp (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
            (scanExchange revScanMatrix z)) 0 = 1 + Δ := by
        rw [scanRecover_def, revScanMatrix_inv]
        have hrev0 : ∀ v : Fin 2 → ℝ, (revScanMatrix *ᵥ v) 0 = v 1 := fun v ↦ by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hrev0, csiRestSsmOp_apply]
        have hs1_1 : csiRestState (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
            (scanExchange revScanMatrix z) (0 : Fin 2).succ 1 = 0 := by
          rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ (by decide),
            show (0 : Fin 2).castSucc = 0 from rfl, csiRestState_zero, Pi.add_apply]
          have hA : (mambaDiscretize θ₂ (scanExchange revScanMatrix z)).A 0 =
              Matrix.diagonal ![Real.exp (-mambaDelta θ₂ 0),
                Real.exp (-3 * mambaDelta θ₂ 0)] := by
            rw [mambaDiscretize_A_diagonal θ₂ _ rfl 0, hx₂0]
            congr 1
            ext i
            fin_cases i <;> simp [θ₂]; ring_nf
          rw [hA, mambaDiscretize_B, hx₂0]
          simp [Matrix.mulVec_diagonal, injectCsiCoord_apply]
        have hs2 : csiRestState (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
            (scanExchange revScanMatrix z) (1 : Fin 2).succ = ![1, Δ] := by
          have hA : (mambaDiscretize θ₂ (scanExchange revScanMatrix z)).A 1 =
              Matrix.diagonal ![Real.exp (-Δ), Real.exp (-3 * Δ)] := by
            rw [mambaDiscretize_A_diagonal θ₂ _ rfl 1, hΔ₂1]
            congr 1
            ext i
            fin_cases i <;> simp; ring_nf
          have hs2_0 : csiRestState (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
              (scanExchange revScanMatrix z) (1 : Fin 2).succ 0 = 1 := by
            rw [csiRestState_succ, csiRestStep_of_mod_eq_zero _ _ _ _ _ (by decide)]
            simp [injectCsiCoord_apply]
          have hs2_1 : csiRestState (mambaDiscretize θ₂ (scanExchange revScanMatrix z)) 2 1
              (scanExchange revScanMatrix z) (1 : Fin 2).succ 1 = Δ := by
            rw [csiRestState_succ, csiRestStep_of_mod_eq_zero _ _ _ _ _ (by decide),
              injectCsiCoord_pos_idx _ _ (by decide), Pi.add_apply, hA, Matrix.mulVec_diagonal,
              show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, hs1_1, mambaDiscretize_B,
              hΔ₂1, hx₂1]
            simp [θ₂]
          ext i
          fin_cases i
          · exact hs2_0
          · exact hs2_1
        rw [hs2, mambaDiscretize_C, hx₂1]
        simp [θ₂, dotProduct, Fin.sum_univ_two]
      rw [hyκ₁0, hyκ₂0] at hcoord
      have hexp_pos : 0 < Real.exp (-Δ) := Real.exp_pos _
      linarith
    · rfl

end FullBiGssm

/-! ### Non-vacuity witness -/

section NonVacuity

private noncomputable def mambaWitness₁ : MambaSsmParams 2 2 where
  G := ![1, 2]
  Hd := ![1, 1]
  delta := 0
  Hb := ![1, 1]
  Hc := ![1, 1]
  Atilde := Matrix.diagonal ![-1, -2]

private noncomputable def mambaWitness₂ : MambaSsmParams 2 2 where
  G := ![2, 1]
  Hd := ![1, 1]
  delta := 1
  Hb := ![1, 2]
  Hc := ![1, 1]
  Atilde := Matrix.diagonal ![-1, -3]

private lemma mambaDelta_witness₁_zero : mambaDelta mambaWitness₁ 0 = Real.log 2 := by
  simp [mambaDelta_def, Real.softplus_def, mambaWitness₁]
  norm_num

private lemma exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private lemma exp_neg_two_mul_log_two : Real.exp (-(Real.log 2 * 2)) = 1 / 4 := by
  have hlog4 : -(Real.log 2 * 2) = -Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hlog4, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Non-vacuity witness exercising selective Mamba ZOH discretization, diagonal forgetting in
`(0, 1)`, strict forgetting vs. CSI-ReST refresh separation (`5 / 4 < 5` vs. `5`), the uniform
horizon-independent anti-forgetting lower bound, full bidirectional `csiRestBiGssmIdRev`, and
zero parameter / zero MAC overhead. -/
theorem exists_nontrivial_csiRest_mamba_witness :
    ∃ (θ₁ θ₂ : MambaSsmParams 2 2) (z : Fin 4 → ℝ),
      θ₁ ≠ θ₂ ∧ z ≠ 0 ∧
      (∀ t i, 0 < (mambaDiscretize θ₁ z).A t i i ∧ (mambaDiscretize θ₁ z).A t i i < 1) ∧
      (open scoped Matrix.Norms.Operator in ∀ t, ‖(mambaDiscretize θ₁ z).A t‖ < 1) ∧
      csiRestState (mambaDiscretize θ₁ z) 0 5 z 2 0 = 5 / 4 ∧
      csiRestState (mambaDiscretize θ₁ z) 2 5 z 2 0 = 5 ∧
      (∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
        ∀ k : Fin 5, 5 * α ≤ csiRestState (mambaDiscretize θ₁ z) 2 5 z k 0) ∧
      0 < csiRestBiGssmIdRev θ₁ θ₂ 2 5 z 2 ∧
      biGssmParamCount 2 2 2 = biGssmParamCount 2 2 0 ∧
      biGssmMacCount 4 2 2 2 = biGssmMacCount 4 2 2 0 := by
  let z : Fin 4 → ℝ := ![0, 0, 1, 2]
  refine ⟨mambaWitness₁, mambaWitness₂, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    biGssmParamCount_eq_zero_refresh 2 2 2, biGssmMacCount_eq_zero_refresh 4 2 2 2⟩
  · intro h
    have h0 := congrArg (fun θ ↦ θ.delta) h
    norm_num [mambaWitness₁, mambaWitness₂] at h0
  · intro h
    have h2 := congrFun h 2
    norm_num [z] at h2
  · intro t i
    exact mambaDiscretize_A_diagonal_forgetting mambaWitness₁ z rfl
      (fun j ↦ by fin_cases j <;> norm_num) t i
  · intro t
    exact linfty_opNorm_mambaDiscretize_A_diagonal_lt_one (by norm_num) mambaWitness₁ z rfl
      (fun j ↦ by fin_cases j <;> norm_num) t
  · have hAt : ∀ t : Fin 4, z t = 0 →
        (mambaDiscretize mambaWitness₁ z).A t = Matrix.diagonal ![1 / 2, 1 / 4] := by
      intro t hzt
      rw [mambaDiscretize_A_diagonal mambaWitness₁ z rfl t, hzt, mambaDelta_witness₁_zero]
      congr 1
      ext i
      fin_cases i
      · simp [exp_neg_log_two]
      · simp [exp_neg_two_mul_log_two]
    have hs1 : csiRestState (mambaDiscretize mambaWitness₁ z) 0 5 z (0 : Fin 4).succ 0 = 5 / 2 := by
      rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ (by decide),
        show (0 : Fin 4).castSucc = 0 from rfl, csiRestState_zero, Pi.add_apply, hAt 0 rfl,
        mambaDiscretize_B, show z 0 = 0 from rfl]
      norm_num [Matrix.mulVec_diagonal, injectCsiCoord_apply]
    have hs2 : csiRestState (mambaDiscretize mambaWitness₁ z) 0 5 z (1 : Fin 4).succ 0 = 5 / 4 := by
      rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ (by decide),
        show (1 : Fin 4).castSucc = (0 : Fin 4).succ from rfl, Pi.add_apply, hAt 1 rfl,
        mambaDiscretize_B, show z 1 = 0 from rfl, Matrix.mulVec_diagonal, hs1]
      norm_num
    exact hs2
  · exact csiRestState_zero_idx_eq_snr (by norm_num) (mambaDiscretize mambaWitness₁ z) 2 5 z 2
      (by decide)
  · refine ⟨Real.exp (-mambaDelta mambaWitness₁ 2), Real.exp_pos _, ?_, fun k ↦ ?_⟩
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mambaDelta_pos mambaWitness₁ 2).le)
    · have hpow : 5 * Real.exp (-mambaDelta mambaWitness₁ 2) =
          5 * Real.exp (-mambaDelta mambaWitness₁ 2) ^ (2 - 1) := by simp
      rw [hpow]
      refine csiRestState_zero_idx_ge (by norm_num) (mambaDiscretize mambaWitness₁ z)
        (by norm_num) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mambaDelta_pos mambaWitness₁ 2).le))
        (by norm_num) z (mambaDiscretize_A_diagonal_nonneg mambaWitness₁ z rfl)
        ?_ (mambaDiscretize_B_smul_nonneg mambaWitness₁ z fun i ↦ by
          fin_cases i <;> norm_num [mambaWitness₁]) k
      intro t
      rw [mambaDiscretize_A_diagonal mambaWitness₁ z rfl t, Matrix.diagonal_apply_eq]
      refine Real.exp_le_exp.mpr ?_
      have hzle : z t ≤ 2 := by fin_cases t <;> norm_num [z]
      have hdot : mambaWitness₁.G ⬝ᵥ mambaWitness₁.Hd = 3 := by
        norm_num [mambaWitness₁, dotProduct, Fin.sum_univ_two]
      have hΔle : mambaDelta mambaWitness₁ (z t) ≤ mambaDelta mambaWitness₁ 2 := by
        rw [mambaDelta_def, mambaDelta_def, hdot]
        exact Real.strictMono_softplus.monotone (by linarith)
      rw [show (⟨0, by norm_num⟩ : Fin 2) = 0 from rfl]
      simp only [mambaWitness₁]
      norm_num
      exact hΔle
  · rw [csiRestBiGssmIdRev_def, csiRestBiGssm_eq_sum_scanRecover, Pi.add_apply]
    have hnonneg₁ := mambaDiscretize_A_diagonal_nonneg mambaWitness₁ (scanExchange idScanMatrix z)
      rfl
    have hB₁ := mambaDiscretize_B_smul_nonneg mambaWitness₁ (scanExchange idScanMatrix z)
      fun i ↦ by fin_cases i <;> norm_num [mambaWitness₁]
    have hst₁ := csiRestState_nonneg (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
      2 5 (by norm_num) (scanExchange idScanMatrix z) hnonneg₁ hB₁ (2 : Fin 4).succ
    have hterm₁ :
        0 < csiRestSsmOp (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z)) 2 5
          (scanExchange idScanMatrix z) 2 := by
      have hst_0 : 0 < csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
          2 5 (scanExchange idScanMatrix z) (2 : Fin 4).succ 0 := by
        rw [csiRestState_succ, csiRestStep_of_mod_ne_zero _ _ _ _ _ (by decide), Pi.add_apply,
          mambaDiscretize_A_diagonal mambaWitness₁ _ rfl 2, Matrix.mulVec_diagonal]
        have hpos_a : 0 < Real.exp (mambaDelta mambaWitness₁ (scanExchange idScanMatrix z 2) *
            (-1 : ℝ)) := Real.exp_pos _
        have hprev : csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
            2 5 (scanExchange idScanMatrix z) (2 : Fin 4).castSucc 0 = 5 := by
          rw [show (2 : Fin 4).castSucc = ⟨2, by decide⟩ from rfl]
          exact csiRestState_zero_idx_eq_snr (by norm_num) _ 2 5 _ ⟨2, by decide⟩ (by decide)
        have hterm0 : 0 ≤ (scanExchange idScanMatrix z 2 •
            (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z)).B 2) 0 := hB₁ 2 0
        have hA20 : 0 < Real.exp (mambaDelta mambaWitness₁ (scanExchange idScanMatrix z 2) *
            ![-1, -2] 0) *
            csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
              2 5 (scanExchange idScanMatrix z) (2 : Fin 4).castSucc 0 := by
          rw [hprev]
          simpa [mambaWitness₁] using mul_pos hpos_a (by norm_num : (0 : ℝ) < 5)
        linarith
      rw [csiRestSsmOp_apply, mambaDiscretize_C]
      have hx₁2 : scanExchange idScanMatrix z 2 = 1 := by
        simp [scanExchange_apply, idScanMatrix_def, z]
      rw [hx₁2]
      have hsum : (1 : ℝ) • mambaWitness₁.Hc ⬝ᵥ
          csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
            2 5 (scanExchange idScanMatrix z) (2 : Fin 4).succ =
          csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
            2 5 (scanExchange idScanMatrix z) (2 : Fin 4).succ 0 +
          csiRestState (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z))
            2 5 (scanExchange idScanMatrix z) (2 : Fin 4).succ 1 := by
        simp [mambaWitness₁, dotProduct, Fin.sum_univ_two]
      rw [hsum]
      linarith [hst₁ 1]
    have h₁ : 0 < scanRecover idScanMatrix
        (csiRestSsmOp (mambaDiscretize mambaWitness₁ (scanExchange idScanMatrix z)) 2 5
          (scanExchange idScanMatrix z)) 2 := by
      rw [scanRecover_def, idScanMatrix_inv,
        show ∀ v : Fin 4 → ℝ, idScanMatrix *ᵥ v = v from fun v ↦ by
          rw [idScanMatrix_def, Matrix.one_mulVec]]
      exact hterm₁
    have hnonneg₂ := mambaDiscretize_A_diagonal_nonneg mambaWitness₂ (scanExchange revScanMatrix z)
      rfl
    have hB₂ := mambaDiscretize_B_smul_nonneg mambaWitness₂ (scanExchange revScanMatrix z)
      fun i ↦ by fin_cases i <;> norm_num [mambaWitness₂]
    have h₂ : 0 ≤ scanRecover revScanMatrix
        (csiRestSsmOp (mambaDiscretize mambaWitness₂ (scanExchange revScanMatrix z)) 2 5
          (scanExchange revScanMatrix z)) 2 := by
      rw [scanRecover_def, revScanMatrix_inv]
      have hrev2 : ∀ v : Fin 4 → ℝ, (revScanMatrix *ᵥ v) 2 = v 1 := fun v ↦ by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hrev2, csiRestSsmOp_apply, mambaDiscretize_C]
      have hx₂1 : scanExchange revScanMatrix z 1 = 1 := by
        simp [scanExchange_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z]
      rw [hx₂1]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
      · fin_cases i <;> norm_num [mambaWitness₂]
      · exact csiRestState_nonneg _ 2 5 (by norm_num) _ hnonneg₂ hB₂ (1 : Fin 4).succ i
    linarith

end NonVacuity

end

end Papers.arxiv_2409_16592
