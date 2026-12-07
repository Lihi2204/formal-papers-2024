module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Liu, "Numerical Ergodicity of
   Stochastic Allen--Cahn Equation driven by Multiplicative White Noise", arXiv:2408.02935v2,
   https://arxiv.org/abs/2408.02935v2, DOI: https://doi.org/10.4208/cmr.2024-0042. Original paper
   copyright (c) 2024-2025 Zhihui Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PorousMedium.SineBasis1D
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousOn

/-!
# Preliminaries, Spectral Galerkin Discretization, and Assumptions (`arXiv:2408.02935v2`)

Formalizes Section 2.1 and the operator setup of Section 2.2 of Zhihui Liu,
*"Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative White Noise"*
(`arXiv:2408.02935v2`):

1. **Dirichlet Laplacian eigenpairs and Poincaré inequality on $(0, 1)$** (Section 2.1, eqs. (2.1)
   and (2.2)):
   - Eigenvalues $\lambda_k = (k + 1)^2 \pi^2$ (`dirichletEigenvalue`) with first eigenvalue
     $\lambda_1 = \pi^2$ (`lambdaOne`), and eigenvectors
     $e_k(\xi) = \sqrt{2} \sin((k + 1)\pi \xi)$ (`dirichletEigenfun`) vanishing at $0$ and $1$.
   - Eigenvalue equation $-\Delta e_k = \lambda_k e_k$ (`neg_deriv_deriv_dirichletEigenfun`),
     $L^2(0, 1)$ orthonormality (`integral_dirichletEigenfun_mul`), gradient orthogonality
     (`integral_deriv_dirichletEigenfun_mul`), and infinite-mode Parseval completeness
     (`hasSum_sq_integral_mul_dirichletEigenfun`).
   - Spectral Galerkin subspace $V_N = \mathrm{span}\{e_1, \dots, e_N\}$ (`GalerkinSpace N`),
     spatial function evaluation (`galerkinFun`), fractional Sobolev interpolation norms
     $\|\cdot\|_\theta$ (`sobolevNorm`), $\dot H^1$–$\dot H^{-1}$ dual pairing
     ${}_1\langle \cdot, \cdot \rangle_{-1}$ (`sobolevDualPairing`), and the Poincaré inequality
     $\|\nabla x\|^2 \ge \lambda_1 \|x\|^2$ (`poincare_ineq`).
2. **Main assumptions on drift $f$ and diffusion $g$, and Nemytskii operators $F, G$** (Section 2.1,
   Assumptions 2.1 and 2.2, eqs. (2.5)–(2.12)):
   - `HasOneSidedLipschitz`, `HasDriftCoercivity`,
     `HasPolynomialGrowth`, and bundled `DriftAssumption` (including `Continuous f`, a regularity
     condition omitted from `24.12.2.tex:232-241` yet required for Lemma 2.1).
   - Nemytskii drift operator $F(x)(\xi) = f(x(\xi))$ and its Galerkin projection
     $\mathcal{P}_N F : V_N \to V_N$ (`projNemytskiiDrift`), together with operator monotonicity
     (2.9) (`sobolevDualPairing_sub_projNemytskiiDrift_le`), coercivity (2.10)
     (`sobolevDualPairing_projNemytskiiDrift_le`), and continuity.
   - `HasBoundedDiffusion`, `HasNonzeroBoundedDiffusion`, and bundled
     `DiffusionAssumption`.
   - Nemytskii diffusion operator $G(x) h(\xi) = g(x(\xi)) h(\xi)$, mode Parseval
     identity (`hasSum_sq_inner_nemytskiiDiffusion`), and Galerkin diffusion covariance matrix
     $[\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ (`galerkinDiffusionCov`) with positive
     semidefiniteness, diagonal bound $\le K_6^2$, and positive definiteness under
     `DiffusionAssumption`.
3. **DIEG discrete operators** (Section 2.2, eqs. (DIEG), (2.14)–(2.17)):
   - Spectral Galerkin Laplacian $\Delta_N : V_N \to V_N$ (`galerkinLaplacian`), discrete one-step
     resolvent $S_{N,\tau} = (\mathrm{Id} - \tau \Delta_N)^{-1}$ (`diegSemigroup`), and implicit
     drift operator $\hat F(x) = (\mathrm{Id} - \tau \Delta_N)x - \tau \mathcal{P}_N F(x)$
     (`implicitDriftOp`).
-/

public section

open Filter MeasureTheory PorousMedium Set
open scoped InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2408_02935

/-! ### 1. Dirichlet Laplacian Eigenpairs on $(0, 1)$ -/

/-- The first Dirichlet Laplacian eigenvalue $\lambda_1 = \pi^2$ on $(0, 1)$. -/
noncomputable def lambdaOne : ℝ := Real.pi ^ 2

theorem lambdaOne_def : lambdaOne = Real.pi ^ 2 := by rfl

theorem lambdaOne_pos : 0 < lambdaOne := by
  rw [lambdaOne_def]
  positivity

/-- The $k$-th Dirichlet Laplacian eigenvalue $\lambda_{k+1} = (k + 1)^2 \pi^2$ on $(0, 1)$
($0$-indexed by $k \in \mathbb{N}$). -/
noncomputable def dirichletEigenvalue (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2

theorem dirichletEigenvalue_def (k : ℕ) :
    dirichletEigenvalue k = ((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by rfl

@[simp]
theorem dirichletEigenvalue_zero : dirichletEigenvalue 0 = lambdaOne := by
  simp [dirichletEigenvalue_def, lambdaOne_def]

theorem lambdaOne_le_dirichletEigenvalue (k : ℕ) :
    lambdaOne ≤ dirichletEigenvalue k := by
  rw [lambdaOne_def, dirichletEigenvalue_def]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : (1 : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ zero_le_one hk 2
  nlinarith [sq_nonneg Real.pi]

theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue k :=
  lt_of_lt_of_le lambdaOne_pos (lambdaOne_le_dirichletEigenvalue k)

theorem dirichletEigenvalue_nonneg (k : ℕ) : 0 ≤ dirichletEigenvalue k :=
  (dirichletEigenvalue_pos k).le

theorem dirichletEigenvalue_eq_sineFreq_sq (k : ℕ) :
    dirichletEigenvalue k = (sineFreq (1 / 2) k) ^ 2 := by
  rw [dirichletEigenvalue_def, sineFreq_def]
  ring

/-- The $k$-th orthonormal Dirichlet Laplacian eigenfunction
$e_{k+1}(\xi) = \sqrt{2} \sin((k + 1)\pi \xi)$ on $(0, 1)$ ($0$-indexed by $k \in \mathbb{N}$). -/
noncomputable def dirichletEigenfun (k : ℕ) (ξ : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)

theorem dirichletEigenfun_def (k : ℕ) (ξ : ℝ) :
    dirichletEigenfun k ξ = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ) := by rfl

theorem dirichletEigenfun_eq_sineBasis (k : ℕ) (ξ : ℝ) :
    dirichletEigenfun k ξ = sineBasis (1 / 2) k (ξ - 1 / 2) := by
  rw [dirichletEigenfun_def, sineBasis_def, sineFreq_def]
  have hsqrt : 1 / Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
  have harg : ((k : ℝ) + 1) * Real.pi / (2 * (1 / 2)) * (ξ - 1 / 2 + 1 / 2) =
      ((k : ℝ) + 1) * Real.pi * ξ := by ring
  rw [hsqrt, harg]

theorem contDiff_dirichletEigenfun (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dirichletEigenfun k) := by
  have h : dirichletEigenfun k = fun ξ ↦ sineBasis (1 / 2) k (ξ - 1 / 2) :=
    funext (dirichletEigenfun_eq_sineBasis k)
  rw [h]
  exact (contDiff_sineBasis (1 / 2) k).comp (contDiff_id.sub contDiff_const)

theorem continuous_dirichletEigenfun (k : ℕ) : Continuous (dirichletEigenfun k) :=
  (contDiff_dirichletEigenfun k).continuous

/-- Homogeneous Dirichlet boundary condition at $\xi = 0$: $e_k(0) = 0$. -/
@[simp]
theorem dirichletEigenfun_zero_right (k : ℕ) : dirichletEigenfun k 0 = 0 := by
  simp [dirichletEigenfun_def]

/-- Homogeneous Dirichlet boundary condition at $\xi = 1$: $e_k(1) = 0$. -/
@[simp]
theorem dirichletEigenfun_one_right (k : ℕ) : dirichletEigenfun k 1 = 0 := by
  rw [dirichletEigenfun_eq_sineBasis, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact sineBasis_pos_endpoint (by norm_num) k

theorem deriv_dirichletEigenfun (k : ℕ) (ξ : ℝ) :
    deriv (dirichletEigenfun k) ξ = deriv (sineBasis (1 / 2) k) (ξ - 1 / 2) := by
  have h : dirichletEigenfun k = fun x ↦ sineBasis (1 / 2) k (x - 1 / 2) :=
    funext (dirichletEigenfun_eq_sineBasis k)
  rw [h, deriv_comp_sub_const]

/-- Eigenvalue equation (2.1):
$-\Delta e_k(\xi) = -e_k''(\xi) = \lambda_k e_k(\xi)$ for all $k \in \mathbb{N}$ and
$\xi \in \mathbb{R}$. -/
theorem neg_deriv_deriv_dirichletEigenfun (k : ℕ) (ξ : ℝ) :
    -deriv (deriv (dirichletEigenfun k)) ξ = dirichletEigenvalue k * dirichletEigenfun k ξ := by
  have h1 : deriv (dirichletEigenfun k) = fun x ↦ deriv (sineBasis (1 / 2) k) (x - 1 / 2) :=
    funext (deriv_dirichletEigenfun k)
  rw [h1, deriv_comp_sub_const, deriv_deriv_sineBasis, dirichletEigenvalue_eq_sineFreq_sq,
    dirichletEigenfun_eq_sineBasis]
  ring

/-- $L^2(0, 1)$ orthonormality of the Dirichlet Laplacian eigenvectors
$\{e_k\}_{k \in \mathbb{N}}$. -/
theorem integral_dirichletEigenfun_mul (j k : ℕ) :
    ∫ ξ in (0 : ℝ)..1, dirichletEigenfun j ξ * dirichletEigenfun k ξ =
      if j = k then 1 else 0 := by
  have hcongr : (fun ξ ↦ dirichletEigenfun j ξ * dirichletEigenfun k ξ) =
      fun ξ ↦ sineBasis (1 / 2) j (ξ - 1 / 2) * sineBasis (1 / 2) k (ξ - 1 / 2) := by
    ext ξ; rw [dirichletEigenfun_eq_sineBasis, dirichletEigenfun_eq_sineBasis]
  rw [hcongr, intervalIntegral.integral_comp_sub_right
    (fun x ↦ sineBasis (1 / 2) j x * sineBasis (1 / 2) k x) (1 / 2 : ℝ)]
  norm_num
  exact integral_sineBasis_mul_sineBasis (by norm_num) j k

/-- Gradient orthogonality $\int_0^1 e_j'(\xi) e_k'(\xi)\,\mathrm{d}\xi = \lambda_j \delta_{jk}$ on
$(0, 1)$. -/
theorem integral_deriv_dirichletEigenfun_mul (j k : ℕ) :
    ∫ ξ in (0 : ℝ)..1, deriv (dirichletEigenfun j) ξ * deriv (dirichletEigenfun k) ξ =
      if j = k then dirichletEigenvalue j else 0 := by
  have hcongr : (fun ξ ↦ deriv (dirichletEigenfun j) ξ * deriv (dirichletEigenfun k) ξ) =
      fun ξ ↦ deriv (sineBasis (1 / 2) j) (ξ - 1 / 2) *
        deriv (sineBasis (1 / 2) k) (ξ - 1 / 2) := by
    ext ξ; rw [deriv_dirichletEigenfun, deriv_dirichletEigenfun]
  rw [hcongr, intervalIntegral.integral_comp_sub_right
    (fun x ↦ deriv (sineBasis (1 / 2) j) x * deriv (sineBasis (1 / 2) k) x) (1 / 2 : ℝ),
    show (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 = (1 / 2 : ℝ) by norm_num,
    integral_deriv_sineBasis_mul_deriv_sineBasis (by norm_num) j k,
    dirichletEigenvalue_eq_sineFreq_sq]

/-- Infinite-mode Parseval identity on $L^2(0, 1)$ for the Dirichlet Laplacian eigenbasis
$\{e_m\}_{m \in \mathbb{N}}$: for any function $h : \mathbb{R} \to \mathbb{R}$ continuous on
$[0, 1]$,
$\sum_{m=0}^\infty (\int_0^1 h(\xi) e_m(\xi)\,\mathrm{d}\xi)^2 = \int_0^1 h(\xi)^2\,\mathrm{d}\xi$.
-/
theorem hasSum_sq_integral_mul_dirichletEigenfun {h : ℝ → ℝ} (hh : Continuous h) :
    HasSum (fun m : ℕ ↦ (∫ ξ in (0 : ℝ)..1, h ξ * dirichletEigenfun m ξ) ^ 2)
      (∫ ξ in (0 : ℝ)..1, h ξ ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ h (x + 1 / 2)
  have hg_cont : Continuous g := hh.comp (continuous_id.add continuous_const)
  have : IsFiniteMeasure (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2))
    (hg_cont.norm.continuousOn)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) :=
    MemLp.of_bound hg_cont.aestronglyMeasurable ‖g x₀‖
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx₀ (Ioc_subset_Icc_self hx))
  have hparseval := hasSum_sq_integral_mul_sineBasis (L := 1 / 2) (by norm_num) hg_mem
  have hterm : (fun m : ℕ ↦ (∫ ξ in (0 : ℝ)..1, h ξ * dirichletEigenfun m ξ) ^ 2) =
      fun m : ℕ ↦ (∫ x in (-(1 / 2 : ℝ))..(1 / 2), g x * sineBasis (1 / 2) m x) ^ 2 := by
    ext m; congr 1
    have h1 : (fun ξ ↦ h ξ * dirichletEigenfun m ξ) =
        fun ξ ↦ g (ξ - 1 / 2) * sineBasis (1 / 2) m (ξ - 1 / 2) := by
      ext ξ; simp [g, dirichletEigenfun_eq_sineBasis]
    rw [h1, intervalIntegral.integral_comp_sub_right
      (fun x ↦ g x * sineBasis (1 / 2) m x) (1 / 2 : ℝ)]
    norm_num
  have hrhs : (∫ ξ in (0 : ℝ)..1, h ξ ^ 2) =
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2), g x ^ 2 := by
    have h1 : (fun ξ ↦ h ξ ^ 2) = fun ξ ↦ g (ξ - 1 / 2) ^ 2 := by
      ext ξ; simp [g]
    rw [h1, intervalIntegral.integral_comp_sub_right (fun x ↦ g x ^ 2) (1 / 2 : ℝ)]
    norm_num
  rwa [hterm, hrhs]

/-! ### 2. Spectral Galerkin Space $V_N$, Sobolev Norms $\|\cdot\|_\theta$, and Poincaré -/

/-- The $N$-dimensional spectral Galerkin approximation space
$V_N = \mathrm{span}\{e_1, \dots, e_N\}$, canonically identified via the orthonormal basis
$\{e_1, \dots, e_N\}$ with `EuclideanSpace ℝ (Fin N)`. -/
abbrev GalerkinSpace (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- Spatial function realization $u^N(\xi) = \sum_{k=0}^{N-1} u_k e_{k+1}(\xi)$ on $(0, 1)$ of a
Galerkin vector $u \in V_N$. -/
noncomputable def galerkinFun {N : ℕ} (u : GalerkinSpace N) (ξ : ℝ) : ℝ :=
  ∑ k : Fin N, u k * dirichletEigenfun k.1 ξ

theorem galerkinFun_def {N : ℕ} (u : GalerkinSpace N) (ξ : ℝ) :
    galerkinFun u ξ = ∑ k : Fin N, u k * dirichletEigenfun k.1 ξ := by rfl

@[simp]
theorem galerkinFun_zero {N : ℕ} (ξ : ℝ) : galerkinFun (0 : GalerkinSpace N) ξ = 0 := by
  simp [galerkinFun_def]

theorem galerkinFun_add {N : ℕ} (u v : GalerkinSpace N) (ξ : ℝ) :
    galerkinFun (u + v) ξ = galerkinFun u ξ + galerkinFun v ξ := by
  simp only [galerkinFun_def, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem galerkinFun_sub {N : ℕ} (u v : GalerkinSpace N) (ξ : ℝ) :
    galerkinFun (u - v) ξ = galerkinFun u ξ - galerkinFun v ξ := by
  simp only [galerkinFun_def, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem galerkinFun_smul {N : ℕ} (c : ℝ) (u : GalerkinSpace N) (ξ : ℝ) :
    galerkinFun (c • u) ξ = c * galerkinFun u ξ := by
  simp only [galerkinFun_def, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Homogeneous Dirichlet boundary conditions for every $u \in V_N$:
$u(0) = 0$ and $u(1) = 0$. -/
@[simp]
theorem galerkinFun_eval_zero {N : ℕ} (u : GalerkinSpace N) : galerkinFun u 0 = 0 := by
  simp [galerkinFun_def]

@[simp]
theorem galerkinFun_eval_one {N : ℕ} (u : GalerkinSpace N) : galerkinFun u 1 = 0 := by
  simp [galerkinFun_def]

theorem continuous_galerkinFun {N : ℕ} (u : GalerkinSpace N) : Continuous (galerkinFun u) := by
  change Continuous (fun ξ ↦ ∑ k : Fin N, u k * dirichletEigenfun k.1 ξ)
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_dirichletEigenfun k.1)

theorem continuous_uncurry_galerkinFun (N : ℕ) :
    Continuous (fun p : GalerkinSpace N × ℝ ↦ galerkinFun p.1 p.2) := by
  change Continuous (fun p : GalerkinSpace N × ℝ ↦
    ∑ k : Fin N, p.1 k * dirichletEigenfun k.1 p.2)
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp continuous_fst).mul
    ((continuous_dirichletEigenfun k.1).comp continuous_snd)

/-- Parseval identity on $V_N$: the $L^2(0, 1)$ inner product of the spatial functions
`galerkinFun u` and `galerkinFun v` equals the inner product $\langle u, v \rangle$ on $V_N$. -/
theorem integral_galerkinFun_mul {N : ℕ} (u v : GalerkinSpace N) :
    ∫ ξ in (0 : ℝ)..1, galerkinFun u ξ * galerkinFun v ξ = ⟪u, v⟫_ℝ := by
  have hexp : (fun ξ ↦ galerkinFun u ξ * galerkinFun v ξ) =
      fun ξ ↦ ∑ j : Fin N, ∑ k : Fin N,
        (u j * v k) * (dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ) := by
    ext ξ
    simp only [galerkinFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change u j * dirichletEigenfun j.1 ξ * (v k * dirichletEigenfun k.1 ξ) =
      (u j * v k) * (dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ)
    ring
  rw [hexp, (intervalIntegral_finset_sum
    (f := fun j ξ ↦ ∑ k : Fin N,
      (u j * v k) * (dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ))
    fun j _ ↦ (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((continuous_dirichletEigenfun j.1).mul
        (continuous_dirichletEigenfun k.1))).intervalIntegrable 0 1).2]
  have hinner : ⟪u, v⟫_ℝ = ∑ j : Fin N, u j * v j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (u j)
  rw [hinner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(intervalIntegral_finset_sum
    (f := fun k ξ ↦ (u j * v k) * (dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ))
    fun k _ ↦ (continuous_const.mul ((continuous_dirichletEigenfun j.1).mul
      (continuous_dirichletEigenfun k.1))).intervalIntegrable 0 1).2]
  have hsum : ∀ k : Fin N,
      ∫ ξ in (0 : ℝ)..1, (u j * v k) * (dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ) =
        if j = k then u j * v j else 0 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, integral_dirichletEigenfun_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hval : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      simp [hjk, hval]
  simp_rw [hsum]
  simp

/-- $L^2(0, 1)$ norm Parseval identity $\int_0^1 |u^N(\xi)|^2\,\mathrm{d}\xi = \|u\|^2$. -/
theorem integral_galerkinFun_sq {N : ℕ} (u : GalerkinSpace N) :
    ∫ ξ in (0 : ℝ)..1, (galerkinFun u ξ) ^ 2 = ‖u‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using integral_galerkinFun_mul u u

/-- Squared fractional Sobolev interpolation norm
$\|u\|_\theta^2 = \sum_{k=1}^N \lambda_k^\theta u_k^2$ on $V_N$ for $\theta \in \mathbb{R}$. -/
noncomputable def sobolevNormSq (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) : ℝ :=
  ∑ k : Fin N, (dirichletEigenvalue k.1) ^ θ * (u k) ^ 2

theorem sobolevNormSq_def (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    sobolevNormSq θ u = ∑ k : Fin N, (dirichletEigenvalue k.1) ^ θ * (u k) ^ 2 := by rfl

theorem sobolevNormSq_nonneg (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    0 ≤ sobolevNormSq θ u :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (dirichletEigenvalue_nonneg k.1) θ) (sq_nonneg (u k))

@[simp]
theorem sobolevNormSq_zero (θ : ℝ) (N : ℕ) :
    sobolevNormSq θ (0 : GalerkinSpace N) = 0 := by
  simp [sobolevNormSq_def]

@[simp]
theorem sobolevNormSq_zero_exp {N : ℕ} (u : GalerkinSpace N) :
    sobolevNormSq 0 u = ‖u‖ ^ 2 := by
  rw [sobolevNormSq_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Fractional Sobolev interpolation norm
$\|u\|_\theta = (\sum_{k=1}^N \lambda_k^\theta u_k^2)^{1/2}$ in $\dot H^\theta(0, 1)$ on $V_N$. -/
noncomputable def sobolevNorm (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) : ℝ :=
  Real.sqrt (sobolevNormSq θ u)

theorem sobolevNorm_def (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    sobolevNorm θ u = Real.sqrt (sobolevNormSq θ u) := by rfl

theorem sobolevNorm_nonneg (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    0 ≤ sobolevNorm θ u := Real.sqrt_nonneg _

@[simp]
theorem sobolevNorm_sq (θ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    (sobolevNorm θ u) ^ 2 = sobolevNormSq θ u :=
  Real.sq_sqrt (sobolevNormSq_nonneg θ u)

@[simp]
theorem sobolevNorm_zero (θ : ℝ) (N : ℕ) :
    sobolevNorm θ (0 : GalerkinSpace N) = 0 := by
  simp [sobolevNorm_def]

@[simp]
theorem sobolevNorm_zero_exp {N : ℕ} (u : GalerkinSpace N) :
    sobolevNorm 0 u = ‖u‖ := by
  rw [sobolevNorm_def, sobolevNormSq_zero_exp, Real.sqrt_sq (norm_nonneg u)]

/-- The Dirichlet gradient norm $\|\nabla u\| = \|u\|_1 = (\sum_{k=1}^N \lambda_k u_k^2)^{1/2}$ on
$V_N \subset \dot H^1(0, 1)$. -/
noncomputable def gradNorm {N : ℕ} (u : GalerkinSpace N) : ℝ :=
  sobolevNorm 1 u

theorem gradNorm_def {N : ℕ} (u : GalerkinSpace N) :
    gradNorm u = sobolevNorm 1 u := by rfl

theorem gradNorm_sq {N : ℕ} (u : GalerkinSpace N) :
    (gradNorm u) ^ 2 = ∑ k : Fin N, dirichletEigenvalue k.1 * (u k) ^ 2 := by
  rw [gradNorm_def, sobolevNorm_sq, sobolevNormSq_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_one]

/-- **Poincaré inequality** (2.2):
$\|\nabla x\|^2 \ge \lambda_1 \|x\|^2$ for all $x \in V_N \subset \dot H^1(0, 1)$, where
$\lambda_1 = \pi^2$. -/
theorem poincare_ineq {N : ℕ} (x : GalerkinSpace N) :
    lambdaOne * ‖x‖ ^ 2 ≤ (gradNorm x) ^ 2 := by
  rw [gradNorm_sq, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (lambdaOne_le_dirichletEigenvalue k.1) (sq_nonneg (x k))

/-- Monotonicity of the fractional Sobolev interpolation scale on $V_N$: for
$\theta_1 \le \theta_2$,
$\lambda_1^{\theta_2 - \theta_1} \|x\|_{\theta_1}^2 \le \|x\|_{\theta_2}^2$. -/
theorem sobolevNormSq_le_of_le {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {N : ℕ} (x : GalerkinSpace N) :
    lambdaOne ^ (θ₂ - θ₁) * sobolevNormSq θ₁ x ≤ sobolevNormSq θ₂ x := by
  rw [sobolevNormSq_def, sobolevNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (x k))
  have hpos := dirichletEigenvalue_pos k.1
  have h1 : lambdaOne ^ (θ₂ - θ₁) ≤ (dirichletEigenvalue k.1) ^ (θ₂ - θ₁) :=
    Real.rpow_le_rpow lambdaOne_pos.le (lambdaOne_le_dirichletEigenvalue k.1) (sub_nonneg.mpr hθ)
  calc lambdaOne ^ (θ₂ - θ₁) * (dirichletEigenvalue k.1) ^ θ₁
      ≤ (dirichletEigenvalue k.1) ^ (θ₂ - θ₁) * (dirichletEigenvalue k.1) ^ θ₁ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le θ₁)
    _ = (dirichletEigenvalue k.1) ^ θ₂ := by
        rw [← Real.rpow_add hpos, sub_add_cancel]

/-- The $\dot H^1$–$\dot H^{-1}$ dual pairing ${}_1\langle u, v \rangle_{-1}$ restricted to
$u, v \in V_N$, coinciding with $\langle u, v \rangle_{L^2(0, 1)}$. -/
noncomputable def sobolevDualPairing {N : ℕ} (u v : GalerkinSpace N) : ℝ :=
  ⟪u, v⟫_ℝ

theorem sobolevDualPairing_def {N : ℕ} (u v : GalerkinSpace N) :
    sobolevDualPairing u v = ⟪u, v⟫_ℝ := by rfl

@[simp]
theorem sobolevDualPairing_apply {N : ℕ} (u v : GalerkinSpace N) :
    sobolevDualPairing u v = ⟪u, v⟫_ℝ := by rfl

/-- Duality Cauchy–Schwarz inequality
$|{}_1\langle u, v \rangle_{-1}| \le \|\nabla u\| \, \|v\|_{-1}$ between $\dot H^1$ and
$\dot H^{-1}$ on $V_N$. -/
theorem abs_sobolevDualPairing_le {N : ℕ} (u v : GalerkinSpace N) :
    |sobolevDualPairing u v| ≤ gradNorm u * sobolevNorm (-1) v := by
  rw [sobolevDualPairing_apply, PiLp.inner_apply]
  have hreal : (∑ i : Fin N, ⟪u.ofLp i, v.ofLp i⟫_ℝ) = ∑ k : Fin N, v k * u k :=
    Finset.sum_congr rfl fun k _ ↦ rfl
  rw [hreal]
  have hterm : ∀ k : Fin N,
      v k * u k = (Real.sqrt (dirichletEigenvalue k.1) * u k) *
        ((dirichletEigenvalue k.1) ^ (-(1 : ℝ) / 2) * v k) := fun k ↦ by
    have hpos := dirichletEigenvalue_pos k.1
    rw [Real.sqrt_eq_rpow]
    calc v k * u k
        = ((dirichletEigenvalue k.1) ^ (1 / 2 : ℝ) *
            (dirichletEigenvalue k.1) ^ (-(1 : ℝ) / 2)) * (u k * v k) := by
          rw [← Real.rpow_add hpos]; norm_num; ring
      _ = (dirichletEigenvalue k.1 ^ (1 / 2 : ℝ) * u k) *
          (dirichletEigenvalue k.1 ^ (-(1 : ℝ) / 2) * v k) := by ring
  have hsq : (∑ k : Fin N, v k * u k) ^ 2 ≤ (gradNorm u) ^ 2 * (sobolevNorm (-1) v) ^ 2 := by
    simp_rw [hterm]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin N ↦ Real.sqrt (dirichletEigenvalue k.1) * u k)
      (fun k : Fin N ↦ (dirichletEigenvalue k.1) ^ (-(1 : ℝ) / 2) * v k)).trans_eq ?_
    congr 1
    · rw [gradNorm_sq]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (dirichletEigenvalue_nonneg k.1)]
    · rw [sobolevNorm_sq, sobolevNormSq_def]
      refine Finset.sum_congr rfl fun k _ ↦ by
        have hpos := dirichletEigenvalue_pos k.1
        rw [mul_pow, ← Real.rpow_two ((dirichletEigenvalue k.1) ^ (-(1 : ℝ) / 2)),
          ← Real.rpow_mul hpos.le]
        norm_num
  have hnn : 0 ≤ gradNorm u * sobolevNorm (-1) v :=
    mul_nonneg (sobolevNorm_nonneg 1 u) (sobolevNorm_nonneg (-1) v)
  have hsq' : |∑ k : Fin N, v k * u k| ^ 2 ≤ (gradNorm u * sobolevNorm (-1) v) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hsq
  nlinarith [abs_nonneg (∑ k : Fin N, v k * u k)]

/-- Young's inequality for the $\dot H^1$–$\dot H^{-1}$ dual pairing (used in the proof of
Proposition 3.1, line 495): for any $\varepsilon > 0$,
$2 \, {}_1\langle u, v \rangle_{-1} \le
2 \varepsilon \|\nabla u\|^2 + (2 \varepsilon)^{-1} \|v\|_{-1}^2$. -/
theorem two_mul_sobolevDualPairing_le {N : ℕ} (u v : GalerkinSpace N) {ε : ℝ} (hε : 0 < ε) :
    2 * sobolevDualPairing u v ≤
      2 * ε * (gradNorm u) ^ 2 + (1 / (2 * ε)) * (sobolevNorm (-1) v) ^ 2 := by
  have hcs := abs_sobolevDualPairing_le u v
  have hle : sobolevDualPairing u v ≤ gradNorm u * sobolevNorm (-1) v :=
    (le_abs_self _).trans hcs
  have hsq : 0 ≤ (Real.sqrt (2 * ε) * gradNorm u -
      (1 / Real.sqrt (2 * ε)) * sobolevNorm (-1) v) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt (2 * ε) * gradNorm u -
      (1 / Real.sqrt (2 * ε)) * sobolevNorm (-1) v) ^ 2 =
      2 * ε * (gradNorm u) ^ 2 + (1 / (2 * ε)) * (sobolevNorm (-1) v) ^ 2 -
        2 * (gradNorm u * sobolevNorm (-1) v) := by
    have h2ε : 0 < 2 * ε := by positivity
    have hsqrt_ne : Real.sqrt (2 * ε) ≠ 0 := (Real.sqrt_pos.mpr h2ε).ne'
    calc (Real.sqrt (2 * ε) * gradNorm u -
          (1 / Real.sqrt (2 * ε)) * sobolevNorm (-1) v) ^ 2
        = (Real.sqrt (2 * ε)) ^ 2 * (gradNorm u) ^ 2 +
            (1 / (Real.sqrt (2 * ε)) ^ 2) * (sobolevNorm (-1) v) ^ 2 -
            2 * (Real.sqrt (2 * ε) * (1 / Real.sqrt (2 * ε))) *
              (gradNorm u * sobolevNorm (-1) v) := by ring
      _ = 2 * ε * (gradNorm u) ^ 2 + (1 / (2 * ε)) * (sobolevNorm (-1) v) ^ 2 -
            2 * (gradNorm u * sobolevNorm (-1) v) := by
          rw [Real.sq_sqrt h2ε.le, mul_one_div_cancel hsqrt_ne, mul_one]
  linarith

/-! ### 3. Main Assumptions on Drift $f$ and Diffusion $g$, and Nemytskii Operators $F, G$ -/

/-- One-sided Lipschitz / monotonicity condition (2.5):
$(f(\xi) - f(\eta))(\xi - \eta) \le K_1 (\xi - \eta)^2$ for all $\xi, \eta \in \mathbb{R}$. -/
def HasOneSidedLipschitz (f : ℝ → ℝ) (K₁ : ℝ) : Prop :=
  ∀ ξ η : ℝ, (f ξ - f η) * (ξ - η) ≤ K₁ * (ξ - η) ^ 2

theorem hasOneSidedLipschitz_def (f : ℝ → ℝ) (K₁ : ℝ) :
    HasOneSidedLipschitz f K₁ = ∀ ξ η : ℝ, (f ξ - f η) * (ξ - η) ≤ K₁ * (ξ - η) ^ 2 := by rfl

@[simp]
theorem hasOneSidedLipschitz_iff {f : ℝ → ℝ} {K₁ : ℝ} :
    HasOneSidedLipschitz f K₁ ↔ ∀ ξ η : ℝ, (f ξ - f η) * (ξ - η) ≤ K₁ * (ξ - η) ^ 2 := by rfl

/-- Coercivity / dissipativity condition (2.6):
$f(\xi)\xi \le K_2 |\xi|^2 + K_3$ for all $\xi \in \mathbb{R}$. -/
def HasDriftCoercivity (f : ℝ → ℝ) (K₂ K₃ : ℝ) : Prop :=
  ∀ ξ : ℝ, f ξ * ξ ≤ K₂ * |ξ| ^ 2 + K₃

theorem hasDriftCoercivity_def (f : ℝ → ℝ) (K₂ K₃ : ℝ) :
    HasDriftCoercivity f K₂ K₃ = ∀ ξ : ℝ, f ξ * ξ ≤ K₂ * |ξ| ^ 2 + K₃ := by rfl

@[simp]
theorem hasDriftCoercivity_iff {f : ℝ → ℝ} {K₂ K₃ : ℝ} :
    HasDriftCoercivity f K₂ K₃ ↔ ∀ ξ : ℝ, f ξ * ξ ≤ K₂ * |ξ| ^ 2 + K₃ := by rfl

/-- Polynomial growth condition (2.7):
$|f(\xi)| \le K_4 |\xi|^q + K_5$ for all $\xi \in \mathbb{R}$. -/
def HasPolynomialGrowth (f : ℝ → ℝ) (K₄ K₅ q : ℝ) : Prop :=
  1 ≤ q ∧ ∀ ξ : ℝ, |f ξ| ≤ K₄ * |ξ| ^ q + K₅

theorem hasPolynomialGrowth_def (f : ℝ → ℝ) (K₄ K₅ q : ℝ) :
    HasPolynomialGrowth f K₄ K₅ q = (1 ≤ q ∧ ∀ ξ : ℝ, |f ξ| ≤ K₄ * |ξ| ^ q + K₅) := by rfl

@[simp]
theorem hasPolynomialGrowth_iff {f : ℝ → ℝ} {K₄ K₅ q : ℝ} :
    HasPolynomialGrowth f K₄ K₅ q ↔ 1 ≤ q ∧ ∀ ξ : ℝ, |f ξ| ≤ K₄ * |ξ| ^ q + K₅ := by rfl

/-- **Assumption 2.1**: the drift function $f : \mathbb{R} \to \mathbb{R}$ is
continuous (a regularity condition omitted from `24.12.2.tex:232-241` yet required for
Lemma 2.1) and satisfies the one-sided Lipschitz condition (2.5), the coercivity
condition (2.6), and the polynomial growth condition (2.7) with
scalars $K_1, K_2, K_3, K_4, K_5 \in \mathbb{R}$ and exponent $q \ge 1$. -/
structure DriftAssumption (f : ℝ → ℝ) (K₁ K₂ K₃ K₄ K₅ q : ℝ) : Prop where
  continuous_f : Continuous f
  oneSidedLipschitz : HasOneSidedLipschitz f K₁
  coercive : HasDriftCoercivity f K₂ K₃
  polyGrowth : HasPolynomialGrowth f K₄ K₅ q

/-- Pointwise Nemytskii drift operator $F(x)(\xi) := f(x(\xi))$ (2.8). -/
def nemytskiiDrift (f : ℝ → ℝ) (x : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  f (x ξ)

theorem nemytskiiDrift_def (f : ℝ → ℝ) (x : ℝ → ℝ) (ξ : ℝ) :
    nemytskiiDrift f x ξ = f (x ξ) := by rfl

@[simp]
theorem nemytskiiDrift_apply (f : ℝ → ℝ) (x : ℝ → ℝ) (ξ : ℝ) :
    nemytskiiDrift f x ξ = f (x ξ) := by rfl

/-- Generalized orthogonal projection of the Nemytskii drift $\mathcal{P}_N F : V_N \to V_N$,
defined via $\langle \mathcal{P}_N F(x), v_N \rangle = {}_1\langle v_N, F(x) \rangle_{-1} =
\int_0^1 v_N(\xi) f(x(\xi))\,\mathrm{d}\xi$. -/
noncomputable def projNemytskiiDrift (f : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    GalerkinSpace N :=
  WithLp.toLp 2 fun k : Fin N ↦
    ∫ ξ in (0 : ℝ)..1, f (galerkinFun x ξ) * dirichletEigenfun k.1 ξ

theorem projNemytskiiDrift_def (f : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    projNemytskiiDrift f x = WithLp.toLp 2 fun k : Fin N ↦
      ∫ ξ in (0 : ℝ)..1, f (galerkinFun x ξ) * dirichletEigenfun k.1 ξ := by rfl

@[simp]
theorem projNemytskiiDrift_apply (f : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) (k : Fin N) :
    projNemytskiiDrift f x k =
      ∫ ξ in (0 : ℝ)..1, f (galerkinFun x ξ) * dirichletEigenfun k.1 ξ := by rfl

/-- Duality pairing characterization of $\mathcal{P}_N F$: for every $x, v \in V_N$ and continuous
$f : \mathbb{R} \to \mathbb{R}$,
$\langle v, \mathcal{P}_N F(x) \rangle = {}_1\langle v, F(x) \rangle_{-1} =
\int_0^1 v(\xi) f(x(\xi))\,\mathrm{d}\xi$. -/
theorem inner_projNemytskiiDrift {f : ℝ → ℝ} (hf : Continuous f) {N : ℕ}
    (v x : GalerkinSpace N) :
    ⟪v, projNemytskiiDrift f x⟫_ℝ =
      ∫ ξ in (0 : ℝ)..1, galerkinFun v ξ * f (galerkinFun x ξ) := by
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin N,
      ⟪v.ofLp k, (projNemytskiiDrift f x).ofLp k⟫_ℝ =
        ∫ ξ in (0 : ℝ)..1, (v k * dirichletEigenfun k.1 ξ) * f (galerkinFun x ξ) := fun k ↦ by
    change projNemytskiiDrift f x k * v k = _
    rw [projNemytskiiDrift_apply, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ξ _ ↦ by ring
  simp_rw [hterm]
  rw [← (intervalIntegral_finset_sum
    (f := fun k ξ ↦ (v k * dirichletEigenfun k.1 ξ) * f (galerkinFun x ξ))
    fun k _ ↦ ((continuous_const.mul (continuous_dirichletEigenfun k.1)).mul
      (hf.comp (continuous_galerkinFun x))).intervalIntegrable 0 1).2]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [← Finset.sum_mul, ← galerkinFun_def]

/-- **Nemytskii operator monotonicity** (2.9): under the one-sided Lipschitz
condition (2.5),
${}_1\langle x - y, F(x) - F(y) \rangle_{-1} \le K_1 \|x - y\|^2$ for all $x, y \in V_N$. -/
theorem sobolevDualPairing_sub_projNemytskiiDrift_le {f : ℝ → ℝ} (hf : Continuous f)
    {K₁ : ℝ} (hmon : HasOneSidedLipschitz f K₁) {N : ℕ} (x y : GalerkinSpace N) :
    sobolevDualPairing (x - y) (projNemytskiiDrift f x - projNemytskiiDrift f y) ≤
      K₁ * ‖x - y‖ ^ 2 := by
  have hint_x : IntervalIntegrable
      (fun ξ ↦ galerkinFun (x - y) ξ * f (galerkinFun x ξ)) volume 0 1 :=
    ((continuous_galerkinFun (x - y)).mul
      (hf.comp (continuous_galerkinFun x))).intervalIntegrable 0 1
  have hint_y : IntervalIntegrable
      (fun ξ ↦ galerkinFun (x - y) ξ * f (galerkinFun y ξ)) volume 0 1 :=
    ((continuous_galerkinFun (x - y)).mul
      (hf.comp (continuous_galerkinFun y))).intervalIntegrable 0 1
  have hint_sq : IntervalIntegrable
      (fun ξ ↦ K₁ * (galerkinFun (x - y) ξ) ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_galerkinFun (x - y)).pow 2)).intervalIntegrable 0 1
  rw [sobolevDualPairing_apply, inner_sub_right, inner_projNemytskiiDrift hf,
    inner_projNemytskiiDrift hf, ← intervalIntegral.integral_sub hint_x hint_y,
    ← integral_galerkinFun_sq (x - y), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (hint_x.sub hint_y) hint_sq fun ξ _ ↦ ?_
  change galerkinFun (x - y) ξ * f (galerkinFun x ξ) -
      galerkinFun (x - y) ξ * f (galerkinFun y ξ) ≤ K₁ * (galerkinFun (x - y) ξ) ^ 2
  rw [← mul_sub, galerkinFun_sub, mul_comm (galerkinFun x ξ - galerkinFun y ξ)]
  exact hmon (galerkinFun x ξ) (galerkinFun y ξ)

/-- **Nemytskii operator coercivity** (2.10): under the coercivity condition (2.6),
${}_1\langle x, F(x) \rangle_{-1} \le K_2 \|x\|^2 + K_3$ for all $x \in V_N$. -/
theorem sobolevDualPairing_projNemytskiiDrift_le {f : ℝ → ℝ} (hf : Continuous f)
    {K₂ K₃ : ℝ} (hcoe : HasDriftCoercivity f K₂ K₃) {N : ℕ} (x : GalerkinSpace N) :
    sobolevDualPairing x (projNemytskiiDrift f x) ≤ K₂ * ‖x‖ ^ 2 + K₃ := by
  have hint_lhs : IntervalIntegrable
      (fun ξ ↦ galerkinFun x ξ * f (galerkinFun x ξ)) volume 0 1 :=
    ((continuous_galerkinFun x).mul (hf.comp (continuous_galerkinFun x))).intervalIntegrable 0 1
  have hint_sq : IntervalIntegrable
      (fun ξ ↦ K₂ * (galerkinFun x ξ) ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_galerkinFun x).pow 2)).intervalIntegrable 0 1
  rw [sobolevDualPairing_apply, inner_projNemytskiiDrift hf, ← integral_galerkinFun_sq x]
  have hrhs : K₂ * (∫ ξ in (0 : ℝ)..1, (galerkinFun x ξ) ^ 2) + K₃ =
      ∫ ξ in (0 : ℝ)..1, (K₂ * (galerkinFun x ξ) ^ 2 + K₃) := by
    rw [intervalIntegral.integral_add hint_sq intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  rw [hrhs]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs
    (hint_sq.add intervalIntegrable_const) fun ξ _ ↦ ?_
  rw [mul_comm, ← sq_abs (galerkinFun x ξ)]
  exact hcoe (galerkinFun x ξ)

/-- Continuity of the Galerkin-projected Nemytskii drift $\mathcal{P}_N F : V_N \to V_N$. -/
theorem continuous_projNemytskiiDrift {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    Continuous (projNemytskiiDrift f (N := N)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  change Continuous (fun x : GalerkinSpace N ↦
    ∫ ξ in (0 : ℝ)..1, f (galerkinFun x ξ) * dirichletEigenfun k.1 ξ)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by
      have h1 : Continuous (fun p : GalerkinSpace N × ℝ ↦ f (galerkinFun p.1 p.2)) :=
        hf.comp (continuous_uncurry_galerkinFun N)
      have h2 : Continuous (fun p : GalerkinSpace N × ℝ ↦ dirichletEigenfun k.1 p.2) :=
        (continuous_dirichletEigenfun k.1).comp continuous_snd
      exact h1.mul h2) 0 1

/-- Bounded diffusion condition $|g(\xi)| \le K_6$ for all $\xi \in \mathbb{R}$. -/
def HasBoundedDiffusion (g : ℝ → ℝ) (K₆ : ℝ) : Prop :=
  0 ≤ K₆ ∧ ∀ ξ : ℝ, |g ξ| ≤ K₆

theorem hasBoundedDiffusion_def (g : ℝ → ℝ) (K₆ : ℝ) :
    HasBoundedDiffusion g K₆ = (0 ≤ K₆ ∧ ∀ ξ : ℝ, |g ξ| ≤ K₆) := by rfl

@[simp]
theorem hasBoundedDiffusion_iff {g : ℝ → ℝ} {K₆ : ℝ} :
    HasBoundedDiffusion g K₆ ↔ 0 ≤ K₆ ∧ ∀ ξ : ℝ, |g ξ| ≤ K₆ := by rfl

/-- Nonzero and bounded diffusion condition (2.11):
$0 \neq |g(\xi)| \le K_6$ for all $\xi \in \mathbb{R}$. -/
def HasNonzeroBoundedDiffusion (g : ℝ → ℝ) (K₆ : ℝ) : Prop :=
  0 ≤ K₆ ∧ ∀ ξ : ℝ, g ξ ≠ 0 ∧ |g ξ| ≤ K₆

theorem hasNonzeroBoundedDiffusion_def (g : ℝ → ℝ) (K₆ : ℝ) :
    HasNonzeroBoundedDiffusion g K₆ = (0 ≤ K₆ ∧ ∀ ξ : ℝ, g ξ ≠ 0 ∧ |g ξ| ≤ K₆) := by rfl

@[simp]
theorem hasNonzeroBoundedDiffusion_iff {g : ℝ → ℝ} {K₆ : ℝ} :
    HasNonzeroBoundedDiffusion g K₆ ↔ 0 ≤ K₆ ∧ ∀ ξ : ℝ, g ξ ≠ 0 ∧ |g ξ| ≤ K₆ := by rfl

theorem HasNonzeroBoundedDiffusion.hasBoundedDiffusion {g : ℝ → ℝ} {K₆ : ℝ}
    (h : HasNonzeroBoundedDiffusion g K₆) : HasBoundedDiffusion g K₆ :=
  ⟨h.1, fun ξ ↦ (h.2 ξ).2⟩

/-- **Assumption 2.2**: $g : \mathbb{R} \to \mathbb{R}$ is continuous, pointwise
invertible (nonvanishing), and bounded by a nonnegative constant $K_6$, i.e.,
$0 \neq |g(\xi)| \le K_6$ for all $\xi \in \mathbb{R}$ (eq. (2.11)). -/
structure DiffusionAssumption (g : ℝ → ℝ) (K₆ : ℝ) : Prop where
  continuous_g : Continuous g
  nonzeroBounded : HasNonzeroBoundedDiffusion g K₆

theorem DiffusionAssumption.hasBoundedDiffusion {g : ℝ → ℝ} {K₆ : ℝ}
    (hg : DiffusionAssumption g K₆) : HasBoundedDiffusion g K₆ :=
  hg.nonzeroBounded.hasBoundedDiffusion

/-- Pointwise Nemytskii diffusion multiplication operator $G(x) h(\xi) := g(x(\xi)) h(\xi)$
(2.12). -/
def nemytskiiDiffusion (g : ℝ → ℝ) (x : ℝ → ℝ) (h : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  g (x ξ) * h ξ

theorem nemytskiiDiffusion_def (g : ℝ → ℝ) (x : ℝ → ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    nemytskiiDiffusion g x h ξ = g (x ξ) * h ξ := by rfl

@[simp]
theorem nemytskiiDiffusion_apply (g : ℝ → ℝ) (x : ℝ → ℝ) (h : ℝ → ℝ) (ξ : ℝ) :
    nemytskiiDiffusion g x h ξ = g (x ξ) * h ξ := by rfl

/-- Galerkin diffusion covariance matrix $[\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top \in
\mathrm{Matrix}\,(\mathrm{Fin}\,N)\,(\mathrm{Fin}\,N)\,\mathbb{R}$ on $V_N$, with $(j, k)$-entry
$\int_0^1 (g(x(\xi)))^2 e_j(\xi) e_k(\xi)\,\mathrm{d}\xi$. -/
noncomputable def galerkinDiffusionCov (g : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k : Fin N ↦
    ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
      dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ

theorem galerkinDiffusionCov_def (g : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    galerkinDiffusionCov g x = Matrix.of fun j k : Fin N ↦
      ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
        dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ := by rfl

@[simp]
theorem galerkinDiffusionCov_apply (g : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) (j k : Fin N) :
    galerkinDiffusionCov g x j k =
      ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
        dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ := by rfl

theorem isSymm_galerkinDiffusionCov (g : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    (galerkinDiffusionCov g x).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, galerkinDiffusionCov_apply]
  refine intervalIntegral.integral_congr fun ξ _ ↦ by ring

theorem isHermitian_galerkinDiffusionCov (g : ℝ → ℝ) {N : ℕ} (x : GalerkinSpace N) :
    (galerkinDiffusionCov g x).IsHermitian := by
  simpa using isSymm_galerkinDiffusionCov g x

/-- Quadratic form identity for $[\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ (Proposition 3.2,
lines 573–579): for any $x, v \in V_N$,
$v \cdot ([\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top v) =
\int_0^1 |g(x(\xi))|^2 |v(\xi)|^2\,\mathrm{d}\xi$, and this equals the infinite mode sum
$\sum_{m=0}^\infty \langle v, G(x) e_m \rangle_{L^2(0, 1)}^2$. -/
theorem dotProduct_galerkinDiffusionCov_mulVec {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ}
    (x : GalerkinSpace N) (v : Fin N → ℝ) :
    star v ⬝ᵥ (galerkinDiffusionCov g x *ᵥ v) =
      ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 * (galerkinFun (WithLp.toLp 2 v) ξ) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, galerkinDiffusionCov_apply, Finset.mul_sum]
  have hcont_g : Continuous (fun ξ ↦ (g (galerkinFun x ξ)) ^ 2) :=
    (hg.comp (continuous_galerkinFun x)).pow 2
  have hterm : ∀ j k : Fin N,
      v j * ((∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
        dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ) * v k) =
      ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
        ((v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ)) := fun j k ↦ by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ by ring
  simp_rw [hterm]
  have hinner_sum : ∀ j : Fin N,
      (∑ k : Fin N, ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
        ((v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ))) =
      ∫ ξ in (0 : ℝ)..1, ∑ k : Fin N, (g (galerkinFun x ξ)) ^ 2 *
        ((v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ)) := fun j ↦
    (intervalIntegral_finset_sum
      (f := fun k ξ ↦ (g (galerkinFun x ξ)) ^ 2 *
        ((v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ)))
      fun k _ ↦ (hcont_g.mul ((continuous_const.mul (continuous_dirichletEigenfun j.1)).mul
        (continuous_const.mul (continuous_dirichletEigenfun k.1)))).intervalIntegrable 0 1).2.symm
  simp_rw [hinner_sum]
  rw [← (intervalIntegral_finset_sum
    (f := fun j ξ ↦ ∑ k : Fin N, (g (galerkinFun x ξ)) ^ 2 *
      ((v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ)))
    fun j _ ↦ (continuous_finsetSum _ fun k _ ↦ hcont_g.mul
      ((continuous_const.mul (continuous_dirichletEigenfun j.1)).mul
        (continuous_const.mul (continuous_dirichletEigenfun k.1)))).intervalIntegrable 0 1).2]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hsq : (galerkinFun (WithLp.toLp 2 v) ξ) ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N,
        (v j * dirichletEigenfun j.1 ξ) * (v k * dirichletEigenfun k.1 ξ) := by
    rw [galerkinFun_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]

/-- Infinite-series Parseval identity from lines 439–440 and 575–579:
$\sum_{m=0}^\infty (\int_0^1 v(\xi) g(x(\xi)) e_m(\xi)\,\mathrm{d}\xi)^2 =
\int_0^1 |g(x(\xi))|^2 |v(\xi)|^2\,\mathrm{d}\xi =
\langle [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top v, v \rangle$. -/
theorem hasSum_sq_inner_nemytskiiDiffusion {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ}
    (x v : GalerkinSpace N) :
    HasSum (fun m : ℕ ↦
        (∫ ξ in (0 : ℝ)..1,
          galerkinFun v ξ * nemytskiiDiffusion g (galerkinFun x) (dirichletEigenfun m) ξ) ^ 2)
      (star (WithLp.ofLp v) ⬝ᵥ (galerkinDiffusionCov g x *ᵥ WithLp.ofLp v)) := by
  rw [dotProduct_galerkinDiffusionCov_mulVec hg x (WithLp.ofLp v), WithLp.toLp_ofLp]
  have h1 := hasSum_sq_integral_mul_dirichletEigenfun
    (h := fun ξ ↦ g (galerkinFun x ξ) * galerkinFun v ξ)
    ((hg.comp (continuous_galerkinFun x)).mul (continuous_galerkinFun v))
  have hcongr_term : (fun m : ℕ ↦
      (∫ ξ in (0 : ℝ)..1,
        galerkinFun v ξ * nemytskiiDiffusion g (galerkinFun x) (dirichletEigenfun m) ξ) ^ 2) =
      fun m : ℕ ↦
        (∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ) * galerkinFun v ξ) *
          dirichletEigenfun m ξ) ^ 2 := by
    ext m; congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ by simp [nemytskiiDiffusion_apply]; ring
  have hcongr_rhs : (∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ) * galerkinFun v ξ) ^ 2) =
      ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 * (galerkinFun v ξ) ^ 2 :=
    intervalIntegral.integral_congr fun ξ _ ↦ by ring
  rwa [← hcongr_term, hcongr_rhs] at h1

theorem posSemidef_galerkinDiffusionCov {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ}
    (x : GalerkinSpace N) : (galerkinDiffusionCov g x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_galerkinDiffusionCov g x)
    fun v ↦ ?_
  rw [dotProduct_galerkinDiffusionCov_mulVec hg x v]
  exact intervalIntegral.integral_nonneg zero_le_one fun ξ _ ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Diagonal mode bound $\|G(x) e_n\|_{L^2(0, 1)}^2 \le K_6^2$ under condition (2.11)
(used in Lemma 3.1 lines 440–444). -/
theorem galerkinDiffusionCov_diag_le {g : ℝ → ℝ} (hg : Continuous g) {K₆ : ℝ}
    (hbou : HasBoundedDiffusion g K₆) {N : ℕ} (x : GalerkinSpace N) (n : Fin N) :
    galerkinDiffusionCov g x n n ≤ K₆ ^ 2 := by
  have hint_lhs : IntervalIntegrable
      (fun ξ ↦ (g (galerkinFun x ξ)) ^ 2 *
        dirichletEigenfun n.1 ξ * dirichletEigenfun n.1 ξ) volume 0 1 :=
    ((((hg.comp (continuous_galerkinFun x)).pow 2).mul
      (continuous_dirichletEigenfun n.1)).mul (continuous_dirichletEigenfun n.1)).intervalIntegrable
      0 1
  have hint_rhs : IntervalIntegrable
      (fun ξ ↦ K₆ ^ 2 * (dirichletEigenfun n.1 ξ) ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_dirichletEigenfun n.1).pow 2)).intervalIntegrable 0 1
  rw [galerkinDiffusionCov_apply]
  have hnorm : K₆ ^ 2 = ∫ ξ in (0 : ℝ)..1, K₆ ^ 2 * (dirichletEigenfun n.1 ξ) ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_dirichletEigenfun_mul n.1 n.1
    simp only [↓reduceIte, ← sq] at h1
    rw [h1, mul_one]
  rw [hnorm]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun ξ _ ↦ ?_
  rw [mul_assoc, ← sq (dirichletEigenfun n.1 ξ)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have habs := hbou.2 (galerkinFun x ξ)
  have hsq : |g (galerkinFun x ξ)| ^ 2 ≤ K₆ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs] at hsq

/-- Positive definiteness of $[\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ under Assumption 2.2
(proved in Proposition 3.2, lines 572–581). -/
theorem posDef_galerkinDiffusionCov {g : ℝ → ℝ} {K₆ : ℝ} (hg : DiffusionAssumption g K₆)
    {N : ℕ} (x : GalerkinSpace N) : (galerkinDiffusionCov g x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_galerkinDiffusionCov g x)
    fun v hv ↦ ?_
  rw [dotProduct_galerkinDiffusionCov_mulVec hg.continuous_g x v]
  let φ : ℝ → ℝ := fun ξ ↦ (g (galerkinFun x ξ)) ^ 2
  have hφ_cont : Continuous φ := (hg.continuous_g.comp (continuous_galerkinFun x)).pow 2
  have hφ_pos : ∀ ξ : ℝ, 0 < φ ξ := fun ξ ↦ sq_pos_of_ne_zero (hg.nonzeroBounded.2 _).1
  obtain ⟨ξ₀, -, hξ₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hφ_cont.continuousOn
  have hδ_pos : 0 < φ ξ₀ := hφ_pos ξ₀
  have hle : ∫ ξ in (0 : ℝ)..1, φ ξ₀ * (galerkinFun (WithLp.toLp 2 v) ξ) ^ 2 ≤
      ∫ ξ in (0 : ℝ)..1, φ ξ * (galerkinFun (WithLp.toLp 2 v) ξ) ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul ((continuous_galerkinFun _).pow 2)).intervalIntegrable 0 1)
      ((hφ_cont.mul ((continuous_galerkinFun _).pow 2)).intervalIntegrable 0 1)
      fun ξ hξ ↦ mul_le_mul_of_nonneg_right (hξ₀_min hξ) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul, integral_galerkinFun_sq] at hle
  have hv_ne : (WithLp.toLp 2 v : GalerkinSpace N) ≠ 0 :=
    fun h ↦ hv (congrArg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖(WithLp.toLp 2 v : GalerkinSpace N)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  exact lt_of_lt_of_le (mul_pos hδ_pos hnorm_pos) hle

theorem continuous_galerkinDiffusionCov {g : ℝ → ℝ} (hg : Continuous g) (N : ℕ) :
    Continuous (galerkinDiffusionCov g (N := N)) := by
  refine continuous_matrix fun j k ↦ ?_
  change Continuous (fun x : GalerkinSpace N ↦
    ∫ ξ in (0 : ℝ)..1, (g (galerkinFun x ξ)) ^ 2 *
      dirichletEigenfun j.1 ξ * dirichletEigenfun k.1 ξ)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by
      have h1 : Continuous (fun p : GalerkinSpace N × ℝ ↦ (g (galerkinFun p.1 p.2)) ^ 2) :=
        (hg.comp (continuous_uncurry_galerkinFun N)).pow 2
      have h2 : Continuous (fun p : GalerkinSpace N × ℝ ↦ dirichletEigenfun j.1 p.2) :=
        (continuous_dirichletEigenfun j.1).comp continuous_snd
      have h3 : Continuous (fun p : GalerkinSpace N × ℝ ↦ dirichletEigenfun k.1 p.2) :=
        (continuous_dirichletEigenfun k.1).comp continuous_snd
      exact (h1.mul h2).mul h3) 0 1

/-! ### 4. DIEG Discrete Operators: $\Delta_N$, $S_{N,\tau}$, and $\hat F$ -/

/-- Spectral Galerkin approximate Laplacian $\Delta_N : V_N \to V_N$, satisfying
$\langle \Delta_N u^N, v_N \rangle = -\langle \nabla u^N, \nabla v_N \rangle$ (Section 2.2,
line 291). -/
noncomputable def galerkinLaplacian {N : ℕ} (u : GalerkinSpace N) : GalerkinSpace N :=
  WithLp.toLp 2 fun k : Fin N ↦ -dirichletEigenvalue k.1 * u k

theorem galerkinLaplacian_def {N : ℕ} (u : GalerkinSpace N) :
    galerkinLaplacian u = WithLp.toLp 2 fun k : Fin N ↦ -dirichletEigenvalue k.1 * u k := by rfl

@[simp]
theorem galerkinLaplacian_apply {N : ℕ} (u : GalerkinSpace N) (k : Fin N) :
    galerkinLaplacian u k = -dirichletEigenvalue k.1 * u k := by rfl

@[simp]
theorem galerkinLaplacian_zero (N : ℕ) :
    galerkinLaplacian (0 : GalerkinSpace N) = 0 := by
  ext k; simp

theorem galerkinLaplacian_add {N : ℕ} (u v : GalerkinSpace N) :
    galerkinLaplacian (u + v) = galerkinLaplacian u + galerkinLaplacian v := by
  ext k; simp [mul_add]

theorem galerkinLaplacian_sub {N : ℕ} (u v : GalerkinSpace N) :
    galerkinLaplacian (u - v) = galerkinLaplacian u - galerkinLaplacian v := by
  ext k; simp [mul_sub]

theorem galerkinLaplacian_smul {N : ℕ} (c : ℝ) (u : GalerkinSpace N) :
    galerkinLaplacian (c • u) = c • galerkinLaplacian u := by
  ext k; simp; ring

theorem continuous_galerkinLaplacian (N : ℕ) :
    Continuous (galerkinLaplacian (N := N)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k)

/-- Integration-by-parts identity $\langle \Delta_N u, u \rangle = -\|\nabla u\|^2$ on $V_N$. -/
theorem inner_galerkinLaplacian_self {N : ℕ} (u : GalerkinSpace N) :
    ⟪galerkinLaplacian u, u⟫_ℝ = -(gradNorm u) ^ 2 := by
  rw [PiLp.inner_apply, gradNorm_sq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change u k * galerkinLaplacian u k = -(dirichletEigenvalue k.1 * u k ^ 2)
  rw [galerkinLaplacian_apply]
  ring

theorem inner_self_galerkinLaplacian {N : ℕ} (u : GalerkinSpace N) :
    ⟪u, galerkinLaplacian u⟫_ℝ = -(gradNorm u) ^ 2 := by
  rw [real_inner_comm, inner_galerkinLaplacian_self]

/-- Discrete one-step semigroup approximation $S_{N,\tau} := (\mathrm{Id} - \tau \Delta_N)^{-1} :
V_N \to V_N$, acting diagonally on the $k$-th mode by $(1 + \tau \lambda_k)^{-1}$ (Section 2.2,
line 312). -/
noncomputable def diegSemigroup (τ : ℝ) {N : ℕ} (u : GalerkinSpace N) : GalerkinSpace N :=
  WithLp.toLp 2 fun k : Fin N ↦ (1 + τ * dirichletEigenvalue k.1)⁻¹ * u k

theorem diegSemigroup_def (τ : ℝ) {N : ℕ} (u : GalerkinSpace N) :
    diegSemigroup τ u =
      WithLp.toLp 2 fun k : Fin N ↦ (1 + τ * dirichletEigenvalue k.1)⁻¹ * u k := by rfl

@[simp]
theorem diegSemigroup_apply (τ : ℝ) {N : ℕ} (u : GalerkinSpace N) (k : Fin N) :
    diegSemigroup τ u k = (1 + τ * dirichletEigenvalue k.1)⁻¹ * u k := by rfl

@[simp]
theorem diegSemigroup_zero (τ : ℝ) (N : ℕ) :
    diegSemigroup τ (0 : GalerkinSpace N) = 0 := by
  ext k; simp

theorem diegSemigroup_add (τ : ℝ) {N : ℕ} (u v : GalerkinSpace N) :
    diegSemigroup τ (u + v) = diegSemigroup τ u + diegSemigroup τ v := by
  ext k; simp [mul_add]

theorem diegSemigroup_sub (τ : ℝ) {N : ℕ} (u v : GalerkinSpace N) :
    diegSemigroup τ (u - v) = diegSemigroup τ u - diegSemigroup τ v := by
  ext k; simp [mul_sub]

theorem diegSemigroup_smul (τ : ℝ) {N : ℕ} (c : ℝ) (u : GalerkinSpace N) :
    diegSemigroup τ (c • u) = c • diegSemigroup τ u := by
  ext k; simp; ring

theorem one_add_mul_dirichletEigenvalue_pos {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) :
    0 < 1 + τ * dirichletEigenvalue k := by
  have := mul_nonneg hτ (dirichletEigenvalue_nonneg k)
  linarith

/-- Inverse relation $(\mathrm{Id} - \tau \Delta_N)(S_{N,\tau} u) = u$ for $\tau \ge 0$. -/
theorem sub_smul_galerkinLaplacian_diegSemigroup {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (u : GalerkinSpace N) :
    diegSemigroup τ u - τ • galerkinLaplacian (diegSemigroup τ u) = u := by
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diegSemigroup_apply,
    galerkinLaplacian_apply]
  have hne : 1 + τ * dirichletEigenvalue k.1 ≠ 0 :=
    (one_add_mul_dirichletEigenvalue_pos hτ k.1).ne'
  calc (1 + τ * dirichletEigenvalue k.1)⁻¹ * u k -
        τ * (-dirichletEigenvalue k.1 * ((1 + τ * dirichletEigenvalue k.1)⁻¹ * u k))
      = (1 + τ * dirichletEigenvalue k.1) * ((1 + τ * dirichletEigenvalue k.1)⁻¹ * u k) := by ring
    _ = u k := mul_inv_cancel_left₀ hne (u k)

/-- Inverse relation $S_{N,\tau}((\mathrm{Id} - \tau \Delta_N) u) = u$ for $\tau \ge 0$. -/
theorem diegSemigroup_sub_smul_galerkinLaplacian {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ}
    (u : GalerkinSpace N) :
    diegSemigroup τ (u - τ • galerkinLaplacian u) = u := by
  ext k
  simp only [diegSemigroup_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    galerkinLaplacian_apply]
  have hne : 1 + τ * dirichletEigenvalue k.1 ≠ 0 :=
    (one_add_mul_dirichletEigenvalue_pos hτ k.1).ne'
  calc (1 + τ * dirichletEigenvalue k.1)⁻¹ * (u k - τ * (-dirichletEigenvalue k.1 * u k))
      = (1 + τ * dirichletEigenvalue k.1)⁻¹ * ((1 + τ * dirichletEigenvalue k.1) * u k) := by ring
    _ = u k := inv_mul_cancel_left₀ hne (u k)

/-- Explicit formula for the $m$-fold iterate $S_{N,\tau}^m u$ on each mode:
$(S_{N,\tau}^m u)_k = ((1 + \tau \lambda_k)^{-1})^m u_k$. -/
@[simp]
theorem iterate_diegSemigroup_apply (τ : ℝ) (m : ℕ) {N : ℕ} (u : GalerkinSpace N) (k : Fin N) :
    ((diegSemigroup τ)^[m] u) k = ((1 + τ * dirichletEigenvalue k.1)⁻¹) ^ m * u k := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', diegSemigroup_apply, ih, pow_succ', mul_assoc]

theorem iterate_diegSemigroup_zero (τ : ℝ) (m : ℕ) (N : ℕ) :
    (diegSemigroup τ)^[m] (0 : GalerkinSpace N) = 0 := by
  ext k; simp

theorem iterate_diegSemigroup_add (τ : ℝ) (m : ℕ) {N : ℕ} (u v : GalerkinSpace N) :
    (diegSemigroup τ)^[m] (u + v) = (diegSemigroup τ)^[m] u + (diegSemigroup τ)^[m] v := by
  ext k; simp [mul_add]

theorem iterate_diegSemigroup_smul (τ : ℝ) (m : ℕ) {N : ℕ} (c : ℝ) (u : GalerkinSpace N) :
    (diegSemigroup τ)^[m] (c • u) = c • (diegSemigroup τ)^[m] u := by
  ext k; simp; ring

/-- The implicit DIEG drift operator $\hat F : V_N \to V_N$ defined in (2.16):
$\hat F(x) = (\mathrm{Id} - \tau \Delta_N) x - \tau \mathcal{P}_N F(x)$. -/
noncomputable def implicitDriftOp (f : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x : GalerkinSpace N) :
    GalerkinSpace N :=
  x - τ • galerkinLaplacian x - τ • projNemytskiiDrift f x

theorem implicitDriftOp_def (f : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x : GalerkinSpace N) :
    implicitDriftOp f τ x = x - τ • galerkinLaplacian x - τ • projNemytskiiDrift f x := by rfl

@[simp]
theorem implicitDriftOp_apply (f : ℝ → ℝ) (τ : ℝ) {N : ℕ} (x : GalerkinSpace N) (k : Fin N) :
    implicitDriftOp f τ x k =
      (1 + τ * dirichletEigenvalue k.1) * x k - τ * projNemytskiiDrift f x k := by
  simp only [implicitDriftOp_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    galerkinLaplacian_apply]
  ring

theorem continuous_implicitDriftOp {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) (N : ℕ) :
    Continuous (implicitDriftOp f τ (N := N)) := by
  change Continuous (fun x : GalerkinSpace N ↦
    x - τ • galerkinLaplacian x - τ • projNemytskiiDrift f x)
  exact (continuous_id.sub ((continuous_galerkinLaplacian N).const_smul τ)).sub
    ((continuous_projNemytskiiDrift hf N).const_smul τ)

end Papers.arxiv_2408_02935
