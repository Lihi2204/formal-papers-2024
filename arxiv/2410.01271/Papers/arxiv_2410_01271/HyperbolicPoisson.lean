module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01271.HyperbolicGreen
public import Papers.arxiv_2410_01271.MobiusTransformations
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2410_01271.MobiusCovariance
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Hyperbolic Poisson–Szegő Kernel, Green Integral, and Dirichlet Representation

This module formalizes the hyperbolic Poisson–Szegő kernel $P_h$, scalar and vector-valued
hyperbolic Poisson and Green potentials $P_h[\phi]$ and $G_h[\psi]$, Möbius pullback identities
for $\Delta_h$, $P_h$, and $G_h$, and the hyperbolic Poisson–Green Dirichlet representation
theorem (`\ref{ChenRas1}`) from M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for
$T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`, `main.tex` lines 394–420),
unconditionally under standard Lean axioms. The radial hyperbolic Green profile, Green kernel, and
Stoll's sub-ball formula (`\ref{HypBr}`) are formalized in
`Papers.arxiv_2410_01271.HyperbolicGreen`, and global Lipschitz regularity (`\ref{ChenRasThm}`)
is formalized in `Papers.arxiv_2410_01271.HyperbolicLipschitz`.

## Main declarations

* `Papers.arxiv_2410_01271.hyperbolicPoissonKernel`,
  `Papers.arxiv_2410_01271.hyperbolicPoissonIntegral`,
  `Papers.arxiv_2410_01271.hyperbolicVecPoissonIntegral`,
  `Papers.arxiv_2410_01271.hyperbolicGreenIntegral`,
  `Papers.arxiv_2410_01271.hyperbolicVecGreenIntegral`: hyperbolic Poisson–Szegő and Green
  potentials with normalized sphere and hyperbolic volume measures.
* `Papers.arxiv_2410_01271.hyperbolicLaplacian_comp_mobiusMap`,
  `Papers.arxiv_2410_01271.setIntegral_ball_hyperbolic_comp_mobiusMap_smul`,
  `Papers.arxiv_2410_01271.hyperbolicGreenIntegral_eq_zero_comp_mobiusMap`,
  `Papers.arxiv_2410_01271.hyperbolicVecGreenIntegral_eq_zero_comp_mobiusMap`: Möbius invariance
  and origin-pullback identities.
* `Papers.arxiv_2410_01271.hyperbolic_dirichlet_representation_zero_scalar`,
  `Papers.arxiv_2410_01271.hyperbolic_dirichlet_representation_scalar`,
  `Papers.arxiv_2410_01271.hyperbolic_dirichlet_representation`: Dirichlet representation
  $u = P_h[\phi] - G_h[\psi]$ (`\ref{ChenRas1}`).

## Source correspondence

* `main.tex` lines 394–408: `hyperbolicPoissonKernel`, `hyperbolicPoissonIntegral`,
  `hyperbolicVecPoissonIntegral`, `hyperbolicGreenIntegral`, `hyperbolicVecGreenIntegral`.
* `main.tex` lines 409–420 (`\ref{ChenRas1}`): `hyperbolic_dirichlet_representation`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma toSphere_real_univ_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (Euc n)).toSphere.real univ = TauCeti.roundSphereVolume (n - 1) := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by norm_cast; omega,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1),
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]

private lemma continuousOn_hyperbolicLaplacian {n : ℕ} {u : Euc n → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) :
    ContinuousOn (hyperbolicLaplacian u) (ball 0 1) := by
  have : hyperbolicLaplacian u = fun x ↦ (1 - ‖x‖ ^ 2) * tAlphaOp ((n : ℝ) - 2) u x :=
    funext (hyperbolicLaplacian_eq_mul_tAlphaOp u)
  rw [this]
  exact (continuousOn_const.sub (continuousOn_id.norm.pow 2)).mul
    (continuousOn_tAlphaOp _ hu isOpen_ball)

private lemma ball_diff_zero_ae_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    (ball (0 : Euc n) r \ {0}) =ᵐ[volume] ball (0 : Euc n) r := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ae_eq_set]
  exact ⟨by simp, measure_mono_null (fun x hx ↦ by
    by_contra hx0; exact hx.2 ⟨hx.1, hx0⟩) (measure_singleton (0 : Euc n))⟩

private lemma integrable_toSphere_of_continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : Euc n) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ hC ζ (mem_univ ζ))

private lemma mobiusBracketSq_le_four {n : ℕ} {x z : Euc n} (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    mobiusBracketSq x z ≤ 4 := by
  rw [mobiusBracketSq_def]
  have hcs : -(‖x‖ * ‖z‖) ≤ ⟪x, z⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x z)).1
  have hxz : ‖x‖ * ‖z‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg z]
  have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hprod : ‖x‖ ^ 2 * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖z‖]
  linarith

private lemma one_sub_norm_sq_le_mul_mobiusMap {n : ℕ} {x z : Euc n}
    (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖z‖ ^ 2 ≤ (4 / (1 - ‖x‖ ^ 2)) * (1 - ‖mobiusMap x z‖ ^ 2) := by
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hB : 0 < mobiusBracketSq x z := mobiusBracketSq_pos_of_lt_of_le hx hz.le
  have hB_le : mobiusBracketSq x z ≤ 4 := mobiusBracketSq_le_four hx hz
  rw [one_sub_norm_sq_mobiusMap hB.ne', div_mul_div_comm, le_div_iff₀ (mul_pos h1x hB)]
  nlinarith [mul_pos h1x h1z, hB_le]

/-! ### Hyperbolic Poisson–Szegő & Green Integrals and Representation (`\ref{ChenRas1}`) -/

section PoissonAndGreen

/-- Hyperbolic Poisson–Szegő kernel $P_h(x, \zeta) = ((1 - \|x\|^2) / \|\zeta - x\|^2)^{n - 1}$. -/
def hyperbolicPoissonKernel (n : ℕ) (x ζ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 - ‖x‖ ^ 2) / ‖ζ - x‖ ^ 2) ^ (n - 1)

/-- Definitional unfolding of `hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonKernel_def (n : ℕ) :
    hyperbolicPoissonKernel n = fun x ζ ↦ ((1 - ‖x‖ ^ 2) / ‖ζ - x‖ ^ 2) ^ (n - 1) := by
  ext x ζ; rw [hyperbolicPoissonKernel]

/-- Pointwise evaluation of `hyperbolicPoissonKernel`. -/
theorem hyperbolicPoissonKernel_apply (n : ℕ) (x ζ : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonKernel n x ζ = ((1 - ‖x‖ ^ 2) / ‖ζ - x‖ ^ 2) ^ (n - 1) := by
  rw [hyperbolicPoissonKernel]

/-- Nonnegativity of $P_h(x, \zeta)$ for $\|x\| \le 1$. -/
theorem hyperbolicPoissonKernel_nonneg {n : ℕ} {x ζ : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    0 ≤ hyperbolicPoissonKernel n x ζ := by
  rw [hyperbolicPoissonKernel_apply]
  exact pow_nonneg (div_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _)) _

/-- Evaluation at the origin: $P_h(0, \zeta) = 1$ for $\|\zeta\| = 1$. -/
theorem hyperbolicPoissonKernel_zero_left {n : ℕ} {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ‖ζ‖ = 1) :
    hyperbolicPoissonKernel n 0 ζ = 1 := by
  simp [hyperbolicPoissonKernel_apply, hζ]

/-- Normalized scalar hyperbolic Poisson integral $P_h[f](x)$. -/
def hyperbolicPoissonIntegral (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (TauCeti.roundSphereVolume (n - 1))⁻¹ *
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      hyperbolicPoissonKernel n x ζ.1 * f ζ.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicPoissonIntegral n f = fun x ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x ζ.1 * f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  ext x; rw [hyperbolicPoissonIntegral]

/-- Pointwise evaluation of `hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_apply (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral n f x = (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x ζ.1 * f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [hyperbolicPoissonIntegral]

/-- Normalized vector-valued hyperbolic Poisson integral $P_h[f](x)$. -/
def hyperbolicVecPoissonIntegral (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (TauCeti.roundSphereVolume (n - 1))⁻¹ •
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      hyperbolicPoissonKernel n x ζ.1 • f ζ.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `hyperbolicVecPoissonIntegral`. -/
theorem hyperbolicVecPoissonIntegral_def (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    hyperbolicVecPoissonIntegral n m f = fun x ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ •
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x ζ.1 • f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  ext x; rw [hyperbolicVecPoissonIntegral]

/-- Pointwise evaluation of `hyperbolicVecPoissonIntegral`. -/
theorem hyperbolicVecPoissonIntegral_apply (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicVecPoissonIntegral n m f x = (TauCeti.roundSphereVolume (n - 1))⁻¹ •
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicPoissonKernel n x ζ.1 • f ζ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [hyperbolicVecPoissonIntegral]

/-- Normalized scalar hyperbolic Green integral $G_h[\psi](x)$. -/
def hyperbolicGreenIntegral (n : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (TauCeti.roundSphereVolume (n - 1))⁻¹ *
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      hyperbolicGreenKernel n x y * ψ y / (1 - ‖y‖ ^ 2) ^ n

/-- Definitional unfolding of `hyperbolicGreenIntegral`. -/
theorem hyperbolicGreenIntegral_def (n : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicGreenIntegral n ψ = fun x ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicGreenKernel n x y * ψ y / (1 - ‖y‖ ^ 2) ^ n := by
  ext x; rw [hyperbolicGreenIntegral]

/-- Pointwise evaluation of `hyperbolicGreenIntegral`. -/
theorem hyperbolicGreenIntegral_apply (n : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicGreenIntegral n ψ x = (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        hyperbolicGreenKernel n x y * ψ y / (1 - ‖y‖ ^ 2) ^ n := by
  rw [hyperbolicGreenIntegral]

/-- Normalized vector-valued hyperbolic Green integral $G_h[\psi](x)$. -/
def hyperbolicVecGreenIntegral (n m : ℕ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (TauCeti.roundSphereVolume (n - 1))⁻¹ •
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y

/-- Definitional unfolding of `hyperbolicVecGreenIntegral`. -/
theorem hyperbolicVecGreenIntegral_def (n m : ℕ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    hyperbolicVecGreenIntegral n m ψ = fun x ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ •
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y := by
  ext x; rw [hyperbolicVecGreenIntegral]

/-- Pointwise evaluation of `hyperbolicVecGreenIntegral`. -/
theorem hyperbolicVecGreenIntegral_apply (n m : ℕ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicVecGreenIntegral n m ψ x = (TauCeti.roundSphereVolume (n - 1))⁻¹ •
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y := by
  rw [hyperbolicVecGreenIntegral]

/-- Möbius pullback representation of `hyperbolicVecPoissonIntegral` on $\mathbb{B}^n$. -/
theorem hyperbolicVecPoissonIntegral_eq_sphere_comp_mobiusMap {n m : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    hyperbolicVecPoissonIntegral n m f x =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ •
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (mobiusMap x ζ.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [hyperbolicVecPoissonIntegral_apply]
  congr 1
  rw [integral_sphere_comp_mobiusMap_smul hx (fun η ↦ f (mobiusMap x η))]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [mobiusMap_involutive (mem_ball_zero_iff.mp hx) (mem_sphere_zero_iff_norm.mp ζ.2).le,
    hyperbolicPoissonKernel_apply, norm_sub_rev]

/-- Möbius pullback representation of `hyperbolicPoissonIntegral` on $\mathbb{B}^n$. -/
theorem hyperbolicPoissonIntegral_eq_sphere_comp_mobiusMap {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicPoissonIntegral n f x =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (mobiusMap x ζ.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [hyperbolicPoissonIntegral_apply]
  congr 1
  rw [integral_sphere_comp_mobiusMap hx (fun η ↦ f (mobiusMap x η))]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [mobiusMap_involutive (mem_ball_zero_iff.mp hx) (mem_sphere_zero_iff_norm.mp ζ.2).le,
    hyperbolicPoissonKernel_apply, norm_sub_rev]

/-- Reproduction of constants by `hyperbolicVecPoissonIntegral` on $\mathbb{B}^n$ ($n \ge 1$). -/
theorem hyperbolicVecPoissonIntegral_const {n m : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (v : EuclideanSpace ℝ (Fin m)) :
    hyperbolicVecPoissonIntegral n m (fun _ ↦ v) x = v := by
  rw [hyperbolicVecPoissonIntegral_eq_sphere_comp_mobiusMap hx, integral_const,
    toSphere_real_univ_eq_roundSphereVolume hn,
    inv_smul_smul₀ (TauCeti.roundSphereVolume_pos _).ne']

/-- Reproduction of constants by `hyperbolicPoissonIntegral` on $\mathbb{B}^n$ ($n \ge 1$). -/
theorem hyperbolicPoissonIntegral_const {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) (c : ℝ) :
    hyperbolicPoissonIntegral n (fun _ ↦ c) x = c := by
  rw [hyperbolicPoissonIntegral_eq_sphere_comp_mobiusMap hx, integral_const, smul_eq_mul,
    toSphere_real_univ_eq_roundSphereVolume hn, inv_mul_cancel_left₀
      (TauCeti.roundSphereVolume_pos _).ne']

/-- Möbius invariance of the hyperbolic Laplacian $\Delta_h$:
$\Delta_h(u \circ \varphi_a)(y) = (\Delta_h u)(\varphi_a(y))$ for $a, y \in \mathbb{B}^n$. -/
theorem hyperbolicLaplacian_comp_mobiusMap {n : ℕ} {a y : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffAt ℝ 2 u (mobiusMap a y)) :
    hyperbolicLaplacian (u ∘ mobiusMap a) y = hyperbolicLaplacian u (mobiusMap a y) := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hB : mobiusBracketSq a y ≠ 0 :=
    (mobiusBracketSq_pos_of_lt_of_le ha' (mem_ball_zero_iff.mp hy).le).ne'
  have hcov := liuPeng_mobiusPullback (((n : ℝ) - 2) / 2) ha' hB hu
  have hexp : ((n : ℝ) - 2 - 2 * (((n : ℝ) - 2) / 2)) / 2 = 0 := by ring
  simp only [hexp, Real.rpow_zero, one_mul] at hcov
  rw [hyperbolicLaplacian_eq_mul_liuPengOp, hyperbolicLaplacian_eq_mul_liuPengOp,
    liuPengOp_apply, liuPengOp_apply, radialDeriv_apply, radialDeriv_apply]
  exact congrArg (4 * ·) hcov

/-- Möbius invariance of the hyperbolic volume integral on $\mathbb{B}^n$. -/
theorem setIntegral_ball_hyperbolic_comp_mobiusMap_smul {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • f y =
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((1 - ‖z‖ ^ 2) ^ n)⁻¹ • f (mobiusMap a z) := by
  rw [setIntegral_ball_comp_mobiusMap_smul ha (fun y ↦ ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • f y)]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1a : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hB : mobiusBracketSq a z ≠ 0 := (mobiusBracketSq_pos_of_lt_of_le ha' hz'.le).ne'
  rw [smul_smul, one_sub_norm_sq_mobiusMap hB]
  congr 1
  rw [div_pow, div_pow, mul_pow]
  field_simp [h1a, h1z, hB]

/-- Möbius invariance of hyperbolic-weight integrability on $\mathbb{B}^n$. -/
theorem integrableOn_ball_hyperbolic_comp_mobiusMap_smul_iff {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    {f : EuclideanSpace ℝ (Fin n) → F} :
    IntegrableOn (fun z ↦ ((1 - ‖z‖ ^ 2) ^ n)⁻¹ • f (mobiusMap a z)) (ball 0 1) ↔
      IntegrableOn (fun y ↦ ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • f y) (ball 0 1) := by
  rw [← integrableOn_ball_comp_mobiusMap_smul_iff ha
    (f := fun y ↦ ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • f y)]
  refine integrableOn_congr_fun (fun z hz ↦ ?_) measurableSet_ball
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1a : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hB : mobiusBracketSq a z ≠ 0 := (mobiusBracketSq_pos_of_lt_of_le ha' hz'.le).ne'
  rw [smul_smul, one_sub_norm_sq_mobiusMap hB]
  congr 1
  rw [div_pow, div_pow, mul_pow]
  field_simp [h1a, h1z, hB]

/-- Pullback of `hyperbolicGreenIntegral` to the origin via $\varphi_x$. -/
theorem hyperbolicGreenIntegral_eq_zero_comp_mobiusMap {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicGreenIntegral n ψ x = hyperbolicGreenIntegral n (ψ ∘ mobiusMap x) 0 := by
  rw [hyperbolicGreenIntegral_apply, hyperbolicGreenIntegral_apply]
  congr 1
  have h1 : ∫ y in ball (0 : Euc n) 1, hyperbolicGreenKernel n x y * ψ y / (1 - ‖y‖ ^ 2) ^ n =
      ∫ y in ball (0 : Euc n) 1, ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • (hyperbolicGreenKernel n x y * ψ y) :=
    setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by simp [div_eq_inv_mul]
  rw [h1, setIntegral_ball_hyperbolic_comp_mobiusMap_smul hx]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hB : mobiusBracketSq x (mobiusMap x z) ≠ 0 :=
    (mobiusBracketSq_pos_of_lt_of_le hx' (norm_mobiusMap_lt_one hx' hz').le).ne'
  rw [hyperbolicGreenKernel_eq_profile_mobiusMap_left hB, mobiusMap_involutive hx' hz'.le,
    hyperbolicGreenKernel_zero_left]
  simp [div_eq_inv_mul]

/-- Pullback of `hyperbolicVecGreenIntegral` to the origin via $\varphi_x$. -/
theorem hyperbolicVecGreenIntegral_eq_zero_comp_mobiusMap {n m : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    hyperbolicVecGreenIntegral n m ψ x = hyperbolicVecGreenIntegral n m (ψ ∘ mobiusMap x) 0 := by
  rw [hyperbolicVecGreenIntegral_apply, hyperbolicVecGreenIntegral_apply]
  congr 1
  have h1 : ∫ y in ball (0 : Euc n) 1,
        (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y =
      ∫ y in ball (0 : Euc n) 1,
        ((1 - ‖y‖ ^ 2) ^ n)⁻¹ • (hyperbolicGreenKernel n x y • ψ y) :=
    setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by rw [smul_smul, div_eq_inv_mul]
  rw [h1, setIntegral_ball_hyperbolic_comp_mobiusMap_smul hx]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hB : mobiusBracketSq x (mobiusMap x z) ≠ 0 :=
    (mobiusBracketSq_pos_of_lt_of_le hx' (norm_mobiusMap_lt_one hx' hz').le).ne'
  rw [hyperbolicGreenKernel_eq_profile_mobiusMap_left hB, mobiusMap_involutive hx' hz'.le,
    hyperbolicGreenKernel_zero_left, smul_smul, div_eq_inv_mul]
  rfl

private lemma integrableOn_green_zero_of_weighted {n : ℕ} (hn : 3 ≤ n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : Euc n → F}
    (hψ_cont : ContinuousOn ψ (ball 0 1))
    (hψ_int : IntegrableOn (fun y : Euc n ↦
      (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖ / (1 - ‖y‖ ^ 2) ^ n) (ball 0 1)) :
    IntegrableOn (fun y : Euc n ↦
      (hyperbolicGreenProfileUnit n ‖y‖ / (1 - ‖y‖ ^ 2) ^ n) • ψ y) (ball 0 1) := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hsplit : ball (0 : Euc n) 1 = ball 0 (1 / 2) ∪ (ball 0 1 \ ball 0 (1 / 2)) :=
    (Set.union_sdiff_cancel (ball_subset_ball (by norm_num))).symm
  rw [hsplit]
  have hmeas : AEStronglyMeasurable (fun y : Euc n ↦
      (hyperbolicGreenProfileUnit n ‖y‖ / (1 - ‖y‖ ^ 2) ^ n) • ψ y)
      (volume.restrict (ball 0 1)) := by
    rw [← Measure.restrict_congr_set (ball_diff_zero_ae_eq (by omega) 1)]
    have hg_c : ContinuousOn (fun y : Euc n ↦ hyperbolicGreenProfileUnit n ‖y‖)
        (ball 0 1 \ {0}) := by
      simp_rw [hyperbolicGreenProfileUnit_apply]
      exact (contDiffOn_hyperbolicGreenProfile_norm (by omega) zero_lt_one).continuousOn
    have hden_c : ContinuousOn (fun y : Euc n ↦ (1 - ‖y‖ ^ 2) ^ n) (ball 0 1 \ {0}) :=
      (continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n
    refine ((hg_c.div hden_c fun y hy ↦ pow_ne_zero n
      (by nlinarith [mem_ball_zero_iff.mp hy.1, norm_nonneg y])).smul
      (hψ_cont.mono sdiff_subset)).aestronglyMeasurable
      (measurableSet_ball.diff (measurableSet_singleton 0))
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun y : Euc n ↦ ‖ψ y‖ / (1 - ‖y‖ ^ 2) ^ n)
        (closedBall 0 (1 / 2)) :=
      (hψ_cont.norm.mono (closedBall_subset_ball (by norm_num))).div
        ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
        fun y hy ↦ pow_ne_zero n
          (by nlinarith [mem_closedBall_zero_iff.mp hy, norm_nonneg y])
    obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (0 : Euc n) (1 / 2)).exists_bound_of_continuousOn hcont
    set M := max M₀ 0
    refine ((integrableOn_hyperbolicGreenProfile_ball (by omega)
      (r := 1) zero_lt_one le_rfl).mono_set (ball_subset_ball (by norm_num)) |>.const_mul M).mono'
      (hmeas.mono_measure (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))] with y hy hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy0)
    have hy1 : ‖y‖ < 1 := (mem_ball_zero_iff.mp hy).trans (by norm_num)
    have hg_nn : 0 ≤ hyperbolicGreenProfileUnit n ‖y‖ :=
      hyperbolicGreenProfileUnit_nonneg hy_pos hy1.le
    have hden_pos : 0 < (1 - ‖y‖ ^ 2) ^ n := pow_pos (by nlinarith) n
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hg_nn hden_pos.le),
      div_mul_eq_mul_div, mul_div_assoc, mul_comm, hyperbolicGreenProfileUnit_apply]
    have hbd := (hM₀ y (ball_subset_closedBall hy)).trans (le_max_left M₀ 0)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hden_pos.le)] at hbd
    rw [hyperbolicGreenProfileUnit_apply] at hg_nn
    exact mul_le_mul_of_nonneg_right hbd hg_nn
  · set C : ℝ := 2 ^ (2 * n - 3) / ((n : ℝ) - 2)
    refine ((hψ_int.mono_set sdiff_subset).const_mul C).mono'
      (hmeas.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy.1
    have hy_ge : (1 / 2 : ℝ) ≤ ‖y‖ := not_lt.mp (mem_ball_zero_iff.not.mp hy.2)
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num) hy_ge
    have hg_nn : 0 ≤ hyperbolicGreenProfileUnit n ‖y‖ :=
      hyperbolicGreenProfileUnit_nonneg hy_pos hy_lt.le
    have hden_pos : 0 < (1 - ‖y‖ ^ 2) ^ n := pow_pos (by nlinarith) n
    have hgl := hyperbolicGreenProfileUnit_le_global hn hy_pos hy_lt.le
    have hpow_inv : (‖y‖ ^ (n - 2))⁻¹ ≤ 2 ^ (n - 2) := by
      have h1 : (2⁻¹ : ℝ) ^ (n - 2) ≤ ‖y‖ ^ (n - 2) :=
        pow_le_pow_left₀ (by norm_num) (by simpa using hy_ge) _
      rw [inv_pow] at h1
      calc (‖y‖ ^ (n - 2))⁻¹ ≤ ((2 ^ (n - 2) : ℝ)⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.mpr (pow_pos (by norm_num) _)) h1
        _ = 2 ^ (n - 2) := inv_inv _
    have hg_le : hyperbolicGreenProfileUnit n ‖y‖ ≤ C * (1 - ‖y‖ ^ 2) ^ (n - 1) := by
      have h2exp : (2 : ℝ) ^ (n - 1) * 2 ^ (n - 2) = 2 ^ (2 * n - 3) := by
        rw [← pow_add, show (n - 1) + (n - 2) = 2 * n - 3 by omega]
      have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc hyperbolicGreenProfileUnit n ‖y‖
          ≤ (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - ‖y‖ ^ 2) ^ (n - 1) * (‖y‖ ^ (n - 2))⁻¹) := by
            simpa only [div_eq_mul_inv] using hgl
        _ ≤ (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - ‖y‖ ^ 2) ^ (n - 1) * 2 ^ (n - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_inv
              (pow_nonneg (by nlinarith) _)) (div_nonneg (pow_nonneg (by norm_num) _) hn2.le)
        _ = C * (1 - ‖y‖ ^ 2) ^ (n - 1) := by dsimp only [C]; rw [← h2exp]; ring
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hg_nn hden_pos.le)]
    calc hyperbolicGreenProfileUnit n ‖y‖ / (1 - ‖y‖ ^ 2) ^ n * ‖ψ y‖
        ≤ (C * (1 - ‖y‖ ^ 2) ^ (n - 1)) / (1 - ‖y‖ ^ 2) ^ n * ‖ψ y‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg_le hden_pos.le) (norm_nonneg _)
      _ = C * ((1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖ / (1 - ‖y‖ ^ 2) ^ n) := by ring

/-- Origin Dirichlet representation for a scalar function $u \in C^2(\mathbb{B}^n) \cap
C(\overline{\mathbb{B}^n})$ ($n \ge 3$). -/
theorem hyperbolic_dirichlet_representation_zero_scalar {n : ℕ} (hn : 3 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (ball 0 1))
    (hu_cont : ContinuousOn u (closedBall 0 1))
    (hψ_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖hyperbolicLaplacian u y‖ / (1 - ‖y‖ ^ 2) ^ n) (ball 0 1)) :
    u 0 = hyperbolicPoissonIntegral n u 0 - hyperbolicGreenIntegral n (hyperbolicLaplacian u) 0 :=
  by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    dsimp only [r]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hr_lt : ∀ k, r k < 1 := fun k ↦ by
    dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa only [r, sub_zero] using tendsto_const_nhds.sub h1
  have hΔ_cont : ContinuousOn (hyperbolicLaplacian u) (ball 0 1) :=
    continuousOn_hyperbolicLaplacian hu_c2
  have hdom_int : IntegrableOn (fun y : Euc n ↦
      hyperbolicGreenProfileUnit n ‖y‖ * ‖hyperbolicLaplacian u y‖ / (1 - ‖y‖ ^ 2) ^ n)
      (ball 0 1) := by
    have h := (integrableOn_green_zero_of_weighted hn hΔ_cont hψ_int).norm
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))] with y hy hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy0)
    have hg_nn : 0 ≤ hyperbolicGreenProfileUnit n ‖y‖ :=
      hyperbolicGreenProfileUnit_nonneg hy_pos (mem_ball_zero_iff.mp hy).le
    have hden_pos : 0 < (1 - ‖y‖ ^ 2) ^ n :=
      pow_pos (by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]) n
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (div_nonneg hg_nn hden_pos.le),
      div_mul_eq_mul_div]
  have hlim_P : Tendsto (fun k ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ ζ : sphere (0 : Euc n) 1, u (r k • ζ.1) ∂(volume : Measure (Euc n)).toSphere) atTop
      (𝓝 (hyperbolicPoissonIntegral n u 0)) := by
    have hcu := hu_cont.integral_toSphere_smul (μ := volume)
    have h1 := (hcu.continuousWithinAt (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).tendsto
    have hcomp := (h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
      (Eventually.of_forall fun k ↦ ⟨(hr_pos k).le, (hr_lt k).le⟩))).const_mul
        (TauCeti.roundSphereVolume (n - 1))⁻¹
    rw [hyperbolicPoissonIntegral_apply]
    have heq : ∫ ζ : sphere (0 : Euc n) 1, hyperbolicPoissonKernel n 0 ζ.1 * u ζ.1
          ∂(volume : Measure (Euc n)).toSphere =
        ∫ ζ : sphere (0 : Euc n) 1, u ((1 : ℝ) • ζ.1) ∂(volume : Measure (Euc n)).toSphere :=
      integral_congr_ae (ae_of_all _ fun ζ ↦ by
        dsimp only
        rw [hyperbolicPoissonKernel_zero_left (mem_sphere_zero_iff_norm.mp ζ.2), one_mul, one_smul])
    simpa only [Function.comp_def, heq] using hcomp
  let G : ℕ → Euc n → ℝ := fun k y ↦ (ball (0 : Euc n) (r k)).indicator
    (fun z ↦ hyperbolicGreenProfile n ‖z‖ (r k) * hyperbolicLaplacian u z / (1 - ‖z‖ ^ 2) ^ n) y
  have hlim_G : Tendsto (fun k ↦ (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ y in ball (0 : Euc n) (r k),
        hyperbolicGreenProfile n ‖y‖ (r k) * hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n) atTop
      (𝓝 (hyperbolicGreenIntegral n (hyperbolicLaplacian u) 0)) := by
    have heq_G : ∀ k, ∫ y in ball (0 : Euc n) (r k),
        hyperbolicGreenProfile n ‖y‖ (r k) * hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n =
        ∫ y in ball (0 : Euc n) 1, G k y := fun k ↦ by
      dsimp only [G]
      rw [setIntegral_indicator measurableSet_ball,
        inter_eq_right.mpr (ball_subset_ball (hr_lt k).le)]
    simp_rw [heq_G]
    rw [hyperbolicGreenIntegral_apply]
    refine Tendsto.const_mul _ ?_
    have hlim_raw : Tendsto (fun k ↦ ∫ y in ball (0 : Euc n) 1, G k y) atTop
        (𝓝 (∫ y in ball (0 : Euc n) 1,
          hyperbolicGreenProfileUnit n ‖y‖ * hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦
        hyperbolicGreenProfileUnit n ‖y‖ * ‖hyperbolicLaplacian u y‖ / (1 - ‖y‖ ^ 2) ^ n) ?_
        hdom_int ?_ ?_
      · intro k
        rw [← Measure.restrict_congr_set (ball_diff_zero_ae_eq (by omega) 1)]
        refine ContinuousOn.aestronglyMeasurable ?_
            (measurableSet_ball.diff (measurableSet_singleton 0))
          |>.indicator measurableSet_ball
        have hc1 : ContinuousOn (fun z : Euc n ↦ hyperbolicGreenProfile n ‖z‖ (r k))
            (ball 0 1 \ {0}) :=
          (contDiffOn_hyperbolicGreenProfile_norm (by omega) (hr_pos k)).continuousOn
        have hc2 : ContinuousOn (fun z : Euc n ↦ (1 - ‖z‖ ^ 2) ^ n) (ball 0 1 \ {0}) :=
          (continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n
        exact (hc1.mul (hΔ_cont.mono sdiff_subset)).div hc2 fun z hz ↦
          pow_ne_zero n (by nlinarith [mem_ball_zero_iff.mp hz.1, norm_nonneg z])
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))] with y hy hy0
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy0)
        have hden_pos : 0 < (1 - ‖y‖ ^ 2) ^ n :=
          pow_pos (by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]) n
        dsimp only [G]
        by_cases hyr : y ∈ ball (0 : Euc n) (r k)
        · rw [indicator_of_mem hyr, norm_div, norm_mul, Real.norm_of_nonneg hden_pos.le,
            Real.norm_of_nonneg (hyperbolicGreenProfile_nonneg hy_pos (mem_ball_zero_iff.mp hyr).le
              (hr_lt k).le)]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hyperbolicGreenProfile_le_unit hy_pos (mem_ball_zero_iff.mp hyr).le (hr_lt k).le)
            (norm_nonneg _)) hden_pos.le
        · rw [indicator_of_notMem hyr, norm_zero]
          exact div_nonneg (mul_nonneg (hyperbolicGreenProfileUnit_nonneg hy_pos
            (mem_ball_zero_iff.mp hy).le) (norm_nonneg _)) hden_pos.le
      · filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))] with y hy hy0
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (by simpa using hy0)
        have hy_lt : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
        have hg_lim : Tendsto (fun k ↦ hyperbolicGreenProfile n ‖y‖ (r k)) atTop
            (𝓝 (hyperbolicGreenProfileUnit n ‖y‖)) := by
          rw [hyperbolicGreenProfileUnit_apply]
          exact ((continuousOn_hyperbolicGreenProfile_right hy_pos).continuousAt
            (Ioi_mem_nhds zero_lt_one)).tendsto.comp hr_lim
        have hprod_lim : Tendsto (fun k ↦ hyperbolicGreenProfile n ‖y‖ (r k) *
            hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n) atTop
            (𝓝 (hyperbolicGreenProfileUnit n ‖y‖ * hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n)) :=
          (hg_lim.mul_const _).div_const _
        refine hprod_lim.congr' ?_
        filter_upwards [hr_lim.eventually (lt_mem_nhds hy_lt)] with k hk
        dsimp only [G]
        rw [indicator_of_mem (mem_ball_zero_iff.mpr hk)]
    exact hlim_raw.congr (fun _ ↦ rfl) |> fun h ↦ by
      simpa only [hyperbolicGreenKernel_zero_left] using h
  have hconst : ∀ k, u 0 = (TauCeti.roundSphereVolume (n - 1))⁻¹ *
      ∫ ζ : sphere (0 : Euc n) 1, u (r k • ζ.1) ∂(volume : Measure (Euc n)).toSphere -
      (TauCeti.roundSphereVolume (n - 1))⁻¹ *
        ∫ y in ball (0 : Euc n) (r k),
          hyperbolicGreenProfile n ‖y‖ (r k) * hyperbolicLaplacian u y / (1 - ‖y‖ ^ 2) ^ n :=
    fun k ↦ stoll_hyperbolic_subball_formula (by omega) hu_c2 (hr_pos k) (hr_lt k)
  exact tendsto_nhds_unique tendsto_const_nhds ((hlim_P.sub hlim_G).congr fun k ↦ (hconst k).symm)

/-- Scalar hyperbolic Dirichlet representation (`main.tex` `\ref{ChenRas1}`):
$u(x) = P_h[\phi](x) - G_h[\psi](x)$ on $\mathbb{B}^n$ ($n \ge 3$). -/
theorem hyperbolic_dirichlet_representation_scalar {n : ℕ} (hn : 3 ≤ n)
    {u φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 1)) (hu_cont : ContinuousOn u (closedBall 0 1))
    (hbdy : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, hyperbolicLaplacian u x = ψ x)
    (hψ_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖ / (1 - ‖y‖ ^ 2) ^ n) (ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u x = hyperbolicPoissonIntegral n φ x - hyperbolicGreenIntegral n ψ x := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let v : Euc n → ℝ := u ∘ mobiusMap x
  have hv_c2 : ContDiffOn ℝ 2 v (ball 0 1) :=
    hu_c2.comp (contDiffOn_mobiusMap_ball hx) (mapsTo_ball_mobiusMap hx)
  have hv_cont : ContinuousOn v (closedBall 0 1) :=
    hu_cont.comp (continuousOn_mobiusMap_closedBall hx) (mapsTo_closedBall_mobiusMap hx)
  have hv_lap : ∀ z ∈ ball (0 : Euc n) 1, hyperbolicLaplacian v z = ψ (mobiusMap x z) :=
    fun z hz ↦ by
      rw [hyperbolicLaplacian_comp_mobiusMap hx hz
        (hu_c2.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ball_mobiusMap hx hz))),
        hpde _ (mapsTo_ball_mobiusMap hx hz)]
  have hv_int : IntegrableOn (fun z : Euc n ↦
      (1 - ‖z‖ ^ 2) ^ (n - 1) * ‖hyperbolicLaplacian v z‖ / (1 - ‖z‖ ^ 2) ^ n) (ball 0 1) := by
    have hpull := (integrableOn_ball_hyperbolic_comp_mobiusMap_smul_iff hx
      (f := fun y ↦ (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖)).mpr (hψ_int.congr_fun
      (fun y _ ↦ by simp [div_eq_inv_mul]) measurableSet_ball)
    have hmeas : AEStronglyMeasurable (fun z : Euc n ↦
        (1 - ‖z‖ ^ 2) ^ (n - 1) * ‖hyperbolicLaplacian v z‖ / (1 - ‖z‖ ^ 2) ^ n)
        (volume.restrict (ball 0 1)) :=
      (((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow (n - 1)).mul
        (continuousOn_hyperbolicLaplacian hv_c2).norm |>.div
        ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
        fun z hz ↦ pow_ne_zero n
          (show 1 - ‖z‖ ^ 2 ≠ 0 by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]))
        |>.aestronglyMeasurable measurableSet_ball
    refine (hpull.const_mul ((4 / (1 - ‖x‖ ^ 2)) ^ (n - 1))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hcomp1 := one_sub_norm_sq_le_mul_mobiusMap hx' hz'
    have hpow_le : (1 - ‖z‖ ^ 2) ^ (n - 1) ≤
        (4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h1z.le hcomp1 _
    rw [hv_lap z hz, Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg h1z.le _)
      (norm_nonneg _)) (pow_nonneg h1z.le _)), smul_eq_mul, div_eq_inv_mul]
    calc ((1 - ‖z‖ ^ 2) ^ n)⁻¹ * ((1 - ‖z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖)
        ≤ ((1 - ‖z‖ ^ 2) ^ n)⁻¹ *
            ((4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) *
              ‖ψ (mobiusMap x z)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
            (inv_nonneg.mpr (pow_nonneg h1z.le _))
      _ = (4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) *
            (((1 - ‖z‖ ^ 2) ^ n)⁻¹ *
              ((1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖)) := by ring
  have h0 := hyperbolic_dirichlet_representation_zero_scalar hn hv_c2 hv_cont hv_int
  have hv0 : v 0 = u x := by simp [v]
  have hP : hyperbolicPoissonIntegral n v 0 = hyperbolicPoissonIntegral n φ x := by
    rw [hyperbolicPoissonIntegral_apply, hyperbolicPoissonIntegral_eq_sphere_comp_mobiusMap hx]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only [v]
    rw [hyperbolicPoissonKernel_zero_left (mem_sphere_zero_iff_norm.mp ζ.2), one_mul]
    exact hbdy _ (mapsTo_sphere_mobiusMap hx ζ.2)
  have hG : hyperbolicGreenIntegral n (hyperbolicLaplacian v) 0 =
      hyperbolicGreenIntegral n ψ x := by
    rw [hyperbolicGreenIntegral_eq_zero_comp_mobiusMap hx, hyperbolicGreenIntegral_apply,
      hyperbolicGreenIntegral_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [hv_lap z hz]; rfl
  rw [hv0, hP, hG] at h0
  exact h0

/-- **Hyperbolic Poisson–Green Dirichlet Representation** (`main.tex` Theorem `\ref{ChenRas1}`):
for $n \ge 3$, $u \in C^2(\mathbb{B}^n, \mathbb{R}^m) \cap C(\overline{\mathbb{B}^n}, \mathbb{R}^m)$
solving $u|_{\mathbb{S}^{n - 1}} = \phi$ and $\Delta_h u = \psi$ on $\mathbb{B}^n$ with
$\int_{\mathbb{B}^n} (1 - \|y\|^2)^{n - 1} \|\psi(y)\| (1 - \|y\|^2)^{-n}\,dV(y) < \infty$,
$$u(x) = P_h[\phi](x) - G_h[\psi](x) \quad \text{for all } x \in \mathbb{B}^n.$$ -/
theorem hyperbolic_dirichlet_representation {n m : ℕ} (hn : 3 ≤ n)
    {u φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 1)) (hu_cont : ContinuousOn u (closedBall 0 1))
    (hbdy : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, hyperbolicVecLaplacian u x = ψ x)
    (hψ_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖ / (1 - ‖y‖ ^ 2) ^ n) (ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u x = hyperbolicVecPoissonIntegral n m φ x - hyperbolicVecGreenIntegral n m ψ x := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hP_int : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦
      hyperbolicPoissonKernel n x ζ.1 • φ ζ.1) (volume : Measure (Euc n)).toSphere := by
    have hcont : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦
        hyperbolicPoissonKernel n x ζ.1 • u ζ.1) := by
      have hK : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦ hyperbolicPoissonKernel n x ζ.1) := by
        simp_rw [hyperbolicPoissonKernel_apply]
        refine (continuous_const.div ((continuous_subtype_val.sub continuous_const).norm.pow 2)
          fun ζ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))).pow _
        have := mem_sphere_zero_iff_norm.mp ζ.2
        rw [h] at this; linarith
      exact hK.smul (hu_cont.comp_continuous continuous_subtype_val fun ζ ↦
        sphere_subset_closedBall ζ.2)
    exact (integrable_toSphere_of_continuous hcont).congr (ae_of_all _ fun ζ ↦ by
      dsimp only
      rw [hbdy ζ.1 ζ.2])
  have hG_int : IntegrableOn (fun y : Euc n ↦
      (hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y) (ball 0 1) := by
    have hψ_cont : ContinuousOn ψ (ball 0 1) := by
      have hc_comp : ∀ i : Fin m, ContinuousOn (fun y ↦ ψ y i) (ball 0 1) := fun i ↦ by
        let πᵢ : Euc m →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
        have hui : ContDiffOn ℝ 2 (fun y ↦ u y i) (ball 0 1) := πᵢ.contDiff.comp_contDiffOn hu_c2
        exact (continuousOn_hyperbolicLaplacian hui).congr fun y hy ↦ by
          rw [← hpde y hy, hyperbolicVecLaplacian_apply]
      exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hc_comp)
    have hpull_w : IntegrableOn (fun z : Euc n ↦
        (1 - ‖z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖ / (1 - ‖z‖ ^ 2) ^ n) (ball 0 1) := by
      have hpull := (integrableOn_ball_hyperbolic_comp_mobiusMap_smul_iff hx
        (f := fun y ↦ (1 - ‖y‖ ^ 2) ^ (n - 1) * ‖ψ y‖)).mpr (hψ_int.congr_fun
        (fun y _ ↦ by simp [div_eq_inv_mul]) measurableSet_ball)
      have hmeas : AEStronglyMeasurable (fun z : Euc n ↦
          (1 - ‖z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖ / (1 - ‖z‖ ^ 2) ^ n)
          (volume.restrict (ball 0 1)) :=
        (((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow (n - 1)).mul
          (hψ_cont.comp (continuousOn_mobiusMap_closedBall hx |>.mono ball_subset_closedBall)
            (mapsTo_ball_mobiusMap hx)).norm |>.div
          ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
          fun z hz ↦ pow_ne_zero n
            (show 1 - ‖z‖ ^ 2 ≠ 0 by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]))
          |>.aestronglyMeasurable measurableSet_ball
      refine (hpull.const_mul ((4 / (1 - ‖x‖ ^ 2)) ^ (n - 1))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hcomp1 := one_sub_norm_sq_le_mul_mobiusMap hx' hz'
      have hpow_le : (1 - ‖z‖ ^ 2) ^ (n - 1) ≤
          (4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ h1z.le hcomp1 _
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg h1z.le _) (norm_nonneg _))
        (pow_nonneg h1z.le _)), smul_eq_mul, div_eq_inv_mul]
      calc ((1 - ‖z‖ ^ 2) ^ n)⁻¹ * ((1 - ‖z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖)
          ≤ ((1 - ‖z‖ ^ 2) ^ n)⁻¹ *
              ((4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) *
                ‖ψ (mobiusMap x z)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
              (inv_nonneg.mpr (pow_nonneg h1z.le _))
        _ = (4 / (1 - ‖x‖ ^ 2)) ^ (n - 1) *
              (((1 - ‖z‖ ^ 2) ^ n)⁻¹ *
                ((1 - ‖mobiusMap x z‖ ^ 2) ^ (n - 1) * ‖ψ (mobiusMap x z)‖)) := by ring
    have h0_int := integrableOn_green_zero_of_weighted hn
      (hψ_cont.comp (continuousOn_mobiusMap_closedBall hx |>.mono ball_subset_closedBall)
        (mapsTo_ball_mobiusMap hx)) hpull_w
    have hpull_back := (integrableOn_ball_hyperbolic_comp_mobiusMap_smul_iff hx
      (f := fun y ↦ hyperbolicGreenKernel n x y • ψ y)).mp (h0_int.congr_fun (fun z hz ↦ by
        have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hB : mobiusBracketSq x (mobiusMap x z) ≠ 0 :=
          (mobiusBracketSq_pos_of_lt_of_le hx' (norm_mobiusMap_lt_one hx' hz').le).ne'
        dsimp only
        rw [hyperbolicGreenKernel_eq_profile_mobiusMap_left hB, mobiusMap_involutive hx' hz'.le,
          smul_smul, div_eq_inv_mul]
        rfl) measurableSet_ball)
    exact hpull_back.congr_fun (fun y _ ↦ by dsimp only; rw [smul_smul, div_eq_inv_mul])
      measurableSet_ball
  ext i
  let πᵢ : Euc m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hpi_P : hyperbolicVecPoissonIntegral n m φ x i =
      hyperbolicPoissonIntegral n (fun ζ ↦ φ ζ i) x := by
    rw [hyperbolicVecPoissonIntegral_apply, hyperbolicPoissonIntegral_apply]
    change πᵢ ((TauCeti.roundSphereVolume (n - 1))⁻¹ • _) = _
    rw [map_smul, smul_eq_mul, ← πᵢ.integral_comp_comm hP_int]
    refine congrArg ((TauCeti.roundSphereVolume (n - 1))⁻¹ * ·)
      (integral_congr_ae (ae_of_all _ fun ζ ↦ ?_))
    change πᵢ (hyperbolicPoissonKernel n x ζ.1 • φ ζ.1) = _
    rw [map_smul, smul_eq_mul]; rfl
  have hpi_G : hyperbolicVecGreenIntegral n m ψ x i =
      hyperbolicGreenIntegral n (fun y ↦ ψ y i) x := by
    rw [hyperbolicVecGreenIntegral_apply, hyperbolicGreenIntegral_apply]
    change πᵢ ((TauCeti.roundSphereVolume (n - 1))⁻¹ • _) = _
    rw [map_smul, smul_eq_mul, ← πᵢ.integral_comp_comm hG_int]
    refine congrArg ((TauCeti.roundSphereVolume (n - 1))⁻¹ * ·)
      (setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_)
    change πᵢ ((hyperbolicGreenKernel n x y / (1 - ‖y‖ ^ 2) ^ n) • ψ y) = _
    rw [map_smul, smul_eq_mul, div_mul_eq_mul_div]; rfl
  rw [PiLp.sub_apply, hpi_P, hpi_G]
  refine hyperbolic_dirichlet_representation_scalar hn (πᵢ.contDiff.comp_contDiffOn hu_c2)
    (πᵢ.continuous.comp_continuousOn hu_cont) (fun ζ hζ ↦ congrArg (· i) (hbdy ζ hζ))
    (fun y hy ↦ by rw [← hpde y hy, hyperbolicVecLaplacian_apply]; rfl) ?_ hx
  refine hψ_int.mono' ?_ ?_
  · have hΔi : ContinuousOn (hyperbolicLaplacian (fun y ↦ u y i)) (ball 0 1) :=
      continuousOn_hyperbolicLaplacian (πᵢ.contDiff.comp_contDiffOn hu_c2)
    have hψi : ContinuousOn (fun y ↦ ψ y i) (ball 0 1) :=
      hΔi.congr fun y hy ↦ by rw [← hpde y hy, hyperbolicVecLaplacian_apply]
    exact (((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow (n - 1)).mul hψi.norm
      |>.div ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
      fun y hy ↦ pow_ne_zero n
        (show 1 - ‖y‖ ^ 2 ≠ 0 by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]))
      |>.aestronglyMeasurable measurableSet_ball
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg h1y.le _) (norm_nonneg _))
      (pow_nonneg h1y.le _))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (ψ y) i) (pow_nonneg h1y.le _)) (pow_nonneg h1y.le _)

end PoissonAndGreen

end Papers.arxiv_2410_01271
