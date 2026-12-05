module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.SlabPNModel
public import Papers.arxiv_2404_10159.ComplexHarmonicRecurrence

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Reduced 2D Plane-Parallel $P_N$ Model, Tables, and Spherical Harmonic Discrepancy Witnesses

Formalizes the 2D azimuthal-symmetry reduction (`appendix.tex:223-334`,
`\eqref{eq:rte_scale_Pn_2D_y_reduced}`), the $10 \times 10$ reduced $P_3$ flux tables `tab:B_1`
and `tab:B_3`, and the 2D / spherical harmonic Appendix A discrepancy witnesses of
`arXiv:2404.10159v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Azimuthal Symmetry & Reduced 2D $P_N$ Model**: parity law
   $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$, $\kappa = 0$ scalar reduction,
   `ReducedModeIdx N` of size $(N + 1)(N + 2)/2$, `reducedMatB1`, `reducedMatB3`, `reducedMatR`,
   symmetry of `reducedMatB3`, non-symmetry of `reducedMatB1`, and tables `tab:B_1`, `tab:B_3`.
2. **Appendix A Discrepancy Witnesses**: omitted $\sqrt{\cdot}$ in $Y_1^1$ (`appendix.tex:8`),
   restricted $\mu \in [0, 1]$ (`appendix.tex:191`), and missing $(-1)^\kappa$
   (`appendix.tex:262-264`).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

local notation "T2" => UnitAddTorus (Fin 2)

/-! ### Section 1: 2D Azimuthal Symmetry, Reduced $P_N$ System, and Tables $B^{(1)}, B^{(3)}$ -/

/-- Azimuthal evenness in $\varphi - \pi$ on $\mathbb{S}^2$:
$u(\theta, 2\pi - \varphi) = u(\theta, \varphi)$ for all $\theta \in [0, \pi]$ and $\varphi$. -/
def IsAzimuthalEven (u : S2 → ℝ) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ : ℝ,
    u (SphericalHarmonic.colatSpherePoint θ (2 * Real.pi - φ)) =
      u (SphericalHarmonic.colatSpherePoint θ φ)

lemma isAzimuthalEven_iff {u : S2 → ℝ} :
    IsAzimuthalEven u ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ : ℝ,
        u (SphericalHarmonic.colatSpherePoint θ (2 * Real.pi - φ)) =
          u (SphericalHarmonic.colatSpherePoint θ φ) := Iff.rfl

/-- Complex spherical harmonic moment $u_\ell^\kappa = \int_{\mathbb{S}^2} u(\boldsymbol{\omega})
Y_\ell^\kappa(\boldsymbol{\omega})\,\mathrm{d}\boldsymbol{\omega}$. -/
def complexSHMoment (u : S2 → ℝ) (ℓ : ℕ) (κ : ℤ) : ℂ :=
  ∫ ω : S2, (u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω ∂sphereMeas

lemma complexSHMoment_def (u : S2 → ℝ) (ℓ : ℕ) (κ : ℤ) :
    complexSHMoment u ℓ κ =
      ∫ ω : S2, (u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω ∂sphereMeas := by rfl

/-- Real part of `complexSHMoment`, matching the real moments of azimuthally even fluxes. -/
def realSHMoment (u : S2 → ℝ) (ℓ : ℕ) (κ : ℤ) : ℝ := (complexSHMoment u ℓ κ).re

lemma realSHMoment_def (u : S2 → ℝ) (ℓ : ℕ) (κ : ℤ) :
    realSHMoment u ℓ κ = (complexSHMoment u ℓ κ).re := by rfl

private lemma sphericalHarmonic_two_pi_sub (ℓ : ℕ) (κ : ℤ) (φ θ : ℝ) :
    SphericalHarmonic.sphericalHarmonic ℓ κ (2 * Real.pi - φ) θ =
      star (SphericalHarmonic.sphericalHarmonic ℓ κ φ θ) := by
  rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  have hper : Complex.exp (Complex.I * (κ : ℂ) * ((2 * Real.pi - φ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (κ : ℂ) * (φ : ℂ)) := by
    rw [show Complex.I * (κ : ℂ) * ((2 * Real.pi - φ : ℝ) : ℂ) =
        (κ : ℂ) * (2 * Real.pi * Complex.I) + (-Complex.I * (κ : ℂ) * (φ : ℂ)) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hper, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]

private lemma integrable_complexSHMoment_integrand {u : S2 → ℝ} (hu : Integrable u sphereMeas)
    (ℓ : ℕ) (κ : ℤ) :
    Integrable
      (fun ω : S2 ↦ (u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω) sphereMeas := by
  have huc : Integrable (fun ω : S2 ↦ (u ω : ℂ)) sphereMeas :=
    Complex.ofRealCLM.integrable_comp hu
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set S2)).exists_bound_of_continuousOn
    (SphericalHarmonic.sphereHarmonic3D ℓ κ).continuous.continuousOn
  refine (huc.norm.const_mul M).mono'
    (huc.aestronglyMeasurable.mul
      (SphericalHarmonic.sphereHarmonic3D ℓ κ).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM ω (Set.mem_univ ω)) (norm_nonneg _)

/-- For any integrable azimuthally even function $u : \mathbb{S}^2 \to \mathbb{R}$, every complex
spherical harmonic moment $u_\ell^\kappa$ is purely real (`im = 0`). -/
theorem complexSHMoment_im_eq_zero_of_isAzimuthalEven {u : S2 → ℝ} (hu : Integrable u sphereMeas)
    (heven : IsAzimuthalEven u) (ℓ : ℕ) (κ : ℤ) : (complexSHMoment u ℓ κ).im = 0 := by
  have hint := integrable_complexSHMoment_integrand hu ℓ κ
  have hint_star : Integrable (fun ω : S2 ↦
      star ((u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω)) sphereMeas :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hint
  rw [sphereMeas_def] at hint hint_star
  have hstar_eq : star (complexSHMoment u ℓ κ) = complexSHMoment u ℓ κ := by
    have hconj : star (complexSHMoment u ℓ κ) =
        ∫ ω : S2, star ((u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω) ∂sphereMeas :=
      (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (integrable_complexSHMoment_integrand hu ℓ κ)).symm
    rw [hconj, complexSHMoment_def, sphereMeas_def,
      SphericalHarmonic.integral_unitSphere3D hint_star,
      SphericalHarmonic.integral_unitSphere3D hint]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi)
      (fun φ ↦ (u (SphericalHarmonic.colatSpherePoint θ φ) : ℂ) *
        SphericalHarmonic.sphereHarmonic3D ℓ κ (SphericalHarmonic.colatSpherePoint θ φ))
      (2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine congrArg (· * (Real.sin θ : ℂ)) <| intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      isAzimuthalEven_iff.mp heven θ hθ φ,
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ κ hθ (2 * Real.pi - φ),
      SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ κ hθ φ, sphericalHarmonic_two_pi_sub]
  have him := congrArg Complex.im hstar_eq
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Conjugation/sign symmetry $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$ for azimuthally even
real fluxes. -/
theorem complexSHMoment_neg_of_isAzimuthalEven {u : S2 → ℝ} (hu : Integrable u sphereMeas)
    (heven : IsAzimuthalEven u) (ℓ : ℕ) (κ : ℤ) :
    complexSHMoment u ℓ (-κ) = (-1 : ℂ) ^ κ * complexSHMoment u ℓ κ := by
  have hint := integrable_complexSHMoment_integrand hu ℓ κ
  have hcongr : (fun ω : S2 ↦ (u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ (-κ) ω) =
      fun ω : S2 ↦ (-1 : ℂ) ^ κ *
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) ((u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω) := by
    ext ω
    have hsq : (-1 : ℂ) ^ κ * (-1 : ℂ) ^ κ = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    have h' : SphericalHarmonic.sphereHarmonic3D ℓ (-κ) ω =
        (-1 : ℂ) ^ κ * star (SphericalHarmonic.sphereHarmonic3D ℓ κ ω) := by
      linear_combination (-1 : ℂ) ^ κ * (SphericalHarmonic.star_sphereHarmonic3D ℓ κ ω).symm +
        SphericalHarmonic.sphereHarmonic3D ℓ (-κ) ω * hsq.symm
    change _ = (-1 : ℂ) ^ κ * star ((u ω : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ κ ω)
    rw [h', star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  rw [complexSHMoment_def, hcongr, MeasureTheory.integral_const_mul,
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint, ← complexSHMoment_def]
  have hstar_real : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (complexSHMoment u ℓ κ) =
      complexSHMoment u ℓ κ := by
    rw [Complex.ext_iff]
    exact ⟨rfl, by simp [complexSHMoment_im_eq_zero_of_isAzimuthalEven hu heven ℓ κ]⟩
  rw [hstar_real]

/-- Real moment symmetry $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$ for azimuthally even
fluxes. -/
theorem realSHMoment_neg_of_isAzimuthalEven {u : S2 → ℝ} (hu : Integrable u sphereMeas)
    (heven : IsAzimuthalEven u) (ℓ : ℕ) (κ : ℤ) :
    realSHMoment u ℓ (-κ) = (-1 : ℝ) ^ κ * realSHMoment u ℓ κ := by
  have h := congrArg Complex.re (complexSHMoment_neg_of_isAzimuthalEven hu heven ℓ κ)
  rw [← realSHMoment_def, show ((-1 : ℂ) ^ κ) = (((-1 : ℝ) ^ κ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← realSHMoment_def] at h; exact h

/-- Partial derivative $\partial_x v$ in the first coordinate of $\mathbb{T}^2$. -/
def pn2DDerivX (v : T2 → ℝ) (xz : T2) : ℝ := torusFDeriv v xz (EuclideanSpace.single 0 1)

lemma pn2DDerivX_def (v : T2 → ℝ) (xz : T2) :
    pn2DDerivX v xz = torusFDeriv v xz (EuclideanSpace.single 0 1) := by rfl

/-- Partial derivative $\partial_z v$ in the second coordinate of $\mathbb{T}^2$. -/
def pn2DDerivZ (v : T2 → ℝ) (xz : T2) : ℝ := torusFDeriv v xz (EuclideanSpace.single 1 1)

lemma pn2DDerivZ_def (v : T2 → ℝ) (xz : T2) :
    pn2DDerivZ v xz = torusFDeriv v xz (EuclideanSpace.single 1 1) := by rfl

private lemma pn2DDerivX_neg (v : T2 → ℝ) (xz : T2) :
    pn2DDerivX (fun p ↦ -v p) xz = -pn2DDerivX v xz := by
  rw [pn2DDerivX_def, pn2DDerivX_def, torusFDeriv_def, torusFDeriv_def,
    show (fun h : EuclideanSpace ℝ (Fin 2) ↦ -v (xz + toUnitAddTorus h)) =
      -fun h ↦ v (xz + toUnitAddTorus h) from rfl, fderiv_neg]; rfl

/-- Scalar $x$-flux operator at mode $(\ell, \kappa)$ in the full 2D $P_N$ scalar equation. -/
def pn2DScalarXFlux (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) : ℝ :=
  (1 / 2 : ℝ) *
    (-(if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ - 1| then 0 else
        coeffC (ℓ - 1) (κ - 1) * pn2DDerivX (u (ℓ - 1) (κ - 1)) xz) +
      (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ - 1| then 0 else
        coeffD (ℓ + 1) (κ - 1) * pn2DDerivX (u (ℓ + 1) (κ - 1)) xz) +
      (if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ + 1| then 0 else
        coeffE (ℓ - 1) (κ + 1) * pn2DDerivX (u (ℓ - 1) (κ + 1)) xz) -
      (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ + 1| then 0 else
        coeffF (ℓ + 1) (κ + 1) * pn2DDerivX (u (ℓ + 1) (κ + 1)) xz))

lemma pn2DScalarXFlux_def (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) :
    pn2DScalarXFlux N u ℓ κ xz = (1 / 2 : ℝ) *
      (-(if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ - 1| then 0 else
          coeffC (ℓ - 1) (κ - 1) * pn2DDerivX (u (ℓ - 1) (κ - 1)) xz) +
        (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ - 1| then 0 else
          coeffD (ℓ + 1) (κ - 1) * pn2DDerivX (u (ℓ + 1) (κ - 1)) xz) +
        (if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ + 1| then 0 else
          coeffE (ℓ - 1) (κ + 1) * pn2DDerivX (u (ℓ - 1) (κ + 1)) xz) -
        (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ + 1| then 0 else
          coeffF (ℓ + 1) (κ + 1) * pn2DDerivX (u (ℓ + 1) (κ + 1)) xz)) := by rfl

/-- Reduced $\kappa = 0$ scalar $x$-flux operator:
$E_{\ell-1}^1 \partial_x u_{\ell-1}^1 - F_{\ell+1}^1 \partial_x u_{\ell+1}^1$. -/
def pn2DReducedKappaZeroXFlux (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (xz : T2) : ℝ :=
  (if ℓ ≤ 1 then 0 else coeffE (ℓ - 1) 1 * pn2DDerivX (u (ℓ - 1) 1) xz) -
    (if N < ℓ + 1 then 0 else coeffF (ℓ + 1) 1 * pn2DDerivX (u (ℓ + 1) 1) xz)

lemma pn2DReducedKappaZeroXFlux_def (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (xz : T2) :
    pn2DReducedKappaZeroXFlux N u ℓ xz =
      (if ℓ ≤ 1 then 0 else coeffE (ℓ - 1) 1 * pn2DDerivX (u (ℓ - 1) 1) xz) -
        (if N < ℓ + 1 then 0 else coeffF (ℓ + 1) 1 * pn2DDerivX (u (ℓ + 1) 1) xz) := by rfl

/-- Scalar $z$-flux operator at mode $(\ell, \kappa)$ in the 2D $P_N$ equation. -/
def pn2DScalarZFlux (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) : ℝ :=
  (if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ| then 0 else coeffA (ℓ - 1) κ * pn2DDerivZ (u (ℓ - 1) κ) xz) +
  (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ| then 0 else coeffB (ℓ + 1) κ * pn2DDerivZ (u (ℓ + 1) κ) xz)

lemma pn2DScalarZFlux_def (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) :
    pn2DScalarZFlux N u ℓ κ xz =
      (if ℓ = 0 ∨ (ℓ : ℤ) - 1 < |κ| then 0 else coeffA (ℓ - 1) κ * pn2DDerivZ (u (ℓ - 1) κ) xz) +
      (if N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |κ| then 0 else
        coeffB (ℓ + 1) κ * pn2DDerivZ (u (ℓ + 1) κ) xz) := by rfl

/-- Substituting the true symmetry $u_\ell^{-1} = -u_\ell^1$ into the $\kappa = 0$ scalar $x$-flux
yields exactly the reduced $\kappa = 0$ flux `pn2DReducedKappaZeroXFlux`. -/
theorem pn2DScalarXFlux_kappa_zero_of_symm (N : ℕ) (u : ℕ → ℤ → T2 → ℝ)
    (hsym : ∀ m : ℕ, u m (-1) = fun p ↦ -u m 1 p) (ℓ : ℕ) (xz : T2) :
    pn2DScalarXFlux N u ℓ 0 xz = pn2DReducedKappaZeroXFlux N u ℓ xz := by
  rw [pn2DScalarXFlux_def, pn2DReducedKappaZeroXFlux_def]
  simp only [zero_sub, zero_add, abs_neg, abs_one, coeffC_neg, coeffD_neg, hsym, pn2DDerivX_neg,
    mul_neg]
  rcases ℓ with _ | _ | ℓ
  · by_cases hN : N < 1 <;> [simp [hN]; (simp [hN]; ring)]
  · by_cases hN : N < 2 <;> [simp [hN]; (simp [hN]; ring)]
  · have hc1 : ¬ (ℓ + 2 = 0 ∨ ((ℓ + 2 : ℕ) : ℤ) - 1 < 1) := by omega
    have hc2 : ¬ (((ℓ + 2 : ℕ) : ℤ) + 1 < 1) := by omega
    have hc3 : ¬ (ℓ + 2 ≤ 1) := by omega
    by_cases hN : N < ℓ + 2 + 1 <;>
      simp only [hc1, hc2, hc3, hN, true_or, or_self, ↓reduceIte] <;> ring

/-- Reduced nonnegative-order index set $\{(\ell, \kappa) \in \mathbb{N}^2 :
0 \le \kappa \le \ell \le N\}$ for the 2D plane-parallel $P_N$ system. -/
abbrev ReducedModeIdx (N : ℕ) : Type := { p : ℕ × ℕ // p.2 ≤ p.1 ∧ p.1 ≤ N }

/-- Canonical sigma equivalence between `ReducedModeIdx N` and pairs $(\ell, \kappa)$ with
$0 \le \kappa \le \ell \le N$. -/
def reducedModeSigmaEquiv (N : ℕ) :
    ReducedModeIdx N ≃ (ℓ : Fin (N + 1)) × Fin (ℓ.1 + 1) where
  toFun p := ⟨⟨p.1.1, Nat.lt_succ_of_le p.2.2⟩, ⟨p.1.2, Nat.lt_succ_of_le p.2.1⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), Nat.lt_succ_iff.mp q.2.2, Nat.lt_succ_iff.mp q.1.2⟩
  left_inv p := by rcases p with ⟨⟨ℓ, κ⟩, h1, h2⟩; rfl
  right_inv q := by rcases q with ⟨⟨ℓ, hℓ⟩, ⟨κ, hκ⟩⟩; rfl

lemma reducedModeSigmaEquiv_apply (N : ℕ) (p : ReducedModeIdx N) :
    reducedModeSigmaEquiv N p =
      ⟨⟨p.1.1, Nat.lt_succ_of_le p.2.2⟩, ⟨p.1.2, Nat.lt_succ_of_le p.2.1⟩⟩ := by rfl

instance instFintypeReducedModeIdx (N : ℕ) : Fintype (ReducedModeIdx N) :=
  Fintype.ofEquiv _ (reducedModeSigmaEquiv N).symm

/-- Exact reduced 2D $P_N$ dimension $\frac{(N + 1)(N + 2)}{2}$. -/
theorem card_reducedModeIdx (N : ℕ) :
    Fintype.card (ReducedModeIdx N) = (N + 1) * (N + 2) / 2 := by
  rw [Fintype.card_congr (reducedModeSigmaEquiv N), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction N with
  | zero => simp
  | succ M ih =>
    have hsum : (∑ i : Fin (M + 1 + 1), ((i : ℕ) + 1)) =
        (∑ i : Fin (M + 1), ((i : ℕ) + 1)) + (M + 2) := by simp [Fin.sum_univ_castSucc]
    rw [hsum, ih, show (M + 1 + 1) * (M + 1 + 2) = (M + 1) * (M + 2) + 2 * (M + 2) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]

/-- Reduced 2D $x$-direction flux matrix $\mathbf{B}^{(1)}$ on `ReducedModeIdx N`. -/
def reducedMatB1 (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  Matrix.of fun i j ↦ if i.1.2 = 0 then
    if j.1.2 = 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 1 else 0) -
      (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 1 else 0) else 0
  else ((if j.1.2 + 1 = i.1.2 then -(if j.1.1 + 1 = i.1.1 then coeffC j.1.1 j.1.2 else 0) +
        (if j.1.1 = i.1.1 + 1 then coeffD j.1.1 j.1.2 else 0) else 0) +
      (if j.1.2 = i.1.2 + 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 j.1.2 else 0) -
        (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 j.1.2 else 0) else 0)) / 2

lemma reducedMatB1_def (N : ℕ) :
    reducedMatB1 N = Matrix.of fun i j ↦ if i.1.2 = 0 then
      if j.1.2 = 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 1 else 0) -
        (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 1 else 0) else 0
    else ((if j.1.2 + 1 = i.1.2 then -(if j.1.1 + 1 = i.1.1 then coeffC j.1.1 j.1.2 else 0) +
          (if j.1.1 = i.1.1 + 1 then coeffD j.1.1 j.1.2 else 0) else 0) +
        (if j.1.2 = i.1.2 + 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 j.1.2 else 0) -
          (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 j.1.2 else 0) else 0)) / 2 := by rfl

lemma reducedMatB1_apply (N : ℕ) (i j : ReducedModeIdx N) :
    reducedMatB1 N i j = if i.1.2 = 0 then
      if j.1.2 = 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 1 else 0) -
        (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 1 else 0) else 0
    else ((if j.1.2 + 1 = i.1.2 then -(if j.1.1 + 1 = i.1.1 then coeffC j.1.1 j.1.2 else 0) +
          (if j.1.1 = i.1.1 + 1 then coeffD j.1.1 j.1.2 else 0) else 0) +
        (if j.1.2 = i.1.2 + 1 then (if j.1.1 + 1 = i.1.1 then coeffE j.1.1 j.1.2 else 0) -
          (if j.1.1 = i.1.1 + 1 then coeffF j.1.1 j.1.2 else 0) else 0)) / 2 := by rfl

/-- Reduced 2D $z$-direction flux matrix $\mathbf{B}^{(3)}$ on `ReducedModeIdx N`. -/
def reducedMatB3 (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  Matrix.of fun i j ↦ if i.1.2 = j.1.2 then
    (if j.1.1 + 1 = i.1.1 then coeffA j.1.1 j.1.2 else 0) +
      (if j.1.1 = i.1.1 + 1 then coeffB j.1.1 j.1.2 else 0) else 0

lemma reducedMatB3_def (N : ℕ) :
    reducedMatB3 N = Matrix.of fun i j ↦ if i.1.2 = j.1.2 then
      (if j.1.1 + 1 = i.1.1 then coeffA j.1.1 j.1.2 else 0) +
        (if j.1.1 = i.1.1 + 1 then coeffB j.1.1 j.1.2 else 0) else 0 := by rfl

lemma reducedMatB3_apply (N : ℕ) (i j : ReducedModeIdx N) :
    reducedMatB3 N i j = if i.1.2 = j.1.2 then
      (if j.1.1 + 1 = i.1.1 then coeffA j.1.1 j.1.2 else 0) +
        (if j.1.1 = i.1.1 + 1 then coeffB j.1.1 j.1.2 else 0) else 0 := by rfl

/-- Reduced 2D scattering projection matrix $\mathbf{R} = \mathrm{diag}(0, 1, \dots, 1)$ on
`ReducedModeIdx N`. -/
def reducedMatR (N : ℕ) : Matrix (ReducedModeIdx N) (ReducedModeIdx N) ℝ :=
  Matrix.diagonal fun i ↦ if i.1.1 = 0 ∧ i.1.2 = 0 then 0 else 1

lemma reducedMatR_def (N : ℕ) :
    reducedMatR N = Matrix.diagonal fun i ↦ if i.1.1 = 0 ∧ i.1.2 = 0 then 0 else 1 := by rfl

@[simp]
theorem reducedMatR_apply (N : ℕ) (i j : ReducedModeIdx N) :
    reducedMatR N i j =
      if i = j then (if i.1.1 = 0 ∧ i.1.2 = 0 then 0 else 1) else 0 := by
  simp [reducedMatR_def, Matrix.diagonal_apply]

/-- `reducedMatR N` is positive semidefinite. -/
theorem reducedMatR_posSemidef (N : ℕ) : (reducedMatR N).PosSemidef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [reducedMatR_def]
  exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- `reducedMatB3 N` is symmetric for every $N \in \mathbb{N}$. -/
theorem isSymm_reducedMatB3 (N : ℕ) : (reducedMatB3 N).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, reducedMatB3_apply, reducedMatB3_apply]
  by_cases hκ : j.1.2 = i.1.2
  · simp only [hκ, ↓reduceIte]
    by_cases h1 : i.1.1 + 1 = j.1.1
    · rw [← h1]; simp [show (i.1.1 + 1) + 1 ≠ i.1.1 by omega,
        show i.1.1 ≠ (i.1.1 + 1) + 1 by omega, coeffB_succ]
    · by_cases h2 : j.1.1 + 1 = i.1.1
      · rw [← h2]; simp [show (j.1.1 + 1) + 1 ≠ j.1.1 by omega,
          show j.1.1 ≠ (j.1.1 + 1) + 1 by omega, coeffB_succ]
      · simp [h1, h2, show j.1.1 ≠ i.1.1 + 1 by omega, show i.1.1 ≠ j.1.1 + 1 by omega]
  · simp [hκ, show i.1.2 ≠ j.1.2 from fun h ↦ hκ h.symm]

/-- `reducedMatB1 N` fails symmetry for every $N \ge 1$. -/
theorem not_isSymm_reducedMatB1 {N : ℕ} (hN : 1 ≤ N) : ¬ (reducedMatB1 N).IsSymm := by
  intro hsymm
  have hij := congrArg (fun M ↦ M ⟨(0, 0), le_rfl, Nat.zero_le N⟩ ⟨(1, 1), le_rfl, hN⟩) hsymm.eq
  simp only [Matrix.transpose_apply, reducedMatB1_apply] at hij
  norm_num at hij
  rw [coeffF_def, coeffC_def] at hij
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Int.cast_one, Nat.cast_zero, Int.cast_zero,
    zero_add] at hij
  norm_num at hij
  have hpos : 0 < Real.sqrt 2 / Real.sqrt 3 := by positivity
  linarith

/-- Reduced 2D plane-parallel $P_N$ system:
$\mathbf{B}^{(1)}\partial_x \mathbf{v} + \mathbf{B}^{(3)}\partial_z \mathbf{v} +
\varepsilon\sigma_{\mathrm{a}}\mathbf{v} +
(\sigma_{\mathrm{t}}/\varepsilon - \varepsilon\sigma_{\mathrm{a}})\mathbf{R}\mathbf{v} =
\varepsilon \mathbf{f}$. -/
def IsReduced2DPNSolution (N : ℕ) (ε : ℝ) (σ_t σ_a : T2 → ℝ)
    (f v : T2 → ReducedModeIdx N → ℝ) : Prop :=
  ∀ xz : T2, (reducedMatB1 N).mulVec (fun j ↦ pn2DDerivX (fun p ↦ v p j) xz) +
    (reducedMatB3 N).mulVec (fun j ↦ pn2DDerivZ (fun p ↦ v p j) xz) +
    (ε * σ_a xz) • v xz + (σ_t xz / ε - ε * σ_a xz) • (reducedMatR N).mulVec (v xz) = ε • f xz

lemma isReduced2DPNSolution_iff {N : ℕ} {ε : ℝ} {σ_t σ_a : T2 → ℝ}
    {f v : T2 → ReducedModeIdx N → ℝ} :
    IsReduced2DPNSolution N ε σ_t σ_a f v ↔ ∀ xz : T2,
      (reducedMatB1 N).mulVec (fun j ↦ pn2DDerivX (fun p ↦ v p j) xz) +
        (reducedMatB3 N).mulVec (fun j ↦ pn2DDerivZ (fun p ↦ v p j) xz) +
        (ε * σ_a xz) • v xz + (σ_t xz / ε - ε * σ_a xz) • (reducedMatR N).mulVec (v xz) =
          ε • f xz := Iff.rfl

/-- Extension of `v : T2 → ReducedModeIdx N → ℝ` to all $(\ell, \kappa) \in \mathbb{N} \times
\mathbb{Z}$ via $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$ and truncation outside
$0 \le \ell \le N$, $|\kappa| \le \ell$. -/
def extendReducedMoments (N : ℕ) (v : T2 → ReducedModeIdx N → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) : ℝ :=
  if hℓ : ℓ ≤ N then if hκ : |κ| ≤ (ℓ : ℤ) then
    (if 0 ≤ κ then 1 else (-1 : ℝ) ^ κ) * v xz ⟨(ℓ, κ.natAbs),
      by have := le_abs_self κ; have := abs_le.mp hκ; omega, hℓ⟩ else 0 else 0

lemma extendReducedMoments_def (N : ℕ) (v : T2 → ReducedModeIdx N → ℝ) (ℓ : ℕ) (κ : ℤ) (xz : T2) :
    extendReducedMoments N v ℓ κ xz = if hℓ : ℓ ≤ N then if hκ : |κ| ≤ (ℓ : ℤ) then
      (if 0 ≤ κ then 1 else (-1 : ℝ) ^ κ) * v xz ⟨(ℓ, κ.natAbs),
        by have := le_abs_self κ; have := abs_le.mp hκ; omega, hℓ⟩ else 0 else 0 := by rfl

private lemma extendReducedMoments_of_nonneg {N : ℕ} (v : T2 → ReducedModeIdx N → ℝ)
    {ℓ κ : ℕ} (hκ : κ ≤ ℓ) (hℓ : ℓ ≤ N) :
    (fun xz ↦ extendReducedMoments N v ℓ (κ : ℤ) xz) = fun xz ↦ v xz ⟨(ℓ, κ), hκ, hℓ⟩ := by
  ext xz
  simp [extendReducedMoments_def, hℓ, hκ, Int.natAbs_natCast]

private lemma sum_reducedMode_eq {N : ℕ} (ℓ' κ' : ℕ) (c : ℝ)
    (v : T2 → ReducedModeIdx N → ℝ) (D : (T2 → ℝ) → T2 → ℝ) (xz : T2) :
    (∑ j : ReducedModeIdx N,
        if j.1.1 = ℓ' ∧ j.1.2 = κ' then c * D (fun p ↦ v p j) xz else 0) =
      if κ' ≤ ℓ' ∧ ℓ' ≤ N then c * D (extendReducedMoments N v ℓ' (κ' : ℤ)) xz else 0 := by
  by_cases h : κ' ≤ ℓ' ∧ ℓ' ≤ N
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, Finset.sum_eq_single ⟨(ℓ', κ'), h.1, h.2⟩]
    · simp only [and_self, ↓reduceIte, extendReducedMoments_of_nonneg v h.1 h.2]
    · intro j _ hne; rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩
      exact absurd (Subtype.ext (Prod.ext h1 h2)) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact absurd ⟨j.2.1, j.2.2⟩ h

private lemma sum_reducedMode_pred_eq {N : ℕ} (ℓ κ' : ℕ) (c : ℝ)
    (v : T2 → ReducedModeIdx N → ℝ) (D : (T2 → ℝ) → T2 → ℝ) (xz : T2) :
    (∑ j : ReducedModeIdx N,
        if j.1.1 + 1 = ℓ ∧ j.1.2 = κ' then c * D (fun p ↦ v p j) xz else 0) =
      if ℓ ≠ 0 ∧ κ' ≤ ℓ - 1 ∧ ℓ - 1 ≤ N then
        c * D (extendReducedMoments N v (ℓ - 1) (κ' : ℤ)) xz else 0 := by
  rcases ℓ with _ | ℓ
  · simp [Nat.add_eq_zero_iff]
  · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      Nat.add_sub_cancel, true_and, Nat.add_right_cancel_iff]
    exact sum_reducedMode_eq ℓ κ' c v D xz

private lemma reducedMatB3_mulVec_apply {N : ℕ} (v : T2 → ReducedModeIdx N → ℝ)
    (xz : T2) (i : ReducedModeIdx N) :
    (reducedMatB3 N).mulVec (fun j ↦ pn2DDerivZ (fun p ↦ v p j) xz) i =
      pn2DScalarZFlux N (extendReducedMoments N v) i.1.1 (i.1.2 : ℤ) xz := by
  rcases i with ⟨⟨ℓ, κ⟩, hκℓ, hℓN⟩
  simp only [Matrix.mulVec, dotProduct, pn2DScalarZFlux_def]
  have hrew : (∑ j : ReducedModeIdx N,
      reducedMatB3 N ⟨(ℓ, κ), hκℓ, hℓN⟩ j * pn2DDerivZ (fun p ↦ v p j) xz) =
      (∑ j : ReducedModeIdx N, if j.1.1 + 1 = ℓ ∧ j.1.2 = κ then
        coeffA (ℓ - 1) κ * pn2DDerivZ (fun p ↦ v p j) xz else 0) +
      (∑ j : ReducedModeIdx N, if j.1.1 = ℓ + 1 ∧ j.1.2 = κ then
        coeffB (ℓ + 1) κ * pn2DDerivZ (fun p ↦ v p j) xz else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reducedMatB3_apply]
    by_cases hκ : κ = j.1.2
    · subst hκ; simp only [↓reduceIte, add_mul, and_true]; congr 1
      · by_cases h1 : j.1.1 + 1 = ℓ
        · simp only [h1, ↓reduceIte]; rw [← h1, Nat.add_sub_cancel]
        · simp only [h1, ↓reduceIte, zero_mul]
      · by_cases h2 : j.1.1 = ℓ + 1 <;> simp [h2]
    · simp only [hκ, show j.1.2 ≠ κ from fun h ↦ hκ h.symm, and_false, ↓reduceIte, zero_mul,
        add_zero]
  rw [hrew, sum_reducedMode_pred_eq, sum_reducedMode_eq]
  have hc1 : (ℓ ≠ 0 ∧ κ ≤ ℓ - 1 ∧ ℓ - 1 ≤ N) ↔ ¬(ℓ = 0 ∨ (ℓ : ℤ) - 1 < |(κ : ℤ)|) := by
    rw [abs_of_nonneg (Int.natCast_nonneg κ)]; omega
  have hc2 : (κ ≤ ℓ + 1 ∧ ℓ + 1 ≤ N) ↔ ¬(N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < |(κ : ℤ)|) := by
    rw [abs_of_nonneg (Int.natCast_nonneg κ)]; omega
  simp only [hc1, hc2, ite_not]

private lemma reducedMatB1_mulVec_apply {N : ℕ} (v : T2 → ReducedModeIdx N → ℝ)
    (xz : T2) (i : ReducedModeIdx N) :
    (reducedMatB1 N).mulVec (fun j ↦ pn2DDerivX (fun p ↦ v p j) xz) i =
      if i.1.2 = 0 then pn2DReducedKappaZeroXFlux N (extendReducedMoments N v) i.1.1 xz
      else pn2DScalarXFlux N (extendReducedMoments N v) i.1.1 (i.1.2 : ℤ) xz := by
  rcases i with ⟨⟨ℓ, κ⟩, hκℓ, hℓN⟩
  simp only [Matrix.mulVec, dotProduct]
  by_cases hκ0 : κ = 0
  · subst hκ0
    simp only [↓reduceIte, pn2DReducedKappaZeroXFlux_def]
    have hrew : (∑ j : ReducedModeIdx N,
        reducedMatB1 N ⟨(ℓ, 0), hκℓ, hℓN⟩ j * pn2DDerivX (fun p ↦ v p j) xz) =
        (∑ j : ReducedModeIdx N, if j.1.1 + 1 = ℓ ∧ j.1.2 = 1 then
          coeffE (ℓ - 1) 1 * pn2DDerivX (fun p ↦ v p j) xz else 0) -
        (∑ j : ReducedModeIdx N, if j.1.1 = ℓ + 1 ∧ j.1.2 = 1 then
          coeffF (ℓ + 1) 1 * pn2DDerivX (fun p ↦ v p j) xz else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reducedMatB1_apply]
      by_cases hj : j.1.2 = 1
      · simp only [hj, ↓reduceIte, sub_mul, and_true]; congr 1
        · by_cases h1 : j.1.1 + 1 = ℓ
          · simp only [h1, ↓reduceIte]; rw [← h1, Nat.add_sub_cancel]
          · simp only [h1, ↓reduceIte, zero_mul]
        · by_cases h2 : j.1.1 = ℓ + 1 <;> simp [h2]
      · simp only [hj, and_false, ↓reduceIte, zero_mul, sub_zero]
    rw [hrew, sum_reducedMode_pred_eq, sum_reducedMode_eq]
    have hc1 : (ℓ ≠ 0 ∧ 1 ≤ ℓ - 1 ∧ ℓ - 1 ≤ N) ↔ ¬(ℓ ≤ 1) := by omega
    have hc2 : (1 ≤ ℓ + 1 ∧ ℓ + 1 ≤ N) ↔ ¬(N < ℓ + 1) := by omega
    simp only [hc1, hc2, ite_not, Nat.cast_one]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, κ = k + 1 := ⟨κ - 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pn2DScalarXFlux_def]
    have hrew : (∑ j : ReducedModeIdx N,
        reducedMatB1 N ⟨(ℓ, k + 1), hκℓ, hℓN⟩ j * pn2DDerivX (fun p ↦ v p j) xz) =
        (1 / 2 : ℝ) * (-(∑ j : ReducedModeIdx N, if j.1.1 + 1 = ℓ ∧ j.1.2 = k then
            coeffC (ℓ - 1) k * pn2DDerivX (fun p ↦ v p j) xz else 0) +
          (∑ j : ReducedModeIdx N, if j.1.1 = ℓ + 1 ∧ j.1.2 = k then
            coeffD (ℓ + 1) k * pn2DDerivX (fun p ↦ v p j) xz else 0) +
          (∑ j : ReducedModeIdx N, if j.1.1 + 1 = ℓ ∧ j.1.2 = k + 2 then
            coeffE (ℓ - 1) (k + 2) * pn2DDerivX (fun p ↦ v p j) xz else 0) -
          (∑ j : ReducedModeIdx N, if j.1.1 = ℓ + 1 ∧ j.1.2 = k + 2 then
            coeffF (ℓ + 1) (k + 2) * pn2DDerivX (fun p ↦ v p j) xz else 0)) := by
      rw [mul_sub, mul_add, mul_add, mul_neg]; simp_rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reducedMatB1_apply]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hc1 : j.1.2 = k
      · rw [hc1]; simp only [show k ≠ k + 1 + 1 by omega, ↓reduceIte]
        by_cases h1 : j.1.1 + 1 = ℓ
        · simp [h1, show j.1.1 ≠ ℓ + 1 by omega, show ℓ - 1 = j.1.1 by omega]; ring
        · by_cases h2 : j.1.1 = ℓ + 1
          · simp only [h1, ↓reduceIte]; simp [h2]; ring
          · simp [h1, h2]
      · by_cases hc2 : j.1.2 = k + 2
        · rw [hc2]
          by_cases h1 : j.1.1 + 1 = ℓ
          · simp [h1, show j.1.1 ≠ ℓ + 1 by omega, show ℓ - 1 = j.1.1 by omega]; ring
          · by_cases h2 : j.1.1 = ℓ + 1
            · simp only [h1, ↓reduceIte]; simp [h2]; ring
            · simp [h1, h2]
        · simp [hc1, hc2]
    rw [hrew, sum_reducedMode_pred_eq, sum_reducedMode_eq, sum_reducedMode_pred_eq,
      sum_reducedMode_eq]
    rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring,
      show (((k + 1 : ℕ) : ℤ) + 1) = (k : ℤ) + 2 by push_cast; ring,
      show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring,
      abs_of_nonneg (Int.natCast_nonneg k), abs_of_nonneg (by positivity)]
    have hc1 : (ℓ ≠ 0 ∧ k ≤ ℓ - 1 ∧ ℓ - 1 ≤ N) ↔ ¬(ℓ = 0 ∨ (ℓ : ℤ) - 1 < (k : ℤ)) := by omega
    have hc2 : (k ≤ ℓ + 1 ∧ ℓ + 1 ≤ N) ↔ ¬(N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < (k : ℤ)) := by omega
    simp only [hc1, hc2, show (ℓ ≠ 0 ∧ k + 2 ≤ ℓ - 1 ∧ ℓ - 1 ≤ N) ↔
        ¬(ℓ = 0 ∨ (ℓ : ℤ) - 1 < (k : ℤ) + 2) by omega,
      show (k + 2 ≤ ℓ + 1 ∧ ℓ + 1 ≤ N) ↔ ¬(N < ℓ + 1 ∨ (ℓ : ℤ) + 1 < (k : ℤ) + 2) by omega,
      ite_not]

/-- Exact componentwise equivalence between `IsReduced2DPNSolution` and the coupled reduced
$\kappa = 0$ and $\kappa > 0$ scalar 2D $P_N$ equations. -/
theorem isReduced2DPNSolution_iff_scalar {N : ℕ} {ε : ℝ} {σ_t σ_a : T2 → ℝ}
    {f v : T2 → ReducedModeIdx N → ℝ} :
    IsReduced2DPNSolution N ε σ_t σ_a f v ↔
      ∀ (xz : T2) (i : ReducedModeIdx N),
        let u := extendReducedMoments N v
        (if i.1.2 = 0 then pn2DReducedKappaZeroXFlux N u i.1.1 xz
         else pn2DScalarXFlux N u i.1.1 (i.1.2 : ℤ) xz) +
            pn2DScalarZFlux N u i.1.1 (i.1.2 : ℤ) xz + (ε * σ_a xz) * v xz i +
            (σ_t xz / ε - ε * σ_a xz) * (if i.1.1 = 0 ∧ i.1.2 = 0 then 0 else 1) * v xz i =
          ε * f xz i := by
  rw [isReduced2DPNSolution_iff]
  refine ⟨fun h xz i ↦ ?_, fun h xz ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun (h xz) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [reducedMatB1_mulVec_apply, reducedMatB3_mulVec_apply, reducedMatR_def,
      Matrix.mulVec_diagonal] at hi
    simp only [← mul_assoc] at hi; exact hi
  · have hi := h xz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [reducedMatB1_mulVec_apply, reducedMatB3_mulVec_apply, reducedMatR_def,
      Matrix.mulVec_diagonal]
    simp only [← mul_assoc]; exact hi

/-- Canonical 10-element block ordering `[(0,0), (1,0), (2,0), (3,0), (1,1), (2,1), (3,1),
(2,2), (3,2), (3,3)]` for the reduced 2D $P_3$ unknowns (`0`-indexed `Fin 10`, matching
`1`-indexed rows/columns `1..10` of Tables `tab:B_1` and `tab:B_3`). -/
def p3ModeIdx : Fin 10 → ReducedModeIdx 3
  | ⟨0, _⟩ => ⟨(0, 0), by norm_num, by norm_num⟩
  | ⟨1, _⟩ => ⟨(1, 0), by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨(2, 0), by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⟨(3, 0), by norm_num, by norm_num⟩
  | ⟨4, _⟩ => ⟨(1, 1), by norm_num, by norm_num⟩
  | ⟨5, _⟩ => ⟨(2, 1), by norm_num, by norm_num⟩
  | ⟨6, _⟩ => ⟨(3, 1), by norm_num, by norm_num⟩
  | ⟨7, _⟩ => ⟨(2, 2), by norm_num, by norm_num⟩
  | ⟨8, _⟩ => ⟨(3, 2), by norm_num, by norm_num⟩
  | ⟨9, _⟩ => ⟨(3, 3), by norm_num, by norm_num⟩

/-- `p3ModeIdx` is a bijection onto `ReducedModeIdx 3`. -/
theorem p3ModeIdx_bijective : Function.Bijective p3ModeIdx :=
  (Fintype.bijective_iff_injective_and_card p3ModeIdx).mpr
    ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [p3ModeIdx, Subtype.mk.injEq],
      by rw [Fintype.card_fin, card_reducedModeIdx]⟩

/-- Sparse table of nonzero entries for the $10 \times 10$ reduced 2D $P_3$ matrix
$\mathbf{B}^{(1)}$ (`0`-indexed). -/
def tabB1Entry (i j : Fin 10) : ℝ :=
  if (i, j) = (0, 4) then -coeffF 1 1 else if (i, j) = (1, 5) then -coeffF 2 1
  else if (i, j) = (2, 4) then coeffE 1 1 else if (i, j) = (2, 6) then -coeffF 3 1
  else if (i, j) = (3, 5) then coeffE 2 1 else if (i, j) = (4, 0) then -coeffC 0 0 / 2
  else if (i, j) = (4, 2) then coeffD 2 0 / 2 else if (i, j) = (4, 7) then -coeffF 2 2 / 2
  else if (i, j) = (5, 1) then -coeffC 1 0 / 2 else if (i, j) = (5, 3) then coeffD 3 0 / 2
  else if (i, j) = (5, 8) then -coeffF 3 2 / 2 else if (i, j) = (6, 2) then -coeffC 2 0 / 2
  else if (i, j) = (6, 7) then coeffE 2 2 / 2 else if (i, j) = (7, 4) then -coeffC 1 1 / 2
  else if (i, j) = (7, 6) then coeffD 3 1 / 2 else if (i, j) = (7, 9) then -coeffF 3 3 / 2
  else if (i, j) = (8, 5) then -coeffC 2 1 / 2 else if (i, j) = (9, 7) then -coeffC 2 2 / 2
  else 0

lemma tabB1Entry_def (i j : Fin 10) :
    tabB1Entry i j =
      if (i, j) = (0, 4) then -coeffF 1 1 else if (i, j) = (1, 5) then -coeffF 2 1
      else if (i, j) = (2, 4) then coeffE 1 1 else if (i, j) = (2, 6) then -coeffF 3 1
      else if (i, j) = (3, 5) then coeffE 2 1 else if (i, j) = (4, 0) then -coeffC 0 0 / 2
      else if (i, j) = (4, 2) then coeffD 2 0 / 2 else if (i, j) = (4, 7) then -coeffF 2 2 / 2
      else if (i, j) = (5, 1) then -coeffC 1 0 / 2 else if (i, j) = (5, 3) then coeffD 3 0 / 2
      else if (i, j) = (5, 8) then -coeffF 3 2 / 2 else if (i, j) = (6, 2) then -coeffC 2 0 / 2
      else if (i, j) = (6, 7) then coeffE 2 2 / 2 else if (i, j) = (7, 4) then -coeffC 1 1 / 2
      else if (i, j) = (7, 6) then coeffD 3 1 / 2 else if (i, j) = (7, 9) then -coeffF 3 3 / 2
      else if (i, j) = (8, 5) then -coeffC 2 1 / 2 else if (i, j) = (9, 7) then -coeffC 2 2 / 2
      else 0 := by rfl

/-- Sparse table of nonzero entries for the $10 \times 10$ reduced 2D $P_3$ matrix
$\mathbf{B}^{(3)}$ (`0`-indexed). -/
def tabB3Entry (i j : Fin 10) : ℝ :=
  if (i, j) = (0, 1) then coeffB 1 0 else if (i, j) = (1, 0) then coeffA 0 0
  else if (i, j) = (1, 2) then coeffB 2 0 else if (i, j) = (2, 1) then coeffA 1 0
  else if (i, j) = (2, 3) then coeffB 3 0 else if (i, j) = (3, 2) then coeffA 2 0
  else if (i, j) = (4, 5) then coeffB 2 1 else if (i, j) = (5, 4) then coeffA 1 1
  else if (i, j) = (5, 6) then coeffB 3 1 else if (i, j) = (6, 5) then coeffA 2 1
  else if (i, j) = (7, 8) then coeffB 3 2 else if (i, j) = (8, 7) then coeffA 2 2
  else 0

lemma tabB3Entry_def (i j : Fin 10) :
    tabB3Entry i j =
      if (i, j) = (0, 1) then coeffB 1 0 else if (i, j) = (1, 0) then coeffA 0 0
      else if (i, j) = (1, 2) then coeffB 2 0 else if (i, j) = (2, 1) then coeffA 1 0
      else if (i, j) = (2, 3) then coeffB 3 0 else if (i, j) = (3, 2) then coeffA 2 0
      else if (i, j) = (4, 5) then coeffB 2 1 else if (i, j) = (5, 4) then coeffA 1 1
      else if (i, j) = (5, 6) then coeffB 3 1 else if (i, j) = (6, 5) then coeffA 2 1
      else if (i, j) = (7, 8) then coeffB 3 2 else if (i, j) = (8, 7) then coeffA 2 2
      else 0 := by rfl

/-- Complete entrywise verification that `reducedMatB1 3` under `p3ModeIdx` matches all 100
entries of `tab:B_1`. -/
theorem reducedMatB1_three_table (i j : Fin 10) :
    reducedMatB1 3 (p3ModeIdx i) (p3ModeIdx j) = tabB1Entry i j := by
  rw [reducedMatB1_apply, tabB1Entry_def]
  fin_cases i <;> fin_cases j <;> simp [p3ModeIdx]

/-- Complete entrywise verification that `reducedMatB3 3` under `p3ModeIdx` matches all 100
entries of `tab:B_3`. -/
theorem reducedMatB3_three_table (i j : Fin 10) :
    reducedMatB3 3 (p3ModeIdx i) (p3ModeIdx j) = tabB3Entry i j := by
  rw [reducedMatB3_apply, tabB3Entry_def]
  fin_cases i <;> fin_cases j <;> simp [p3ModeIdx]

/-! ### Section 2: Formal Discrepancy Witnesses for Appendix A -/

/-- Literal complex spherical harmonic formula omitting the square root around
$(\ell - \kappa)! / (\ell + \kappa)!$. -/
def literalAppendixAY (ℓ : ℕ) (κ : ℤ) (φ θ : ℝ) : ℂ :=
  ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * (((ℓ : ℤ) - κ).toNat.factorial : ℝ) /
      (((ℓ : ℤ) + κ).toNat.factorial : ℝ) * Real.assocLegendre ℓ κ (Real.cos θ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (κ : ℂ) * (φ : ℂ))

lemma literalAppendixAY_def (ℓ : ℕ) (κ : ℤ) (φ θ : ℝ) :
    literalAppendixAY ℓ κ φ θ =
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) * (((ℓ : ℤ) - κ).toNat.factorial : ℝ) /
          (((ℓ : ℤ) + κ).toNat.factorial : ℝ) * Real.assocLegendre ℓ κ (Real.cos θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (κ : ℂ) * (φ : ℂ)) := by rfl

/-- Discrepancy witness (Appendix A): without the square root around the factorial ratio, the
literal $Y_1^1$ fails $L^2(\mathbb{S}^2)$ normalization, having squared norm $1 / 2 \neq 1$. -/
theorem literalAppendixA_Y11_norm_ne_one :
    SphericalHarmonic.sphericalInner (literalAppendixAY 1 1) (literalAppendixAY 1 1) =
        (1 / 2 : ℂ) ∧
      SphericalHarmonic.sphericalInner (literalAppendixAY 1 1) (literalAppendixAY 1 1) ≠ 1 := by
  have hrel (φ θ : ℝ) : literalAppendixAY 1 1 φ θ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * SphericalHarmonic.sphericalHarmonic 1 1 φ θ := by
    have hcoeff : Real.sqrt ((2 + 1) / (4 * Real.pi)) / 2 =
        (1 / Real.sqrt 2) * Real.sqrt ((2 + 1) / (4 * Real.pi * 2)) := by
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show Real.sqrt ((2 + 1) / (4 * Real.pi)) / 2 =
            Real.sqrt (1 / 4) * Real.sqrt ((2 + 1) / (4 * Real.pi)) by rw [← hhalf]; ring,
        ← Real.sqrt_mul (by norm_num), show (1 / 4) * ((2 + 1) / (4 * Real.pi)) =
          (1 / 2) * ((2 + 1) / (4 * Real.pi * 2)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one 2, Real.sqrt_one]
    rw [literalAppendixAY_def, SphericalHarmonic.sphericalHarmonic_def,
      SphericalHarmonic.normFactor_of_abs_le (by norm_num : |(1 : ℤ)| ≤ 1)]
    simp only [Nat.cast_one, Int.cast_one, mul_one]
    rw [show ((1 : ℤ) - 1).toNat.factorial = 1 by decide,
      show ((1 : ℤ) + 1).toNat.factorial = 2 by decide]
    simp only [Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [Complex.ofReal_mul, hcoeff]; simp only [Complex.ofReal_mul]; ring
  have hinner : SphericalHarmonic.sphericalInner (literalAppendixAY 1 1) (literalAppendixAY 1 1) =
      (1 / 2 : ℂ) := by
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
        Real.mul_self_sqrt (by norm_num)]; norm_num
    have hterm (φ θ : ℝ) : literalAppendixAY 1 1 φ θ * star (literalAppendixAY 1 1 φ θ) =
        (1 / 2 : ℂ) * (SphericalHarmonic.sphericalHarmonic 1 1 φ θ *
          star (SphericalHarmonic.sphericalHarmonic 1 1 φ θ)) := by
      rw [hrel φ θ, star_mul']
      linear_combination (SphericalHarmonic.sphericalHarmonic 1 1 φ θ *
        star (SphericalHarmonic.sphericalHarmonic 1 1 φ θ)) * hsq
    rw [SphericalHarmonic.sphericalInner_def]
    simp_rw [hterm, intervalIntegral.integral_const_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, ← SphericalHarmonic.sphericalInner_def,
      SphericalHarmonic.sphericalInner_sphericalHarmonic_self (n := 1) (m := 1) (by norm_num),
      mul_one]
  exact ⟨hinner, by rw [hinner]; norm_num⟩

/-- Discrepancy witness (Appendix A): $\mu = \cos\theta$ reaches $-1$ at $\theta = \pi$,
so $\mu \notin [0, 1]$, whereas $\cos\theta \in [-1, 1]$ holds on all of $[0, \pi]$. -/
theorem literalAppendixA_mu_range_false :
    Real.cos Real.pi ∉ Set.Icc (0 : ℝ) 1 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by rw [Real.cos_pi, Set.mem_Icc]; norm_num,
    fun θ _ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩⟩

/-- Discrepancy witness (Appendix A):
(1) the azimuthally even real function $u(\boldsymbol{\omega}) = \omega_0$ satisfies
$u_1^{-1} = -u_1^1 \neq u_1^1$;
(2) imposing the literal identity $u_\ell^{-1} = u_\ell^1$ annihilates the $\partial_x$ terms of
the $\kappa = 0$ scalar equation, contradicting the nonzero entries $(0, 4) = -F_1^1$ and
$(2, 4) = E_1^1$ of `tab:B_1`. -/
theorem literalAppendixA_symm_sign_missing :
    let u₀ : S2 → ℝ := fun ω ↦ (ω : E3) 0
    (IsAzimuthalEven u₀ ∧
      complexSHMoment u₀ 1 1 = -((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) ∧
      complexSHMoment u₀ 1 (-1) = ((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) ∧
      complexSHMoment u₀ 1 (-1) ≠ complexSHMoment u₀ 1 1) ∧
    (∀ (N : ℕ) (u : ℕ → ℤ → T2 → ℝ) (ℓ : ℕ) (xz : T2),
      (∀ m : ℕ, u m (-1) = u m 1) → pn2DScalarXFlux N u ℓ 0 xz = 0) ∧
    (reducedMatB1 3 (p3ModeIdx 0) (p3ModeIdx 4) ≠ 0 ∧
      reducedMatB1 3 (p3ModeIdx 2) (p3ModeIdx 4) ≠ 0) := by
  intro u₀
  have heven : IsAzimuthalEven u₀ := fun θ _ φ ↦ by
    simp only [u₀, SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_zero,
      one_mul, Real.cos_two_pi_sub]
  have hu0_eq (ω : S2) : ((u₀ ω : ℝ) : ℂ) = ((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) *
      (-SphericalHarmonic.sphereHarmonic3D 1 1 ω +
        SphericalHarmonic.sphereHarmonic3D 1 (-1) ω) := by
    have hrec := coordZero_mul_sphereHarmonic3D 0 0 (by simp) ω
    have hY00 : SphericalHarmonic.sphereHarmonic3D 0 0 ω =
        ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) := by
      obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
      rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 0 0 hθ φ,
        SphericalHarmonic.sphericalHarmonic_zero_right]; simp
    rw [hY00, show coeffC 0 0 = Real.sqrt (2 / 3) by rw [coeffC_def]; norm_num,
      show coeffE 0 0 = Real.sqrt (2 / 3) by rw [coeffE_def]; norm_num,
      coeffD_zero, coeffF_zero] at hrec
    simp only [zero_add, zero_sub, Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at hrec
    have h1 : (Real.sqrt (4 * Real.pi) : ℂ) *
        ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_pos.mpr (by positivity)).ne',
        Complex.ofReal_one]
    have h2 : (1 / 2 : ℂ) * (Real.sqrt (4 * Real.pi) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) =
        ((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]; congr 1
      rw [mul_assoc, ← Real.sqrt_mul (by positivity),
        show 4 * Real.pi * (2 / 3) = 2 ^ 2 * (2 * Real.pi / 3) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
    have hmul := congrArg (fun z : ℂ ↦ (Real.sqrt (4 * Real.pi) : ℂ) * z) hrec
    rw [show ((u₀ ω : ℝ) : ℂ) = (Real.sqrt (4 * Real.pi) : ℂ) * (((u₀ ω : ℝ) : ℂ) *
        ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ)) by
        linear_combination -((u₀ ω : ℝ) : ℂ) * h1, hmul]
    linear_combination (-SphericalHarmonic.sphereHarmonic3D 1 1 ω +
      SphericalHarmonic.sphereHarmonic3D 1 (-1) ω) * h2
  have hint_prod (m₁ m₂ : ℤ) (hm1 : |m₁| ≤ (1 : ℤ)) (hm2 : |m₂| ≤ (1 : ℤ)) :
      ∫ ω : S2, SphericalHarmonic.sphereHarmonic3D 1 m₁ ω *
          SphericalHarmonic.sphereHarmonic3D 1 m₂ ω ∂sphereMeas =
        (-1 : ℂ) ^ m₁ * if m₁ = -m₂ then 1 else 0 := by
    have hrew (ω : S2) : SphericalHarmonic.sphereHarmonic3D 1 m₁ ω *
          SphericalHarmonic.sphereHarmonic3D 1 m₂ ω =
        (-1 : ℂ) ^ m₁ * (SphericalHarmonic.sphereHarmonic3D 1 m₂ ω *
          star (SphericalHarmonic.sphereHarmonic3D 1 (-m₁) ω)) := by
      have hs := SphericalHarmonic.star_sphereHarmonic3D 1 (-m₁) ω; rw [neg_neg] at hs
      have hsq : (-1 : ℂ) ^ m₁ * (-1 : ℂ) ^ (-m₁) = 1 := by
        rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
      linear_combination (SphericalHarmonic.sphereHarmonic3D 1 m₂ ω *
        SphericalHarmonic.sphereHarmonic3D 1 m₁ ω) * hsq.symm -
        ((-1 : ℂ) ^ m₁ * SphericalHarmonic.sphereHarmonic3D 1 m₂ ω) * hs
    simp_rw [hrew, MeasureTheory.integral_const_mul]; congr 1
    have := isFiniteMeasure_sphereMeas; rw [sphereMeas_def] at this
    have hint_c : Integrable (fun ω : S2 ↦ SphericalHarmonic.sphereHarmonic3D 1 m₂ ω *
        star (SphericalHarmonic.sphereHarmonic3D 1 (-m₁) ω))
        (volume : Measure E3).toSphere :=
      ((SphericalHarmonic.sphereHarmonic3D 1 m₂).continuous.mul
        (SphericalHarmonic.sphereHarmonic3D 1 (-m₁)).continuous.star
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [sphereMeas_def, SphericalHarmonic.integral_unitSphere3D hint_c]
    have hinner : (∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        SphericalHarmonic.sphereHarmonic3D 1 m₂ (SphericalHarmonic.colatSpherePoint θ φ) *
          star (SphericalHarmonic.sphereHarmonic3D 1 (-m₁)
            (SphericalHarmonic.colatSpherePoint θ φ))) * (Real.sin θ : ℂ)) =
        SphericalHarmonic.sphericalInner (SphericalHarmonic.sphericalHarmonic 1 m₂)
          (SphericalHarmonic.sphericalHarmonic 1 (-m₁)) := by
      rw [SphericalHarmonic.sphericalInner_def]
      refine intervalIntegral.integral_congr fun θ hθ ↦ congrArg (· * (Real.sin θ : ℂ)) <|
        intervalIntegral.integral_congr fun φ _ ↦ by
          rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
          simp only [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint _ _ hθ φ]
    rw [hinner, SphericalHarmonic.sphericalInner_sphericalHarmonic hm2 (by simpa using hm1)]
    simp only [show ((1 : ℕ), m₂) = (1, -m₁) ↔ m₁ = -m₂ by simp; omega]
  have hm1 : complexSHMoment u₀ 1 1 = -((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) := by
    rw [complexSHMoment_def]
    simp_rw [hu0_eq, mul_assoc, MeasureTheory.integral_const_mul, add_mul, neg_mul]
    have := isFiniteMeasure_sphereMeas
    have hint_sh (a b : ℤ) : Integrable (fun ω : S2 ↦
        SphericalHarmonic.sphereHarmonic3D 1 a ω *
          SphericalHarmonic.sphereHarmonic3D 1 b ω) sphereMeas :=
      ((SphericalHarmonic.sphereHarmonic3D 1 a).continuous.mul
        (SphericalHarmonic.sphereHarmonic3D 1 b).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun ω : S2 ↦ -(SphericalHarmonic.sphereHarmonic3D 1 1 ω *
        SphericalHarmonic.sphereHarmonic3D 1 1 ω)) sphereMeas := (hint_sh 1 1).neg
    rw [MeasureTheory.integral_add hi1 (hint_sh (-1) 1), MeasureTheory.integral_neg,
      hint_prod 1 1 (by norm_num) (by norm_num),
      hint_prod (-1) 1 (by norm_num) (by norm_num)]; norm_num
  have hmn1 : complexSHMoment u₀ 1 (-1) = ((Real.sqrt (2 * Real.pi / 3) : ℝ) : ℂ) := by
    have hu_int : Integrable u₀ sphereMeas := integrable_of_continuous_sphereMeas
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)
    rw [complexSHMoment_neg_of_isAzimuthalEven hu_int heven 1 1, hm1]; simp
  refine ⟨⟨heven, hm1, hmn1, ?_⟩, ?_, ?_⟩
  · rw [hm1, hmn1]; intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi / 3)]
  · intro N u ℓ xz hsym; rw [pn2DScalarXFlux_def]
    simp only [zero_sub, zero_add, abs_neg, abs_one, coeffC_neg, coeffD_neg, hsym]
    split_ifs <;> ring
  · constructor <;> [
      (rw [reducedMatB1_three_table, tabB1Entry_def];
        simp only [↓reduceIte, coeffF_def, one_ne_zero, Nat.cast_one, Int.cast_one]);
      (rw [reducedMatB1_three_table, tabB1Entry_def];
        simp only [↓reduceIte, coeffE_def, Nat.cast_one, Int.cast_one])] <;> norm_num

end Papers.arxiv_2404_10159
