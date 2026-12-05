module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.Examples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Three-Vortex Signed Area, Self-Similar Expansion, and Shape Stability

Three-vortex geometry and quantitative `(Q₁, Q₂)` shape stability for Section 7 (`corr:spiral`)
of `arXiv:2402.07316`:

* **Signed area & separation ODE**: `signedTriangleArea`, Heron's identity
  (`sixteen_mul_sq_signedTriangleArea`), Biot–Savart inner-product identity
  (`inner_sub_vortexKernel_sub`), `threeVortexExpansionRate`, and exact/perturbed separation
  derivatives (`hasDerivWithinAt_threeVortex_norm_sub_sq_perturbed`,
  `hasDerivWithinAt_threeVortex_norm_sub_sq`).
* **Self-similarly expanding three-vortex systems**: `IsSelfSimilarExpandingThreeVortex`,
  concrete witness `isSelfSimilarExpandingThreeVortex_example` on `(selfSimilarMasses,
  selfSimilarExpandSol)`, vanishing mass-product sum (`sum_prod_eq_zero`), nonvanishing total
  mass (`sum_masses_ne_zero`), vanishing virial (`virialQuantity_zero_eq_zero`), affine squared
  separation (`norm_sub_sq_eq_add_mul`), positive expansion rate (`expansionRate_pos`),
  non-collinearity (`signedTriangleArea_zero_ne_zero`), and non-isosceles geometry
  (`norm_sub_zero_two_ne`).
* **Quantitative shape stability**: `threeVortexSideRatios`, scale-invariant virial/energy
  invariants (`threeVortexVirialInvar`, `threeVortexEnergyInvar`), compactness + 1D MVT trap
  `shape_stability_of_virial_and_energy_close`, and `exists_expansionRate_stability`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped InnerProductSpace Topology

/-! ### Signed Triangle Area, Heron's Identity, and Three-Vortex Separation Derivative -/

section SignedAreaAndSeparation

/-- Signed Euclidean area of the oriented planar triangle $(z_0, z_1, z_2)$ in $\mathbb{C}$. -/
def signedTriangleArea (z₀ z₁ z₂ : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re)

/-- Definitional unfolding of `signedTriangleArea`. -/
theorem signedTriangleArea_def (z₀ z₁ z₂ : ℂ) : signedTriangleArea z₀ z₁ z₂ =
    (1 / 2 : ℝ) * ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) := by rfl

/-- Evaluation formula for `signedTriangleArea`. -/
@[simp, grind =] theorem signedTriangleArea_apply (z₀ z₁ z₂ : ℂ) :
    signedTriangleArea z₀ z₁ z₂ =
      (1 / 2 : ℝ) * ((z₁ - z₀).re * (z₂ - z₀).im - (z₁ - z₀).im * (z₂ - z₀).re) := by rfl

/-- Inner-product representation
$\frac{1}{2} \langle i(z_1 - z_0), z_2 - z_0 \rangle_{\mathbb{R}}$. -/
theorem signedTriangleArea_eq_half_inner (z₀ z₁ z₂ : ℂ) :
    signedTriangleArea z₀ z₁ z₂ = (1 / 2 : ℝ) * ⟪Complex.I * (z₁ - z₀), z₂ - z₀⟫_ℝ := by
  simp only [signedTriangleArea_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]; ring

/-- Translation invariance under `+ c`. -/
theorem signedTriangleArea_add_const (z₀ z₁ z₂ c : ℂ) :
    signedTriangleArea (z₀ + c) (z₁ + c) (z₂ + c) = signedTriangleArea z₀ z₁ z₂ := by
  simp only [signedTriangleArea_apply, add_sub_add_right_eq_sub]

/-- Translation invariance under `- c`. -/
theorem signedTriangleArea_sub_const (z₀ z₁ z₂ c : ℂ) :
    signedTriangleArea (z₀ - c) (z₁ - c) (z₂ - c) = signedTriangleArea z₀ z₁ z₂ := by
  simp only [signedTriangleArea_apply, sub_sub_sub_cancel_right]

/-- Complex similarity scaling: $z \mapsto w z + c$ scales `signedTriangleArea` by $\|w\|^2$. -/
theorem signedTriangleArea_mul_add (w c z₀ z₁ z₂ : ℂ) :
    signedTriangleArea (w * z₀ + c) (w * z₁ + c) (w * z₂ + c) =
      ‖w‖ ^ 2 * signedTriangleArea z₀ z₁ z₂ := by
  rw [signedTriangleArea_add_const, Complex.sq_norm, Complex.normSq_apply]
  simp only [signedTriangleArea_apply, ← mul_sub, Complex.mul_re, Complex.mul_im]; ring

/-- Spiral similarity scaling: $z \mapsto r e^{i \theta} z + c$ scales area by $r^2$. -/
theorem signedTriangleArea_spiral (r θ : ℝ) (c z₀ z₁ z₂ : ℂ) :
    signedTriangleArea ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * z₀ + c)
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * z₁ + c)
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * z₂ + c) =
      r ^ 2 * signedTriangleArea z₀ z₁ z₂ := by
  rw [signedTriangleArea_mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one, sq_abs]

/-- Swapping the first two vertices negates `signedTriangleArea`. -/
theorem signedTriangleArea_swap_zero_one (z₀ z₁ z₂ : ℂ) :
    signedTriangleArea z₁ z₀ z₂ = -signedTriangleArea z₀ z₁ z₂ := by
  simp only [signedTriangleArea_apply, Complex.sub_re, Complex.sub_im]; ring

/-- Cyclic permutation of vertices preserves `signedTriangleArea`. -/
theorem signedTriangleArea_cycle (z₀ z₁ z₂ : ℂ) :
    signedTriangleArea z₁ z₂ z₀ = signedTriangleArea z₀ z₁ z₂ := by
  simp only [signedTriangleArea_apply, Complex.sub_re, Complex.sub_im]; ring

/-- **Heron's identity** relating squared signed area to the three squared side lengths. -/
theorem sixteen_mul_sq_signedTriangleArea (z₀ z₁ z₂ : ℂ) :
    16 * (signedTriangleArea z₀ z₁ z₂) ^ 2 =
      2 * ‖z₀ - z₁‖ ^ 2 * ‖z₀ - z₂‖ ^ 2 + 2 * ‖z₀ - z₁‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 +
        2 * ‖z₀ - z₂‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 - ‖z₀ - z₁‖ ^ 4 - ‖z₀ - z₂‖ ^ 4 - ‖z₁ - z₂‖ ^ 4 := by
  have hsq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 (u : ℂ) : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
  simp_rw [h4, hsq, signedTriangleArea_apply, Complex.sub_re, Complex.sub_im]; ring

/-- **Exact Biot–Savart inner-product identity** for $z_0 \ne z_2$ and $z_1 \ne z_2$. -/
theorem inner_sub_vortexKernel_sub {z₀ z₁ z₂ : ℂ} (hz₀ : z₀ ≠ z₂) (hz₁ : z₁ ≠ z₂) :
    ⟪z₀ - z₁, vortexKernel (z₀ - z₂) - vortexKernel (z₁ - z₂)⟫_ℝ =
      2 * signedTriangleArea z₀ z₁ z₂ * (‖z₀ - z₂‖ ^ 2 - ‖z₁ - z₂‖ ^ 2) /
        (‖z₀ - z₂‖ ^ 2 * ‖z₁ - z₂‖ ^ 2) := by
  obtain ⟨hre₀, him₀⟩ := vortexKernel_re_im (z₀ - z₂)
  obtain ⟨hre₁, him₁⟩ := vortexKernel_re_im (z₁ - z₂)
  have h0 : ‖z₀ - z₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz₀)
  have h1 : ‖z₁ - z₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz₁)
  have hsq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, signedTriangleArea_apply] at hre₀ him₀ hre₁ him₁ ⊢
  rw [hre₀, him₀, hre₁, him₁]; field_simp; rw [hsq (z₀ - z₂), hsq (z₁ - z₂)]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-- Instantaneous scale-invariant growth rate $\Gamma_m(Z)$ of $\|Z_0 - Z_1\|^2$. -/
def threeVortexExpansionRate (m : Fin 3 → ℝ) (Z : Fin 3 → ℂ) : ℝ :=
  4 * m 2 * signedTriangleArea (Z 0) (Z 1) (Z 2) *
    (‖Z 0 - Z 2‖ ^ 2 - ‖Z 1 - Z 2‖ ^ 2) / (‖Z 0 - Z 2‖ ^ 2 * ‖Z 1 - Z 2‖ ^ 2)

/-- Definitional unfolding of `threeVortexExpansionRate`. -/
theorem threeVortexExpansionRate_def (m : Fin 3 → ℝ) (Z : Fin 3 → ℂ) :
    threeVortexExpansionRate m Z = 4 * m 2 * signedTriangleArea (Z 0) (Z 1) (Z 2) *
      (‖Z 0 - Z 2‖ ^ 2 - ‖Z 1 - Z 2‖ ^ 2) / (‖Z 0 - Z 2‖ ^ 2 * ‖Z 1 - Z 2‖ ^ 2) := by rfl

/-- Evaluation formula for `threeVortexExpansionRate`. -/
@[simp, grind =] theorem threeVortexExpansionRate_apply (m : Fin 3 → ℝ) (Z : Fin 3 → ℂ) :
    threeVortexExpansionRate m Z = 4 * m 2 * signedTriangleArea (Z 0) (Z 1) (Z 2) *
      (‖Z 0 - Z 2‖ ^ 2 - ‖Z 1 - Z 2‖ ^ 2) / (‖Z 0 - Z 2‖ ^ 2 * ‖Z 1 - Z 2‖ ^ 2) := by rfl

/-- Similarity invariance of `threeVortexExpansionRate`. -/
theorem threeVortexExpansionRate_mul_add {w : ℂ} (hw : w ≠ 0) (c : ℂ) (m : Fin 3 → ℝ)
    (Z : Fin 3 → ℂ) :
    threeVortexExpansionRate m (fun i ↦ w * Z i + c) = threeVortexExpansionRate m Z := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  simp only [threeVortexExpansionRate_apply, signedTriangleArea_mul_add, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul, mul_pow]
  rcases eq_or_ne (‖Z 0 - Z 2‖ ^ 2) 0 with h0 | h0; · simp [h0]
  rcases eq_or_ne (‖Z 1 - Z 2‖ ^ 2) 0 with h1 | h1; · simp [h1]
  field_simp

/-- **Perturbed three-vortex separation derivative**:
$\frac{d}{dt}\|Z_0 - Z_1\|^2 = \Gamma_m(Z) +
2\langle Z_0 - Z_1, u_0 - u_1\rangle_{\mathbb{R}}$. -/
theorem hasDerivWithinAt_threeVortex_norm_sub_sq_perturbed {m : Fin 3 → ℝ} {J : Set ℝ}
    {Z u : ℝ → Fin 3 → ℂ} {t : ℝ} (hz₀ : Z t 0 ≠ Z t 2) (hz₁ : Z t 1 ≠ Z t 2)
    (hd₀ : HasDerivWithinAt (fun s ↦ Z s 0) (vortexVelocity m (Z t) 0 + u t 0) J t)
    (hd₁ : HasDerivWithinAt (fun s ↦ Z s 1) (vortexVelocity m (Z t) 1 + u t 1) J t) :
    HasDerivWithinAt (fun s ↦ ‖Z s 0 - Z s 1‖ ^ 2)
      (threeVortexExpansionRate m (Z t) + 2 * ⟪Z t 0 - Z t 1, u t 0 - u t 1⟫_ℝ) J t := by
  have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (Z t 0 - Z t 1))
      (Z t 0 - Z t 1) := by
    simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id (Z t 0 - Z t 1)).norm_sq
  refine (hnorm2.comp_hasDerivWithinAt t (hd₀.fun_sub hd₁)).congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (vortexVelocity m (Z t) 0 + u t 0) - (vortexVelocity m (Z t) 1 + u t 1) =
      (m 0 + m 1) • vortexKernel (Z t 0 - Z t 1) +
        m 2 • (vortexKernel (Z t 0 - Z t 2) - vortexKernel (Z t 1 - Z t 2)) +
        (u t 0 - u t 1) by
    simp only [vortexVelocity_apply, Fin.sum_univ_three, sub_self, vortexKernel_zero, smul_zero,
      zero_add, add_zero]
    rw [vortexKernel_sub_comm (Z t 1) (Z t 0), smul_neg, smul_sub, add_smul]; abel]
  rw [inner_add_right, inner_add_right, real_inner_smul_right, inner_self_vortexKernel, mul_zero,
    zero_add, real_inner_smul_right, inner_sub_vortexKernel_sub hz₀ hz₁,
    threeVortexExpansionRate_apply]; ring

/-- **Exact three-vortex separation derivative** along `IsPointVortexSolOn m J Z`. -/
theorem hasDerivWithinAt_threeVortex_norm_sub_sq {m : Fin 3 → ℝ} {J : Set ℝ}
    {Z : ℝ → Fin 3 → ℂ} (hZ : IsPointVortexSolOn m J Z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ ‖Z s 0 - Z s 1‖ ^ 2) (threeVortexExpansionRate m (Z t)) J t := by
  simpa using hasDerivWithinAt_threeVortex_norm_sub_sq_perturbed (u := fun _ _ ↦ 0)
    (hZ.pairwise_ne ht (by decide)) (hZ.pairwise_ne ht (by decide))
    (by simpa using hZ.hasDerivWithinAt ht 0) (by simpa using hZ.hasDerivWithinAt ht 1)

end SignedAreaAndSeparation

/-! ### Self-Similarly Expanding Three-Vortex Solutions and Structural Laws -/

section SelfSimilarExpanding

/-- A global forward three-vortex trajectory $z$ with nonzero masses is **self-similarly
expanding** at rate $\sim \sqrt{t}$ if it solves the point-vortex ODE on $[0, \infty)$ via
$z_i(t) - z_{\mathrm{cm}} = r(t) e^{i\theta(t)} (z_i(0) - z_{\mathrm{cm}})$ with
$r(0) = 1$ and $c_1 \sqrt{1 + t} \le r(t) \le c_2 \sqrt{1 + t}$ ($c_1 > 0$). -/
def IsSelfSimilarExpandingThreeVortex (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) : Prop :=
  (∀ i : Fin 3, m i ≠ 0) ∧ IsPointVortexSolOn m (Ici 0) z ∧
    ∃ (r θ : ℝ → ℝ) (c₁ c₂ : ℝ), r 0 = 1 ∧ 0 < c₁ ∧
      (∀ t ≥ 0, c₁ * Real.sqrt (1 + t) ≤ r t ∧ r t ≤ c₂ * Real.sqrt (1 + t)) ∧
      ∀ t ≥ 0, ∀ i : Fin 3, z t i - centerOfMass m (z 0) =
        (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * (z 0 i - centerOfMass m (z 0))

/-- Definitional equality for `IsSelfSimilarExpandingThreeVortex`. -/
theorem isSelfSimilarExpandingThreeVortex_def (m : Fin 3 → ℝ) (z : ℝ → Fin 3 → ℂ) :
    IsSelfSimilarExpandingThreeVortex m z =
      ((∀ i : Fin 3, m i ≠ 0) ∧ IsPointVortexSolOn m (Ici 0) z ∧
        ∃ (r θ : ℝ → ℝ) (c₁ c₂ : ℝ), r 0 = 1 ∧ 0 < c₁ ∧
          (∀ t ≥ 0, c₁ * Real.sqrt (1 + t) ≤ r t ∧ r t ≤ c₂ * Real.sqrt (1 + t)) ∧
          ∀ t ≥ 0, ∀ i : Fin 3, z t i - centerOfMass m (z 0) =
            (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) *
              (z 0 i - centerOfMass m (z 0))) := by rfl

/-- Characterization of `IsSelfSimilarExpandingThreeVortex`. -/
@[simp, grind =] theorem isSelfSimilarExpandingThreeVortex_iff
    {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ} :
    IsSelfSimilarExpandingThreeVortex m z ↔
      (∀ i : Fin 3, m i ≠ 0) ∧ IsPointVortexSolOn m (Ici 0) z ∧
        ∃ (r θ : ℝ → ℝ) (c₁ c₂ : ℝ), r 0 = 1 ∧ 0 < c₁ ∧
          (∀ t ≥ 0, c₁ * Real.sqrt (1 + t) ≤ r t ∧ r t ≤ c₂ * Real.sqrt (1 + t)) ∧
          ∀ t ≥ 0, ∀ i : Fin 3, z t i - centerOfMass m (z 0) =
            (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) *
              (z 0 i - centerOfMass m (z 0)) := by rfl

/-- **Concrete witness**: `(selfSimilarMasses, selfSimilarExpandSol)` satisfies
`IsSelfSimilarExpandingThreeVortex`. -/
theorem isSelfSimilarExpandingThreeVortex_example :
    IsSelfSimilarExpandingThreeVortex selfSimilarMasses selfSimilarExpandSol := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, isPointVortexSolOn_selfSimilarExpandSol, ?_⟩
  have hcm : centerOfMass selfSimilarMasses (selfSimilarExpandSol 0) = 0 := by
    have himp : linearImpulse selfSimilarMasses selfSimilarConfig = 0 := by
      rw [linearImpulse_apply, Fin.sum_univ_three]
      simp only [selfSimilarMasses_apply_zero, selfSimilarMasses_apply_one,
        selfSimilarMasses_apply_two, selfSimilarConfig_apply_zero, selfSimilarConfig_apply_one,
        selfSimilarConfig_apply_two, Complex.real_smul]; push_cast; ring
    rw [selfSimilarExpandSol_zero, centerOfMass_apply, himp, smul_zero]
  refine ⟨fun t ↦ Real.sqrt (1 + Real.sqrt 2 / 9 * t),
    fun t ↦ 5 / (2 * Real.sqrt 2) * Real.log (1 + Real.sqrt 2 / 9 * t),
    Real.sqrt (Real.sqrt 2 / 9), 1, by simp, by positivity, fun t ht ↦ ?_, fun t _ i ↦ ?_⟩
  · have hsq2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    refine ⟨?_, by rw [one_mul]; exact Real.sqrt_le_sqrt (by nlinarith)⟩
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.sqrt 2 / 9)]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [hcm, sub_zero, sub_zero, selfSimilarExpandSol_zero, selfSimilarExpandSol_apply,
      Complex.real_smul, mul_assoc]

namespace IsSelfSimilarExpandingThreeVortex

variable {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}

/-- Every vortex mass in a self-similarly expanding three-vortex system is nonzero. -/
theorem mass_ne_zero (hz : IsSelfSimilarExpandingThreeVortex m z) (i : Fin 3) : m i ≠ 0 := hz.1 i

/-- Underlying global forward ODE solution property on `[0, ∞)`. -/
theorem isPointVortexSolOn (hz : IsSelfSimilarExpandingThreeVortex m z) :
    IsPointVortexSolOn m (Ici 0) z := hz.2.1

/-- Initial configuration `z 0` is pairwise distinct. -/
theorem pairwise_ne_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    Pairwise fun i j ↦ z 0 i ≠ z 0 j := hz.isPointVortexSolOn.pairwise_ne (le_rfl : (0 : ℝ) ≤ 0)

private lemma exists_scaling_witness (hz : IsSelfSimilarExpandingThreeVortex m z) :
    ∃ (r θ : ℝ → ℝ) (c₁ c₂ : ℝ), r 0 = 1 ∧ 0 < c₁ ∧ (∀ t ≥ 0, 0 < r t) ∧
      (∀ t ≥ 0, c₁ * Real.sqrt (1 + t) ≤ r t ∧ r t ≤ c₂ * Real.sqrt (1 + t)) ∧
      (∀ t ≥ 0, ∀ i : Fin 3, z t i = (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * z 0 i +
        (centerOfMass m (z 0) -
          (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * centerOfMass m (z 0))) ∧
      (∀ t ≥ 0, ∀ i j : Fin 3, ‖z t i - z t j‖ = r t * ‖z 0 i - z 0 j‖) := by
  obtain ⟨r, θ, c₁, c₂, hr0, hc₁, hbounds, hspiral⟩ := hz.2.2
  have hr_pos (t) (ht : t ≥ 0) : 0 < r t :=
    (mul_pos hc₁ (Real.sqrt_pos.mpr (by linarith))).trans_le (hbounds t ht).1
  refine ⟨r, θ, c₁, c₂, hr0, hc₁, hr_pos, hbounds,
    fun t ht i ↦ by linear_combination hspiral t ht i, fun t ht i j ↦ ?_⟩
  rw [show z t i - z t j = (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * (z 0 i - z 0 j)
    from by linear_combination hspiral t ht i - hspiral t ht j, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (hr_pos t ht).le, Complex.norm_exp_I_mul_ofReal,
    mul_one]

private lemma sum_fin_three_lt (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, if i < j then f i j else 0) = f 0 1 + f 0 2 + f 1 2 := by
  simp only [Fin.sum_univ_three]; norm_num [Fin.lt_def]

private lemma exists_time_scaling_gt_two {r : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbounds : ∀ t ≥ 0, c₁ * Real.sqrt (1 + t) ≤ r t ∧ r t ≤ c₂ * Real.sqrt (1 + t)) :
    ∃ t₁ > (0 : ℝ), 2 < r t₁ := by
  refine ⟨(2 / c₁) ^ 2, sq_pos_of_pos (by positivity), ?_⟩
  have hmul := mul_lt_mul_of_pos_left
    ((Real.lt_sqrt (by positivity)).mpr (by linarith : (2 / c₁) ^ 2 < 1 + (2 / c₁) ^ 2)) hc₁
  rw [mul_div_cancel₀ 2 hc₁.ne'] at hmul; exact hmul.trans_le (hbounds _ (sq_nonneg _)).1

/-- **Structural Property 1**: $m_0 m_1 + m_0 m_2 + m_1 m_2 = 0$. -/
theorem sum_prod_eq_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = 0 := by
  obtain ⟨_, _, c₁, _, _, hc₁, hr_pos, hbounds, _, hscale⟩ := hz.exists_scaling_witness
  by_contra hne
  have hconst := no_selfSimilar_of_sum_prod_ne_zero (by rwa [sum_fin_three_lt])
    hz.pairwise_ne_zero (convex_Ici 0) hr_pos hz.isPointVortexSolOn hscale
  obtain ⟨t₁, ht₁, _⟩ := exists_time_scaling_gt_two hc₁ hbounds
  linarith [hconst t₁ ht₁.le 0 (le_rfl : (0 : ℝ) ≤ 0)]

/-- **Structural Property 2**: total mass $m_0 + m_1 + m_2$ is nonzero. -/
theorem sum_masses_ne_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    m 0 + m 1 + m 2 ≠ 0 := fun hsum ↦ by
  nlinarith [hz.sum_prod_eq_zero, sq_pos_of_ne_zero (hz.mass_ne_zero 0),
    sq_nonneg (m 1), sq_nonneg (m 2), show (m 0 + m 1 + m 2) ^ 2 =
      m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 + 2 * (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) by ring]

/-- Fintype-sum form `∑ i, m i ≠ 0` of nonvanishing total mass. -/
theorem fintype_sum_masses_ne_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    ∑ i : Fin 3, m i ≠ 0 := by rw [Fin.sum_univ_three]; exact hz.sum_masses_ne_zero

/-- **Structural Property 3**: the relative virial $\tilde{I}(z(0))$ vanishes. -/
theorem virialQuantity_zero_eq_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    virialQuantity m (z 0) = 0 := by
  obtain ⟨r, _, c₁, _, _, hc₁, _, hbounds, _, hscale⟩ := hz.exists_scaling_witness
  obtain ⟨t₁, ht₁, _⟩ := exists_time_scaling_gt_two hc₁ hbounds
  have hvir_scale : virialQuantity m (z t₁) = r t₁ ^ 2 * virialQuantity m (z 0) := by
    simp only [virialQuantity_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hscale t₁ ht₁.le i j]; ring
  have hcons :=
    hz.isPointVortexSolOn.virialQuantity_eq (convex_Ici 0) ht₁.le (le_rfl : (0 : ℝ) ≤ 0)
  rw [hvir_scale] at hcons; nlinarith [show 4 < r t₁ ^ 2 by nlinarith]

/-- **Exact affine evolution of squared separation** $\|z_0(t) - z_1(t)\|^2$. -/
theorem norm_sub_sq_eq_add_mul (hz : IsSelfSimilarExpandingThreeVortex m z) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t 0 - z t 1‖ ^ 2 = ‖z 0 0 - z 0 1‖ ^ 2 + threeVortexExpansionRate m (z 0) * t := by
  obtain ⟨r, θ, _, _, _, _, hr_pos, _, hform, _⟩ := hz.exists_scaling_witness
  let γ₀ := threeVortexExpansionRate m (z 0)
  have hderiv_zero (s) (hs : s ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun u ↦ ‖z u 0 - z u 1‖ ^ 2 - γ₀ * u) 0 (Ici 0) s := by
    let w := (r s : ℂ) * Complex.exp (Complex.I * (θ s : ℂ))
    have hw : w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr_pos s hs).ne') (Complex.exp_ne_zero _)
    have hrate : threeVortexExpansionRate m (z s) = γ₀ := by
      rw [show z s = fun i ↦ w * z 0 i + (centerOfMass m (z 0) - w * centerOfMass m (z 0)) from
        funext fun i ↦ hform s hs i, threeVortexExpansionRate_mul_add hw]
    simpa only [sub_self, mul_one] using
      ((hasDerivWithinAt_threeVortex_norm_sub_sq hz.isPointVortexSolOn hs).congr_deriv
        hrate).fun_sub ((hasDerivAt_id' s).const_mul γ₀).hasDerivWithinAt
  have heq := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_zero
    (C := 0) (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ≤ 0) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at heq; linarith

/-- **Strict positivity of the expansion rate**: $\Gamma_m(z(0)) > 0$. -/
theorem expansionRate_pos (hz : IsSelfSimilarExpandingThreeVortex m z) :
    0 < threeVortexExpansionRate m (z 0) := by
  obtain ⟨r, _, c₁, _, _, hc₁, _, hbounds, _, hscale⟩ := hz.exists_scaling_witness
  obtain ⟨t₁, ht₁_pos, _⟩ := exists_time_scaling_gt_two hc₁ hbounds
  have hlaw := hz.norm_sub_sq_eq_add_mul ht₁_pos.le
  rw [hscale t₁ ht₁_pos.le 0 1, mul_pow] at hlaw
  have hs01_pos : 0 < ‖z 0 0 - z 0 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero (by decide))))
  exact pos_of_mul_pos_left (by nlinarith [show 4 < r t₁ ^ 2 by nlinarith]) ht₁_pos.le

/-- **Non-collinearity**: the initial triangle $(z_0(0), z_1(0), z_2(0))$ has nonzero area. -/
theorem signedTriangleArea_zero_ne_zero (hz : IsSelfSimilarExpandingThreeVortex m z) :
    signedTriangleArea (z 0 0) (z 0 1) (z 0 2) ≠ 0 := fun hzero ↦ by
  have hpos := hz.expansionRate_pos
  rw [threeVortexExpansionRate_apply, hzero] at hpos; norm_num at hpos

/-- **Strict non-isosceles geometry**: $\|z_0(0) - z_2(0)\| \ne \|z_1(0) - z_2(0)\|$. -/
theorem norm_sub_zero_two_ne (hz : IsSelfSimilarExpandingThreeVortex m z) :
    ‖z 0 0 - z 0 2‖ ≠ ‖z 0 1 - z 0 2‖ := fun heq ↦ by
  have hpos := hz.expansionRate_pos; rw [threeVortexExpansionRate_apply, heq, sub_self] at hpos
  norm_num at hpos

end IsSelfSimilarExpandingThreeVortex

end SelfSimilarExpanding

/-! ### Quantitative Shape Stability via Scale-Invariant Virial and Energy Invariants -/

section ShapeStability

/-- Normalized side-length ratio pair
$(\|Z_0 - Z_2\| / \|Z_0 - Z_1\|, \|Z_1 - Z_2\| / \|Z_0 - Z_1\|)$. -/
def threeVortexSideRatios (Z : Fin 3 → ℂ) : ℝ × ℝ :=
  (‖Z 0 - Z 2‖ / ‖Z 0 - Z 1‖, ‖Z 1 - Z 2‖ / ‖Z 0 - Z 1‖)

/-- Definitional unfolding of `threeVortexSideRatios`. -/
theorem threeVortexSideRatios_def (Z : Fin 3 → ℂ) :
    threeVortexSideRatios Z = (‖Z 0 - Z 2‖ / ‖Z 0 - Z 1‖, ‖Z 1 - Z 2‖ / ‖Z 0 - Z 1‖) := by rfl

/-- First component of `threeVortexSideRatios`. -/
@[simp, grind =] theorem threeVortexSideRatios_fst (Z : Fin 3 → ℂ) :
    (threeVortexSideRatios Z).1 = ‖Z 0 - Z 2‖ / ‖Z 0 - Z 1‖ := by rfl

/-- Second component of `threeVortexSideRatios`. -/
@[simp, grind =] theorem threeVortexSideRatios_snd (Z : Fin 3 → ℂ) :
    (threeVortexSideRatios Z).2 = ‖Z 1 - Z 2‖ / ‖Z 0 - Z 1‖ := by rfl

/-- Scale-invariant virial polynomial $Q_1(u, v) = m_0 m_1 + m_0 m_2 u^2 + m_1 m_2 v^2$. -/
def threeVortexVirialInvar (m : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  m 0 * m 1 + m 0 * m 2 * p.1 ^ 2 + m 1 * m 2 * p.2 ^ 2

/-- Definitional unfolding of `threeVortexVirialInvar`. -/
theorem threeVortexVirialInvar_def (m : Fin 3 → ℝ) (p : ℝ × ℝ) :
    threeVortexVirialInvar m p = m 0 * m 1 + m 0 * m 2 * p.1 ^ 2 + m 1 * m 2 * p.2 ^ 2 := by rfl

/-- Evaluation formula for `threeVortexVirialInvar`. -/
@[simp, grind =] theorem threeVortexVirialInvar_apply (m : Fin 3 → ℝ) (p : ℝ × ℝ) :
    threeVortexVirialInvar m p = m 0 * m 1 + m 0 * m 2 * p.1 ^ 2 + m 1 * m 2 * p.2 ^ 2 := by rfl

/-- Scale-invariant logarithmic energy $Q_2(u, v) = m_0 m_2 \log u + m_1 m_2 \log v$. -/
def threeVortexEnergyInvar (m : Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  m 0 * m 2 * Real.log p.1 + m 1 * m 2 * Real.log p.2

/-- Definitional unfolding of `threeVortexEnergyInvar`. -/
theorem threeVortexEnergyInvar_def (m : Fin 3 → ℝ) (p : ℝ × ℝ) :
    threeVortexEnergyInvar m p = m 0 * m 2 * Real.log p.1 + m 1 * m 2 * Real.log p.2 := by rfl

/-- Evaluation formula for `threeVortexEnergyInvar`. -/
@[simp, grind =] theorem threeVortexEnergyInvar_apply (m : Fin 3 → ℝ) (p : ℝ × ℝ) :
    threeVortexEnergyInvar m p = m 0 * m 2 * Real.log p.1 + m 1 * m 2 * Real.log p.2 := by rfl

/-- Normalized virial identity $\tilde{I}(Z) / \|Z_0 - Z_1\|^2 = Q_1(u(Z), v(Z))$. -/
theorem virialQuantity_div_norm_sub_sq {m : Fin 3 → ℝ} {Z : Fin 3 → ℂ} (h01 : Z 0 ≠ Z 1) :
    virialQuantity m Z / ‖Z 0 - Z 1‖ ^ 2 =
      threeVortexVirialInvar m (threeVortexSideRatios Z) := by
  have hs01 : ‖Z 0 - Z 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h01)
  rw [virialQuantity_fin_eq, IsSelfSimilarExpandingThreeVortex.sum_fin_three_lt]
  simp only [threeVortexVirialInvar_apply, threeVortexSideRatios_fst, threeVortexSideRatios_snd]
  field_simp

/-- Scale-invariant energy identity $\mathcal{E}(Z) = Q_2(u(Z), v(Z))$. -/
theorem vortexEnergy_eq_threeVortexEnergyInvar {m : Fin 3 → ℝ}
    (hm : m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = 0) {Z : Fin 3 → ℂ}
    (h01 : Z 0 ≠ Z 1) (h02 : Z 0 ≠ Z 2) (h12 : Z 1 ≠ Z 2) :
    vortexEnergy m Z = threeVortexEnergyInvar m (threeVortexSideRatios Z) := by
  have hs01 : 0 < ‖Z 0 - Z 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h01)
  have hs02 : 0 < ‖Z 0 - Z 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h02)
  have hs12 : 0 < ‖Z 1 - Z 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  rw [vortexEnergy_fin_eq, IsSelfSimilarExpandingThreeVortex.sum_fin_three_lt]
  simp only [threeVortexEnergyInvar_apply, threeVortexSideRatios_fst, threeVortexSideRatios_snd,
    Real.log_div hs02.ne' hs01.ne', Real.log_div hs12.ne' hs01.ne']
  linear_combination Real.log ‖Z 0 - Z 1‖ * hm

private lemma exists_inv_mul_sq_sub_eq_two_mul_log_sub {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ ξ ∈ Icc (min (a ^ 2) (b ^ 2)) (max (a ^ 2) (b ^ 2)),
      2 * (Real.log a - Real.log b) = ξ⁻¹ * (a ^ 2 - b ^ 2) := by
  wlog hlt : a ^ 2 < b ^ 2 generalizing a b
  · have hgt : b ^ 2 < a ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hab (by nlinarith)
    obtain ⟨ξ, hξ, hξ_eq⟩ := this hb ha hab.symm hgt
    exact ⟨ξ, by rwa [min_comm, max_comm], by linarith⟩
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun x ↦ x⁻¹) hlt
    (Real.continuousOn_log.mono fun x hx ↦ ((sq_pos_of_pos ha).trans_le hx.1).ne')
    fun x hx ↦ Real.hasDerivAt_log ((sq_pos_of_pos ha).trans hx.1).ne'
  refine ⟨ξ, (min_eq_left hlt.le).symm ▸ (max_eq_right hlt.le).symm ▸ Ioo_subset_Icc_self hξ, ?_⟩
  have hmul := congrArg (· * (b ^ 2 - a ^ 2)) hξ_eq
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), Real.log_pow, Real.log_pow] at hmul; linarith

private lemma eq_of_invar_eq_on_closedBall {m : Fin 3 → ℝ} (hm : ∀ i, m i ≠ 0)
    {u₀ v₀ ε : ℝ} (hε : 0 < ε) (hu₀ : ε < u₀) (hv₀ : ε < v₀) (hsep : 2 * ε < |u₀ - v₀|)
    {p : ℝ × ℝ} (hp : p ∈ closedBall (u₀, v₀) ε)
    (hQ₁ : threeVortexVirialInvar m p = threeVortexVirialInvar m (u₀, v₀))
    (hQ₂ : threeVortexEnergyInvar m p = threeVortexEnergyInvar m (u₀, v₀)) :
    p = (u₀, v₀) := by
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hp
  have hu := abs_le.mp hp.1; have hv := abs_le.mp hp.2
  have hrel₁ : m 0 * m 2 * (p.1 ^ 2 - u₀ ^ 2) = -(m 1 * m 2 * (p.2 ^ 2 - v₀ ^ 2)) := by
    simp only [threeVortexVirialInvar_apply] at hQ₁; linarith
  by_cases h1 : p.1 = u₀
  · rw [h1, sub_self, mul_zero] at hrel₁
    have := (mul_eq_zero.mp (neg_eq_zero.mp hrel₁.symm)).resolve_left (mul_ne_zero (hm 1) (hm 2))
    exact Prod.ext h1 (by nlinarith [hu.1, hv.1])
  · have hlhs_ne : m 0 * m 2 * (p.1 ^ 2 - u₀ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hm 0) (hm 2)) fun h ↦ h1 (by nlinarith [hu.1])
    have h2 : p.2 ≠ v₀ := fun h ↦
      hlhs_ne <| by rw [h, sub_self, mul_zero, neg_zero] at hrel₁; exact hrel₁
    obtain ⟨ξ, hξ, hξ_eq⟩ :=
      exists_inv_mul_sq_sub_eq_two_mul_log_sub (by linarith [hu.1]) (by linarith) h1
    obtain ⟨ζ, hζ, hζ_eq⟩ :=
      exists_inv_mul_sq_sub_eq_two_mul_log_sub (by linarith [hv.1]) (by linarith) h2
    have hrel₂ : m 0 * m 2 * (2 * (Real.log p.1 - Real.log u₀)) +
        m 1 * m 2 * (2 * (Real.log p.2 - Real.log v₀)) = 0 := by
      simp only [threeVortexEnergyInvar_apply] at hQ₂; linarith
    rw [hξ_eq, hζ_eq] at hrel₂
    have hξζ : ξ = ζ := inv_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hrel₂ - ζ⁻¹ * hrel₁ :
        (ξ⁻¹ - ζ⁻¹) * (m 0 * m 2 * (p.1 ^ 2 - u₀ ^ 2)) = 0)).resolve_right hlhs_ne))
    have hbd {x₀ x t : ℝ} (hx₀ : ε < x₀) (hx : |x - x₀| ≤ ε)
        (ht : t ∈ Icc (min (x ^ 2) (x₀ ^ 2)) (max (x ^ 2) (x₀ ^ 2))) :
        (x₀ - ε) ^ 2 ≤ t ∧ t ≤ (x₀ + ε) ^ 2 := by
      have hab := abs_le.mp hx
      have hlo : (x₀ - ε) ^ 2 ≤ x ^ 2 := by nlinarith only [hx₀, hε, hab.1]
      have hlo₀ : (x₀ - ε) ^ 2 ≤ x₀ ^ 2 := by nlinarith only [hx₀, hε]
      have hhi : x ^ 2 ≤ (x₀ + ε) ^ 2 := by nlinarith only [hx₀, hε, hab.1, hab.2]
      have hhi₀ : x₀ ^ 2 ≤ (x₀ + ε) ^ 2 := by nlinarith only [hx₀, hε]
      exact ⟨(le_min hlo hlo₀).trans ht.1, ht.2.trans (max_le hhi hhi₀)⟩
    have ⟨hξ_lo, hξ_hi⟩ := hbd hu₀ hp.1 hξ; have ⟨hζ_lo, hζ_hi⟩ := hbd hv₀ hp.2 hζ
    have huv : u₀ ≠ v₀ := fun h ↦ by
      simp only [h, sub_self, abs_zero] at hsep; linarith only [hsep, hε]
    rcases lt_or_gt_of_ne huv with h | h
    · rw [abs_of_neg (by linarith only [h])] at hsep
      nlinarith only [hξ_hi, hζ_lo, hξζ, hsep, hu₀, hε]
    · rw [abs_of_pos (by linarith only [h])] at hsep
      nlinarith only [hξ_lo, hζ_hi, hξζ, hsep, hv₀, hε]

private lemma exists_invar_gap_on_sphere {m : Fin 3 → ℝ} (hm : ∀ i, m i ≠ 0)
    {u₀ v₀ ε : ℝ} (hε : 0 < ε) (hu₀ : ε < u₀) (hv₀ : ε < v₀) (hsep : 2 * ε < |u₀ - v₀|) :
    ∃ η > (0 : ℝ), ∀ p ∈ Metric.sphere (u₀, v₀) ε,
      η ≤ |threeVortexVirialInvar m p - threeVortexVirialInvar m (u₀, v₀)| +
        |threeVortexEnergyInvar m p - threeVortexEnergyInvar m (u₀, v₀)| := by
  let F : ℝ × ℝ → ℝ := fun p ↦ |threeVortexVirialInvar m p - threeVortexVirialInvar m (u₀, v₀)| +
    |threeVortexEnergyInvar m p - threeVortexEnergyInvar m (u₀, v₀)|
  have hs_ne : (Metric.sphere (u₀, v₀) ε).Nonempty := ⟨(u₀ + ε, v₀), by
    rw [mem_sphere, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_of_pos hε, hε.le]⟩
  have hp_pos (p) (hp : p ∈ Metric.sphere (u₀, v₀) ε) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have hcb := sphere_subset_closedBall hp
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hcb
    exact ⟨by linarith [(abs_le.mp hcb.1).1], by linarith [(abs_le.mp hcb.2).1]⟩
  have hQ₁_cont : Continuous fun p : ℝ × ℝ ↦ threeVortexVirialInvar m p := by
    simp only [threeVortexVirialInvar_apply]; fun_prop
  have hQ₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ threeVortexEnergyInvar m p)
      (Metric.sphere (u₀, v₀) ε) :=
    (continuousOn_const.mul (continuous_fst.continuousOn.log fun p hp ↦ (hp_pos p hp).1)).add
      (continuousOn_const.mul (continuous_snd.continuousOn.log fun p hp ↦ (hp_pos p hp).2))
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (isCompact_sphere (u₀, v₀) ε).exists_isMinOn hs_ne
    (((hQ₁_cont.continuousOn.sub continuousOn_const).abs).add
      ((hQ₂_cont.sub continuousOn_const).abs))
  refine ⟨F p₀, ?_, fun p hp ↦ hp₀_min hp⟩; by_contra hle
  have heq0 : F p₀ = 0 := le_antisymm (not_lt.mp hle) (by dsimp [F]; positivity)
  have h1 : |threeVortexVirialInvar m p₀ - threeVortexVirialInvar m (u₀, v₀)| = 0 := by
    dsimp [F] at heq0; linarith only [heq0, abs_nonneg (threeVortexVirialInvar m p₀ -
      threeVortexVirialInvar m (u₀, v₀)), abs_nonneg (threeVortexEnergyInvar m p₀ -
      threeVortexEnergyInvar m (u₀, v₀))]
  have h2 : |threeVortexEnergyInvar m p₀ - threeVortexEnergyInvar m (u₀, v₀)| = 0 := by
    dsimp [F] at heq0; linarith only [heq0, h1]
  have hp₀_eq := eq_of_invar_eq_on_closedBall hm hε hu₀ hv₀ hsep
    (sphere_subset_closedBall hp₀_mem) (sub_eq_zero.mp (abs_eq_zero.mp h1))
    (sub_eq_zero.mp (abs_eq_zero.mp h2))
  rw [mem_sphere, hp₀_eq, dist_self] at hp₀_mem; linarith

/-- **Quantitative shape stability**: if $(m, z)$ is self-similarly expanding and
$\varepsilon > 0$ separates $(u_0, v_0)$ from $0$ and $u = v$, there is $\eta > 0$ keeping side
ratios within $\varepsilon$ of $(u_0, v_0)$ whenever
$|\tilde{I}/\|Z_0 - Z_1\|^2| + |\mathcal{E}(Z) - \mathcal{E}(z(0))| < \eta$. -/
theorem shape_stability_of_virial_and_energy_close {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {ε : ℝ} (hε : 0 < ε)
    (hu₀ : ε < (threeVortexSideRatios (z 0)).1) (hv₀ : ε < (threeVortexSideRatios (z 0)).2)
    (hsep : 2 * ε < |(threeVortexSideRatios (z 0)).1 - (threeVortexSideRatios (z 0)).2|) :
    ∃ η > (0 : ℝ), ∀ {T : ℝ} {Z : ℝ → Fin 3 → ℂ},
      0 ≤ T → (∀ i : Fin 3, ContinuousOn (fun t ↦ Z t i) (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, Pairwise fun i j ↦ Z t i ≠ Z t j) →
      dist (threeVortexSideRatios (Z 0)) (threeVortexSideRatios (z 0)) < ε →
      (∀ t ∈ Icc 0 T,
        |virialQuantity m (Z t) / ‖Z t 0 - Z t 1‖ ^ 2| +
          |vortexEnergy m (Z t) - vortexEnergy m (z 0)| < η) →
      ∀ t ∈ Icc 0 T, dist (threeVortexSideRatios (Z t)) (threeVortexSideRatios (z 0)) < ε := by
  let p₀ := threeVortexSideRatios (z 0)
  obtain ⟨η, hη_pos, hη_sphere⟩ := exists_invar_gap_on_sphere hz.mass_ne_zero hε hu₀ hv₀ hsep
  have hQ₁_z0 : threeVortexVirialInvar m p₀ = 0 := by
    have h := virialQuantity_div_norm_sub_sq (m := m) (hz.pairwise_ne_zero (by decide))
    rw [hz.virialQuantity_zero_eq_zero, zero_div] at h; exact h.symm
  have hQ₂_z0 : vortexEnergy m (z 0) = threeVortexEnergyInvar m p₀ :=
    vortexEnergy_eq_threeVortexEnergyInvar hz.sum_prod_eq_zero (hz.pairwise_ne_zero (by decide))
      (hz.pairwise_ne_zero (by decide)) (hz.pairwise_ne_zero (by decide))
  refine ⟨η, hη_pos, fun {T Z} _ hZ_cont hZ_pair hinit hclose t ht ↦ ?_⟩
  have hne01 (s) (hs : s ∈ Icc 0 T) : ‖Z s 0 - Z s 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hZ_pair s hs (by decide)))
  have hratio_cont : ContinuousOn (fun s ↦ threeVortexSideRatios (Z s)) (Icc 0 T) :=
    ((((hZ_cont 0).sub (hZ_cont 2)).norm).div (((hZ_cont 0).sub (hZ_cont 1)).norm) hne01).prodMk
      ((((hZ_cont 1).sub (hZ_cont 2)).norm).div (((hZ_cont 0).sub (hZ_cont 1)).norm) hne01)
  by_contra hge
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1
    ((continuous_id.dist continuous_const).comp_continuousOn
      (hratio_cont.mono (Icc_subset_Icc_right ht.2))) ⟨hinit.le, not_lt.mp hge⟩
  have hs_T : s ∈ Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
  have hgap := hη_sphere (threeVortexSideRatios (Z s)) (mem_sphere.mpr hs_eq)
  rw [(virialQuantity_div_norm_sub_sq (hZ_pair s hs_T (by decide))).symm, hQ₁_z0, sub_zero,
    (vortexEnergy_eq_threeVortexEnergyInvar hz.sum_prod_eq_zero (hZ_pair s hs_T (by decide))
      (hZ_pair s hs_T (by decide)) (hZ_pair s hs_T (by decide))).symm, ← hQ₂_z0] at hgap
  linarith [hclose s hs_T]

/-- **Quantitative expansion-rate stability**: yields $\varepsilon, \eta > 0$ keeping side ratios
within $\varepsilon$ and $\frac{3}{4} \Gamma_m(z(0)) \le \Gamma_m(Z(t)) \le \frac{5}{4}
\Gamma_m(z(0))$. -/
theorem exists_expansionRate_stability {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ε ≤ min (threeVortexSideRatios (z 0)).1 (threeVortexSideRatios (z 0)).2 / 2 ∧
      ∀ {T : ℝ} {Z : ℝ → Fin 3 → ℂ},
        0 ≤ T → (∀ i : Fin 3, ContinuousOn (fun t ↦ Z t i) (Icc 0 T)) →
        (∀ t ∈ Icc 0 T, Pairwise fun i j ↦ Z t i ≠ Z t j) →
        dist (threeVortexSideRatios (Z 0)) (threeVortexSideRatios (z 0)) < ε →
        0 < signedTriangleArea (Z 0 0) (Z 0 1) (Z 0 2) *
          signedTriangleArea (z 0 0) (z 0 1) (z 0 2) →
        (∀ t ∈ Icc 0 T,
          |virialQuantity m (Z t) / ‖Z t 0 - Z t 1‖ ^ 2| +
            |vortexEnergy m (Z t) - vortexEnergy m (z 0)| < η) →
        ∀ t ∈ Icc 0 T,
          dist (threeVortexSideRatios (Z t)) (threeVortexSideRatios (z 0)) < ε ∧
          (3 / 4 : ℝ) * threeVortexExpansionRate m (z 0) ≤ threeVortexExpansionRate m (Z t) ∧
          threeVortexExpansionRate m (Z t) ≤ (5 / 4 : ℝ) * threeVortexExpansionRate m (z 0) := by
  let p₀ := threeVortexSideRatios (z 0); let u₀ := p₀.1; let v₀ := p₀.2
  have hpos (i j : Fin 3) (h : i ≠ j) : 0 < ‖z 0 i - z 0 j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero h))
  have hs01_0 := hpos 0 1 (by decide)
  have hu₀_pos : 0 < u₀ := div_pos (hpos 0 2 (by decide)) hs01_0
  have hv₀_pos : 0 < v₀ := div_pos (hpos 1 2 (by decide)) hs01_0
  have huv_ne : u₀ ≠ v₀ := fun h ↦ hz.norm_sub_zero_two_ne ((div_left_inj₀ hs01_0.ne').mp h)
  let α₀ := signedTriangleArea (z 0 0) (z 0 1) (z 0 2) / ‖z 0 0 - z 0 1‖ ^ 2
  have hα₀_ne : α₀ ≠ 0 :=
    div_ne_zero hz.signedTriangleArea_zero_ne_zero (pow_ne_zero 2 hs01_0.ne')
  let γ₀ := threeVortexExpansionRate m (z 0); have hγ₀_pos : 0 < γ₀ := hz.expansionRate_pos
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    4 * m 2 * q.2 * (q.1.1 ^ 2 - q.1.2 ^ 2) / (q.1.1 ^ 2 * q.1.2 ^ 2)
  have hΨ_eval (W : Fin 3 → ℂ) (hW : W 0 ≠ W 1) : threeVortexExpansionRate m W = Ψ
      (threeVortexSideRatios W, signedTriangleArea (W 0) (W 1) (W 2) / ‖W 0 - W 1‖ ^ 2) := by
    have hs0 : ‖W 0 - W 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hW)
    simp only [Ψ, threeVortexExpansionRate_apply, threeVortexSideRatios_fst,
      threeVortexSideRatios_snd, div_pow]
    rcases eq_or_ne (‖W 0 - W 2‖ ^ 2) 0 with h0 | h0; · simp [h0]
    rcases eq_or_ne (‖W 1 - W 2‖ ^ 2) 0 with h1 | h1; · simp [h1]
    field_simp
  have hΨ_cont : ContinuousAt Ψ (p₀, α₀) := ContinuousAt.div (by fun_prop) (by fun_prop)
    (mul_ne_zero (pow_ne_zero 2 hu₀_pos.ne') (pow_ne_zero 2 hv₀_pos.ne'))
  obtain ⟨r₁, hr₁_pos, hr₁_Ψ⟩ :=
    Metric.continuousAt_iff.mp hΨ_cont ((1 / 4 : ℝ) * γ₀) (by positivity)
  let H : ℝ × ℝ → ℝ := fun p ↦
    (2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 ^ 2 * p.2 ^ 2 - 1 - p.1 ^ 4 - p.2 ^ 4) / 16
  have hH_heron (W : Fin 3 → ℂ) (hW : W 0 ≠ W 1) :
      (signedTriangleArea (W 0) (W 1) (W 2) / ‖W 0 - W 1‖ ^ 2) ^ 2 =
        H (threeVortexSideRatios W) := by
    have hs : ‖W 0 - W 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hW)
    simp only [H, threeVortexSideRatios_fst, threeVortexSideRatios_snd, div_pow]; field_simp
    linear_combination sixteen_mul_sq_signedTriangleArea (W 0) (W 1) (W 2)
  obtain ⟨r₂, hr₂_pos, hr₂_H⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt H p₀ by dsimp only [H]; fun_prop)
    (min (α₀ ^ 2 / 2) ((r₁ / 2) * |α₀|)) (by positivity)
  let ε := min (min u₀ v₀ / 2) (min (|u₀ - v₀| / 3) (min (r₁ / 2) r₂))
  have hε_pos : 0 < ε := lt_min (div_pos (lt_min hu₀_pos hv₀_pos) (by norm_num))
    (lt_min (div_pos (abs_pos.mpr (sub_ne_zero.mpr huv_ne)) (by norm_num))
      (lt_min (half_pos hr₁_pos) hr₂_pos))
  have hε_uv : ε ≤ min u₀ v₀ / 2 := min_le_left _ _
  have hε_sep : ε ≤ |u₀ - v₀| / 3 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨η, hη_pos, htrap⟩ := shape_stability_of_virial_and_energy_close hz hε_pos
    (by change ε < u₀; linarith [min_le_left u₀ v₀])
    (by change ε < v₀; linarith [min_le_right u₀ v₀])
    (by change 2 * ε < |u₀ - v₀|; linarith [abs_pos.mpr (sub_ne_zero.mpr huv_ne)])
  refine ⟨ε, η, hε_pos, hη_pos, hε_uv, fun {T Z} hT hZ_cont hZ_pair hinit hsign hclose t ht ↦ ?_⟩
  have hdist_all := htrap hT hZ_cont hZ_pair hinit hclose
  let α : ℝ → ℝ := fun s ↦ signedTriangleArea (Z s 0) (Z s 1) (Z s 2) / ‖Z s 0 - Z s 1‖ ^ 2
  have hε_r₂ : ε ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_r₁ : ε ≤ r₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_diff (s) (hs : s ∈ Icc 0 T) :
      |α s ^ 2 - α₀ ^ 2| < min (α₀ ^ 2 / 2) ((r₁ / 2) * |α₀|) := by
    have hd := hr₂_H ((hdist_all s hs).trans_le hε_r₂)
    rwa [Real.dist_eq, ← hH_heron (Z s) (hZ_pair s hs (by decide)),
      show H p₀ = α₀ ^ 2 from (hH_heron (z 0) (hz.pairwise_ne_zero (by decide))).symm] at hd
  have hα_ne (s) (hs : s ∈ Icc 0 T) : α s ≠ 0 := fun h0 ↦ by
    have := (hα_diff s hs).trans_le (min_le_left _ _)
    rw [h0, zero_pow (by decide), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg α₀)] at this
    linarith [sq_pos_of_ne_zero hα₀_ne]
  have hα_cont : ContinuousOn α (Icc 0 T) := ContinuousOn.div
    (by simp only [signedTriangleArea_apply]; fun_prop)
    ((((hZ_cont 0).sub (hZ_cont 1)).norm).pow 2)
    fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hZ_pair s hs (by decide))))
  have hsign_t : 0 < α t * α₀ := by
    have hsign_0 : 0 < α 0 * α₀ := by
      dsimp only [α]; rw [div_mul_div_comm]
      exact div_pos hsign (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
        (hZ_pair 0 ⟨le_rfl, hT⟩ (by decide))))) (sq_pos_of_pos hs01_0))
    by_contra hle
    obtain ⟨s, hs_mem, hs_zero⟩ := intermediate_value_Icc' ht.1
      ((hα_cont.mono (Icc_subset_Icc_right ht.2)).mul continuousOn_const)
      ⟨not_lt.mp hle, hsign_0.le⟩
    exact mul_ne_zero (hα_ne s ⟨hs_mem.1, hs_mem.2.trans ht.2⟩) hα₀_ne hs_zero
  have hα_close : |α t - α₀| < r₁ := by
    have hsum_abs : |α₀| ≤ |α t + α₀| := by
      have : |α₀| ^ 2 ≤ |α t + α₀| ^ 2 := by rw [sq_abs, sq_abs]; nlinarith [sq_nonneg (α t)]
      nlinarith [abs_nonneg α₀, abs_nonneg (α t + α₀)]
    have hprod_lt : |α t - α₀| * |α₀| < (r₁ / 2) * |α₀| :=
      (mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)).trans_lt <| by
        rw [← abs_mul, show (α t - α₀) * (α t + α₀) = α t ^ 2 - α₀ ^ 2 by ring]
        exact (hα_diff t ht).trans_le (min_le_right _ _)
    linarith [lt_of_mul_lt_mul_right hprod_lt (abs_nonneg α₀)]
  have hΨ_close := hr₁_Ψ (show dist (threeVortexSideRatios (Z t), α t) (p₀, α₀) < r₁ by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨(hdist_all t ht).trans_le (by linarith), hα_close⟩)
  rw [Real.dist_eq, ← hΨ_eval (Z t) (hZ_pair t ht (by decide)),
    show Ψ (p₀, α₀) = γ₀ from (hΨ_eval (z 0) (hz.pairwise_ne_zero (by decide))).symm]
    at hΨ_close
  have habs := abs_lt.mp hΨ_close; exact ⟨hdist_all t ht, by linarith, by linarith⟩

end ShapeStability

end Papers.arxiv_2402_07316

end
