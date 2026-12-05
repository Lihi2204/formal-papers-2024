module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julyan Arbel, Stéphane Girard, Hadrien
   Lorenzo, "Shrinkage for Extreme Partial Least-Squares", arXiv:2403.09503 (v1),
   https://arxiv.org/abs/2403.09503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09503.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Probability.Distributions.VonMisesFisher.Normalizer

/-!
# Von Mises–Fisher Distribution on the Ball, Maximum Likelihood, and SEPaLS Posteriors

Formalizes Subsections 2.3–2.4, Section 3 (3.1–3.3), and Appendix A (Lemma 1 and Propositions 1,
3, 4, 6) of `arXiv:2403.09503v1`:
1. Modified Bessel series and $\mathrm{vMFS}$ normalizer $c_p(\kappa)$, right-continuity at $0$,
surface integral, density, and unique mode.
2. Ball $\mathrm{vMFB}$ distribution (Definition 2), Lemma 1, and the $\kappa = 0$
counterexample for the literal Equation (3) branch.
3. EPLS as maximum likelihood estimator under $\mathrm{vMFB}$ (Proposition 1).
4. SEPaLS posterior and conjugate $\mathrm{vMFS}$ MAP (Propositions 3–4), measure-level tilting
conjugacy, and $\kappa_0 \to 0, \infty$ limits.
5. Sparse Laplace prior on $S^{p-1}$ and closed-form sparse MAP via soft-thresholding shrinkage
   (Proposition 6).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2403_09503
local notation "E" p:max => EuclideanSpace ℝ (Fin p)
local notation "S" p:max => sphere (0 : EuclideanSpace ℝ (Fin p)) 1
local notation "σS" p:max => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin p)))

/-! ### 1. Modified Bessel Series and the Spherical von Mises–Fisher Distribution -/
/-- Equation (4): power series of $I_q(\kappa)$. -/
theorem hasSum_besselI_eq_besselsum (q κ : ℝ) : HasSum (fun ℓ : ℕ ↦ (1 / (Gamma (q + ℓ + 1) *
    (ℓ.factorial : ℝ))) * (κ / 2) ^ (2 * (ℓ : ℝ) + q)) (besselI q κ) :=
  (Real.hasSum_besselI q κ).congr_fun fun ℓ ↦ by rw [add_comm q (ℓ : ℝ), mul_comm (Gamma _)]; ring
/-- Normalizing constant $c_p(\kappa)$ of $\mathrm{vMFS}$ on $S^{p-1}$. -/
def vmfSphereConst (p : ℕ) (κ : ℝ) : ℝ :=
  if 0 < κ then κ ^ ((p : ℝ) / 2 - 1) / ((2 * π) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) κ)
  else Gamma ((p : ℝ) / 2) / (2 * π ^ ((p : ℝ) / 2))
/-- Literal printed $c_p(\kappa)$ in Equation (3) at $\kappa = 0$. -/
def vmfSphereConstLiteral (p : ℕ) (κ : ℝ) : ℝ :=
  if 0 < κ then κ ^ ((p : ℝ) / 2 - 1) / ((2 * π) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) κ)
  else Gamma ((p : ℝ) / 2) / (2 * π) ^ ((p : ℝ) / 2)
theorem vmfSphereConst_def (p : ℕ) (κ : ℝ) : vmfSphereConst p κ = if 0 < κ then κ ^ ((p : ℝ) / 2 -
    1) / ((2 * π) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) κ) else Gamma ((p : ℝ) / 2) / (2 * π ^
    ((p : ℝ) / 2)) := rfl
theorem vmfSphereConst_of_pos {p : ℕ} {κ : ℝ} (hκ : 0 < κ) : vmfSphereConst p κ = κ ^ ((p : ℝ) / 2 -
    1) / ((2 * π) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) κ) := by simp [vmfSphereConst_def, hκ]
@[simp, grind =] theorem vmfSphereConst_zero (p : ℕ) : vmfSphereConst p 0 = Gamma ((p : ℝ) / 2) / (2
    * π ^ ((p : ℝ) / 2)) := by simp [vmfSphereConst_def]
@[simp, grind =] theorem vmfSphereConstLiteral_zero (p : ℕ) : vmfSphereConstLiteral p 0 = Gamma ((p
    : ℝ) / 2) / (2 * π) ^ ((p : ℝ) / 2) := by simp [vmfSphereConstLiteral]
theorem vmfSphereConst_eq_literal_of_pos {p : ℕ} {κ : ℝ} (hκ : 0 < κ) : vmfSphereConst p κ =
    vmfSphereConstLiteral p κ := by simp [vmfSphereConst_def, vmfSphereConstLiteral, hκ]
/-- At $\kappa = 0$, $c_p(0) = 2^{p/2 - 1} c_p^{\mathrm{lit}}(0)$. -/
theorem vmfSphereConst_zero_eq_rpow_mul_literal (p : ℕ) : vmfSphereConst p 0 = 2 ^ ((p : ℝ) / 2 - 1)
    * vmfSphereConstLiteral p 0 := by
  rw [vmfSphereConst_zero, vmfSphereConstLiteral_zero, mul_rpow zero_le_two pi_pos.le,
    rpow_sub two_pos, rpow_one]; field_simp
/-- $c_p(\kappa) > 0$ for $p \ge 2$ and all $\kappa \in \mathbb{R}$. -/
theorem vmfSphereConst_pos {p : ℕ} (hp : 2 ≤ p) (κ : ℝ) : 0 < vmfSphereConst p κ := by
  rw [vmfSphereConst_def]; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  split_ifs with hκ
  · have hI : 0 < besselI ((p : ℝ) / 2 - 1) κ := besselI_pos (by linarith) hκ; positivity
  · have hG : 0 < Gamma ((p : ℝ) / 2) := Gamma_pos_of_pos (by linarith); positivity
/-- Right-continuity at $\kappa = 0$: $\lim_{\kappa \to 0^+} c_p(\kappa) = c_p(0)$ for $p \ge 2$. -/
theorem tendsto_vmfSphereConst_nhdsGT_zero {p : ℕ} (hp : 2 ≤ p) : Tendsto (vmfSphereConst p) (𝓝[>]
    0) (𝓝 (vmfSphereConst p 0)) := by
  set ν : ℝ := (p : ℝ) / 2 - 1; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hν1 : ν + 1 = (p : ℝ) / 2 := by dsimp [ν]; ring
  have hG : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hlim := ((tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).const_mul
    (2 * π ^ ((p : ℝ) / 2))).inv₀ (mul_ne_zero (by positivity) (inv_ne_zero hG))
  have htarget : (2 * π ^ ((p : ℝ) / 2) * (Gamma (ν + 1))⁻¹)⁻¹ = vmfSphereConst p 0 := by
    rw [vmfSphereConst_zero, hν1]; field_simp
  rw [htarget] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun κ (hκ : 0 < κ) ↦ ?_)
  have h2pi : (2 * π) ^ ((p : ℝ) / 2) = 2 * 2 ^ ν * π ^ ((p : ℝ) / 2) := by
    rw [mul_rpow zero_le_two pi_pos.le, ← hν1, rpow_add_one two_pos.ne']; ring
  have hν_def : (p : ℝ) / 2 - 1 = ν := rfl
  rw [vmfSphereConst_of_pos hκ, rpow_neg (by positivity), div_rpow hκ.le zero_le_two, inv_div,
    h2pi, hν_def]; field_simp
/-- $c_p(0)$ equals the inverse surface area of $S^{p-1}$ (Subsection 2.3, line 193). -/
theorem vmfSphereConst_zero_eq_inv_toSphere_univ {p : ℕ} (hp : 1 ≤ p) : vmfSphereConst p 0 = (((σS
    p) univ).toReal)⁻¹ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hG : 0 < Gamma ((p : ℝ) / 2) := Gamma_pos_of_pos (by linarith)
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity), vmfSphereConst_zero, inv_div]
/-- Surface integral $\int_{S^{p-1}} \exp(\kappa \langle \mu, u \rangle)\,\mathrm{d}u$. -/
theorem integral_exp_inner_toSphere_eq_inv_vmfSphereConst {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ =
    1) {κ : ℝ} (hκ : 0 ≤ κ) : ∫ u : S p, exp (κ * ⟪μ, (u : E p)⟫) ∂σS p = (vmfSphereConst p κ)⁻¹ :=
    by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simp only [zero_mul, exp_zero, integral_const, Measure.real, smul_eq_mul, mul_one]
    rw [vmfSphereConst_zero_eq_inv_toSphere_univ (by omega), inv_inv]
  · have hd : 2 ≤ Module.finrank ℝ (E p) := by simpa using hp
    have hη : κ • μ ≠ 0 := smul_ne_zero hκ_pos.ne' (by rintro rfl; simp at hμ)
    have hnorm : ‖κ • μ‖ = κ := by rw [norm_smul, Real.norm_of_nonneg hκ_pos.le, hμ, mul_one]
    simp_rw [← real_inner_smul_left]
    rw [integral_exp_inner_toSphere_eq_besselI hd hη, finrank_euclideanSpace_fin, hnorm,
      vmfSphereConst_of_pos hκ_pos, inv_div,
      show 1 - (p : ℝ) / 2 = -((p : ℝ) / 2 - 1) by ring, rpow_neg hκ_pos.le]; field_simp
/-- Probability density function $f_{\mathrm{vMFS}}(x \mid \mu, \kappa)$ on $S^{p-1}$. -/
def vmfSphereDensity (p : ℕ) (μ : E p) (κ : ℝ) (x : E p) : ℝ :=
  if ‖x‖ = 1 then vmfSphereConst p κ * exp (κ * ⟪μ, x⟫) else 0
theorem vmfSphereDensity_def (p : ℕ) (μ : E p) (κ : ℝ) (x : E p) : vmfSphereDensity p μ κ x = if ‖x‖
    = 1 then vmfSphereConst p κ * exp (κ * ⟪μ, x⟫) else 0 := rfl
theorem vmfSphereDensity_of_norm_eq_one {p : ℕ} (μ : E p) (κ : ℝ) {x : E p} (hx : ‖x‖ = 1) :
    vmfSphereDensity p μ κ x = vmfSphereConst p κ * exp (κ * ⟪μ, x⟫) := by
  simp [vmfSphereDensity_def, hx]
theorem vmfSphereDensity_of_norm_ne_one {p : ℕ} (μ : E p) (κ : ℝ) {x : E p} (hx : ‖x‖ ≠ 1) :
    vmfSphereDensity p μ κ x = 0 := by simp [vmfSphereDensity_def, hx]
theorem vmfSphereDensity_nonneg {p : ℕ} (hp : 2 ≤ p) (μ : E p) (κ : ℝ) (x : E p) : 0 ≤
    vmfSphereDensity p μ κ x := by
  rw [vmfSphereDensity_def]; split_ifs
  · exact mul_nonneg (vmfSphereConst_pos hp κ).le (exp_pos _).le
  · exact le_rfl
/-- $f_{\mathrm{vMFS}}(\cdot \mid \mu, \kappa)$ integrates to $1$ over $S^{p-1}$. -/
theorem integral_vmfSphereDensity_toSphere_eq_one {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {κ :
    ℝ} (hκ : 0 ≤ κ) : ∫ u : S p, vmfSphereDensity p μ κ (u : E p) ∂σS p = 1 := by
  simp_rw [fun u : S p ↦ vmfSphereDensity_of_norm_eq_one μ κ (norm_eq_of_mem_sphere u)]
  rw [integral_const_mul, integral_exp_inner_toSphere_eq_inv_vmfSphereConst hp hμ hκ,
    mul_inv_cancel₀ (vmfSphereConst_pos hp κ).ne']
/-- For $\kappa \ge 0$ and $\mu \in S^{p-1}$, $\mu$ maximizes $f_{\mathrm{vMFS}}$ on $S^{p-1}$. -/
theorem vmfSphereDensity_isMaxOn {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {κ : ℝ} (hκ : 0 ≤ κ)
    : IsMaxOn (vmfSphereDensity p μ κ) (S p) μ := by
  intro x hx; rw [mem_sphere_zero_iff_norm] at hx
  change vmfSphereDensity p μ κ x ≤ vmfSphereDensity p μ κ μ
  rw [vmfSphereDensity_of_norm_eq_one μ κ hx, vmfSphereDensity_of_norm_eq_one μ κ hμ]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hκ))
    (vmfSphereConst_pos hp κ).le
  calc ⟪μ, x⟫ ≤ ‖μ‖ * ‖x‖ := real_inner_le_norm μ x
    _ = ⟪μ, μ⟫ := by rw [real_inner_self_eq_norm_sq, hμ, hx]; ring
/-- For $\kappa > 0$ and $\mu \in S^{p-1}$, $\mu$ is the unique mode of $f_{\mathrm{vMFS}}$. -/
theorem vmfSphereDensity_eq_self_iff {p : ℕ} (hp : 2 ≤ p) {μ x : E p} (hμ : ‖μ‖ = 1) (hx : ‖x‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) : vmfSphereDensity p μ κ x = vmfSphereDensity p μ κ μ ↔ x = μ := by
  rw [vmfSphereDensity_of_norm_eq_one μ κ hx, vmfSphereDensity_of_norm_eq_one μ κ hμ,
    mul_right_inj' (vmfSphereConst_pos hp κ).ne', Real.exp_eq_exp, mul_right_inj' hκ.ne',
    real_inner_self_eq_norm_sq, hμ, one_pow]
  refine ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)), ?_⟩
  · rw [norm_sub_sq_real, hx, hμ, real_inner_comm μ x, h]; ring
  · rintro rfl; rw [real_inner_self_eq_norm_sq, hμ, one_pow]

/-! ### 2. Von Mises–Fisher Distribution on the Ball and Proof of Lemma 1 -/
/-- Definition 2: ball density $f_{\mathrm{vMFB}}(x \mid \mu, r, \kappa)$. -/
def vmfBallDensity (p : ℕ) (μ : E p) (r κ : ℝ) (x : E p) : ℝ :=
  if ‖x‖ ≤ r then (2 * π * vmfSphereConst (p + 2) κ / r ^ p) * exp (κ * ⟪μ, x⟫ / r) else 0
theorem vmfBallDensity_def (p : ℕ) (μ : E p) (r κ : ℝ) (x : E p) : vmfBallDensity p μ r κ x = if ‖x‖
    ≤ r then (2 * π * vmfSphereConst (p + 2) κ / r ^ p) * exp (κ * ⟪μ, x⟫ / r) else 0 := rfl
theorem vmfBallDensity_of_norm_le {p : ℕ} (μ : E p) (r κ : ℝ) {x : E p} (hx : ‖x‖ ≤ r) :
    vmfBallDensity p μ r κ x = (2 * π * vmfSphereConst (p + 2) κ / r ^ p) * exp (κ * ⟪μ, x⟫ / r) :=
  by simp [vmfBallDensity_def, hx]
theorem vmfBallDensity_of_lt_norm {p : ℕ} (μ : E p) (r κ : ℝ) {x : E p} (hx : r < ‖x‖) :
    vmfBallDensity p μ r κ x = 0 := by simp [vmfBallDensity_def, not_le.mpr hx]
theorem vmfBallDensity_nonneg {p : ℕ} (μ : E p) {r : ℝ} (hr : 0 < r) (κ : ℝ) (x : E p) : 0 ≤
    vmfBallDensity p μ r κ x := by
  rw [vmfBallDensity_def]; split_ifs
  · have hc : 0 < vmfSphereConst (p + 2) κ := vmfSphereConst_pos (by omega) κ; positivity
  · exact le_rfl
/-- Power-series identity in the proof of Lemma 1 (`\label{vMF/Bdist}`, lines 732–740). -/
theorem hasSum_integral_rpow_mul_besselI_series {p : ℕ} (hp : 1 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) : HasSum
    (fun ℓ : ℕ ↦ κ ^ (2 * ℓ + p) / (2 ^ (2 * (ℓ : ℝ) + (p : ℝ) / 2 - 1) * Gamma ((p : ℝ) / 2 + ℓ) *
    (ℓ.factorial : ℝ) * (2 * (ℓ : ℝ) + p))) (κ ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2) κ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine ((Real.hasSum_besselI ((p : ℝ) / 2) κ).mul_left (κ ^ ((p : ℝ) / 2))).congr_fun fun ℓ ↦ ?_
  have hℓ : 0 < (p : ℝ) / 2 + (ℓ : ℝ) := by positivity
  have hG : Gamma ((ℓ : ℝ) + (p : ℝ) / 2 + 1) =
      ((p : ℝ) / 2 + (ℓ : ℝ)) * Gamma ((p : ℝ) / 2 + ℓ) := by
    rw [add_comm (ℓ : ℝ) ((p : ℝ) / 2), Gamma_add_one hℓ.ne']
  have h2pow : (2 : ℝ) ^ (2 * (ℓ : ℝ) + (p : ℝ) / 2) =
      2 * (2 : ℝ) ^ (2 * (ℓ : ℝ) + (p : ℝ) / 2 - 1) := by rw [rpow_sub_one two_pos.ne']; ring
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · simp [zero_rpow (by positivity : (p : ℝ) / 2 ≠ 0), zero_pow (by omega : 2 * ℓ + p ≠ 0)]
  · have hκpow : κ ^ ((p : ℝ) / 2) * (κ / 2) ^ (2 * (ℓ : ℝ) + (p : ℝ) / 2) =
        κ ^ (2 * ℓ + p) / (2 : ℝ) ^ (2 * (ℓ : ℝ) + (p : ℝ) / 2) := by
      rw [div_rpow hκ_pos.le zero_le_two, ← mul_div_assoc, ← rpow_add hκ_pos,
        show (p : ℝ) / 2 + (2 * (ℓ : ℝ) + (p : ℝ) / 2) = ((2 * ℓ + p : ℕ) : ℝ) by
          push_cast; ring, rpow_natCast]
    rw [← mul_div_assoc, hκpow, hG, h2pow]; field_simp; ring
/-- For $x > 0$, $\frac{\mathrm{d}}{\mathrm{d}x}(x^{\nu+1} I_{\nu+1}(x)) = x^{\nu+1} I_\nu(x)$. -/
theorem hasDerivAt_rpow_mul_besselI (ν : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun t : ℝ ↦ t ^ (ν +
    1) * besselI (ν + 1) t) (x ^ (ν + 1) * besselI ν x) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (ν + 1)) ((ν + 1) * x ^ ν) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := ν + 1) (Or.inl hx.ne')
  have hd2 := hasDerivAt_besselI (ν + 1) hx.ne'; have hrec := besselI_sub_besselI (ν + 1) hx.ne'
  rw [show ν + 1 - 1 = ν by ring] at hrec; refine (hd1.mul hd2).congr_deriv ?_
  have hpow : x ^ (ν + 1) = x ^ ν * x := rpow_add_one hx.ne' ν
  have hI2 : besselI (ν + 1 + 1) x = besselI ν x - 2 * (ν + 1) / x * besselI (ν + 1) x := by
    linarith
  rw [hI2, hpow]; field_simp; ring
private theorem continuous_besselI_half_sub_one {p : ℕ} (hp : 2 ≤ p) : Continuous (besselI ((p : ℝ)
    / 2 - 1)) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · rw [show ((2 : ℕ) : ℝ) / 2 - 1 = ((0 : ℕ) : ℝ) by norm_num]; exact continuous_besselI_natCast 0
  · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hlt
    rw [continuous_iff_continuousAt]; exact fun x ↦ (continuousAt_besselI (Or.inr (by
      linarith))).comp (Continuous.continuousAt (by fun_prop))
private theorem continuous_besselI_half {p : ℕ} (hp : 1 ≤ p) : Continuous (besselI ((p : ℝ) / 2)) :=
    by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [continuous_iff_continuousAt]; exact fun x ↦ (continuousAt_besselI (Or.inr (by
    linarith))).comp (Continuous.continuousAt (by fun_prop))
/-- Bessel integral identity in Lemma 1 (`\label{vMF/Bdist}`, lines 732–740). -/
theorem integral_rpow_mul_besselI_sub_one {p : ℕ} (hp : 2 ≤ p) {κ : ℝ} (hκ : 0 ≤ κ) : ∫ t in (0 :
    ℝ)..κ, t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) t = κ ^ ((p : ℝ) / 2) * besselI ((p : ℝ) /
    2) κ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hν1 : (p : ℝ) / 2 - 1 + 1 = (p : ℝ) / 2 := by ring
  have hcont_pow : Continuous fun t : ℝ ↦ t ^ ((p : ℝ) / 2) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hcontF : Continuous fun t : ℝ ↦ t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2) t :=
    hcont_pow.mul (continuous_besselI_half (by omega))
  have hcontf : Continuous fun t : ℝ ↦ t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) t :=
    hcont_pow.mul (continuous_besselI_half_sub_one hp)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) κ,
      HasDerivAt (fun s : ℝ ↦ s ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2) s)
        (t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) t) t := fun t ht ↦ by
    simpa only [hν1] using hasDerivAt_rpow_mul_besselI ((p : ℝ) / 2 - 1) ht.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hκ hcontF.continuousOn hderiv
    (hcontf.intervalIntegrable 0 κ), zero_rpow hp_pos.ne', zero_mul, sub_zero]
private theorem setIntegral_closedBall_eq_setIntegral_ball {p : ℕ} (hp : 1 ≤ p) (r : ℝ) (f : E p →
    ℝ) : ∫ x in closedBall (0 : E p) r, f x = ∫ x in ball (0 : E p) r, f x := by
  have : Nontrivial (E p) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hrad : IsRadialGraph (sphere (0 : E p) r) := by
    rw [isRadialGraph_iff]; intro u hu r₁ r₂ hr₁ hr₂ h₁ h₂
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere ⟨u, hu⟩, mul_one,
      Real.norm_of_nonneg hr₁.le] at h₁
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere ⟨u, hu⟩, mul_one,
      Real.norm_of_nonneg hr₂.le] at h₂
    exact h₁.trans h₂.symm
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · rw [closedBall_sdiff_ball]; exact (volume : Measure (E p)).addHaar_eq_zero_of_isRadialGraph
      isClosed_sphere.measurableSet hrad
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
/-- **Lemma 1 (`\label{vMF/Bdist}`, Appendix A, lines 708–746)** on the ball of radius $r$. -/
theorem vMFB_dist {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {r : ℝ} (hr : 0 < r) {κ : ℝ} (hκ : 0
    ≤ κ) : ∫ x in closedBall (0 : E p) r, (1 / r ^ p) * exp (κ * ⟪μ, x⟫ / r) = (2 * π *
    vmfSphereConst (p + 2) κ)⁻¹ := by
  have : Nontrivial (E p) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hcont : Continuous fun x : E p ↦ (1 / r ^ p) * exp (κ * ⟪μ, x⟫ / r) := by fun_prop
  have hint : IntegrableOn (fun x : E p ↦ (1 / r ^ p) * exp (κ * ⟪μ, x⟫ / r)) (ball (0 : E p) r) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  rw [setIntegral_closedBall_eq_setIntegral_ball (by omega) r,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Ioo (0 : ℝ) r,
      s ^ (p - 1) • ∫ θ : S p, (1 / r ^ p) * exp (κ * ⟪μ, s • (θ : E p)⟫ / r) ∂σS p =
      (1 / r ^ p) * (s ^ (p - 1) * (vmfSphereConst p (κ * s / r))⁻¹) := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hθ : (fun θ : S p ↦ (1 / r ^ p) * exp (κ * ⟪μ, s • (θ : E p)⟫ / r)) =
        fun θ : S p ↦ (1 / r ^ p) * exp ((κ * s / r) * ⟪μ, (θ : E p)⟫) := by
      ext θ; rw [real_inner_smul_right]; ring_nf
    rw [hθ, integral_const_mul,
      integral_exp_inner_toSphere_eq_inv_vmfSphereConst hp hμ (by positivity), smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    simp only [zero_mul, zero_div, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (by omega : p ≠ 0), sub_zero, Nat.sub_add_cancel (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, sub_add_cancel]
    have hG : Gamma (((p + 2 : ℕ) : ℝ) / 2) = ((p : ℝ) / 2) * Gamma ((p : ℝ) / 2) := by
      rw [show ((p + 2 : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + 1 by push_cast; ring, Gamma_add_one hp_pos.ne']
    have hpi : π ^ (((p + 2 : ℕ) : ℝ) / 2) = π ^ ((p : ℝ) / 2) * π := by
      rw [show ((p + 2 : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + 1 by push_cast; ring, rpow_add_one pi_pos.ne']
    have hG_pos : 0 < Gamma ((p : ℝ) / 2) := Gamma_pos_of_pos hp_pos
    rw [vmfSphereConst_zero, vmfSphereConst_zero, hG, hpi]; field_simp
  · have hrewrite : ∀ s ∈ Ioo (0 : ℝ) r, s ^ (p - 1) * (vmfSphereConst p (κ * s / r))⁻¹ =
          ((2 * π) ^ ((p : ℝ) / 2) * r ^ p / κ ^ p) * ((κ / r) *
            ((κ * s / r) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) (κ * s / r))) := by
      intro s hs; have hs_pos : 0 < s := hs.1; have hts_pos : 0 < κ * s / r := by positivity
      have hs_eq : s = (r / κ) * (κ * s / r) := by field_simp
      have hspow : s ^ (p - 1) = (r / κ) ^ ((p : ℝ) - 1) * (κ * s / r) ^ ((p : ℝ) - 1) := by
        rw [← rpow_natCast s (p - 1), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        conv_lhs => rw [hs_eq]
        exact mul_rpow (by positivity) hts_pos.le
      have hdiv : (κ * s / r) ^ ((p : ℝ) - 1) / (κ * s / r) ^ ((p : ℝ) / 2 - 1) =
          (κ * s / r) ^ ((p : ℝ) / 2) := by
        rw [← rpow_sub hts_pos, show (p : ℝ) - 1 - ((p : ℝ) / 2 - 1) = (p : ℝ) / 2 by ring]
      have hrk : (r / κ) ^ ((p : ℝ) - 1) = r ^ p / κ ^ p * (κ / r) := by
        rw [rpow_sub_one (by positivity), rpow_natCast, div_pow]; field_simp
      rw [vmfSphereConst_of_pos hts_pos, inv_div, hspow, hrk, ← hdiv]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo hrewrite, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) t)
      (a := 0) (b := r) (c := κ / r) (by positivity : κ / r ≠ 0)
    simp only [mul_zero, div_mul_cancel₀ _ hr.ne', smul_eq_mul] at hcomp
    have hcomp' : (∫ x in (0 : ℝ)..r,
        (κ * x / r) ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) (κ * x / r)) =
        (κ / r)⁻¹ * ∫ t in (0 : ℝ)..κ, t ^ ((p : ℝ) / 2) * besselI ((p : ℝ) / 2 - 1) t := by
      simpa only [mul_div_right_comm] using hcomp
    rw [hcomp', mul_inv_cancel_left₀ (by positivity : κ / r ≠ 0),
      integral_rpow_mul_besselI_sub_one hp hκ_pos.le, vmfSphereConst_of_pos hκ_pos]
    have hp2_add : ((p + 2 : ℕ) : ℝ) / 2 - 1 = (p : ℝ) / 2 := by push_cast; ring
    have h2pi : (2 * π) ^ (((p + 2 : ℕ) : ℝ) / 2) = 2 * π * (2 * π) ^ ((p : ℝ) / 2) := by
      rw [show ((p + 2 : ℕ) : ℝ) / 2 = (p : ℝ) / 2 + 1 by push_cast; ring,
        rpow_add_one (by positivity)]; ring
    have hκp : κ ^ p = κ ^ ((p : ℝ) / 2) * κ ^ ((p : ℝ) / 2) := by
      rw [← rpow_add hκ_pos, add_halves, rpow_natCast]
    have hI_pos : 0 < besselI ((p : ℝ) / 2) κ := besselI_pos (by linarith) hκ_pos
    rw [hp2_add, h2pi, hκp]; field_simp
/-- Unit-ball integral identity in the proof of Lemma 1 (`\label{vMF/Bdist}`, lines 721–725). -/
theorem setIntegral_exp_inner_closedBall_one {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {κ : ℝ}
    (hκ : 0 ≤ κ) : ∫ y in closedBall (0 : E p) 1, exp (κ * ⟪μ, y⟫) = (2 * π * vmfSphereConst (p + 2)
    κ)⁻¹ := by simpa using vMFB_dist hp hμ one_pos hκ
/-- Corollary of Lemma 1: $f_{\mathrm{vMFB}}$ integrates to $1$. -/
theorem integral_vmfBallDensity_eq_one {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {r : ℝ} (hr : 0
    < r) {κ : ℝ} (hκ : 0 ≤ κ) : ∫ x : E p, vmfBallDensity p μ r κ x = 1 := by
  have hind : vmfBallDensity p μ r κ = (closedBall (0 : E p) r).indicator
        (fun x ↦ (2 * π * vmfSphereConst (p + 2) κ) * ((1 / r ^ p) * exp (κ * ⟪μ, x⟫ / r))) := by
    ext x; by_cases hx : ‖x‖ ≤ r
    · rw [vmfBallDensity_of_norm_le μ r κ hx,
        indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]; ring
    · rw [vmfBallDensity_of_lt_norm μ r κ (not_le.mp hx),
        indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
  rw [hind, integral_indicator measurableSet_closedBall, integral_const_mul, vMFB_dist hp hμ hr hκ,
    mul_inv_cancel₀ (mul_ne_zero (by positivity) (vmfSphereConst_pos (by omega) κ).ne')]
/-- At $\kappa = 0$, $(2\pi c_{p+2}^{\mathrm{lit}}(0))^{-1}$ differs by factor $2^{p/2}$. -/
theorem inv_two_pi_mul_vmfSphereConstLiteral_zero_eq {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1)
    {r : ℝ} (hr : 0 < r) : (2 * π * vmfSphereConstLiteral (p + 2) 0)⁻¹ = 2 ^ ((p : ℝ) / 2) * ∫ x in
    closedBall (0 : E p) r, (1 / r ^ p) * exp (0 * ⟪μ, x⟫ / r) := by
  rw [vMFB_dist hp hμ hr le_rfl, vmfSphereConst_zero_eq_rpow_mul_literal (p + 2),
    show ((p + 2 : ℕ) : ℝ) / 2 - 1 = (p : ℝ) / 2 by push_cast; ring]; field_simp
/-- **Counterexample to Lemma 1 under the literal printed $\kappa = 0$ formula in Equation (3)**:
for every $p \ge 2$, $\mu \in S^{p-1}$, and $r > 0$, $c_{p+2}^{\mathrm{lit}}(0)$ fails Lemma 1. -/
theorem counterexample_vMFB_dist_zero_literal {p : ℕ} (hp : 2 ≤ p) {μ : E p} (hμ : ‖μ‖ = 1) {r : ℝ}
    (hr : 0 < r) : ∫ x in closedBall (0 : E p) r, (1 / r ^ p) * exp (0 * ⟪μ, x⟫ / r) ≠ (2 * π *
    vmfSphereConstLiteral (p + 2) 0)⁻¹ := by
  rw [inv_two_pi_mul_vmfSphereConstLiteral_zero_eq hp hμ hr]
  have hint_pos : 0 < ∫ x in closedBall (0 : E p) r, (1 / r ^ p) * exp (0 * ⟪μ, x⟫ / r) := by
    rw [vMFB_dist hp hμ hr le_rfl]
    have hc := vmfSphereConst_pos (p := p + 2) (by omega) 0; positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2gt : (1 : ℝ) < 2 ^ ((p : ℝ) / 2) := one_lt_rpow (by norm_num) (by linarith)
  linarith [mul_lt_mul_of_pos_right h2gt hint_pos]

/-! ### 3. Subsection 2.4: EPLS Estimator as a Maximum Likelihood Estimator (Proposition 1) -/
/-- Observation ball radius $r_i = |g(Y_i)| + \|\varepsilon_i\|_2$ in Proposition 1. -/
def eplsRadius {n p : ℕ} (g : ℝ → ℝ) (Y : Fin n → ℝ) (ε : Fin n → E p) (i : Fin n) : ℝ :=
  |g (Y i)| + ‖ε i‖
theorem eplsRadius_def {n p : ℕ} (g : ℝ → ℝ) (Y : Fin n → ℝ) (ε : Fin n → E p) (i : Fin n) :
    eplsRadius g Y ε i = |g (Y i)| + ‖ε i‖ := rfl
/-- Observation concentration $\kappa_i = \theta_n r_i \Phi_i(y_n, Y_{1:n})$ in Proposition 1. -/
def eplsConc {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (Y : Fin n → ℝ) (ε : Fin n → E p) (y : ℝ) (i : Fin n) : ℝ
    := θ * eplsRadius g Y ε i * eplsWeight Y y i
theorem eplsConc_def {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (Y : Fin n → ℝ) (ε : Fin n → E p) (y : ℝ) (i :
    Fin n) : eplsConc θ g Y ε y i = θ * eplsRadius g Y ε i * eplsWeight Y y i := rfl
/-- Baseline factor $\prod_{i=1}^n \frac{2\pi c_{p+2}(\kappa_i)}{r_i^p}$ independent of $\beta$. -/
def eplsCondBaseFactor {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (ε : Fin n → E p) (Y : Fin n → ℝ) (y : ℝ) : ℝ
    := ∏ i : Fin n, 2 * π * vmfSphereConst (p + 2) (eplsConc θ g Y ε y i) / eplsRadius g Y ε i ^ p
theorem eplsCondBaseFactor_pos {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (ε : Fin n → E p) (Y : Fin n → ℝ) (y :
    ℝ) (hr : ∀ i, 0 < eplsRadius g Y ε i) : 0 < eplsCondBaseFactor θ g ε Y y := by
  rw [eplsCondBaseFactor]; refine Finset.prod_pos fun i _ ↦ ?_
  have hc : 0 < vmfSphereConst (p + 2) (eplsConc θ g Y ε y i) := vmfSphereConst_pos (by omega) _
  have hri : 0 < eplsRadius g Y ε i := hr i; positivity
/-- Conditional likelihood $\prod_{i=1}^n f_{\mathrm{vMFB}}(X_i \mid \beta, r_i, \kappa_i)$. -/
def eplsCondLikelihood {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n → ℝ) (y : ℝ) (β
    : E p) : ℝ := ∏ i : Fin n, vmfBallDensity p β (eplsRadius g Y ε i) (eplsConc θ g Y ε y i) (X i)
/-- Joint likelihood in Proposition 1 (line 771). -/
def eplsJointLikelihood {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n → ℝ) (y : ℝ)
    (pYE : ℝ) (β : E p) : ℝ := eplsCondLikelihood θ g X ε Y y β * pYE
/-- Factorization of the conditional $\mathrm{vMFB}$ likelihood (lines 756–767). -/
theorem eplsCondLikelihood_eq {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n → ℝ) (y :
    ℝ) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, eplsRadius g Y ε i ≠ 0) (β : E p) :
    eplsCondLikelihood θ g X ε Y y β = eplsCondBaseFactor θ g ε Y y * exp (θ * ⟪β, eplsVec X Y y⟫)
    := by
  rw [eplsCondLikelihood, eplsCondBaseFactor]
  have hterm : ∀ i : Fin n, vmfBallDensity p β (eplsRadius g Y ε i) (eplsConc θ g Y ε y i) (X i) =
        (2 * π * vmfSphereConst (p + 2) (eplsConc θ g Y ε y i) / (eplsRadius g Y ε i) ^ p) *
          exp (θ * (eplsWeight Y y i * ⟪β, X i⟫)) := fun i ↦ by
    rw [vmfBallDensity_of_norm_le β _ _ (hX i), eplsConc_def]; congr 2; have := hr i; field_simp
  simp_rw [hterm, Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum, inner_eplsVec]
/-- Factorization of the joint likelihood (line 771). -/
theorem eplsJointLikelihood_eq {n p : ℕ} (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n → ℝ) (y
    : ℝ) (pYE : ℝ) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, eplsRadius g Y ε i ≠ 0) (β : E
    p) : eplsJointLikelihood θ g X ε Y y pYE β = (eplsCondBaseFactor θ g ε Y y * pYE) * exp (θ * ⟪β,
    eplsVec X Y y⟫) := by rw [eplsJointLikelihood, eplsCondLikelihood_eq θ g X ε Y y hX hr β]; ring
/-- **Proposition 1 (`\label{prop-MLE}`, conditional MLE)** on $S^{p-1}$. -/
theorem prop_MLE_cond {n p : ℕ} {θ : ℝ} (hθ : 0 < θ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n → ℝ)
    (y : ℝ) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, 0 < eplsRadius g Y ε i) : IsMaxOn
    (eplsCondLikelihood θ g X ε Y y) (S p) (eplsEstimator X Y y) := by
  intro β hβ; rw [mem_sphere_zero_iff_norm] at hβ
  change eplsCondLikelihood θ g X ε Y y β ≤ eplsCondLikelihood θ g X ε Y y (eplsEstimator X Y y)
  have hr_ne : ∀ i, eplsRadius g Y ε i ≠ 0 := fun i ↦ (hr i).ne'
  rw [eplsCondLikelihood_eq θ g X ε Y y hX hr_ne β,
    eplsCondLikelihood_eq θ g X ε Y y hX hr_ne (eplsEstimator X Y y)]
  refine mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (inner_le_inner_eplsEstimator hβ X Y y) hθ.le))
    (eplsCondBaseFactor_pos θ g ε Y y hr).le
/-- **Proposition 1 (`\label{prop-MLE}`, joint MLE)** on $S^{p-1}$. -/
theorem prop_MLE_joint {n p : ℕ} {θ : ℝ} (hθ : 0 < θ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n →
    ℝ) (y : ℝ) {pYE : ℝ} (hpYE : 0 ≤ pYE) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, 0 <
    eplsRadius g Y ε i) : IsMaxOn (eplsJointLikelihood θ g X ε Y y pYE) (S p) (eplsEstimator X Y y)
    := fun _ hβ ↦ mul_le_mul_of_nonneg_right (prop_MLE_cond hθ g X ε Y y hX hr hβ) hpYE
/-- **Proposition 1 (`\label{prop-MLE}`, uniqueness of the conditional and joint MLE)**. -/
theorem prop_MLE_unique {n p : ℕ} {θ : ℝ} (hθ : 0 < θ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n →
    ℝ) (y : ℝ) {pYE : ℝ} (hpYE : 0 < pYE) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, 0 <
    eplsRadius g Y ε i) (hv : eplsVec X Y y ≠ 0) {β : E p} (hβ : ‖β‖ = 1) : (eplsCondLikelihood θ g
    X ε Y y β = eplsCondLikelihood θ g X ε Y y (eplsEstimator X Y y) ↔ β = eplsEstimator X Y y) ∧
    (eplsJointLikelihood θ g X ε Y y pYE β = eplsJointLikelihood θ g X ε Y y pYE (eplsEstimator X Y
    y) ↔ β = eplsEstimator X Y y) := by
  have hr_ne : ∀ i, eplsRadius g Y ε i ≠ 0 := fun i ↦ (hr i).ne'
  have hbase : eplsCondBaseFactor θ g ε Y y ≠ 0 := (eplsCondBaseFactor_pos θ g ε Y y hr).ne'
  have hcond : eplsCondLikelihood θ g X ε Y y β =
      eplsCondLikelihood θ g X ε Y y (eplsEstimator X Y y) ↔ β = eplsEstimator X Y y := by
    rw [eplsCondLikelihood_eq θ g X ε Y y hX hr_ne β,
      eplsCondLikelihood_eq θ g X ε Y y hX hr_ne (eplsEstimator X Y y),
      mul_right_inj' hbase, Real.exp_eq_exp, mul_right_inj' hθ.ne',
      inner_eplsEstimator_eplsVec, inner_eplsVec_eq_norm_iff hβ hv]
  refine ⟨hcond, ?_⟩; rw [eplsJointLikelihood, eplsJointLikelihood, mul_left_inj' hpYE.ne', hcond]

/-! ### 4. Subsections 3.1–3.2: SEPaLS Posterior and Conjugate MAP (Propositions 3 and 4) -/
/-- Unnormalized posterior density from Bayes' rule (line 836). -/
def sepalsUnnormPosterior {n p : ℕ} (π_prior : E p → ℝ) (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y :
    Fin n → ℝ) (y : ℝ) (pYE : ℝ) (β : E p) : ℝ := π_prior β * eplsJointLikelihood θ g X ε Y y pYE β
/-- Canonical SEPaLS posterior kernel in Proposition 3 (`\label{prop-post}`, line 257). -/
def sepalsPosteriorKernel {p : ℕ} (π_prior : E p → ℝ) (K : ℝ) (βml : E p) (β : E p) : ℝ :=
  π_prior β * exp (K * ⟪β, βml⟫)
theorem sepalsPosteriorKernel_def {p : ℕ} (π_prior : E p → ℝ) (K : ℝ) (βml : E p) (β : E p) :
    sepalsPosteriorKernel π_prior K βml β = π_prior β * exp (K * ⟪β, βml⟫) := rfl
theorem sepalsScale_mul_inner_eplsEstimator {n p : ℕ} (θ : ℝ) (X : Fin n → E p) (Y : Fin n → ℝ) (y :
    ℝ) (β : E p) : sepalsScale θ X Y y * ⟪β, eplsEstimator X Y y⟫ = θ * ⟪β, eplsVec X Y y⟫ := by
  rw [← real_inner_smul_right, sepalsScale_smul_eplsEstimator, real_inner_smul_right]
/-- **Proposition 3 (`\label{prop-post}`, Subsection 3.1, lines 250–260 & 832–846)**. -/
theorem prop_post {n p : ℕ} (π_prior : E p → ℝ) (θ : ℝ) (g : ℝ → ℝ) (X ε : Fin n → E p) (Y : Fin n →
    ℝ) (y : ℝ) (pYE : ℝ) (hX : ∀ i, ‖X i‖ ≤ eplsRadius g Y ε i) (hr : ∀ i, eplsRadius g Y ε i ≠ 0)
    (β : E p) : sepalsUnnormPosterior π_prior θ g X ε Y y pYE β = (eplsCondBaseFactor θ g ε Y y *
    pYE) * sepalsPosteriorKernel π_prior (sepalsScale θ X Y y) (eplsEstimator X Y y) β := by
  rw [sepalsUnnormPosterior, eplsJointLikelihood_eq θ g X ε Y y pYE hX hr β,
    sepalsPosteriorKernel_def, sepalsScale_mul_inner_eplsEstimator]; ring
/-- Measure-theoretic formulation of **Proposition 3** via `tilted`. -/
theorem prop_post_tilted {n p : ℕ} (π₀ : Measure (S p)) (θ : ℝ) (X : Fin n → E p) (Y : Fin n → ℝ) (y
    : ℝ) : π₀.tilted (fun β ↦ θ * ⟪(β : E p), eplsVec X Y y⟫) = π₀.tilted (fun β ↦ sepalsScale θ X Y
    y * ⟪(β : E p), eplsEstimator X Y y⟫) := by
  congr 1; ext β; exact (sepalsScale_mul_inner_eplsEstimator θ X Y y (β : E p)).symm
/-- Existence of the SEPaLS posterior mode when $\pi$ is continuous on $S^{p-1}$ (line 262). -/
theorem exists_sepals_mode_of_continuousOn {p : ℕ} (hp : 1 ≤ p) {π_prior : E p → ℝ} (hπ :
    ContinuousOn π_prior (S p)) (K : ℝ) (βml : E p) : ∃ b ∈ S p, IsMaxOn (sepalsPosteriorKernel
    π_prior K βml) (S p) b := by
  have : Nontrivial (E p) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨v, hv⟩ := exists_norm_eq (E p) zero_le_one
  have hcont : ContinuousOn (sepalsPosteriorKernel π_prior K βml) (S p) :=
    hπ.mul (by fun_prop : Continuous fun β : E p ↦ exp (K * ⟪β, βml⟫)).continuousOn
  exact (isCompact_sphere (0 : E p) 1).exists_isMaxOn ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ hcont
@[simp, grind =] theorem conjPostConc_smul_conjMapVec {p : ℕ} (K : ℝ) (βml : E p) (κ₀ : ℝ) (μ₀ : E
    p) : conjPostConc K βml κ₀ μ₀ • conjMapVec K βml κ₀ μ₀ = conjPostParam K βml κ₀ μ₀ := by
  rcases eq_or_ne (conjPostParam K βml κ₀ μ₀) 0 with h0 | hne
  · simp [conjMapVec_def, conjPostConc_def, h0]
  · rw [conjMapVec_def, conjPostConc_def, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
/-- Conjugate posterior kernel identity (Subsection 3.2, line 274). -/
theorem prop_conj_kernel {p : ℕ} (K : ℝ) (βml : E p) (κ₀ : ℝ) (μ₀ : E p) {β : E p} (hβ : ‖β‖ = 1) :
    sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K βml β = vmfSphereConst p κ₀ * exp ⟪β,
    conjPostParam K βml κ₀ μ₀⟫ := by
  rw [sepalsPosteriorKernel_def, vmfSphereDensity_of_norm_eq_one μ₀ κ₀ hβ, mul_assoc, ← exp_add,
    conjPostParam_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm μ₀ β, add_comm]
/-- **Proposition 4 (`\label{prop:conj}`, density proportionality)** to $f_{\mathrm{vMFS}}$. -/
theorem prop_conj_density {p : ℕ} (K : ℝ) (βml : E p) (κ₀ : ℝ) (μ₀ : E p) (β : E p) : vmfSphereConst
    p (conjPostConc K βml κ₀ μ₀) * sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K βml β =
    vmfSphereConst p κ₀ * vmfSphereDensity p (conjMapVec K βml κ₀ μ₀) (conjPostConc K βml κ₀ μ₀) β
    := by
  by_cases hβ : ‖β‖ = 1
  · rw [prop_conj_kernel K βml κ₀ μ₀ hβ, vmfSphereDensity_of_norm_eq_one _ _ hβ,
      ← real_inner_smul_left, conjPostConc_smul_conjMapVec,
      real_inner_comm (conjPostParam K βml κ₀ μ₀) β]; ring
  · simp [sepalsPosteriorKernel_def, vmfSphereDensity_of_norm_ne_one _ _ hβ]
/-- **Proposition 4 (`\label{prop:conj}`, measure-level conjugacy)** via `Measure.tilted`. -/
theorem prop_conj_measure {p : ℕ} (K : ℝ) (βml : E p) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (μ₀ : S p) :
    (vonMisesFisherMeasure μ₀ κ₀).tilted (fun β ↦ K * ⟪(β : E p), βml⟫) =
    vonMisesFisherNaturalMeasure (conjPostParam K βml κ₀ (μ₀ : E p)) := by
  rw [vonMisesFisherMeasure_of_nonneg μ₀ hκ₀, vonMisesFisherNaturalMeasure_def,
    vonMisesFisherNaturalMeasure_def, tilted_tilted (integrable_exp_inner_uniformSphereMeasure _)]
  congr 1; ext β; simp only [Pi.add_apply, conjPostParam_def, inner_add_left, real_inner_smul_left,
    real_inner_comm βml (β : E p), add_comm]
/-- **Proposition 4 (`\label{prop:conj}`, conjugate MAP maximality)** on $S^{p-1}$. -/
theorem prop_conj_isMaxOn {p : ℕ} (hp : 2 ≤ p) (K : ℝ) (βml : E p) (κ₀ : ℝ) (μ₀ : E p) (h :
    conjPostParam K βml κ₀ μ₀ ≠ 0) : IsMaxOn (sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K
    βml) (S p) (conjMapVec K βml κ₀ μ₀) := by
  intro β hβ; rw [mem_sphere_zero_iff_norm] at hβ
  change sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K βml β ≤
    sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K βml (conjMapVec K βml κ₀ μ₀)
  have hμn : ‖conjMapVec K βml κ₀ μ₀‖ = 1 := norm_conjMapVec h
  rw [prop_conj_kernel K βml κ₀ μ₀ hβ, prop_conj_kernel K βml κ₀ μ₀ hμn]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (vmfSphereConst_pos hp κ₀).le
  have h1 : ⟪β, conjPostParam K βml κ₀ μ₀⟫ ≤ ‖conjPostParam K βml κ₀ μ₀‖ := by
    calc ⟪β, conjPostParam K βml κ₀ μ₀⟫
        ≤ ‖β‖ * ‖conjPostParam K βml κ₀ μ₀‖ := real_inner_le_norm β _
      _ = ‖conjPostParam K βml κ₀ μ₀‖ := by rw [hβ, one_mul]
  have h2 : ⟪conjMapVec K βml κ₀ μ₀, conjPostParam K βml κ₀ μ₀⟫ = ‖conjPostParam K βml κ₀ μ₀‖ := by
    rw [conjMapVec_def, conjPostConc_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]
  linarith
/-- **Proposition 4 (`\label{prop:conj}`, uniqueness of the conjugate MAP mode)** on $S^{p-1}$. -/
theorem prop_conj_unique {p : ℕ} (hp : 2 ≤ p) (K : ℝ) (βml : E p) (κ₀ : ℝ) (μ₀ : E p) (h :
    conjPostParam K βml κ₀ μ₀ ≠ 0) {β : E p} (hβ : ‖β‖ = 1) : sepalsPosteriorKernel
    (vmfSphereDensity p μ₀ κ₀) K βml β = sepalsPosteriorKernel (vmfSphereDensity p μ₀ κ₀) K βml
    (conjMapVec K βml κ₀ μ₀) ↔ β = conjMapVec K βml κ₀ μ₀ := by
  have hμn : ‖conjMapVec K βml κ₀ μ₀‖ = 1 := norm_conjMapVec h
  have hκn : 0 < conjPostConc K βml κ₀ μ₀ := norm_pos_iff.mpr h
  have hc_n : vmfSphereConst p (conjPostConc K βml κ₀ μ₀) ≠ 0 := (vmfSphereConst_pos hp _).ne'
  have hc_0 : vmfSphereConst p κ₀ ≠ 0 := (vmfSphereConst_pos hp _).ne'
  rw [← mul_right_inj' hc_n, prop_conj_density K βml κ₀ μ₀ β,
    prop_conj_density K βml κ₀ μ₀ (conjMapVec K βml κ₀ μ₀), mul_right_inj' hc_0,
    vmfSphereDensity_eq_self_iff hp hμn hβ hκn]
/-- Setting $\kappa_0 = 0$ recovers the EPLS estimator $\hat\beta_{\mathrm{ml}}$ (line 298). -/
theorem conjMapVec_zero_conc {p : ℕ} {K : ℝ} (hK : 0 < K) {βml : E p} (hβml : ‖βml‖ = 1) (μ₀ : E p)
    : conjMapVec K βml 0 μ₀ = βml := by
  rw [conjMapVec_def, conjPostConc_def, conjPostParam_def, zero_smul, add_zero, norm_smul,
    Real.norm_of_nonneg hK.le, hβml, mul_one, inv_smul_smul₀ hK.ne']
/-- As $\kappa_0 \to \infty$, $\hat\beta_{\mathrm{map}}^{\mathrm{c}} \to \mu_0$ (line 297). -/
theorem tendsto_conjMapVec_atTop {p : ℕ} (K : ℝ) (βml : E p) {μ₀ : E p} (hμ₀ : ‖μ₀‖ = 1) : Tendsto
    (fun κ₀ : ℝ ↦ conjMapVec K βml κ₀ μ₀) atTop (𝓝 μ₀) := by
  have hw : Tendsto (fun κ₀ : ℝ ↦ (κ₀⁻¹ * K) • βml + μ₀) atTop (𝓝 μ₀) := by
    simpa using ((tendsto_inv_atTop_zero.mul_const K).smul_const βml).add tendsto_const_nhds
  have hnorm : Tendsto (fun κ₀ : ℝ ↦ ‖(κ₀⁻¹ * K) • βml + μ₀‖) atTop (𝓝 1) := by
    simpa [hμ₀] using hw.norm
  have hlim : Tendsto (fun κ₀ : ℝ ↦ ‖(κ₀⁻¹ * K) • βml + μ₀‖⁻¹ • ((κ₀⁻¹ * K) • βml + μ₀))
      atTop (𝓝 μ₀) := by simpa using (hnorm.inv₀ one_ne_zero).smul hw
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ₀ hκ₀
  have hparam : conjPostParam K βml κ₀ μ₀ = κ₀ • ((κ₀⁻¹ * K) • βml + μ₀) := by
    rw [conjPostParam_def, smul_add, smul_smul, mul_inv_cancel_left₀ hκ₀.ne']
  rw [conjMapVec_def, conjPostConc_def, hparam, norm_smul, Real.norm_of_nonneg hκ₀.le,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hκ₀.ne', mul_one]

/-! ### 5. Subsection 3.3: Sparse Laplace Prior on the Sphere and Closed-Form Sparse MAP -/
/-- Normalizing constant $b_p(\lambda)$ of the Laplace prior on $S^{p-1}$. -/
def laplaceSphereNormConst (p : ℕ) (lam : ℝ) : ℝ := ∫ x : S p, exp (-lam * l1Norm (x : E p)) ∂σS p
/-- Laplace prior density $\pi(\beta \mid \lambda)$ on $S^{p-1}$. -/
def laplaceSphereDensity (p : ℕ) (lam : ℝ) (β : E p) : ℝ :=
  if ‖β‖ = 1 then (laplaceSphereNormConst p lam)⁻¹ * exp (-lam * l1Norm β) else 0
theorem laplaceSphereDensity_of_norm_eq_one {p : ℕ} (lam : ℝ) {β : E p} (hβ : ‖β‖ = 1) :
    laplaceSphereDensity p lam β = (laplaceSphereNormConst p lam)⁻¹ * exp (-lam * l1Norm β) := by
  simp [laplaceSphereDensity, hβ]
private theorem continuous_l1Norm (p : ℕ) : Continuous (l1Norm : E p → ℝ) := by
  unfold l1Norm; fun_prop
/-- $b_p(\lambda) > 0$ for $p \ge 1$. -/
theorem laplaceSphereNormConst_pos {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) : 0 < laplaceSphereNormConst p lam
    := by
  have : Nontrivial (E p) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have : NeZero (σS p) := ⟨Measure.toSphere_ne_zero _⟩
  have hcont : Continuous fun x : S p ↦ exp (-lam * l1Norm (x : E p)) := Real.continuous_exp.comp
      (continuous_const.mul ((continuous_l1Norm p).comp continuous_subtype_val))
  exact integral_exp_pos
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
/-- The Laplace prior density $\pi(\cdot \mid \lambda)$ integrates to $1$ over $S^{p-1}$. -/
theorem integral_laplaceSphereDensity_toSphere_eq_one {p : ℕ} (hp : 1 ≤ p) (lam : ℝ) : ∫ x : S p,
    laplaceSphereDensity p lam (x : E p) ∂σS p = 1 := by
  simp_rw [fun x : S p ↦ laplaceSphereDensity_of_norm_eq_one lam (norm_eq_of_mem_sphere x)]
  rw [integral_const_mul, ← laplaceSphereNormConst,
    inv_mul_cancel₀ (laplaceSphereNormConst_pos hp lam).ne']
/-- Equation (6) (`\label{posteriorsparse}`, line 364): sparse posterior kernel on $S^{p-1}$. -/
theorem sepalsPosteriorKernel_laplaceSphereDensity {p : ℕ} (lam K : ℝ) (βml : E p) {β : E p} (hβ :
    ‖β‖ = 1) : sepalsPosteriorKernel (laplaceSphereDensity p lam) K βml β = (laplaceSphereNormConst
    p lam)⁻¹ * exp (K * ⟪β, βml⟫ - lam * l1Norm β) := by
  rw [sepalsPosteriorKernel_def, laplaceSphereDensity_of_norm_eq_one lam hβ, mul_assoc, ← exp_add]
  ring_nf
/-- Shrinkage identity $S_\lambda(x) x - \lambda |S_\lambda(x)| = S_\lambda(x)^2$. -/
theorem shrinkageOp_mul_self_sub_abs {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) : shrinkageOp lam x * x -
    lam * |shrinkageOp lam x| = (shrinkageOp lam x) ^ 2 := by
  by_cases h : lam < |x|
  · have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h; linarith
    have hsq : realSign x ^ 2 = 1 := by
      have habs := abs_realSign_of_ne_zero hx0; nlinarith [sq_abs (realSign x)]
    rw [abs_shrinkageOp hlam, max_eq_left (sub_nonneg.mpr h.le), shrinkageOp_of_lt_abs h]
    calc realSign x * (|x| - lam) * x - lam * (|x| - lam)
        = (realSign x * x) * (|x| - lam) - lam * (|x| - lam) := by ring
      _ = |x| * (|x| - lam) - lam * (|x| - lam) := by rw [realSign_mul_self]
      _ = (|x| - lam) ^ 2 := by ring
      _ = (realSign x * (|x| - lam)) ^ 2 := by rw [mul_pow, hsq, one_mul]
  · rw [shrinkageOp_of_abs_le (not_lt.mp h)]; simp
/-- Coordinate $J_+ / J_-$ shrinkage inequality in Proposition 6. -/
theorem mul_sub_abs_le_mul_shrinkageOp {lam : ℝ} (hlam : 0 ≤ lam) (b x : ℝ) : b * x - lam * |b| ≤ b
    * shrinkageOp lam x := by
  by_cases h : lam < |x|
  · rw [shrinkageOp_of_lt_abs h]
    have hsign : b * (realSign x * (|x| - lam)) = b * x - lam * (b * realSign x) := by
      calc b * (realSign x * (|x| - lam))
          = b * (realSign x * |x|) - lam * (b * realSign x) := by ring
        _ = b * x - lam * (b * realSign x) := by rw [realSign_mul_abs]
    have hle : b * realSign x ≤ |b| := by
      calc b * realSign x ≤ |b * realSign x| := le_abs_self _
        _ = |b| * |realSign x| := abs_mul b (realSign x)
        _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (abs_realSign_le_one x) (abs_nonneg b)
        _ = |b| := mul_one |b|
    rw [hsign]; linarith [mul_le_mul_of_nonneg_left hle hlam]
  · rw [shrinkageOp_of_abs_le (not_lt.mp h), mul_zero]
    have hle : b * x ≤ lam * |b| := by
      calc b * x ≤ |b * x| := le_abs_self _
        _ = |b| * |x| := abs_mul b x
        _ ≤ |b| * lam := mul_le_mul_of_nonneg_left (not_lt.mp h) (abs_nonneg b)
        _ = lam * |b| := mul_comm _ _
    linarith
/-- Sparse log-posterior objective at the sparse MAP equals $\|\tilde\beta\|_2$. -/
theorem sparse_objective_at_sparseMapVec {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (K : ℝ) (βml : E p) (h :
    sparseUnnormVec lam K βml ≠ 0) : K * ⟪sparseMapVec lam K βml, βml⟫ - lam * l1Norm (sparseMapVec
    lam K βml) = ‖sparseUnnormVec lam K βml‖ := by
  have hnorm_pos : 0 < ‖sparseUnnormVec lam K βml‖ := norm_pos_iff.mpr h
  rw [sparseMapVec_def, real_inner_smul_left, l1Norm_smul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  have hsum : K * ⟪sparseUnnormVec lam K βml, βml⟫ -
      lam * l1Norm (sparseUnnormVec lam K βml) = ‖sparseUnnormVec lam K βml‖ ^ 2 := by
    rw [PiLp.inner_apply, l1Norm_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [sparseUnnormVec_apply]
    calc K * (βml j * shrinkageOp lam (K * βml j)) - lam * |shrinkageOp lam (K * βml j)|
        = shrinkageOp lam (K * βml j) * (K * βml j) - lam * |shrinkageOp lam (K * βml j)| := by ring
      _ = shrinkageOp lam (K * βml j) ^ 2 := shrinkageOp_mul_self_sub_abs hlam (K * βml j)
  calc K * (‖sparseUnnormVec lam K βml‖⁻¹ * ⟪sparseUnnormVec lam K βml, βml⟫) -
        lam * (‖sparseUnnormVec lam K βml‖⁻¹ * l1Norm (sparseUnnormVec lam K βml))
      = ‖sparseUnnormVec lam K βml‖⁻¹ *
          (K * ⟪sparseUnnormVec lam K βml, βml⟫ - lam * l1Norm (sparseUnnormVec lam K βml)) := by
        ring
    _ = ‖sparseUnnormVec lam K βml‖⁻¹ * ‖sparseUnnormVec lam K βml‖ ^ 2 := by rw [hsum]
    _ = ‖sparseUnnormVec lam K βml‖ := by rw [sq, inv_mul_cancel_left₀ hnorm_pos.ne']
/-- **Proposition 6 (`\label{prop:sparse}`, upper bound on the sparse log-posterior)**. -/
theorem prop_sparse_bound {p : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (K : ℝ) (βml : E p) {β : E p} (hβ : ‖β‖
    = 1) : K * ⟪β, βml⟫ - lam * l1Norm β ≤ ⟪β, sparseUnnormVec lam K βml⟫ ∧ ⟪β, sparseUnnormVec lam
    K βml⟫ ≤ ‖sparseUnnormVec lam K βml‖ := by
  refine ⟨?_, ?_⟩
  · rw [PiLp.inner_apply, PiLp.inner_apply, l1Norm_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; simp only [sparseUnnormVec_apply]
    calc K * (βml j * β j) - lam * |β j|
        = β j * (K * βml j) - lam * |β j| := by ring
      _ ≤ β j * shrinkageOp lam (K * βml j) := mul_sub_abs_le_mul_shrinkageOp hlam (β j) (K * βml j)
      _ = shrinkageOp lam (K * βml j) * β j := mul_comm _ _
  · calc ⟪β, sparseUnnormVec lam K βml⟫
        ≤ ‖β‖ * ‖sparseUnnormVec lam K βml‖ := real_inner_le_norm β _
      _ = ‖sparseUnnormVec lam K βml‖ := by rw [hβ, one_mul]
/-- **Proposition 6 (`\label{prop:sparse}`, sparse MAP maximality on $S^{p-1}$)**. -/
theorem prop_sparse_isMaxOn {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 ≤ lam) (K : ℝ) (βml : E p) (h :
    sparseUnnormVec lam K βml ≠ 0) : IsMaxOn (sepalsPosteriorKernel (laplaceSphereDensity p lam) K
    βml) (S p) (sparseMapVec lam K βml) := by
  intro β hβ; rw [mem_sphere_zero_iff_norm] at hβ
  change sepalsPosteriorKernel (laplaceSphereDensity p lam) K βml β ≤
    sepalsPosteriorKernel (laplaceSphereDensity p lam) K βml (sparseMapVec lam K βml)
  have hs : ‖sparseMapVec lam K βml‖ = 1 := norm_sparseMapVec h
  rw [sepalsPosteriorKernel_laplaceSphereDensity lam K βml hβ,
    sepalsPosteriorKernel_laplaceSphereDensity lam K βml hs]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (inv_nonneg.mpr (laplaceSphereNormConst_pos hp lam).le)
  rw [sparse_objective_at_sparseMapVec hlam K βml h]
  have hb := prop_sparse_bound hlam K βml hβ; exact hb.1.trans hb.2
/-- **Proposition 6 (`\label{prop:sparse}`, uniqueness of the sparse MAP)** on $S^{p-1}$. -/
theorem prop_sparse_unique {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 ≤ lam) (K : ℝ) (βml : E p) (h :
    sparseUnnormVec lam K βml ≠ 0) {β : E p} (hβ : ‖β‖ = 1) : sepalsPosteriorKernel
    (laplaceSphereDensity p lam) K βml β = sepalsPosteriorKernel (laplaceSphereDensity p lam) K βml
    (sparseMapVec lam K βml) ↔ β = sparseMapVec lam K βml := by
  have hs : ‖sparseMapVec lam K βml‖ = 1 := norm_sparseMapVec h
  rw [sepalsPosteriorKernel_laplaceSphereDensity lam K βml hβ,
    sepalsPosteriorKernel_laplaceSphereDensity lam K βml hs,
    mul_right_inj' (inv_ne_zero (laplaceSphereNormConst_pos hp lam).ne'),
    Real.exp_eq_exp, sparse_objective_at_sparseMapVec hlam K βml h]
  refine ⟨fun heq ↦ ?_, fun h' ↦ h' ▸ sparse_objective_at_sparseMapVec hlam K βml h⟩
  have hb := prop_sparse_bound hlam K βml hβ
  have hinner_eq : ⟪β, sparseUnnormVec lam K βml⟫ = ‖sparseUnnormVec lam K βml‖ :=
    le_antisymm hb.2 (heq ▸ hb.1)
  have hdiff : ‖β - sparseMapVec lam K βml‖ ^ 2 = 0 := by
    have hinner : ⟪β, sparseMapVec lam K βml⟫ = 1 := by
      rw [sparseMapVec_def, real_inner_smul_right, hinner_eq,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    rw [norm_sub_sq_real, hβ, hs, hinner]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
/-- Setting $\lambda = 0$ in the sparse MAP recovers $\hat\beta_{\mathrm{ml}}$ (line 385). -/
theorem prop_sparse_zero_lambda {p : ℕ} {K : ℝ} (hK : 0 < K) {βml : E p} (hβml : ‖βml‖ = 1) :
    sparseMapVec 0 K βml = βml := by
  have hunnorm : sparseUnnormVec 0 K βml = K • βml := by ext j; simp
  rw [sparseMapVec_def, hunnorm, norm_smul, Real.norm_of_nonneg hK.le, hβml, mul_one,
    inv_smul_smul₀ hK.ne']

end Papers.arxiv_2403_09503
end
