module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_09246.ProfileDefs

/-!
# Regulating Rate Design and Appendix Segments 1–2 (arXiv:2408.09246v1)

Formalization of Section 2.4.1 (Maximum Acceleration Level and Regulating Acceleration, Eqs. 19–23,
including the variational characterization of $\alpha_{\min}$ in Eq. 22), Section 2.4.2 (Maximum
Regulating Rate and Slew-Rate Constraint, Eqs. 24–25), and Section 5.1.1–5.1.2 (Appendix:
Derivation of Eq. 28, first and second segments, Eqs. 41–48) of Seungyeop Han, Byeong-Un Jo, and
Koki Ho, *Time Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint*
(`arXiv:2408.09246v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real

/-! ## Section 2.4.1: Maximum Acceleration Level and Regulating Acceleration (Eqs. 19–23) -/

/-- For $x < \eta$, the linear saturation function $\sigma(x; \eta)$ equals $x / \eta$, Eq. (23)
(`AAStemplatev2_0_6.tex:277-282`). -/
theorem linSat_of_lt {x η : ℝ} (hx : x < η) : linSat x η = x / η := by
  rw [linSat_def, ite_eq_left_iff.mpr (fun h => (h hx).elim)]

/-- For $x \ge \eta$, the linear saturation function $\sigma(x; \eta)$ saturates at $1$, Eq. (23)
(`AAStemplatev2_0_6.tex:277-282`). -/
theorem linSat_of_ge {x η : ℝ} (hx : η ≤ x) : linSat x η = 1 := by
  rw [linSat_def, ite_eq_right_iff.mpr (fun h => (not_lt.mpr hx h).elim)]

/-- At $x = 0$ with $\eta > 0$, $\sigma(0; \eta) = 0$, Eq. (23)
(`AAStemplatev2_0_6.tex:277-282`). -/
@[simp]
theorem linSat_zero {η : ℝ} (hη : 0 < η) : linSat 0 η = 0 := by
  rw [linSat_of_lt hη, zero_div]

/-- Nonnegativity of $\sigma(x; \eta)$ for $x \ge 0$ and $\eta > 0$, Eq. (23)
(`AAStemplatev2_0_6.tex:277-283`). -/
theorem linSat_nonneg {x η : ℝ} (hx : 0 ≤ x) (hη : 0 < η) : 0 ≤ linSat x η := by
  rw [linSat_def]
  split_ifs with h
  · exact div_nonneg hx hη.le
  · exact zero_le_one

/-- Upper bound $\sigma(x; \eta) \le 1$ for $\eta > 0$, Eq. (23)
(`AAStemplatev2_0_6.tex:277-283`). -/
theorem linSat_le_one {x η : ℝ} (hη : 0 < η) : linSat x η ≤ 1 := by
  rw [linSat_def]
  split_ifs with h
  · exact (div_le_one hη).mpr h.le
  · exact le_rfl

/-- At $\theta_e = 0$ with $\eta > 0$, the regulating acceleration $\alpha_R$ reduces to
$\alpha_{\min}$, Eq. (21) (`AAStemplatev2_0_6.tex:269-271`). -/
theorem alphaR_zero {η : ℝ} (hη : 0 < η) (αMin αMaxVal : ℝ) :
    alphaR 0 η αMin αMaxVal = αMin := by
  simp [alphaR_def, linSat_zero hη]

/-- For $\theta_e \ge \eta$, the regulating acceleration $\alpha_R$ equals $\alpha_{\max}$,
Eq. (21) (`AAStemplatev2_0_6.tex:269-271`). -/
theorem alphaR_of_ge {θe η : ℝ} (hθ : η ≤ θe) (αMin αMaxVal : ℝ) :
    alphaR θe η αMin αMaxVal = αMaxVal := by
  simp [alphaR_def, linSat_of_ge hθ]

/-- Convex interpolation bounds $\alpha_{\min} \le \alpha_R \le \alpha_{\max}$ whenever
$\theta_e \ge 0$, $\eta > 0$, and $\alpha_{\min} \le \alpha_{\max}$, Eq. (21)
(`AAStemplatev2_0_6.tex:269-283`). -/
theorem alphaMin_le_alphaR_and_alphaR_le_alphaMax {θe η αMin αMaxVal : ℝ}
    (hθ : 0 ≤ θe) (hη : 0 < η) (hle : αMin ≤ αMaxVal) :
    αMin ≤ alphaR θe η αMin αMaxVal ∧ alphaR θe η αMin αMaxVal ≤ αMaxVal := by
  have h0 : 0 ≤ linSat θe η := linSat_nonneg hθ hη
  have h1 : linSat θe η ≤ 1 := linSat_le_one hη
  rw [alphaR_def]
  constructor <;> nlinarith

private theorem vecNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (v : Vec3) :
    vecNorm (c • v) = c * vecNorm v := by
  have hdot : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp only [Fin.sum_univ_three, dotProduct, Pi.smul_apply, smul_eq_mul]
    ring
  rw [vecNorm_def, vecNorm_def, hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem spectral_mulVec_norm_sq {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (x : Vec3) :
    let y : Vec3 := star (hJ.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
    (J *ᵥ x) ⬝ᵥ (J *ᵥ x) = ∑ i : Fin 3, (hJ.eigenvalues i) ^ 2 * (y i) ^ 2 ∧
      x ⬝ᵥ x = ∑ i : Fin 3, (y i) ^ 2 := by
  intro y
  let U : Matrix (Fin 3) (Fin 3) ℝ := hJ.eigenvectorUnitary
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hJ.eigenvectorUnitary
  have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hJ.eigenvectorUnitary
  have hU_dot : ∀ v : Vec3, (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
    intro v
    have hvec : (U *ᵥ v) ᵥ* U = star U *ᵥ (U *ᵥ v) := by
      rw [hUstar, Matrix.mulVec_transpose]
    rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hstarU_U, Matrix.one_mulVec]
  constructor
  · have hJspec : J = U * Matrix.diagonal hJ.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hJ.spectral_theorem
    have hJx : J *ᵥ x = U *ᵥ (Matrix.diagonal hJ.eigenvalues *ᵥ y) := by
      calc
        J *ᵥ x = (U * Matrix.diagonal hJ.eigenvalues * star U) *ᵥ x := by rw [← hJspec]
        _ = (U * (Matrix.diagonal hJ.eigenvalues * star U)) *ᵥ x := by rw [Matrix.mul_assoc]
        _ = U *ᵥ (Matrix.diagonal hJ.eigenvalues *ᵥ y) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hJx, hU_dot]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hxU : x = U *ᵥ y := by
      change x = U *ᵥ (star U *ᵥ x)
      rw [Matrix.mulVec_mulVec, hU_starU, Matrix.one_mulVec]
    rw [hxU, hU_dot]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- For a positive-definite inertia matrix $J$ and unit vector $\hat{\mathbf{x}}$
($\hat{\mathbf{x}} \cdot \hat{\mathbf{x}} = 1$), $\|J \hat{\mathbf{x}}\| > 0$, Eq. (22)
(`AAStemplatev2_0_6.tex:272-275`). -/
theorem vecNorm_mulVec_pos_of_posDef {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {x : Vec3} (hx : x ⬝ᵥ x = 1) :
    0 < vecNorm (J *ᵥ x) := by
  obtain ⟨hJx, hxx⟩ := spectral_mulVec_norm_sq hJ.1 x
  set y : Vec3 := star (hJ.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
  have hmin_pos : 0 < lambdaMin hJ.1 := by
    rw [lambdaMin_def, Finset.lt_inf'_iff]
    intro i _
    exact hJ.eigenvalues_pos i
  have hsum_le :
      (lambdaMin hJ.1) ^ 2 * (∑ i : Fin 3, (y i) ^ 2) ≤
        ∑ i : Fin 3, (hJ.1.eigenvalues i) ^ 2 * (y i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : lambdaMin hJ.1 ≤ hJ.1.eigenvalues i := by
      rw [lambdaMin_def]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have hsq : (lambdaMin hJ.1) ^ 2 ≤ (hJ.1.eigenvalues i) ^ 2 :=
      pow_le_pow_left₀ hmin_pos.le hle 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hpos : 0 < (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := by
    rw [hJx]
    have hy1 : ∑ i : Fin 3, (y i) ^ 2 = 1 := by linarith
    rw [hy1, mul_one] at hsum_le
    exact lt_of_lt_of_le (pow_pos hmin_pos 2) hsum_le
  rw [vecNorm_def]
  exact Real.sqrt_pos.mpr hpos

/-- Spectral upper bound $\|J \hat{\mathbf{x}}\| \le \lambda_{\max}(J)$ for a positive-definite
inertia matrix $J$ and unit vector $\hat{\mathbf{x}}$ ($\hat{\mathbf{x}} \cdot \hat{\mathbf{x}} =
1$), Eq. (22) (`AAStemplatev2_0_6.tex:272-275`). -/
theorem vecNorm_mulVec_le_lambdaMax {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {x : Vec3} (hx : x ⬝ᵥ x = 1) :
    vecNorm (J *ᵥ x) ≤ lambdaMax hJ.1 := by
  obtain ⟨hJx, hxx⟩ := spectral_mulVec_norm_sq hJ.1 x
  set y : Vec3 := star (hJ.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
  have hmax_nonneg : 0 ≤ lambdaMax hJ.1 := by
    rw [lambdaMax_def]
    exact le_trans (hJ.eigenvalues_pos 0).le (Finset.le_sup' _ (Finset.mem_univ 0))
  have hsq_le : (J *ᵥ x) ⬝ᵥ (J *ᵥ x) ≤ (lambdaMax hJ.1) ^ 2 := by
    rw [hJx]
    have hsum :
        ∑ i : Fin 3, (hJ.1.eigenvalues i) ^ 2 * (y i) ^ 2 ≤
          ∑ i : Fin 3, (lambdaMax hJ.1) ^ 2 * (y i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : hJ.1.eigenvalues i ≤ lambdaMax hJ.1 := by
        rw [lambdaMax_def]
        exact Finset.le_sup' _ (Finset.mem_univ i)
      have hsq : (hJ.1.eigenvalues i) ^ 2 ≤ (lambdaMax hJ.1) ^ 2 :=
        pow_le_pow_left₀ (hJ.eigenvalues_pos i).le hle 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [← Finset.mul_sum] at hsum
    have hy1 : ∑ i : Fin 3, (y i) ^ 2 = 1 := by linarith
    rw [hy1, mul_one] at hsum
    exact hsum
  rw [vecNorm_def, ← Real.sqrt_sq hmax_nonneg]
  exact Real.sqrt_le_sqrt hsq_le

/-- Attainment of the spectral norm along the major principal inertia axis: for positive-definite
$J$, there exists a unit vector $\hat{\mathbf{x}}$ with $\|J \hat{\mathbf{x}}\| =
\lambda_{\max}(J)$, Eq. (22) (`AAStemplatev2_0_6.tex:272-275`). -/
theorem exists_unit_vecNorm_mulVec_eq_lambdaMax {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.PosDef) :
    ∃ x : Vec3, x ⬝ᵥ x = 1 ∧ vecNorm (J *ᵥ x) = lambdaMax hJ.1 := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hJ.1.eigenvalues
  let U : Matrix (Fin 3) (Fin 3) ℝ := hJ.1.eigenvectorUnitary
  let e : Vec3 := Pi.single i₀ (1 : ℝ)
  refine ⟨U *ᵥ e, ?_, ?_⟩
  · have hy : star U *ᵥ (U *ᵥ e) = e := by
      rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hJ.1.eigenvectorUnitary,
        Matrix.one_mulVec]
    have hxx := (spectral_mulVec_norm_sq hJ.1 (U *ᵥ e)).2
    change (U *ᵥ e) ⬝ᵥ (U *ᵥ e) = ∑ i : Fin 3, ((star U *ᵥ (U *ᵥ e)) i) ^ 2 at hxx
    rw [hxx, hy, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  · have hy : star U *ᵥ (U *ᵥ e) = e := by
      rw [Matrix.mulVec_mulVec, Unitary.coe_star_mul_self hJ.1.eigenvectorUnitary,
        Matrix.one_mulVec]
    have hJx := (spectral_mulVec_norm_sq hJ.1 (U *ᵥ e)).1
    change (J *ᵥ (U *ᵥ e)) ⬝ᵥ (J *ᵥ (U *ᵥ e)) =
      ∑ i : Fin 3, (hJ.1.eigenvalues i) ^ 2 * ((star U *ᵥ (U *ᵥ e)) i) ^ 2 at hJx
    have hdot : (J *ᵥ (U *ᵥ e)) ⬝ᵥ (J *ᵥ (U *ᵥ e)) = (lambdaMax hJ.1) ^ 2 := by
      rw [hJx, hy]
      have hterm :
          (∑ i : Fin 3, (hJ.1.eigenvalues i) ^ 2 * (e i) ^ 2) = (hJ.1.eigenvalues i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [e]
        · intro j _ hji
          simp [e, Pi.single_eq_of_ne hji]
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hterm, lambdaMax_def, hmax]
    have hmax_nonneg : 0 ≤ lambdaMax hJ.1 := by
      rw [lambdaMax_def, hmax]
      exact (hJ.eigenvalues_pos i₀).le
    rw [vecNorm_def, hdot, Real.sqrt_sq hmax_nonneg]

/-- Lower-bound half of the variational characterization Eq. (22):
$\alpha_{\min} \le \alpha_{\max}(\hat{\mathbf{x}})$ for every unit vector $\hat{\mathbf{x}}$,
under positive-definite $J$, $\gamma \ge 0$, and nonnegative torque margin
(`AAStemplatev2_0_6.tex:272-275`). -/
theorem alphaMin_le_alphaMax {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {γ uMax : ℝ} {ωDDot ωB x : Vec3}
    (hγ : 0 ≤ γ) (hm : 0 ≤ torqueMargin J uMax ωDDot ωB) (hx : x ⬝ᵥ x = 1) :
    alphaMin hJ.1 γ uMax ωDDot ωB ≤ alphaMax J γ uMax ωDDot ωB x := by
  rw [alphaMin_def, alphaMax_def]
  have hpos : 0 < vecNorm (J *ᵥ x) := vecNorm_mulVec_pos_of_posDef hJ hx
  have hle : vecNorm (J *ᵥ x) ≤ lambdaMax hJ.1 := vecNorm_mulVec_le_lambdaMax hJ hx
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hγ hpos hle) hm

/-- Attainment half of the variational characterization Eq. (22): there exists a unit vector
$\hat{\mathbf{x}}$ along the major principal axis achieving
$\alpha_{\max}(\hat{\mathbf{x}}) = \alpha_{\min}$ (`AAStemplatev2_0_6.tex:272-275`). -/
theorem exists_unit_alphaMax_eq_alphaMin {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (γ uMax : ℝ) (ωDDot ωB : Vec3) :
    ∃ x : Vec3, x ⬝ᵥ x = 1 ∧ alphaMax J γ uMax ωDDot ωB x = alphaMin hJ.1 γ uMax ωDDot ωB := by
  obtain ⟨x, hx, hnorm⟩ := exists_unit_vecNorm_mulVec_eq_lambdaMax hJ
  refine ⟨x, hx, ?_⟩
  rw [alphaMax_def, alphaMin_def, hnorm]

/-- Convex interpolation bounds $\alpha_{\min} \le \alpha_R \le \alpha_{\max}(\hat{\mathbf{e}})$
instantiated directly on the inertia matrix $J$ and unit eigen-axis $\hat{\mathbf{e}}$,
Eqs. (20)–(23) (`AAStemplatev2_0_6.tex:263-283`). -/
theorem alphaMin_le_alphaR_and_alphaR_le_alphaMax_of_posDef
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {γ uMax θe η : ℝ} {ωDDot ωB eHat : Vec3}
    (hγ : 0 ≤ γ) (hm : 0 ≤ torqueMargin J uMax ωDDot ωB)
    (he : eHat ⬝ᵥ eHat = 1) (hθ : 0 ≤ θe) (hη : 0 < η) :
    alphaMin hJ.1 γ uMax ωDDot ωB ≤
        alphaR θe η (alphaMin hJ.1 γ uMax ωDDot ωB) (alphaMax J γ uMax ωDDot ωB eHat) ∧
      alphaR θe η (alphaMin hJ.1 γ uMax ωDDot ωB) (alphaMax J γ uMax ωDDot ωB eHat) ≤
        alphaMax J γ uMax ωDDot ωB eHat :=
  alphaMin_le_alphaR_and_alphaR_le_alphaMax hθ hη (alphaMin_le_alphaMax hJ hγ hm he)

/-- Exact norm of the eigen-axis acceleration torque
$\|J (\alpha_{\max}(\hat{\mathbf{e}}) \hat{\mathbf{e}})\| =
\gamma (u_{\max} - \|J {}^{\mathcal{B}}\dot{\boldsymbol{\omega}}_{\mathcal{D}}\|
- \|\boldsymbol{\omega}_{\mathcal{B}} \times J \boldsymbol{\omega}_{\mathcal{B}}\|)$, Eq. (20)
(`AAStemplatev2_0_6.tex:263-266`). -/
theorem vecNorm_mulVec_alphaMax_smul (J : Matrix (Fin 3) (Fin 3) ℝ)
    {γ uMax : ℝ} {ωDDot ωB eHat : Vec3}
    (hJe : 0 < vecNorm (J *ᵥ eHat)) (hγ : 0 ≤ γ)
    (hm : 0 ≤ torqueMargin J uMax ωDDot ωB) :
    vecNorm (J *ᵥ (alphaMax J γ uMax ωDDot ωB eHat • eHat)) =
      γ * torqueMargin J uMax ωDDot ωB := by
  have hα : 0 ≤ alphaMax J γ uMax ωDDot ωB eHat := by
    rw [alphaMax_def]
    exact mul_nonneg (div_nonneg hγ hJe.le) hm
  rw [Matrix.mulVec_smul, vecNorm_smul_of_nonneg hα, alphaMax_def]
  have hne : vecNorm (J *ᵥ eHat) ≠ 0 := ne_of_gt hJe
  field_simp [hne]

/-- Feed-forward torque budget inequality for $\alpha_{\max}(\hat{\mathbf{e}})$ with deceleration
ratio $0 \le \gamma \le 1$, Eq. (20) (`AAStemplatev2_0_6.tex:262-266`). -/
theorem alphaMax_torque_bound (J : Matrix (Fin 3) (Fin 3) ℝ)
    {γ uMax : ℝ} {ωDDot ωB eHat : Vec3}
    (hJe : 0 < vecNorm (J *ᵥ eHat)) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hm : 0 ≤ torqueMargin J uMax ωDDot ωB) :
    vecNorm (J *ᵥ (alphaMax J γ uMax ωDDot ωB eHat • eHat)) +
      vecNorm (J *ᵥ ωDDot) + vecNorm (ωB ⨯₃ (J *ᵥ ωB)) ≤ uMax := by
  rw [vecNorm_mulVec_alphaMax_smul J hJe hγ0 hm]
  have hle : γ * torqueMargin J uMax ωDDot ωB ≤ torqueMargin J uMax ωDDot ωB := by
    nlinarith
  have htm : torqueMargin J uMax ωDDot ωB =
      uMax - vecNorm (J *ᵥ ωDDot) - vecNorm (ωB ⨯₃ (J *ᵥ ωB)) :=
    torqueMargin_def J uMax ωDDot ωB
  linarith

/-! ## Section 2.4.2: Maximum Regulating Rate and Slew-Rate Constraint (Eqs. 19, 24–25) -/

/-- Under the paper's standing assumption $\|\boldsymbol{\omega}_{\mathcal{D}}\|^2 <
\omega_{\max}^2$, the discriminant `omegaRMaxRadicand` in Eqs. (24)–(25) is strictly positive
(`AAStemplatev2_0_6.tex:286-294`). -/
theorem omegaRMaxRadicand_pos {ωD eHat : Vec3} {ωMax : ℝ}
    (hω : ωD ⬝ᵥ ωD < ωMax ^ 2) :
    0 < omegaRMaxRadicand ωD eHat ωMax := by
  rw [omegaRMaxRadicand_def]
  have hsq : 0 ≤ (ωD ⬝ᵥ eHat) ^ 2 := sq_nonneg (ωD ⬝ᵥ eHat)
  linarith

/-- Under $\|\boldsymbol{\omega}_{\mathcal{D}}\|^2 < \omega_{\max}^2$, the maximum regulating rate
$\omega_{R_{\max}}$ in Eq. (24) is strictly positive (`AAStemplatev2_0_6.tex:286-289`). -/
theorem omegaRMax_pos {ωD eHat : Vec3} {ωMax : ℝ}
    (hω : ωD ⬝ᵥ ωD < ωMax ^ 2) :
    0 < omegaRMax ωD eHat ωMax := by
  rw [omegaRMax_def]
  have hlt : (ωD ⬝ᵥ eHat) ^ 2 < omegaRMaxRadicand ωD eHat ωMax := by
    rw [omegaRMaxRadicand_def]
    linarith
  have hsqrt : ωD ⬝ᵥ eHat < Real.sqrt (omegaRMaxRadicand ωD eHat ωMax) := by
    calc
      ωD ⬝ᵥ eHat ≤ |ωD ⬝ᵥ eHat| := le_abs_self (ωD ⬝ᵥ eHat)
      _ = Real.sqrt ((ωD ⬝ᵥ eHat) ^ 2) := (Real.sqrt_sq_eq_abs (ωD ⬝ᵥ eHat)).symm
      _ < Real.sqrt (omegaRMaxRadicand ωD eHat ωMax) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  linarith

/-- Quadratic expansion of $\|\boldsymbol{\omega}_{\mathcal{D}} + \omega_R \hat{\mathbf{e}}\|^2$
along a unit eigen-axis $\hat{\mathbf{e}} \cdot \hat{\mathbf{e}} = 1$, Section 2.4.2
(`AAStemplatev2_0_6.tex:285-289`). -/
theorem dotProduct_add_regulatingRateVec (ωD : Vec3) {eHat : Vec3} (he : eHat ⬝ᵥ eHat = 1)
    (ωR : ℝ) :
    (ωD + regulatingRateVec ωR eHat) ⬝ᵥ (ωD + regulatingRateVec ωR eHat) =
      (ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2 := by
  have h1 : (ωD + regulatingRateVec ωR eHat) ⬝ᵥ (ωD + regulatingRateVec ωR eHat) =
      (ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2 * (eHat ⬝ᵥ eHat) := by
    simp only [regulatingRateVec_def, Fin.sum_univ_three, dotProduct, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [h1, he, mul_one]

/-- Choosing $\omega_R = \omega_{R_{\max}}$ achieves exact equality
$\|\boldsymbol{\omega}_{\mathcal{D}} + \omega_{R_{\max}}\hat{\mathbf{e}}\|^2 = \omega_{\max}^2$ and
$\|\boldsymbol{\omega}_{\mathcal{D}} + \omega_{R_{\max}}\hat{\mathbf{e}}\| = \omega_{\max}$,
Eq. (24) (`AAStemplatev2_0_6.tex:285-289`). -/
theorem omegaRMax_attains_slew_limit {ωD eHat : Vec3} {ωMax : ℝ}
    (he : eHat ⬝ᵥ eHat = 1) (hω : ωD ⬝ᵥ ωD ≤ ωMax ^ 2) (hωMax : 0 ≤ ωMax) :
    (ωD + regulatingRateVec (omegaRMax ωD eHat ωMax) eHat) ⬝ᵥ
        (ωD + regulatingRateVec (omegaRMax ωD eHat ωMax) eHat) = ωMax ^ 2 ∧
      vecNorm (ωD + regulatingRateVec (omegaRMax ωD eHat ωMax) eHat) = ωMax := by
  have hrad : 0 ≤ omegaRMaxRadicand ωD eHat ωMax := by
    rw [omegaRMaxRadicand_def]
    have hsq : 0 ≤ (ωD ⬝ᵥ eHat) ^ 2 := sq_nonneg (ωD ⬝ᵥ eHat)
    linarith
  have hsq_eq :
      (ωD + regulatingRateVec (omegaRMax ωD eHat ωMax) eHat) ⬝ᵥ
        (ωD + regulatingRateVec (omegaRMax ωD eHat ωMax) eHat) = ωMax ^ 2 := by
    rw [dotProduct_add_regulatingRateVec ωD he]
    have hsum : omegaRMax ωD eHat ωMax + (ωD ⬝ᵥ eHat) =
        Real.sqrt (omegaRMaxRadicand ωD eHat ωMax) := by
      rw [omegaRMax_def]
      ring
    have h2 : (omegaRMax ωD eHat ωMax + (ωD ⬝ᵥ eHat)) ^ 2 = omegaRMaxRadicand ωD eHat ωMax := by
      rw [hsum, Real.sq_sqrt hrad]
    rw [omegaRMaxRadicand_def] at h2
    linarith
  refine ⟨hsq_eq, ?_⟩
  rw [vecNorm_def, hsq_eq, Real.sqrt_sq hωMax]

/-- For every regulating rate $0 \le \omega_R \le \omega_{R_{\max}}$, the combined rate satisfies
the slew-rate constraint $\|\boldsymbol{\omega}_{\mathcal{D}} + \boldsymbol{\omega}_R\| \le
\omega_{\max}$, Section 2.4.2 (`AAStemplatev2_0_6.tex:285-289`). -/
theorem slew_rate_constraint_satisfied {ωD eHat : Vec3} {ωMax ωR : ℝ}
    (he : eHat ⬝ᵥ eHat = 1) (hω : ωD ⬝ᵥ ωD ≤ ωMax ^ 2) (hωMax : 0 ≤ ωMax)
    (hωR0 : 0 ≤ ωR) (hωRMax : ωR ≤ omegaRMax ωD eHat ωMax) :
    vecNorm (ωD + regulatingRateVec ωR eHat) ≤ ωMax := by
  let R := omegaRMax ωD eHat ωMax
  have hR_nonneg : 0 ≤ R := le_trans hωR0 hωRMax
  have hR_eq : (ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * R + R ^ 2 = ωMax ^ 2 := by
    rw [← dotProduct_add_regulatingRateVec ωD he R]
    exact (omegaRMax_attains_slew_limit he hω hωMax).1
  have hsq_le :
      (ωD + regulatingRateVec ωR eHat) ⬝ᵥ (ωD + regulatingRateVec ωR eHat) ≤ ωMax ^ 2 := by
    rw [dotProduct_add_regulatingRateVec ωD he ωR]
    by_cases hR0 : R = 0
    · have hωRz : ωR = 0 := le_antisymm (hR0 ▸ hωRMax) hωR0
      rw [hωRz]
      linarith
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hfac :
          R * (ωMax ^ 2 - ((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2)) =
            (R - ωR) * ((ωMax ^ 2 - (ωD ⬝ᵥ ωD)) + R * ωR) := by
        calc
          R * (ωMax ^ 2 - ((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2)) =
              R * (((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * R + R ^ 2) -
                ((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2)) := by rw [hR_eq]
          _ = (R - ωR) * (((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * R + R ^ 2 - (ωD ⬝ᵥ ωD)) + R * ωR) := by
            ring
          _ = (R - ωR) * ((ωMax ^ 2 - (ωD ⬝ᵥ ωD)) + R * ωR) := by rw [hR_eq]
      have hprod_nonneg :
          0 ≤ (R - ωR) * ((ωMax ^ 2 - (ωD ⬝ᵥ ωD)) + R * ωR) := by
        apply mul_nonneg (sub_nonneg.mpr hωRMax)
        have hmul : 0 ≤ R * ωR := mul_nonneg hR_nonneg hωR0
        linarith
      rw [← hfac] at hprod_nonneg
      have hdiff : 0 ≤ ωMax ^ 2 - ((ωD ⬝ᵥ ωD) + 2 * (ωD ⬝ᵥ eHat) * ωR + ωR ^ 2) :=
        nonneg_of_mul_nonneg_right hprod_nonneg hR_pos
      linarith
  rw [vecNorm_def, ← Real.sqrt_sq hωMax]
  exact Real.sqrt_le_sqrt hsq_le

/-- On the sliding manifold $\mathbf{s} = \boldsymbol{\omega}_{\mathcal{D}} + \boldsymbol{\omega}_R
- \boldsymbol{\omega}_{\mathcal{B}} = 0$, any regulating rate $0 \le \omega_R \le \omega_{R_{\max}}$
ensures $\|\boldsymbol{\omega}_{\mathcal{B}}\| \le \omega_{\max}$, Section 2.4.2
(`AAStemplatev2_0_6.tex:285-289`). -/
theorem slew_rate_on_sliding_surface {ωD ωB eHat : Vec3} {ωMax ωR : ℝ}
    (hs : slidingSurface ωD (regulatingRateVec ωR eHat) ωB = 0)
    (he : eHat ⬝ᵥ eHat = 1) (hω : ωD ⬝ᵥ ωD ≤ ωMax ^ 2) (hωMax : 0 ≤ ωMax)
    (hωR0 : 0 ≤ ωR) (hωRMax : ωR ≤ omegaRMax ωD eHat ωMax) :
    vecNorm ωB ≤ ωMax := by
  have hωB : ωB = ωD + regulatingRateVec ωR eHat := by
    rw [slidingSurface_def, sub_eq_zero] at hs
    exact hs.symm
  rw [hωB]
  exact slew_rate_constraint_satisfied he hω hωMax hωR0 hωRMax

/-- When the desired frame is inertially fixed ($\boldsymbol{\omega}_{\mathcal{D}} = 0$),
$\omega_{R_{\max}} = \omega_{\max}$ (`AAStemplatev2_0_6.tex:294`). -/
theorem omegaRMax_inertially_fixed (eHat : Vec3) {ωMax : ℝ} (hω : 0 ≤ ωMax) :
    omegaRMax 0 eHat ωMax = ωMax := by
  simp [omegaRMax_def, omegaRMaxRadicand_def, Real.sqrt_sq hω]

/-- When the desired frame is inertially fixed ($\boldsymbol{\omega}_{\mathcal{D}} = 0$ and
$\dot{\boldsymbol{\omega}}_{\mathcal{D}} = 0$), $\dot{\omega}_{R_{\max}} = 0$
(`AAStemplatev2_0_6.tex:294`). -/
theorem omegaRMaxDot_inertially_fixed (eHat eHatDot : Vec3) (ωMax : ℝ) :
    omegaRMaxDot 0 0 eHat eHatDot ωMax = 0 := by
  simp [omegaRMaxDot_def, omegaDeDot_def]

/-- Chain-rule differentiation of $\omega_{R_{\max}}(t)$ yields $\dot{\omega}_{R_{\max}}$ in
Eq. (25) (`\label{eq:omega_max_dot}`, `AAStemplatev2_0_6.tex:290-294`). -/
theorem hasDerivAt_omegaRMax_scalar (ωD : ℝ → Vec3) (eHat : ℝ → Vec3)
    (ωDDot eHatDot : Vec3) (ωMax t : ℝ)
    (ha : HasDerivAt (fun s => ωD s ⬝ᵥ eHat s) (omegaDeDot (ωD t) ωDDot (eHat t) eHatDot) t)
    (hb : HasDerivAt (fun s => ωD s ⬝ᵥ ωD s) (2 * (ωDDot ⬝ᵥ ωD t)) t)
    (hrad : 0 < omegaRMaxRadicand (ωD t) (eHat t) ωMax) :
    HasDerivAt (fun s => omegaRMax (ωD s) (eHat s) ωMax)
      (omegaRMaxDot (ωD t) ωDDot (eHat t) eHatDot ωMax) t := by
  have ha2 : HasDerivAt (fun s => (ωD s ⬝ᵥ eHat s) ^ 2)
      (2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot) t := by
    convert (ha.pow 2) using 1
    ring
  have hrad_deriv : HasDerivAt (fun s => omegaRMaxRadicand (ωD s) (eHat s) ωMax)
      (2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot -
        2 * (ωDDot ⬝ᵥ ωD t)) t := by
    have h1 : HasDerivAt (fun s => (ωD s ⬝ᵥ eHat s) ^ 2 + ωMax ^ 2)
        (2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot) t :=
      ha2.add_const (ωMax ^ 2)
    have h2 : HasDerivAt (fun s => (ωD s ⬝ᵥ eHat s) ^ 2 + ωMax ^ 2 - (ωD s ⬝ᵥ ωD s))
        (2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot -
          2 * (ωDDot ⬝ᵥ ωD t)) t := h1.sub hb
    have hfn : (fun s => omegaRMaxRadicand (ωD s) (eHat s) ωMax) =
        (fun s => (ωD s ⬝ᵥ eHat s) ^ 2 + ωMax ^ 2 - (ωD s ⬝ᵥ ωD s)) := by
      ext s
      exact omegaRMaxRadicand_def (ωD s) (eHat s) ωMax
    rwa [hfn]
  have hsqrt : HasDerivAt (fun s => Real.sqrt (omegaRMaxRadicand (ωD s) (eHat s) ωMax))
      ((2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot -
        2 * (ωDDot ⬝ᵥ ωD t)) / (2 * Real.sqrt (omegaRMaxRadicand (ωD t) (eHat t) ωMax))) t :=
    hrad_deriv.sqrt (ne_of_gt hrad)
  have hcomb : HasDerivAt
      (fun s => -(ωD s ⬝ᵥ eHat s) + Real.sqrt (omegaRMaxRadicand (ωD s) (eHat s) ωMax))
      (-omegaDeDot (ωD t) ωDDot (eHat t) eHatDot +
        ((2 * (ωD t ⬝ᵥ eHat t) * omegaDeDot (ωD t) ωDDot (eHat t) eHatDot -
          2 * (ωDDot ⬝ᵥ ωD t)) /
          (2 * Real.sqrt (omegaRMaxRadicand (ωD t) (eHat t) ωMax)))) t :=
    ha.neg.add hsqrt
  have hfn2 : (fun s => omegaRMax (ωD s) (eHat s) ωMax) =
      (fun s => -(ωD s ⬝ᵥ eHat s) + Real.sqrt (omegaRMaxRadicand (ωD s) (eHat s) ωMax)) := by
    ext s
    exact omegaRMax_def (ωD s) (eHat s) ωMax
  rw [hfn2, omegaRMaxDot_def]
  convert hcomb using 1
  have hne : Real.sqrt (omegaRMaxRadicand (ωD t) (eHat t) ωMax) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hrad)
  field_simp [hne]

/-! ## Section 5.1.1 (Appendix): First Segment Derivation (Eqs. 41–43) -/

/-- Time derivative of the first-segment velocity profile $\omega(\tau) = \alpha_R
\frac{\tau^2}{2\tau_1}$ is $\alpha(\tau) = \alpha_R \frac{\tau}{\tau_1}$, Eq. (41)
(`AAStemplatev2_0_6.tex:557-563`). -/
theorem hasDerivAt_seg1Omega (αR τ1 τ : ℝ) :
    HasDerivAt (seg1Omega αR τ1) (seg1Alpha αR τ1 τ) τ := by
  have hfn : seg1Omega αR τ1 = fun s : ℝ => αR * (s ^ 2 / (2 * τ1)) :=
    funext (seg1Omega_def αR τ1)
  rw [hfn, seg1Alpha_def]
  have h : HasDerivAt (fun s : ℝ => αR * (s ^ 2 / (2 * τ1)))
      (αR * ((2 * τ ^ (2 - 1) * 1) / (2 * τ1))) τ :=
    (((hasDerivAt_id τ).pow 2).div_const (2 * τ1)).const_mul αR
  convert h using 1
  ring

/-- Time derivative of the first-segment position profile $\theta(\tau) = \alpha_R
\frac{\tau^3}{6\tau_1}$ is $\omega(\tau) = \alpha_R \frac{\tau^2}{2\tau_1}$, Eq. (41)
(`AAStemplatev2_0_6.tex:557-563`). -/
theorem hasDerivAt_seg1Theta (αR τ1 τ : ℝ) :
    HasDerivAt (seg1Theta αR τ1) (seg1Omega αR τ1 τ) τ := by
  have hfn : seg1Theta αR τ1 = fun s : ℝ => αR * (s ^ 3 / (6 * τ1)) :=
    funext (seg1Theta_def αR τ1)
  rw [hfn, seg1Omega_def]
  have h : HasDerivAt (fun s : ℝ => αR * (s ^ 3 / (6 * τ1)))
      (αR * ((3 * τ ^ (3 - 1) * 1) / (6 * τ1))) τ :=
    (((hasDerivAt_id τ).pow 3).div_const (6 * τ1)).const_mul αR
  convert h using 1
  ring

/-- Initial conditions $\omega(0) = 0$ and $\theta(0) = 0$ for the first segment, Eq. (41)
(`AAStemplatev2_0_6.tex:557-564`). -/
theorem seg1_initial_values (αR τ1 : ℝ) :
    seg1Omega αR τ1 0 = 0 ∧ seg1Theta αR τ1 0 = 0 := by
  simp [seg1Omega_def, seg1Theta_def]

/-- Terminal values at $\tau = \tau_1$ for the first segment:
$\alpha(\tau_1) = \alpha_R$, $\omega(\tau_1) = \omega_1 = \frac{1}{2}\alpha_R \tau_1$, and
$\theta(\tau_1) = \theta_1 = \frac{1}{6}\alpha_R \tau_1^2$, Eq. (42)
(`AAStemplatev2_0_6.tex:565-571`). -/
theorem seg1_terminal_values {αR τ1 : ℝ} (hτ1 : τ1 ≠ 0) :
    seg1Alpha αR τ1 τ1 = αR ∧
      seg1Omega αR τ1 τ1 = trapOmega1 αR τ1 ∧
      seg1Theta αR τ1 τ1 = trapTheta1 αR τ1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seg1Alpha_def, div_self hτ1, mul_one]
  · rw [seg1Omega_def, trapOmega1_def]
    field_simp [hτ1]
  · rw [seg1Theta_def, trapTheta1_def]
    field_simp [hτ1]

/-- First-segment position inversion $\theta((6\theta_e \tau_1 / \alpha_R)^{1/3}) = \theta_e$,
Eq. (43) (`AAStemplatev2_0_6.tex:573-576`). -/
theorem seg1Theta_seg1TauOfTheta {αR τ1 θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hθ : 0 ≤ θe) :
    seg1Theta αR τ1 (seg1TauOfTheta αR τ1 θe) = θe := by
  rw [seg1Theta_def, seg1TauOfTheta_def]
  have hbase : 0 ≤ 6 * θe * τ1 / αR := by positivity
  have hcube : ((6 * θe * τ1 / αR) ^ (1 / 3 : ℝ)) ^ 3 = 6 * θe * τ1 / αR := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  rw [hcube]
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hτ1_ne : τ1 ≠ 0 := ne_of_gt hτ1
  field_simp [hα_ne, hτ1_ne]

/-- First-segment elapsed time recovery $\tau(\theta(\tau)) = \tau$ for $\tau \ge 0$, Eq. (43)
(`AAStemplatev2_0_6.tex:573-576`). -/
theorem seg1TauOfTheta_seg1Theta {αR τ1 τ : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ : 0 ≤ τ) :
    seg1TauOfTheta αR τ1 (seg1Theta αR τ1 τ) = τ := by
  rw [seg1TauOfTheta_def, seg1Theta_def]
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hτ1_ne : τ1 ≠ 0 := ne_of_gt hτ1
  have hinner : 6 * (αR * (τ ^ 3 / (6 * τ1))) * τ1 / αR = τ ^ 3 := by
    field_simp [hα_ne, hτ1_ne]
  rw [hinner, ← Real.rpow_natCast τ 3, ← Real.rpow_mul hτ]
  norm_num

/-! ## Section 5.1.2 (Appendix): Second Segment Derivation (Eqs. 44–48) -/

/-- Time derivative of the second-segment velocity profile $\omega(\tau) = \omega_1 + \alpha_R \tau$
is $\alpha(\tau) = \alpha_R$, Eq. (46) (`AAStemplatev2_0_6.tex:588-594`). -/
theorem hasDerivAt_seg2Omega (αR ω1 τ : ℝ) :
    HasDerivAt (seg2Omega αR ω1) (seg2Alpha αR τ) τ := by
  have hfn : seg2Omega αR ω1 = fun s : ℝ => ω1 + αR * s :=
    funext (seg2Omega_def αR ω1)
  rw [hfn, seg2Alpha_def]
  have h : HasDerivAt (fun s : ℝ => ω1 + αR * s) (αR * 1) τ :=
    ((hasDerivAt_id τ).const_mul αR).const_add ω1
  convert h using 1
  ring

/-- Time derivative of the second-segment position profile
$\theta(\tau) = \theta_1 + \omega_1 \tau + \frac{1}{2}\alpha_R \tau^2$ is
$\omega(\tau) = \omega_1 + \alpha_R \tau$, Eq. (46) (`AAStemplatev2_0_6.tex:588-594`). -/
theorem hasDerivAt_seg2Theta (αR ω1 θ1 τ : ℝ) :
    HasDerivAt (seg2Theta αR ω1 θ1) (seg2Omega αR ω1 τ) τ := by
  have hfn : seg2Theta αR ω1 θ1 = fun s : ℝ => θ1 + ω1 * s + (1 / 2 : ℝ) * αR * s ^ 2 :=
    funext (seg2Theta_def αR ω1 θ1)
  rw [hfn, seg2Omega_def]
  have h1 : HasDerivAt (fun s : ℝ => θ1 + ω1 * s) (ω1 * 1) τ :=
    ((hasDerivAt_id τ).const_mul ω1).const_add θ1
  have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * αR * s ^ 2)
      ((1 / 2 : ℝ) * αR * (2 * τ ^ (2 - 1) * 1)) τ :=
    ((hasDerivAt_id τ).pow 2).const_mul ((1 / 2 : ℝ) * αR)
  convert h1.add h2 using 1
  ring

/-- Terminal velocity of the second segment at $\tau = \tau_2$ equals $\omega_2$, Eqs. (44)–(46)
(`AAStemplatev2_0_6.tex:580-594`). -/
theorem seg2_terminal_omega {αR : ℝ} (hα : αR ≠ 0) (τ1 τ3 ωRMaxVal : ℝ) :
    seg2Omega αR (trapOmega1 αR τ1) (trapTau2 αR τ1 τ3 ωRMaxVal) =
      trapOmega2 αR τ3 ωRMaxVal := by
  rw [seg2Omega_def, trapTau2_def]
  field_simp [hα]
  ring

/-- Terminal angle of the second segment at $\tau = \tau_2$ equals $\theta_2$, Eq. (47)
(`AAStemplatev2_0_6.tex:596-598`). -/
theorem seg2_terminal_theta (αR τ1 τ3 ωRMaxVal : ℝ) :
    seg2Theta αR (trapOmega1 αR τ1) (trapTheta1 αR τ1) (trapTau2 αR τ1 τ3 ωRMaxVal) =
      trapTheta2 αR τ1 τ3 ωRMaxVal := by
  rw [seg2Theta_def, trapTheta2_def]

/-- Second-segment quadratic inversion $\theta(\tau(\theta_e)) = \theta_e$ for $\alpha_R > 0$ and
$\theta_e \ge \theta_1$, Eq. (48) (`AAStemplatev2_0_6.tex:600-604`). -/
theorem seg2Theta_seg2TauOfTheta {αR ω1 θ1 θe : ℝ}
    (hα : 0 < αR) (hθ : θ1 ≤ θe) :
    seg2Theta αR ω1 θ1 (seg2TauOfTheta αR ω1 θ1 θe) = θe := by
  rw [seg2Theta_def, seg2TauOfTheta_def]
  have hrad : 0 ≤ ω1 ^ 2 + 2 * αR * (θe - θ1) := by
    have hdiff : 0 ≤ θe - θ1 := sub_nonneg.mpr hθ
    positivity
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hcalc :
      θ1 + ω1 * ((-ω1 + Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1))) / αR) +
        1 / 2 * αR * ((-ω1 + Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1))) / αR) ^ 2 =
      θ1 + (Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1)) ^ 2 - ω1 ^ 2) / (2 * αR) := by
    field_simp [hα_ne]
    ring
  rw [hcalc, Real.sq_sqrt hrad]
  field_simp [hα_ne]
  ring

/-- Velocity along the second segment expressed in terms of $\theta_e$:
$\omega(\tau(\theta_e)) = \sqrt{\omega_1^2 + 2\alpha_R(\theta_e - \theta_1)}$, Eqs. (28) and (48)
(`AAStemplatev2_0_6.tex:325,600-604`). -/
theorem seg2Omega_seg2TauOfTheta {αR ω1 θ1 θe : ℝ} (hα : αR ≠ 0) :
    seg2Omega αR ω1 (seg2TauOfTheta αR ω1 θ1 θe) =
      Real.sqrt (ω1 ^ 2 + 2 * αR * (θe - θ1)) := by
  rw [seg2Omega_def, seg2TauOfTheta_def, mul_div_cancel₀ _ hα]
  ring

end Papers.arxiv_2408_09246
