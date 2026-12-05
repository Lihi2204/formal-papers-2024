module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Yassine Karoui, Remco I. Leine,
   "Extended invariant cones as Nonlinear Normal Modes of inhomogeneous piecewise linear
   systems", arXiv:2407.16096, https://arxiv.org/abs/2407.16096, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2025.105072. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AugmentedExponential
public import PaperLib.Dynamics.HybridSystem.PiecewiseLinearCone
public import Papers.arxiv_2407_16096.MechanicalLure
public import Papers.arxiv_2407_16096.HomogeneousCones
public import Papers.arxiv_2407_16096.AugmentedCones
public import Papers.arxiv_2407_16096.ForcedResponse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jiang 2-DOF Mechanical Oscillator, Energy-Matched Cone Scaling, and Shooting Continuation

Formalization of Subsections 4.2, 5.1, 5.2, and Appendix A of Karoui & Leine (`arXiv:2407.16096`)
under standard Lean axioms:

- **Subsection 4.2**: The 2-DOF bilinear mechanical oscillator of Jiang et al. (2004) with
  unilateral elastic contact, positive definiteness of its mass, stiffness, and transformed
  matrices, invertibility of the Lur'e coordinate transformation $V$, benchmark parameter values,
  characteristic eigenfrequency equation $\omega^4 - 4\omega^2 + 1.5 = 0$ with rational
  enclosures for $\omega_1, \omega_2$, and nonlinear response frequency
  $\omega = 2\pi / (t^- + t^+)$.
- **Invariant Manifold Scaling and Zero-Gap Limit**: Energy-matched cone scaling factor
  $\beta_{\mathrm{approx}} = \sqrt{E_{\mathrm{real}} / E_{\mathrm{cone}}} =
  \sqrt{10^{b_{\mathrm{real}}} / 10^{b_{\mathrm{cone}}}}$ and degeneration of the modified
  invariant cone at $\delta = 0$ to a periodic invariant cone ray.
- **Subsections 5.1 and 5.2**: Proportional damping $C = 0.005 K$, harmonic excitation applied to
  the first mass, forced damped equations of motion for $\delta = 1$ and $\delta = 0$, and
  invariance of the zero-gap hyperplane $\{z_\delta = 0\}$ under the extended Poincaré map.
- **Appendix A**: First-order conservative piecewise-linear state-space formulation, shooting
  boundary-value residual, Newton-Raphson linear system with phase anchor, unit tangent condition,
  and pseudo-arclength continuation predictor-corrector equations.
-/

namespace Papers.arxiv_2407_16096

open scoped Matrix

section JiangOscillator

/-- Mass matrix $M = \mathrm{diag}(m_1, m_2)$ of the 2-DOF oscillator of Jiang et al. (2004). -/
@[expose] public def jiangMassMatrix (m₁ m₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then m₁
    else if i = 1 ∧ j = 1 then m₂
    else 0

/-- Entrywise evaluation of `jiangMassMatrix`. -/
@[simp]
public theorem jiangMassMatrix_apply (m₁ m₂ : ℝ) (i j : Fin 2) :
    jiangMassMatrix m₁ m₂ i j =
      if i = 0 ∧ j = 0 then m₁ else if i = 1 ∧ j = 1 then m₂ else 0 :=
  rfl

/-- Linear stiffness matrix $K = \begin{pmatrix} k_1 & -k_1 \\ -k_1 & k_1 + k_2 \end{pmatrix}$
of the 2-DOF oscillator of Jiang et al. (2004). -/
@[expose] public def jiangStiffnessMatrix (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then k₁
    else if i = 0 ∧ j = 1 then -k₁
    else if i = 1 ∧ j = 0 then -k₁
    else k₁ + k₂

/-- Entrywise evaluation of `jiangStiffnessMatrix`. -/
@[simp]
public theorem jiangStiffnessMatrix_apply (k₁ k₂ : ℝ) (i j : Fin 2) :
    jiangStiffnessMatrix k₁ k₂ i j =
      if i = 0 ∧ j = 0 then k₁
      else if i = 0 ∧ j = 1 then -k₁
      else if i = 1 ∧ j = 0 then -k₁
      else k₁ + k₂ :=
  rfl

/-- Generalized unilateral contact force direction $w = (-1, 0)^\top$ after coordinate
reordering so that $w_0 \neq 0$. -/
@[expose] public def jiangForceDir : Fin 2 → ℝ :=
  fun i : Fin 2 ↦ if i = 0 then -1 else 0

/-- Entrywise evaluation of `jiangForceDir`. -/
@[simp]
public theorem jiangForceDir_apply (i : Fin 2) :
    jiangForceDir i = if i = 0 then -1 else 0 :=
  rfl

/-- Auxiliary damping matrix $\tilde{C} = \tilde{M}$ used in the autonomous modified invariant
cone formulation before enforcing $\alpha = 0$. -/
@[expose] public def jiangDampingMatrix (m₁ m₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  jiangMassMatrix m₁ m₂

/-- Definitional unfolding of `jiangDampingMatrix`. -/
public theorem jiangDampingMatrix_def (m₁ m₂ : ℝ) :
    jiangDampingMatrix m₁ m₂ = jiangMassMatrix m₁ m₂ :=
  rfl

/-- The first component of `jiangForceDir` equals $-1$ and is nonzero, satisfying the
invertibility requirement $w_0 \neq 0$ for the Lur'e coordinate transformation. -/
public theorem jiangForceDir_zero :
    jiangForceDir 0 = -1 ∧ jiangForceDir 0 ≠ 0 :=
  ⟨rfl, by norm_num⟩

/-- Positive definiteness of `jiangMassMatrix m₁ m₂` whenever $m_1 > 0$ and $m_2 > 0$. -/
public theorem jiangMassMatrix_posDef {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (jiangMassMatrix m₁ m₂).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
    have hL : ∀ i : Fin 2,
        (x.sum fun j xj ↦ star (x i) * jiangMassMatrix m₁ m₂ i j * xj) =
        ∑ j : Fin 2, star (x i) * jiangMassMatrix m₁ m₂ i j * x j :=
      fun i ↦ Finsupp.sum_fintype x _ (fun _ ↦ by simp)
    simp_rw [hL, Fin.sum_univ_two, star_trivial, jiangMassMatrix_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, and_false, and_true, one_ne_zero, mul_zero,
      zero_mul, add_zero, zero_add]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext i
      fin_cases i <;> simp [hboth]
    rcases hne with h0 | h1
    · have hpos0 : 0 < m₁ * (x 0) ^ 2 := mul_pos hm₁ (sq_pos_of_ne_zero h0)
      have hnonneg1 : 0 ≤ m₂ * (x 1) ^ 2 := mul_nonneg (le_of_lt hm₂) (sq_nonneg _)
      nlinarith
    · have hnonneg0 : 0 ≤ m₁ * (x 0) ^ 2 := mul_nonneg (le_of_lt hm₁) (sq_nonneg _)
      have hpos1 : 0 < m₂ * (x 1) ^ 2 := mul_pos hm₂ (sq_pos_of_ne_zero h1)
      nlinarith

/-- Positive definiteness of `jiangStiffnessMatrix k₁ k₂` whenever $k_1 > 0$ and $k_2 > 0$. -/
public theorem jiangStiffnessMatrix_posDef {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (jiangStiffnessMatrix k₁ k₂).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    rw [Finsupp.sum_fintype x _ (fun _ ↦ by simp)]
    have hL : ∀ i : Fin 2,
        (x.sum fun j xj ↦ star (x i) * jiangStiffnessMatrix k₁ k₂ i j * xj) =
        ∑ j : Fin 2, star (x i) * jiangStiffnessMatrix k₁ k₂ i j * x j :=
      fun i ↦ Finsupp.sum_fintype x _ (fun _ ↦ by simp)
    simp_rw [hL, Fin.sum_univ_two, star_trivial, jiangStiffnessMatrix_apply]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, and_false, and_true, one_ne_zero]
    have hquad :
        x 0 * k₁ * x 0 + x 0 * -k₁ * x 1 + (x 1 * -k₁ * x 0 + x 1 * (k₁ + k₂) * x 1) =
          k₁ * (x 0 - x 1) ^ 2 + k₂ * (x 1) ^ 2 := by
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext i
      fin_cases i <;> simp [hboth]
    rcases hne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · have hpos0 : 0 < k₁ * (x 0 - x 1) ^ 2 := by
          rw [hx1, sub_zero]
          exact mul_pos hk₁ (sq_pos_of_ne_zero h0)
        have hnonneg1 : 0 ≤ k₂ * (x 1) ^ 2 := mul_nonneg (le_of_lt hk₂) (sq_nonneg _)
        linarith
      · have hnonneg0 : 0 ≤ k₁ * (x 0 - x 1) ^ 2 := mul_nonneg (le_of_lt hk₁) (sq_nonneg _)
        have hpos1 : 0 < k₂ * (x 1) ^ 2 := mul_pos hk₂ (sq_pos_of_ne_zero hx1)
        linarith
    · have hnonneg0 : 0 ≤ k₁ * (x 0 - x 1) ^ 2 := mul_nonneg (le_of_lt hk₁) (sq_nonneg _)
      have hpos1 : 0 < k₂ * (x 1) ^ 2 := mul_pos hk₂ (sq_pos_of_ne_zero h1)
      linarith

/-- Invertibility and two-sided inverse identities for `coordTransformV jiangForceDir` and
`coordTransformVInv jiangForceDir`. -/
public theorem jiangCoordTransformV_invertible :
    coordTransformV jiangForceDir * coordTransformVInv jiangForceDir = 1 ∧
    coordTransformVInv jiangForceDir * coordTransformV jiangForceDir = 1 ∧
    IsUnit (coordTransformV jiangForceDir).det :=
  ⟨coordTransformV_mul_coordTransformVInv jiangForceDir_zero.2,
   coordTransformVInv_mul_coordTransformV jiangForceDir_zero.2,
   isUnit_det_coordTransformV jiangForceDir_zero.2⟩

/-- Positive definiteness of the transformed mass matrix $\tilde{M}$ for the Jiang 2-DOF
oscillator whenever $m_1 > 0$ and $m_2 > 0$. -/
public theorem jiangTildeMass_posDef {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (tildeMass (jiangMassMatrix m₁ m₂) jiangForceDir).PosDef :=
  tildeMass_posDef (jiangMassMatrix_posDef hm₁ hm₂) jiangForceDir_zero.2

/-- Positive definiteness of the transformed stiffness matrix $\tilde{K}$ for the Jiang 2-DOF
oscillator whenever $k_1 > 0$ and $k_2 > 0$. -/
public theorem jiangTildeStiffness_posDef {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (tildeStiffness (jiangStiffnessMatrix k₁ k₂) jiangForceDir).PosDef :=
  tildeStiffness_posDef (jiangStiffnessMatrix_posDef hk₁ hk₂) jiangForceDir_zero.2

/-- Transformed second-order equations of motion residual of the Jiang 2-DOF oscillator in
Lur'e coordinates $\tilde{q}$. -/
public theorem jiangTransformedSecondOrder_eq_transpose_mulVec
    (m₁ m₂ k₁ k₂ α : ℝ) {k_n : ℝ} (hk_n : 0 ≤ k_n) (δ : ℝ) (f : Fin 2 → ℝ) (Ω t : ℝ)
    (q qd qdd : Fin 2 → ℝ) :
    transformedSecondOrderResidual (jiangMassMatrix m₁ m₂) (jiangDampingMatrix m₁ m₂)
        (jiangStiffnessMatrix k₁ k₂) α jiangForceDir k_n δ f Ω t
        (toTransformedPos jiangForceDir δ q)
        (toTransformedVel jiangForceDir qd)
        (toTransformedVel jiangForceDir qdd) =
      (coordTransformVInv jiangForceDir)ᵀ *ᵥ
        secondOrderMechanicalResidual (jiangMassMatrix m₁ m₂) (jiangDampingMatrix m₁ m₂)
          (jiangStiffnessMatrix k₁ k₂) α jiangForceDir k_n δ f Ω t q qd qdd :=
  transformedSecondOrderResidual_eq_transpose_mulVec _ _ _ α jiangForceDir
    jiangForceDir_zero.2 hk_n δ f Ω t q qd qdd

/-- Benchmark first mass $m_1 = 1$ of Jiang et al. (2004). -/
@[expose] public def jiangParamM₁ : ℝ := 1

/-- Benchmark second mass $m_2 = 1$ of Jiang et al. (2004). -/
@[expose] public def jiangParamM₂ : ℝ := 1

/-- Benchmark coupling stiffness $k_1 = 1.5$ of Jiang et al. (2004). -/
@[expose] public def jiangParamK₁ : ℝ := 1.5

/-- Benchmark grounding stiffness $k_2 = 1$ of Jiang et al. (2004). -/
@[expose] public def jiangParamK₂ : ℝ := 1

/-- Benchmark unilateral contact stiffness $k_n = 1.5$ of Jiang et al. (2004). -/
@[expose] public def jiangParamKn : ℝ := 1.5

/-- Benchmark clearance gap length $\delta = 1$ of Jiang et al. (2004). -/
@[expose] public def jiangParamDelta : ℝ := 1

/-- Positive definiteness of the benchmark Jiang mass matrix. -/
public theorem jiangParamMass_posDef :
    (jiangMassMatrix jiangParamM₁ jiangParamM₂).PosDef :=
  jiangMassMatrix_posDef (by norm_num [jiangParamM₁]) (by norm_num [jiangParamM₂])

/-- Positive definiteness of the benchmark Jiang stiffness matrix. -/
public theorem jiangParamStiffness_posDef :
    (jiangStiffnessMatrix jiangParamK₁ jiangParamK₂).PosDef :=
  jiangStiffnessMatrix_posDef (by norm_num [jiangParamK₁]) (by norm_num [jiangParamK₂])

/-- Exact determinant polynomial $\det(K - \omega^2 M) = \omega^4 - 4\omega^2 + 1.5$ of the
underlying linear benchmark oscillator without unilateral contact. -/
public theorem jiangLinearCharPoly_det (ω : ℝ) :
    (jiangStiffnessMatrix jiangParamK₁ jiangParamK₂ -
      (ω ^ 2) • jiangMassMatrix jiangParamM₁ jiangParamM₂).det =
      ω ^ 4 - 4 * ω ^ 2 + 1.5 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, jiangStiffnessMatrix_apply,
    jiangMassMatrix_apply, jiangParamK₁, jiangParamK₂, jiangParamM₁, jiangParamM₂,
    Fin.isValue, ↓reduceIte, zero_ne_one, and_false, and_true, one_ne_zero, smul_eq_mul]
  ring

/-- The squared linear eigenfrequencies $\omega_{1,2}^2 = 2 \mp \sqrt{5/2}$ satisfy the
exact characteristic equation $\omega^4 - 4\omega^2 + 1.5 = 0$. -/
public theorem jiangLinearEigenfreqSq_roots :
    let ω₁_sq : ℝ := 2 - Real.sqrt (5 / 2)
    let ω₂_sq : ℝ := 2 + Real.sqrt (5 / 2)
    ω₁_sq ^ 2 - 4 * ω₁_sq + 1.5 = 0 ∧ ω₂_sq ^ 2 - 4 * ω₂_sq + 1.5 = 0 := by
  intro ω₁_sq ω₂_sq
  have hsq : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp only [ω₁_sq]
    linear_combination hsq
  · dsimp only [ω₂_sq]
    linear_combination hsq

/-- Tight rational brackets $0.647 < \omega_1 < 0.648$ and $1.892 < \omega_2 < 1.893$ for the
linearized eigenfrequencies $\omega_{1,2} = \sqrt{2 \mp \sqrt{5/2}}$ ($\omega_1 \approx 0.6472$,
$\omega_2 \approx 1.8924$). -/
public theorem jiangLinearEigenfreqs_bounds :
    (0.647 : ℝ) < Real.sqrt (2 - Real.sqrt (5 / 2)) ∧
      Real.sqrt (2 - Real.sqrt (5 / 2)) < (0.648 : ℝ) ∧
    (1.892 : ℝ) < Real.sqrt (2 + Real.sqrt (5 / 2)) ∧
      Real.sqrt (2 + Real.sqrt (5 / 2)) < (1.893 : ℝ) := by
  have hlow5 : (1.5811 : ℝ) < Real.sqrt (5 / 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhigh5 : Real.sqrt (5 / 2) < (1.5812 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

/-- Nonlinear oscillation frequency $\omega = 2\pi / (t^- + t^+)$ determined by the sum of the
two segment return times $t^-$ and $t^+$. -/
@[expose] public noncomputable def nonlinearFrequency (t_neg t_pos : ℝ) : ℝ :=
  2 * Real.pi / (t_neg + t_pos)

/-- Definitional unfolding of `nonlinearFrequency`. -/
public theorem nonlinearFrequency_def (t_neg t_pos : ℝ) :
    nonlinearFrequency t_neg t_pos = 2 * Real.pi / (t_neg + t_pos) :=
  rfl

/-- Positivity of `nonlinearFrequency t_neg t_pos` whenever $t^- + t^+ > 0$. -/
public theorem nonlinearFrequency_pos {t_neg t_pos : ℝ} (ht : 0 < t_neg + t_pos) :
    0 < nonlinearFrequency t_neg t_pos :=
  div_pos Real.two_pi_pos ht

/-- Period recovery identity $2\pi / \omega = t^- + t^+$. -/
public theorem two_pi_div_nonlinearFrequency (t_neg t_pos : ℝ) :
    2 * Real.pi / nonlinearFrequency t_neg t_pos = t_neg + t_pos := by
  rw [nonlinearFrequency_def, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]

end JiangOscillator

section EnergyScalingAndZeroGapLimit

/-- Energy-matched cone scaling factor $\beta_{\mathrm{approx}} = \sqrt{E_{\mathrm{real}} /
E_{\mathrm{cone}}}$ matching the quadratic mechanical energy of a cone orbit to a target energy
level $E_{\mathrm{real}}$. -/
@[expose] public noncomputable def energyMatchedScale (E_real E_cone : ℝ) : ℝ :=
  Real.sqrt (E_real / E_cone)

/-- Definitional unfolding of `energyMatchedScale`. -/
public theorem energyMatchedScale_def (E_real E_cone : ℝ) :
    energyMatchedScale E_real E_cone = Real.sqrt (E_real / E_cone) :=
  rfl

/-- Base-$10$ logarithmic energy-matched cone scaling factor
$\beta_{\mathrm{approx}} = \sqrt{10^{b_{\mathrm{real}}} / 10^{b_{\mathrm{cone}}}}$. -/
@[expose] public noncomputable def energyMatchedLogScale (b_real b_cone : ℝ) : ℝ :=
  Real.sqrt ((10 : ℝ) ^ b_real / (10 : ℝ) ^ b_cone)

/-- Definitional unfolding of `energyMatchedLogScale`. -/
public theorem energyMatchedLogScale_def (b_real b_cone : ℝ) :
    energyMatchedLogScale b_real b_cone = Real.sqrt ((10 : ℝ) ^ b_real / (10 : ℝ) ^ b_cone) :=
  rfl

private lemma ten_rpow_log10_eq {E : ℝ} (hE : 0 < E) :
    (10 : ℝ) ^ (Real.log E / Real.log 10) = E := by
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have hlog10_ne : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos h10_pos, mul_div_cancel₀ _ hlog10_ne, Real.exp_log hE]

/-- Equivalence of the base-$10$ logarithmic scaling formula
$\sqrt{10^{b_{\mathrm{real}}} / 10^{b_{\mathrm{cone}}}}$ and $\sqrt{E_{\mathrm{real}} /
E_{\mathrm{cone}}}$ when $b = \log_{10}(E)$ and $E_{\mathrm{real}}, E_{\mathrm{cone}} > 0$. -/
public theorem energyMatchedLogScale_eq_energyMatchedScale
    {E_real E_cone b_real b_cone : ℝ}
    (hE_real : 0 < E_real) (hE_cone : 0 < E_cone)
    (hb_real : b_real = Real.log E_real / Real.log 10)
    (hb_cone : b_cone = Real.log E_cone / Real.log 10) :
    energyMatchedLogScale b_real b_cone = energyMatchedScale E_real E_cone := by
  rw [energyMatchedLogScale_def, energyMatchedScale_def, hb_real, hb_cone,
    ten_rpow_log10_eq hE_real, ten_rpow_log10_eq hE_cone]

/-- Scaling a transformed state $(\tilde{q}_{\mathrm{cone}}, \dot{\tilde{q}}_{\mathrm{cone}},
\delta)$ by $\beta_{\mathrm{approx}} = \sqrt{E_{\mathrm{real}} / E_{\mathrm{cone}}}$ achieves
the exact target mechanical energy $E_{\mathrm{real}}$ whenever $E_{\mathrm{real}} \ge 0$ and
$E_{\mathrm{cone}} > 0$. -/
public theorem transformedEnergyNeg_energyMatched_eq {N : ℕ} [NeZero N]
    (K M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (δ : ℝ)
    (qtilde_cone qdtilde_cone : Fin N → ℝ) {E_real : ℝ}
    (hE_real : 0 ≤ E_real)
    (hE_cone : 0 < transformedEnergyNeg K M w δ qtilde_cone qdtilde_cone) :
    let β_approx : ℝ :=
      energyMatchedScale E_real (transformedEnergyNeg K M w δ qtilde_cone qdtilde_cone)
    transformedEnergyNeg K M w (β_approx * δ)
      (β_approx • qtilde_cone) (β_approx • qdtilde_cone) = E_real := by
  intro β_approx
  rw [transformedEnergyNeg_smul]
  have hsq : β_approx ^ 2 = E_real / transformedEnergyNeg K M w δ qtilde_cone qdtilde_cone :=
    Real.sq_sqrt (div_nonneg hE_real (le_of_lt hE_cone))
  rw [hsq, div_mul_cancel₀ E_real (ne_of_gt hE_cone)]

/-- Zero-gap degeneration of the modified invariant cone to a homogeneous periodic invariant
cone ray: when $\delta = 0$, the autonomous vector field reduces to the homogeneous piecewise
linear branches $A^\pm x$, and any solution $x_0$ of the modified invariant cone problem at
$\delta = 0$ lies on $\Sigma$, is fixed by `poincareMap A_neg A_pos`, and generates an entire
ray $\{\beta x_0 \mid \beta > 0\}$ of periodic orbits with constant period
$t^-(x_0) + t^+(\mathcal{P}^-(x_0))$. -/
public theorem zeroGap_modifiedInvCone_is_periodicCone {n : ℕ} [NeZero n]
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (E : (Fin n ⊕ Unit → ℝ) → ℝ) (x₀ : Fin n → ℝ) (a : ℝ)
    (hmic : modifiedInvConeResidual (fun _ ↦ A_neg) (fun _ ↦ A_pos) b E 0 x₀
      (firstReturnTimeNeg A_neg x₀)
      (firstReturnTimePos A_pos (poincareHalfNeg A_neg x₀)) 0 a = 0) :
    (∀ x : Fin n → ℝ,
      autonomousInhomogRHS A_neg A_pos b 0 x =
        if x 0 < 0 then A_neg *ᵥ x else A_pos *ᵥ x) ∧
    x₀ 0 = 0 ∧
    poincareMap A_neg A_pos x₀ = x₀ ∧
    ∀ {β : ℝ}, 0 < β →
      (β • x₀) 0 = 0 ∧
      poincareMap A_neg A_pos (β • x₀) = β • x₀ ∧
      firstReturnTimeNeg A_neg (β • x₀) +
        firstReturnTimePos A_pos (poincareHalfNeg A_neg (β • x₀)) =
      firstReturnTimeNeg A_neg x₀ +
        firstReturnTimePos A_pos (poincareHalfNeg A_neg x₀) := by
  have hfield : ∀ x : Fin n → ℝ,
      autonomousInhomogRHS A_neg A_pos b 0 x =
        if x 0 < 0 then A_neg *ᵥ x else A_pos *ᵥ x := by
    intro x
    by_cases hx : x 0 < 0
    · rw [autonomousInhomogRHS_of_neg hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        zero_smul, add_zero]
    · have hx' : 0 ≤ x 0 := not_lt.mp hx
      rw [autonomousInhomogRHS_of_nonneg hx', ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        zero_smul, add_zero]
  obtain ⟨hper, hx0, _, _⟩ := modifiedInvConeResidual_eq_zero_iff.mp hmic
  let t_neg : ℝ := firstReturnTimeNeg A_neg x₀
  let t_pos : ℝ := firstReturnTimePos A_pos (poincareHalfNeg A_neg x₀)
  have hproj_eq :
      augStateProj (augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (augState x₀ 0)) =
        poincareMap A_neg A_pos x₀ := by
    have hmap :
        augmentedTwoSegmentMap A_neg A_pos b t_neg t_pos (augState x₀ 0) =
          Sum.elim
            (NormedSpace.exp (t_pos • A_pos) *ᵥ
                (NormedSpace.exp (t_neg • A_neg) *ᵥ x₀ +
                  (t_neg • Matrix.phiOne (t_neg • A_neg)) *ᵥ ((0 : ℝ) • b)) +
              (t_pos • Matrix.phiOne (t_pos • A_pos)) *ᵥ ((0 : ℝ) • b))
            (fun _ ↦ 0) :=
      augmentedTwoSegmentMap_apply_elim A_neg A_pos b t_neg t_pos 0 x₀
    rw [hmap, poincareMap_eq_exp_mulVec]
    simp only [t_neg, t_pos, zero_smul, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]
    rfl
  have hfix : poincareMap A_neg A_pos x₀ = x₀ := by
    rw [← hproj_eq]
    exact hper
  refine ⟨hfield, hx0, hfix, fun {β} hβ ↦ ⟨by simp [hx0], ?_, ?_⟩⟩
  · rw [(poincareMaps_smul A_neg A_pos x₀ (poincareHalfNeg A_neg x₀) hβ).2.2, hfix]
  · have ht1 : firstReturnTimeNeg A_neg (β • x₀) = t_neg :=
      (firstReturnTimes_smul A_neg A_pos x₀ (poincareHalfNeg A_neg x₀) hβ).1
    have hhalf : poincareHalfNeg A_neg (β • x₀) = β • poincareHalfNeg A_neg x₀ :=
      (poincareMaps_smul A_neg A_pos x₀ (poincareHalfNeg A_neg x₀) hβ).1
    have ht2 : firstReturnTimePos A_pos (poincareHalfNeg A_neg (β • x₀)) = t_pos := by
      rw [hhalf]
      exact (firstReturnTimes_smul A_neg A_pos x₀ (poincareHalfNeg A_neg x₀) hβ).2
    rw [ht1, ht2]

end EnergyScalingAndZeroGapLimit

section ForcedDampedJiangSystem

/-- Proportional damping matrix $C = 0.005 K$ used in the harmonically forced damped Jiang
oscillator (Subsections 5.1 and 5.2). -/
@[expose] public def jiangProportionalDamping (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (0.005 : ℝ) • jiangStiffnessMatrix k₁ k₂

/-- Definitional unfolding of `jiangProportionalDamping`. -/
public theorem jiangProportionalDamping_def (k₁ k₂ : ℝ) :
    jiangProportionalDamping k₁ k₂ = (0.005 : ℝ) • jiangStiffnessMatrix k₁ k₂ :=
  rfl

/-- Harmonic external forcing vector $f = f_{\mathrm{amp}} (1, 0)^\top$ applied to the first
mass $m_1$ (Subsections 5.1 and 5.2). -/
@[expose] public def jiangHarmonicForceVec (f_amp : ℝ) : Fin 2 → ℝ :=
  fun i : Fin 2 ↦ if i = 0 then f_amp else 0

/-- Entrywise evaluation of `jiangHarmonicForceVec`. -/
@[simp]
public theorem jiangHarmonicForceVec_apply (f_amp : ℝ) (i : Fin 2) :
    jiangHarmonicForceVec f_amp i = if i = 0 then f_amp else 0 :=
  rfl

/-- Benchmark harmonic forcing amplitude $f_{\mathrm{amp}} = 0.05$ (Subsections 5.1 and 5.2). -/
@[expose] public def jiangHarmonicForceAmp : ℝ := 0.05

/-- Second-order equations of motion residual
$M \ddot{q} + C \dot{q} + K q - w \lambda - f \cos(\Omega t)$ for the harmonically forced damped
Jiang 2-DOF oscillator with benchmark parameters $m_1 = m_2 = 1$, $k_1 = k_n = 1.5$, $k_2 = 1$,
and $C = 0.005 K$. -/
@[expose] public noncomputable def jiangForcedDampedResidual (δ f_amp Ω t : ℝ)
    (q qd qdd : Fin 2 → ℝ) : Fin 2 → ℝ :=
  secondOrderMechanicalResidual (jiangMassMatrix 1 1) (jiangProportionalDamping 1.5 1)
    (jiangStiffnessMatrix 1.5 1) 1 jiangForceDir 1.5 δ (jiangHarmonicForceVec f_amp)
    Ω t q qd qdd

/-- Definitional unfolding of `jiangForcedDampedResidual`. -/
public theorem jiangForcedDampedResidual_def (δ f_amp Ω t : ℝ)
    (q qd qdd : Fin 2 → ℝ) :
    jiangForcedDampedResidual δ f_amp Ω t q qd qdd =
      secondOrderMechanicalResidual (jiangMassMatrix 1 1) (jiangProportionalDamping 1.5 1)
        (jiangStiffnessMatrix 1.5 1) 1 jiangForceDir 1.5 δ (jiangHarmonicForceVec f_amp)
        Ω t q qd qdd :=
  rfl

/-- Invariance of the zero-gap coordinate $z_\delta = 0$ under the extended two-segment map
$\mathcal{P}_{\mathrm{ext}}$: when $\delta = 0$ and `extStateGap z₀ = 0`, the gap coordinate
remains identically zero after traversing both subsystems (Subsection 5.2). -/
public theorem forcedZeroGap_gapCoord_invariant {n : ℕ}
    (A_neg A_pos : Matrix (Fin n) (Fin n) ℝ) (bt b : Fin n → ℝ)
    (Ω t_neg t_pos : ℝ) (z₀ : Fin n ⊕ Fin 3 → ℝ)
    (hzδ : extStateGap z₀ = 0) :
    extStateGap (extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀) = 0 := by
  have h20 : harmonicRotMatrix (Ω * (t_neg + t_pos)) 2 0 = 0 := rfl
  have h21 : harmonicRotMatrix (Ω * (t_neg + t_pos)) 2 1 = 0 := rfl
  have h22 : harmonicRotMatrix (Ω * (t_neg + t_pos)) 2 2 = 1 := rfl
  have hrow :
      (harmonicRotMatrix (Ω * (t_neg + t_pos)) *ᵥ fun j ↦ z₀ (Sum.inr j)) 2 =
        z₀ (Sum.inr 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21, h22, zero_mul, one_mul,
      zero_add]
  have hgap : extStateGap (extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀) =
      extTwoSegmentMap A_neg A_pos bt b Ω t_neg t_pos z₀ (Sum.inr 2) := rfl
  rw [hgap, extTwoSegmentMap_inr, hrow]
  exact hzδ

end ForcedDampedJiangSystem

section ShootingAndContinuation

/-- Negative-subregion stiffness matrix $K^- = K$ of the conservative autonomous oscillator
(Appendix A). -/
@[expose] public def physicalStiffnessNeg {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  K

/-- Definitional unfolding of `physicalStiffnessNeg`. -/
public theorem physicalStiffnessNeg_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    physicalStiffnessNeg K = K :=
  rfl

/-- Nonnegative-subregion stiffness matrix $K^+ = K + k_n w w^\top$ including the unilateral
contact spring stiffness (Appendix A). -/
@[expose] public def physicalStiffnessPos {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  K + k_n • Matrix.vecMulVec w w

/-- Definitional unfolding of `physicalStiffnessPos`. -/
public theorem physicalStiffnessPos_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (k_n : ℝ) :
    physicalStiffnessPos K w k_n = K + k_n • Matrix.vecMulVec w w :=
  rfl

/-- First-order conservative state matrix
$A^- = \begin{pmatrix} 0 & I \\ -M^{-1} K^- & 0 \end{pmatrix}$ in physical coordinates
$(q^\top, \dot{q}^\top)^\top \in \mathbb{R}^N \oplus \mathbb{R}^N$ (Appendix A). -/
@[expose] public noncomputable def physicalStateMatrixNeg {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-M⁻¹ * physicalStiffnessNeg K) 0

/-- Definitional unfolding of `physicalStateMatrixNeg`. -/
public theorem physicalStateMatrixNeg_def {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) :
    physicalStateMatrixNeg M K =
      Matrix.fromBlocks 0 1 (-M⁻¹ * physicalStiffnessNeg K) 0 :=
  rfl

/-- First-order conservative state matrix
$A^+ = \begin{pmatrix} 0 & I \\ -M^{-1} K^+ & 0 \end{pmatrix}$ in physical coordinates
$(q^\top, \dot{q}^\top)^\top \in \mathbb{R}^N \oplus \mathbb{R}^N$ (Appendix A). -/
@[expose] public noncomputable def physicalStateMatrixPos {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-M⁻¹ * physicalStiffnessPos K w k_n) 0

/-- Definitional unfolding of `physicalStateMatrixPos`. -/
public theorem physicalStateMatrixPos_def {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n : ℝ) :
    physicalStateMatrixPos M K w k_n =
      Matrix.fromBlocks 0 1 (-M⁻¹ * physicalStiffnessPos K w k_n) 0 :=
  rfl

/-- Piecewise-linear conservative vector field $g(z)$ in physical coordinates
$z = (q^\top, \dot{q}^\top)^\top$ switching across $g = w^\top q - \delta = 0$ (Appendix A). -/
@[expose] public noncomputable def physicalConservativeField {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    (z : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  if 0 < contactGap w δ (fun i ↦ z (Sum.inl i)) then
    physicalStateMatrixPos M K w k_n *ᵥ z
  else
    physicalStateMatrixNeg M K *ᵥ z

/-- Definitional unfolding of `physicalConservativeField`. -/
public theorem physicalConservativeField_def {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    (z : Fin N ⊕ Fin N → ℝ) :
    physicalConservativeField M K w k_n δ z =
      if 0 < contactGap w δ (fun i ↦ z (Sum.inl i)) then
        physicalStateMatrixPos M K w k_n *ᵥ z
      else
        physicalStateMatrixNeg M K *ᵥ z :=
  rfl

/-- Along the contact interface $g(q) = 0$, `physicalConservativeField` evaluates to the
negative-subregion branch `physicalStateMatrixNeg M K *ᵥ z`, and both linear branches
`physicalStateMatrixPos M K w k_n *ᵥ z` and `physicalStateMatrixNeg M K *ᵥ z` coincide
whenever $w^\top q = 0$ (in particular, on the homogeneous zero-gap interface $\delta = 0$). -/
public theorem physicalConservativeField_eq_of_contactGap_zero {N : ℕ}
    (M K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (k_n δ : ℝ)
    (z : Fin N ⊕ Fin N → ℝ)
    (hg : contactGap w δ (fun i ↦ z (Sum.inl i)) = 0) :
    physicalConservativeField M K w k_n δ z = physicalStateMatrixNeg M K *ᵥ z ∧
      (dotProduct w (fun i ↦ z (Sum.inl i)) = 0 →
        physicalStateMatrixPos M K w k_n *ᵥ z = physicalStateMatrixNeg M K *ᵥ z) := by
  refine ⟨?_, fun hdot ↦ ?_⟩
  · rw [physicalConservativeField_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [hg])
  have hrank : Matrix.vecMulVec w w *ᵥ (fun i ↦ z (Sum.inl i)) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hsum :
        (∑ j : Fin N, w i * w j * z (Sum.inl j)) =
          w i * ∑ j : Fin N, w j * z (Sum.inl j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hdot' : ∑ j : Fin N, w j * z (Sum.inl j) = 0 := hdot
    rw [hsum, hdot', mul_zero]
  ext idx
  rcases idx with i | i
  · simp [physicalStateMatrixPos_def, physicalStateMatrixNeg_def, Matrix.fromBlocks_mulVec]
  · simp only [physicalStateMatrixPos_def, physicalStateMatrixNeg_def, physicalStiffnessPos_def,
      physicalStiffnessNeg_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
      Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hcomp : (z ∘ Sum.inl) = fun j ↦ z (Sum.inl j) := rfl
    rw [hcomp, ← Matrix.mulVec_mulVec (fun j ↦ z (Sum.inl j)) (-M⁻¹) (Matrix.vecMulVec w w),
      hrank, Matrix.mulVec_zero, smul_zero, add_zero]

/-- Two-point periodicity boundary-value shooting residual
$H(z_{p0}, T) := z_p(T, z_{p0}) - z_{p0}$ (Appendix A). -/
@[expose] public def shootingResidual {m : ℕ}
    (flow : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (z_p0 : Fin m → ℝ) (T : ℝ) :
    Fin m → ℝ :=
  flow T z_p0 - z_p0

/-- Definitional unfolding of `shootingResidual`. -/
public theorem shootingResidual_def {m : ℕ}
    (flow : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (z_p0 : Fin m → ℝ) (T : ℝ) :
    shootingResidual flow z_p0 T = flow T z_p0 - z_p0 :=
  rfl

/-- Vanishing of the shooting residual is equivalent to $T$-periodicity $z_p(T, z_{p0}) = z_{p0}$.
-/
public theorem shootingResidual_eq_zero_iff {m : ℕ}
    (flow : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (z_p0 : Fin m → ℝ) (T : ℝ) :
    shootingResidual flow z_p0 T = 0 ↔ flow T z_p0 = z_p0 :=
  sub_eq_zero

/-- Left-hand side of the anchored Newton-Raphson shooting linear system
$\begin{pmatrix} \Phi - I & g_0 \\ g_0^\top & 0 \end{pmatrix}
\begin{pmatrix} \Delta z \\ \Delta T \end{pmatrix}$ (Appendix A). -/
@[expose] public def shootingNewtonLinearSystem {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ : Fin m → ℝ) (Δz : Fin m → ℝ) (ΔT : ℝ) :
    (Fin m → ℝ) × ℝ :=
  ((Φ - 1) *ᵥ Δz + ΔT • g₀, dotProduct g₀ Δz)

/-- Definitional unfolding of `shootingNewtonLinearSystem`. -/
public theorem shootingNewtonLinearSystem_def {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ : Fin m → ℝ) (Δz : Fin m → ℝ) (ΔT : ℝ) :
    shootingNewtonLinearSystem Φ g₀ Δz ΔT =
      ((Φ - 1) *ᵥ Δz + ΔT • g₀, dotProduct g₀ Δz) :=
  rfl

/-- Characterization of solutions $(\Delta z, \Delta T)$ to the anchored Newton-Raphson shooting
system with right-hand side $(-H, 0)$ (Appendix A). -/
public theorem shootingNewtonLinearSystem_iff {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ H Δz : Fin m → ℝ) (ΔT : ℝ) :
    shootingNewtonLinearSystem Φ g₀ Δz ΔT = (-H, 0) ↔
      (Φ - 1) *ᵥ Δz + ΔT • g₀ = -H ∧ dotProduct g₀ Δz = 0 := by
  simp only [shootingNewtonLinearSystem_def, Prod.mk.injEq]

/-- Unit-norm branch tangent vector condition for pseudo-arclength continuation:
$(\Phi - I) p_z + p_T g_0 = 0$, $g_0^\top p_z = 0$, and $\|p_z\|_2^2 + p_T^2 = 1$
(Appendix A). -/
@[expose] public def IsContinuationTangent {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ : Fin m → ℝ) (p_z : Fin m → ℝ) (p_T : ℝ) : Prop :=
  (Φ - 1) *ᵥ p_z + p_T • g₀ = 0 ∧
    dotProduct g₀ p_z = 0 ∧
    dotProduct p_z p_z + p_T ^ 2 = 1

/-- Negating a unit continuation tangent vector yields the opposite-orientation unit tangent
vector along the branch (Appendix A). -/
public theorem isContinuationTangent_neg {m : ℕ}
    {Φ : Matrix (Fin m) (Fin m) ℝ} {g₀ p_z : Fin m → ℝ} {p_T : ℝ}
    (htan : IsContinuationTangent Φ g₀ p_z p_T) :
    IsContinuationTangent Φ g₀ (-p_z) (-p_T) := by
  rcases htan with ⟨hlin, hanch, hnorm⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (Φ - 1) *ᵥ (-p_z) + (-p_T) • g₀ = -((Φ - 1) *ᵥ p_z + p_T • g₀) := by
        rw [Matrix.mulVec_neg, neg_smul, neg_add]
      _ = 0 := by rw [hlin, neg_zero]
  · rw [dotProduct_neg, hanch, neg_zero]
  · rw [neg_dotProduct, dotProduct_neg, neg_neg, neg_sq]
    exact hnorm

/-- Pseudo-arclength continuation predictor step
$(\tilde{z}_{p0}, \tilde{T}) = (z_{p0}, T) + s (p_z, p_T)$ with step size $s$ (Appendix A). -/
@[expose] public def continuationPredictor {m : ℕ}
    (z_p0 : Fin m → ℝ) (T s : ℝ) (p_z : Fin m → ℝ) (p_T : ℝ) :
    (Fin m → ℝ) × ℝ :=
  (z_p0 + s • p_z, T + s * p_T)

/-- Definitional unfolding of `continuationPredictor`. -/
public theorem continuationPredictor_def {m : ℕ}
    (z_p0 : Fin m → ℝ) (T s : ℝ) (p_z : Fin m → ℝ) (p_T : ℝ) :
    continuationPredictor z_p0 T s p_z p_T = (z_p0 + s • p_z, T + s * p_T) :=
  rfl

/-- Left-hand side of the overdetermined pseudo-arclength continuation corrector linear system
combining the shooting linearization, phase anchor, and tangent orthogonality constraint
$p_z^\top \Delta z + p_T \Delta T = 0$ (Appendix A). -/
@[expose] public def continuationCorrectorLinearSystem {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ p_z : Fin m → ℝ) (p_T : ℝ)
    (Δz : Fin m → ℝ) (ΔT : ℝ) :
    (Fin m → ℝ) × ℝ × ℝ :=
  ((Φ - 1) *ᵥ Δz + ΔT • g₀, dotProduct g₀ Δz, dotProduct p_z Δz + p_T * ΔT)

/-- Definitional unfolding of `continuationCorrectorLinearSystem`. -/
public theorem continuationCorrectorLinearSystem_def {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ p_z : Fin m → ℝ) (p_T : ℝ)
    (Δz : Fin m → ℝ) (ΔT : ℝ) :
    continuationCorrectorLinearSystem Φ g₀ p_z p_T Δz ΔT =
      ((Φ - 1) *ᵥ Δz + ΔT • g₀, dotProduct g₀ Δz, dotProduct p_z Δz + p_T * ΔT) :=
  rfl

/-- Characterization of solutions $(\Delta z, \Delta T)$ to the pseudo-arclength continuation
corrector system with right-hand side $(-H, 0, 0)$ (Appendix A). -/
public theorem continuationCorrectorLinearSystem_iff {m : ℕ}
    (Φ : Matrix (Fin m) (Fin m) ℝ) (g₀ p_z H Δz : Fin m → ℝ) (p_T ΔT : ℝ) :
    continuationCorrectorLinearSystem Φ g₀ p_z p_T Δz ΔT = (-H, 0, 0) ↔
      (Φ - 1) *ᵥ Δz + ΔT • g₀ = -H ∧
      dotProduct g₀ Δz = 0 ∧
      dotProduct p_z Δz + p_T * ΔT = 0 := by
  simp only [continuationCorrectorLinearSystem_def, Prod.mk.injEq]

/-- Pseudo-arclength hyperplane invariance: starting from the predictor
$(\tilde{z}_{p0}, \tilde{T}) = \mathrm{continuationPredictor}(z_{p0}, T, s, p_z, p_T)$ along a
unit tangent $(p_z, p_T)$, any corrector update $(\tilde{z}_{p0} + \Delta z, \tilde{T} +
\Delta T)$ satisfying the orthogonality condition $p_z^\top \Delta z + p_T \Delta T = 0$ stays
on the pseudo-arclength hyperplane at signed arclength $s$ from $(z_{p0}, T)$. -/
public theorem continuationCorrector_preserves_arclength_hyperplane {m : ℕ}
    {Φ : Matrix (Fin m) (Fin m) ℝ} {g₀ p_z H Δz : Fin m → ℝ} {p_T ΔT s : ℝ}
    (z_p0 : Fin m → ℝ) (T : ℝ)
    (htan : IsContinuationTangent Φ g₀ p_z p_T)
    (hcorr : continuationCorrectorLinearSystem Φ g₀ p_z p_T Δz ΔT = (-H, 0, 0)) :
    let pred := continuationPredictor z_p0 T s p_z p_T
    dotProduct p_z ((pred.1 + Δz) - z_p0) + p_T * ((pred.2 + ΔT) - T) = s := by
  intro pred
  obtain ⟨_, _, horth⟩ := (continuationCorrectorLinearSystem_iff Φ g₀ p_z H Δz p_T ΔT).mp hcorr
  have hdz : (pred.1 + Δz) - z_p0 = s • p_z + Δz := by
    simp [pred, continuationPredictor_def]
    abel
  have hdT : (pred.2 + ΔT) - T = s * p_T + ΔT := by
    simp [pred, continuationPredictor_def]
    ring
  rw [hdz, hdT, dotProduct_add, dotProduct_smul, smul_eq_mul]
  calc
    s * dotProduct p_z p_z + dotProduct p_z Δz + p_T * (s * p_T + ΔT) =
        s * (dotProduct p_z p_z + p_T ^ 2) + (dotProduct p_z Δz + p_T * ΔT) := by ring
    _ = s * 1 + 0 := by rw [htan.2.2, horth]
    _ = s := by ring

end ShootingAndContinuation

section SourceDiscrepancyCounterexamples

/-- Counterexample for Eq. (36): for $n = 1$,
$A^- = A^+ = 0$, $b = 1$, $x = 0$, $\delta = 1$, $t^- = 2$, and $t^+ = 3$, the exact upper
component of $\exp(t^+ \tilde{A}^+)\exp(t^- \tilde{A}^-) \begin{pmatrix} x \\ \delta \end{pmatrix}
- \begin{pmatrix} x \\ \delta \end{pmatrix}$ equals $5$, whereas the untimed expression
$\exp(t^+ A^+)(\exp(t^- A^-) x + \varphi_1(t^- A^-) b \delta) + \varphi_1(t^+ A^+) b \delta - x$
evaluates to $2$. -/
public theorem erratum_saad_time_factor_counterexample :
    let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b1 : Fin 1 → ℝ := fun _ ↦ 1
    let x0 : Fin 1 → ℝ := 0
    let δ : ℝ := 1
    let t_neg : ℝ := 2
    let t_pos : ℝ := 3
    (augmentedTwoSegmentMap A0 A0 b1 t_neg t_pos (Sum.elim x0 fun _ : Unit ↦ δ) -
      Sum.elim x0 fun _ : Unit ↦ δ) (Sum.inl 0) = 5 ∧
      (NormedSpace.exp (t_pos • A0) *ᵥ
        (NormedSpace.exp (t_neg • A0) *ᵥ x0 + Matrix.phiOne (t_neg • A0) *ᵥ (δ • b1)) +
        Matrix.phiOne (t_pos • A0) *ᵥ (δ • b1) - x0) 0 = 2 ∧
      (5 : ℝ) ≠ 2 := by
  dsimp only
  rw [augmentedTwoSegmentMap_sub_self_elim]
  simp [NormedSpace.exp_zero, Matrix.phiOne_zero, Matrix.mulVec, dotProduct]
  norm_num

/-- Counterexample for the typographical slip $\omega = 2\pi / (t^- + t^-)$ in Subsection 4.2:
for asymmetric half-return times $t^- = 1$ and $t^+ = 2$, the true angular frequency
$\omega = 2\pi / (t^- + t^+) = 2\pi / 3$ differs from $2\pi / (t^- + t^-) = \pi$. -/
public theorem erratum_nonlinearFrequency_counterexample :
    nonlinearFrequency 1 2 = 2 * Real.pi / 3 ∧
      nonlinearFrequency 1 2 ≠ 2 * Real.pi / (1 + 1) := by
  refine ⟨?_, ?_⟩
  · simp [nonlinearFrequency]
    norm_num
  · simp only [nonlinearFrequency]
    intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (1 : ℝ) + 2 = 3 := by norm_num
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1, h2] at h
    have hmul : (2 * Real.pi / 3) * 6 = (2 * Real.pi / 2) * 6 := congrArg (· * 6) h
    linarith [Real.pi_pos]

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2407_16096
