module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.DeSitterFluxRegularity

import Mathlib.MeasureTheory.Group.Integral

/-!
# Theorem 15 Mass-Scaling Discrepancy & End-to-End Fokker–Planck Balance Laws on `DeSitterSpace n`

Building on `DeSitterFluxRegularity`, this module establishes:

1. **Polynomial-moment integrability, chart-derivative domination & closed-form particle current**
   for the smooth global Fokker–Planck solution `deSitterExponentialDistribution n m σ β`.
2. **Formal counterexamples for the Theorem 15 mass-scaling discrepancy (`main.tex:838, 848`)**:
   at `n = 1, m = 2, σ = 1, β = 1` (`H = 1 / 8`), we formally disprove both the `m²`-weighted
   self-adjointness relation (`not_massShellVerticalLaplacian_weighted_selfAdjoint_at_mass_two`)
   and the unscaled `(σ² / 2) n 𝒥` formula (`not_div_energyMomentum_unscaled_at_mass_two`).
3. **End-to-end unconditional instantiation (`deSitter_fokkerPlanck_balance_laws`)**:
   simultaneous instantiation of `SatisfiesMassShellFokkerPlanck`, Theorem 13 (`div_g 𝒥 = 0`),
   strictly positive Cauchy patch flux conservation, strict Theorem 14 (`0 < div_g 𝒮`), sharp
   Theorem 15 (`div_g 𝒯 = (σ² n / (2 m²)) 𝒥 ≠ 0`), and Corollary 16 (`div_g(div_g 𝒯) = 0`) with
   zero unproved equality or regularity hypotheses.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Polynomial Moments, Chart Domination & Closed-Form Particle Current -/

section ExponentialMomentsAndDomination

/-- Any continuous fiber functional `P : DeSitterSpace n → ℝ` with polynomial growth
`|P z| ≤ A * (1 + ‖z‖)^k` is integrable against `deSitterExponentialDistribution` on
`(U^m_x M, σ^m_x)` (`m > 0`, `β > 0`). -/
theorem integrable_poly_deSitterExponential {n : ℕ} (H : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (σ : ℝ) (x : DeSitterSpace n) {P : DeSitterSpace n → ℝ} (hP_cont : Continuous P)
    {A : ℝ} {k : ℕ} (hA : 0 ≤ A)
    (hP_le : ∀ z : DeSitterSpace n, |P z| ≤ A * (1 + ‖z‖) ^ k) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        P (tangentToModel v.1) * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩)
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  rw [integrable_massShellHyperbolicMeasure_iff (deSitterIsLorentzianMetric n H) hb hm]
  let M_x : ℝ := max 1 (Real.exp (-H * x 0))
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  have hcont_V : Continuous (fun w : Fin n → ℝ ↦
      deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
    refine (deSitterFrameRaw n H x).toLinearMap.continuous_of_finiteDimensional.comp ?_
    rw [continuous_pi_iff]
    rintro ⟨_ | i, hi⟩
    · exact (contDiff_massShellTimeCoord hm).continuous
    · exact continuous_apply (⟨i, by omega⟩ : Fin n)
  have hcont : Continuous (fun w : Fin n → ℝ ↦
      (m / massShellTimeCoord m w) •
        (P (tangentToModel (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1) *
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)) := by
    have hdens : Continuous (fun w : Fin n → ℝ ↦ m / massShellTimeCoord m w) :=
      continuous_const.div (contDiff_massShellTimeCoord hm).continuous
        fun w ↦ (massShellTimeCoord_pos hm w).ne'
    have hP_c : Continuous (fun w : Fin n → ℝ ↦
        P (tangentToModel
          (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1)) := by
      have heq : (fun w : Fin n → ℝ ↦
          P (tangentToModel
            (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1)) =
          P ∘ (fun w ↦ deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w)) := by
        ext w; rw [massShellCoordHomeomorph_apply_coe]; rfl
      rw [heq]; exact hP_cont.comp hcont_V
    have hf_c : Continuous (fun w : Fin n → ℝ ↦
        deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) := by
      have heq : (fun w : Fin n → ℝ ↦
          deSitterExponentialDistribution n m σ β
            ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩) =
          (fun r ↦ C_x * Real.exp (-β * r)) ∘ massShellTimeCoord m :=
        funext fun w ↦ deSitterExponential_coord_eq n H hm σ β x w
      rw [heq]
      exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).comp
        (contDiff_massShellTimeCoord hm).continuous
    exact hdens.smul (hP_c.mul hf_c)
  refine integrable_of_le_pow_massShellTimeCoord_mul_exp hm hβ
    (A * (m⁻¹ + M_x) ^ k * C_x) k hcont fun w ↦ ?_
  set R := massShellTimeCoord m w
  have hR_pos : 0 < R := massShellTimeCoord_pos hm w
  have hm_le_R : m ≤ R := by
    conv_lhs => rw [← Real.sqrt_sq hm.le]
    rw [show R = massShellTimeCoord m w from rfl, massShellTimeCoord_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)))
  have hdens_le : m / R ≤ 1 := (div_le_one hR_pos).mpr hm_le_R
  have h1_le : 1 ≤ m⁻¹ * R := by
    rw [inv_mul_eq_div, one_le_div hm]; exact hm_le_R
  have hnorm_le :
      1 + ‖tangentToModel
          (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1‖ ≤
        (m⁻¹ + M_x) * R := by
    rw [massShellCoordHomeomorph_apply_coe]
    have hn := norm_deSitterFrameRaw_massShell_le H x hm w
    calc 1 + ‖deSitterFrameRaw n H x (prependCoord R w)‖
        ≤ m⁻¹ * R + M_x * R := add_le_add h1_le hn
      _ = (m⁻¹ + M_x) * R := by ring
  rw [smul_eq_mul, deSitterExponential_coord_eq n H hm σ β x w, abs_mul, abs_mul, abs_mul,
    abs_of_pos (div_pos hm hR_pos), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hP_w : |P (tangentToModel
      (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1)| ≤
      A * ((m⁻¹ + M_x) ^ k * R ^ k) := by
    calc |P (tangentToModel
          (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1)|
        ≤ A * (1 + ‖tangentToModel
            (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1‖) ^ k :=
          hP_le _
      _ ≤ A * ((m⁻¹ + M_x) * R) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hnorm_le k) hA
      _ = A * ((m⁻¹ + M_x) ^ k * R ^ k) := by rw [mul_pow]
  calc (m / R) * (|P (tangentToModel
          (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1)| *
        (C_x * Real.exp (-β * R)))
      ≤ 1 * ((A * ((m⁻¹ + M_x) ^ k * R ^ k)) * (C_x * Real.exp (-β * R))) := by gcongr
    _ = (A * (m⁻¹ + M_x) ^ k * C_x) * R ^ k * Real.exp (-β * R) := by ring

private lemma norm_coord_le_one_add_norm {n : ℕ} (z : DeSitterSpace n) (K : Fin (1 + n)) :
    |z K| ≤ 1 + ‖z‖ :=
  (Real.norm_eq_abs (z K) ▸ norm_le_pi_norm z K).trans (le_add_of_nonneg_left zero_le_one)

/-- Entropy-moment integrability on `(U^m_x M, σ^m_x)` for `deSitterExponentialDistribution`. -/
theorem integrable_entropy_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (σ : ℝ) (x : DeSitterSpace n) (α : TangentSpace 𝓘(ℝ, DeSitterSpace n) x →ₗ[ℝ] ℝ) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α v.1 * (deSitterExponentialDistribution n m σ β ⟨x, v.1⟩ *
          Real.log (deSitterExponentialDistribution n m σ β ⟨x, v.1⟩)))
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  let α_raw : DeSitterSpace n →ₗ[ℝ] ℝ := α
  let αE : DeSitterSpace n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap α_raw
  let c₀ : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0
  have hcongr :
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        α v.1 * (deSitterExponentialDistribution n m σ β ⟨x, v.1⟩ *
          Real.log (deSitterExponentialDistribution n m σ β ⟨x, v.1⟩))) =
      fun v ↦ (αE (tangentToModel v.1) *
          (c₀ - β * tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0)) *
        deSitterExponentialDistribution n m σ β ⟨x, v.1⟩ := by
    ext v
    have hlog : Real.log (deSitterExponentialDistribution n m σ β ⟨x, v.1⟩) =
        c₀ - β * tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0 := by
      rw [deSitterExponentialDistribution_def]
      dsimp only [c₀]
      exact Real.log_exp _
    have hα : α v.1 = αE (tangentToModel v.1) := rfl
    rw [hlog, hα]; ring
  rw [hcongr]
  have hcont : Continuous (fun z : DeSitterSpace n ↦ αE z * (c₀ - β * z 0)) :=
    αE.continuous.mul (continuous_const.sub (continuous_const.mul (deSitterProj n 0).continuous))
  refine integrable_poly_deSitterExponential H hm hβ σ x hcont (k := 2)
    (A := ‖αE‖ * (|c₀| + β)) (by positivity) fun z ↦ ?_
  have hα_le : |αE z| ≤ ‖αE‖ * (1 + ‖z‖) :=
    (αE.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hl_le : |c₀ - β * z 0| ≤ (|c₀| + β) * (1 + ‖z‖) := by
    calc |c₀ - β * z 0|
        ≤ |c₀| + |β * z 0| := abs_sub _ _
      _ = |c₀| * 1 + β * |z 0| := by rw [mul_one, abs_mul β (z 0), abs_of_pos hβ]
      _ ≤ |c₀| * (1 + ‖z‖) + β * (1 + ‖z‖) := by
          gcongr
          · linarith [norm_nonneg z]
          · exact norm_coord_le_one_add_norm z 0
      _ = (|c₀| + β) * (1 + ‖z‖) := by ring
  rw [abs_mul]
  calc |αE z| * |c₀ - β * z 0|
      ≤ (‖αE‖ * (1 + ‖z‖)) * ((|c₀| + β) * (1 + ‖z‖)) :=
        mul_le_mul hα_le hl_le (abs_nonneg _) (by positivity)
    _ = (‖αE‖ * (|c₀| + β)) * (1 + ‖z‖) ^ 2 := by ring

private lemma boostToMassShellFrame_pt_and_vel {n : ℕ} {H m : ℝ} (hm : 0 < m)
    {x : DeSitterSpace n}
    (u₀ : RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x)
    (v : MassShellFiber (deSitterTimeOrientation n H) m x) :
    (⟨(boostToMassShellFrame hm u₀ v).1,
        m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0⟩ :
        TotalSpace (DeSitterSpace n)
          (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n))) = ⟨x, v.1⟩ ∧
      tangentToModel (I := 𝓘(ℝ, DeSitterSpace n))
        (m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0) =
        tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 :=
  ⟨by rw [boostToMassShellFrame_vel hm u₀ v]; rfl,
   congrArg (tangentToModel (I := 𝓘(ℝ, DeSitterSpace n))) (boostToMassShellFrame_vel hm u₀ v)⟩

/-- Integrability of `‖grad_{ℍ_x} f‖² / f` on `(U^m_x M, σ^m_x)` for
`deSitterExponentialDistribution`. -/
theorem integrable_gradNormSq_div_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n)
    (u₀ : RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        massShellFiberGradNormSq m (deSitterExponentialDistribution n m σ β)
          (boostToMassShellFrame hm u₀ v) /
          deSitterExponentialDistribution n m σ β ⟨x, v.1⟩)
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  have hcongr :
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        massShellFiberGradNormSq m (deSitterExponentialDistribution n m σ β)
          (boostToMassShellFrame hm u₀ v) /
          deSitterExponentialDistribution n m σ β ⟨x, v.1⟩) =
      fun v ↦ (β ^ 2 * ((tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0) ^ 2 / m ^ 2 - 1)) *
        deSitterExponentialDistribution n m σ β ⟨x, v.1⟩ := by
    ext v
    obtain ⟨hpt, hv0_eq⟩ := boostToMassShellFrame_pt_and_vel hm u₀ v
    rw [massShellFiberGradNormSq_deSitterExponential hm (boostToMassShellFrame hm u₀ v),
      hv0_eq, hpt]
    have hf_ne := (deSitterExponentialDistribution_pos n m σ β ⟨x, v.1⟩).ne'
    field_simp [hf_ne]
  rw [hcongr]
  have hcont : Continuous (fun z : DeSitterSpace n ↦ β ^ 2 * ((z 0) ^ 2 / m ^ 2 - 1)) :=
    continuous_const.mul ((((deSitterProj n 0).continuous.pow 2).div_const (m ^ 2)).sub
      continuous_const)
  refine integrable_poly_deSitterExponential H hm hβ σ x hcont (k := 2)
    (A := β ^ 2 * (1 / m ^ 2 + 1)) (by positivity) fun z ↦ ?_
  have hz0_sq : (z 0) ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_coord_le_one_add_norm z 0) 2
  have h1_sq : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  rw [abs_mul, abs_of_pos (sq_pos_of_pos hβ)]
  have hsub_le : |(z 0) ^ 2 / m ^ 2 - 1| ≤ (1 / m ^ 2 + 1) * (1 + ‖z‖) ^ 2 := by
    calc |(z 0) ^ 2 / m ^ 2 - 1|
        ≤ |(z 0) ^ 2 / m ^ 2| + |1| := abs_sub _ _
      _ = (1 / m ^ 2) * (z 0) ^ 2 + 1 := by
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), abs_one]; ring
      _ ≤ (1 / m ^ 2) * (1 + ‖z‖) ^ 2 + (1 + ‖z‖) ^ 2 := by gcongr
      _ = (1 / m ^ 2 + 1) * (1 + ‖z‖) ^ 2 := by ring
  calc β ^ 2 * |(z 0) ^ 2 / m ^ 2 - 1|
      ≤ β ^ 2 * ((1 / m ^ 2 + 1) * (1 + ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = (β ^ 2 * (1 / m ^ 2 + 1)) * (1 + ‖z‖) ^ 2 := by ring

/-- Strict positivity of `∫_{U^m_x M} (‖grad_{ℍ_x} f‖² / f) dσ^m_x` for `1 ≤ n`, `m > 0`, `β > 0`.
-/
theorem integral_gradNormSq_div_deSitterExponential_pos {n : ℕ} (hn : 1 ≤ n) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n)
    (u₀ : RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x) :
    0 < ∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
      massShellFiberGradNormSq m (deSitterExponentialDistribution n m σ β)
        (boostToMassShellFrame hm u₀ v) /
        deSitterExponentialDistribution n m σ β ⟨x, v.1⟩
      ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  have hint_fib := integrable_gradNormSq_div_deSitterExponential n H hm hβ σ x u₀
  have hint_w := (integrable_massShellHyperbolicMeasure_iff
    (deSitterIsLorentzianMetric n H) hb hm _).mp hint_fib
  rw [integral_massShellHyperbolicMeasure_eq (deSitterIsLorentzianMetric n H) hb hm]
  let C_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0)
  let φ : (Fin n → ℝ) → ℝ := fun w ↦
    (m / massShellTimeCoord m w) *
      ((β ^ 2 * (( ∑ j : Fin n, (w j) ^ 2) / m ^ 2)) *
        (C_x * Real.exp (-β * massShellTimeCoord m w)))
  have hφ_eq :
      (fun w : Fin n → ℝ ↦
        (m / massShellTimeCoord m w) •
          (massShellFiberGradNormSq m (deSitterExponentialDistribution n m σ β)
            (boostToMassShellFrame hm u₀
              (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w)) /
            deSitterExponentialDistribution n m σ β
              ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)) = φ := by
    ext w
    let v := massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w
    obtain ⟨hpt, hv0_eq⟩ := boostToMassShellFrame_pt_and_vel hm u₀ v
    have hv0 : tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0 = massShellTimeCoord m w := by
      dsimp only [v]
      rw [massShellCoordHomeomorph_apply_coe]
      change deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m w) w) 0 = _
      rw [deSitterFrameRaw_zero, prependCoord_zero]
    have hsq : (massShellTimeCoord m w) ^ 2 / m ^ 2 - 1 = (∑ j : Fin n, (w j) ^ 2) / m ^ 2 := by
      have hm_ne : m ≠ 0 := hm.ne'
      have hs := massShellTimeCoord_sq (m := m) w
      field_simp [hm_ne]
      linarith
    rw [smul_eq_mul,
      massShellFiberGradNormSq_deSitterExponential hm (boostToMassShellFrame hm u₀ v),
      hv0_eq, hpt, hv0, hsq,
      deSitterExponential_coord_eq n H hm σ β x w]
    have hf_ne : C_x * Real.exp (-β * massShellTimeCoord m w) ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    dsimp only [φ, C_x]
    field_simp [hf_ne]
  rw [hφ_eq] at hint_w ⊢
  have hφ_cont : Continuous φ := by
    have hR_c := (contDiff_massShellTimeCoord (n := n) hm).continuous
    have hsum_c : Continuous (fun w : Fin n → ℝ ↦ ∑ j : Fin n, (w j) ^ 2) := by
      suffices ∀ s : Finset (Fin n), Continuous (fun w : Fin n → ℝ ↦ ∑ j ∈ s, (w j) ^ 2) from
        this Finset.univ
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert j s hjs ih =>
        simp_rw [Finset.sum_insert hjs]; exact ((continuous_apply j).pow 2).add ih
    exact (continuous_const.div hR_c fun w ↦ (massShellTimeCoord_pos hm w).ne').mul
      ((continuous_const.mul (hsum_c.div_const (m ^ 2))).mul
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hR_c))))
  have hφ_nn : 0 ≤ φ := fun w ↦ by
    dsimp only [φ]
    have hR_pos := massShellTimeCoord_pos hm w
    have hs_nn : 0 ≤ ∑ j : Fin n, (w j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)
    have hC_pos : 0 < C_x := Real.exp_pos _
    positivity
  let w₀ : Fin n → ℝ := fun _ ↦ 1
  have hφ_ne : φ w₀ ≠ 0 := by
    refine (?_ : 0 < φ w₀).ne'
    dsimp only [φ, w₀]
    have hR_pos := massShellTimeCoord_pos hm (fun _ : Fin n ↦ (1 : ℝ))
    have hC_pos : 0 < C_x := Real.exp_pos _
    have hs_pos : 0 < ∑ _ : Fin n, (1 : ℝ) ^ 2 := by
      simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr hn
    positivity
  exact integral_pos_of_integrable_nonneg_ne_zero hφ_cont hint_w hφ_nn hφ_ne

/-- Integrability of `Δ^{\mathrm{ver}}_m(f * log f)` on `(U^m_x M, σ^m_x)` for
`deSitterExponentialDistribution`. -/
theorem integrable_verticalLaplacian_mul_log_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n)
    (u₀ : RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        massShellVerticalLaplacian m
          (fun p ↦ deSitterExponentialDistribution n m σ β p *
            Real.log (deSitterExponentialDistribution n m σ β p))
          (boostToMassShellFrame hm u₀ v))
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  let f_dS := deSitterExponentialDistribution n m σ β
  let c₀ : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0
  have hpart1 :
      Integrable
        (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
          massShellVerticalLaplacian m f_dS (boostToMassShellFrame hm u₀ v) *
            (Real.log (f_dS ⟨x, v.1⟩) + 1))
        (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x) := by
    let Q : DeSitterSpace n → ℝ := fun z ↦
      (((β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0) *
        (c₀ - β * z 0 + 1))
    have hcongr :
        (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
          massShellVerticalLaplacian m f_dS (boostToMassShellFrame hm u₀ v) *
            (Real.log (f_dS ⟨x, v.1⟩) + 1)) =
        fun v ↦ Q (tangentToModel v.1) * f_dS ⟨x, v.1⟩ := by
      ext v
      obtain ⟨hpt, hv0_eq⟩ := boostToMassShellFrame_pt_and_vel hm u₀ v
      have hlog : Real.log (f_dS ⟨x, v.1⟩) =
          c₀ - β * tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0 :=
        Real.log_exp _
      dsimp only [f_dS]
      rw [massShellVerticalLaplacian_deSitterExponential hm (boostToMassShellFrame hm u₀ v),
        hv0_eq, hpt, hlog]
      dsimp only [Q]; ring
    rw [hcongr]
    have hp0 := (deSitterProj n 0).continuous
    have hQ_cont : Continuous Q :=
      ((continuous_const.mul ((hp0.pow 2).sub continuous_const)).sub
        (continuous_const.mul hp0)).mul
        ((continuous_const.sub (continuous_const.mul hp0)).add continuous_const)
    let K₁ : ℝ := β ^ 2 / m ^ 2 + β ^ 2 + (n : ℝ) * β / m ^ 2
    let K₂ : ℝ := |c₀ + 1| + β
    refine integrable_poly_deSitterExponential H hm hβ σ x hQ_cont (k := 3)
      (A := K₁ * K₂) (by positivity) fun z ↦ ?_
    have hz_le : |z 0| ≤ 1 + ‖z‖ := norm_coord_le_one_add_norm z 0
    have h1_le : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have h1_sq : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith
    have hz_sq : (z 0) ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz_le 2
    have hz_le_sq : |z 0| ≤ (1 + ‖z‖) ^ 2 := by nlinarith
    have ha : |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0| ≤
        K₁ * (1 + ‖z‖) ^ 2 := by
      have hsub1 : |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2)| ≤
          (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 := by
        have hm_ne : m ≠ 0 := hm.ne'
        have hexp : (β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) =
            (β ^ 2 / m ^ 2) * (z 0) ^ 2 - β ^ 2 := by field_simp [hm_ne]
        rw [hexp]
        calc |(β ^ 2 / m ^ 2) * (z 0) ^ 2 - β ^ 2|
            ≤ |(β ^ 2 / m ^ 2) * (z 0) ^ 2| + |β ^ 2| := abs_sub _ _
          _ = (β ^ 2 / m ^ 2) * (z 0) ^ 2 + β ^ 2 * 1 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_one]
          _ ≤ (β ^ 2 / m ^ 2) * (1 + ‖z‖) ^ 2 + β ^ 2 * (1 + ‖z‖) ^ 2 := by gcongr
          _ = (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 := by ring
      have hsub2 : |((n : ℝ) * β / m ^ 2) * z 0| ≤
          ((n : ℝ) * β / m ^ 2) * (1 + ‖z‖) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hz_le_sq (by positivity)
      calc |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0|
          ≤ (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 +
              ((n : ℝ) * β / m ^ 2) * (1 + ‖z‖) ^ 2 := (abs_sub _ _).trans (add_le_add hsub1 hsub2)
        _ = K₁ * (1 + ‖z‖) ^ 2 := by dsimp only [K₁]; ring
    have hb : |c₀ - β * z 0 + 1| ≤ K₂ * (1 + ‖z‖) := by
      have hrw : c₀ - β * z 0 + 1 = (c₀ + 1) - β * z 0 := by ring
      rw [hrw]
      calc |(c₀ + 1) - β * z 0|
          ≤ |c₀ + 1| * 1 + β * |z 0| := by
            simpa [mul_one, abs_mul, abs_of_pos hβ] using abs_sub (c₀ + 1) (β * z 0)
        _ ≤ |c₀ + 1| * (1 + ‖z‖) + β * (1 + ‖z‖) := by gcongr
        _ = K₂ * (1 + ‖z‖) := by dsimp only [K₂]; ring
    dsimp only [Q]
    rw [abs_mul]
    calc |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0| *
          |c₀ - β * z 0 + 1|
        ≤ (K₁ * (1 + ‖z‖) ^ 2) * (K₂ * (1 + ‖z‖)) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = (K₁ * K₂) * (1 + ‖z‖) ^ 3 := by ring
  have hpart2 := integrable_gradNormSq_div_deSitterExponential n H hm hβ σ x u₀
  refine (hpart1.add hpart2).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [Pi.add_apply, f_dS]
  have hpt : (⟨(boostToMassShellFrame hm u₀ v).1,
      m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0⟩ :
      TotalSpace (DeSitterSpace n)
        (TangentSpace 𝓘(ℝ, DeSitterSpace n) (M := DeSitterSpace n))) = ⟨x, v.1⟩ := by
    rw [boostToMassShellFrame_vel hm u₀ v]; rfl
  have hpos_u : 0 < deSitterExponentialDistribution n m σ β
      ⟨(boostToMassShellFrame hm u₀ v).1,
        m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0⟩ :=
    deSitterExponentialDistribution_pos n m σ β _
  have hc2_u : ContDiffAt ℝ 2
      (fun z : DeSitterSpace n ↦
        deSitterExponentialDistribution n m σ β
          ⟨(boostToMassShellFrame hm u₀ v).1,
            (z : TangentSpace 𝓘(ℝ, DeSitterSpace n) (boostToMassShellFrame hm u₀ v).1)⟩)
      (m • frameBasisVec (boostToMassShellFrame hm u₀ v) 0) :=
    ((contDiff_fiber_deSitterExponentialDistribution n m σ β x).of_le (by simp)).contDiffAt
  have hch := massShellVerticalLaplacian_mul_log m (deSitterExponentialDistribution n m σ β)
    (boostToMassShellFrame hm u₀ v) hc2_u hpos_u
  rw [hpt] at hch
  exact hch.symm

/-- Integrability of `(Δ^{\mathrm{ver}}_m f) · β_E` on `(U^m_x M, σ^m_x)` for
`deSitterExponentialDistribution`. -/
theorem integrable_verticalLaplacian_mul_linear_deSitterExponential (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n)
    (u₀ : RestrictedFrameFiber (deSitterIsLorentzianMetric n H) (deSitterTimeOrientation n H)
      (deSitterOrientation n) x)
    (β_E : DeSitterSpace n →L[ℝ] ℝ) :
    Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        massShellVerticalLaplacian m (deSitterExponentialDistribution n m σ β)
          (boostToMassShellFrame hm u₀ v) * β_E (tangentToModel v.1))
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
        (deSitterTimeOrientation n H) hm x) := by
  let Q : DeSitterSpace n → ℝ := fun z ↦
    ((β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0) * β_E z
  have hcongr :
      (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
        massShellVerticalLaplacian m (deSitterExponentialDistribution n m σ β)
          (boostToMassShellFrame hm u₀ v) * β_E (tangentToModel v.1)) =
      fun v ↦ Q (tangentToModel v.1) * deSitterExponentialDistribution n m σ β ⟨x, v.1⟩ := by
    ext v
    obtain ⟨hpt, hv0_eq⟩ := boostToMassShellFrame_pt_and_vel hm u₀ v
    rw [massShellVerticalLaplacian_deSitterExponential hm (boostToMassShellFrame hm u₀ v),
      hv0_eq, hpt]
    dsimp only [Q]; ring
  rw [hcongr]
  have hp0 := (deSitterProj n 0).continuous
  have hQ_cont : Continuous Q :=
    ((continuous_const.mul ((hp0.pow 2).sub continuous_const)).sub
      (continuous_const.mul hp0)).mul β_E.continuous
  let K₁ : ℝ := β ^ 2 / m ^ 2 + β ^ 2 + (n : ℝ) * β / m ^ 2
  refine integrable_poly_deSitterExponential H hm hβ σ x hQ_cont (k := 3)
    (A := K₁ * ‖β_E‖) (by positivity) fun z ↦ ?_
  have hz_le : |z 0| ≤ 1 + ‖z‖ := norm_coord_le_one_add_norm z 0
  have h1_le : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have h1_sq : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  have hz_sq : (z 0) ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz_le 2
  have hz_le_sq : |z 0| ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  have ha : |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0| ≤
      K₁ * (1 + ‖z‖) ^ 2 := by
    have hm_ne : m ≠ 0 := hm.ne'
    have hexp : (β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) =
        (β ^ 2 / m ^ 2) * (z 0) ^ 2 - β ^ 2 := by field_simp [hm_ne]
    have hsub1 : |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2)| ≤
        (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 := by
      rw [hexp]
      calc |(β ^ 2 / m ^ 2) * (z 0) ^ 2 - β ^ 2|
          ≤ |(β ^ 2 / m ^ 2) * (z 0) ^ 2| + |β ^ 2| := abs_sub _ _
        _ = (β ^ 2 / m ^ 2) * (z 0) ^ 2 + β ^ 2 * 1 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg β), mul_one]
        _ ≤ (β ^ 2 / m ^ 2) * (1 + ‖z‖) ^ 2 + β ^ 2 * (1 + ‖z‖) ^ 2 := by gcongr
        _ = (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 := by ring
    have hsub2 : |((n : ℝ) * β / m ^ 2) * z 0| ≤ ((n : ℝ) * β / m ^ 2) * (1 + ‖z‖) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hz_le_sq (by positivity)
    calc |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0|
        ≤ (β ^ 2 / m ^ 2 + β ^ 2) * (1 + ‖z‖) ^ 2 +
            ((n : ℝ) * β / m ^ 2) * (1 + ‖z‖) ^ 2 := (abs_sub _ _).trans (add_le_add hsub1 hsub2)
      _ = K₁ * (1 + ‖z‖) ^ 2 := by dsimp only [K₁]; ring
  have hb : |β_E z| ≤ ‖β_E‖ * (1 + ‖z‖) :=
    (β_E.le_opNorm z).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  dsimp only [Q]
  rw [abs_mul]
  calc |(β ^ 2 / m ^ 2) * ((z 0) ^ 2 - m ^ 2) - ((n : ℝ) * β / m ^ 2) * z 0| * |β_E z|
      ≤ (K₁ * (1 + ‖z‖) ^ 2) * (‖β_E‖ * (1 + ‖z‖)) :=
        mul_le_mul ha hb (abs_nonneg _) (by positivity)
    _ = (K₁ * ‖β_E‖) * (1 + ‖z‖) ^ 3 := by ring

private lemma deSitter_timeOrientation_pair_eq {n : ℕ} (H : ℝ) {m : ℝ} (hm : 0 < m)
    (y : DeSitterSpace n) (v : MassShellFiber (deSitterTimeOrientation n H) m y) :
    -deSitterMetric n H y (deSitterTimeOrientation n H y) v.1 = tangentToModel v.1 0 ∧
      m ≤ tangentToModel v.1 0 := by
  have hp : -deSitterMetric n H y (deSitterTimeOrientation n H y) v.1 = tangentToModel v.1 0 := by
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel (deSitterTimeOrientation n H y)) (Fin.natAdd 1 i) *
          (tangentToModel v.1) (Fin.natAdd 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change deSitterStdVec n 0 (Fin.natAdd 1 i) * _ = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, zero_mul]
    rw [hsp, mul_zero, add_zero]
    change -(-(deSitterStdVec n 0 0) * tangentToModel v.1 0) = _
    rw [deSitterStdVec_apply, Pi.single_eq_same]; ring
  refine ⟨hp, ?_⟩
  have hfut : deSitterMetric n H y (deSitterTimeOrientation n H y) v.1 < 0 :=
    ((isFutureTimelikeVector_def _ _ _).mp v.2.2).2
  have hv0_pos : 0 < tangentToModel v.1 0 := by linarith
  have hshell : deSitterMetric n H y v.1 v.1 = -(m ^ 2) := v.2.1
  rw [deSitterMetric_apply] at hshell
  have hsp_nn : 0 ≤ Real.exp (2 * H * y 0) *
      ∑ i : Fin n, (tangentToModel v.1) (Fin.natAdd 1 i) *
        (tangentToModel v.1) (Fin.natAdd 1 i) :=
    mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hv0_sq : m ^ 2 ≤ (tangentToModel v.1 0) ^ 2 := by nlinarith
  nlinarith

/-- Open time-slab neighborhood `{y | |y_0 - x₀_0| < 1}` around `x₀ ∈ DeSitterSpace n`. -/
@[expose] def deSitterTimeSlab (n : ℕ) (x₀ : DeSitterSpace n) : Set (DeSitterSpace n) :=
  {y : DeSitterSpace n | |y 0 - x₀ 0| < 1}

theorem deSitterTimeSlab_mem_nhds (n : ℕ) (x₀ : DeSitterSpace n) :
    deSitterTimeSlab n x₀ ∈ 𝓝 x₀ :=
  IsOpen.mem_nhds
    (isOpen_lt (continuous_abs.comp ((deSitterProj n 0).continuous.sub continuous_const))
      continuous_const)
    (by simp [deSitterTimeSlab])

/-- Chart-trivialized `C^∞` regularity and exponential `fderiv` bound for
`deSitterExponentialDistribution` and `f * log f` on `deSitterTimeSlab n x₀`. -/
theorem chartTrivializedScalar_deSitterExponential_dom (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x₀ : DeSitterSpace n) :
    let f_dS := deSitterExponentialDistribution n m σ β
    let α_c : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2))
    let L : (DeSitterSpace n × DeSitterSpace n) →L[ℝ] ℝ :=
      α_c • (deSitterProj n 0).comp (ContinuousLinearMap.fst ℝ _ _) -
        β • (deSitterProj n 0).comp (ContinuousLinearMap.snd ℝ _ _)
    let M₀ : ℝ := Real.exp (|α_c| * (|x₀ 0| + 1))
    ContDiff ℝ ∞ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS) ∧
    ContDiff ℝ ∞ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
      (fun p ↦ f_dS p * Real.log (f_dS p))) ∧
    (∀ y ∈ deSitterTimeSlab n x₀, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS)
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2)‖ ≤
        (‖L‖ * M₀) *
          (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ 0 *
          Real.exp (-β * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1))) ∧
    (∀ y ∈ deSitterTimeSlab n x₀, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
            (fun p ↦ f_dS p * Real.log (f_dS p)))
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2)‖ ≤
        (‖L‖ * M₀ * (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β)) *
          (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ 1 *
          Real.exp (-β * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1))) := by
  intro f_dS α_c L M₀
  have hchart_f : chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS =
      fun p ↦ Real.exp (L p) := by
    ext ⟨y, z⟩
    have hsymm : (trivializationAt (DeSitterSpace n)
        (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀).symmL ℝ y z = deSitterToTangent y z := by
      let e := trivializationAt (DeSitterSpace n) (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀
      have hy : y ∈ e.baseSet := by simp [e]
      rw [e.symmL_apply (R := ℝ) hy]
      have h := e.symm_apply_apply_mk hy (deSitterToTangent y z)
      rwa [trivializationAt_model_space_apply] at h
    rw [chartTrivializedScalar_def, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id, hsymm]
    dsimp only [f_dS, L, α_c]
    rw [deSitterExponentialDistribution_def, deSitterToTangent_def, tangentToModel_def]
    simp only [deSitterProj_def, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rfl
  have hchart_flog : chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
      (fun p ↦ f_dS p * Real.log (f_dS p)) = fun p ↦ L p * Real.exp (L p) := by
    ext p
    have h1 : chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
        (fun q ↦ f_dS q * Real.log (f_dS q)) p =
        chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS p *
          Real.log (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS p) := rfl
    rw [h1, hchart_f, Real.log_exp]; ring
  refine ⟨by rw [hchart_f]; exact Real.contDiff_exp.comp L.contDiff,
    by rw [hchart_flog]; exact L.contDiff.mul (Real.contDiff_exp.comp L.contDiff),
    fun y hy v ↦ ?_, fun y hy v ↦ ?_⟩
  · have hpair := deSitter_timeOrientation_pair_eq H hm y v
    have hpt : (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
        (trivializationAt (DeSitterSpace n)
          (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2) =
        (y, tangentToModel v.1) := by
      ext <;> simp [trivializationAt_model_space_apply, tangentToModel_def]
    rw [hchart_f, hpt, hpair.1, pow_zero, mul_one]
    have hfd : HasFDerivAt (fun p ↦ Real.exp (L p))
        (Real.exp (L (y, tangentToModel v.1)) • L) (y, tangentToModel v.1) := by
      refine ((Real.hasDerivAt_exp (L (y, tangentToModel v.1))).comp_hasFDerivAt
        (y, tangentToModel v.1) L.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [mul_comm]
    rw [hfd.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hy_le : |y 0| ≤ |x₀ 0| + 1 := by
      have hlt : |y 0 - x₀ 0| < 1 := hy
      have htri : |y 0| - |x₀ 0| ≤ |y 0 - x₀ 0| := abs_sub_abs_le_abs_sub (y 0) (x₀ 0)
      linarith
    have hαy : α_c * y 0 ≤ |α_c| * (|x₀ 0| + 1) := by
      calc α_c * y 0 ≤ |α_c * y 0| := le_abs_self _
        _ = |α_c| * |y 0| := abs_mul _ _
        _ ≤ |α_c| * (|x₀ 0| + 1) := mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
    have hexp_le : Real.exp (L (y, tangentToModel v.1)) ≤
        M₀ * Real.exp (-β * tangentToModel v.1 0) := by
      have hL_val : L (y, tangentToModel v.1) = α_c * y 0 + (-β * tangentToModel v.1 0) := by
        simp [L, deSitterProj_def, sub_eq_add_neg]
      rw [hL_val, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hαy) (Real.exp_pos _).le
    calc Real.exp (L (y, tangentToModel v.1)) * ‖L‖
        ≤ (M₀ * Real.exp (-β * tangentToModel v.1 0)) * ‖L‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ = (‖L‖ * M₀) * Real.exp (-β * tangentToModel v.1 0) := by ring
  · have hpair := deSitter_timeOrientation_pair_eq H hm y v
    have hpt : (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
        (trivializationAt (DeSitterSpace n)
          (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2) =
        (y, tangentToModel v.1) := by
      ext <;> simp [trivializationAt_model_space_apply, tangentToModel_def]
    rw [hchart_flog, hpt, hpair.1, pow_one]
    let p₀ := (y, tangentToModel v.1)
    have hexp_fd : HasFDerivAt (fun p ↦ Real.exp (L p)) (Real.exp (L p₀) • L) p₀ := by
      refine ((Real.hasDerivAt_exp (L p₀)).comp_hasFDerivAt p₀
        L.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [mul_comm]
    have hprod_fd : HasFDerivAt (fun p ↦ L p * Real.exp (L p))
        (((L p₀ + 1) * Real.exp (L p₀)) • L) p₀ := by
      refine ((L.hasFDerivAt (x := p₀)).mul hexp_fd).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hprod_fd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hy_le : |y 0| ≤ |x₀ 0| + 1 := by
      have hlt : |y 0 - x₀ 0| < 1 := hy
      have htri : |y 0| - |x₀ 0| ≤ |y 0 - x₀ 0| := abs_sub_abs_le_abs_sub (y 0) (x₀ 0)
      linarith
    have hαy_abs : |α_c * y 0| ≤ |α_c| * (|x₀ 0| + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
    have hexp_le : Real.exp (L p₀) ≤ M₀ * Real.exp (-β * tangentToModel v.1 0) := by
      have hL_val : L p₀ = α_c * y 0 + (-β * tangentToModel v.1 0) := by
        simp [L, p₀, deSitterProj_def, sub_eq_add_neg]
      rw [hL_val, Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hαy_abs)) (Real.exp_pos _).le
    have hv0_pos : 0 < tangentToModel v.1 0 := lt_of_lt_of_le hm hpair.2
    have h1_le_v0 : 1 ≤ tangentToModel v.1 0 / m := (one_le_div hm).mpr hpair.2
    have hLp1_le : |L p₀ + 1| ≤
        (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β) * tangentToModel v.1 0 := by
      have hL_val : L p₀ + 1 = (α_c * y 0 + 1) - β * tangentToModel v.1 0 := by
        simp [L, p₀, deSitterProj_def]; ring
      rw [hL_val]
      calc |(α_c * y 0 + 1) - β * tangentToModel v.1 0|
          ≤ (|α_c * y 0| + 1) * 1 + β * tangentToModel v.1 0 := by
            have h1 := abs_sub (α_c * y 0 + 1) (β * tangentToModel v.1 0)
            have h2 := abs_add_le (α_c * y 0) 1
            rw [abs_one] at h2
            rw [abs_mul, abs_of_pos hβ, abs_of_pos hv0_pos] at h1
            linarith
        _ ≤ (|α_c| * (|x₀ 0| + 1) + 1) * (tangentToModel v.1 0 / m) +
              β * tangentToModel v.1 0 := by gcongr
        _ = (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β) * tangentToModel v.1 0 := by ring
    calc (|L p₀ + 1| * Real.exp (L p₀)) * ‖L‖
        ≤ ((((|α_c| * (|x₀ 0| + 1) + 1) / m) + β) * tangentToModel v.1 0 *
            (M₀ * Real.exp (-β * tangentToModel v.1 0))) * ‖L‖ := by gcongr
      _ = (‖L‖ * M₀ * (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β)) *
            tangentToModel v.1 0 * Real.exp (-β * tangentToModel v.1 0) := by ring

private lemma exp_neg_mul_le_rpow_neg (k : ℕ) {β E : ℝ} (hβ : 0 < β) (hE : 0 < E) :
    Real.exp (-β * E) ≤ ((Nat.factorial k : ℝ) / β ^ k) * E ^ (-(k : ℝ)) := by
  have hpow := Real.pow_div_factorial_le_exp (β * E) (mul_pos hβ hE).le k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp_inv : Real.exp (-β * E) = (Real.exp (β * E))⁻¹ := by
    rw [show -β * E = -(β * E) by ring, Real.exp_neg]
  have hrpow : E ^ (-(k : ℝ)) = (E ^ k)⁻¹ := by
    rw [Real.rpow_neg hE.le, Real.rpow_natCast]
  rw [hexp_inv, hrpow]
  have h1 : (Real.exp (β * E))⁻¹ ≤ ((β * E) ^ k / (Nat.factorial k : ℝ))⁻¹ := by
    gcongr
  calc (Real.exp (β * E))⁻¹
      ≤ ((β * E) ^ k / (Nat.factorial k : ℝ))⁻¹ := h1
    _ = ((Nat.factorial k : ℝ) / β ^ k) * (E ^ k)⁻¹ := by
        rw [inv_div, mul_pow]
        field_simp [hβ.ne', hE.ne']

/-- Polynomial `fderiv` decay domination of any integer degree `k : ℕ` for
`deSitterExponentialDistribution` and `f * log f` on `deSitterTimeSlab n x₀`, deduced from
`chartTrivializedScalar_deSitterExponential_dom`. -/
theorem chartTrivializedScalar_deSitterExponential_poly_dom (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x₀ : DeSitterSpace n) (k : ℕ) :
    let f_dS := deSitterExponentialDistribution n m σ β
    let α_c : ℝ := -((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2))
    let L : (DeSitterSpace n × DeSitterSpace n) →L[ℝ] ℝ :=
      α_c • (deSitterProj n 0).comp (ContinuousLinearMap.fst ℝ _ _) -
        β • (deSitterProj n 0).comp (ContinuousLinearMap.snd ℝ _ _)
    let M₀ : ℝ := Real.exp (|α_c| * (|x₀ 0| + 1))
    let C₀ : ℝ := (‖L‖ * M₀) * ((Nat.factorial k : ℝ) / β ^ k)
    let C₁ : ℝ := (‖L‖ * M₀ * (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β)) *
      ((Nat.factorial (k + 1) : ℝ) / β ^ (k + 1))
    (∀ y ∈ deSitterTimeSlab n x₀, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS)
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2)‖ ≤
        C₀ * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ (-(k : ℝ))) ∧
    (∀ y ∈ deSitterTimeSlab n x₀, ∀ v : MassShellFiber (deSitterTimeOrientation n H) m y,
      ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
            (fun p ↦ f_dS p * Real.log (f_dS p)))
          (extChartAt 𝓘(ℝ, DeSitterSpace n) x₀ y,
            (trivializationAt (DeSitterSpace n)
              (TangentSpace 𝓘(ℝ, DeSitterSpace n)) x₀ ⟨y, v.1⟩).2)‖ ≤
        C₁ * (-deSitterMetric n H y (deSitterTimeOrientation n H y) v.1) ^ (-(k : ℝ))) := by
  intro f_dS α_c L M₀ C₀ C₁
  have hdom := chartTrivializedScalar_deSitterExponential_dom n H hm hβ σ x₀
  refine ⟨fun y hy v ↦ ?_, fun y hy v ↦ ?_⟩
  · set E := -deSitterMetric n H y (deSitterTimeOrientation n H y) v.1
    have hE_pos : 0 < E := by
      have hp := deSitter_timeOrientation_pair_eq H hm y v
      linarith
    have h1 := hdom.2.2.1 y hy v
    rw [pow_zero, mul_one] at h1
    have h2 := exp_neg_mul_le_rpow_neg k hβ hE_pos
    calc ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀ f_dS) _‖
        ≤ (‖L‖ * M₀) * Real.exp (-β * E) := h1
      _ ≤ (‖L‖ * M₀) * (((Nat.factorial k : ℝ) / β ^ k) * E ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₀ * E ^ (-(k : ℝ)) := by dsimp only [C₀]; ring
  · set E := -deSitterMetric n H y (deSitterTimeOrientation n H y) v.1
    have hE_pos : 0 < E := by
      have hp := deSitter_timeOrientation_pair_eq H hm y v
      linarith
    have h1 := hdom.2.2.2 y hy v
    rw [pow_one] at h1
    have h2 := exp_neg_mul_le_rpow_neg (k + 1) hβ hE_pos
    have hE_pow : E * E ^ (-((k + 1 : ℕ) : ℝ)) = E ^ (-(k : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one E]
      rw [← Real.rpow_add hE_pos]
      congr 1
      push_cast
      ring
    calc ‖fderiv ℝ (chartTrivializedScalar (I := 𝓘(ℝ, DeSitterSpace n)) x₀
            (fun p ↦ f_dS p * Real.log (f_dS p))) _‖
        ≤ (‖L‖ * M₀ * (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β)) * E * Real.exp (-β * E) := h1
      _ ≤ (‖L‖ * M₀ * (((|α_c| * (|x₀ 0| + 1) + 1) / m) + β)) * E *
            (((Nat.factorial (k + 1) : ℝ) / β ^ (k + 1)) * E ^ (-((k + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C₁ * (E * E ^ (-((k + 1 : ℕ) : ℝ))) := by dsimp only [C₁]; ring
      _ = C₁ * E ^ (-(k : ℝ)) := by rw [hE_pow]

private lemma integral_massShellFiber_natAdd_deSitterExponential (n : ℕ) (H : ℝ) {m : ℝ}
    (hm : 0 < m) (σ β : ℝ) (x : DeSitterSpace n) (i : Fin n) :
    (∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
        tangentToModel v.1 (Fin.natAdd 1 i) *
          deSitterExponentialDistribution n m σ β ⟨x, v.1⟩
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
          (deSitterTimeOrientation n H) hm x)) = 0 := by
  have hb := isOrthochronousFrame_deSitterFrameEquiv n H x
  rw [integral_massShellHyperbolicMeasure_eq (deSitterIsLorentzianMetric n H) hb hm]
  let φ : (Fin n → ℝ) → ℝ := fun w ↦
    (m / massShellTimeCoord m w) •
      (tangentToModel (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1
          (Fin.natAdd 1 i) *
        deSitterExponentialDistribution n m σ β
          ⟨x, (massShellCoordHomeomorph (deSitterIsLorentzianMetric n H) hb hm w).1⟩)
  change ∫ w : Fin n → ℝ, φ w ∂volume = 0
  have hR_even : ∀ w : Fin n → ℝ, massShellTimeCoord m (-w) = massShellTimeCoord m w := fun w ↦ by
    simp [massShellTimeCoord_def]
  have hφ_odd : ∀ w : Fin n → ℝ, φ (-w) = -φ w := fun w ↦ by
    dsimp only [φ]
    rw [smul_eq_mul, smul_eq_mul, deSitterExponential_coord_eq n H hm σ β x (-w),
      deSitterExponential_coord_eq n H hm σ β x w, hR_even w,
      massShellCoordHomeomorph_apply_coe, massShellCoordHomeomorph_apply_coe]
    have hvi : ∀ u : Fin n → ℝ,
        tangentToModel (deSitterFrameEquiv n H x (prependCoord (massShellTimeCoord m u) u))
          (Fin.natAdd 1 i) = Real.exp (-H * x 0) * u i := fun u ↦ by
      change deSitterFrameRaw n H x (prependCoord (massShellTimeCoord m u) u) (Fin.natAdd 1 i) = _
      rw [deSitterFrameRaw_natAdd, prependCoord_natAdd]
    rw [hvi (-w), hvi w, Pi.neg_apply]
    ring
  have hinv := MeasureTheory.integral_neg_eq_self φ (volume : Measure (Fin n → ℝ))
  simp_rw [hφ_odd] at hinv
  rw [integral_neg] at hinv
  linarith

/-- Exact closed-form particle current vector field on `DeSitterSpace n` (`m > 0`, `β > 0`):
`𝒥(x) = (exp(-((σ² n β) / (2 m²)) x_0) ∫_{ℝ^n} exp(-β v⁰(w)) dw) ∂_0`. -/
theorem particleCurrentVec_deSitterExponential_eq (n : ℕ) (H : ℝ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (σ : ℝ) (x : DeSitterSpace n) :
    particleCurrentVec (deSitterMetric n H)
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm
        (deSitterExponentialDistribution n m σ β)
        (integrable_moment1_deSitterExponential n H hm hβ σ) x =
      deSitterToTangent x
        ((Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
            ∫ w : Fin n → ℝ, Real.exp (-β * massShellTimeCoord m w) ∂volume) •
          deSitterStdVec n 0) := by
  let J_x := particleCurrentVec (deSitterMetric n H)
    (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm
    (deSitterExponentialDistribution n m σ β)
    (integrable_moment1_deSitterExponential n H hm hβ σ) x
  let c_x : ℝ := Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
    ∫ w : Fin n → ℝ, Real.exp (-β * massShellTimeCoord m w) ∂volume
  let J_cand := deSitterToTangent x (c_x • deSitterStdVec n 0)
  refine sub_eq_zero.mp (((deSitterMetric n H).nondegenerate x).1 (J_x - J_cand) fun u ↦ ?_)
  rw [LinearMap.map_sub₂, sub_eq_zero]
  change deSitterMetric n H x J_x u = deSitterMetric n H x J_cand u
  rw [particleCurrentVec_apply]
  have hrhs : deSitterMetric n H x J_cand u = -c_x * tangentToModel u 0 := by
    rw [deSitterMetric_apply]
    have hsp : (∑ i : Fin n,
        (tangentToModel J_cand) (Fin.natAdd 1 i) *
          (tangentToModel u) (Fin.natAdd 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
        intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
      change (c_x * deSitterStdVec n 0 (Fin.natAdd 1 i)) * _ = 0
      rw [deSitterStdVec_apply, Pi.single_eq_of_ne hne, mul_zero, zero_mul]
    rw [hsp, mul_zero, add_zero]
    change -(c_x * deSitterStdVec n 0 0) * tangentToModel u 0 = _
    rw [deSitterStdVec_apply, Pi.single_eq_same]; ring
  rw [hrhs]
  let f_dS := deSitterExponentialDistribution n m σ β
  let μ_x := massShellHyperbolicMeasure (deSitterIsLorentzianMetric n H)
    (deSitterTimeOrientation n H) hm x
  have hint_0' : Integrable (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
      -(tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) u 0) *
        (tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0 * f_dS ⟨x, v.1⟩)) μ_x :=
    (integrable_moment1_deSitterExponential n H hm hβ σ x
      (deSitterProj n 0).toLinearMap).const_mul (-(tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) u 0))
  let g_sp : Fin n → MassShellFiber (deSitterTimeOrientation n H) m x → ℝ := fun i v ↦
    (Real.exp (2 * H * x 0) * tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) u (Fin.natAdd 1 i)) *
      (tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 (Fin.natAdd 1 i) * f_dS ⟨x, v.1⟩)
  have hint_sp : ∀ i : Fin n, Integrable (g_sp i) μ_x := fun i ↦
    (integrable_moment1_deSitterExponential n H hm hβ σ x
      (deSitterProj n (Fin.natAdd 1 i)).toLinearMap).const_mul _
  have hint_sp_zero : ∀ i : Fin n, ∫ v, g_sp i v ∂μ_x = 0 := fun i ↦ by
    dsimp only [g_sp, f_dS, μ_x]
    rw [integral_const_mul,
      integral_massShellFiber_natAdd_deSitterExponential n H hm σ β x i, mul_zero]
  have hcongr : (fun v : MassShellFiber (deSitterTimeOrientation n H) m x ↦
      deSitterMetric n H x u v.1 * f_dS ⟨x, v.1⟩) =
      fun v ↦ (-(tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) u 0) *
          (tangentToModel (I := 𝓘(ℝ, DeSitterSpace n)) v.1 0 * f_dS ⟨x, v.1⟩)) +
        ∑ i : Fin n, g_sp i v := by
    ext v
    dsimp only [g_sp]
    rw [deSitterMetric_apply, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_all : Integrable (fun v ↦ ∑ i : Fin n, g_sp i v) μ_x ∧
      (∫ v, (∑ i : Fin n, g_sp i v) ∂μ_x) = 0 := by
    suffices ∀ s : Finset (Fin n),
        Integrable (fun v ↦ ∑ i ∈ s, g_sp i v) μ_x ∧ (∫ v, (∑ i ∈ s, g_sp i v) ∂μ_x) = 0 from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      simp_rw [Finset.sum_insert hjs]
      refine ⟨(hint_sp j).add ih.1, ?_⟩
      rw [integral_add (hint_sp j) ih.1, hint_sp_zero j, ih.2, add_zero]
  change m⁻¹ * ∫ v : MassShellFiber (deSitterTimeOrientation n H) m x,
      deSitterMetric n H x u v.1 * f_dS ⟨x, v.1⟩ ∂μ_x = -c_x * tangentToModel u 0
  rw [hcongr, integral_add hint_0' hsum_all.1, integral_const_mul, hsum_all.2, add_zero,
    (integral_massShellFiber_zero_deSitterExponential n H hm hβ σ x).1]
  dsimp only [c_x]
  have hm_ne : m ≠ 0 := hm.ne'
  field_simp [hm_ne]

end ExponentialMomentsAndDomination

/-! ### 2. Counterexamples for the Theorem 15 Mass-Scaling Discrepancy (`main.tex:838, 848`) -/

section Theorem15DiscrepancyCounterexamples

/-- **Formal Counterexample 1 (`m = 2` disproof of `m²`-weighted self-adjointness on `U^m_x M`)**:
At `n = 1, m = 2, σ = 1, β = 1` (`H = 1 / 8`), `x₀ = 0`, and `β₀ = dx⁰ = deSitterProj 1 0`, the
`m²`-weighted identity
`∫ (Δ^{\mathrm{ver}}_m f) F^{β₀} dσ^m_0 = ∫ f (m² Δ^{\mathrm{ver}}_m F^{β₀}) dσ^m_0`
is FALSE because `Δ^{\mathrm{ver}}_2` is UNWEIGHTED self-adjoint on `(U^2_0 M, σ^2_0)` and
`∫ v_0 f(0, v) dσ^2_0 > 0`. -/
theorem not_massShellVerticalLaplacian_weighted_selfAdjoint_at_mass_two :
    let hm2 : (0 : ℝ) < 2 := by norm_num
    let H : ℝ := 1 / 8
    let x₀ : DeSitterSpace 1 := 0
    let u₀ := deSitterRestrictedFrame 1 H x₀
    let f₂ := deSitterExponentialDistribution 1 2 1 1
    let ψ₀ : TotalSpace (DeSitterSpace 1)
        (TangentSpace 𝓘(ℝ, DeSitterSpace 1) (M := DeSitterSpace 1)) → ℝ :=
      fun p ↦ deSitterProj 1 0 (tangentToModel p.2)
    ¬ ((∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
          massShellVerticalLaplacian 2 f₂ (boostToMassShellFrame hm2 u₀ v) * ψ₀ ⟨x₀, v.1⟩
          ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
            (deSitterTimeOrientation 1 H) hm2 x₀)) =
        ∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
          f₂ ⟨x₀, v.1⟩ *
            ((2 : ℝ) ^ 2 * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v))
          ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
            (deSitterTimeOrientation 1 H) hm2 x₀)) := by
  intro hm2 H x₀ u₀ f₂ ψ₀ hbad
  have hb := isOrthochronousFrame_deSitterFrameEquiv 1 H x₀
  have hβ1 : (0 : ℝ) < 1 := zero_lt_one
  have hG := fun i : Fin 1 ↦
    integrable_greenFlux_deSitterExponential 1 H hm2 hβ1 1 x₀ (deSitterProj 1 0) i
  have hf_c2 : ContDiff ℝ 2 (fun z : DeSitterSpace 1 ↦ f₂ ⟨x₀, z⟩) :=
    (contDiff_fiber_deSitterExponentialDistribution 1 2 1 1 x₀).of_le (by simp)
  have hψ_c2 : ContDiff ℝ 2 (fun z : DeSitterSpace 1 ↦ ψ₀ ⟨x₀, z⟩) :=
    (deSitterProj 1 0).contDiff
  have hint_lhs := integrable_verticalLaplacian_mul_linear_deSitterExponential
    1 H hm2 hβ1 1 x₀ u₀ (deSitterProj 1 0)
  have heig : ∀ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
      massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v) =
        (1 / 4 : ℝ) * tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 := fun v ↦ by
    have h1 := massShellVerticalLaplacian_linearCovector 2 (boostToMassShellFrame hm2 u₀ v)
      (deSitterProj 1 0)
    change massShellVerticalLaplacian 2 (fun p ↦ (deSitterProj 1 0) p.2)
      (boostToMassShellFrame hm2 u₀ v) = _
    rw [h1, boostToMassShellFrame_vel hm2 u₀ v]
    have hproj : (deSitterProj 1 0) v.1 =
        tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 := rfl
    rw [hproj]; ring
  have hint_rhs : Integrable
      (fun v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀ ↦
        f₂ ⟨x₀, v.1⟩ * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v))
      (massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
        (deSitterTimeOrientation 1 H) hm2 x₀) := by
    refine ((integrable_moment1_deSitterExponential 1 H hm2 hβ1 1 x₀
      (deSitterProj 1 0).toLinearMap).const_mul (1 / 4 : ℝ)).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [f₂]
    rw [heig v]
    change (1 / 4 : ℝ) *
        (tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 *
          deSitterExponentialDistribution 1 2 1 1 ⟨x₀, v.1⟩) = _
    ring
  have hsa := integral_massShellVerticalLaplacian_selfAdjoint hm2 hb
    (boostToMassShellFrame hm2 u₀) (fun v ↦ boostToMassShellFrame_fst hm2 u₀ v)
    (fun v ↦ boostToMassShellFrame_vel hm2 u₀ v) f₂ ψ₀ hf_c2 hψ_c2
    (fun i ↦ (hG i).1) (fun i ↦ (hG i).2) hint_lhs hint_rhs
  rw [hsa] at hbad
  have hlhs_val :
      (∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
        f₂ ⟨x₀, v.1⟩ * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v)
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
          (deSitterTimeOrientation 1 H) hm2 x₀)) =
      (1 / 4 : ℝ) * ∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
        tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 * f₂ ⟨x₀, v.1⟩
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
          (deSitterTimeOrientation 1 H) hm2 x₀) := by
    have hfn : (fun v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀ ↦
        f₂ ⟨x₀, v.1⟩ * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v)) =
        fun v ↦ (1 / 4 : ℝ) *
          (tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 * f₂ ⟨x₀, v.1⟩) := by
      ext v; rw [heig v]; ring
    rw [hfn, integral_const_mul]
  have hrhs_val :
      (∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
        f₂ ⟨x₀, v.1⟩ *
          ((2 : ℝ) ^ 2 * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v))
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
          (deSitterTimeOrientation 1 H) hm2 x₀)) =
      ∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀,
        tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 * f₂ ⟨x₀, v.1⟩
        ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
          (deSitterTimeOrientation 1 H) hm2 x₀) := by
    have hfn : (fun v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x₀ ↦
        f₂ ⟨x₀, v.1⟩ *
          ((2 : ℝ) ^ 2 * massShellVerticalLaplacian 2 ψ₀ (boostToMassShellFrame hm2 u₀ v))) =
        fun v ↦ tangentToModel (I := 𝓘(ℝ, DeSitterSpace 1)) v.1 0 * f₂ ⟨x₀, v.1⟩ := by
      ext v; rw [heig v]; ring
    rw [hfn]
  rw [hlhs_val, hrhs_val] at hbad
  have hpos := (integral_massShellFiber_zero_deSitterExponential 1 H hm2 hβ1 1 x₀).2
  dsimp only [f₂] at hbad
  linarith

/-- **Formal Counterexample 2 (`m = 2` disproof of unscaled Theorem 15 formula in `main.tex:838`)**:
On the global smooth positive Fokker–Planck solution
`f₂ := deSitterExponentialDistribution 1 2 1 1` (`SatisfiesMassShellFokkerPlanck` at
`n = 1, m = 2, σ = 1, H = 1 / 8`), `(div_g 𝒯)_0(g♯ dx⁰) = (1 / 8) 𝒥_0^♭(dx⁰) ≠ (1 / 2) 𝒥_0^♭(dx⁰)`,
formally refuting the unscaled `(σ² / 2) n 𝒥` formula for `m ≠ 1`. -/
theorem not_div_energyMomentum_unscaled_at_mass_two :
    let hm2 : (0 : ℝ) < 2 := by norm_num
    let H : ℝ := 1 / 8
    let x₀ : DeSitterSpace 1 := 0
    let f₂ := deSitterExponentialDistribution 1 2 1 1
    let β₀ : TangentSpace 𝓘(ℝ, DeSitterSpace 1) x₀ →L[ℝ] ℝ := deSitterProj 1 0
    SatisfiesMassShellFokkerPlanck
        (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
        (o := deSitterOrientation 1) (deSitterMetric 1 H) 2 1 f₂ ∧
      ¬ (energyMomentumDivCovector (deSitterMetric 1 H)
            (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
            hm2 f₂ x₀
            ((deSitterMetric 1 H x₀).toBilinForm.metricSharp
              ((deSitterMetric 1 H).nondegenerate x₀) β₀.toLinearMap) =
          ((1 : ℝ) ^ 2 / 2) * (1 : ℝ) *
            particleCurrentEval
              (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
              hm2 f₂ x₀ β₀.toLinearMap) := by
  intro hm2 H x₀ f₂ β₀
  have hH_eq : H = (1 : ℝ) ^ 2 * 1 / (2 * (2 : ℝ) ^ 2) := by dsimp [H]; norm_num
  have hfp : SatisfiesMassShellFokkerPlanck
      (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
      (o := deSitterOrientation 1) (deSitterMetric 1 H) 2 1 f₂ := by
    rw [hH_eq]
    exact satisfiesMassShellFokkerPlanck_deSitterExponential 1 hm2 1 1
  refine ⟨hfp, fun hunscaled ↦ ?_⟩
  have hβ1 : (0 : ℝ) < 1 := zero_lt_one
  have hdom := chartTrivializedScalar_deSitterExponential_dom 1 H hm2 hβ1 1 x₀
  have hpdom := chartTrivializedScalar_deSitterExponential_poly_dom 1 H hm2 hβ1 1 x₀ 4
  have hG := fun β_E i ↦ integrable_greenFlux_deSitterExponential 1 H hm2 hβ1 1 x₀ β_E i
  have hsharp := (div_energyMomentum_eq hm2 ⟨deSitterRestrictedFrame 1 H x₀⟩
    (isOrthochronousFrame_deSitterFrameEquiv 1 H x₀) f₂
    (integrable_moment1_deSitterExponential 1 H hm2 hβ1 1)
    (Filter.Eventually.of_forall fun y ↦ integrable_moment2_deSitterExponential 1 H hm2 hβ1 1 y)
    hfp (deSitterTimeSlab_mem_nhds 1 x₀) (by norm_num : ((1 : ℕ) : ℝ) + 2 < ((4 : ℕ) : ℝ))
    (fun y _ _ ↦ (hdom.1.of_le (by simp)).contDiffAt) hpdom.1
    ((contDiff_fiber_deSitterExponentialDistribution 1 2 1 1 x₀).of_le (by simp))
    (fun β_E i ↦ (hG β_E i).1) (fun β_E i ↦ (hG β_E i).2)
    (fun u₀ β_E ↦
      integrable_verticalLaplacian_mul_linear_deSitterExponential 1 H hm2 hβ1 1 x₀ u₀ β_E)).1 β₀
  rw [hsharp] at hunscaled
  have hJ_pos : 0 < particleCurrentEval
      (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
      hm2 f₂ x₀ β₀.toLinearMap := by
    rw [particleCurrentEval_def]
    exact mul_pos (inv_pos.mpr hm2)
      (integral_massShellFiber_zero_deSitterExponential 1 H hm2 hβ1 1 x₀).2
  linarith

end Theorem15DiscrepancyCounterexamples

/-! ### 3. End-to-End Unconditional Fokker–Planck Balance Laws on `DeSitterSpace n` -/

section EndToEndDeSitterBalanceLaws

/-- **End-to-End Relativistic Fokker–Planck Balance-Law Instantiation on `DeSitterSpace n`**:
For every spatial dimension `n ≥ 1`, mass `m > 0`, inverse temperature `β > 0`, Boltzmann constant
`k_B > 0`, nonzero diffusion constant `σ ≠ 0`, and cosmic times `t₁, t₂ ∈ ℝ`, the explicit smooth
strictly positive distribution `f_dS := deSitterExponentialDistribution n m σ β` on
`DeSitterSpace n` with Hubble rate `H = σ² β / (2 m²)` unconditionally satisfies:
1. `SatisfiesMassShellFokkerPlanck` (`(𝓛_{L_m} - (σ²/2) Δ^{\mathrm{ver}}_m) f_dS = 0`),
2. **Theorem 13 (`div_g 𝒥 = 0`)**: `spacetimeDivergence (deSitterMetric n H) 𝒥 x = 0`,
3. **Non-trivial Cauchy flux conservation**: strictly positive conserved particle flux across the
   comoving unit ball `Metric.ball 0 1` at `t₁` and `t₂`,
4. **Strict Theorem 14 (`0 < div_g 𝒮`)**: strictly positive entropy production at every event `x`,
5. **Sharp Theorem 15 (`div_g 𝒯 = (σ² n / (2 m²)) 𝒥 ≠ 0`)**: exact `1/m²`-scaled non-vanishing
   energy-momentum divergence at every event `x`,
6. **Corollary 16 (`div_g(div_g 𝒯) = 0`)**: vanishing double divergence at every event `x`. -/
theorem deSitter_fokkerPlanck_balance_laws
    {n : ℕ} (hn : 1 ≤ n) {m β k_B σ : ℝ} (hm : 0 < m) (hβ : 0 < β) (hkB : 0 < k_B) (hσ : σ ≠ 0)
    (t₁ t₂ : ℝ) :
    let H : ℝ := σ ^ 2 * β / (2 * m ^ 2)
    let f_dS := deSitterExponentialDistribution n m σ β
    let hf1 := integrable_moment1_deSitterExponential n H hm hβ σ
    let hfS := integrable_entropy_deSitterExponential n H hm hβ σ
    let J := particleCurrentVec (deSitterMetric n H)
      (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm f_dS hf1
    let S := entropyCurrentVec (deSitterMetric n H)
      (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) k_B hm f_dS hfS
    let divT := energyMomentumDivVec (deSitterMetric n H)
      (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H) hm f_dS
    SatisfiesMassShellFokkerPlanck
        (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
        (o := deSitterOrientation n) (deSitterMetric n H) m σ f_dS ∧
      (∀ x : DeSitterSpace n, spacetimeDivergence (deSitterMetric n H) J x = 0) ∧
      (0 < cauchyParticleFlux (deSitterMetric n H)
            (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
            hm f_dS hf1
            (deSitterPatchCauchyMeasure n H (Metric.ball 0 1) t₁) (deSitterCauchyNormal n) ∧
        cauchyParticleFlux (deSitterMetric n H)
            (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
            hm f_dS hf1
            (deSitterPatchCauchyMeasure n H (Metric.ball 0 1) t₂) (deSitterCauchyNormal n) =
          cauchyParticleFlux (deSitterMetric n H)
            (hg := deSitterIsLorentzianMetric n H) (τ_or := deSitterTimeOrientation n H)
            hm f_dS hf1
            (deSitterPatchCauchyMeasure n H (Metric.ball 0 1) t₁) (deSitterCauchyNormal n)) ∧
      (∀ x : DeSitterSpace n, 0 < spacetimeDivergence (deSitterMetric n H) S x) ∧
      (∀ x : DeSitterSpace n,
        divT x = ((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) • J x ∧ divT x ≠ 0) ∧
      (∀ x : DeSitterSpace n, spacetimeDivergence (deSitterMetric n H) divT x = 0) := by
  intro H f_dS hf1 hfS J S divT
  have hfp := satisfiesMassShellFokkerPlanck_deSitterExponential n hm σ β
  have hdom := fun x ↦ chartTrivializedScalar_deSitterExponential_dom n H hm hβ σ x
  have hpdom := fun x ↦ chartTrivializedScalar_deSitterExponential_poly_dom n H hm hβ σ x (n + 3)
  have hW := fun x i ↦ integrable_laplacianFlux_deSitterExponential n H hm hβ σ x i
  have hWflog := fun x i ↦ integrable_laplacianFlux_mul_log_deSitterExponential n H hm hβ σ x i
  have hG := fun x β_E i ↦ integrable_greenFlux_deSitterExponential n H hm hβ σ x β_E i
  have hf_c2 : ∀ x : DeSitterSpace n, ContDiff ℝ 2 (fun z : DeSitterSpace n ↦ f_dS ⟨x, z⟩) :=
    fun x ↦ (contDiff_fiber_deSitterExponentialDistribution n m σ β x).of_le (by simp)
  have hJ_closed : ∀ x : DeSitterSpace n,
      tangentToModel (J x) =
        (Real.exp (-((σ ^ 2 * (n : ℝ) * β) / (2 * m ^ 2)) * x 0) *
          ∫ w : Fin n → ℝ, Real.exp (-β * massShellTimeCoord m w) ∂volume) •
          deSitterStdVec n 0 := fun x ↦ by
    dsimp only [J]
    rw [particleCurrentVec_deSitterExponential_eq n H hm hβ σ x]
    rfl
  have hJ_c1 : ContDiff ℝ 1 (fun x : DeSitterSpace n ↦ tangentToModel (J x)) := by
    rw [funext hJ_closed]
    refine ((Real.contDiff_exp.comp
      (contDiff_const.mul (deSitterProj n 0).contDiff)).mul contDiff_const).smul contDiff_const
  have hJ_hom : ∀ (t : ℝ) (y : Fin n → ℝ),
      tangentToModel (J (prependCoord t y)) 0 = tangentToModel (J (prependCoord t 0)) 0 := by
    intro t y
    rw [hJ_closed (prependCoord t y), hJ_closed (prependCoord t 0)]
    simp [prependCoord_zero]
  have hJi_zero : ∀ (x : DeSitterSpace n) (i : Fin n),
      tangentToModel (J x) (Fin.natAdd 1 i) = 0 := by
    intro x i
    have hne : Fin.natAdd 1 i ≠ (0 : Fin (1 + n)) := by
      intro h; have hv := congrArg Fin.val h; dsimp [Fin.natAdd] at hv; omega
    rw [hJ_closed x, Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_of_ne hne, smul_zero]
  refine ⟨hfp, fun x ↦ ?_, ⟨?_, ?_⟩, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (div_particleCurrent_eq_zero hm ⟨deSitterRestrictedFrame n H x⟩
      (isOrthochronousFrame_deSitterFrameEquiv n H x) f_dS hf1 hfp
      (deSitterTimeSlab_mem_nhds n x) (by push_cast; linarith)
      (fun y _ _ ↦ ((hdom x).1.of_le (by simp)).contDiffAt) (hpdom x).1
      (hf_c2 x) (fun i ↦ (hW x i).1) (fun i ↦ (hW x i).2)).2
  · let Q : Set (Fin n → ℝ) := Metric.ball 0 1
    have hQ_fin : volume Q < ⊤ := measure_ball_lt_top
    have _ : Fact (volume Q < ⊤) := ⟨hQ_fin⟩
    have hQ_pos : 0 < volume.real Q :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Fin n → ℝ) zero_lt_one).ne' hQ_fin.ne
    have hpair_n : ∀ x : DeSitterSpace n,
        deSitterMetric n H x (J x) (deSitterCauchyNormal n x) = tangentToModel (J x) 0 := by
      intro x
      rw [deSitterMetric_apply]
      have hsp : (∑ i : Fin n,
          (tangentToModel (J x)) (Fin.natAdd 1 i) *
            (tangentToModel (deSitterCauchyNormal n x)) (Fin.natAdd 1 i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hJi_zero x i, zero_mul]
      rw [hsp, mul_zero, add_zero]
      change -(tangentToModel (J x) 0) * (-deSitterStdVec n 0 0) = _
      rw [deSitterStdVec_apply, Pi.single_eq_same]; ring
    have hmeas_g : AEStronglyMeasurable
        (fun x : DeSitterSpace n ↦ deSitterMetric n H x (J x) (deSitterCauchyNormal n x))
        (deSitterPatchCauchyMeasure n H Q t₁) := by
      rw [funext hpair_n]
      exact ((deSitterProj n 0).continuous.comp hJ_c1.continuous).aestronglyMeasurable
    have hprep_meas : Measurable (prependCoord t₁ : (Fin n → ℝ) → DeSitterSpace n) := by
      refine measurable_pi_iff.mpr ?_
      rintro ⟨_ | i, hi⟩
      · exact measurable_const
      · let j : Fin n := ⟨i, by omega⟩
        have hK : (⟨i + 1, hi⟩ : Fin (1 + n)) = Fin.natAdd 1 j := Fin.ext (Nat.add_comm i 1)
        simp_rw [hK, prependCoord_natAdd]
        exact measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) j
    rw [cauchyParticleFlux_def, deSitterPatchCauchyMeasure_def,
      MeasureTheory.integral_map hprep_meas.aemeasurable hmeas_g,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    have hconst : (∫ y in Metric.ball (0 : Fin n → ℝ) 1,
        deSitterMetric n H (prependCoord t₁ y) (J (prependCoord t₁ y))
          (deSitterCauchyNormal n (prependCoord t₁ y)) ∂volume) =
        volume.real Q * tangentToModel (J (prependCoord t₁ 0)) 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball
        (fun y _ ↦ (hpair_n (prependCoord t₁ y)).trans (hJ_hom t₁ y)),
        MeasureTheory.setIntegral_const, smul_eq_mul]
    rw [hconst]
    have hJ0_pos : 0 < tangentToModel (J (prependCoord t₁ 0)) 0 := by
      rw [hJ_closed (prependCoord t₁ 0), Pi.smul_apply, deSitterStdVec_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one]
      exact mul_pos (Real.exp_pos _) (integral_exp_neg_massShellTimeCoord_pos n hm hβ)
    exact mul_pos (Real.exp_pos _) (mul_pos hQ_pos hJ0_pos)
  · exact cauchy_particle_flux_conserved_comovingPatch hm (Metric.ball 0 1) measurableSet_ball
      measure_ball_lt_top f_dS hf1 hfp
      (fun x ↦ deSitterTimeSlab_mem_nhds n x) (fun _ ↦ by push_cast; linarith)
      (fun x _ _ _ ↦ ((hdom x).1.of_le (by simp)).contDiffAt) (fun x ↦ (hpdom x).1)
      hf_c2 (fun x i ↦ (hW x i).1) (fun x i ↦ (hW x i).2) hJ_c1 hJ_hom hJi_zero t₁ t₂
  · let u₀ := deSitterRestrictedFrame n H x
    have hS_eq := (div_entropyCurrent_nonneg hkB.le hm u₀
      (isOrthochronousFrame_deSitterFrameEquiv n H x) f_dS
      (fun z ↦ deSitterExponentialDistribution_pos n m σ β ⟨x, z⟩) hfS hfp
      (deSitterTimeSlab_mem_nhds n x) (by push_cast; linarith)
      (fun _ ↦ ((hdom x).1.differentiable (by simp)).differentiableAt)
      (fun _ _ _ ↦ ((hdom x).2.1.of_le (by simp)).contDiffAt) (hpdom x).2
      (hf_c2 x) (fun i ↦ (hWflog x i).1) (fun i ↦ (hWflog x i).2)
      (integrable_verticalLaplacian_mul_log_deSitterExponential n H hm hβ σ x u₀)
      (integrable_gradNormSq_div_deSitterExponential n H hm hβ σ x u₀)).2.1
    rw [hS_eq]
    have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    exact mul_pos (div_pos (mul_pos hkB hσ_pos) (by positivity))
      (integral_gradNormSq_div_deSitterExponential_pos hn H hm hβ σ x u₀)
  · have hT_eq := (div_energyMomentum_eq hm ⟨deSitterRestrictedFrame n H x⟩
      (isOrthochronousFrame_deSitterFrameEquiv n H x) f_dS hf1
      (Filter.Eventually.of_forall fun y ↦ integrable_moment2_deSitterExponential n H hm hβ σ y)
      hfp (deSitterTimeSlab_mem_nhds n x) (by push_cast; linarith)
      (fun _ _ _ ↦ ((hdom x).1.of_le (by simp)).contDiffAt) (hpdom x).1
      (hf_c2 x) (fun β_E i ↦ (hG x β_E i).1) (fun β_E i ↦ (hG x β_E i).2)
      (fun u₀ β_E ↦
        integrable_verticalLaplacian_mul_linear_deSitterExponential n H hm hβ σ x u₀ β_E)).2
    refine ⟨hT_eq, ?_⟩
    intro hzero
    dsimp only [divT, J] at hzero ⊢
    rw [hT_eq] at hzero
    have h0_comp : tangentToModel (I := 𝓘(ℝ, DeSitterSpace n))
        (((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) • J x) 0 = 0 := by
      rw [hzero]; rfl
    change ((σ ^ 2 * (n : ℝ)) / (2 * m ^ 2)) * tangentToModel (J x) 0 = 0 at h0_comp
    have hc_pos : 0 < (σ ^ 2 * (n : ℝ)) / (2 * m ^ 2) :=
      div_pos (mul_pos (sq_pos_of_ne_zero hσ) (Nat.cast_pos.mpr hn)) (by positivity)
    have hJ0_pos : 0 < tangentToModel (J x) 0 := by
      rw [hJ_closed x, Pi.smul_apply, deSitterStdVec_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact mul_pos (Real.exp_pos _) (integral_exp_neg_massShellTimeCoord_pos n hm hβ)
    exact (mul_pos hc_pos hJ0_pos).ne' h0_comp
  · exact div_div_energyMomentum_eq_zero hm isOpen_univ (mem_univ x)
      (fun y _ ↦ ⟨deSitterRestrictedFrame n H y⟩)
      (fun y _ ↦ isOrthochronousFrame_deSitterFrameEquiv n H y)
      f_dS hf1 (integrable_moment2_deSitterExponential n H hm hβ σ) hfp
      (fun y _ ↦ deSitterTimeSlab_mem_nhds n y) (fun _ _ ↦ by push_cast; linarith)
      (fun y _ _ _ _ ↦ ((hdom y).1.of_le (by simp)).contDiffAt) (fun y _ ↦ (hpdom y).1)
      (fun y _ ↦ hf_c2 y) (fun i ↦ (hW x i).1) (fun i ↦ (hW x i).2)
      (fun y _ β_E i ↦ (hG y β_E i).1) (fun y _ β_E i ↦ (hG y β_E i).2)
      (fun y _ u₀ β_E ↦
        integrable_verticalLaplacian_mul_linear_deSitterExponential n H hm hβ σ y u₀ β_E)

private lemma deSitterMetric_stdVec_cauchyNormal (H c : ℝ) (z : DeSitterSpace 1) :
    deSitterMetric 1 H z (deSitterToTangent z (c • deSitterStdVec 1 0))
      (deSitterCauchyNormal 1 z) = c := by
  have hnorm : deSitterCauchyNormal 1 z = deSitterToTangent z (-deSitterStdVec 1 0) := rfl
  rw [hnorm, deSitterMetric_apply, Fin.sum_univ_one]
  simp_rw [deSitterToTangent_def]
  change -(c * deSitterStdVec 1 0 0) * (-deSitterStdVec 1 0 0) +
      Real.exp (2 * H * z 0) *
        ((c * deSitterStdVec 1 0 (Fin.natAdd 1 0)) * (-deSitterStdVec 1 0 (Fin.natAdd 1 0))) = c
  rw [deSitterStdVec_apply, deSitterStdVec_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : Fin.natAdd 1 (0 : Fin 1) ≠ 0)]
  ring

/-- **Formal `m = 2` refutation of the literal double-`m⁻¹` Cauchy flux normalization**
(`main.tex:753, 757, 762, 796`): on `DeSitterSpace 1` (`m = 2, β = 1, σ = 1, H = 1/8`), the
global smooth Fokker–Planck solution `deSitterExponentialDistribution 1 2 1 1` has strictly
positive single-`m⁻¹` Cauchy flux `𝓝(Σ_0) = ∫_{Σ_0} g(𝒥, n) vol = 2⁻¹ ∫_{Σ_0} ∫_{U^2_x} g(n, v) f
dσ^2_x vol > 0`, so multiplying by an outer `m⁻¹ = 2⁻¹` on top of `particleCurrentVec`'s `2⁻¹`
strictly disagrees with `2⁻¹ ∫_{𝒮_{Σ_0}} f ω_2`. -/
theorem not_cauchyParticleFlux_double_inv_eq :
    let H : ℝ := (1 : ℝ) / 8
    let f_dS := deSitterExponentialDistribution 1 2 1 1
    let hf1 : ∀ (x : DeSitterSpace 1) (α : TangentSpace 𝓘(ℝ, DeSitterSpace 1) x →ₗ[ℝ] ℝ),
        Integrable (fun w : MassShellFiber (deSitterTimeOrientation 1 H) 2 x ↦
          α w.1 * f_dS ⟨x, w.1⟩)
          (massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
            (deSitterTimeOrientation 1 H) (by positivity) x) :=
      fun x α ↦ integrable_moment1_deSitterExponential 1 H (by positivity) zero_lt_one 1 x α
    let J := particleCurrentVec (deSitterMetric 1 H)
      (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
      (by positivity) f_dS hf1
    (2 : ℝ)⁻¹ * ∫ x : DeSitterSpace 1,
        deSitterMetric 1 H x (J x) (deSitterCauchyNormal 1 x)
          ∂(deSitterPatchCauchyMeasure 1 H (Metric.ball 0 1) 0) ≠
      (2 : ℝ)⁻¹ * ∫ x : DeSitterSpace 1,
        (∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x,
          deSitterMetric 1 H x (deSitterCauchyNormal 1 x) v.1 * f_dS ⟨x, v.1⟩
            ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
              (deSitterTimeOrientation 1 H) (by positivity) x))
          ∂(deSitterPatchCauchyMeasure 1 H (Metric.ball 0 1) 0) := by
  intro H f_dS hf1 J
  have hflux_pos : 0 < cauchyParticleFlux (deSitterMetric 1 H)
      (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
      (by positivity) f_dS hf1
      (deSitterPatchCauchyMeasure 1 H (Metric.ball 0 1) 0) (deSitterCauchyNormal 1) := by
    let Q : Set (Fin 1 → ℝ) := Metric.ball 0 1
    have _ : Fact (volume Q < ⊤) := ⟨measure_ball_lt_top⟩
    have hQ_pos : 0 < volume.real Q :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Fin 1 → ℝ) zero_lt_one).ne'
        measure_ball_lt_top.ne
    have hc_pos : 0 < ∫ w : Fin 1 → ℝ, Real.exp (-1 * massShellTimeCoord 2 w) ∂volume :=
      integral_exp_neg_massShellTimeCoord_pos 1 (by positivity) zero_lt_one
    have hJ_val : ∀ y : Fin 1 → ℝ,
        deSitterMetric 1 H (prependCoord 0 y) (J (prependCoord 0 y))
          (deSitterCauchyNormal 1 (prependCoord 0 y)) =
        ∫ w : Fin 1 → ℝ, Real.exp (-1 * massShellTimeCoord 2 w) ∂volume := fun y ↦ by
      have hJc := particleCurrentVec_deSitterExponential_eq 1 H (m := 2) zero_lt_two zero_lt_one 1
        (prependCoord 0 y)
      dsimp only [J]
      have hJ_def : particleCurrentVec (deSitterMetric 1 H)
            (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
            (by positivity) f_dS hf1 (prependCoord 0 y) =
          particleCurrentVec (deSitterMetric 1 H)
            (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
            zero_lt_two (deSitterExponentialDistribution 1 2 1 1)
            (integrable_moment1_deSitterExponential 1 H zero_lt_two zero_lt_one 1)
            (prependCoord 0 y) := rfl
      rw [hJ_def, hJc, deSitterMetric_stdVec_cauchyNormal, prependCoord_zero]
      norm_num
    have hcont : Continuous (fun x : DeSitterSpace 1 ↦
        deSitterMetric 1 H x (J x) (deSitterCauchyNormal 1 x)) := by
      have hfn : (fun x : DeSitterSpace 1 ↦
          deSitterMetric 1 H x (J x) (deSitterCauchyNormal 1 x)) =
          fun x ↦ Real.exp (-((1 ^ 2 * (1 : ℝ) * 1) / (2 * 2 ^ 2)) * x 0) *
            ∫ w : Fin 1 → ℝ, Real.exp (-1 * massShellTimeCoord 2 w) ∂volume := by
        ext x
        have hJc := particleCurrentVec_deSitterExponential_eq 1 H (m := 2) zero_lt_two
          zero_lt_one 1 x
        dsimp only [J]
        have hJ_def : particleCurrentVec (deSitterMetric 1 H)
              (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
              (by positivity) f_dS hf1 x =
            particleCurrentVec (deSitterMetric 1 H)
              (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
              zero_lt_two (deSitterExponentialDistribution 1 2 1 1)
              (integrable_moment1_deSitterExponential 1 H zero_lt_two zero_lt_one 1) x := rfl
        rw [hJ_def, hJc, deSitterMetric_stdVec_cauchyNormal]
        norm_num
      rw [hfn]
      exact (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).mul
        continuous_const
    have hprep_meas : Measurable (prependCoord 0 : (Fin 1 → ℝ) → DeSitterSpace 1) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const
        · exact measurable_pi_apply (X := fun _ : Fin 1 ↦ ℝ) 0
    rw [cauchyParticleFlux_def, deSitterPatchCauchyMeasure_def,
      MeasureTheory.integral_map hprep_meas.aemeasurable hcont.aestronglyMeasurable,
      MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul,
      MeasureTheory.setIntegral_congr_fun measurableSet_ball (fun y _ ↦ hJ_val y),
      MeasureTheory.setIntegral_const, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) (mul_pos hQ_pos hc_pos)
  have hrhs :
      (2 : ℝ)⁻¹ * ∫ x : DeSitterSpace 1,
        (∫ v : MassShellFiber (deSitterTimeOrientation 1 H) 2 x,
          deSitterMetric 1 H x (deSitterCauchyNormal 1 x) v.1 * f_dS ⟨x, v.1⟩
            ∂(massShellHyperbolicMeasure (deSitterIsLorentzianMetric 1 H)
              (deSitterTimeOrientation 1 H) (by positivity) x))
          ∂(deSitterPatchCauchyMeasure 1 H (Metric.ball 0 1) 0) =
      cauchyParticleFlux (deSitterMetric 1 H)
        (hg := deSitterIsLorentzianMetric 1 H) (τ_or := deSitterTimeOrientation 1 H)
        (by positivity) f_dS hf1
        (deSitterPatchCauchyMeasure 1 H (Metric.ball 0 1) 0) (deSitterCauchyNormal 1) := by
    rw [cauchyParticleFlux_eq_fiber_integral, integral_const_mul]
  rw [hrhs, ← cauchyParticleFlux_def]
  intro heq
  linarith

end EndToEndDeSitterBalanceLaws

end Papers.arxiv_2403_12270
