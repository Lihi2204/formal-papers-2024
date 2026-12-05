module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.PoissonConvergence

/-!
# First Marginal Density Asymptotics

Formalizes Section 2 and Section 6, Corollary 2.5 (`\label{eq:marginal}`, Part 1) of
Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- `Papers.«arxiv-2405.02625».firstMarginalDensity_asymptotic`: asymptotic decomposition
  `ρ(x) = M''_N(x) μ̃_θ(x) + A''_N(x)` of the first marginal density of the Gibbs measure.
- `Papers.«arxiv-2405.02625».partitionFunction_one_step_ratio_le`: upper bound
  `Z_{N,β_{N+1}}^{Ṽ} L_θ ≤ 16 Z_{N+1,β_{N+1}}^V` in the regime `N⁻¹ ≪ β_N ≪ N⁻¹/²`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section FirstMarginalAsymptotics

variable {d : ℕ}

/-- **Corollary 2.5 (`\label{eq:marginal}`, Part 1 — first marginal density asymptotic)**:
for `1 ≤ N`, `0 < β`, and `α₀ < (N : ℝ) * β`, the first marginal density `ρ` of the
`(N + 1)`-particle Gibbs measure admits the representation `ρ(x) = M''_N(x) μ̃_θ(x) + A''_N(x)`
(`θ = N β`, `Ṽ = tiltedPotential V (N + 1) 1`), where `M''_N(x) > 0` satisfies
`|log M''_N(x)| ≤ |log R_ratio| + 4 √2 √N β g(0)` (with `R_ratio → 1` as `N → ∞`) and
`|A''_N(x)| ≤ C exp(-5 N β g(0)) μ̃_θ(x)`. -/
theorem firstMarginalDensity_asymptotic
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) (hθ : α₀ < (N : ℝ) * β) :
    let hV_tilde := isAdmissiblePotential_tiltedPotential hV (by omega : 1 < N + 1)
    let R_ratio : ℝ :=
      (partitionFunction g (tiltedPotential V (N + 1) 1) N β /
        partitionFunction g V (N + 1) β) * thermalNormalization hg hV_tilde hθ
    ∃ (M'' A'' : Space d → ℝ),
      0 < R_ratio ∧
      (∀ x : Space d,
        0 < M'' x ∧
        firstMarginalDensity g V N β x = M'' x * thermalDensity hg hV_tilde hθ x + A'' x ∧
        Real.log (M'' x) ≤
          Real.log R_ratio + 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0 ∧
        |Real.log (M'' x)| ≤
          |Real.log R_ratio| + 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0 ∧
        |A'' x| ≤
          R_ratio * Real.exp (-(5 * (N : ℝ) * β * g 0)) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0)) *
            thermalDensity hg hV_tilde hθ x) := by
  dsimp only
  set V_tilde : Space d → ℝ := tiltedPotential V (N + 1) 1
  have hV_tilde : IsAdmissiblePotential V_tilde α₀ :=
    isAdmissiblePotential_tiltedPotential hV (by omega : 1 < N + 1)
  have hθ_N1 : α₀ ≤ ((N + 1 : ℕ) : ℝ) * β := by
    have h1 : (N : ℝ) * β ≤ ((N + 1 : ℕ) : ℝ) * β :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) hβ.le
    exact hθ.le.trans h1
  have hZN_pos : 0 < partitionFunction g V_tilde N β :=
    partitionFunction_pos hg hV_tilde hβ hθ.le
  have hZN1_pos : 0 < partitionFunction g V (N + 1) β :=
    partitionFunction_pos hg hV hβ hθ_N1
  set L_θ : ℝ := thermalNormalization hg hV_tilde hθ
  have hL_pos : 0 < L_θ := thermalNormalization_pos hg hV_tilde hθ
  set R_ratio : ℝ :=
    (partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β) * L_θ
  have hR_pos : 0 < R_ratio := mul_pos (div_pos hZN_pos hZN1_pos) hL_pos
  set μθ : Measure (Space d) :=
    (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d))
  have hlap (x : Space d) :=
    laplace_double_potentialField_asymptotic hg hV_tilde hN hβ hθ le_rfl
      (fun _ : Fin 1 ↦ x)
  choose C_x E_x hlap_prop using hlap
  refine ⟨fun x ↦ R_ratio * C_x x,
    fun x ↦ R_ratio * L_θ⁻¹ * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) * E_x x,
    hR_pos, fun x ↦ ?_⟩
  obtain ⟨hCx_pos, hlap_eq, hCx_log, hEx_bnd⟩ := hlap_prop x
  have hMx_pos : 0 < R_ratio * C_x x := mul_pos hR_pos hCx_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htilt_mul : (N : ℝ) * V_tilde x = ((N + 1 : ℕ) : ℝ) * V x := by
    dsimp only [V_tilde]
    rw [tiltedPotential_def]
    simp only [Nat.add_sub_cancel]
    field_simp [hN_ne]
  -- Relate `firstMarginalDensity` to `hamiltonian_split_prefix` at `k = 1`
  have hmarg_eq :
      firstMarginalDensity g V N β x =
      (partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β) *
        Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
        ∫ Z : Fin N → Space d,
          Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
          ∂gibbsMeasure g V_tilde N β := by
    rw [firstMarginalDensity_def]
    have h_gibbs_int :
        (∫ Z : Fin N → Space d,
          Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
          ∂gibbsMeasure g V_tilde N β) =
        (partitionFunction g V_tilde N β)⁻¹ *
          ∫ Z : Fin N → Space d,
            Real.exp (-β * hamiltonian g V_tilde Z) *
              Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
            ∂Measure.pi (fun _ ↦ volume) := by
      rw [gibbsMeasure_def]
      let q : (Fin N → Space d) → ℝ≥0 := fun X ↦
        ⟨Real.exp (-β * hamiltonian g V_tilde X) / partitionFunction g V_tilde N β,
          div_nonneg (Real.exp_pos _).le hZN_pos.le⟩
      have hq_meas : Measurable q :=
        ((Measurable.exp (measurable_const.mul (measurable_hamiltonian hg hV_tilde N))).div_const
          _).subtype_mk
      have hgb : (Measure.pi fun _ : Fin N ↦ (volume : Measure (Space d))).withDensity
          (fun X ↦ ENNReal.ofReal
            (Real.exp (-β * hamiltonian g V_tilde X) / partitionFunction g V_tilde N β)) =
          (Measure.pi fun _ : Fin N ↦ (volume : Measure (Space d))).withDensity
            fun X ↦ (q X : ℝ≥0∞) := by
        congr 1 with X; exact ENNReal.ofReal_eq_coe_nnreal (q X).2
      rw [hgb, integral_withDensity_eq_integral_smul hq_meas, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
      dsimp only [q]
      change (Real.exp (-β * hamiltonian g V_tilde Z) / partitionFunction g V_tilde N β) * _ = _
      ring
    have h_alg :
        partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β *
          Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
          ((partitionFunction g V_tilde N β)⁻¹ *
            ∫ Z : Fin N → Space d,
              Real.exp (-β * hamiltonian g V_tilde Z) *
                Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
              ∂Measure.pi (fun _ ↦ volume)) =
        (partitionFunction g V (N + 1) β)⁻¹ *
          (Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
            ∫ Z : Fin N → Space d,
              Real.exp (-β * hamiltonian g V_tilde Z) *
                Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
              ∂Measure.pi (fun _ ↦ volume)) := by
      have h_cancel : partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β *
          (partitionFunction g V_tilde N β)⁻¹ = (partitionFunction g V (N + 1) β)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hZN_pos.ne', one_mul]
      calc _ = (partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β *
              (partitionFunction g V_tilde N β)⁻¹) *
            (Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
              ∫ Z : Fin N → Space d,
                Real.exp (-β * hamiltonian g V_tilde Z) *
                  Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
                ∂Measure.pi (fun _ ↦ volume)) := by ring
        _ = _ := by rw [h_cancel]
    rw [h_gibbs_int, h_alg,
      ← integral_const_mul (Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
    beta_reduce
    have hsplit := hamiltonian_split_prefix (V := V) hg (by omega : 1 < N + 1)
      (fun _ : Fin 1 ↦ x) Z
    simp only [Nat.add_sub_cancel, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, zero_add] at hsplit
    have hcons : splitConfig (by omega : 1 ≤ N + 1) (fun _ : Fin 1 ↦ x) Z = Fin.cons x Z := by
      funext i; refine Fin.cases ?_ ?_ i
      · exact splitConfig_left (by omega : 1 ≤ N + 1) (fun _ : Fin 1 ↦ x) Z 0
      · intro j
        rw [splitConfig_def]
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : (finCongr (Nat.add_sub_of_le (by omega : 1 ≤ N + 1))).symm j.succ =
            Fin.natAdd 1 (finCongr (by omega : N = N + 1 - 1) j) := by
          ext; simp [Nat.add_comm]
        rw [hidx, Fin.append_right]
        simp
    rw [← hcons, hsplit, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [V_tilde]; ring
  have hZ_div :
      partitionFunction g V_tilde N β / partitionFunction g V (N + 1) β = R_ratio * L_θ⁻¹ := by
    dsimp only [R_ratio]
    rw [mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one]
  have hlap_eq' :
      (∫ Z : Fin N → Space d,
        Real.exp (-2 * (N : ℝ) * β * potentialField g (empiricalMeasure Z) x)
        ∂gibbsMeasure g V_tilde N β) =
      C_x x * Real.exp (-2 * (N : ℝ) * β * potentialField g μθ x) + E_x x := by
    simpa using hlap_eq
  refine ⟨hMx_pos, ?_, ?_, ?_, ?_⟩
  · rw [hmarg_eq, hZ_div, hlap_eq', mul_add]
    congr 1
    rw [thermalDensity_def]
    have hL_eq : thermalNormalization hg hV_tilde hθ = L_θ := rfl
    rw [hL_eq]
    have hexp_eq :
        -β * ((N + 1 : ℕ) : ℝ) * V x + -2 * (N : ℝ) * β * potentialField g μθ x =
        -((N : ℝ) * β) * (2 * potentialField g μθ x + V_tilde x) := by
      have : ((N + 1 : ℕ) : ℝ) * V x = (N : ℝ) * V_tilde x := htilt_mul.symm
      linear_combination -β * this
    calc R_ratio * L_θ⁻¹ * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
          (C_x x * Real.exp (-2 * (N : ℝ) * β * potentialField g μθ x))
        = (R_ratio * C_x x) * (L_θ⁻¹ *
            (Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) *
              Real.exp (-2 * (N : ℝ) * β * potentialField g μθ x))) := by ring
      _ = (R_ratio * C_x x) * (L_θ⁻¹ *
            Real.exp (-((N : ℝ) * β) * (2 * potentialField g μθ x + V_tilde x))) := by
          rw [← Real.exp_add, hexp_eq]
      _ = (fun x ↦ R_ratio * C_x x) x *
            (L_θ⁻¹ * Real.exp (-((N : ℝ) * β) *
              (2 * potentialField g
                (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x +
                V_tilde x))) := by
          dsimp only [μθ]
  · rw [Real.log_mul hR_pos.ne' hCx_pos.ne']
    have hCx_b : |Real.log (C_x x)| ≤ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0 := by
      have h1 : (1 : ℝ) + 1 = 2 := by norm_num
      simpa [h1] using hCx_log
    linarith [(abs_le.mp hCx_b).2]
  · rw [Real.log_mul hR_pos.ne' hCx_pos.ne']
    have hCx_b : |Real.log (C_x x)| ≤ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0 := by
      have h1 : (1 : ℝ) + 1 = 2 := by norm_num
      simpa [h1] using hCx_log
    calc |Real.log R_ratio + Real.log (C_x x)|
        ≤ |Real.log R_ratio| + |Real.log (C_x x)| := abs_add_le _ _
      _ ≤ |Real.log R_ratio| + 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0 := by linarith
  · have hg0 : 0 < g 0 := hg.zero_pos
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R_ratio * L_θ⁻¹ *
      Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x))]
    have hEx_b : |E_x x| ≤ Real.exp (-(7 * (N : ℝ) * β * g 0)) *
        (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0)) := by
      have h1 : (1 : ℝ) + 1 = 2 := by norm_num
      have h2 : (4 + 3 : ℝ) = 7 := by norm_num
      simpa [h1, h2] using hEx_bnd
    have hV_to_ρ :
        L_θ⁻¹ * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) ≤
        Real.exp (2 * (N : ℝ) * β * g 0) * thermalDensity hg hV_tilde hθ x := by
      rw [thermalDensity_def]
      have hL_eq : thermalNormalization hg hV_tilde hθ = L_θ := rfl
      rw [hL_eq, ← mul_assoc (Real.exp _), mul_comm (Real.exp _), mul_assoc L_θ⁻¹, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hL_pos.le)
      have hpot_le :
          potentialField g
            (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x ≤ g 0 := by
        rw [potentialField_def]
        have hint : Integrable (fun y : Space d ↦ g (x - y))
            (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) :=
          Integrable.of_bound
            (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
            (g 0) (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
        calc ∫ y : Space d, g (x - y)
              ∂(thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d))
            ≤ ∫ _ : Space d, g 0
              ∂(thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) :=
              integral_mono hint (integrable_const _) fun y ↦ hg.le_zero _
          _ = g 0 := by simp
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have h_sub_arg :
          -((N : ℝ) * β) * (2 * potentialField g
            (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x + V_tilde x) =
          -β * ((N + 1 : ℕ) : ℝ) * V x -
            2 * (N : ℝ) * β * potentialField g
              (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d)) x := by
        have : (N : ℝ) * V_tilde x = ((N + 1 : ℕ) : ℝ) * V x := htilt_mul
        linear_combination -β * this
      rw [h_sub_arg]
      nlinarith [mul_nonneg hN_pos.le hβ.le]
    calc R_ratio * L_θ⁻¹ * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x) * |E_x x|
        = R_ratio * (L_θ⁻¹ * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * V x)) * |E_x x| := by ring
      _ ≤ R_ratio * (Real.exp (2 * (N : ℝ) * β * g 0) * thermalDensity hg hV_tilde hθ x) *
            (Real.exp (-(7 * (N : ℝ) * β * g 0)) *
              (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV_to_ρ hR_pos.le) hEx_b (abs_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg hZN_pos.le hZN1_pos.le) hL_pos.le)
              (mul_nonneg (Real.exp_pos _).le (thermalDensity_pos hg hV_tilde hθ x).le))
      _ = R_ratio * (Real.exp (2 * (N : ℝ) * β * g 0) * Real.exp (-(7 * (N : ℝ) * β * g 0))) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0)) *
            thermalDensity hg hV_tilde hθ x := by ring
      _ = R_ratio * Real.exp (-5 * (N : ℝ) * β * g 0) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0)) *
            thermalDensity hg hV_tilde hθ x := by
          rw [← Real.exp_add]
          have h_exp : 2 * (N : ℝ) * β * g 0 + -(7 * (N : ℝ) * β * g 0) =
              -5 * (N : ℝ) * β * g 0 := by ring
          rw [h_exp]
      _ = R_ratio * Real.exp (-(5 * (N : ℝ) * β * g 0)) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β * g 0)) *
            thermalDensity hg hV_tilde hθ x := by
          have h5_neg : -5 * (N : ℝ) * β * g 0 = -(5 * (N : ℝ) * β * g 0) := by ring
          rw [h5_neg]

/-- Upper bound on the one-step partition-function ratio in the regime `N⁻¹ ≪ β_N ≪ N⁻¹/²`. -/
lemma partitionFunction_one_step_ratio_le
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (hN1 : 1 ≤ N) (hθ : α₀ < (N : ℝ) * β (N + 1)),
        (partitionFunction g (tiltedPotential V (N + 1) 1) N (β (N + 1)) /
          partitionFunction g V (N + 1) (β (N + 1))) *
          thermalNormalization hg
            (isAdmissiblePotential_tiltedPotential hV (Nat.succ_lt_succ hN1)) hθ ≤ 16 := by
  have hg0 : 0 < g 0 := hg.zero_pos
  have hβ_zero : Tendsto (fun N : ℕ ↦ β (N + 1)) atTop (𝓝 0) := by
    have h_sqrt_inv : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h_prod : Tendsto
        (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) * β (N + 1))) atTop (𝓝 0) := by
      simpa using h_sqrt_inv.mul (hNβ_half.comp (tendsto_add_atTop_nat 1))
    refine h_prod.congr fun N ↦ ?_
    have hne : Real.sqrt ((N + 1 : ℕ) : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
    field_simp [hne]
  have hθ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β (N + 1)) atTop atTop := by
    have hge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) * β (N + 1)) ≤
        (N : ℝ) * β (N + 1) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        push_cast; linarith
      nlinarith [hβ_pos (N + 1)]
    exact tendsto_atTop_mono' atTop hge
      ((hNβ_top.comp (tendsto_add_atTop_nat 1)).const_mul_atTop (by norm_num))
  have hθ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β (N + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hNβ_half.comp (tendsto_add_atTop_nat 1))
      (fun N ↦ by have := (hβ_pos (N + 1)).le; positivity) (fun N ↦ ?_)
    have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ N))
    exact mul_le_mul_of_nonneg_right hsq (hβ_pos (N + 1)).le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hθ_top.eventually_ge_atTop (max (2 * α₀ + 1) 1))
  let θ_seq : ℕ → ℝ := fun r ↦ ((r + N₁ : ℕ) : ℝ) * β (r + N₁ + 1)
  have hθ_seq_ge : ∀ r, α₀ < θ_seq r := fun r ↦ by
    have := hN₁ (r + N₁) (Nat.le_add_left N₁ r)
    have := hV.alpha_pos
    linarith [le_max_left (2 * α₀ + 1) 1]
  have hθ_seq_top : Tendsto θ_seq atTop atTop := hθ_top.comp (tendsto_add_atTop_nat N₁)
  let θ_seq' : ℕ → ℝ := fun r ↦ ((r + N₁ + 1 : ℕ) : ℝ) * β (r + N₁ + 1)
  have hθ_seq'_ge : ∀ r, α₀ < θ_seq' r := fun r ↦ by
    have hle : θ_seq r ≤ θ_seq' r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _))
        (hβ_pos (r + N₁ + 1)).le
    exact lt_of_lt_of_le (hθ_seq_ge r) hle
  have hθ_seq'_top : Tendsto θ_seq' atTop atTop :=
    tendsto_atTop_mono (fun r ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) (hβ_pos (r + N₁ + 1)).le) hθ_seq_top
  have hL1_dens' := tendsto_thermalDensity_L1 hg hV hent hθ_seq'_ge hθ_seq'_top
  obtain ⟨R₀, hR₀_sub⟩ :=
    (isCompact_tsupport_equilibriumMeasure hg hV).isBounded.subset_closedBall 0
  let U : Set (Space d) := Metric.closedBall 0 (max R₀ 0)
  have hU_meas : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hρV_U : (∫ x in U, equilibriumDensity hg hV x ∂volume) = 1 := by
    have hsupp_U : (equilibriumMeasure hg hV : Measure (Space d)).support ⊆ U :=
      hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hcompl_zero : (equilibriumMeasure hg hV : Measure (Space d)) Uᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsupp_U)
        (equilibriumMeasure hg hV : Measure (Space d)).measure_compl_support
    have hU_one : (equilibriumMeasure hg hV : Measure (Space d)) U = 1 := by
      have htot := measure_add_measure_compl (μ := (equilibriumMeasure hg hV : Measure (Space d)))
        hU_meas
      rw [hcompl_zero, add_zero, measure_univ] at htot
      exact htot
    let qV : Space d → ℝ≥0 := fun x ↦
      ⟨equilibriumDensity hg hV x, equilibriumDensity_nonneg hg hV x⟩
    have hμV_eq : (equilibriumMeasure hg hV : Measure (Space d)) =
        volume.withDensity fun x ↦ (qV x : ℝ≥0∞) := by
      rw [equilibriumMeasure_eq_withDensity hg hV hent]
      congr 1 with x; exact ENNReal.ofReal_eq_coe_nnreal (qV x).2
    rw [hμV_eq, withDensity_apply _ hU_meas] at hU_one
    have hU_ofReal : ENNReal.ofReal (∫ x in U, equilibriumDensity hg hV x ∂volume) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_equilibriumDensity hg hV).integrableOn
        (ae_of_all _ fun _ ↦ equilibriumDensity_nonneg hg hV _)]
      have h_eq_fn : (fun x ↦ ENNReal.ofReal (equilibriumDensity hg hV x)) =
          fun x ↦ (qV x : ℝ≥0∞) := by
        ext x; exact ENNReal.ofReal_eq_coe_nnreal (qV x).2
      rw [h_eq_fn]
      exact hU_one
    have hto := congrArg ENNReal.toReal hU_ofReal
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hU_meas fun x _ ↦
      equilibriumDensity_nonneg hg hV x), ENNReal.toReal_one] at hto
    exact hto
  have hev_mass_N1 : ∀ᶠ N : ℕ in atTop,
      ∀ (hθ_N1 : α₀ < ((N + 1 : ℕ) : ℝ) * β (N + 1)),
        3 / 4 ≤ ∫ x in U, thermalDensity hg hV hθ_N1 x ∂volume := by
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hL1_dens' (1 / 4) (by norm_num)
    refine eventually_atTop.mpr ⟨N₁ + R₁, fun N hN hθ_N1 ↦ ?_⟩
    have hr := hR₁ (N - N₁) (by omega)
    rw [Real.dist_eq, abs_lt] at hr
    have hsub : N - N₁ + N₁ = N := Nat.sub_add_cancel (by omega)
    have hθ_eq : θ_seq' (N - N₁) = ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
      dsimp only [θ_seq']; rw [hsub]
    have hρ_eq : thermalDensity hg hV hθ_N1 = thermalDensity hg hV (hθ_seq'_ge (N - N₁)) := by
      ext y; rw [thermalDensity_def, thermalDensity_def]
      simp_rw [hθ_eq]
    rw [hρ_eq]
    have hint_sub : Integrable (fun y ↦ thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y -
        equilibriumDensity hg hV y) volume :=
      (integrable_thermalDensity hg hV _).sub (integrable_equilibriumDensity hg hV)
    have habs_le :
        |(∫ y in U, thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y ∂volume) -
          (∫ y in U, equilibriumDensity hg hV y ∂volume)| ≤
        ∫ y : Space d, |thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y -
          equilibriumDensity hg hV y| ∂volume := by
      rw [← integral_sub (integrable_thermalDensity hg hV _).integrableOn
        (integrable_equilibriumDensity hg hV).integrableOn]
      calc |∫ y in U, (thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y -
              equilibriumDensity hg hV y) ∂volume|
          ≤ ∫ y in U, |thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y -
              equilibriumDensity hg hV y| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : Space d, |thermalDensity hg hV (hθ_seq'_ge (N - N₁)) y -
              equilibriumDensity hg hV y| ∂volume :=
            setIntegral_le_integral hint_sub.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    have hdiff := (abs_le.mp habs_le).1
    linarith [hr.2]
  have hev_tilt_L1 : ∀ᶠ N : ℕ in atTop,
      4 * Real.sqrt ((1 : ℝ) * β (N + 1) * g 0) ≤ 1 / 4 := by
    have ht : Tendsto (fun N : ℕ ↦ 4 * Real.sqrt ((1 : ℝ) * β (N + 1) * g 0))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) * β (N + 1) * g 0) atTop (𝓝 0) := by
        simpa using (hβ_zero.const_mul 1).mul_const (g 0)
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).const_mul 4
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_B : ∀ᶠ N : ℕ in atTop,
      4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0 ≤ Real.log 2 := by
    have ht : Tendsto (fun N : ℕ ↦ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0)
        atTop (𝓝 (0 : ℝ)) := by
      have hrew : (fun N : ℕ ↦ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0) =
          fun N : ℕ ↦ (4 * Real.sqrt 2 * g 0) * (Real.sqrt (N : ℝ) * β (N + 1)) := by ext N; ring
      rw [hrew]; simpa using hθ_half.const_mul (4 * Real.sqrt 2 * g 0)
    exact ht.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < Real.log 2))
  have hev_tail : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(5 * ((N : ℝ) * β (N + 1)) * g 0)) * (1 + Real.exp 1) ≤ 1 / 4 := by
    have harg : Tendsto (fun N : ℕ ↦ -(5 * ((N : ℝ) * β (N + 1)) * g 0)) atTop atBot := by
      have hpos_c : 0 < 5 * g 0 := by positivity
      have hprod := hθ_top.const_mul_atTop hpos_c
      have hrew : (fun N : ℕ ↦ -(5 * ((N : ℝ) * β (N + 1)) * g 0)) =
          fun N : ℕ ↦ -((5 * g 0) * ((N : ℝ) * β (N + 1))) := by ext N; ring
      rw [hrew]; exact tendsto_neg_atTop_atBot.comp hprod
    have ht : Tendsto (fun N : ℕ ↦
        Real.exp (-(5 * ((N : ℝ) * β (N + 1)) * g 0)) * (1 + Real.exp 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (1 + Real.exp 1)
    exact ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hev_mass_N1, hev_tilt_L1, hev_B, hev_tail] with
    N hmass_U_N1 htilt_L1 hB_le htail_le hN1 hθ
  have hB_le1 : 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0 ≤ 1 :=
    hB_le.trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  set V_tilde : Space d → ℝ := tiltedPotential V (N + 1) 1
  have hV_tilde : IsAdmissiblePotential V_tilde α₀ :=
    isAdmissiblePotential_tiltedPotential hV (by omega : 1 < N + 1)
  set θ : ℝ := (N : ℝ) * β (N + 1)
  have hθ_pos : 0 < θ := lt_trans hV.alpha_pos hθ
  set L_θ : ℝ := thermalNormalization hg hV_tilde hθ
  have hL_pos : 0 < L_θ := thermalNormalization_pos hg hV_tilde hθ
  set ρ_θ : Space d → ℝ := thermalDensity hg hV_tilde hθ
  set μ_θ : Measure (Space d) :=
    (thermalEquilibriumMeasure hg hV_tilde hθ : Measure (Space d))
  have hθ_N1 : α₀ < ((N + 1 : ℕ) : ℝ) * β (N + 1) := by
    have h1 : (N : ℝ) * β (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * β (N + 1) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ N)) (hβ_pos (N + 1)).le
    exact lt_of_lt_of_le hθ h1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htilt_mul : ∀ x : Space d, (N : ℝ) * V_tilde x = ((N + 1 : ℕ) : ℝ) * V x := by
    intro x
    dsimp only [V_tilde]
    rw [tiltedPotential_def]
    simp only [Nat.add_sub_cancel]
    field_simp [hN_ne]
  have hZN_pos : 0 < partitionFunction g V_tilde N (β (N + 1)) :=
    partitionFunction_pos hg hV_tilde (hβ_pos (N + 1)) hθ.le
  have hZN1_pos : 0 < partitionFunction g V (N + 1) (β (N + 1)) :=
    partitionFunction_pos hg hV (hβ_pos (N + 1)) hθ_N1.le
  have hmass_tilde_U : (1 / 2 : ℝ) ≤ ∫ x in U, ρ_θ x ∂volume := by
    have h_l1 := thermalDensity_tilted_L1_sub_le hg hV (le_refl 1) (by omega : 1 < N + 1)
      (hβ_pos (N + 1)) (by simpa using hθ) hθ_N1
    have h_sub_U :
        |(∫ x in U, ρ_θ x ∂volume) -
          (∫ x in U, thermalDensity hg hV hθ_N1 x ∂volume)| ≤
        ∫ x : Space d, |ρ_θ x - thermalDensity hg hV hθ_N1 x| ∂volume := by
      rw [← integral_sub (integrable_thermalDensity hg hV_tilde hθ).integrableOn
        (integrable_thermalDensity hg hV hθ_N1).integrableOn]
      calc |∫ x in U, (ρ_θ x - thermalDensity hg hV hθ_N1 x) ∂volume|
          ≤ ∫ x in U, |ρ_θ x - thermalDensity hg hV hθ_N1 x| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : Space d, |ρ_θ x - thermalDensity hg hV hθ_N1 x| ∂volume :=
            setIntegral_le_integral
              ((integrable_thermalDensity hg hV_tilde hθ).sub
                (integrable_thermalDensity hg hV hθ_N1)).abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)
    have h_l1' :
        (∫ x : Space d, |ρ_θ x - thermalDensity hg hV hθ_N1 x| ∂volume) ≤ 1 / 4 :=
      (h_l1.trans_eq (by norm_num)).trans htilt_L1
    have h1 := (abs_le.mp (h_sub_U.trans h_l1')).1
    have h2 := hmass_U_N1 hθ_N1
    linarith
  have h_int_N1 : Integrable (fun W : Fin (N + 1) → Space d ↦
      Real.exp (-(β (N + 1)) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
    by_contra hnot
    have h0 := hZN1_pos
    rw [partitionFunction_def, integral_undef hnot] at h0
    exact lt_irrefl 0 h0
  have hmp1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (N + 1) ↦ (volume : Measure (Space d))) 0
  have h_int_prod : Integrable
      (fun p : Space d × (Fin N → Space d) ↦
        Real.exp (-(β (N + 1)) * hamiltonian g V
          ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm p)))
      ((volume : Measure (Space d)).prod
        (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d))))) :=
    (hmp1.symm.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d)
        0).symm.measurableEmbedding).mpr h_int_N1
  let g_slice : Space d → ℝ := fun x ↦
    Real.exp (-(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x) *
      ∫ Z : Fin N → Space d,
        Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x)
        ∂gibbsMeasure g V_tilde N (β (N + 1))
  have hinner : ∀ x : Space d,
      (∫ Z : Fin N → Space d,
        Real.exp (-(β (N + 1)) * hamiltonian g V (Fin.cons x Z))
        ∂Measure.pi (fun _ ↦ volume)) =
      partitionFunction g V_tilde N (β (N + 1)) * g_slice x := by
    intro x
    dsimp only [g_slice]
    rw [gibbsMeasure_def]
    let q : (Fin N → Space d) → ℝ≥0 := fun Z ↦
      ⟨Real.exp (-(β (N + 1)) * hamiltonian g V_tilde Z) /
          partitionFunction g V_tilde N (β (N + 1)),
        div_nonneg (Real.exp_pos _).le hZN_pos.le⟩
    have hq_meas : Measurable q :=
      ((Measurable.exp (measurable_const.mul (measurable_hamiltonian hg hV_tilde N))).div_const
        _).subtype_mk
    have hgb : (Measure.pi fun _ : Fin N ↦ (volume : Measure (Space d))).withDensity
        (fun Z ↦ ENNReal.ofReal
          (Real.exp (-(β (N + 1)) * hamiltonian g V_tilde Z) /
            partitionFunction g V_tilde N (β (N + 1)))) =
        (Measure.pi fun _ : Fin N ↦ (volume : Measure (Space d))).withDensity
          fun Z ↦ (q Z : ℝ≥0∞) := by
      congr 1 with Z; exact ENNReal.ofReal_eq_coe_nnreal (q Z).2
    rw [hgb, integral_withDensity_eq_integral_smul hq_meas, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun Z ↦ ?_)
    change _ = partitionFunction g V_tilde N (β (N + 1)) * (_ * ((q Z : ℝ) * _))
    dsimp only [q]
    have hsplit := hamiltonian_split_prefix (V := V) hg (by omega : 1 < N + 1)
      (fun _ : Fin 1 ↦ x) Z
    simp only [Nat.add_sub_cancel, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.erase_singleton, Finset.sum_empty, zero_add] at hsplit
    have hcons : splitConfig (by omega : 1 ≤ N + 1) (fun _ : Fin 1 ↦ x) Z = Fin.cons x Z := by
      funext i; refine Fin.cases ?_ ?_ i
      · exact splitConfig_left (by omega : 1 ≤ N + 1) (fun _ : Fin 1 ↦ x) Z 0
      · intro j
        rw [splitConfig_def]
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : (finCongr (Nat.add_sub_of_le (by omega : 1 ≤ N + 1))).symm j.succ =
            Fin.natAdd 1 (finCongr (by omega : N = N + 1 - 1) j) := by
          ext; simp [Nat.add_comm]
        rw [hidx, Fin.append_right]
        simp
    rw [← hcons, hsplit]
    calc Real.exp (-(β (N + 1)) * (((N + 1 : ℕ) : ℝ) * V x +
            hamiltonian g V_tilde Z + 2 * (N : ℝ) * potentialField g (empiricalMeasure Z) x))
        = Real.exp (-(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x) *
            Real.exp (-(β (N + 1)) * hamiltonian g V_tilde Z) *
            Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [θ, V_tilde]; ring
      _ = partitionFunction g V_tilde N (β (N + 1)) *
            (Real.exp (-(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x) *
              (Real.exp (-(β (N + 1)) * hamiltonian g V_tilde Z) /
                partitionFunction g V_tilde N (β (N + 1)) *
                Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x))) := by
          field_simp [hZN_pos.ne']
  have hZN1_split : partitionFunction g V (N + 1) (β (N + 1)) =
      partitionFunction g V_tilde N (β (N + 1)) * ∫ x : Space d, g_slice x ∂volume := by
    conv_lhs => rw [partitionFunction_def]
    rw [← hmp1.symm.map_eq,
      integral_map hmp1.symm.measurable.aemeasurable
        (by rw [hmp1.symm.map_eq]; exact h_int_N1.aestronglyMeasurable),
      integral_prod _ h_int_prod]
    have hsymm : ∀ (x : Space d) (Z : Fin N → Space d),
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm (x, Z) = Fin.cons x Z := by
      intro x Z; ext i; refine Fin.cases ?_ ?_ i <;> simp
    simp_rw [hsymm, hinner, integral_const_mul]
  have hg_slice_int : Integrable g_slice volume := by
    have h_fub_int := h_int_prod.integral_prod_left
    have hsymm : ∀ (x : Space d) (Z : Fin N → Space d),
        (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) 0).symm (x, Z) = Fin.cons x Z := by
      intro x Z; ext i; refine Fin.cases ?_ ?_ i <;> simp
    simp_rw [hsymm, hinner] at h_fub_int
    simpa [hZN_pos.ne'] using h_fub_int.const_mul (partitionFunction g V_tilde N (β (N + 1)))⁻¹
  have hpt_U : ∀ x ∈ U, (1 / 4 : ℝ) * L_θ * ρ_θ x ≤ g_slice x := by
    intro x _
    obtain ⟨C_x, E_x, hCx_pos, hlap_eq, hCx_log, hEx_bnd⟩ :=
      laplace_double_potentialField_asymptotic hg hV_tilde hN1 (hβ_pos (N + 1)) hθ le_rfl
        (fun _ : Fin 1 ↦ x)
    have hCx_ge : (1 / 2 : ℝ) ≤ C_x := by
      have h1 : (1 : ℝ) + 1 = 2 := by norm_num
      have hCx_b : |Real.log C_x| ≤ Real.log 2 := by
        have : |Real.log C_x| ≤ 4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0 := by
          simpa [h1] using hCx_log
        linarith
      have hlo : -Real.log 2 ≤ Real.log C_x := (abs_le.mp hCx_b).1
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ Real.exp (Real.log C_x) := Real.exp_le_exp.mpr hlo
        _ = C_x := Real.exp_log hCx_pos
    have hpot_le : potentialField g μ_θ x ≤ g 0 := by
      rw [potentialField_def]
      have hint : Integrable (fun y : Space d ↦ g (x - y)) μ_θ :=
        Integrable.of_bound
          (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (g 0) (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
      calc ∫ y : Space d, g (x - y) ∂μ_θ ≤ ∫ _ : Space d, g 0 ∂μ_θ :=
            integral_mono hint (integrable_const _) fun y ↦ hg.le_zero _
        _ = g 0 := by simp [μ_θ]
    have hEx_lo : -((1 / 4 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x)) ≤ E_x := by
      have h1 : (1 : ℝ) + 1 = 2 := by norm_num
      have h2 : (4 + 3 : ℝ) = 7 := by norm_num
      have hEx_b : |E_x| ≤ Real.exp (-(7 * θ * g 0)) * (1 + Real.exp 1) := by
        have hb : |E_x| ≤ Real.exp (-(7 * (N : ℝ) * β (N + 1) * g 0)) *
            (1 + Real.exp (4 * Real.sqrt 2 * Real.sqrt (N : ℝ) * β (N + 1) * g 0)) := by
          simpa [h1, h2] using hEx_bnd
        have h3 : -(7 * (N : ℝ) * β (N + 1) * g 0) = -(7 * θ * g 0) := by
          dsimp only [θ]; ring
        rw [h3] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (Real.exp_le_exp.mpr hB_le1) 1) (Real.exp_pos _).le)
      have h5 : Real.exp (-(7 * θ * g 0)) * (1 + Real.exp 1) =
          (Real.exp (-(5 * θ * g 0)) * (1 + Real.exp 1)) * Real.exp (-2 * θ * g 0) := by
        rw [mul_right_comm (Real.exp (-(5 * θ * g 0))), ← Real.exp_add]; congr 2; ring
      have h_exp_mono : Real.exp (-2 * θ * g 0) ≤ Real.exp (-2 * θ * potentialField g μ_θ x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h_bnd : |E_x| ≤ (1 / 4 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x) := by
        calc |E_x| ≤ (Real.exp (-(5 * θ * g 0)) * (1 + Real.exp 1)) *
                Real.exp (-2 * θ * g 0) := by linarith [hEx_b, h5]
          _ ≤ (1 / 4 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x) :=
              mul_le_mul htail_le h_exp_mono (Real.exp_pos _).le (by norm_num)
      linarith [(abs_le.mp h_bnd).1]
    have hlap_lo :
        (1 / 4 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x) ≤
        ∫ Z : Fin N → Space d,
          Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x)
          ∂gibbsMeasure g V_tilde N (β (N + 1)) := by
      have h_assoc : 2 * (N : ℝ) * β (N + 1) = 2 * θ := by dsimp only [θ]; ring
      have h1 : (∫ Z : Fin N → Space d,
          Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x)
          ∂gibbsMeasure g V_tilde N (β (N + 1))) =
          C_x * Real.exp (-2 * θ * potentialField g μ_θ x) + E_x := by
        simpa [h_assoc, μ_θ] using hlap_eq
      rw [h1]
      have h2 : (1 / 2 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x) ≤
          C_x * Real.exp (-2 * θ * potentialField g μ_θ x) :=
        mul_le_mul_of_nonneg_right hCx_ge (Real.exp_pos _).le
      linarith
    dsimp only [g_slice, ρ_θ]
    rw [thermalDensity_def]
    have hL_eq : thermalNormalization hg hV_tilde hθ = L_θ := rfl
    rw [hL_eq]
    have h_arg : -(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x + -2 * θ * potentialField g μ_θ x =
        -θ * (2 * potentialField g μ_θ x + V_tilde x) := by
      have h_t := htilt_mul x
      calc -(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x + -2 * θ * potentialField g μ_θ x
          = -(β (N + 1)) * (((N + 1 : ℕ) : ℝ) * V x) + -2 * θ * potentialField g μ_θ x := by ring
        _ = -(β (N + 1)) * ((N : ℝ) * V_tilde x) + -2 * θ * potentialField g μ_θ x := by
            rw [← h_t]
        _ = -θ * (2 * potentialField g μ_θ x + V_tilde x) := by dsimp only [θ]; ring
    calc (1 / 4 : ℝ) * L_θ * (L_θ⁻¹ * Real.exp (-θ * (2 * potentialField g μ_θ x + V_tilde x)))
        = Real.exp (-(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x) *
            ((1 / 4 : ℝ) * Real.exp (-2 * θ * potentialField g μ_θ x)) := by
          rw [mul_assoc (1 / 4 : ℝ), ← mul_assoc L_θ L_θ⁻¹, mul_inv_cancel₀ hL_pos.ne',
            one_mul, ← h_arg, Real.exp_add]
          ring
      _ ≤ Real.exp (-(β (N + 1)) * ((N + 1 : ℕ) : ℝ) * V x) *
            (∫ Z : Fin N → Space d,
              Real.exp (-2 * θ * potentialField g (empiricalMeasure Z) x)
              ∂gibbsMeasure g V_tilde N (β (N + 1))) :=
          mul_le_mul_of_nonneg_left hlap_lo (Real.exp_pos _).le
  have hslice_ge : (1 / 8 : ℝ) * L_θ ≤ ∫ x : Space d, g_slice x ∂volume := by
    calc (1 / 8 : ℝ) * L_θ = ((1 / 4 : ℝ) * L_θ) * (1 / 2 : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * L_θ) * (∫ x in U, ρ_θ x ∂volume) :=
          mul_le_mul_of_nonneg_left hmass_tilde_U (by positivity)
      _ = ∫ x in U, (1 / 4 : ℝ) * L_θ * ρ_θ x ∂volume := by
          rw [integral_const_mul]
      _ ≤ ∫ x in U, g_slice x ∂volume :=
          setIntegral_mono_on ((integrable_thermalDensity hg hV_tilde hθ).integrableOn.const_mul _)
            hg_slice_int.integrableOn hU_meas hpt_U
      _ ≤ ∫ x : Space d, g_slice x ∂volume :=
          setIntegral_le_integral hg_slice_int (ae_of_all _ fun _ ↦
            mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
  have hZN1_ge : partitionFunction g V_tilde N (β (N + 1)) * ((1 / 8 : ℝ) * L_θ) ≤
      partitionFunction g V (N + 1) (β (N + 1)) := by
    rw [hZN1_split]
    exact mul_le_mul_of_nonneg_left hslice_ge hZN_pos.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hZN1_pos]
  linarith


end FirstMarginalAsymptotics

end Papers.arxiv_2405_02625
