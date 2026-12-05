module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07913.FreeParticle2D
public import Papers.arxiv_2404_07913.HarmonicOscillatorQuantized
public import Papers.arxiv_2404_07913.HyperbolicShear2D
public import Papers.arxiv_2404_07913.HyperbolicSpiral2D

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit Counterexample Witnesses for Source Discrepancies

Formal counterexamples witnessing mathematical errata in Andrei Agrachev and Bettina Kazandjian,
*Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913`
(`L1.tex`), compiled under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Additional errata witnesses live alongside their respective sections in:
- `Papers/arxiv-2404.07913/Uniqueness.lean`: `exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two`
  (`L1.tex:233–236`).
- `Papers/arxiv-2404.07913/HyperbolicDiag2D.lean`: `not_isControllable_diagMat2_eq`
  (`L1.tex:683`) and `diagSwitchMinus10_ne_diagSwitch0Plus1` (`L1.tex:749`).
- `Papers/arxiv-2404.07913/HyperbolicShear2D.lean`: `exists_switchingFun_shearMat2_ne_paper`
  (`L1.tex:844`) and `exists_shearSwitch_paper_ne_true` (`L1.tex:860`).
- `Papers/arxiv-2404.07913/HyperbolicSpiral2D.lean`: `exists_spiralTrajectory_paper_ne_true`
  (`L1.tex:895`), `exists_spiralBoundary_paper_ne_true` (`L1.tex:896`), and
  `exists_two_crossing_spiralSwitching` (`L1.tex:904`).

## Main declarations

- `Papers.«arxiv-2404.07913».erratum_prop3_harmonic_oscillator_unit_exp`: `L1.tex:195`
  omits `B` in `|p⁰ e^{t₀ A}| ≠ 1`.
- `Papers.«arxiv-2404.07913».erratum_lemma1_one_one_norm`: `L1.tex:235` claims
  `|p⁰ e^{tA} B| = 1` for `p⁰ = (1, 1)` rather than `√2`.
- `Papers.«arxiv-2404.07913».erratum_prop5_abnormal_delta_pi` and
  `Papers.«arxiv-2404.07913».erratum_prop5_template_k_zero`: `L1.tex:575, 590`
  omit abnormal boundary controls (`δ = π`) and start template (2)'s `k ≥ 0` loop at `k = 0`.
- `Papers.«arxiv-2404.07913».erratum_thm5_neg_axis_no_finite_attaining` and
  `Papers.«arxiv-2404.07913».erratum_thm5_pos_axis_no_finite_attaining`: `L1.tex:493`
  includes `{(x¹, 0) : x¹ ≠ 0}` in the finite-time attainment locus.
- `Papers.«arxiv-2404.07913».erratum_thm6_switch_not_on_vertical_circles` and
  `Papers.«arxiv-2404.07913».erratum_thm6_off_wedge_switch_not_on_horizontal_circles`:
  `L1.tex:643` swaps `(m, 0)` to `(0, n)` and omits the wedge `‖x₀‖² ≤ 2 k |x₀¹|`.
- `Papers.«arxiv-2404.07913».erratum_appA_phase_failure`: `L1.tex:980` omits
  `‖x₀‖² ≤ 2 k |x₀¹|` for an initial zero-control arc.
- `Papers.«arxiv-2404.07913».shearSwitchMinus10_ne_shearSwitch0Plus1`: `L1.tex:858`
  mislabeled `𝒞_{-1,0}` as `-1 → +1`.
- `Papers.«arxiv-2404.07913».erratum_spiral_neg_beta_boundary`: `L1.tex:896`
  writes `[-π/β, 0]` and `z_lim` without `|β|`, making `[-π/β, 0] = ∅` and flipping `z_lim`
  when `β < 0`.

## Source correspondence

Counterexample witnesses referenced by `README.md#formalization-notes` for
`L1.tex`.
-/

public section

open Filter MeasureTheory NormedSpace Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_07913

/-! ### Proposition 3 and Lemma 1 Witnesses (`L1.tex:195, 235`) -/

section PropositionThreeAndLemmaOne

/-- Erratum witness for Proposition 3 (`L1.tex:195`): `L1.tex:195` writes `|p⁰ e^{t₀ A}| ≠ 1`
(omitting `B`). For the harmonic oscillator `(oscillatorA, oscillatorB)`, the pair is controllable
and satisfies `HasNonUnitAdjoint oscillatorA oscillatorB` (so optimal controls are unique), yet
`p₀ = (1, 0) ≠ 0` satisfies `‖exp(t A) p₀‖ = 1` and `‖adjointTrajectory oscillatorA p₀ t‖ = 1`
for all `t : ℝ`. -/
theorem erratum_prop3_harmonic_oscillator_unit_exp :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Matrix.IsControllable oscillatorA oscillatorB ∧
      HasNonUnitAdjoint oscillatorA oscillatorB ∧
      p₀ ≠ 0 ∧
      ∀ t : ℝ, ‖matCLM (NormedSpace.exp (t • oscillatorA)) p₀‖ = 1 ∧
        ‖adjointTrajectory oscillatorA p₀ t‖ = 1 := by
  intro p₀
  have hB_eq : oscillatorB = colVec2 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colVec2_apply]
  have hctrl : Matrix.IsControllable oscillatorA oscillatorB := by
    rw [hB_eq, isControllable_fin_two_col_iff]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnonunit : HasNonUnitAdjoint oscillatorA oscillatorB := by
    rw [hasNonUnitAdjoint_iff_det_ne_zero_fin_one hctrl, Matrix.det_fin_two]
    simp
  have hp₀_ne : p₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [p₀] at h0
  have hnorm (s : ℝ) : ‖matCLM (NormedSpace.exp (s • oscillatorA)) p₀‖ = 1 := by
    obtain ⟨hc0, hc1⟩ := oscillator_exp_smul_apply s p₀
    have hsq : ‖matCLM (NormedSpace.exp (s • oscillatorA)) p₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, hc1]
      simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        Real.norm_eq_abs, sq_abs]
      linear_combination Real.sin_sq_add_cos_sq s
    nlinarith [norm_nonneg (matCLM (NormedSpace.exp (s • oscillatorA)) p₀)]
  have hT : oscillatorAᵀ = -oscillatorA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hctrl, hnonunit, hp₀_ne, fun t ↦ ⟨hnorm t, ?_⟩⟩
  rw [adjointTrajectory_def, hT, smul_neg, neg_smul, neg_neg]
  exact hnorm t

/-- Erratum witness for Lemma 1's counterexample (`L1.tex:235`): for `A = i` (`spiralMat2 0 (-1)`),
`B = 1`, and `p₀ = (1, 1) ∈ ℝ²`, `L1.tex:235` claims `|p⁰ e^{tA} B| = |e^{ti}| = 1`, whereas
`‖Bᵀ e^{-t Aᵀ} p₀‖ = √2 ≠ 1` for all `t : ℝ`. (The counterexample itself holds using a unit vector
such as `p₀ = (1, 0)` in `exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two`.) -/
theorem erratum_lemma1_one_one_norm :
    let A : Matrix (Fin 2) (Fin 2) ℝ := spiralMat2 0 (-1)
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∀ t : ℝ,
      ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ = Real.sqrt 2 ∧
        ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ≠ 1 := by
  intro A B p₀ t
  have hAT : (-t) • Aᵀ = (-t) • spiralMat2 0 1 := by
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hnorm_sq : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ ^ 2 = 2 := by
    rw [Matrix.transpose_one, matCLM_one, ContinuousLinearMap.id_apply, adjointTrajectory_def,
      hAT, exp_smul_spiralMat2, matCLM_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [p₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero, one_mul, mul_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination 2 * Real.sin_sq_add_cos_sq (-t)
  have heq : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  refine ⟨heq, fun h1 ↦ ?_⟩
  have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := congrArg (· ^ 2) (heq.symm.trans h1)
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end PropositionThreeAndLemmaOne

/-! ### Theorem 5 Witnesses (`L1.tex:493`) -/

section TheoremFive

private theorem freeParticle_neg_axis_mem_attainable :
    ∃ T₀ > 0, WithLp.toLp 2 ![-1, 0] ∈ attainableSet freeParticleA freeParticleB T₀ := by
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5 / 2, 1]
  let y₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1]
  obtain ⟨T₁, hT₁, hy₁, _⟩ := (freeParticle_finite_attaining_iff y₁).mpr (Or.inr (Or.inl
    ⟨by norm_num [y₁], by norm_num [y₁]⟩))
  obtain ⟨T₂, hT₂, hy₂, _⟩ := (freeParticle_finite_attaining_iff y₂).mpr (Or.inr (Or.inr
    ⟨by norm_num [y₂], by norm_num [y₂]⟩))
  let T₀ : ℝ := max T₁ T₂
  have hT₀ : 0 < T₀ := lt_max_of_lt_left hT₁
  have hy₁_mem : y₁ ∈ attainableSet freeParticleA freeParticleB T₀ :=
    attainableSet_mono freeParticleA freeParticleB hT₁.le (le_max_left T₁ T₂) hy₁
  have hy₂_mem : y₂ ∈ attainableSet freeParticleA freeParticleB T₀ :=
    attainableSet_mono freeParticleA freeParticleB hT₂.le (le_max_right T₁ T₂) hy₂
  have hmid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = WithLp.toLp 2 ![-1, 0] := by
    ext i; fin_cases i <;> simp [y₁, y₂]; norm_num
  refine ⟨T₀, hT₀, ?_⟩
  rw [← hmid]
  exact convex_attainableSet freeParticleA freeParticleB hT₀.le hy₁_mem hy₂_mem
    (by norm_num) (by norm_num) (by norm_num)

/-- Erratum witness for Theorem 5 (`L1.tex:493`, negative horizontal axis): `x₀ = (-1, 0)`
satisfies the stated finite-time attainment condition `x₀¹ ≤ -(x₀²)² / 2 ∧ x₀² ≥ 0` and is
attainable in some finite time `T₀ > 0`, yet `|x₀²| < μ_T(x₀)` for every `T > 0` with
`x₀ ∈ 𝒜_T` (`L1.tex:553` notes `(x₀¹, 0)` with `x₀¹ ≠ 0` cannot reach `0` under `u ≡ 0`). -/
theorem erratum_thm5_neg_axis_no_finite_attaining :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    (x₀.ofLp 0 ≤ -(x₀.ofLp 1) ^ 2 / 2 ∧ 0 ≤ x₀.ofLp 1) ∧
      (∃ T₀ > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T₀) ∧
      ∀ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T →
        |x₀.ofLp 1| < optCostFinite freeParticleA freeParticleB T x₀ := by
  intro x₀
  refine ⟨⟨by norm_num [x₀], by norm_num [x₀]⟩, freeParticle_neg_axis_mem_attainable,
    fun T hT hxT ↦ freeParticle_optCostFinite_gt_of_not_attaining ?_ hT hxT⟩
  rintro (h0 | ⟨_, hpos⟩ | ⟨_, hneg⟩)
  · have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0
    norm_num [x₀] at h00
  · norm_num [x₀] at hpos
  · norm_num [x₀] at hneg

/-- Erratum witness for Theorem 5 (`L1.tex:493`, positive horizontal axis): `x₀ = (1, 0)`
satisfies the stated finite-time attainment condition `x₀¹ ≥ (x₀²)² / 2 ∧ x₀² ≤ 0` and is
attainable in some finite time `T₀ > 0`, yet `|x₀²| < μ_T(x₀)` for every `T > 0` with
`x₀ ∈ 𝒜_T`. -/
theorem erratum_thm5_pos_axis_no_finite_attaining :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ((x₀.ofLp 1) ^ 2 / 2 ≤ x₀.ofLp 0 ∧ x₀.ofLp 1 ≤ 0) ∧
      (∃ T₀ > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T₀) ∧
      ∀ T > 0, x₀ ∈ attainableSet freeParticleA freeParticleB T →
        |x₀.ofLp 1| < optCostFinite freeParticleA freeParticleB T x₀ := by
  intro x₀
  obtain ⟨T₀, hT₀, hmem⟩ := freeParticle_neg_axis_mem_attainable
  have hneg_eq : -WithLp.toLp 2 ![-1, 0] = x₀ := by
    ext i; fin_cases i <;> simp [x₀]
  have hmem_pos : x₀ ∈ attainableSet freeParticleA freeParticleB T₀ := by
    rw [← hneg_eq]; exact neg_mem_attainableSet hmem
  refine ⟨⟨by norm_num [x₀], by norm_num [x₀]⟩, ⟨T₀, hT₀, hmem_pos⟩,
    fun T hT hxT ↦ freeParticle_optCostFinite_gt_of_not_attaining ?_ hT hxT⟩
  rintro (h0 | ⟨_, hpos⟩ | ⟨_, hneg⟩)
  · have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0
    norm_num [x₀] at h00
  · norm_num [x₀] at hpos
  · norm_num [x₀] at hneg

end TheoremFive

/-! ### Theorem 6 and Appendix A Witnesses (`L1.tex:643, 980`) -/

section TheoremSixAndAppendixA

private theorem sqrt3_sub_one_not_on_circle (m : ℤ) :
    ((Real.sqrt 3 - 1) / 2 - (m : ℝ)) ^ 2 + ((Real.sqrt 3 - 1) / 2) ^ 2 ≠ (m : ℝ) ^ 2 := by
  intro h
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : (2 + (m : ℝ)) = ((m : ℝ) + 1) * Real.sqrt 3 := by
    linear_combination h - (1 / 2 : ℝ) * hsq3
  have hsq : (2 + (m : ℝ)) ^ 2 = (((m : ℝ) + 1) * Real.sqrt 3) ^ 2 := congrArg (· ^ 2) hlin
  have hint_real : 2 * ((m : ℝ) * ((m : ℝ) + 1)) = 1 := by
    linear_combination -hsq - ((m : ℝ) + 1) ^ 2 * hsq3
  have hint : 2 * (m * (m + 1)) = 1 := by exact_mod_cast hint_real
  let k : ℤ := m * (m + 1)
  have hk : 2 * k = 1 := hint
  omega

/-- Erratum witness for Theorem 6 (`L1.tex:643`): `L1.tex:643` states that switches lie on
circles centered at `(0, n)` for `n ∈ ℤ` (`n ≤ k`), reversing the center coordinates `(m, 0)` from
Appendix A (`L1.tex:975`). For `x₀ = (1, 0)` and `k = 2` (satisfying `1 ≤ k`, `‖x₀‖ ≤ k`, and
`‖x₀‖² ≤ 2 k |x₀¹|`), the first switch at `t₀ = oscillatorQuantizedPhase x₀ 2` yields a state `y`
violating `(y¹)² + (y² - n)² = n²` for every `n : ℤ`. -/
theorem erratum_thm6_switch_not_on_vertical_circles :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u₂ := oscillatorQuantizedControl x₀ 2
    let t₀ := oscillatorQuantizedPhase x₀ 2
    let y := stateTrajectory oscillatorA oscillatorB x₀ u₂ t₀
    1 ≤ (2 : ℕ) ∧ ‖x₀‖ ≤ (2 : ℝ) ∧ ‖x₀‖ ^ 2 ≤ 2 * (2 : ℝ) * |x₀.ofLp 0| ∧
      0 < t₀ ∧ t₀ < oscillatorQuantizedHorizon x₀ 2 ∧
      ∀ n : ℤ, (y.ofLp 0) ^ 2 + (y.ofLp 1 - (n : ℝ)) ^ 2 ≠ (n : ℝ) ^ 2 := by
  intro x₀ u₂ t₀ y
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
  have hx₀_norm : ‖x₀‖ = 1 := by nlinarith [norm_nonneg x₀]
  have hx₀_le2 : ‖x₀‖ ≤ (2 : ℝ) := by linarith
  have hwedge : ‖x₀‖ ^ 2 ≤ 2 * (2 : ℝ) * |x₀.ofLp 0| := by norm_num [x₀, hx₀_sq]
  obtain ⟨_, _, _, _, _, _, _, _, ht₀_wedge⟩ :=
    oscillator_quantized_params (k := 2) (by omega) hx₀_le2
  obtain ⟨_, hu_adm, _, _⟩ := oscillator_quantized_steer_and_cost (k := 2) (by omega) hx₀_le2
  have ht₀_bounds := ht₀_wedge hwedge
  let δ := oscillatorQuantizedDelta x₀ 2
  have hδ_eq : δ = Real.arccos (7 / 8) := by
    dsimp only [δ]; rw [oscillatorQuantizedDelta_def, hx₀_sq]; norm_num
  have hcos_δ : Real.cos δ = 7 / 8 := by
    rw [hδ_eq, Real.cos_arccos (by norm_num) (by norm_num)]
  have ht₀_eq : t₀ = Real.pi / 2 - δ / 2 := by
    dsimp only [t₀, δ]; rw [oscillatorQuantizedPhase_def]
    have hx0 : 0 ≤ x₀.ofLp 0 := by norm_num [x₀]
    have hx1 : -x₀.ofLp 1 / ‖x₀‖ = 0 := by simp [x₀]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), hx1, Real.arccos_zero]
  have ht₀_pos : 0 < t₀ := by
    have : δ ≤ Real.pi / 3 := by
      dsimp only [δ]; exact (oscillator_quantized_params (k := 2) (by omega) hx₀_le2).2.1
    rw [ht₀_eq]; linarith [Real.pi_pos]
  have hT₂_eq : oscillatorQuantizedHorizon x₀ 2 = t₀ + ((2 : ℝ) - 1) * Real.pi + δ := by
    rw [oscillatorQuantizedHorizon_def, ite_eq_left_of_eq_true _ _ (eq_true ht₀_bounds)]
    simp only [Nat.cast_ofNat]; rfl
  have ht₀_lt_T₂ : t₀ < oscillatorQuantizedHorizon x₀ 2 := by
    have hδ0 : 0 ≤ δ := (oscillator_quantized_params (k := 2) (by omega) hx₀_le2).1
    rw [hT₂_eq]; linarith [Real.pi_pos]
  have hu₂_zero : ∀ τ ∈ Ioo (0 : ℝ) t₀, (u₂ τ).ofLp 0 = 0 := by
    intro τ hτ
    rw [oscillatorQuantizedControl_apply0, uPer_def]
    have hfl : ⌊(τ - t₀) / Real.pi⌋ = -1 := by
      rw [Int.floor_eq_iff]
      refine ⟨(le_div_iff₀ Real.pi_pos).mpr ?_, (div_lt_iff₀ Real.pi_pos).mpr ?_⟩
      · push_cast; linarith [hτ.1, ht₀_bounds.2]
      · push_cast; linarith [hτ.2]
    rw [hfl]
    have hnot : ¬ (τ - t₀ - ((-1 : ℤ) : ℝ) * Real.pi < δ) := by
      push_cast; linarith [hτ.1, ht₀_bounds.2]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hy_coord := oscillator_stateTrajectory_coord (by linarith [Real.pi_pos]) x₀ hu_adm
    ht₀_pos.le ht₀_lt_T₂.le
  have hint_sin : (∫ τ in (0 : ℝ)..t₀, Real.sin τ * (u₂ τ).ofLp 0) = 0 := by
    have heq : (∫ τ in (0 : ℝ)..t₀, Real.sin τ * (u₂ τ).ofLp 0) =
        ∫ _ in (0 : ℝ)..t₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ t₀ := ae_iff.mpr (by simp)
      filter_upwards [hne] with τ hτt₀ hτI
      rw [Set.uIoc_of_le ht₀_pos.le] at hτI
      rw [hu₂_zero τ ⟨hτI.1, lt_of_le_of_ne hτI.2 hτt₀⟩, mul_zero]
    rw [heq, intervalIntegral.integral_zero]
  have hint_cos : (∫ τ in (0 : ℝ)..t₀, Real.cos τ * (u₂ τ).ofLp 0) = 0 := by
    have heq : (∫ τ in (0 : ℝ)..t₀, Real.cos τ * (u₂ τ).ofLp 0) =
        ∫ _ in (0 : ℝ)..t₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ t₀ := ae_iff.mpr (by simp)
      filter_upwards [hne] with τ hτt₀ hτI
      rw [Set.uIoc_of_le ht₀_pos.le] at hτI
      rw [hu₂_zero τ ⟨hτI.1, lt_of_le_of_ne hτI.2 hτt₀⟩, mul_zero]
    rw [heq, intervalIntegral.integral_zero]
  have hy0 : y.ofLp 0 = Real.cos t₀ := by
    dsimp only [y]; rw [hy_coord.1, hint_sin, hint_cos]; norm_num [x₀]
  have hy1 : y.ofLp 1 = -Real.sin t₀ := by
    dsimp only [y]; rw [hy_coord.2, hint_sin, hint_cos]; norm_num [x₀]
  have hy_norm : (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2 = 1 := by
    rw [hy0, hy1, neg_sq, add_comm]; exact Real.sin_sq_add_cos_sq t₀
  have hy1_eq : y.ofLp 1 = -Real.cos (δ / 2) := by
    rw [hy1, ht₀_eq, Real.sin_pi_div_two_sub]
  have hcos_half_sq : Real.cos (δ / 2) ^ 2 = 15 / 16 := by
    have h2 := Real.cos_two_mul (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring, hcos_δ] at h2
    linarith [Real.sin_sq_add_cos_sq (δ / 2)]
  refine ⟨by omega, hx₀_le2, hwedge, ht₀_pos, ht₀_lt_T₂, fun n hn ↦ ?_⟩
  have h1 : 2 * (n : ℝ) * Real.cos (δ / 2) = -1 := by
    linear_combination hn - hy_norm + 2 * (n : ℝ) * hy1_eq
  have h2 : (2 * (n : ℝ) * Real.cos (δ / 2)) ^ 2 = 1 := by rw [h1]; norm_num
  have hint_real : 15 * (n : ℝ) ^ 2 = 4 := by
    linear_combination 4 * h2 - 16 * (n : ℝ) ^ 2 * hcos_half_sq
  have hint : 15 * n ^ 2 = 4 := by exact_mod_cast hint_real
  by_cases hn0 : n = 0
  · subst hn0; norm_num at hint
  · have hn_ge : 1 ≤ n ^ 2 := by
      rcases lt_or_gt_of_ne hn0 with hlt | hgt <;> nlinarith
    omega

/-- Erratum witness for Theorem 6 (`L1.tex:643`): for `x₀ = (0, 1)` and `k = 1` (which satisfy
`1 ≤ k` and `‖x₀‖ ≤ k`, but lie outside the wedge `‖x₀‖² ≤ 2 k |x₀¹|`), the optimal horizon is
`T₁ = π`, `u₁ = oscillatorQuantizedControl x₀ 1` switches from `-1` to `0` at `t = π / 6`, and
`x(π / 6) = ((√3 - 1)/2, (√3 - 1)/2)` lies on neither any horizontal circle
`(x¹ - m)² + (x²)² = m²` nor any vertical circle `(x¹)² + (x² - n)² = n²` (`m, n : ℤ`). -/
theorem erratum_thm6_off_wedge_switch_not_on_horizontal_circles :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let u₁ := oscillatorQuantizedControl x₀ 1
    let y := stateTrajectory oscillatorA oscillatorB x₀ u₁ (Real.pi / 6)
    1 ≤ (1 : ℕ) ∧ ‖x₀‖ ≤ (1 : ℝ) ∧ ¬ (‖x₀‖ ^ 2 ≤ 2 * (1 : ℝ) * |x₀.ofLp 0|) ∧
      oscillatorQuantizedHorizon x₀ 1 = Real.pi ∧
      optCostFinite oscillatorA oscillatorB Real.pi x₀ = costFinite Real.pi u₁ ∧
      (∀ t ∈ Ico (0 : ℝ) (Real.pi / 6), (u₁ t).ofLp 0 = -1) ∧
      (∀ t ∈ Ico (Real.pi / 6) (5 * Real.pi / 6), (u₁ t).ofLp 0 = 0) ∧
      (y.ofLp 0 = (Real.sqrt 3 - 1) / 2 ∧ y.ofLp 1 = (Real.sqrt 3 - 1) / 2) ∧
      (∀ m : ℤ, (y.ofLp 0 - (m : ℝ)) ^ 2 + (y.ofLp 1) ^ 2 ≠ (m : ℝ) ^ 2) ∧
      (∀ n : ℤ, (y.ofLp 0) ^ 2 + (y.ofLp 1 - (n : ℝ)) ^ 2 ≠ (n : ℝ) ^ 2) := by
  intro x₀ u₁ y
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
  have hx₀_norm : ‖x₀‖ = 1 := by nlinarith [norm_nonneg x₀]
  have hx₀_le1 : ‖x₀‖ ≤ ((1 : ℕ) : ℝ) := by simp [hx₀_norm]
  have hnot_wedge : ¬ (‖x₀‖ ^ 2 ≤ 2 * (1 : ℝ) * |x₀.ofLp 0|) := by norm_num [x₀, hx₀_sq]
  have hδ_eq : oscillatorQuantizedDelta x₀ 1 = Real.pi / 3 := by
    rw [oscillatorQuantizedDelta_def, hx₀_sq]
    norm_num
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have hε_eq : oscillatorQuantizedSign x₀ = 1 := by
    rw [oscillatorQuantizedSign_def]; norm_num [x₀]
  have ht₀_eq : oscillatorQuantizedPhase x₀ 1 = 5 * Real.pi / 6 := by
    rw [oscillatorQuantizedPhase_def, hδ_eq]
    have hx0 : 0 ≤ x₀.ofLp 0 := by norm_num [x₀]
    have hx1 : -x₀.ofLp 1 / ‖x₀‖ = -1 := by simp [x₀, hx₀_norm]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), hx1, Real.arccos_neg_one]; ring
  have hT₁_eq : oscillatorQuantizedHorizon x₀ 1 = Real.pi := by
    rw [oscillatorQuantizedHorizon_def, hδ_eq, ht₀_eq]
    have hnot : ¬ (0 ≤ 5 * Real.pi / 6 ∧ 5 * Real.pi / 6 ≤ Real.pi - Real.pi / 3) := by
      intro h; linarith [Real.pi_pos, h.2]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), Nat.cast_one, one_mul]
  obtain ⟨_, hu_adm, _, hopt_eq, _, _⟩ := oscillator_quantized_optimal x₀ (k := 1) le_rfl hx₀_le1
  rw [hT₁_eq] at hu_adm hopt_eq
  have hfloor (t : ℝ) (ht0 : 0 ≤ t) (ht_hi : t < 5 * Real.pi / 6) :
      ⌊(t - oscillatorQuantizedPhase x₀ 1) / Real.pi⌋ = -1 := by
    rw [ht₀_eq, Int.floor_eq_iff]
    refine ⟨(le_div_iff₀ Real.pi_pos).mpr ?_, (div_lt_iff₀ Real.pi_pos).mpr ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hu_neg : ∀ t ∈ Ico (0 : ℝ) (Real.pi / 6), (u₁ t).ofLp 0 = -1 := by
    intro t ht
    rw [oscillatorQuantizedControl_apply0, uPer_def,
      hfloor t ht.1 (by linarith [ht.2, Real.pi_pos]), ht₀_eq, hδ_eq, hε_eq]
    have hlt : t - 5 * Real.pi / 6 - ((-1 : ℤ) : ℝ) * Real.pi < Real.pi / 3 := by
      push_cast; linarith [ht.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; norm_num
  have hu_zero : ∀ t ∈ Ico (Real.pi / 6) (5 * Real.pi / 6), (u₁ t).ofLp 0 = 0 := by
    intro t ht
    rw [oscillatorQuantizedControl_apply0, uPer_def,
      hfloor t (by linarith [ht.1, Real.pi_pos]) ht.2, ht₀_eq, hδ_eq]
    have hnot : ¬ (t - 5 * Real.pi / 6 - ((-1 : ℤ) : ℝ) * Real.pi < Real.pi / 3) := by
      push_cast; linarith [ht.1]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hpi6_nonneg : 0 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hpi6_le_pi : Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_sin : (∫ τ in (0 : ℝ)..(Real.pi / 6), Real.sin τ * (u₁ τ).ofLp 0) =
      Real.sqrt 3 / 2 - 1 := by
    have heq : (∫ τ in (0 : ℝ)..(Real.pi / 6), Real.sin τ * (u₁ τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..(Real.pi / 6), (-Real.sin τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ Real.pi / 6 := ae_iff.mpr (by simp)
      filter_upwards [hne] with τ hτne hτI
      rw [Set.uIoc_of_le hpi6_nonneg] at hτI
      rw [hu_neg τ ⟨hτI.1.le, lt_of_le_of_ne hτI.2 hτne⟩]; ring
    rw [heq, intervalIntegral.integral_neg, integral_sin, Real.cos_zero, Real.cos_pi_div_six]
    ring
  have hint_cos : (∫ τ in (0 : ℝ)..(Real.pi / 6), Real.cos τ * (u₁ τ).ofLp 0) = -1 / 2 := by
    have heq : (∫ τ in (0 : ℝ)..(Real.pi / 6), Real.cos τ * (u₁ τ).ofLp 0) =
        ∫ τ in (0 : ℝ)..(Real.pi / 6), (-Real.cos τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ Real.pi / 6 := ae_iff.mpr (by simp)
      filter_upwards [hne] with τ hτne hτI
      rw [Set.uIoc_of_le hpi6_nonneg] at hτI
      rw [hu_neg τ ⟨hτI.1.le, lt_of_le_of_ne hτI.2 hτne⟩]; ring
    rw [heq, intervalIntegral.integral_neg, integral_cos, Real.sin_zero, Real.sin_pi_div_six]
    ring
  have hy_coord := oscillator_stateTrajectory_coord Real.pi_pos.le x₀ hu_adm hpi6_nonneg hpi6_le_pi
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hy0 : y.ofLp 0 = (Real.sqrt 3 - 1) / 2 := by
    dsimp only [y]
    rw [hy_coord.1, hint_sin, hint_cos, Real.cos_pi_div_six, Real.sin_pi_div_six]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(1 / 4 : ℝ) * hsq3
  have hy1 : y.ofLp 1 = (Real.sqrt 3 - 1) / 2 := by
    dsimp only [y]
    rw [hy_coord.2, hint_sin, hint_cos, Real.cos_pi_div_six, Real.sin_pi_div_six]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨le_rfl, hx₀_norm.le, hnot_wedge, hT₁_eq, hopt_eq, hu_neg, hu_zero, ⟨hy0, hy1⟩,
    fun m ↦ ?_, fun n ↦ ?_⟩
  · rw [hy0, hy1]; exact sqrt3_sub_one_not_on_circle m
  · rw [hy0, hy1, add_comm]; exact sqrt3_sub_one_not_on_circle n

private theorem erratum_appA_phase_failure_lower :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, -3 / 4]
    0 < x₀.ofLp 0 ∧ ‖x₀‖ < (1 : ℝ) ∧
      ¬ (0 ≤ oscillatorQuantizedPhase x₀ 1 ∧
          oscillatorQuantizedPhase x₀ 1 ≤ Real.pi - oscillatorQuantizedDelta x₀ 1) ∧
      (oscillatorQuantizedControl x₀ 1 0).ofLp 0 ≠ 0 := by
  intro x₀
  have hx0_sq : ‖x₀‖ ^ 2 = 5 / 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
  have hx0_lt : ‖x₀‖ < 1 := by nlinarith only [hx0_sq, norm_nonneg x₀]
  have hx0_le1 : ‖x₀‖ ≤ ((1 : ℕ) : ℝ) := by simpa using hx0_lt.le
  have hx0_pos : 0 < ‖x₀‖ := by
    by_contra h; have h0 : ‖x₀‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg x₀)
    rw [h0] at hx0_sq; norm_num at hx0_sq
  have hδ_val : oscillatorQuantizedDelta x₀ 1 = Real.arccos (11 / 16) := by
    rw [oscillatorQuantizedDelta_def, hx0_sq]; norm_num
  have hδ_pos : 0 < oscillatorQuantizedDelta x₀ 1 := by
    rw [hδ_val]; exact Real.arccos_pos.mpr (by norm_num)
  have hδ_cos : Real.cos (oscillatorQuantizedDelta x₀ 1) = 11 / 16 := by
    rw [hδ_val]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_half_sq : Real.cos (oscillatorQuantizedDelta x₀ 1 / 2) ^ 2 = 27 / 32 := by
    have h2 := Real.cos_two_mul (oscillatorQuantizedDelta x₀ 1 / 2)
    rw [show 2 * (oscillatorQuantizedDelta x₀ 1 / 2) = oscillatorQuantizedDelta x₀ 1 by ring,
      hδ_cos] at h2
    linarith [Real.sin_sq_add_cos_sq (oscillatorQuantizedDelta x₀ 1 / 2)]
  obtain ⟨_, hδ_pi3, _, _, ht0_lo, _, _, _, _⟩ :=
    oscillator_quantized_params (k := 1) le_rfl hx0_le1
  have ht0_neg : oscillatorQuantizedPhase x₀ 1 < 0 := by
    let θ := Real.arccos (-x₀.ofLp 1 / ‖x₀‖)
    have hcos_θ : Real.cos θ = (3 / 4) / ‖x₀‖ := by
      have harg : -x₀.ofLp 1 / ‖x₀‖ = (3 / 4) / ‖x₀‖ := by norm_num [x₀]
      have hle1 : (3 / 4 : ℝ) / ‖x₀‖ ≤ 1 := by
        rw [div_le_one hx0_pos]; nlinarith only [hx0_sq, norm_nonneg x₀]
      have hge_m1 : (-1 : ℝ) ≤ (3 / 4) / ‖x₀‖ := by
        linarith only [show (0 : ℝ) ≤ (3 / 4) / ‖x₀‖ by positivity]
      dsimp only [θ]; rw [harg, Real.cos_arccos hge_m1 hle1]
    have hcos_θ_sq : Real.cos θ ^ 2 = 9 / 10 := by
      rw [hcos_θ, div_pow, hx0_sq]; norm_num
    have hcos_θ_pos : 0 < Real.cos θ := by rw [hcos_θ]; positivity
    have hcos_half_pos : 0 < Real.cos (oscillatorQuantizedDelta x₀ 1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hcos_lt : Real.cos (oscillatorQuantizedDelta x₀ 1 / 2) < Real.cos θ := by
      have hsum_pos : 0 < Real.cos θ + Real.cos (oscillatorQuantizedDelta x₀ 1 / 2) := by linarith
      have hmul : 0 < (Real.cos θ - Real.cos (oscillatorQuantizedDelta x₀ 1 / 2)) *
          (Real.cos θ + Real.cos (oscillatorQuantizedDelta x₀ 1 / 2)) := by
        nlinarith only [hcos_half_sq, hcos_θ_sq]
      nlinarith only [hsum_pos, hmul]
    have hθ_lt : θ < oscillatorQuantizedDelta x₀ 1 / 2 := by
      by_contra hge; push Not at hge
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _) hge
      linarith
    have hx0_nn : 0 ≤ x₀.ofLp 0 := by norm_num [x₀]
    rw [oscillatorQuantizedPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd hx0_nn h]
    exact sub_neg.mpr hθ_lt
  have hu0_ne : (oscillatorQuantizedControl x₀ 1 0).ofLp 0 ≠ 0 := by
    rw [oscillatorQuantizedControl_apply0, uPer_def, zero_sub]
    have hfl : ⌊-oscillatorQuantizedPhase x₀ 1 / Real.pi⌋ = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨(le_div_iff₀ Real.pi_pos).mpr ?_, (div_lt_iff₀ Real.pi_pos).mpr ?_⟩
      · push_cast; linarith
      · push_cast; linarith [Real.pi_pos]
    rw [hfl]
    have hlt : -oscillatorQuantizedPhase x₀ 1 - ((0 : ℤ) : ℝ) * Real.pi <
        oscillatorQuantizedDelta x₀ 1 := by
      push_cast; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, oscillatorQuantizedSign_def]
    norm_num [x₀]
  exact ⟨by norm_num [x₀], hx0_lt, fun h ↦ absurd h.1 ht0_neg.not_ge, hu0_ne⟩

private theorem erratum_appA_phase_failure_upper :
    let x₀' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]
    0 < x₀'.ofLp 0 ∧ ‖x₀'‖ < (1 : ℝ) ∧
      ¬ (0 ≤ oscillatorQuantizedPhase x₀' 1 ∧
          oscillatorQuantizedPhase x₀' 1 ≤ Real.pi - oscillatorQuantizedDelta x₀' 1) ∧
      (oscillatorQuantizedControl x₀' 1 0).ofLp 0 ≠ 0 := by
  intro x₀'
  have hx0'_sq : ‖x₀'‖ ^ 2 = 5 / 8 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀']
  have hx0'_lt : ‖x₀'‖ < 1 := by nlinarith only [hx0'_sq, norm_nonneg x₀']
  have hx0'_le1 : ‖x₀'‖ ≤ ((1 : ℕ) : ℝ) := by simpa using hx0'_lt.le
  have hx0'_pos : 0 < ‖x₀'‖ := by
    by_contra h; have h0 : ‖x₀'‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg x₀')
    rw [h0] at hx0'_sq; norm_num at hx0'_sq
  have hδ'_val : oscillatorQuantizedDelta x₀' 1 = Real.arccos (11 / 16) := by
    rw [oscillatorQuantizedDelta_def, hx0'_sq]; norm_num
  have hδ'_pos : 0 < oscillatorQuantizedDelta x₀' 1 := by
    rw [hδ'_val]; exact Real.arccos_pos.mpr (by norm_num)
  have hδ'_cos : Real.cos (oscillatorQuantizedDelta x₀' 1) = 11 / 16 := by
    rw [hδ'_val]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_half'_sq : Real.cos (oscillatorQuantizedDelta x₀' 1 / 2) ^ 2 = 27 / 32 := by
    have h2 := Real.cos_two_mul (oscillatorQuantizedDelta x₀' 1 / 2)
    rw [show 2 * (oscillatorQuantizedDelta x₀' 1 / 2) = oscillatorQuantizedDelta x₀' 1 by ring,
      hδ'_cos] at h2
    linarith [Real.sin_sq_add_cos_sq (oscillatorQuantizedDelta x₀' 1 / 2)]
  obtain ⟨_, hδ'_pi3, _, _, _, ht0'_hi, _, _, _⟩ :=
    oscillator_quantized_params (k := 1) le_rfl hx0'_le1
  have ht0'_gt : Real.pi - oscillatorQuantizedDelta x₀' 1 < oscillatorQuantizedPhase x₀' 1 := by
    let θ' := Real.arccos (-x₀'.ofLp 1 / ‖x₀'‖)
    have hcos_θ' : Real.cos θ' = -(3 / 4) / ‖x₀'‖ := by
      have harg : -x₀'.ofLp 1 / ‖x₀'‖ = -(3 / 4) / ‖x₀'‖ := by norm_num [x₀']
      have hge_m1 : -1 ≤ -(3 / 4 : ℝ) / ‖x₀'‖ := by
        rw [le_div_iff₀ hx0'_pos]; nlinarith only [hx0'_sq, norm_nonneg x₀']
      have hle1 : -(3 / 4 : ℝ) / ‖x₀'‖ ≤ 1 :=
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hx0'_pos.le).trans zero_le_one
      dsimp only [θ']; rw [harg, Real.cos_arccos hge_m1 hle1]
    have hcos_θ'_sq : Real.cos θ' ^ 2 = 9 / 10 := by
      rw [hcos_θ', div_pow, hx0'_sq]; norm_num
    have hcos_θ'_neg : Real.cos θ' < 0 := by
      rw [hcos_θ']; exact div_neg_of_neg_of_pos (by norm_num) hx0'_pos
    have hcos_half'_pos : 0 < Real.cos (oscillatorQuantizedDelta x₀' 1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hcos_pi_sub :
        Real.cos (Real.pi - oscillatorQuantizedDelta x₀' 1 / 2) =
          -Real.cos (oscillatorQuantizedDelta x₀' 1 / 2) := Real.cos_pi_sub _
    have hcos_lt : Real.cos θ' < Real.cos (Real.pi - oscillatorQuantizedDelta x₀' 1 / 2) := by
      rw [hcos_pi_sub]
      have hsum_neg : Real.cos θ' + (-Real.cos (oscillatorQuantizedDelta x₀' 1 / 2)) < 0 := by
        linarith
      have hmul : 0 < (Real.cos θ' - (-Real.cos (oscillatorQuantizedDelta x₀' 1 / 2))) *
          (Real.cos θ' + (-Real.cos (oscillatorQuantizedDelta x₀' 1 / 2))) := by
        nlinarith only [hcos_half'_sq, hcos_θ'_sq]
      nlinarith only [hsum_neg, hmul]
    have hθ'_gt : Real.pi - oscillatorQuantizedDelta x₀' 1 / 2 < θ' := by
      by_contra hle; push Not at hle
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) hle
      linarith
    have hx0'_nn : 0 ≤ x₀'.ofLp 0 := by norm_num [x₀']
    rw [oscillatorQuantizedPhase_def, ite_eq_left_iff.mpr fun h ↦ absurd hx0'_nn h]
    linarith
  have hu0'_ne : (oscillatorQuantizedControl x₀' 1 0).ofLp 0 ≠ 0 := by
    rw [oscillatorQuantizedControl_apply0, uPer_def, zero_sub]
    have hfl : ⌊-oscillatorQuantizedPhase x₀' 1 / Real.pi⌋ = -1 := by
      rw [Int.floor_eq_iff]
      refine ⟨(le_div_iff₀ Real.pi_pos).mpr ?_, (div_lt_iff₀ Real.pi_pos).mpr ?_⟩
      · push_cast; linarith
      · push_cast; linarith [Real.pi_pos]
    rw [hfl]
    have hlt : -oscillatorQuantizedPhase x₀' 1 - ((-1 : ℤ) : ℝ) * Real.pi <
        oscillatorQuantizedDelta x₀' 1 := by
      push_cast; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, oscillatorQuantizedSign_def]
    norm_num [x₀']
  exact ⟨by norm_num [x₀'], hx0'_lt, fun h ↦ absurd h.2 ht0'_gt.not_ge, hu0'_ne⟩

/-- Erratum witness for Appendix A (`L1.tex:980`): `L1.tex:980` claims that whenever `x₀¹ > 0`
and `k > ‖x₀‖`, the quantized trajectory begins with a zero-control arc `u ≡ 0` before reaching the
first switching circle centered at `(k, 0)`. Both `x₀ = (1/4, -3/4)` and `x₀' = (1/4, 3/4)` satisfy
`0 < x₀¹` and `‖x₀‖ < 1` (`k = 1`), yet fail the wedge condition `‖x₀‖² ≤ 2 k |x₀¹|`, violate
`0 ≤ oscillatorQuantizedPhase x₀ 1 ≤ π - oscillatorQuantizedDelta x₀ 1`, and have nonzero
initial control `u₁(0) ≠ 0`. -/
theorem erratum_appA_phase_failure :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, -3 / 4]
    let x₀' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]
    (0 < x₀.ofLp 0 ∧ ‖x₀‖ < (1 : ℝ) ∧
      ¬ (0 ≤ oscillatorQuantizedPhase x₀ 1 ∧
          oscillatorQuantizedPhase x₀ 1 ≤ Real.pi - oscillatorQuantizedDelta x₀ 1) ∧
      (oscillatorQuantizedControl x₀ 1 0).ofLp 0 ≠ 0) ∧
    (0 < x₀'.ofLp 0 ∧ ‖x₀'‖ < (1 : ℝ) ∧
      ¬ (0 ≤ oscillatorQuantizedPhase x₀' 1 ∧
          oscillatorQuantizedPhase x₀' 1 ≤ Real.pi - oscillatorQuantizedDelta x₀' 1) ∧
      (oscillatorQuantizedControl x₀' 1 0).ofLp 0 ≠ 0) :=
  ⟨erratum_appA_phase_failure_lower, erratum_appA_phase_failure_upper⟩

end TheoremSixAndAppendixA

/-! ### Theorem 8 Switching Label Witness (`L1.tex:858`) -/

section TheoremEight

/-- Erratum witness for `L1.tex:858`: `L1.tex:858` writes `-1 → +1` for the switching curve
`𝒞_{-1,0}`, whereas normal extremals cannot jump directly from `-1` to `+1` (`𝒞_{-1,0}` is the
`-1 → 0` curve along which `u ≡ 0` flows to `(-(b - 1/λ)/λ, -1/λ)`), and `𝒞_{-1,0}` differs from
`𝒞_{0,+1}` (e.g., at `λ = 1, b = 1, x₂ = -1/2`). -/
theorem shearSwitchMinus10_ne_shearSwitch0Plus1 :
    shearSwitchMinus10 1 1 (-1 / 2) ≠ shearSwitch0Plus1 1 1 (-1 / 2) := by
  have hlog : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hcalc1 : shearSwitchMinus10 1 1 (-1 / 2) = -Real.log (1 / 2) / 2 := by
    change (-1 / 2 : ℝ) * (1 - 1 / 1 + Real.log (-1 * (-1 / 2)) / 1) = _
    ring_nf
  have hcalc2 : shearSwitch0Plus1 1 1 (-1 / 2) = Real.log (1 / 2) / 2 := by
    change -(1 - 1 / (1 : ℝ)) / 1 +
        (1 * (-1 / 2) + 1) * (1 * 1 - 1 + Real.log (1 * (-1 / 2) + 1)) / 1 ^ 2 = _
    ring_nf
  rw [hcalc1, hcalc2]
  linarith

end TheoremEight

/-! ### Proposition 5 Witnesses (`L1.tex:575, 590`) -/

section PropositionFive

private lemma exists_mem_Ioo_of_ae_restrict_Icc {a b c d : ℝ} (hc : a ≤ c) (hd : d ≤ b)
    (hcd : c < d) {P : ℝ → Prop} (hae : ∀ᵐ t ∂volume.restrict (Icc a b), P t) :
    ∃ t ∈ Ioo c d, P t := by
  by_contra hall; push Not at hall
  have hsub : Ioo c d ⊆ {t | ¬ P t} := hall
  have hle : volume.restrict (Icc a b) (Ioo c d) ≤ volume.restrict (Icc a b) {t | ¬ P t} :=
    measure_mono hsub
  have hzero : volume.restrict (Icc a b) {t | ¬ P t} = 0 := ae_iff.mp hae
  have hpos : 0 < volume.restrict (Icc a b) (Ioo c d) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc hc hd)), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  exact hpos.not_ge (hle.trans_eq hzero)

/-- Erratum witness for Proposition 5 (`L1.tex:575`): `L1.tex:575` asserts $\delta \in [0, \pi)$
and invokes only the normal PMP (`L1.tex:598`). However, for $T = \pi$ and $x_0 = (2, 0)$ on
$\partial \mathcal{A}_\pi$, the constant control $u \equiv 1$ is finite-horizon optimal
(`IsOptimalFinite`) and is an abnormal extremal (`IsAbnormalExtremal`), admits no normal
costate `p₀` (`¬ IsNormalExtremal`), and cannot match either periodic template with $\delta < \pi$
(forcing $\delta = \pi$). -/
theorem erratum_prop5_abnormal_delta_pi :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    IsOptimalFinite oscillatorA oscillatorB Real.pi x₀ u ∧
      IsAbnormalExtremal oscillatorA oscillatorB Real.pi x₀ u ∧
      ¬ IsNormalExtremal oscillatorA oscillatorB Real.pi x₀ u ∧
      ¬ ∃ (ε α₀ δ : ℝ),
        ε ∈ ({-1, 1} : Set ℝ) ∧
        0 ≤ α₀ ∧ 0 ≤ δ ∧ δ < Real.pi ∧
        ((α₀ ≤ Real.pi - δ ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 Real.pi),
            (u t).ofLp 0 =
              let _ := Classical.propDecidable
              if t < α₀ then 0
              else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * (k : ℝ) * Real.pi)
                (α₀ + 2 * (k : ℝ) * Real.pi + δ) then ε
              else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi)
                (α₀ + (2 * (k : ℝ) + 1) * Real.pi + δ) then -ε
              else 0) ∨
         (α₀ ≤ δ ∧
          ∀ᵐ t ∂volume.restrict (Icc 0 Real.pi),
            (u t).ofLp 0 =
              let _ := Classical.propDecidable
              if t < α₀ then ε
              else if ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
                (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) then ε
              else if ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
                (α₀ + (2 * (k : ℝ) + 1) * Real.pi) then -ε
              else 0)) := by
  classical
  intro x₀ u
  have hu_adm : IsAdmissibleControl Real.pi u := by
    refine ⟨aestronglyMeasurable_const, fun t _ ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    simp [u]
  have hxu : stateTrajectory oscillatorA oscillatorB x₀ u Real.pi = 0 := by
    have hc := oscillator_stateTrajectory_coord Real.pi_pos.le x₀ hu_adm Real.pi_pos.le le_rfl
    have hint_sin : (∫ τ in (0 : ℝ)..Real.pi, Real.sin τ * (u τ).ofLp 0) = 2 := by
      have heq : (fun τ : ℝ ↦ Real.sin τ * (u τ).ofLp 0) = Real.sin := by ext τ; simp [u]
      rw [heq, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
    have hint_cos : (∫ τ in (0 : ℝ)..Real.pi, Real.cos τ * (u τ).ofLp 0) = 0 := by
      have heq : (fun τ : ℝ ↦ Real.cos τ * (u τ).ofLp 0) = Real.cos := by ext τ; simp [u]
      rw [heq, integral_cos, Real.sin_zero, Real.sin_pi]; norm_num
    ext i; fin_cases i
    · simpa [x₀, hint_sin, hint_cos, Real.cos_pi, Real.sin_pi] using hc.1
    · simpa [x₀, hint_sin, hint_cos, Real.cos_pi, Real.sin_pi] using hc.2
  have habn : IsAbnormalExtremal oscillatorA oscillatorB Real.pi x₀ u := by
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have hp₀ : p₀ ≠ 0 := by
      intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
      simp [p₀] at h0
    have hadj1 (t : ℝ) : (adjointTrajectory oscillatorA p₀ t).ofLp 1 = Real.sin t := by
      have hT : oscillatorAᵀ = -oscillatorA := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [adjointTrajectory_def, hT, smul_neg, neg_smul, neg_neg,
        (oscillator_exp_smul_apply t p₀).2]
      simp [p₀]
    refine ⟨hu_adm, hxu, p₀, hp₀, ae_restrict_of_forall_mem measurableSet_Icc fun t ht v hv ↦ ?_⟩
    have hv0 : v.ofLp 0 ≤ 1 := by
      have hv_abs : |v.ofLp 0| ≤ 1 := by
        rw [EuclideanSpace.norm_eq] at hv
        simpa [Real.sqrt_sq_eq_abs] using hv
      exact (abs_le.mp hv_abs).2
    rw [abnormalHamiltonian_def, abnormalHamiltonian_def, inner_add_right, inner_add_right]
    suffices inner ℝ (adjointTrajectory oscillatorA p₀ t) (matCLM oscillatorB v) ≤
        inner ℝ (adjointTrajectory oscillatorA p₀ t) (matCLM oscillatorB (u t)) by linarith
    simp only [matCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one, oscillatorB_apply, Matrix.mulVec, zero_ne_one,
      ↓reduceIte, zero_mul, one_mul, hadj1 t]
    have hu0 : (u t).ofLp 0 = 1 := rfl
    nlinarith [mul_le_mul_of_nonneg_right hv0 (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
  have hctrl : Matrix.IsControllable oscillatorA oscillatorB := by
    have hB_eq : oscillatorB = colVec2 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [colVec2_apply]
    rw [hB_eq, isControllable_fin_two_col_iff]
    simp [Matrix.mulVec, dotProduct]
  have hopt : IsOptimalFinite oscillatorA oscillatorB Real.pi x₀ u := by
    obtain ⟨_, _, hu_min⟩ :=
      (optimalFinite_iff_normal_or_abnormal hctrl Real.pi_pos).mpr (Or.inr habn)
    refine ⟨hu_adm, hxu, le_antisymm ?_ (optCostFinite_le_costFinite Real.pi_pos.le hu_adm hxu)⟩
    refine le_csInf ⟨costFinite Real.pi u, u, ⟨hu_adm, hxu⟩, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hxv⟩, rfl⟩
    exact hu_min v hv hxv
  have hnot_norm : ¬ IsNormalExtremal oscillatorA oscillatorB Real.pi x₀ u := by
    rintro ⟨_, _, p₀, hp₀_max⟩
    let q : ℝ → ℝ := fun t ↦ -Real.sin t * p₀.ofLp 0 + Real.cos t * p₀.ofLp 1
    have hq_cont : Continuous q := by fun_prop
    have hadj_q (t : ℝ) : (adjointTrajectory oscillatorA p₀ t).ofLp 1 = q t := by
      have hT : oscillatorAᵀ = -oscillatorA := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [adjointTrajectory_def, hT, smul_neg, neg_smul, neg_neg,
        (oscillator_exp_smul_apply t p₀).2]
    have hq_ae : ∀ᵐ t ∂volume.restrict (Icc 0 Real.pi), 1 ≤ q t := by
      filter_upwards [hp₀_max] with t ht_max
      have h0 := ht_max 0 (by simp)
      rw [normalHamiltonian_def, normalHamiltonian_def, inner_add_right, inner_add_right,
        map_zero, inner_zero_right, add_zero, norm_zero, sub_zero] at h0
      have hB : inner ℝ (adjointTrajectory oscillatorA p₀ t) (matCLM oscillatorB (u t)) = q t := by
        simp [matCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          oscillatorB_apply, Matrix.mulVec, hadj_q t, u]
      have hnu : ‖u t‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
      linarith
    have hq_Ioo : ∀ t ∈ Ioo 0 Real.pi, 1 ≤ q t := by
      intro t ht
      by_contra hlt; push Not at hlt
      have hopen : IsOpen (Ioo 0 Real.pi ∩ {s : ℝ | q s < 1}) :=
        isOpen_Ioo.inter (isOpen_lt hq_cont continuous_const)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, hlt⟩
      have hmem_l : t - r / 2 ∈ Metric.ball t r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      have hmem_r : t + r / 2 ∈ Metric.ball t r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      obtain ⟨s, hs, hsq⟩ := exists_mem_Ioo_of_ae_restrict_Icc
        (hr_sub hmem_l).1.1.le (hr_sub hmem_r).1.2.le (by linarith) hq_ae
      have hs_ball : s ∈ Metric.ball t r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hlt_s : q s < 1 := (hr_sub hs_ball).2
      linarith
    have hq_0 : 1 ≤ q 0 :=
      ge_of_tendsto (hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) hq_Ioo)
    have hq_pi : 1 ≤ q Real.pi :=
      ge_of_tendsto (hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem (Ioo_mem_nhdsLT Real.pi_pos) hq_Ioo)
    simp only [q, Real.sin_zero, neg_zero, zero_mul, Real.cos_zero, one_mul, zero_add,
      Real.sin_pi, Real.cos_pi] at hq_0 hq_pi
    linarith
  refine ⟨hopt, habn, hnot_norm, ?_⟩
  rintro ⟨ε, α₀, δ, _, hα0, hδ0, hδ_lt, (⟨hα_le, hae⟩ | ⟨hα_le, hae⟩)⟩
  · by_cases hα_pos : 0 < α₀
    · obtain ⟨t, ht, hteq⟩ :=
        exists_mem_Ioo_of_ae_restrict_Icc le_rfl (by linarith) hα_pos hae
      have hu1 : (u t).ofLp 0 = 1 := rfl
      rw [hu1, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h] at hteq
      norm_num at hteq
    · have hα_eq : α₀ = 0 := le_antisymm (not_lt.mp hα_pos) hα0
      subst hα_eq
      obtain ⟨t, ht, hteq⟩ :=
        exists_mem_Ioo_of_ae_restrict_Icc hδ0 le_rfl hδ_lt hae
      have hu1 : (u t).ofLp 0 = 1 := rfl
      have hnot0 : ¬ t < 0 := not_lt.mpr (le_trans hδ0 ht.1.le)
      have hnot_e : ¬ ∃ k : ℕ, t ∈ Ico (0 + 2 * (k : ℝ) * Real.pi)
          (0 + 2 * (k : ℝ) * Real.pi + δ) := by
        rintro ⟨k, hk1, hk2⟩
        rcases k with _ | k
        · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add] at hk2
          linarith [ht.1]
        · have hk_ge : 2 * Real.pi ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.pi := by
            push_cast; nlinarith [Real.pi_pos]
          linarith [ht.2]
      have hnot_o : ¬ ∃ k : ℕ, t ∈ Ico (0 + (2 * (k : ℝ) + 1) * Real.pi)
          (0 + (2 * (k : ℝ) + 1) * Real.pi + δ) := by
        rintro ⟨k, hk1, _⟩
        have hk_ge : Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
        linarith [ht.2]
      rw [hu1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_e,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_o] at hteq
      norm_num at hteq
  · let d : ℝ := min Real.pi (α₀ + Real.pi - δ)
    have hαd : α₀ < d := lt_min (by linarith) (by linarith)
    obtain ⟨t, ht, hteq⟩ :=
      exists_mem_Ioo_of_ae_restrict_Icc hα0 (min_le_left _ _) hαd hae
    have ht_lt_pi_sub : t < α₀ + Real.pi - δ := lt_of_lt_of_le ht.2 (min_le_right _ _)
    have hu1 : (u t).ofLp 0 = 1 := rfl
    have hnot0 : ¬ t < α₀ := not_lt.mpr ht.1.le
    have hnot_e : ¬ ∃ k : ℕ, t ∈ Ico (α₀ + 2 * ((k : ℝ) + 1) * Real.pi - δ)
        (α₀ + 2 * ((k : ℝ) + 1) * Real.pi) := by
      rintro ⟨k, hk1, _⟩
      have hk_ge : 2 * Real.pi ≤ 2 * ((k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
      linarith [Real.pi_pos, ht_lt_pi_sub, hk1, hk_ge]
    have hnot_o : ¬ ∃ k : ℕ, t ∈ Ico (α₀ + (2 * (k : ℝ) + 1) * Real.pi - δ)
        (α₀ + (2 * (k : ℝ) + 1) * Real.pi) := by
      rintro ⟨k, hk1, _⟩
      have hk_ge : Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
      linarith
    rw [hu1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_e,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_o] at hteq
    norm_num at hteq

/-- Erratum witness for Proposition 5 (`L1.tex:590`): in the second template (`α₀ ≤ δ`), starting
the union $\bigcup_{k \ge 0} [\alpha_0 + 2 k \pi - \delta, \alpha_0 + 2 k \pi)$ at $k = 0$ puts
$[\alpha_0 - \delta, \alpha_0)$ strictly inside $(-\infty, 0)$ when $\alpha_0 < \delta$ (e.g.,
$\alpha_0 = 0, \delta = \pi / 2$ yields $[-\pi/2, 0)$) and overlaps $[0, \alpha_0)$ when
$0 < \alpha_0 \le \delta$ (e.g., $\alpha_0 = \pi / 4, \delta = \pi / 2$). The shifted index
$2(k + 1)\pi$ keeps all union intervals inside $[0, \infty)$. -/
theorem erratum_prop5_template_k_zero :
    let α₀ : ℝ := 0
    let δ : ℝ := Real.pi / 2
    let α₀' : ℝ := Real.pi / 4
    let δ' : ℝ := Real.pi / 2
    (0 ≤ α₀ ∧ α₀ ≤ δ ∧ δ < Real.pi ∧
      (-Real.pi / 4) ∈ Ico (α₀ + 2 * ((0 : ℕ) : ℝ) * Real.pi - δ)
        (α₀ + 2 * ((0 : ℕ) : ℝ) * Real.pi) ∧
      Ico (α₀ + 2 * ((0 : ℕ) : ℝ) * Real.pi - δ)
        (α₀ + 2 * ((0 : ℕ) : ℝ) * Real.pi) ⊆ Iio 0 ∧
      Ico (α₀ + 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi - δ)
        (α₀ + 2 * (((0 : ℕ) : ℝ) + 1) * Real.pi) ⊆ Ici 0) ∧
    (0 < α₀' ∧ α₀' ≤ δ' ∧ δ' < Real.pi ∧
      (Real.pi / 8) ∈ Ico 0 α₀' ∩
        Ico (α₀' + 2 * ((0 : ℕ) : ℝ) * Real.pi - δ')
          (α₀' + 2 * ((0 : ℕ) : ℝ) * Real.pi)) := by
  refine ⟨⟨le_rfl, by positivity, by linarith [Real.pi_pos], ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩, fun t ht ↦ by
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at ht; exact ht.2,
    fun t ht ↦ by
      simp only [Nat.cast_zero, zero_add, mul_one] at ht
      exact le_trans (by linarith [Real.pi_pos]) ht.1⟩,
    ⟨by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      ⟨⟨by positivity, by linarith [Real.pi_pos]⟩,
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩⟩⟩

end PropositionFive

/-! ### Third Hyperbolic Case Negative-β Witness (`L1.tex:893–896`) -/

section SpiralNegBeta

/-- Erratum witness for the 3rd hyperbolic boundary (`L1.tex:893, 896`): `L1.tex:893` allows
$\alpha > 0, \beta \ne 0$, yet `L1.tex:896` writes $-\pi / \beta \le t \le 0$ and
$z_{\lim} = \bar{z}\bigl(1 + 2 / (e^{(\alpha / \beta) \pi} - 1)\bigr)$ without $|\beta|$. For
$\alpha = 1, \beta = -1$, the paper's interval $[-\pi/\beta, 0] = [\pi, 0]$ is empty ($\emptyset$)
and the paper's $z_{\lim}$ flips sign to $-\mathrm{spiralZLim}\,1\,(-1) \ne
\mathrm{spiralZLim}\,1\,(-1)$, whereas `HyperbolicSpiral2D.lean` repairs both via $|\beta|$. -/
theorem erratum_spiral_neg_beta_boundary :
    let α : ℝ := 1
    let β : ℝ := -1
    let paperInterval : Set ℝ := Icc (-Real.pi / β) 0
    let paperZLim : ℂ :=
      spiralZBar α β * (((1 + 2 / (Real.exp ((α / β) * Real.pi) - 1) : ℝ) : ℂ))
    (0 < α ∧ β ≠ 0) ∧
      paperInterval = ∅ ∧
      (0 : ℝ) ∈ Icc (0 : ℝ) (Real.pi / |β|) ∧
      paperZLim = -spiralZLim α β ∧
      paperZLim ≠ spiralZLim α β ∧
      ofComplex2 paperZLim ≠ ofComplex2 (spiralZLim α β) := by
  intro α β paperInterval paperZLim
  have hint_empty : paperInterval = ∅ := by
    dsimp [paperInterval, β]
    exact Icc_eq_empty_of_lt (by rw [neg_div_neg_eq, div_one]; exact Real.pi_pos)
  have he_lt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have he_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h1me_ne : 1 - Real.exp (-Real.pi) ≠ 0 := sub_ne_zero.mpr he_lt.ne'
  have hem1_ne : Real.exp (-Real.pi) - 1 ≠ 0 := sub_ne_zero.mpr he_lt.ne
  have hfrac : 1 + 2 / (Real.exp ((α / β) * Real.pi) - 1) =
      -((1 + Real.exp (-α * (Real.pi / |β|))) / (1 - Real.exp (-α * (Real.pi / |β|)))) := by
    simp only [α, β, abs_neg, abs_one, div_one, div_neg, neg_mul, one_mul]
    field_simp [hem1_ne, h1me_ne]
    ring
  have hzlim_eq : paperZLim = -spiralZLim α β := by
    change spiralZBar α β * (((1 + 2 / (Real.exp ((α / β) * Real.pi) - 1) : ℝ) : ℂ)) =
      -(spiralZBar α β * (((1 + Real.exp (-α * (Real.pi / |β|))) /
        (1 - Real.exp (-α * (Real.pi / |β|))) : ℝ) : ℂ))
    rw [hfrac, Complex.ofReal_neg, mul_neg]
  have hre_neg : (spiralZLim α β).re < 0 := by
    have hzbar_re : (spiralZBar α β).re = -1 / 2 := by
      change ((⟨β, -α⟩ : ℂ) / ((α ^ 2 + β ^ 2 : ℝ) : ℂ)).re = -1 / 2
      simp [α, β, Complex.div_re, Complex.normSq_apply]
      norm_num
    have hfac_pos :
        0 < (1 + Real.exp (-α * (Real.pi / |β|))) / (1 - Real.exp (-α * (Real.pi / |β|))) := by
      simp only [α, β, abs_neg, abs_one, div_one, neg_mul, one_mul]
      exact div_pos (by linarith) (sub_pos.mpr he_lt)
    change (spiralZBar α β * (((1 + Real.exp (-α * (Real.pi / |β|))) /
      (1 - Real.exp (-α * (Real.pi / |β|))) : ℝ) : ℂ)).re < 0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hzbar_re]
    nlinarith
  have hzlim_ne : paperZLim ≠ spiralZLim α β := by
    intro h
    have hre := congrArg Complex.re h
    rw [hzlim_eq, Complex.neg_re] at hre
    linarith
  have hof_ne : ofComplex2 paperZLim ≠ ofComplex2 (spiralZLim α β) := fun h ↦
    hzlim_ne (by simpa using congrArg toComplex2 h)
  exact ⟨⟨zero_lt_one, by norm_num⟩, hint_empty, ⟨le_rfl, by positivity⟩,
    hzlim_eq, hzlim_ne, hof_ne⟩

end SpiralNegBeta

end Papers.arxiv_2404_07913
