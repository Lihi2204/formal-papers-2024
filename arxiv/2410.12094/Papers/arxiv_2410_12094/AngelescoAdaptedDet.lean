module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.AngelescoNormality

/-!
# Adapted Angle-Space Moment Determinant for Angelesco Systems

Under standard Lean axioms, this module constructs the upper-closed branch adaptation on the final
measure of an ordered Angelesco system (`r ≥ 2`), where square-root monomials in the `μ_r`-integrals
are evaluated via `(t₀, t₀ + 2π]` (`halfPowIoc t₀`) while all preceding measures retain
`[t₀, t₀ + 2π)` (`halfPow t₀`). Pushing the adapted moment matrix `adaptedMomentMatrix` forward
along `adaptedAngleMap` yields an Andréief integral over `[t₀, t₀ + 2π]^|n|` whose angle-simplex
slices `angleSimplexRegion` evaluate pointwise to `I ^ angelescoPhaseExp n` times the nonnegative
chord-modulus kernel `angelescoChordIntegrand`.

## Main declarations

* Adapted half-powers and moment matrices: `adaptedHalfPow`, `adaptedMomentBlock`,
  `adaptedMomentMatrix`, `adaptedMomentMatrix_eq_momentMatrix_of_le_one`,
  `adaptedMomentMatrix_eq_momentMatrix`.
* Angle-space pushforward and Andréief formula: `adaptedAngleMap`, `measurable_adaptedAngleMap`,
  `circleExp_adaptedAngleMap`, `adaptedAngleMap_mem_Icc_of_ordered`, `det_adaptedMomentMatrix_eq`.
* Angle-simplex partition and Vandermonde identity: `angleSimplexRegion`,
  `measurableSet_angleSimplexRegion`, `pairwiseDisjoint_angleSimplexRegion`,
  `angle_vandermonde_eq_chord`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section `\label{ss:Angelesco}`,
lines 867–949):
* `\label{rem:badAngelesco}` (lines 946–949), and
  `\label{eq:int}` on the `(t₀, t₀ + 2π]` branch for `μ_r`: `adaptedHalfPow`,
  `adaptedMomentBlock`, `adaptedMomentMatrix`, `adaptedAngleMap`, `det_adaptedMomentMatrix_eq`,
  `angleSimplexRegion`, `angle_vandermonde_eq_chord`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators ENNReal Matrix Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Adapted `(t₀, t₀ + 2π]` Half-Powers and Moment Matrix -/

/-- Branch-adapted half-integer power: uses `halfPowIoc t₀` (the `(t₀, t₀ + 2π]` branch) on the
final measure `(j : ℕ) + 1 = r` whenever `2 ≤ r`, and `halfPow t₀` (the `[t₀, t₀ + 2π)` branch)
otherwise. -/
def adaptedHalfPow (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : ℂ) (m : ℤ) : ℂ :=
  if 2 ≤ r ∧ (j : ℕ) + 1 = r then halfPowIoc t₀ z m else halfPow t₀ z m

theorem adaptedHalfPow_def (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : ℂ) (m : ℤ) :
    adaptedHalfPow t₀ j z m =
      if 2 ≤ r ∧ (j : ℕ) + 1 = r then halfPowIoc t₀ z m else halfPow t₀ z m :=
  rfl

@[simp, grind =]
theorem adaptedHalfPow_zero (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : ℂ) :
    adaptedHalfPow t₀ j z 0 = 1 := by
  simp [adaptedHalfPow]

@[simp, grind =]
theorem adaptedHalfPow_two_mul (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : ℂ) (k : ℤ) :
    adaptedHalfPow t₀ j z (2 * k) = z ^ k := by
  rw [adaptedHalfPow_def]
  split_ifs <;> simp

/-- When `r ≤ 1`, `adaptedHalfPow` agrees identically with `halfPow`. -/
theorem adaptedHalfPow_eq_halfPow_of_le_one (t₀ : ℝ) {r : ℕ} (hr : r ≤ 1) (j : Fin r) (z : ℂ)
    (m : ℤ) :
    adaptedHalfPow t₀ j z m = halfPow t₀ z m := by
  have hnot : ¬ (2 ≤ r ∧ (j : ℕ) + 1 = r) := fun h ↦ by omega
  simp [adaptedHalfPow_def, hnot]

/-- Away from `Circle.exp t₀`, `adaptedHalfPow` agrees with `halfPow` on `Circle`. -/
theorem adaptedHalfPow_eq_halfPow_of_ne (t₀ : ℝ) {r : ℕ} (j : Fin r) {z : Circle}
    (hz : z ≠ Circle.exp t₀) (m : ℤ) :
    adaptedHalfPow t₀ j (z : ℂ) m = halfPow t₀ (z : ℂ) m := by
  rw [adaptedHalfPow_def]
  split_ifs
  · exact halfPowIoc_eq_halfPow_of_ne t₀ hz m
  · rfl

private lemma adaptedSqrt_pow (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : ℂ) (m : ℤ) :
    (adaptedHalfPow t₀ j z 1) ^ m = adaptedHalfPow t₀ j z m := by
  rw [adaptedHalfPow_def, adaptedHalfPow_def]
  split_ifs
  · rw [halfPowIoc_def, halfPowIoc_def, zpow_one]
  · rw [halfPow_def, halfPow_def, zpow_one]

@[simp, grind =]
theorem norm_adaptedHalfPow_circle (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle) (m : ℤ) :
    ‖adaptedHalfPow t₀ j (z : ℂ) m‖ = 1 := by
  rw [adaptedHalfPow_def]
  split_ifs
  · exact norm_halfPowIoc_circle t₀ z m
  · exact norm_halfPow_circle t₀ z m

/-- Addition law for `adaptedHalfPow` on `Circle`. -/
theorem adaptedHalfPow_add_circle (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle) (a b : ℤ) :
    adaptedHalfPow t₀ j (z : ℂ) (a + b) =
      adaptedHalfPow t₀ j (z : ℂ) a * adaptedHalfPow t₀ j (z : ℂ) b := by
  have hne : adaptedHalfPow t₀ j (z : ℂ) 1 ≠ 0 := by
    intro h0
    have h1 := norm_adaptedHalfPow_circle t₀ j z 1
    rw [h0, norm_zero] at h1
    linarith
  rw [← adaptedSqrt_pow t₀ j (z : ℂ) (a + b), ← adaptedSqrt_pow t₀ j (z : ℂ) a,
    ← adaptedSqrt_pow t₀ j (z : ℂ) b, zpow_add₀ hne]

/-- Every `adaptedHalfPow` monomial is integrable with respect to any finite measure on `Circle`. -/
theorem integrable_adaptedHalfPow_circle (t₀ : ℝ) {r : ℕ} (j : Fin r)
    (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    Integrable (fun z : Circle ↦ adaptedHalfPow t₀ j (z : ℂ) m) μ := by
  dsimp only [adaptedHalfPow]
  split_ifs
  · exact integrable_halfPowIoc_circle t₀ μ m
  · exact integrable_halfPow_circle t₀ μ m

/-- Product of two `adaptedHalfPow` monomials on `Circle` is integrable for any finite measure. -/
theorem integrable_adaptedHalfPow_mul_circle (t₀ : ℝ) {r : ℕ} (j : Fin r)
    (μ : Measure Circle) [IsFiniteMeasure μ] (a b : ℤ) :
    Integrable (fun z : Circle ↦ adaptedHalfPow t₀ j (z : ℂ) a * adaptedHalfPow t₀ j (z : ℂ) b)
      μ := by
  simpa only [← adaptedHalfPow_add_circle] using integrable_adaptedHalfPow_circle t₀ j μ (a + b)

/-- Adapted `j`-th `n_j × |n|` moment block integrating `adaptedHalfPow t₀ j` against `μ j`. -/
def adaptedMomentBlock (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) : Matrix (Fin (n j)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n)) ↦
    ∫ z : Circle,
      adaptedHalfPow t₀ j (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
        adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j)

theorem adaptedMomentBlock_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) :
    adaptedMomentBlock t₀ μ n j =
      Matrix.of fun (s : Fin (n j)) (l : Fin (multiIndexNorm n)) ↦
        ∫ z : Circle,
          adaptedHalfPow t₀ j (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
            adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) :=
  rfl

@[simp, grind =]
theorem adaptedMomentBlock_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    adaptedMomentBlock t₀ μ n j s l =
      ∫ z : Circle,
        adaptedHalfPow t₀ j (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (l : ℤ)) *
          adaptedHalfPow t₀ j (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) :=
  rfl

/-- Shifted-exponent representation of `adaptedMomentBlock`. -/
theorem adaptedMomentBlock_apply_odd_form (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (j : Fin r) (s : Fin (n j)) (l : Fin (multiIndexNorm n)) :
    adaptedMomentBlock t₀ μ n j s l =
      ∫ z : Circle,
        adaptedHalfPow t₀ j (z : ℂ) (-((multiIndexNorm n : ℤ) - 1) + 2 * (l : ℤ)) *
          adaptedHalfPow t₀ j (z : ℂ) (((n j : ℤ) - 1) - 2 * (s : ℤ)) ∂(μ j) := by
  rw [adaptedMomentBlock_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← adaptedHalfPow_add_circle, ← adaptedHalfPow_add_circle]
  congr 1; ring

/-- Full `|n| × |n|` moment matrix built from `adaptedMomentBlock t₀ μ n`. -/
def adaptedMomentMatrix (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    Matrix (Fin (multiIndexNorm n)) (Fin (multiIndexNorm n)) ℂ :=
  Matrix.of fun row col ↦
    let p := (blockIndexEquiv n).symm row
    adaptedMomentBlock t₀ μ n p.1 p.2 col

theorem adaptedMomentMatrix_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    adaptedMomentMatrix t₀ μ n =
      Matrix.of fun row col ↦
        let p := (blockIndexEquiv n).symm row
        adaptedMomentBlock t₀ μ n p.1 p.2 col :=
  rfl

@[simp, grind =]
theorem adaptedMomentMatrix_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row col : Fin (multiIndexNorm n)) :
    adaptedMomentMatrix t₀ μ n row col =
      adaptedMomentBlock t₀ μ n
        ((blockIndexEquiv n).symm row).1 ((blockIndexEquiv n).symm row).2 col :=
  rfl

/-- Block-indexed evaluation of `adaptedMomentMatrix` along `blockIndexEquiv`. -/
theorem adaptedMomentMatrix_blockIndexEquiv (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (j : Fin r) (s : Fin (n j)) (col : Fin (multiIndexNorm n)) :
    adaptedMomentMatrix t₀ μ n (blockIndexEquiv n ⟨j, s⟩) col =
      adaptedMomentBlock t₀ μ n j s col := by
  rw [adaptedMomentMatrix_apply, Equiv.symm_apply_apply]

/-- When `r ≤ 1`, `adaptedMomentMatrix` coincides identically with `momentMatrix`. -/
theorem adaptedMomentMatrix_eq_momentMatrix_of_le_one (t₀ : ℝ) {r : ℕ} (hr : r ≤ 1)
    (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    adaptedMomentMatrix t₀ μ n = momentMatrix t₀ μ n := by
  ext row col
  simp [adaptedMomentMatrix_apply, momentMatrix_apply, adaptedMomentBlock_apply, momentBlock_apply,
    adaptedHalfPow_eq_halfPow_of_le_one t₀ hr]

/-- When `μ_{r-1}` has no point mass at `Circle.exp t₀`, `adaptedMomentMatrix` coincides with
`momentMatrix`. -/
theorem adaptedMomentMatrix_eq_momentMatrix (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0) :
    adaptedMomentMatrix t₀ μ n = momentMatrix t₀ μ n := by
  ext row col
  obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
  rw [adaptedMomentMatrix_blockIndexEquiv, momentMatrix_blockIndexEquiv,
    adaptedMomentBlock_apply, momentBlock_apply]
  by_cases hj : 2 ≤ r ∧ (j : ℕ) + 1 = r
  · have hr_pos : 0 < r := by omega
    have hj_eq : j = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := by
      ext; exact show (j : ℕ) = r - 1 by omega
    have hzero : μ j {Circle.exp t₀} = 0 := hj_eq ▸ hno_atom hr_pos
    have hae : ∀ᵐ z : Circle ∂(μ j), z ≠ Circle.exp t₀ := by
      rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using hzero
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only
    rw [adaptedHalfPow_eq_halfPow_of_ne t₀ j hz, adaptedHalfPow_eq_halfPow_of_ne t₀ j hz]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    simp [adaptedHalfPow_def, hj]

/-! ### Section 2: Angle-Space Pushforward and Adapted Determinant Formula -/

/-- Branch-adapted angle coordinate: `branchArgIoc t₀` on `(j : ℕ) + 1 = r` when `2 ≤ r`, and
`branchArg t₀` otherwise. -/
def adaptedAngleMap (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle) : ℝ :=
  if 2 ≤ r ∧ (j : ℕ) + 1 = r then branchArgIoc t₀ (z : ℂ) else branchArg t₀ (z : ℂ)

theorem adaptedAngleMap_def (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle) :
    adaptedAngleMap t₀ j z =
      if 2 ≤ r ∧ (j : ℕ) + 1 = r then branchArgIoc t₀ (z : ℂ) else branchArg t₀ (z : ℂ) :=
  rfl

/-- Borel measurability of `adaptedAngleMap t₀ j`. -/
theorem measurable_adaptedAngleMap (t₀ : ℝ) {r : ℕ} (j : Fin r) :
    Measurable (adaptedAngleMap t₀ j) := by
  unfold adaptedAngleMap
  split_ifs
  · exact (measurable_branchArgIoc t₀).comp Circle.measurable_coe
  · exact (measurable_branchArg t₀).comp Circle.measurable_coe

/-- `Circle.exp` is a left inverse to `adaptedAngleMap t₀ j` on `Circle`. -/
@[simp, grind =]
theorem circleExp_adaptedAngleMap (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle) :
    Circle.exp (adaptedAngleMap t₀ j z) = z := by
  dsimp only [adaptedAngleMap]
  split_ifs
  · exact circleExp_branchArgIoc t₀ z
  · exact circleExp_branchArg t₀ z

private lemma adaptedHalfPow_eq_exp_adaptedAngleMap (t₀ : ℝ) {r : ℕ} (j : Fin r) (z : Circle)
    (m : ℤ) :
    adaptedHalfPow t₀ j (z : ℂ) m =
      Complex.exp ((m : ℂ) * (Complex.I * (adaptedAngleMap t₀ j z : ℂ) / 2)) := by
  dsimp only [adaptedHalfPow, adaptedAngleMap]
  split_ifs with hj
  · conv_lhs => rw [← circleExp_branchArgIoc t₀ z]
    exact halfPowIoc_circleExp (branchArgIoc_mem_Ioc t₀ (z : ℂ)) m
  · conv_lhs => rw [← circleExp_branchArg t₀ z]
    exact halfPow_circleExp (branchArg_mem_Ico t₀ (z : ℂ)) m

/-- For `2 ≤ r` and an ordered nondegenerate arc chain `[a_j, b_j] ⊆ [t₀, t₀ + 2π]`,
`adaptedAngleMap t₀ j` maps every point of `Circle.exp '' [a_j, b_j]` into `[a_j, b_j]`. -/
theorem adaptedAngleMap_mem_Icc_of_ordered {t₀ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hinf_len : ∀ j : Fin r, a j < b j)
    (j : Fin r) {z : Circle} (hz : z ∈ Circle.exp '' Set.Icc (a j) (b j)) :
    adaptedAngleMap t₀ j z ∈ Set.Icc (a j) (b j) := by
  dsimp only [adaptedAngleMap]
  split_ifs with hj
  · have h0_lt : 0 < r := by omega
    have h0_lt_j : (⟨0, h0_lt⟩ : Fin r) < j := Fin.lt_def.2 (by dsimp; omega)
    have hta : t₀ < a j := by
      linarith [(hab ⟨0, h0_lt⟩).1, hinf_len ⟨0, h0_lt⟩, hchain ⟨0, h0_lt⟩ j h0_lt_j]
    exact (branchArgIoc_mem_Icc_of_mem_circleExp_Icc hta (hab j).2.2 hz).1
  · have hj_ne : (j : ℕ) + 1 ≠ r := fun heq ↦ hj ⟨hr, heq⟩
    exact (branchArg_mem_Icc_of_not_last hab hchain hinf_len hj_ne hz).1

/-- Multi-block Andréief representation of `(adaptedMomentMatrix t₀ μ n).det` pushed forward to
angle coordinates via `adaptedAngleMap t₀`. -/
theorem det_adaptedMomentMatrix_eq (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    (adaptedMomentMatrix t₀ μ n).det =
      ((-1 : ℂ) ^ angelescoSignExp n) * (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ *
        ∫ θ : ∀ j : Fin r, Fin (n j) → ℝ,
          centeredVandermonde id (multiIndexNorm n)
              (fun p ↦
                let q := (blockIndexEquiv n).symm p
                Complex.exp (Complex.I * (θ q.1 q.2 : ℂ) / 2)) *
            (∏ j : Fin r,
              centeredVandermonde id (n j)
                (fun a ↦ Complex.exp (Complex.I * (θ j a : ℂ) / 2)))
          ∂(Measure.pi fun j : Fin r ↦
            Measure.pi fun _ : Fin (n j) ↦ (μ j).map (adaptedAngleMap t₀ j)) := by
  let ν : Fin r → Measure ℝ := fun j ↦ (μ j).map (adaptedAngleMap t₀ j)
  have _ (j : Fin r) : IsFiniteMeasure (ν j) :=
    Measure.isFiniteMeasure_map (μ j) (adaptedAngleMap t₀ j)
  let f : ∀ l : Fin r, Fin (n l) → ℝ → ℂ := fun l s θ ↦
    (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ (((n l : ℤ) - 1) - 2 * (s : ℤ))
  let g : Fin (∑ l : Fin r, n l) → ℝ → ℂ := fun k θ ↦
    (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))
  have hf_meas (l : Fin r) (s : Fin (n l)) : Measurable (f l s) :=
    (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.measurable_ofReal).div_const 2)).pow_const _
  have hg_meas (k : Fin (∑ l : Fin r, n l)) : Measurable (g k) :=
    (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.measurable_ofReal).div_const 2)).pow_const _
  have hnorm_exp (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfg (l : Fin r) (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) :
      Integrable (fun θ : ℝ ↦ f l s θ * g k θ) (ν l) :=
    Integrable.of_bound ((hf_meas l s).mul (hg_meas k)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by
        simp only [f, g, norm_mul, norm_zpow, hnorm_exp, one_zpow, mul_one, le_rfl])
  have hM : adaptedMomentMatrix t₀ μ n =
      multiBlockMatrix fun l ↦
        Matrix.of fun (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ θ : ℝ, f l s θ * g k θ ∂(ν l) := by
    ext row col
    obtain ⟨⟨l, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    refine (adaptedMomentMatrix_blockIndexEquiv t₀ μ n l s col).trans ?_
    refine (adaptedMomentBlock_apply_odd_form t₀ μ n l s col).trans ?_
    refine (?_ : _ = ∫ z : Circle, f l s (adaptedAngleMap t₀ l z) *
        g col (adaptedAngleMap t₀ l z) ∂(μ l)).trans
      ((integral_map (f := fun θ : ℝ ↦ f l s θ * g col θ)
        (measurable_adaptedAngleMap t₀ l).aemeasurable
        ((hf_meas l s).mul (hg_meas col)).aestronglyMeasurable).symm.trans
        (multiBlockMatrix_finSigmaFinEquiv
          (fun l' ↦ Matrix.of fun (s' : Fin (n l')) (k : Fin (∑ l : Fin r, n l)) ↦
            ∫ θ : ℝ, f l' s' θ * g k θ ∂(ν l')) l s col).symm)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have h1 := adaptedHalfPow_eq_exp_adaptedAngleMap t₀ l z
      (-((multiIndexNorm n : ℤ) - 1) + 2 * (col : ℤ))
    have h2 := adaptedHalfPow_eq_exp_adaptedAngleMap t₀ l z (((n l : ℤ) - 1) - 2 * (s : ℤ))
    rw [Complex.exp_int_mul] at h1 h2
    rw [h1, h2, mul_comm]
  have hdet_eq := det_multiBlockMatrix_integral_rev_eq (n := n) (μ := ν) (f := f) (g := g) hfg
  change (adaptedMomentMatrix t₀ μ n).det = _
  rw [show (adaptedMomentMatrix t₀ μ n).det =
      (multiBlockMatrix fun l ↦
        Matrix.of fun (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ θ : ℝ, f l s θ * g k θ ∂(ν l)).det from congrArg Matrix.det hM]
  change (multiBlockMatrix fun l ↦
      Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
        ∫ x : ℝ, f l j x * g k x ∂(ν l)).det = _
  rw [hdet_eq]
  refine congrArg (((-1 : ℂ) ^ angelescoSignExp n * (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [centeredVandermonde_def]
    exact congrArg Matrix.det rfl
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have htr : (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (θ l b)) =
        (centeredVandermondeMatrix id (n l)
          (fun b ↦ Complex.exp (Complex.I * (θ l b : ℂ) / 2))).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.transpose_apply, centeredVandermondeMatrix_apply,
        id_eq, f, fin_rev_odd_exp]
    rw [htr, Matrix.det_transpose, centeredVandermonde_def]

/-! ### Section 3: Angle Simplex Partition and Vandermonde-to-Chord Identity -/

/-- Block-permuted strict-angle simplex in `∀ j : Fin r, Fin (n j) → ℝ` over `[a_j, b_j]`. -/
def angleSimplexRegion {r : ℕ} {n : Fin r → ℕ} (a b : Fin r → ℝ)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) : Set (∀ j : Fin r, Fin (n j) → ℝ) :=
  {θ | (∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)) ∧
    ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ θ j (σ j s))}

theorem angleSimplexRegion_def {r : ℕ} {n : Fin r → ℕ} (a b : Fin r → ℝ)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    angleSimplexRegion a b σ =
      {θ | (∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)) ∧
        ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ θ j (σ j s))} :=
  rfl

/-- Borel measurability of `angleSimplexRegion a b σ`. -/
theorem measurableSet_angleSimplexRegion {r : ℕ} {n : Fin r → ℕ} (a b : Fin r → ℝ)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    MeasurableSet (angleSimplexRegion a b σ) := by
  have h1 : MeasurableSet {θ : ∀ j : Fin r, Fin (n j) → ℝ |
      ∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)} := by
    have hset : {θ : ∀ j : Fin r, Fin (n j) → ℝ |
        ∀ (j : Fin r) (s : Fin (n j)), θ j s ∈ Set.Icc (a j) (b j)} =
        ⋂ (j : Fin r) (s : Fin (n j)),
          (fun θ : ∀ l : Fin r, Fin (n l) → ℝ ↦ θ j s) ⁻¹' Set.Icc (a j) (b j) := by
      ext θ; simp
    rw [hset]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun s ↦
      measurableSet_Icc.preimage ((measurable_pi_apply s).comp (measurable_pi_apply j))
  have h2 : MeasurableSet {θ : ∀ j : Fin r, Fin (n j) → ℝ |
      ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ θ j (σ j s))} := by
    have hset : {θ : ∀ j : Fin r, Fin (n j) → ℝ |
        ∀ j : Fin r, StrictMono (fun s : Fin (n j) ↦ θ j (σ j s))} =
        ⋂ (j : Fin r) (p : Fin (n j)) (q : Fin (n j)),
          {θ | p < q → θ j (σ j p) < θ j (σ j q)} := by
      ext θ; simp [StrictMono]
    rw [hset]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun p ↦
      MeasurableSet.iInter fun q ↦ ?_
    by_cases hpq : p < q
    · have hm : Measurable (fun θ : ∀ l : Fin r, Fin (n l) → ℝ ↦
          θ j (σ j p) - θ j (σ j q)) :=
        ((measurable_pi_apply (σ j p)).comp (measurable_pi_apply j :
          Measurable (fun θ : ∀ l : Fin r, Fin (n l) → ℝ ↦ θ j))).sub
          ((measurable_pi_apply (σ j q)).comp (measurable_pi_apply j :
            Measurable (fun θ : ∀ l : Fin r, Fin (n l) → ℝ ↦ θ j)))
      have hpre : {θ : ∀ j : Fin r, Fin (n j) → ℝ | p < q → θ j (σ j p) < θ j (σ j q)} =
          (fun θ : ∀ j : Fin r, Fin (n j) → ℝ ↦ θ j (σ j p) - θ j (σ j q)) ⁻¹' Set.Iio 0 := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, sub_neg]
        exact ⟨fun h ↦ h hpq, fun h _ ↦ h⟩
      rw [hpre]
      exact measurableSet_Iio.preimage hm
    · have hpre : {θ : ∀ j : Fin r, Fin (n j) → ℝ | p < q → θ j (σ j p) < θ j (σ j q)} =
          Set.univ := by
        ext θ; simp [hpq]
      rw [hpre]
      exact MeasurableSet.univ
  exact h1.inter h2

/-- Distinct block permutation tuples define disjoint angle simplices `angleSimplexRegion a b σ`. -/
theorem pairwiseDisjoint_angleSimplexRegion {r : ℕ} {n : Fin r → ℕ} (a b : Fin r → ℝ) :
    Pairwise (fun σ₁ σ₂ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) ↦
      Disjoint (angleSimplexRegion a b σ₁) (angleSimplexRegion a b σ₂)) := by
  intro σ₁ σ₂ hne
  rw [Set.disjoint_left]
  intro θ h1 h2
  apply hne
  funext j
  exact strictMono_perm_eq (f := θ j) (h1.2 j) (h2.2 j)

/-- On every `angleSimplexRegion a b σ` of an ordered arc chain in `[t₀, t₀ + 2π]`, the angle-space
Vandermonde product equals `I ^ angelescoPhaseExp n` times `angelescoChordIntegrand`. -/
theorem angle_vandermonde_eq_chord {t₀ : ℝ} {r : ℕ} {n : Fin r → ℕ}
    {a b : Fin r → ℝ}
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)))
    {θ : ∀ j : Fin r, Fin (n j) → ℝ}
    (hθ : θ ∈ angleSimplexRegion a b σ) :
    centeredVandermonde id (multiIndexNorm n)
        (fun p ↦
          let q := (blockIndexEquiv n).symm p
          Complex.exp (Complex.I * (θ q.1 q.2 : ℂ) / 2)) *
      (∏ j : Fin r,
        centeredVandermonde id (n j)
          (fun s ↦ Complex.exp (Complex.I * (θ j s : ℂ) / 2))) =
    Complex.I ^ angelescoPhaseExp n *
      (angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s)) : ℂ) := by
  let w : ∀ j : Fin r, Fin (n j) → ℂ := fun j s ↦ Complex.exp (Complex.I * (θ j s : ℂ) / 2)
  let θs : ∀ j : Fin r, Fin (n j) → ℝ := fun j s ↦ θ j (σ j s)
  let zs : ∀ j : Fin r, Fin (n j) → Circle := fun j s ↦ Circle.exp (θs j s)
  have hperm := angelescoVandermondeIntegrand_comp_perm id w σ
  have hnorm_eq : angelescoChordIntegrand zs =
      angelescoChordIntegrand (fun j s ↦ Circle.exp (θ j s)) :=
    angelescoChordIntegrand_comp_block_perm (fun j s ↦ Circle.exp (θ j s)) σ
  change centeredVandermonde id (multiIndexNorm n)
        (fun p ↦ w ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2) *
      (∏ j : Fin r, centeredVandermonde id (n j) (w j)) = _
  rw [← hperm, ← hnorm_eq]
  let Θ : Fin (∑ l : Fin r, n l) → ℝ :=
    fun p ↦ θs (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
  have hΘ_mono : Monotone Θ := by
    intro p₁ p₂ hp
    rcases lt_or_eq_of_le hp with hlt | rfl
    · rcases hp₁ : finSigmaFinEquiv.symm p₁ with ⟨j₁, s₁⟩
      rcases hp₂ : finSigmaFinEquiv.symm p₂ with ⟨j₂, s₂⟩
      have hlt' := (finSigmaFinEquiv_lt_iff ⟨j₁, s₁⟩ ⟨j₂, s₂⟩).1 (by
        rw [← hp₁, ← hp₂]; simpa using hlt)
      dsimp only [Θ]
      rw [hp₁, hp₂]
      rcases hlt' with hbl | ⟨hbl, hidx⟩
      · exact (hθ.1 _ _).2.trans ((hchain _ _ hbl).trans (hθ.1 _ _).1)
      · dsimp only at hbl hidx
        subst hbl
        exact (hθ.2 j₁).monotone (Fin.le_def.2 hidx.le)
    · exact le_rfl
  have hΘ_span : ∀ p₁ p₂ : Fin (∑ l : Fin r, n l), p₁ < p₂ → Θ p₂ - Θ p₁ ≤ 2 * π := by
    intro p₁ p₂ _
    let j₁ := (finSigmaFinEquiv.symm p₁).1
    let j₂ := (finSigmaFinEquiv.symm p₂).1
    have h1 := hθ.1 j₁ (σ j₁ (finSigmaFinEquiv.symm p₁).2)
    have h2 := hθ.1 j₂ (σ j₂ (finSigmaFinEquiv.symm p₂).2)
    linarith [(hab j₁).1, (hab j₂).2.2, h1.1, h2.2]
  have hbig :
      centeredVandermonde id (multiIndexNorm n)
          (fun p ↦ w ((blockIndexEquiv n).symm p).1 (σ _ ((blockIndexEquiv n).symm p).2)) =
        (Matrix.of fun p k : Fin (∑ l : Fin r, n l) ↦
          (Complex.exp (Complex.I * (Θ p : ℂ) / 2)) ^
            (-(((∑ l : Fin r, n l : ℕ) : ℤ) - 1) + 2 * (k : ℤ))).det := by
    rw [centeredVandermonde_def]
    exact congrArg Matrix.det rfl
  have hsmall (l : Fin r) :
      centeredVandermonde id (n l) (w l ∘ σ l) =
        (Matrix.of fun a b : Fin (n l) ↦
          (Complex.exp (Complex.I * (θs l a : ℂ) / 2)) ^ (-((n l : ℤ) - 1) + 2 * (b : ℤ))).det :=
    rfl
  have hbig_det := det_halfAngle_vandermonde_eq_norm Θ hΘ_mono hΘ_span
  have hsmall_det (l : Fin r) := det_halfAngle_vandermonde_eq_norm (θs l) (hθ.2 l).monotone
    (fun a b _ ↦ by
      have ha := hθ.1 l (σ l a)
      have hb := hθ.1 l (σ l b)
      linarith [(hab l).1, (hab l).2.2, ha.1, hb.2])
  rw [hbig, hbig_det]
  simp_rw [hsmall, hsmall_det]
  have hZ : (fun p : Fin (∑ l : Fin r, n l) ↦ Complex.exp (Complex.I * (Θ p : ℂ))) =
      fun p ↦ (zs (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 : ℂ) := by
    ext p; dsimp only [zs, Θ]; rw [Circle.coe_exp, mul_comm]
  have hZl (l : Fin r) : (fun a : Fin (n l) ↦ Complex.exp (Complex.I * (θs l a : ℂ))) =
      fun a ↦ (zs l a : ℂ) := by
    ext a; dsimp only [zs]; rw [Circle.coe_exp, mul_comm]
  rw [hZ, vandermondeDiffProd_blockStack (fun j a ↦ (zs j a : ℂ)), norm_mul, Complex.ofReal_mul]
  simp_rw [hZl, norm_prod, Complex.ofReal_prod]
  have hpow_I :
      Complex.I ^ (multiIndexNorm n * (multiIndexNorm n - 1) / 2) *
          ∏ l : Fin r, Complex.I ^ (n l * (n l - 1) / 2) =
        Complex.I ^ angelescoPhaseExp n := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    rfl
  rw [angelescoChordIntegrand_def, ← hpow_I]
  push_cast
  have hsq_prod : (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (zs j a : ℂ))‖ : ℂ) ^ 2) =
      (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (zs j a : ℂ))‖ : ℂ)) *
        (∏ j : Fin r, (‖vandermondeDiffProd (fun a ↦ (zs j a : ℂ))‖ : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun _ _ ↦ sq _
  rw [hsq_prod, Finset.prod_mul_distrib,
    show multiIndexNorm n = ∑ l : Fin r, n l from rfl]
  ring

end Papers.arxiv_2410_12094
