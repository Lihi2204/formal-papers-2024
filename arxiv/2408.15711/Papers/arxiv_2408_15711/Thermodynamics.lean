module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sauvik Sen, "Quantum tunneling driven by
   quintessence and the role of GUP", arXiv:2408.15711 (v1), https://arxiv.org/abs/2408.15711,
   DOI: https://doi.org/10.1007/s10714-025-03440-y. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15711.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Black Hole Thermodynamics, Emission Rate, and Comparative Temperature Profiles

Formalization of the thermodynamic consequences of quantum tunneling for Kiselev quintessence
(`w = -1/3` and `w = -2/3`) and GUP-deformed Schwarzschild black holes:
1. Sound Hawking temperature formulas (`w = -1/3` and GUP, massless and massive).
2. Positivity, massless-vs-massive ordering, monotonicity in black hole mass `M`, GUP remnant
   logarithmic singularity, and the `w = -2/3` mass upper bound.
3. Schwarzschild geometric-optics absorption cross section and spectral energy emission rate,
   including positivity, boundary decay as `Ω → 0⁺` and `Ω → ∞`, and peak existence.
4. Standard-Lean-axiom Case-2 refutations of the printed `w = -2/3` Hawking temperatures and the
   comparative ordering/peak claims for the physical inner-branch (`-`) action.
5. Non-vacuity witness for the combined physical standing hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2408_15711` and are verified
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_15711

open Filter Topology

private lemma hawkingTemp_lt_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    hawkingTemp y < hawkingTemp x := by
  rw [hawkingTemp_def, hawkingTemp_def]
  exact div_lt_div_of_pos_left one_pos (mul_pos two_pos hx) (mul_lt_mul_of_pos_left hxy two_pos)

private lemma hawkingTemp_ne_of_pos_of_neg {x y : ℝ} (hx : 0 < x) (hy : y < 0) :
    hawkingTemp x ≠ hawkingTemp y := by
  rw [hawkingTemp_def, hawkingTemp_def]
  have hpx : 0 < 1 / (2 * x) := div_pos one_pos (mul_pos two_pos hx)
  have hny : 1 / (2 * y) < 0 := div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg two_pos hy)
  exact (lt_trans hny hpx).ne'

private lemma sqrt_sub_sqrt_div_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : 0 < Real.sqrt a + Real.sqrt b) (hc : c ≠ 0) :
    (Real.sqrt a - Real.sqrt b) / c = (a - b) / (c * (Real.sqrt a + Real.sqrt b)) := by
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  field_simp [hsum.ne', hc]
  linear_combination h1 - h2

/-! ### Sound Hawking Temperature Formulas -/

/-- Effective Hawking temperature for massless particles in Kiselev `w = -1 / 3` quintessence. -/
theorem hawkingTemp_masslessOneThird_eq (M Ω α : ℝ) :
    hawkingTemp (imZetaMasslessOneThird M Ω α) =
      (1 - α) ^ 2 / (4 * Real.pi * (M * Ω - Ω ^ 2 / 2)) := by
  have h4 : (4 : ℝ)⁻¹ = 2⁻¹ * 2⁻¹ := by norm_num
  rw [hawkingTemp_def, imZetaMasslessOneThird_def]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, h4]; ring

/-- Effective Hawking temperature for massive particles in Kiselev `w = -1 / 3` quintessence. -/
theorem hawkingTemp_massiveOneThird_eq (M Ω m α : ℝ) :
    hawkingTemp (imZetaMassiveOneThird M Ω m α) =
      (1 - α) ^ 2 / (4 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)) := by
  have h4 : (4 : ℝ)⁻¹ = 2⁻¹ * 2⁻¹ := by norm_num
  rw [hawkingTemp_def, imZetaMassiveOneThird_def]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, h4]; ring

/-- Effective Hawking temperature for massless particles in the GUP-deformed Schwarzschild
spacetime. -/
theorem hawkingTemp_masslessGUP_eq (M Ω β : ℝ) :
    hawkingTemp (imZetaMasslessGUP M Ω β) =
      1 / (2 * Real.pi * ((2 * M - 4 * β) * Ω - Ω ^ 2 - 8 * β * Real.log (|Ω - M| / M))) := by
  rw [hawkingTemp_def, imZetaMasslessGUP_def]; simp only [mul_assoc]

/-- Effective Hawking temperature for massive particles in the GUP-deformed Schwarzschild
spacetime. -/
theorem hawkingTemp_massiveGUP_eq (M Ω m β : ℝ) :
    hawkingTemp (imZetaMassiveGUP M Ω m β) =
      1 / (2 * Real.pi * ((2 * M - 4 * β) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
        8 * β * Real.log (|Ω - M| / |m - M|))) := by
  rw [hawkingTemp_def, imZetaMassiveGUP_def]; simp only [mul_assoc]

/-! ### Positivity, Ordering, and Monotonicity (`w = -1 / 3` and GUP) -/

/-- Positivity of the massless `w = -1 / 3` imaginary tunneling action for `α < 1` and
`0 < Ω < M`. -/
theorem imZetaMasslessOneThird_pos {M Ω α : ℝ} (hα : α < 1) (hΩ : 0 < Ω) (hΩM : Ω < M) :
    0 < imZetaMasslessOneThird M Ω α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hfac : 0 < M * Ω - Ω ^ 2 / 2 := by nlinarith
  rw [imZetaMasslessOneThird_def]; positivity

/-- Positivity of the massive `w = -1 / 3` imaginary tunneling action for `α < 1` and
`0 < m < Ω < M`. -/
theorem imZetaMassiveOneThird_pos {M Ω m α : ℝ} (hα : α < 1) (_hm : 0 < m) (hmΩ : m < Ω)
    (hΩM : Ω < M) : 0 < imZetaMassiveOneThird M Ω m α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hfac : 0 < M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2 := by nlinarith
  rw [imZetaMassiveOneThird_def]; positivity

/-- Positivity of the massless `w = -1 / 3` Hawking temperature for `α < 1` and `0 < Ω < M`. -/
theorem hawkingTemp_masslessOneThird_pos {M Ω α : ℝ} (hα : α < 1) (hΩ : 0 < Ω) (hΩM : Ω < M) :
    0 < hawkingTemp (imZetaMasslessOneThird M Ω α) := by
  rw [hawkingTemp_def]
  exact div_pos one_pos (mul_pos two_pos (imZetaMasslessOneThird_pos hα hΩ hΩM))

/-- Positivity of the massive `w = -1 / 3` Hawking temperature for `α < 1` and
`0 < m < Ω < M`. -/
theorem hawkingTemp_massiveOneThird_pos {M Ω m α : ℝ} (hα : α < 1) (hm : 0 < m) (hmΩ : m < Ω)
    (hΩM : Ω < M) : 0 < hawkingTemp (imZetaMassiveOneThird M Ω m α) := by
  rw [hawkingTemp_def]
  exact div_pos one_pos (mul_pos two_pos (imZetaMassiveOneThird_pos hα hm hmΩ hΩM))

/-- For Kiselev `w = -1 / 3` quintessence, the massless Hawking temperature is strictly less
than the massive Hawking temperature. -/
theorem hawkingTemp_masslessOneThird_lt_massive {M Ω m α : ℝ} (hα : α < 1) (hm : 0 < m)
    (hmΩ : m < Ω) (hΩM : Ω < M) :
    hawkingTemp (imZetaMasslessOneThird M Ω α) < hawkingTemp (imZetaMassiveOneThird M Ω m α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hmM : 0 < M - m / 2 := by linarith
  have hpos : 0 < imZetaMasslessOneThird M Ω α - imZetaMassiveOneThird M Ω m α := by
    rw [imZetaMasslessOneThird_def, imZetaMassiveOneThird_def]
    have heq :
        2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) -
          2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) =
            2 * Real.pi / (1 - α) ^ 2 * (m * (M - m / 2)) := by ring
    rw [heq]; positivity
  exact hawkingTemp_lt_of_lt (imZetaMassiveOneThird_pos hα hm hmΩ hΩM) (sub_pos.mp hpos)

/-- For fixed `Ω > 0` and `α < 1`, the massless `w = -1 / 3` Hawking temperature is strictly
decreasing in the black hole mass `M > Ω`. -/
theorem hawkingTemp_masslessOneThird_strictAntiOn {Ω α : ℝ} (hΩ : 0 < Ω) (hα : α < 1) :
    StrictAntiOn (fun M ↦ hawkingTemp (imZetaMasslessOneThird M Ω α)) (Set.Ioi Ω) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hM : 0 < M₂ - M₁ := sub_pos.mpr hlt
  have hinc : imZetaMasslessOneThird M₁ Ω α < imZetaMasslessOneThird M₂ Ω α := by
    rw [← sub_pos, imZetaMasslessOneThird_def, imZetaMasslessOneThird_def]
    have heq :
        2 * Real.pi / (1 - α) ^ 2 * (M₂ * Ω - Ω ^ 2 / 2) -
          2 * Real.pi / (1 - α) ^ 2 * (M₁ * Ω - Ω ^ 2 / 2) =
            2 * Real.pi / (1 - α) ^ 2 * (Ω * (M₂ - M₁)) := by ring
    rw [heq]; positivity
  exact hawkingTemp_lt_of_lt (imZetaMasslessOneThird_pos hα hΩ hM₁) hinc

/-- For fixed `0 < m < Ω` and `α < 1`, the massive `w = -1 / 3` Hawking temperature is strictly
decreasing in the black hole mass `M > Ω`. -/
theorem hawkingTemp_massiveOneThird_strictAntiOn {Ω m α : ℝ} (hm : 0 < m) (hmΩ : m < Ω)
    (hα : α < 1) :
    StrictAntiOn (fun M ↦ hawkingTemp (imZetaMassiveOneThird M Ω m α)) (Set.Ioi Ω) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hΩm : 0 < Ω - m := sub_pos.mpr hmΩ
  have hM : 0 < M₂ - M₁ := sub_pos.mpr hlt
  have hinc : imZetaMassiveOneThird M₁ Ω m α < imZetaMassiveOneThird M₂ Ω m α := by
    rw [← sub_pos, imZetaMassiveOneThird_def, imZetaMassiveOneThird_def]
    have heq :
        2 * Real.pi / (1 - α) ^ 2 * (M₂ * Ω - Ω ^ 2 / 2 - m * M₂ + m ^ 2 / 2) -
          2 * Real.pi / (1 - α) ^ 2 * (M₁ * Ω - Ω ^ 2 / 2 - m * M₁ + m ^ 2 / 2) =
            2 * Real.pi / (1 - α) ^ 2 * ((Ω - m) * (M₂ - M₁)) := by ring
    rw [heq]; positivity
  exact hawkingTemp_lt_of_lt (imZetaMassiveOneThird_pos hα hm hmΩ hM₁) hinc

private def gupAntideriv (M β x : ℝ) : ℝ :=
  (2 * M - 4 * β) * x - x ^ 2 - 8 * β * Real.log (M - x)

private lemma hasDerivAt_gupAntideriv {M β x : ℝ} (hx : x < M) :
    HasDerivAt (gupAntideriv M β)
      (2 * ((M - x - β) ^ 2 + β * (4 - β)) / (M - x)) x := by
  have hMx : M - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ M - t) (-1) x :=
    ((hasDerivAt_const x M).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ (2 * M - 4 * β) * t) (2 * M - 4 * β) x :=
    ((hasDerivAt_id' x).const_mul (2 * M - 4 * β)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)
  refine ((h1.fun_sub h2).fun_sub ((hlin.log hMx).const_mul (8 * β))).congr_deriv ?_
  field_simp [hMx]; ring

private lemma strictMonoOn_gupAntideriv {M β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    StrictMonoOn (gupAntideriv M β) (Set.Iio M) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio M)
    (fun x hx ↦ (hasDerivAt_gupAntideriv hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Iio] at hx
  have hMx : 0 < M - x := sub_pos.mpr hx
  have hnum : 0 < (M - x - β) ^ 2 + β * (4 - β) := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβpos
    · simpa using sq_pos_of_pos hMx
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hβpos (sub_pos.mpr hβ4))
  rw [(hasDerivAt_gupAntideriv hx).deriv]; positivity

private lemma imZetaMasslessGUP_eq_sub {M Ω β : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) :
    imZetaMasslessGUP M Ω β = Real.pi * (gupAntideriv M β Ω - gupAntideriv M β 0) := by
  have habs : |Ω - M| = M - Ω := by rw [abs_of_neg (sub_neg.mpr hΩM)]; ring
  rw [imZetaMasslessGUP_def, gupAntideriv, gupAntideriv, habs,
    Real.log_div (sub_pos.mpr hΩM).ne' (lt_trans hΩ hΩM).ne', sub_zero]
  ring

private lemma imZetaMassiveGUP_eq_sub {M Ω m β : ℝ} (hmΩ : m < Ω) (hΩM : Ω < M) :
    imZetaMassiveGUP M Ω m β = Real.pi * (gupAntideriv M β Ω - gupAntideriv M β m) := by
  have hmM : m < M := lt_trans hmΩ hΩM
  have habs1 : |Ω - M| = M - Ω := by rw [abs_of_neg (sub_neg.mpr hΩM)]; ring
  have habs2 : |m - M| = M - m := by rw [abs_of_neg (sub_neg.mpr hmM)]; ring
  rw [imZetaMassiveGUP_def, gupAntideriv, gupAntideriv, habs1, habs2,
    Real.log_div (sub_pos.mpr hΩM).ne' (sub_pos.mpr hmM).ne']
  ring

/-- Positivity of the massless GUP-deformed imaginary tunneling action for `0 < Ω < M` and
`0 ≤ β < 4`. -/
theorem imZetaMasslessGUP_pos {M Ω β : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) (hβ0 : 0 ≤ β)
    (hβ4 : β < 4) : 0 < imZetaMasslessGUP M Ω β := by
  rw [imZetaMasslessGUP_eq_sub hΩ hΩM]
  exact mul_pos Real.pi_pos
    (sub_pos.mpr (strictMonoOn_gupAntideriv hβ0 hβ4 (lt_trans hΩ hΩM) hΩM hΩ))

/-- Positivity of the massive GUP-deformed imaginary tunneling action for `0 < m < Ω < M` and
`0 ≤ β < 4`. -/
theorem imZetaMassiveGUP_pos {M Ω m β : ℝ} (_hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) : 0 < imZetaMassiveGUP M Ω m β := by
  rw [imZetaMassiveGUP_eq_sub hmΩ hΩM]
  exact mul_pos Real.pi_pos
    (sub_pos.mpr (strictMonoOn_gupAntideriv hβ0 hβ4 (lt_trans hmΩ hΩM) hΩM hmΩ))

/-- Positivity of the massless GUP-deformed Hawking temperature for `0 < Ω < M` and
`0 ≤ β < 4`. -/
theorem hawkingTemp_masslessGUP_pos {M Ω β : ℝ} (hΩ : 0 < Ω) (hΩM : Ω < M) (hβ0 : 0 ≤ β)
    (hβ4 : β < 4) : 0 < hawkingTemp (imZetaMasslessGUP M Ω β) := by
  rw [hawkingTemp_def]
  exact div_pos one_pos (mul_pos two_pos (imZetaMasslessGUP_pos hΩ hΩM hβ0 hβ4))

/-- Positivity of the massive GUP-deformed Hawking temperature for `0 < m < Ω < M` and
`0 ≤ β < 4`. -/
theorem hawkingTemp_massiveGUP_pos {M Ω m β : ℝ} (hm : 0 < m) (hmΩ : m < Ω) (hΩM : Ω < M)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) : 0 < hawkingTemp (imZetaMassiveGUP M Ω m β) := by
  rw [hawkingTemp_def]
  exact div_pos one_pos (mul_pos two_pos (imZetaMassiveGUP_pos hm hmΩ hΩM hβ0 hβ4))

/-- For the GUP-deformed Schwarzschild black hole, the massless Hawking temperature is strictly
less than the massive Hawking temperature. -/
theorem hawkingTemp_masslessGUP_lt_massive {M Ω m β : ℝ} (hm : 0 < m) (hmΩ : m < Ω)
    (hΩM : Ω < M) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    hawkingTemp (imZetaMasslessGUP M Ω β) < hawkingTemp (imZetaMassiveGUP M Ω m β) := by
  have hΩ : 0 < Ω := lt_trans hm hmΩ
  have hlt := strictMonoOn_gupAntideriv hβ0 hβ4 (lt_trans hΩ hΩM) (lt_trans hmΩ hΩM) hm
  have him : imZetaMassiveGUP M Ω m β < imZetaMasslessGUP M Ω β := by
    rw [← sub_pos, imZetaMasslessGUP_eq_sub hΩ hΩM, imZetaMassiveGUP_eq_sub hmΩ hΩM]
    have heq :
        Real.pi * (gupAntideriv M β Ω - gupAntideriv M β 0) -
          Real.pi * (gupAntideriv M β Ω - gupAntideriv M β m) =
            Real.pi * (gupAntideriv M β m - gupAntideriv M β 0) := by ring
    rw [heq]; exact mul_pos Real.pi_pos (sub_pos.mpr hlt)
  exact hawkingTemp_lt_of_lt (imZetaMassiveGUP_pos hm hmΩ hΩM hβ0 hβ4) him

/-- For fixed `Ω > 0` and `0 ≤ β < 4`, the massless GUP Hawking temperature is strictly
decreasing on `{M | Ω < M ∧ 4 * β < M * (M - Ω)}`. -/
theorem hawkingTemp_masslessGUP_strictAntiOn {Ω β : ℝ} (hΩ : 0 < Ω) (hβ0 : 0 ≤ β)
    (hβ4 : β < 4) :
    StrictAntiOn (fun M ↦ hawkingTemp (imZetaMasslessGUP M Ω β))
      {M | Ω < M ∧ 4 * β < M * (M - Ω)} := by
  let s : Set ℝ := {M | Ω < M ∧ 4 * β < M * (M - Ω)}
  let g : ℝ → ℝ := fun M ↦
    Real.pi * ((2 * M - 4 * β) * Ω - Ω ^ 2 - 8 * β * (Real.log (M - Ω) - Real.log M))
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (continuous_id.mul (continuous_id.sub continuous_const)))
  have hs_ord : s.OrdConnected := ⟨fun M₁ hM₁ _ _ M hM ↦
    ⟨lt_of_lt_of_le hM₁.1 hM.1, lt_of_lt_of_le hM₁.2 (mul_le_mul hM.1 (sub_le_sub_right hM.1 Ω)
      (sub_pos.mpr hM₁.1).le (lt_of_lt_of_le (lt_trans hΩ hM₁.1) hM.1).le)⟩⟩
  have hderiv :
      ∀ M ∈ s, HasDerivAt g (Real.pi * (2 * Ω * (M * (M - Ω) - 4 * β) / (M * (M - Ω)))) M := by
    intro M hM
    have hM0 : M ≠ 0 := (lt_trans hΩ hM.1).ne'
    have hMΩ0 : M - Ω ≠ 0 := (sub_pos.mpr hM.1).ne'
    have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (x - Ω)) (1 / (M - Ω)) M :=
      (((hasDerivAt_id' M).fun_sub (hasDerivAt_const M Ω)).congr_deriv (by ring)).log hMΩ0
    have hlog2 : HasDerivAt Real.log (1 / M) M := by simpa using Real.hasDerivAt_log hM0
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 4 * β) 2 M :=
      (((hasDerivAt_id' M).const_mul 2).fun_sub (hasDerivAt_const M (4 * β))).congr_deriv
        (by ring)
    have hlin : HasDerivAt (fun x : ℝ ↦ (2 * x - 4 * β) * Ω - Ω ^ 2) (2 * Ω) M :=
      ((h1.mul_const Ω).fun_sub (hasDerivAt_const M (Ω ^ 2))).congr_deriv (by ring)
    refine ((hlin.fun_sub ((hlog1.fun_sub hlog2).const_mul (8 * β))).const_mul
      Real.pi).congr_deriv ?_
    field_simp [hM0, hMΩ0]; ring
  have hg_mono : StrictMonoOn g s := by
    refine strictMonoOn_of_deriv_pos hs_ord.convex
      (fun M hM ↦ (hderiv M hM).continuousAt.continuousWithinAt) (fun M hM ↦ ?_)
    rw [hs_open.interior_eq] at hM
    have hM0 : 0 < M := lt_trans hΩ hM.1
    have hMΩ0 : 0 < M - Ω := sub_pos.mpr hM.1
    have hnum : 0 < M * (M - Ω) - 4 * β := sub_pos.mpr hM.2
    rw [(hderiv M hM).deriv]; positivity
  have heq : Set.EqOn g (fun M ↦ imZetaMasslessGUP M Ω β) s := by
    intro M hM
    have habs : |Ω - M| = M - Ω := by rw [abs_of_neg (sub_neg.mpr hM.1)]; ring
    dsimp only [g]
    rw [imZetaMasslessGUP_def, habs, Real.log_div (sub_pos.mpr hM.1).ne' (lt_trans hΩ hM.1).ne']
  intro M₁ hM₁ M₂ hM₂ hlt
  exact hawkingTemp_lt_of_lt (imZetaMasslessGUP_pos hΩ hM₁.1 hβ0 hβ4)
    ((hg_mono.congr heq) hM₁ hM₂ hlt)

/-- For `0 < α < 1` and `0 < Ω < M`, the massless `w = -1 / 3` Hawking temperature is strictly
less than the massless `β = 0` GUP (Schwarzschild) Hawking temperature. -/
theorem hawkingTemp_masslessOneThird_lt_masslessGUP_zero_beta {M Ω α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hΩ : 0 < Ω) (hΩM : Ω < M) :
    hawkingTemp (imZetaMasslessOneThird M Ω α) < hawkingTemp (imZetaMasslessGUP M Ω 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hbase : 0 < 2 * Real.pi * (M * Ω - Ω ^ 2 / 2) := by
    have : M * Ω - Ω ^ 2 / 2 = Ω * (M - Ω / 2) := by ring
    rw [this]; exact mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hΩ (by linarith))
  have him : imZetaMasslessGUP M Ω 0 < imZetaMasslessOneThird M Ω α := by
    rw [imZetaMasslessGUP_def, imZetaMasslessOneThird_def]
    have hdiv : 1 < 1 / (1 - α) ^ 2 := one_lt_one_div (sq_pos_of_pos h1α) (by nlinarith)
    have heq1 :
        Real.pi * ((2 * M - 4 * 0) * Ω - Ω ^ 2 - 8 * 0 * Real.log (|Ω - M| / M)) =
          1 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2)) := by ring
    have heq2 :
        2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) =
          (1 / (1 - α) ^ 2) * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2)) := by ring
    rw [heq1, heq2]; exact mul_lt_mul_of_pos_right hdiv hbase
  exact hawkingTemp_lt_of_lt (imZetaMasslessGUP_pos hΩ hΩM le_rfl (by norm_num)) him

/-- As the black hole mass approaches the emitted energy `Ω > 0` from above, the GUP
logarithmic term diverges to `-∞` (remnant singularity). -/
theorem tendsto_log_gup_at_remnant {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun M ↦ Real.log (|Ω - M| / M)) (𝓝[>] Ω) atBot := by
  have hcont : ContinuousAt (fun M : ℝ ↦ |Ω - M| / M) Ω :=
    ((continuous_const.sub continuous_id).abs).continuousAt.div continuousAt_id hΩ.ne'
  have htend0 : Tendsto (fun M : ℝ ↦ |Ω - M| / M) (𝓝[>] Ω) (𝓝 0) := by
    simpa [abs_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ M in 𝓝[>] Ω, |Ω - M| / M ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with M hM
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hM))) (lt_trans hΩ hM)
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨htend0, hpos⟩)

/-- Mass upper bound `M ≤ 1 / (8 α)` for Kiselev `w = -2 / 3` quintessence (`α > 0`). -/
theorem mass_upper_bound_twoThirds_iff {M α : ℝ} (_hM : 0 < M) (hα : 0 < α) :
    0 ≤ 1 - 8 * α * M ↔ M ≤ 1 / (8 * α) := by
  have h8α : 0 < 8 * α := by positivity
  rw [sub_nonneg, mul_comm (8 * α) M]
  exact (le_div_iff₀ h8α).symm.trans (by simp [one_div])

/-! ### Energy Emission Rate -/

/-- Limiting geometric-optics absorption cross section `σ_lim = 27 π M ^ 2` for a
Schwarzschild black hole. -/
theorem absorptionCrossSection_schwarzschild (M : ℝ) :
    absorptionCrossSection (shadowRadiusSchwarzschild M) = 27 * Real.pi * M ^ 2 := by
  rw [absorptionCrossSection_def, shadowRadiusSchwarzschild_def]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    Real.pi * (3 * Real.sqrt 3 * M) ^ 2 = Real.pi * (9 * Real.sqrt 3 ^ 2 * M ^ 2) := by ring
    _ = 27 * Real.pi * M ^ 2 := by rw [h3]; ring

/-- Spectral black hole energy emission rate using the Schwarzschild shadow radius. -/
theorem energyEmissionRate_schwarzschild_eq (Ω TH M : ℝ) :
    energyEmissionRate Ω TH (shadowRadiusSchwarzschild M) =
      54 * Real.pi ^ 3 * M ^ 2 * Ω ^ 3 / (Real.exp (Ω / TH) - 1) := by
  rw [energyEmissionRate_def, absorptionCrossSection_schwarzschild]; ring

/-- Positivity of the Schwarzschild energy emission rate for `Ω > 0`, `TH > 0`, and
`M > 0`. -/
theorem energyEmissionRate_pos {Ω TH M : ℝ} (hΩ : 0 < Ω) (hTH : 0 < TH) (hM : 0 < M) :
    0 < energyEmissionRate Ω TH (shadowRadiusSchwarzschild M) := by
  rw [energyEmissionRate_schwarzschild_eq]
  have hden : 0 < Real.exp (Ω / TH) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hΩ hTH))
  positivity

/-- The Schwarzschild energy emission rate tends to `0` as `Ω → 0⁺`. -/
theorem energyEmissionRate_tendsto_zero_right {TH M : ℝ} (hTH : 0 < TH) :
    Tendsto (fun Ω ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M)) (𝓝[>] 0) (𝓝 0) := by
  have hderiv : HasDerivAt (fun Ω : ℝ ↦ Real.exp (Ω / TH)) (1 / TH) 0 := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id (0 : ℝ)).div_const TH).exp
  have hslope :
      Tendsto (fun Ω : ℝ ↦ (Real.exp (Ω / TH) - 1) / Ω) (𝓝[>] 0) (𝓝 (1 / TH)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
    simpa [slope_def_field, div_eq_mul_inv, mul_comm] using
      hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
  have hinv : Tendsto (fun Ω : ℝ ↦ Ω / (Real.exp (Ω / TH) - 1)) (𝓝[>] 0) (𝓝 TH) := by
    simpa using (hslope.inv₀ (one_div_ne_zero hTH.ne')).congr (fun Ω ↦ inv_div _ _)
  have hsq : Tendsto (fun Ω : ℝ ↦ 54 * Real.pi ^ 3 * M ^ 2 * Ω ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun Ω : ℝ ↦ 54 * Real.pi ^ 3 * M ^ 2 * Ω ^ 2) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq :
      (fun Ω : ℝ ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M)) =ᶠ[𝓝[>] 0]
        fun Ω ↦ (54 * Real.pi ^ 3 * M ^ 2 * Ω ^ 2) * (Ω / (Real.exp (Ω / TH) - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with Ω _
    rw [energyEmissionRate_schwarzschild_eq]; ring
  simpa using (hsq.mul hinv).congr' heq.symm

/-- The Schwarzschild energy emission rate tends to `0` as `Ω → ∞`. -/
theorem energyEmissionRate_tendsto_zero_atTop {TH M : ℝ} (hTH : 0 < TH) :
    Tendsto (fun Ω ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M)) atTop (𝓝 0) := by
  have hu : Tendsto (fun Ω : ℝ ↦ Ω / TH) atTop atTop := tendsto_id.atTop_div_const hTH
  have hnum : Tendsto (fun Ω : ℝ ↦ (Ω / TH) ^ 3 * Real.exp (-(Ω / TH))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hu
  have hexp_neg : Tendsto (fun Ω : ℝ ↦ Real.exp (-(Ω / TH))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  have hden : Tendsto (fun Ω : ℝ ↦ (1 - Real.exp (-(Ω / TH)))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hexp_neg).inv₀ (by norm_num)
  have heq :
      (fun Ω : ℝ ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M)) =ᶠ[atTop]
        fun Ω : ℝ ↦
          (54 * Real.pi ^ 3 * M ^ 2 * TH ^ 3) *
            ((Ω / TH) ^ 3 * Real.exp (-(Ω / TH))) * (1 - Real.exp (-(Ω / TH)))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω _
    rw [energyEmissionRate_schwarzschild_eq, Real.exp_neg]
    have hexp : Real.exp (Ω / TH) ≠ 0 := Real.exp_ne_zero _
    field_simp [hTH.ne', hexp]
  simpa using (((tendsto_const_nhds.mul hnum).mul hden)).congr' heq.symm

/-- Existence of a global peak frequency `Ω₀ > 0` for the Schwarzschild energy emission rate. -/
theorem energyEmissionRate_exists_max {TH M : ℝ} (hTH : 0 < TH) (hM : 0 < M) :
    ∃ Ω₀ ∈ Set.Ioi (0 : ℝ), ∀ Ω ∈ Set.Ioi (0 : ℝ),
      energyEmissionRate Ω TH (shadowRadiusSchwarzschild M) ≤
        energyEmissionRate Ω₀ TH (shadowRadiusSchwarzschild M) := by
  let f : ℝ → ℝ := fun Ω ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M)
  have hy₀ : 0 < f TH := energyEmissionRate_pos hTH hTH hM
  rcases Metric.mem_nhdsWithin_iff.mp
      ((energyEmissionRate_tendsto_zero_right (M := M) hTH).eventually (Iio_mem_nhds hy₀)) with
    ⟨δ, hδ0, hδ⟩
  rcases eventually_atTop.mp
      ((energyEmissionRate_tendsto_zero_atTop (M := M) hTH).eventually (Iio_mem_nhds hy₀)) with
    ⟨B, hB⟩
  let a : ℝ := min (δ / 2) TH
  let b : ℝ := max B (TH + 1)
  have ha0 : 0 < a := lt_min (half_pos hδ0) hTH
  have haTH : a ≤ TH := min_le_right _ _
  have hTHb : TH ≤ b := le_trans (by linarith) (le_max_right B (TH + 1))
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro Ω hΩ
    have hden : Real.exp (Ω / TH) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (lt_of_lt_of_le ha0 hΩ.1) hTH))).ne'
    have heq : f = fun x ↦ 54 * Real.pi ^ 3 * M ^ 2 * x ^ 3 / (Real.exp (x / TH) - 1) := by
      ext x; exact energyEmissionRate_schwarzschild_eq x TH M
    rw [heq]
    have hc : ContinuousAt (fun x : ℝ ↦ 54 * Real.pi ^ 3 * M ^ 2 * x ^ 3) Ω := by fun_prop
    have hd : ContinuousAt (fun x : ℝ ↦ Real.exp (x / TH) - 1) Ω := by fun_prop
    exact (hc.div hd hden).continuousWithinAt
  rcases isCompact_Icc.exists_isMaxOn ⟨TH, haTH, hTHb⟩ hf_cont with ⟨Ω₀, hΩ₀_mem, hΩ₀_max⟩
  refine ⟨Ω₀, lt_of_lt_of_le ha0 hΩ₀_mem.1, fun Ω hΩ ↦ ?_⟩
  have hTH_le : f TH ≤ f Ω₀ := hΩ₀_max ⟨haTH, hTHb⟩
  rcases lt_or_ge Ω a with hΩa | haΩ
  · have hdist : Ω ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hΩ]
      exact lt_of_lt_of_le hΩa (le_trans (min_le_left _ _) (by linarith))
    exact le_trans (le_of_lt (hδ ⟨hdist, hΩ⟩)) hTH_le
  · rcases le_or_gt Ω b with hΩb | hbΩ
    · exact hΩ₀_max ⟨haΩ, hΩb⟩
    · exact le_trans (le_of_lt (hB Ω (le_trans (le_max_left B (TH + 1)) hbΩ.le))) hTH_le

/-! ### Case-2 Refutations (`Table-1` `w = -2 / 3` and `Fig2`) -/

/-- Case-2 refutation: the printed massless `w = -2 / 3` Hawking temperature in `Table-1`
disagrees with the true outer-branch (`+`) contour temperature across the entire physical
domain. -/
theorem hawkingTemp_twoThirds_massless_table_ne_truePlus {M Ω α : ℝ} (hα : 0 < α)
    (hΩ : 0 < Ω) (_hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    hawkingTemp (imZetaMasslessTwoThirdsClaimed M Ω α) ≠
      hawkingTemp (imZetaMasslessTwoThirdsTruePlus M Ω α) := by
  have hsqrt : Real.sqrt (1 - 8 * α * M) < Real.sqrt (1 - 8 * α * (M - Ω)) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hdisc) (by nlinarith)
  have hsum :
      0 < Ω + (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * M)) / (4 * α) :=
    add_pos hΩ (div_pos (sub_pos.mpr hsqrt) (by positivity))
  have hpos : 0 < imZetaMasslessTwoThirdsClaimed M Ω α := by
    rw [imZetaMasslessTwoThirdsClaimed_def]; positivity
  have hneg : imZetaMasslessTwoThirdsTruePlus M Ω α < 0 := by
    rw [imZetaMasslessTwoThirdsTruePlus_def]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hsum
  exact hawkingTemp_ne_of_pos_of_neg hpos hneg

/-- Case-2 refutation: the printed massive `w = -2 / 3` Hawking temperature in `Table-1`
disagrees with the true outer-branch (`+`) contour temperature across the entire physical
domain. -/
theorem hawkingTemp_twoThirds_massive_table_ne_truePlus {M Ω m α : ℝ} (hα : 0 < α)
    (hm : 0 < m) (hmΩ : m < Ω) (_hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    hawkingTemp (imZetaMassiveTwoThirdsClaimed M Ω m α) ≠
      hawkingTemp (imZetaMassiveTwoThirdsTruePlus M Ω m α) := by
  have hsqrt : Real.sqrt (1 - 8 * α * (M - m)) < Real.sqrt (1 - 8 * α * (M - Ω)) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hsum :
      0 < (Ω - m) +
        (Real.sqrt (1 - 8 * α * (M - Ω)) - Real.sqrt (1 - 8 * α * (M - m))) / (4 * α) :=
    add_pos (sub_pos.mpr hmΩ) (div_pos (sub_pos.mpr hsqrt) (by positivity))
  have hpos : 0 < imZetaMassiveTwoThirdsClaimed M Ω m α := by
    rw [imZetaMassiveTwoThirdsClaimed_def]
    have hfac : 0 < (1 + α * m ^ 2) / 2 := by positivity
    positivity
  have hneg : imZetaMassiveTwoThirdsTruePlus M Ω m α < 0 := by
    rw [imZetaMassiveTwoThirdsTruePlus_def]
    exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (div_pos Real.pi_pos (by positivity))) hsum
  exact hawkingTemp_ne_of_pos_of_neg hpos hneg

/-- Case-2 refutation of the `Fig2a` ordering claim: at `(M, Ω, α) = (1/10, 1/1000, 1/4)`,
the true physical inner-branch (`-`) `w = -2 / 3` Hawking temperature exceeds the `w = -1 / 3`
Hawking temperature. -/
theorem fig2a_ordering_refuted_for_trueMinus :
    let M : ℝ := 1 / 10
    let Ω : ℝ := 1 / 1000
    let α : ℝ := 1 / 4
    hawkingTemp (imZetaMasslessOneThird M Ω α) <
      hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) := by
  intro M Ω α
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * M)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num [M, Ω, α])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num [M, α])
  have hs1_lt : s1 < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, Ω, α]
  have hs2_lt : s2 < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, α]
  have hs2_gt : (89 / 100 : ℝ) < s2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num [M, α]
  have hs2_le_s1 : s2 ≤ s1 := Real.sqrt_le_sqrt (by norm_num [M, Ω, α])
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hdiff_eq : (s1 - s2) / (4 * α) = (1 / 500 : ℝ) * (1 / (s1 + s2)) := by
    have h := sqrt_sub_sqrt_div_eq (a := 1 - 8 * α * (M - Ω)) (b := 1 - 8 * α * M) (c := 4 * α)
      (by norm_num [M, Ω, α]) (by norm_num [M, α]) hsum_pos (by norm_num [α])
    have heval : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * M) = 1 / 500 := by norm_num [M, Ω, α]
    have h4α : 4 * α = 1 := by norm_num [α]
    rw [h, heval, h4α, one_mul, div_eq_mul_one_div]
  have hdiff_gt : (1 / 1000 : ℝ) < (s1 - s2) / (4 * α) := by
    have hinv : (1 / 2 : ℝ) < 1 / (s1 + s2) :=
      div_lt_div_of_pos_left one_pos hsum_pos (by linarith)
    rw [hdiff_eq]; linarith
  have hdiff_lt : (s1 - s2) / (4 * α) < 1 / 890 := by
    have hinv : 1 / (s1 + s2) < 50 / 89 := by
      have h1 : 1 / (s1 + s2) < 1 / (89 / 50 : ℝ) :=
        div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
      linarith
    rw [hdiff_eq]; linarith
  have him_pos : 0 < imZetaMasslessTwoThirdsTrueMinus M Ω α := by
    rw [imZetaMasslessTwoThirdsTrueMinus_def]
    change 0 < Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α))
    have h1 : 0 < -Ω + (s1 - s2) / (4 * α) := by dsimp [Ω] at hdiff_gt ⊢; linarith
    exact mul_pos (div_pos Real.pi_pos (by norm_num [α])) h1
  have him_lt : imZetaMasslessTwoThirdsTrueMinus M Ω α < imZetaMasslessOneThird M Ω α := by
    rw [imZetaMasslessTwoThirdsTrueMinus_def, imZetaMasslessOneThird_def]
    change Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α)) <
      2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2)
    have heq1 : Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α)) =
        2 * Real.pi * (-1 / 1000 + (s1 - s2) / (4 * α)) := by dsimp [Ω, α]; ring
    have heq2 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) =
        Real.pi * (398 / 1125000) := by dsimp [M, Ω, α]; ring
    rw [heq1, heq2]; nlinarith [Real.pi_pos]
  exact hawkingTemp_lt_of_lt him_pos him_lt

/-- Case-2 refutation of the `Fig2b` intermediate-mass peak claim: at
`(M, Ω, α) = (7/10, 1/1000, 1/10)`, the true physical inner-branch (`-`) `w = -2 / 3` Hawking
temperature lies strictly below both the `w = -1 / 3` and GUP (`β = 0`) temperatures. -/
theorem fig2b_peak_refuted_for_trueMinus :
    let M : ℝ := 7 / 10
    let Ω : ℝ := 1 / 1000
    let α : ℝ := 1 / 10
    hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) <
        hawkingTemp (imZetaMasslessOneThird M Ω α) ∧
      hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) <
        hawkingTemp (imZetaMasslessGUP M Ω 0) := by
  intro M Ω α
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * M)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num [M, Ω, α])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num [M, α])
  have hs1_lt : s1 < 2 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, Ω, α]
  have hs2_lt : s2 < 2 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, α]
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hdiff_eq : (s1 - s2) / (4 * α) = (1 / 500 : ℝ) * (1 / (s1 + s2)) := by
    have h := sqrt_sub_sqrt_div_eq (a := 1 - 8 * α * (M - Ω)) (b := 1 - 8 * α * M) (c := 4 * α)
      (by norm_num [M, Ω, α]) (by norm_num [M, α]) hsum_pos (by norm_num [α])
    have heval : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * M) = 1 / 1250 := by norm_num [M, Ω, α]
    have h4α : 4 * α = 2 / 5 := by norm_num [α]
    rw [h, heval, h4α, ← div_div]; simp only [div_eq_mul_inv]; ring
  have hdiff_gt : (3 / 2000 : ℝ) < (s1 - s2) / (4 * α) := by
    have hinv : (3 / 4 : ℝ) < 1 / (s1 + s2) := by
      have h1 : 1 / (4 / 3 : ℝ) < 1 / (s1 + s2) :=
        div_lt_div_of_pos_left one_pos hsum_pos (by linarith)
      linarith
    rw [hdiff_eq]; linarith
  have him_gt : imZetaMasslessOneThird M Ω α < imZetaMasslessTwoThirdsTrueMinus M Ω α := by
    rw [imZetaMasslessOneThird_def, imZetaMasslessTwoThirdsTrueMinus_def]
    change 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) <
      Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α))
    have heq1 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) =
        Real.pi * (1399 / 810000) := by dsimp [M, Ω, α]; ring
    have heq2 : Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α)) =
        5 * Real.pi * (-1 / 1000 + (s1 - s2) / (4 * α)) := by dsimp [Ω, α]; ring
    rw [heq1, heq2]; nlinarith [Real.pi_pos]
  have h13_pos : 0 < imZetaMasslessOneThird M Ω α :=
    imZetaMasslessOneThird_pos (by norm_num [α]) (by norm_num [Ω]) (by norm_num [M, Ω])
  have hlt13 : hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) <
      hawkingTemp (imZetaMasslessOneThird M Ω α) := hawkingTemp_lt_of_lt h13_pos him_gt
  have hlt_gup : hawkingTemp (imZetaMasslessOneThird M Ω α) <
      hawkingTemp (imZetaMasslessGUP M Ω 0) :=
    hawkingTemp_masslessOneThird_lt_masslessGUP_zero_beta (by norm_num [α]) (by norm_num [α])
      (by norm_num [Ω]) (by norm_num [M, Ω])
  exact ⟨hlt13, lt_trans hlt13 hlt_gup⟩

/-! ### Physical Inner-Branch `w = -2 / 3` Temperatures, `Fig3`, and `Fig4` Refutations -/

/-- Positivity of the true inner-branch (`-`) massless `w = -2 / 3` imaginary action for `α > 0`,
`0 < Ω < M`, and `8 α M ≤ 1`. -/
theorem imZetaMasslessTwoThirdsTrueMinus_pos {M Ω α : ℝ} (hα : 0 < α) (hΩ : 0 < Ω) (hΩM : Ω < M)
    (hdisc : 8 * α * M ≤ 1) : 0 < imZetaMasslessTwoThirdsTrueMinus M Ω α := by
  have hdiscM : 0 ≤ 1 - 8 * α * M := sub_nonneg.mpr hdisc
  have hdiscMΩ : 0 < 1 - 8 * α * (M - Ω) := by nlinarith
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * M)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hdiscMΩ
  have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs1_lt : s1 < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < 8 * α * (M - Ω) := mul_pos (mul_pos (by norm_num) hα) (sub_pos.mpr hΩM)
    linarith
  have hs2_lt : s2 < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have hM0 : 0 < M := lt_trans hΩ hΩM
    have : 0 < 8 * α * M := by positivity
    linarith
  have hsum_pos : 0 < s1 + s2 := add_pos_of_pos_of_nonneg hs1_pos hs2_nn
  have hq : (s1 - s2) / (4 * α) = 2 * Ω / (s1 + s2) := by
    have h := sqrt_sub_sqrt_div_eq hdiscMΩ.le hdiscM hsum_pos (by positivity : 4 * α ≠ 0)
    have hnum : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * M) = 8 * α * Ω := by ring
    rw [h, hnum]
    field_simp [hα.ne', hsum_pos.ne']
    ring
  have hgt : Ω < (s1 - s2) / (4 * α) := by
    rw [hq, lt_div_iff₀ hsum_pos]
    nlinarith
  have hpos : 0 < -Ω + (s1 - s2) / (4 * α) := by linarith
  rw [imZetaMasslessTwoThirdsTrueMinus_def]
  exact mul_pos (div_pos Real.pi_pos (by positivity)) hpos

/-- Positivity of the true inner-branch (`-`) massive `w = -2 / 3` imaginary action for `α > 0`,
`0 < m < Ω < M`, and `8 α M ≤ 1`. -/
theorem imZetaMassiveTwoThirdsTrueMinus_pos {M Ω m α : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmΩ : m < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    0 < imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
  have hdiscMΩ : 0 < 1 - 8 * α * (M - Ω) := by nlinarith
  have hdiscMm : 0 < 1 - 8 * α * (M - m) := by nlinarith
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * (M - m))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hdiscMΩ
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hdiscMm
  have hs1_lt : s1 < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hs2_lt : s2 < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hq : (s1 - s2) / (4 * α) = 2 * (Ω - m) / (s1 + s2) := by
    have h := sqrt_sub_sqrt_div_eq hdiscMΩ.le hdiscMm.le hsum_pos (by positivity : 4 * α ≠ 0)
    have hnum : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * (M - m)) = 8 * α * (Ω - m) := by ring
    rw [h, hnum]
    field_simp [hα.ne', hsum_pos.ne']
    ring
  have hgt : Ω - m < (s1 - s2) / (4 * α) := by
    rw [hq, lt_div_iff₀ hsum_pos]
    nlinarith [sub_pos.mpr hmΩ]
  have hpos : 0 < -(Ω - m) + (s1 - s2) / (4 * α) := by linarith
  rw [imZetaMassiveTwoThirdsTrueMinus_def]
  exact mul_pos (div_pos Real.pi_pos (by positivity)) hpos

/-- For the repaired inner-branch (`-`) `w = -2 / 3` Hawking temperature, the massless
temperature remains strictly less than the massive temperature when `0 < m < Ω < M`, `α > 0`, and
`8 α M ≤ 1`. -/
theorem hawkingTemp_masslessTwoThirdsTrueMinus_lt_massive {M Ω m α : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmΩ : m < Ω) (hΩM : Ω < M) (hdisc : 8 * α * M ≤ 1) :
    hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) <
      hawkingTemp (imZetaMassiveTwoThirdsTrueMinus M Ω m α) := by
  have hmM : m < M := lt_trans hmΩ hΩM
  have hpos :
      0 < imZetaMasslessTwoThirdsTrueMinus M Ω α - imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
    have heq :
        imZetaMasslessTwoThirdsTrueMinus M Ω α - imZetaMassiveTwoThirdsTrueMinus M Ω m α =
          imZetaMasslessTwoThirdsTrueMinus M m α := by
      rw [imZetaMasslessTwoThirdsTrueMinus_def, imZetaMassiveTwoThirdsTrueMinus_def,
        imZetaMasslessTwoThirdsTrueMinus_def]
      ring
    rw [heq]
    exact imZetaMasslessTwoThirdsTrueMinus_pos hα hm hmM hdisc
  exact hawkingTemp_lt_of_lt (imZetaMassiveTwoThirdsTrueMinus_pos hα hm hmΩ hΩM hdisc)
    (sub_pos.mp hpos)

/-- Case-2 refutation: at `(M, Ω, α) = (16 / 25, 7 / 25, 1 / 8)`, the printed massless
`w = -2 / 3` Hawking temperature in `Table-1` differs from the true inner-branch (`-`) Hawking
temperature. -/
theorem hawkingTemp_twoThirds_massless_table_ne_trueMinus_witness :
    hawkingTemp (imZetaMasslessTwoThirdsClaimed (16 / 25) (7 / 25) (1 / 8)) ≠
      hawkingTemp (imZetaMasslessTwoThirdsTrueMinus (16 / 25) (7 / 25) (1 / 8)) := by
  have hs1 : Real.sqrt (1 - 8 * (1 / 8) * (16 / 25 - 7 / 25)) = 4 / 5 := by
    rw [show (1 - 8 * (1 / 8) * (16 / 25 - 7 / 25) : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - 8 * (1 / 8) * (16 / 25)) = 3 / 5 := by
    rw [show (1 - 8 * (1 / 8) * (16 / 25) : ℝ) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc : imZetaMasslessTwoThirdsClaimed (16 / 25) (7 / 25) (1 / 8) = 17 / 50 * Real.pi := by
    rw [imZetaMasslessTwoThirdsClaimed_def, hs1, hs2]; ring
  have ht : imZetaMasslessTwoThirdsTrueMinus (16 / 25) (7 / 25) (1 / 8) = 24 / 50 * Real.pi := by
    rw [imZetaMasslessTwoThirdsTrueMinus_def, hs1, hs2]; ring
  have hlt : imZetaMasslessTwoThirdsClaimed (16 / 25) (7 / 25) (1 / 8) <
      imZetaMasslessTwoThirdsTrueMinus (16 / 25) (7 / 25) (1 / 8) := by
    rw [hc, ht]; linarith [Real.pi_pos]
  have hpos : 0 < imZetaMasslessTwoThirdsClaimed (16 / 25) (7 / 25) (1 / 8) := by
    rw [hc]; positivity
  exact (hawkingTemp_lt_of_lt hpos hlt).ne'

/-- Case-2 refutation: at `(M, Ω, m, α) = (1, 31 / 50, 7 / 25, 1 / 16)`, the printed massive
`w = -2 / 3` Hawking temperature in `Table-1` differs from the true inner-branch (`-`) Hawking
temperature. -/
theorem hawkingTemp_twoThirds_massive_table_ne_trueMinus_witness :
    hawkingTemp (imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16)) ≠
      hawkingTemp (imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16)) := by
  have hs1 : Real.sqrt (1 - 8 * (1 / 16) * (1 - 31 / 50)) = 9 / 10 := by
    rw [show (1 - 8 * (1 / 16) * (1 - 31 / 50) : ℝ) = (9 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - 8 * (1 / 16) * (1 - 7 / 25)) = 4 / 5 := by
    rw [show (1 - 8 * (1 / 16) * (1 - 7 / 25) : ℝ) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc : imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16) =
      371813 / 2000000 * Real.pi := by
    rw [imZetaMassiveTwoThirdsClaimed_def, hs1, hs2]; ring
  have ht : imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16) =
      12 / 25 * Real.pi := by
    rw [imZetaMassiveTwoThirdsTrueMinus_def, hs1, hs2]; ring
  have hlt : imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16) <
      imZetaMassiveTwoThirdsTrueMinus 1 (31 / 50) (7 / 25) (1 / 16) := by
    rw [hc, ht]; linarith [Real.pi_pos]
  have hpos : 0 < imZetaMassiveTwoThirdsClaimed 1 (31 / 50) (7 / 25) (1 / 16) := by
    rw [hc]; positivity
  exact (hawkingTemp_lt_of_lt hpos hlt).ne'

/-- Case-2 refutation of the `Fig3a` massive ordering claim: at
`(M, Ω, m, α) = (1/10, 1/1000, 1/10000, 1/4)`, the true physical inner-branch (`-`) `w = -2 / 3`
massive Hawking temperature exceeds the `w = -1 / 3` massive Hawking temperature. -/
theorem fig3a_ordering_refuted_for_trueMinus :
    let M : ℝ := 1 / 10
    let Ω : ℝ := 1 / 1000
    let m : ℝ := 1 / 10000
    let α : ℝ := 1 / 4
    hawkingTemp (imZetaMassiveOneThird M Ω m α) <
      hawkingTemp (imZetaMassiveTwoThirdsTrueMinus M Ω m α) := by
  intro M Ω m α
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * (M - m))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num [M, Ω, α])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num [M, m, α])
  have hs1_gt : (89 / 100 : ℝ) < s1 := by rw [Real.lt_sqrt (by norm_num)]; norm_num [M, Ω, α]
  have hs2_gt : (89 / 100 : ℝ) < s2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num [M, m, α]
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hdiff_eq : (s1 - s2) / (4 * α) = (9 / 5000 : ℝ) * (1 / (s1 + s2)) := by
    have h := sqrt_sub_sqrt_div_eq (a := 1 - 8 * α * (M - Ω)) (b := 1 - 8 * α * (M - m))
      (c := 4 * α) (by norm_num [M, Ω, α]) (by norm_num [M, m, α]) hsum_pos (by norm_num [α])
    have heval : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * (M - m)) = 9 / 5000 := by
      norm_num [M, Ω, m, α]
    have h4α : 4 * α = 1 := by norm_num [α]
    rw [h, heval, h4α, one_mul, div_eq_mul_one_div]
  have hdiff_lt : (s1 - s2) / (4 * α) < 9 / 8900 := by
    have hinv : 1 / (s1 + s2) < 50 / 89 := by
      have h1 : 1 / (s1 + s2) < 1 / (89 / 50 : ℝ) :=
        div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
      linarith
    rw [hdiff_eq]; linarith
  have him_pos : 0 < imZetaMassiveTwoThirdsTrueMinus M Ω m α :=
    imZetaMassiveTwoThirdsTrueMinus_pos (by norm_num [α]) (by norm_num [m]) (by norm_num [m, Ω])
      (by norm_num [M, Ω]) (by norm_num [M, α])
  have him_lt : imZetaMassiveTwoThirdsTrueMinus M Ω m α < imZetaMassiveOneThird M Ω m α := by
    rw [imZetaMassiveTwoThirdsTrueMinus_def, imZetaMassiveOneThird_def]
    change Real.pi / (2 * α) * (-(Ω - m) + (s1 - s2) / (4 * α)) <
      2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)
    have heq1 : Real.pi / (2 * α) * (-(Ω - m) + (s1 - s2) / (4 * α)) =
        2 * Real.pi * (-9 / 10000 + (s1 - s2) / (4 * α)) := by dsimp [Ω, m, α]; ring
    have heq2 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) =
        Real.pi * (17901 / 56250000) := by dsimp [M, Ω, m, α]; ring
    rw [heq1, heq2]; nlinarith [Real.pi_pos]
  exact hawkingTemp_lt_of_lt him_pos him_lt

/-- Case-2 refutation of the `Fig3b` intermediate-mass peak claim: at
`(M, Ω, m, α) = (7/10, 1/1000, 1/10000, 1/10)`, the true physical inner-branch (`-`) `w = -2 / 3`
massive Hawking temperature lies strictly below both the `w = -1 / 3` and GUP (`β = 0`) massive
temperatures. -/
theorem fig3b_peak_refuted_for_trueMinus :
    let M : ℝ := 7 / 10
    let Ω : ℝ := 1 / 1000
    let m : ℝ := 1 / 10000
    let α : ℝ := 1 / 10
    hawkingTemp (imZetaMassiveTwoThirdsTrueMinus M Ω m α) <
        hawkingTemp (imZetaMassiveOneThird M Ω m α) ∧
      hawkingTemp (imZetaMassiveTwoThirdsTrueMinus M Ω m α) <
        hawkingTemp (imZetaMassiveGUP M Ω m 0) := by
  intro M Ω m α
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * (M - m))
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num [M, Ω, α])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num [M, m, α])
  have hs1_lt : s1 < 2 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, Ω, α]
  have hs2_lt : s2 < 2 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, m, α]
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hdiff_eq : (s1 - s2) / (4 * α) = (9 / 5000 : ℝ) * (1 / (s1 + s2)) := by
    have h := sqrt_sub_sqrt_div_eq (a := 1 - 8 * α * (M - Ω)) (b := 1 - 8 * α * (M - m))
      (c := 4 * α) (by norm_num [M, Ω, α]) (by norm_num [M, m, α]) hsum_pos (by norm_num [α])
    have heval : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * (M - m)) = 9 / 12500 := by
      norm_num [M, Ω, m, α]
    have h4α : 4 * α = 2 / 5 := by norm_num [α]
    rw [h, heval, h4α, ← div_div]; simp only [div_eq_mul_inv]; ring
  have hdiff_gt : (27 / 20000 : ℝ) < (s1 - s2) / (4 * α) := by
    have hinv : (3 / 4 : ℝ) < 1 / (s1 + s2) := by
      have h1 : 1 / (4 / 3 : ℝ) < 1 / (s1 + s2) :=
        div_lt_div_of_pos_left one_pos hsum_pos (by linarith)
      linarith
    rw [hdiff_eq]; linarith
  have him_gt : imZetaMassiveOneThird M Ω m α < imZetaMassiveTwoThirdsTrueMinus M Ω m α := by
    rw [imZetaMassiveOneThird_def, imZetaMassiveTwoThirdsTrueMinus_def]
    change 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) <
      Real.pi / (2 * α) * (-(Ω - m) + (s1 - s2) / (4 * α))
    have heq1 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) =
        Real.pi * (125901 / 81000000) := by dsimp [M, Ω, m, α]; ring
    have heq2 : Real.pi / (2 * α) * (-(Ω - m) + (s1 - s2) / (4 * α)) =
        5 * Real.pi * (-9 / 10000 + (s1 - s2) / (4 * α)) := by dsimp [Ω, m, α]; ring
    rw [heq1, heq2]; nlinarith [Real.pi_pos]
  have h13_pos : 0 < imZetaMassiveOneThird M Ω m α :=
    imZetaMassiveOneThird_pos (by norm_num [α]) (by norm_num [m]) (by norm_num [m, Ω])
      (by norm_num [M, Ω])
  have hlt13 : hawkingTemp (imZetaMassiveTwoThirdsTrueMinus M Ω m α) <
      hawkingTemp (imZetaMassiveOneThird M Ω m α) := hawkingTemp_lt_of_lt h13_pos him_gt
  have hbase : 0 < 2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) := by
    have : M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2 =
        (Ω - m) * (M - (Ω + m) / 2) := by ring
    rw [this]; exact mul_pos (mul_pos two_pos Real.pi_pos) (by norm_num [M, Ω, m])
  have hgup : imZetaMassiveGUP M Ω m 0 < imZetaMassiveOneThird M Ω m α := by
    rw [imZetaMassiveGUP_def, imZetaMassiveOneThird_def]
    have heq1 : Real.pi * ((2 * M - 4 * 0) * (Ω - m) - (Ω ^ 2 - m ^ 2) -
        8 * 0 * Real.log (|Ω - M| / |m - M|)) =
        1 * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)) := by ring
    have heq2 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2) =
        (1 / (1 - α) ^ 2) * (2 * Real.pi * (M * Ω - Ω ^ 2 / 2 - m * M + m ^ 2 / 2)) := by ring
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_right (one_lt_one_div (by norm_num [α]) (by norm_num [α])) hbase
  have hgup_pos : 0 < imZetaMassiveGUP M Ω m 0 :=
    imZetaMassiveGUP_pos (by norm_num [m]) (by norm_num [m, Ω]) (by norm_num [M, Ω])
      le_rfl (by norm_num)
  exact ⟨hlt13, lt_trans hlt13 (hawkingTemp_lt_of_lt hgup_pos hgup)⟩

/-- For fixed `Ω > 0` and `M > 0`, the Schwarzschild spectral energy emission rate is strictly
increasing in the Hawking temperature `T_H > 0`. -/
theorem energyEmissionRate_strictMonoOn_TH {Ω M : ℝ} (hΩ : 0 < Ω) (hM : 0 < M) :
    StrictMonoOn (fun TH ↦ energyEmissionRate Ω TH (shadowRadiusSchwarzschild M))
      (Set.Ioi (0 : ℝ)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  dsimp only
  rw [energyEmissionRate_schwarzschild_eq, energyEmissionRate_schwarzschild_eq]
  have hden₁ : 0 < Real.exp (Ω / T₁) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hΩ hT₁))
  have hden₂ : 0 < Real.exp (Ω / T₂) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hΩ hT₂))
  have hden_lt : Real.exp (Ω / T₂) - 1 < Real.exp (Ω / T₁) - 1 := by
    have hexp : Ω / T₂ < Ω / T₁ := div_lt_div_of_pos_left hΩ hT₁ hlt
    linarith [Real.exp_lt_exp.mpr hexp]
  exact div_lt_div_of_pos_left (by positivity) hden₂ hden_lt

/-- Case-2 refutation of the `Fig4` `w = -2 / 3` dominance claim: at `(M, Ω, α) = (1, 1/2, 1/10)`,
the emission rate computed from the physical inner-branch (`-`) `w = -2 / 3` Hawking temperature
is strictly below both the `w = -1 / 3` and GUP (`β = 0`) emission rates. -/
theorem fig4_emissionRate_ordering_refuted_for_trueMinus :
    let M : ℝ := 1
    let Ω : ℝ := 1 / 2
    let α : ℝ := 1 / 10
    let rsh : ℝ := shadowRadiusSchwarzschild M
    energyEmissionRate Ω (hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α)) rsh <
        energyEmissionRate Ω (hawkingTemp (imZetaMasslessOneThird M Ω α)) rsh ∧
      energyEmissionRate Ω (hawkingTemp (imZetaMasslessOneThird M Ω α)) rsh <
        energyEmissionRate Ω (hawkingTemp (imZetaMasslessGUP M Ω 0)) rsh := by
  intro M Ω α rsh
  let s1 : ℝ := Real.sqrt (1 - 8 * α * (M - Ω))
  let s2 : ℝ := Real.sqrt (1 - 8 * α * M)
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (by norm_num [M, Ω, α])
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num [M, α])
  have hs1_lt : s1 < 4 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, Ω, α]
  have hs2_lt : s2 < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [M, α]
  have hsum_pos : 0 < s1 + s2 := add_pos hs1_pos hs2_pos
  have hdiff_eq : (s1 - s2) / (4 * α) = 1 / (s1 + s2) := by
    have h := sqrt_sub_sqrt_div_eq (a := 1 - 8 * α * (M - Ω)) (b := 1 - 8 * α * M) (c := 4 * α)
      (by norm_num [M, Ω, α]) (by norm_num [M, α]) hsum_pos (by norm_num [α])
    have heval : (1 - 8 * α * (M - Ω)) - (1 - 8 * α * M) = 2 / 5 := by norm_num [M, Ω, α]
    have h4α : 4 * α = 2 / 5 := by norm_num [α]
    dsimp only [s1, s2] at hsum_pos ⊢
    rw [h, heval, h4α]
    field_simp [hsum_pos.ne']
  have hdiff_gt : (10 / 13 : ℝ) < (s1 - s2) / (4 * α) := by
    have h1 : 1 / (13 / 10 : ℝ) < 1 / (s1 + s2) :=
      div_lt_div_of_pos_left one_pos hsum_pos (by linarith)
    rw [hdiff_eq]; linarith
  have him_gt : imZetaMasslessOneThird M Ω α < imZetaMasslessTwoThirdsTrueMinus M Ω α := by
    rw [imZetaMasslessOneThird_def, imZetaMasslessTwoThirdsTrueMinus_def]
    change 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) <
      Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α))
    have heq1 : 2 * Real.pi / (1 - α) ^ 2 * (M * Ω - Ω ^ 2 / 2) = 25 / 27 * Real.pi := by
      dsimp [M, Ω, α]; ring
    have heq2 : Real.pi / (2 * α) * (-Ω + (s1 - s2) / (4 * α)) =
        5 * Real.pi * (-1 / 2 + (s1 - s2) / (4 * α)) := by dsimp [Ω, α]; ring
    rw [heq1, heq2]; nlinarith [Real.pi_pos]
  have hT_23_pos : 0 < hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) := by
    rw [hawkingTemp_def]
    exact div_pos one_pos (mul_pos two_pos (imZetaMasslessTwoThirdsTrueMinus_pos
      (by norm_num [α]) (by norm_num [Ω]) (by norm_num [M, Ω]) (by norm_num [M, α])))
  have hT_13_pos : 0 < hawkingTemp (imZetaMasslessOneThird M Ω α) :=
    hawkingTemp_masslessOneThird_pos (by norm_num [α]) (by norm_num [Ω]) (by norm_num [M, Ω])
  have hT_gup_pos : 0 < hawkingTemp (imZetaMasslessGUP M Ω 0) :=
    hawkingTemp_masslessGUP_pos (by norm_num [Ω]) (by norm_num [M, Ω]) le_rfl (by norm_num)
  have h13_pos : 0 < imZetaMasslessOneThird M Ω α :=
    imZetaMasslessOneThird_pos (by norm_num [α]) (by norm_num [Ω]) (by norm_num [M, Ω])
  have hT_23_lt : hawkingTemp (imZetaMasslessTwoThirdsTrueMinus M Ω α) <
      hawkingTemp (imZetaMasslessOneThird M Ω α) := hawkingTemp_lt_of_lt h13_pos him_gt
  have hT_13_lt : hawkingTemp (imZetaMasslessOneThird M Ω α) <
      hawkingTemp (imZetaMasslessGUP M Ω 0) :=
    hawkingTemp_masslessOneThird_lt_masslessGUP_zero_beta (by norm_num [α]) (by norm_num [α])
      (by norm_num [Ω]) (by norm_num [M, Ω])
  have hmono := energyEmissionRate_strictMonoOn_TH (Ω := Ω) (M := M)
    (by norm_num [Ω]) (by norm_num [M])
  dsimp only [rsh]
  exact ⟨hmono hT_23_pos hT_13_pos hT_23_lt, hmono hT_13_pos hT_gup_pos hT_13_lt⟩

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing all standing physical assumptions across the `w = -1 / 3`,
`w = -2 / 3`, and GUP thermodynamic regimes hold jointly. -/
theorem standing_hypotheses_nonvacuous :
    ∃ M Ω m α β : ℝ,
      0 < m ∧ m < Ω ∧ Ω < M ∧ 0 < α ∧ α < 1 ∧ 8 * α * M < 1 ∧ 0 ≤ β ∧ β < 4 ∧
        4 * β < M * (M - Ω) :=
  ⟨1, 1 / 2, 1 / 4, 1 / 16, 1 / 16, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Papers.arxiv_2408_15711

end
