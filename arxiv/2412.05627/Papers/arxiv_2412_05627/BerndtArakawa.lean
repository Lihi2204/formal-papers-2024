module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.CotangentZeta
public import Papers.arxiv_2412_05627.MainIdentity

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Rat

/-!
# Deduction of the Berndt--Arakawa Formula and Lerch's Functional Equation

This module completes Section 1.2 of Furusawa and Narahara under the standard Lean axioms:
using TauCeti's proof of Roth's theorem
(`IsAlgebraic.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub`), it shows that the boundary error
term in `\eqref{main identity2}` tends to `0` as `k → ∞` for any algebraic `α`, deduces the
Berndt--Arakawa formula (`Theorem \ref{ba formula}`, `\eqref{e: ba formula}`) for real quadratic
numbers both for a given totally positive unit and existentially, proves the repaired Lerch
functional equation (`Remark (\eqref{lerch})`, `\eqref{lerch}` with `+` sign on the left-hand
side) for all algebraic irrational real numbers, and verifies an explicit counterexample at the
golden ratio showing the printed `-` sign in `\eqref{lerch}` fails.

## Main declarations

* `Papers.arxiv_2412_05627.tendsto_mainIdentityErrorTerm_zero`: convergence to `0` of the
  boundary error term in `\eqref{main identity2}` via Roth's theorem.
* `Papers.arxiv_2412_05627.berndt_arakawa_formula_of_sl2`: Theorem `\ref{ba formula}`
  (`\eqref{e: ba formula}`) for a given totally positive unit `η` and `V ∈ SL₂(ℤ)`.
* `Papers.arxiv_2412_05627.exists_berndt_arakawa_formula`: existential form of Theorem
  `\ref{ba formula}` for any real quadratic field `F` and `α ∈ F \ ℚ`.
* `Papers.arxiv_2412_05627.lerch_functional_equation`: repaired Lerch functional equation
  `\eqref{lerch}` with `+` sign for all algebraic irrational `α : ℝ` and `m ≥ 2`.
* `Papers.arxiv_2412_05627.lerch_printed_sign_counterexample`: disproof of the printed `-` sign
  in `\eqref{lerch}` (`main.tex:365-371`) at `α = (1 + √5) / 2`, `m = 2`.

## Source correspondence

* Subsection 1.2, Theorem `\ref{ba formula}`, Equation `\eqref{e: ba formula}`:
  `tendsto_mainIdentityErrorTerm_zero`, `berndt_arakawa_formula_of_sl2`,
  `exists_berndt_arakawa_formula`.
* Subsection 1.2, Remark (lines 358–379), Equation `\eqref{lerch}`:
  `lerch_functional_equation`, `lerch_printed_sign_counterexample`.

## Formalization Notes

* Subsection 1.2, Equation `\eqref{lerch}` (`main.tex:365-371`): printed `-` instead of `+` in
  `ξ(2m - 1, α) + α^(2m - 2) ξ(2m - 1, α⁻¹)`, arising from `V α = -α⁻¹` for
  `V = !![0, -1; 1, 0]` and oddness of `ξ(2m - 1, ·)` (`cotZetaOdd_neg`). Disproved by
  `lerch_printed_sign_counterexample` and repaired by `lerch_functional_equation`.
-/

public section

noncomputable section

open Asymptotics Filter NumberField

open scoped MatrixGroups Real Topology

namespace Papers.arxiv_2412_05627

/-! ### Decay of the boundary error term via Roth's theorem -/

private lemma isAlgebraic_intCast_rat (z : ℤ) : IsAlgebraic ℚ (z : ℝ) :=
  isAlgebraic_intCast z

private lemma isAlgebraic_mobiusAction {α : ℝ} (hα : IsAlgebraic ℚ α)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) : IsAlgebraic ℚ (mobiusAction V α) := by
  rw [mobiusAction_def, div_eq_mul_inv]
  have hnum : IsAlgebraic ℚ ((V.1 0 0 : ℝ) * α + (V.1 0 1 : ℝ)) :=
    ((isAlgebraic_intCast_rat (V.1 0 0)).mul hα).add (isAlgebraic_intCast_rat (V.1 0 1))
  have hden : IsAlgebraic ℚ ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :=
    ((isAlgebraic_intCast_rat (V.1 1 0)).mul hα).add (isAlgebraic_intCast_rat (V.1 1 1))
  exact hnum.mul (IsAlgebraic.inv_iff.mpr hden)

/-- The boundary fractional-part error term in the main asymptotic identity tends to `0` as
`k → ∞` for any algebraic `α`, `c > 0`, `η = c α + d > 0`, and `m ≥ 2`. -/
theorem tendsto_mainIdentityErrorTerm_zero {α : ℝ}
    (hα_alg : IsAlgebraic ℚ α) (a : ℤ) {c d : ℤ} (hc : 0 < c)
    (hη : 0 < (c : ℝ) * α + (d : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    Tendsto (fun k : ℕ ↦ mainIdentityErrorTerm k m a c η) atTop (𝓝 0) := by
  intro η
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hη_alg : IsAlgebraic ℚ η :=
    ((isAlgebraic_intCast_rat c).mul hα_alg).add (isAlgebraic_intCast_rat d)
  have hη_inv_alg : IsAlgebraic ℚ η⁻¹ := IsAlgebraic.inv_iff.mpr hη_alg
  obtain ⟨C₀, hC₀, hroth⟩ :=
    IsAlgebraic.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub hη_inv_alg (by norm_num : (2 : ℝ) < 3)
  set C₁ : ℝ := C₀ / (η⁻¹ + 1) ^ 3
  have hC₁ : 0 < C₁ := by positivity
  set B : ℝ := η ^ (2 * m - 2) * (c : ℝ) / (Real.pi * C₁)
  have hB : 0 < B := by positivity
  have hbd : ∀ᶠ k : ℕ in atTop,
      0 ≤ mainIdentityErrorTerm k m a c η ∧ mainIdentityErrorTerm k m a c η ≤ B * (k : ℝ)⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    set K : ℤ := ⌊(k : ℝ) / η⌋
    set p : ℤ := K + 1
    set q : ℤ := (k : ℤ)
    set ξ : ℚ := (p : ℚ) / (q : ℚ)
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq_ne : q ≠ 0 := by omega
    have hK_nn : 0 ≤ K := Int.floor_nonneg.mpr (div_nonneg hkR.le hη.le)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp_le : (p : ℝ) ≤ (η⁻¹ + 1) * (k : ℝ) := by
      have hfl : (K : ℝ) ≤ (k : ℝ) / η := Int.floor_le ((k : ℝ) / η)
      rw [div_eq_mul_inv] at hfl
      have hp_eq : (p : ℝ) = (K : ℝ) + 1 := by push_cast [p]; ring
      nlinarith
    have hq_le : |(q : ℝ)| ≤ (η⁻¹ + 1) * (k : ℝ) := by
      have hq_eq : |(q : ℝ)| = (k : ℝ) := by simp [q]
      rw [hq_eq]
      nlinarith [inv_pos.mpr hη]
    have hm_le : Height.mulHeight₁ ξ ≤ (η⁻¹ + 1) * (k : ℝ) :=
      (Rat.mulHeight₁_intCast_div_le p hq_ne).trans
        (max_le (by rw [abs_of_pos hp_pos]; exact hp_le) hq_le)
    have hm_pos : 0 < Height.mulHeight₁ ξ := by
      have hden : (1 : ℝ) ≤ (ξ.den : ℝ) := by exact_mod_cast ξ.pos
      linarith [Rat.den_le_mulHeight₁ ξ]
    have hfr_pos : 0 < 1 - Int.fract ((k : ℝ) / η) := sub_pos.mpr (Int.fract_lt_one _)
    have hξ_diff : (ξ : ℝ) - η⁻¹ = (1 - Int.fract ((k : ℝ) / η)) / (k : ℝ) := by
      have hp_eq : (p : ℝ) = (k : ℝ) / η + (1 - Int.fract ((k : ℝ) / η)) := by
        have hfl := Int.floor_add_fract ((k : ℝ) / η)
        have : (p : ℝ) = (K : ℝ) + 1 := by push_cast [p]; ring
        linarith
      have hcast : (ξ : ℝ) = (p : ℝ) / (k : ℝ) := by push_cast [ξ, q]; rfl
      rw [hcast, hp_eq]
      field_simp [hkR.ne', hη.ne']
      ring
    have hξ_pos : 0 < (ξ : ℝ) - η⁻¹ := by rw [hξ_diff]; exact div_pos hfr_pos hkR
    have hroth_ξ := hroth ξ (sub_ne_zero.mp hξ_pos.ne')
    have hrpow_le : ((η⁻¹ + 1) * (k : ℝ)) ^ (-3 : ℝ) ≤ Height.mulHeight₁ ξ ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by norm_num)
    have hrpow_eq : ((η⁻¹ + 1) * (k : ℝ)) ^ (-3 : ℝ) = ((η⁻¹ + 1) ^ 3 * (k : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, mul_pow]
    have hfr_lb : C₁ / (k : ℝ) ^ 2 ≤ 1 - Int.fract ((k : ℝ) / η) := by
      have h1 : C₁ / (k : ℝ) ^ 3 ≤ C₀ * Height.mulHeight₁ ξ ^ (-3 : ℝ) := by
        calc C₁ / (k : ℝ) ^ 3 = C₀ * ((η⁻¹ + 1) ^ 3 * (k : ℝ) ^ 3)⁻¹ := by
              dsimp [C₁]; field_simp [(inv_pos.mpr hη).ne', hkR.ne']
          _ = C₀ * ((η⁻¹ + 1) * (k : ℝ)) ^ (-3 : ℝ) := by rw [← hrpow_eq]
          _ ≤ C₀ * Height.mulHeight₁ ξ ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le hC₀.le
      have h2 :
          C₀ * Height.mulHeight₁ ξ ^ (-3 : ℝ) ≤ (1 - Int.fract ((k : ℝ) / η)) / (k : ℝ) := by
        rw [← hξ_diff, ← abs_of_pos hξ_pos]
        exact hroth_ξ
      have h3 := (le_div_iff₀ hkR).mp (h1.trans h2)
      calc C₁ / (k : ℝ) ^ 2 = C₁ / (k : ℝ) ^ 3 * (k : ℝ) := by field_simp [hkR.ne']
        _ ≤ 1 - Int.fract ((k : ℝ) / η) := h3
    set D : ℝ := 1 - Int.fract (((K - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
      (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η)
    have hD_lb : (c : ℝ)⁻¹ * (C₁ / (k : ℝ) ^ 2) ≤ D := by
      have hfr := c_inv_mul_one_sub_fract_le hc (K - a * (k : ℤ)) ((k : ℝ) / η)
      exact (mul_le_mul_of_nonneg_left hfr_lb (inv_nonneg.mpr hcR.le)).trans hfr
    have hD_lb_pos : 0 < (c : ℝ)⁻¹ * (C₁ / (k : ℝ) ^ 2) := by positivity
    have hD_pos : 0 < D := lt_of_lt_of_le hD_lb_pos hD_lb
    have herr_eq : mainIdentityErrorTerm k m a c η =
        (η ^ (2 * m - 2) / (Real.pi * (k : ℝ) ^ (2 * m - 1))) * (1 / D) := by
      rw [mainIdentityErrorTerm_def]
    have hpow_le : (k : ℝ) ≤ (k : ℝ) ^ (2 * m - 3) := by
      simpa using pow_le_pow_right₀ hk1 (by omega : 1 ≤ 2 * m - 3)
    have herr_ub : mainIdentityErrorTerm k m a c η ≤ B * (k : ℝ)⁻¹ := by
      rw [herr_eq]
      calc (η ^ (2 * m - 2) / (Real.pi * (k : ℝ) ^ (2 * m - 1))) * (1 / D)
          ≤ (η ^ (2 * m - 2) / (Real.pi * (k : ℝ) ^ (2 * m - 1))) *
              (1 / ((c : ℝ)⁻¹ * (C₁ / (k : ℝ) ^ 2))) := by
            gcongr
        _ = B * (1 / (k : ℝ) ^ (2 * m - 3)) := by
            have h2m : 2 * m - 1 = (2 * m - 3) + 2 := by omega
            rw [h2m, pow_add]
            dsimp [B]
            field_simp [hkR.ne', hcR.ne', Real.pi_ne_zero, hC₁.ne']
        _ ≤ B * (k : ℝ)⁻¹ := by
            rw [← one_div]
            exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hkR hpow_le) hB.le
    refine ⟨?_, herr_ub⟩
    rw [herr_eq]
    exact mul_nonneg (by positivity) (by positivity)
  have h_zero : Tendsto (fun k : ℕ ↦ B * (k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul B
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
    (hbd.mono fun k hk ↦ hk.1) (hbd.mono fun k hk ↦ hk.2)

/-! ### Common `k → ∞` passage and the Berndt--Arakawa formula -/

private lemma cotZetaOdd_sub_pow_mul_eq_berndtArakawaSum {α : ℝ} (hα_irr : Irrational α)
    (hα_alg : IsAlgebraic ℚ α) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : 0 < V.1 1 0) (hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    let η : ℝ := (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ);
    cotZetaOdd m α - η ^ (2 * m - 2) * cotZetaOdd m (mobiusAction V α) =
      berndtArakawaSum m (V.1 1 0) (V.1 1 1) η := by
  intro η
  have hmain := main_theorem hα_irr V hc hη hm
  dsimp only at hmain
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim0 :
      Tendsto (fun k : ℕ ↦
        finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α -
          η ^ (2 * m - 2) * finiteCotZeta k m (mobiusAction V α) +
          mainIdentityErrorTerm k m (V.1 0 0) (V.1 1 0) η -
          berndtArakawaSum m (V.1 1 0) (V.1 1 1) η) atTop (𝓝 0) :=
    hmain.trans_tendsto hinv_zero
  have hK_atTop : Tendsto (fun k : ℕ ↦ ⌊(k : ℝ) / η⌋.toNat) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil ((b : ℝ) * η), fun k hk ↦ ?_⟩
    have hle : (b : ℝ) * η ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hdiv : ((b : ℤ) : ℝ) ≤ (k : ℝ) / η := by
      simpa using (le_div_iff₀ hη).mpr hle
    have hfl : (b : ℤ) ≤ ⌊(k : ℝ) / η⌋ := Int.le_floor.mpr hdiv
    have hnn : 0 ≤ ⌊(k : ℝ) / η⌋ := le_trans (by omega) hfl
    exact (Int.le_toNat hnn).mpr hfl
  have h1 :
      Tendsto (fun k : ℕ ↦ finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α) atTop
        (𝓝 (cotZetaOdd m α)) :=
    (tendsto_finiteCotZeta_cotZetaOdd hα_irr hα_alg hm).comp hK_atTop
  have h2 :
      Tendsto (fun k : ℕ ↦ η ^ (2 * m - 2) * finiteCotZeta k m (mobiusAction V α)) atTop
        (𝓝 (η ^ (2 * m - 2) * cotZetaOdd m (mobiusAction V α))) :=
    (tendsto_finiteCotZeta_cotZetaOdd (irrational_mobiusAction V hα_irr)
      (isAlgebraic_mobiusAction hα_alg V) hm).const_mul (η ^ (2 * m - 2))
  have h3 :
      Tendsto (fun k : ℕ ↦ mainIdentityErrorTerm k m (V.1 0 0) (V.1 1 0) η) atTop (𝓝 0) :=
    tendsto_mainIdentityErrorTerm_zero hα_alg (V.1 0 0) hc hη hm
  have hlim_val :
      Tendsto (fun k : ℕ ↦
        finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α -
          η ^ (2 * m - 2) * finiteCotZeta k m (mobiusAction V α) +
          mainIdentityErrorTerm k m (V.1 0 0) (V.1 1 0) η -
          berndtArakawaSum m (V.1 1 0) (V.1 1 1) η) atTop
        (𝓝 (cotZetaOdd m α - η ^ (2 * m - 2) * cotZetaOdd m (mobiusAction V α) + 0 -
          berndtArakawaSum m (V.1 1 0) (V.1 1 1) η)) :=
    ((h1.sub h2).add h3).sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim_val hlim0
  linarith

/-- The Berndt--Arakawa formula: for any real embedding `σ : F →+* ℝ` of a number field `F`,
`α ∈ F \ ℚ`, totally positive integer unit `η`, and `V ∈ SL₂(ℤ)` with `V.1 1 0 > 0` satisfying
`V (α, 1)ᵀ = (η α, η)ᵀ`, expresses `cotZetaOdd m (σ α)` in terms of `berndtArakawaSum`. -/
theorem berndt_arakawa_formula_of_sl2 {F : Type*} [Field F] [NumberField F] (σ : F →+* ℝ)
    {α : F} (hα : α ∉ Set.range (algebraMap ℚ F)) (η : (𝓞 F)ˣ)
    (hη : η ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    (h_eq1 : algebraMap (𝓞 F) F (η : 𝓞 F) * α = (V.1 0 0 : F) * α + (V.1 0 1 : F))
    (h_eq2 : algebraMap (𝓞 F) F (η : 𝓞 F) = (V.1 1 0 : F) * α + (V.1 1 1 : F))
    {m : ℕ} (hm : 2 ≤ m) :
    let σ_η : ℝ := σ (algebraMap (𝓞 F) F (η : 𝓞 F));
    cotZetaOdd m (σ α) =
      berndtArakawaSum m (V.1 1 0) (V.1 1 1) σ_η / (1 - σ_η ^ (2 * m - 2)) := by
  intro σ_η
  have hα_irr : Irrational (σ α) := irrational_map_of_not_mem_range σ hα
  have hα_alg : IsAlgebraic ℚ (σ α) := isAlgebraic_map σ α
  have hη_pos : 0 < σ_η :=
    pos_map_of_isTotallyPositive σ (NumberField.mem_totallyPositiveIntegerUnits.mp hη)
  have hσ_eq1 : σ_η * σ α = (V.1 0 0 : ℝ) * σ α + (V.1 0 1 : ℝ) := by
    simpa [σ_η, map_mul, map_add, map_intCast] using congrArg σ h_eq1
  have hσ_eq2 : σ_η = (V.1 1 0 : ℝ) * σ α + (V.1 1 1 : ℝ) := by
    simpa [σ_η, map_add, map_mul, map_intCast] using congrArg σ h_eq2
  have hmob : mobiusAction V (σ α) = σ α := by
    rw [mobiusAction_def, ← hσ_eq1, ← hσ_eq2, mul_div_cancel_left₀ _ hη_pos.ne']
  have hη_ne_one : σ_η ≠ 1 := by
    intro h1
    apply hα_irr.ne_rat (((1 - V.1 1 1 : ℤ) : ℚ) / ((V.1 1 0 : ℤ) : ℚ))
    have hcR : (V.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    push_cast
    rw [eq_div_iff hcR]
    linarith [hσ_eq2, h1]
  have hpow_ne_one : σ_η ^ (2 * m - 2) ≠ 1 := by
    intro hpow
    exact hη_ne_one ((pow_eq_one_iff_of_nonneg hη_pos.le (by omega : 2 * m - 2 ≠ 0)).mp hpow)
  have hden_ne : 1 - σ_η ^ (2 * m - 2) ≠ 0 := sub_ne_zero.mpr hpow_ne_one.symm
  have hlim := cotZetaOdd_sub_pow_mul_eq_berndtArakawaSum hα_irr hα_alg V hc (hσ_eq2 ▸ hη_pos) hm
  dsimp only at hlim
  rw [← hσ_eq2, hmob] at hlim
  rw [eq_div_iff hden_ne]
  linarith

/-- Existential form of the Berndt--Arakawa formula: for every real quadratic field `F`, real
embedding `σ : F →+* ℝ`, and `α ∈ F \ ℚ`, there exist a totally positive integer unit `η` and a
matrix `V ∈ SL₂(ℤ)` with `V.1 1 0 > 0` fixing `(α, 1)ᵀ` via `η`, giving the closed form for
`cotZetaOdd m (σ α)` for all `m ≥ 2`. -/
theorem exists_berndt_arakawa_formula {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hdeg : Module.finrank ℚ F = 2) (σ : F →+* ℝ)
    {α : F} (hα : α ∉ Set.range (algebraMap ℚ F)) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (η : (𝓞 F)ˣ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      η ∈ NumberField.totallyPositiveIntegerUnits (K := F) ∧
      0 < V.1 1 0 ∧
      algebraMap (𝓞 F) F (η : 𝓞 F) * α = (V.1 0 0 : F) * α + (V.1 0 1 : F) ∧
      algebraMap (𝓞 F) F (η : 𝓞 F) = (V.1 1 0 : F) * α + (V.1 1 1 : F) ∧
      cotZetaOdd m (σ α) =
        berndtArakawaSum m (V.1 1 0) (V.1 1 1) (σ (algebraMap (𝓞 F) F (η : 𝓞 F))) /
          (1 - (σ (algebraMap (𝓞 F) F (η : 𝓞 F))) ^ (2 * m - 2)) := by
  obtain ⟨η, V, hη, hc, h_eq1, h_eq2⟩ := exists_totallyPositiveUnit_sl2_of_realQuadratic hdeg hα
  exact ⟨η, V, hη, hc, h_eq1, h_eq2,
    berndt_arakawa_formula_of_sl2 σ hα η hη V hc h_eq1 h_eq2 hm⟩

/-! ### Repaired Lerch functional equation and printed-sign counterexample -/

private lemma lerch_functional_equation_pos {α : ℝ} (hα_irr : Irrational α)
    (hα_alg : IsAlgebraic ℚ α) (hα_pos : 0 < α) {m : ℕ} (hm : 2 ≤ m) :
    cotZetaOdd m α + α ^ (2 * m - 2) * cotZetaOdd m α⁻¹ =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
        ∑ l ∈ Finset.range (2 * m + 1),
          ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
            ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
            α ^ ((2 * m : ℤ) - (l : ℤ) - 1) := by
  let V : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![(0 : ℤ), -1], ![1, 0]], by decide⟩
  have hc : 0 < V.1 1 0 := by decide
  have hV00 : V.1 0 0 = 0 := rfl
  have hV01 : V.1 0 1 = -1 := rfl
  have hV10 : V.1 1 0 = 1 := rfl
  have hV11 : V.1 1 1 = 0 := rfl
  have hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) := by
    rw [hV10, hV11]; simpa using hα_pos
  have hlim := cotZetaOdd_sub_pow_mul_eq_berndtArakawaSum hα_irr hα_alg V hc hη hm
  dsimp only at hlim
  have hη_eq : (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) = α := by rw [hV10, hV11]; simp
  have hmob : mobiusAction V α = -α⁻¹ := by
    rw [mobiusAction_def, hV00, hV01, hV10, hV11]
    simp [div_eq_mul_inv]
  rw [hη_eq, hmob, cotZetaOdd_neg] at hlim
  have h0 : Int.fract (((0 : ℕ) : ℤ) / ((1 : ℤ) : ℝ)) = 0 := by norm_num
  have h1 : 1 - Int.fract (((0 : ℤ) * ((0 : ℕ) : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = 1 := by norm_num
  have hba : berndtArakawaSum m 1 0 α =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
        ∑ l ∈ Finset.range (2 * m + 1),
          ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
            ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
            α ^ ((2 * m : ℤ) - (l : ℤ) - 1) := by
    rw [berndtArakawaSum_def]
    simp only [Int.natAbs_one, Finset.range_one, Finset.sum_singleton]
    rw [show ((0 : ℤ) * ((0 : ℕ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) * (((0 : ℕ) : ℤ) : ℝ) by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hx : 1 - Int.fract (((0 : ℤ) * ((0 : ℕ) : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = 1 := h1
    have hy : Int.fract ((((0 : ℕ) : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) = 0 := by norm_num
    rw [hx, hy, bernoulliFun_eval_zero (2 * m - l)]
    by_cases hl : l = 1
    · subst hl
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hb : bernoulli (2 * m - 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
      simp [hb]
    · rw [bernoulliFun_endpoints_eq_of_ne_one hl, bernoulliFun_eval_zero l]
  rw [hV10, hV11, hba] at hlim
  linarith

/-- Repaired Lerch functional equation (with `+` sign on the left-hand side): for every algebraic
irrational real number `α` and every integer `m ≥ 2`,
`ξ(2m - 1, α) + α^(2m - 2) ξ(2m - 1, α⁻¹)
  = (-1)^(m - 1) (2π)^(2m - 1) ∑_{ℓ=0}^{2m} (B_ℓ B_{2m - ℓ}) / (ℓ! (2m - ℓ)!) α^(2m - ℓ - 1)`. -/
theorem lerch_functional_equation {α : ℝ} (hα_irr : Irrational α)
    (hα_alg : IsAlgebraic ℚ α) {m : ℕ} (hm : 2 ≤ m) :
    cotZetaOdd m α + α ^ (2 * m - 2) * cotZetaOdd m α⁻¹ =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
        ∑ l ∈ Finset.range (2 * m + 1),
          ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
            ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
            α ^ ((2 * m : ℤ) - (l : ℤ) - 1) := by
  rcases lt_or_gt_of_ne hα_irr.ne_zero with hα_neg | hα_pos
  · have hpos := lerch_functional_equation_pos hα_irr.neg hα_alg.neg (neg_pos.mpr hα_neg) hm
    have heven : Even (2 * m - 2) := ⟨m - 1, by omega⟩
    have hlhs : cotZetaOdd m (-α) + (-α) ^ (2 * m - 2) * cotZetaOdd m (-α)⁻¹ =
        -(cotZetaOdd m α + α ^ (2 * m - 2) * cotZetaOdd m α⁻¹) := by
      rw [inv_neg, cotZetaOdd_neg, cotZetaOdd_neg, heven.neg_pow]
      ring
    have hsum :
        (∑ l ∈ Finset.range (2 * m + 1),
            ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
              ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
              (-α) ^ ((2 * m : ℤ) - (l : ℤ) - 1)) =
          -(∑ l ∈ Finset.range (2 * m + 1),
            ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
              ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
              α ^ ((2 * m : ℤ) - (l : ℤ) - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases Nat.even_or_odd l with hl_even | hl_odd
      · obtain ⟨k, rfl⟩ := hl_even
        have hodd_exp : Odd ((2 * m : ℤ) - ((k + k : ℕ) : ℤ) - 1) :=
          ⟨(m : ℤ) - (k : ℤ) - 1, by push_cast; ring⟩
        rw [hodd_exp.neg_zpow]
        ring
      · by_cases hl1 : l = 1
        · subst hl1
          have hb : bernoulli (2 * m - 1) = 0 :=
            bernoulli_eq_zero_of_odd ⟨m - 1, by omega⟩ (by omega)
          simp [hb]
        · have hl_gt : 1 < l := by
            rcases hl_odd with ⟨k, rfl⟩
            omega
          have hb : bernoulli l = 0 := bernoulli_eq_zero_of_odd hl_odd hl_gt
          simp [hb]
    rw [hlhs, hsum] at hpos
    linarith
  · exact lerch_functional_equation_pos hα_irr hα_alg hα_pos hm

/-- Explicit counterexample showing the printed minus-sign form of Lerch's functional equation
fails at the golden ratio `α = (1 + √5) / 2` and `m = 2`, even though `α` is algebraic
irrational and positive. -/
theorem lerch_printed_sign_counterexample :
    let α : ℝ := (1 + Real.sqrt 5) / 2;
    let m : ℕ := 2;
    Irrational α ∧ IsAlgebraic ℚ α ∧ 0 < α ∧
    cotZetaOdd m α - α ^ (2 * m - 2) * cotZetaOdd m α⁻¹ ≠
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
        ∑ l ∈ Finset.range (2 * m + 1),
          ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
            ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
            α ^ ((2 * m : ℤ) - (l : ℤ) - 1) := by
  intro α m
  have h5_irr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide)
  have hα_irr : Irrational α := by
    rw [show α = ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * Real.sqrt 5 by
      dsimp [α]; push_cast; ring]
    exact (h5_irr.ratCast_mul (q := 1 / 2) (by norm_num)).ratCast_add (1 / 2 : ℚ)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_alg : IsAlgebraic ℚ (Real.sqrt 5) :=
    IsAlgebraic.of_pow (n := 2) (by norm_num) (by rw [hsq5]; exact isAlgebraic_natCast 5)
  have hα_alg : IsAlgebraic ℚ α := by
    rw [show α = (1 + Real.sqrt 5) * ((1 / 2 : ℚ) : ℝ) by dsimp [α]; push_cast; ring]
    exact (isAlgebraic_one.add h5_alg).mul (isAlgebraic_ratCast ℚ (1 / 2 : ℚ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  refine ⟨hα_irr, hα_alg, hα_pos, ?_⟩
  have hα_sq : α ^ 2 = α + 1 := by dsimp [α]; linear_combination hsq5 / 4
  have hα_inv : α⁻¹ = α - 1 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination hα_sq
  have hcot_eq : cotZetaOdd m α⁻¹ = cotZetaOdd m α := by
    rw [cotZetaOdd_def, cotZetaOdd_def]
    refine tsum_congr fun n ↦ ?_
    congr 1
    set k : ℤ := -((n + 1 : ℕ) : ℤ)
    have harg : Real.pi * (n + 1 : ℕ) * α⁻¹ = Real.pi * (n + 1 : ℕ) * α + (k : ℝ) * Real.pi := by
      rw [hα_inv]; push_cast [k]; ring
    have hpow : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
    rw [harg, Real.cot_eq_cos_div_sin, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi,
      mul_div_mul_left _ _ hpow, ← Real.cot_eq_cos_div_sin]
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, by decide⟩ (by norm_num)
  have hb4 : bernoulli 4 = -(30 : ℚ)⁻¹ := by
    have hs := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_succ_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
      hb3] at hs
    norm_num at hs
    linarith
  have hR_eq :
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
          ∑ l ∈ Finset.range (2 * m + 1),
            ((bernoulli l : ℝ) * (bernoulli (2 * m - l) : ℝ)) /
              ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
              α ^ ((2 * m : ℤ) - (l : ℤ) - 1) =
        -Real.pi ^ 3 * α / 45 := by
    dsimp [m]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
      bernoulli_zero, bernoulli_one, bernoulli_two, hb3, hb4, Nat.factorial_zero,
      Nat.factorial_succ]
    have hz0 : α ^ ((4 : ℤ) - 1) = α ^ 3 := by
      rw [show (4 : ℤ) - 1 = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
    have hz2 : α ^ ((4 : ℤ) - 2 - 1) = α := by
      rw [show (4 : ℤ) - 2 - 1 = (1 : ℤ) by norm_num, zpow_one]
    have hz4 : α ^ ((4 : ℤ) - 4 - 1) = α⁻¹ := by
      rw [show (4 : ℤ) - 4 - 1 = (-1 : ℤ) by norm_num, zpow_neg_one]
    rw [hz0, hz2, hz4, hα_inv]
    push_cast
    linear_combination (Real.pi ^ 3 * (α + 1) / 90) * hα_sq
  have hfe := lerch_functional_equation hα_irr hα_alg (by decide : 2 ≤ m)
  rw [hR_eq] at hfe
  intro hprinted
  rw [hR_eq] at hprinted
  have hmul0 : 2 * α ^ (2 * m - 2) * cotZetaOdd m α⁻¹ = 0 := by linarith
  have hpow_ne : 2 * α ^ (2 * m - 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hα_pos.ne')
  have hcot0_inv : cotZetaOdd m α⁻¹ = 0 := (mul_eq_zero.mp hmul0).resolve_left hpow_ne
  have hcot0 : cotZetaOdd m α = 0 := hcot_eq ▸ hcot0_inv
  have hR0 : -Real.pi ^ 3 * α / 45 = 0 := by rw [← hfe, hcot0, hcot0_inv]; ring
  have hR_ne : -Real.pi ^ 3 * α / 45 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ Real.pi_ne_zero)) hα_pos.ne')
      (by norm_num)
  exact hR_ne hR0

end Papers.arxiv_2412_05627
