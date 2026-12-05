module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.Equivalence
public import Papers.arxiv_2402_03942.ExtendedNorms

/-!
# Tractable Regularization Equivalence for Regression and Classification Loss Classes

This module formalizes the weak Lipschitz bounds, approximate slope-attainment conditions, and
exact Wasserstein distributionally robust optimization (WDRO) regularization equivalences for
piecewise linear and nonlinear regression and binary classification loss classes on arbitrary
(finite- or infinite-dimensional) real vector spaces from *Wasserstein distributionally robust
optimization and its tractable regularization formulations* by Hong T. M. Chu, Meixia Lin, and
Kim-Chuan Toh (`arXiv:2402.03942`), under standard Lean axioms.

1. **Extended dual norm, asymptotic slope attainment, and binary classification cost**:
   - `extDualNorm ϒ φ` (`sup {|φ z| | ϒ z = 1}`) on any real vector space `Z` with an extended
     nonnegative homogeneous function `ϒ : Z → ℝ≥0∞` and linear functional `φ : Z →ₗ[ℝ] ℝ`,
     together with finite-cost and global Cauchy–Schwarz inequalities and near-optimal unit
     direction selection `exists_unit_apply_ge_extDualNorm_sub`.
   - `IsAsymptoticallyTightSlope` formalizing univariate asymptotic Lipschitz-slope attainment,
     together with `+∞` / `-∞` limit criteria for nonlinear losses.
   - `extBinaryCost ϒ` on `X × BinaryLabel` and its `IsCostFunction` verification.
2. **Piecewise linear regression losses**: weak Lipschitzness, sharp characterization at zero dual
   norm, approximate slope attainment at radius `δ > 0` and for `r`-powers (`r > 1`), and
   unconditional exact WDRO regularization equivalence for `|φ z| ^ r`, `max 0 (φ z - τ) ^ r`, and
   `max 0 (|φ z| - τ) ^ r`.
3. **Nonlinear regression losses**: weak Lipschitzness, approximate slope attainment, and
   unconditional exact `r = 1` WDRO regularization equivalence for compositions `h (φ z)`.
4. **Linear classification losses**: weak Lipschitzness (including `(x, y) ↦ ± y * φ x`),
   approximate slope attainment, and unconditional exact WDRO regularization equivalence for
   `|τ - y * φ x| ^ r` and `max 0 (τ - y * φ x) ^ r` on `X × BinaryLabel`.
5. **Nonlinear classification losses**: weak Lipschitzness, approximate slope attainment, and
   unconditional exact `r = 1` WDRO regularization equivalence for `(x, y) ↦ h (y * φ x)`.

## Main declarations

- `extDualNorm`, `extDualNorm_nonneg`, `abs_apply_le_extDualNorm_mul_of_ne_top`,
  `abs_apply_le_extDualNorm_mul`, `exists_unit_apply_ge_extDualNorm_sub`.
- `IsAsymptoticallyTightSlope`, `isAsymptoticallyTightSlope_of_tendsto_atTop`,
  `isAsymptoticallyTightSlope_of_tendsto_atBot`,
  `isAsymptoticallyTightSlope_of_tendsto_neg_atTop`.
- `extBinaryCost`, `isCostFunction_extBinaryCost`,
  `extBinaryCost_coordExtendedNorm_eq_binaryFeatureCost`.
- Piecewise linear regression: `isWeakLipschitzAt_abs_linear`, `isWeakLipschitzAt_hinge_linear`,
  `isWeakLipschitzAt_insensitive_linear`, `isWeakLipschitzAt_abs_linear_iff`,
  `not_isWeakLipschitzAt_featureOnlyNorm_zero_counterexample`, `isApproxTightAtRadius_abs_linear`,
  `isApproxTightAtRadius_hinge_linear`, `isApproxTightAtRadius_insensitive_linear`,
  `isApproxTightRpow_abs_linear`, `isApproxTightRpow_hinge_linear`,
  `isApproxTightRpow_insensitive_linear`, `wdroWorstCaseReal_abs_linear_rpow`,
  `wdroWorstCaseReal_hinge_linear_rpow`, `wdroWorstCaseReal_insensitive_linear_rpow`.
- Nonlinear regression: `isWeakLipschitzAt_comp_linear`, `isApproxTightAtRadius_comp_linear`,
  `wdroWorstCaseReal_comp_linear_one`, `wdroWorstCase_comp_linear_one`.
- Linear classification: `isWeakLipschitzAt_binaryLinear`, `isWeakLipschitzAt_neg_binaryLinear`,
  `isWeakLipschitzAt_abs_binaryLinear`, `isWeakLipschitzAt_hinge_binaryLinear`,
  `isApproxTightAtRadius_abs_binaryLinear`, `isApproxTightAtRadius_hinge_binaryLinear`,
  `isApproxTightRpow_abs_binaryLinear`, `isApproxTightRpow_hinge_binaryLinear`,
  `wdroWorstCaseReal_abs_binaryLinear_rpow`, `wdroWorstCaseReal_hinge_binaryLinear_rpow`.
- Nonlinear classification: `isWeakLipschitzAt_comp_binaryLinear`,
  `isApproxTightAtRadius_comp_binaryLinear`, `wdroWorstCaseReal_comp_binaryLinear_one`,
  `wdroWorstCase_comp_binaryLinear_one`.

## Source correspondence

- Section 4.1, Proposition 4.1 (`\label{prop:lin_loss}`, lines 889–1037) and Corollary 4.1
  (`\label{coro: linear}`, lines 1045–1051): Section 2 below.
- Section 4.2, Proposition 4.2 (`\label{prop:nonlin_loss}`, lines 1108–1162), Remark 4.2
  (lines 1164–1166), and Corollary 4.2 (`\label{coro: nonlinear}`, lines 1170–1176): Section 1
  (`IsAsymptoticallyTightSlope`) and Section 3 below.
- Section 4.4 & Appendix A.3, Proposition 4.3 (`\label{prop:lin_loss2}`, lines 1216–1223,
  1558–1658) and Corollary 4.3 (`\label{coro: linear2}`, lines 1227–1233): Section 4 below.
- Section 4.4 & Appendix A.4, Proposition 4.4 (`\label{prop:nonlin_loss2}`, lines 1250–1256,
  1659–1696) and Corollary 4.4 (`\label{coro: nonlinear2}`, lines 1260–1266): Section 5 below.

## Formalization Notes

- **Zero dual-norm edge case under `0 * ∞ = 0` (`arXiv:2402.03942`, Section 4.1 Proposition 4.1
  line 921, Section 4.2 Proposition 4.2, and Section 4.4 Propositions 4.3–4.4)**: Section 1
  (Notations, line 237) adopts the extended-arithmetic convention `0 * ∞ = 0` (used in the proof of
  Theorem 3.1(c), line 611, to deduce that any `(0, d)`-weakly Lipschitz function is constant). In
  the proof of Proposition 4.1 (line 921), the inequality `|φ(z' - z)| ≤ L_φ d(z', z)` is asserted
  to hold immediately whenever `d(z', z) = ⟦z' - z⟧ = ∞`. However, when `L_φ = 0` and `⟦·⟧` takes
  the value `∞` outside a proper subspace on which `φ` vanishes — for instance in Example 4.1(ii)
  on `ℝ¹ × ℝ` with `⟦(x, y)⟧ = |x| + δ_{0}(y)` and `φ(x, y) = y - ⟨0, x⟩ = y` (`β = 0`), where
  `L_φ = ‖0‖_* = 0` — evaluating at `z' = (0, 1)` and `z = (0, 0)` gives `|φ(z') - φ(z)| = 1`
  whereas `L_φ d(z', z) = 0 * ∞ = 0` (formalized in
  `not_isWeakLipschitzAt_featureOnlyNorm_zero_counterexample`). On finite-cost vectors (`ϒ z ≠ ⊤`),
  `ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z` holds unconditionally
  (`abs_apply_le_extDualNorm_mul_of_ne_top`); globally on `Z`, weak `(L_φ, d)`-Lipschitzness holds
  under the sharp condition `0 < extDualNorm ϒ φ ∨ φ = 0` (`isWeakLipschitzAt_abs_linear_iff`,
  which holds automatically whenever `∀ z, ϒ z ≠ ⊤` via `extDualNorm_pos_or_eq_zero_of_ne_top`).
  Crucially, Corollaries 4.1–4.4 hold **unconditionally** as stated in the paper for all
  `extDualNorm ϒ φ ≥ 0`, because every distribution in a finite-radius Wasserstein ball admits a
  coupling concentrated on finite-cost pairs `d(z', z) < ∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### 1. Extended dual norm, asymptotic slope attainment, and binary classification cost -/

section SharedDefs

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Extended dual norm `L_φ = sup {|φ z| | ϒ z = 1}` of a linear functional `φ : Z →ₗ[ℝ] ℝ` with
respect to an extended nonnegative function `ϒ : Z → ℝ≥0∞` on a real vector space `Z`. -/
def extDualNorm (ϒ : Z → ℝ≥0∞) (φ : Z →ₗ[ℝ] ℝ) : ℝ :=
  sSup ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})

/-- Definitional equation for `extDualNorm`. -/
theorem extDualNorm_def (ϒ : Z → ℝ≥0∞) (φ : Z →ₗ[ℝ] ℝ) :
    extDualNorm ϒ φ = sSup ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}) := rfl

/-- Negating `φ` preserves `extDualNorm ϒ φ`. -/
@[simp, grind =]
theorem extDualNorm_neg (ϒ : Z → ℝ≥0∞) (φ : Z →ₗ[ℝ] ℝ) :
    extDualNorm ϒ (-φ) = extDualNorm ϒ φ := by
  have hfun : (fun z : Z ↦ |(-φ) z|) = fun z : Z ↦ |φ z| := funext fun z ↦ by simp
  rw [extDualNorm_def, extDualNorm_def, hfun]

/-- The extended dual norm of the zero functional vanishes. -/
@[simp, grind =]
theorem extDualNorm_zero (ϒ : Z → ℝ≥0∞) : extDualNorm ϒ (0 : Z →ₗ[ℝ] ℝ) = 0 := by
  rw [extDualNorm_def]
  rcases Set.eq_empty_or_nonempty {z : Z | ϒ z = 1} with hemp | ⟨z₀, hz₀⟩
  · simp [hemp]
  · have himg : ((fun z : Z ↦ |(0 : Z →ₗ[ℝ] ℝ) z|) '' {z : Z | ϒ z = 1}) = {0} := by
      ext r
      simp only [LinearMap.zero_apply, abs_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨z₀, hz₀, hr.symm⟩⟩
    rw [himg, csSup_singleton]

/-- Under `IsProperExtended ϒ` and `BddAbove`, `extDualNorm ϒ φ` is nonnegative. -/
theorem extDualNorm_nonneg {ϒ : Z → ℝ≥0∞} (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ}
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})) :
    0 ≤ extDualNorm ϒ φ := by
  obtain ⟨z₀, hz₀⟩ := isProperExtended_iff.1 hprop
  exact (abs_nonneg (φ z₀)).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)

/-- At any unit vector `ϒ z = 1`, `|φ z|` is bounded above by `extDualNorm ϒ φ`. -/
theorem abs_apply_le_extDualNorm_of_eq_one {ϒ : Z → ℝ≥0∞} {φ : Z →ₗ[ℝ] ℝ}
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})) {z : Z} (hz : ϒ z = 1) :
    |φ z| ≤ extDualNorm ϒ φ :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- **Unconditional finite-cost dual-norm bound**: whenever `ϒ z ≠ ⊤`,
`ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z`. -/
theorem abs_apply_le_extDualNorm_mul_of_ne_top {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})) {z : Z} (hz : ϒ z ≠ ⊤) :
    ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z := by
  by_cases hz0 : ϒ z = 0
  · simp [hker z hz0]
  · have hpos : 0 < (ϒ z).toReal := ENNReal.toReal_pos hz0 hz
    have hu : ϒ ((ϒ z).toReal⁻¹ • z) = 1 := hϒ.smul_inv_toReal_eq_one hz0 hz
    have hle : |φ ((ϒ z).toReal⁻¹ • z)| ≤ extDualNorm ϒ φ :=
      abs_apply_le_extDualNorm_of_eq_one hbdd hu
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hpos)] at hle
    have hmul : |φ z| ≤ extDualNorm ϒ φ * (ϒ z).toReal := by
      have h1 := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h1
    calc
      ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ * (ϒ z).toReal) :=
        ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (extDualNorm ϒ φ) * ENNReal.ofReal (ϒ z).toReal :=
        ENNReal.ofReal_mul (extDualNorm_nonneg hprop hbdd)
      _ = ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z := by rw [ENNReal.ofReal_toReal hz]

/-- If `extDualNorm ϒ φ = 0`, then `φ` vanishes on every vector of finite `ϒ`-value (`ϒ z ≠ ⊤`). -/
theorem apply_eq_zero_of_extDualNorm_eq_zero_of_ne_top {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hzero : extDualNorm ϒ φ = 0) {z : Z} (hz : ϒ z ≠ ⊤) :
    φ z = 0 := by
  have hle := abs_apply_le_extDualNorm_mul_of_ne_top hϒ hprop hker hbdd hz
  simpa [hzero] using hle

/-- Whenever `ϒ` is finite everywhere (`∀ z, ϒ z ≠ ⊤`), the sharp dichotomy
`0 < extDualNorm ϒ φ ∨ φ = 0` holds automatically. -/
theorem extDualNorm_pos_or_eq_zero_of_ne_top {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})) (hfin : ∀ z, ϒ z ≠ ⊤) :
    0 < extDualNorm ϒ φ ∨ φ = 0 := by
  rcases eq_or_lt_of_le (extDualNorm_nonneg hprop hbdd) with h0 | hpos
  · exact Or.inr (LinearMap.ext fun z ↦
      apply_eq_zero_of_extDualNorm_eq_zero_of_ne_top hϒ hprop hker hbdd h0.symm (hfin z))
  · exact Or.inl hpos

/-- **Global extended dual-norm bound**: under `0 < extDualNorm ϒ φ ∨ φ = 0`,
`ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z` for all `z : Z` (including
`ϒ z = ⊤` under `0 * ⊤ = 0`). -/
theorem abs_apply_le_extDualNorm_mul {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) (z : Z) :
    ENNReal.ofReal |φ z| ≤ ENNReal.ofReal (extDualNorm ϒ φ) * ϒ z := by
  by_cases hz : ϒ z = ⊤
  · rcases hpos_or with hpos | rfl
    · rw [hz, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']; exact le_top
    · simp
  · exact abs_apply_le_extDualNorm_mul_of_ne_top hϒ hprop hker hbdd hz

/-- **Near-optimal unit vector selection**: when `0 < extDualNorm ϒ φ` and `0 < ε`, there exists
`v_tilde : Z` with `ϒ v_tilde = 1` and `extDualNorm ϒ φ - ε / 2 ≤ φ v_tilde` (choosing the sign via
evenness of `ϒ`). -/
theorem exists_unit_apply_ge_extDualNorm_sub {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v_tilde : Z, ϒ v_tilde = 1 ∧ extDualNorm ϒ φ - ε / 2 ≤ φ v_tilde := by
  have hS_ne : ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}).Nonempty := by
    by_contra hne
    have hemp : ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}) = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 hne
    rw [extDualNorm_def, hemp, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hlt : extDualNorm ϒ φ - ε / 2 < sSup ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}) := by
    rw [← extDualNorm_def]; linarith
  obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
  dsimp only at hv_gt
  have hv1 : ϒ v = 1 := hv
  rcases le_total 0 (φ v) with hφv | hφv
  · rw [abs_of_nonneg hφv] at hv_gt
    exact ⟨v, hv1, hv_gt.le⟩
  · rw [abs_of_nonpos hφv] at hv_gt
    exact ⟨-v, by rw [hϒ.map_neg, hv1], by rw [map_neg]; exact hv_gt.le⟩

/-- **Asymptotic slope-attainment condition** for a univariate function `h : ℝ → ℝ` with target
slope `L_h` above threshold `bound`: for every base point `t₀ : ℝ`, there exists a sequence
`t_seq : ℕ → ℝ` with `bound ≤ |t_seq k|`, `t_seq k ≠ 0`, and
`(h (t_seq k + t₀) - h t₀) / |t_seq k| → L_h` as `k → ∞`. -/
def IsAsymptoticallyTightSlope (L_h bound : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, ∃ t_seq : ℕ → ℝ,
    (∀ k, bound ≤ |t_seq k| ∧ t_seq k ≠ 0) ∧
      Tendsto (fun k ↦ (h (t_seq k + t₀) - h t₀) / |t_seq k|) atTop (nhds L_h)

/-- Definitional equation for `IsAsymptoticallyTightSlope`. -/
theorem isAsymptoticallyTightSlope_def (L_h bound : ℝ) (h : ℝ → ℝ) :
    IsAsymptoticallyTightSlope L_h bound h =
      (∀ t₀ : ℝ, ∃ t_seq : ℕ → ℝ,
        (∀ k, bound ≤ |t_seq k| ∧ t_seq k ≠ 0) ∧
          Tendsto (fun k ↦ (h (t_seq k + t₀) - h t₀) / |t_seq k|) atTop (nhds L_h)) := rfl

/-- Characterization of `IsAsymptoticallyTightSlope`. -/
@[simp, grind =]
theorem isAsymptoticallyTightSlope_iff {L_h bound : ℝ} {h : ℝ → ℝ} :
    IsAsymptoticallyTightSlope L_h bound h ↔
      ∀ t₀ : ℝ, ∃ t_seq : ℕ → ℝ,
        (∀ k, bound ≤ |t_seq k| ∧ t_seq k ≠ 0) ∧
          Tendsto (fun k ↦ (h (t_seq k + t₀) - h t₀) / |t_seq k|) atTop (nhds L_h) := Iff.rfl

/-- Antitonicity of `IsAsymptoticallyTightSlope` in the magnitude threshold `bound`. -/
theorem IsAsymptoticallyTightSlope.anti_bound {L_h bound₁ bound₂ : ℝ} (hb : bound₁ ≤ bound₂)
    {h : ℝ → ℝ} (hH2 : IsAsymptoticallyTightSlope L_h bound₂ h) :
    IsAsymptoticallyTightSlope L_h bound₁ h := by
  intro t₀
  obtain ⟨t_seq, hseq, htend⟩ := hH2 t₀
  exact ⟨t_seq, fun k ↦ ⟨hb.trans (hseq k).1, (hseq k).2⟩, htend⟩

/-- Sufficient condition for `IsAsymptoticallyTightSlope` at any `bound : ℝ` when the difference
quotients `(h (t + t₀) - h t₀) / t` converge to `L_h` as `t → +∞`. -/
theorem isAsymptoticallyTightSlope_of_tendsto_atTop {L_h : ℝ} (bound : ℝ) {h : ℝ → ℝ}
    (htend : ∀ t₀ : ℝ, Tendsto (fun t : ℝ ↦ (h (t + t₀) - h t₀) / t) atTop (nhds L_h)) :
    IsAsymptoticallyTightSlope L_h bound h := by
  intro t₀
  let M : ℝ := max (|bound| + 1) 1
  let t_seq : ℕ → ℝ := fun k ↦ M + (k : ℝ)
  have hM_one : 1 ≤ M := le_max_right _ _
  have hM_bound : bound ≤ M :=
    (le_abs_self bound).trans ((by linarith : |bound| ≤ |bound| + 1).trans (le_max_left _ _))
  have ht_pos : ∀ k : ℕ, 0 < t_seq k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [t_seq]; linarith
  refine ⟨t_seq, fun k ↦ ⟨?_, (ht_pos k).ne'⟩, ?_⟩
  · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [abs_of_pos (ht_pos k)]; dsimp [t_seq]; linarith
  · have ht_top : Tendsto t_seq atTop atTop := tendsto_atTop.2 fun b ↦ by
      obtain ⟨K, hK⟩ := exists_nat_ge (b - M)
      exact eventually_atTop.2 ⟨K, fun k hk ↦ by
        have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
        dsimp [t_seq]; linarith⟩
    refine ((htend t₀).comp ht_top).congr fun k ↦ ?_
    dsimp [Function.comp_def]; rw [abs_of_pos (ht_pos k)]

/-- Sufficient condition for `IsAsymptoticallyTightSlope` at any `bound : ℝ` when
`(h (-s + t₀) - h t₀) / s → L_h` as `s → +∞`. -/
theorem isAsymptoticallyTightSlope_of_tendsto_neg_atTop {L_h : ℝ} (bound : ℝ) {h : ℝ → ℝ}
    (htend : ∀ t₀ : ℝ, Tendsto (fun s : ℝ ↦ (h (-s + t₀) - h t₀) / s) atTop (nhds L_h)) :
    IsAsymptoticallyTightSlope L_h bound h := by
  have hneg : IsAsymptoticallyTightSlope L_h bound (fun s ↦ h (-s)) :=
    isAsymptoticallyTightSlope_of_tendsto_atTop bound fun u₀ ↦ by
      simpa [neg_add_rev, add_comm] using htend (-u₀)
  intro t₀
  obtain ⟨s_seq, hseq, hlim⟩ := hneg (-t₀)
  refine ⟨fun k ↦ -s_seq k, fun k ↦ ⟨by simpa using (hseq k).1, neg_ne_zero.2 (hseq k).2⟩, ?_⟩
  refine hlim.congr fun k ↦ ?_
  dsimp only; rw [abs_neg, show -(s_seq k + -t₀) = -s_seq k + t₀ by ring, neg_neg]

/-- Sufficient condition for `IsAsymptoticallyTightSlope` at any `bound : ℝ` when the difference
quotients `(h (t + t₀) - h t₀) / |t|` converge to `L_h` as `t → -∞`. -/
theorem isAsymptoticallyTightSlope_of_tendsto_atBot {L_h : ℝ} (bound : ℝ) {h : ℝ → ℝ}
    (htend : ∀ t₀ : ℝ, Tendsto (fun t : ℝ ↦ (h (t + t₀) - h t₀) / |t|) atBot (nhds L_h)) :
    IsAsymptoticallyTightSlope L_h bound h := by
  refine isAsymptoticallyTightSlope_of_tendsto_neg_atTop bound fun t₀ ↦ ?_
  refine ((htend t₀).comp tendsto_neg_atTop_atBot).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  dsimp [Function.comp_def]; rw [abs_neg, abs_of_pos hs]

/-- Extended binary classification cost `d((x', y'), (x, y)) = ϒ (x' - x) + δ_{0}(y' - y)` on
`X × BinaryLabel`. -/
def extBinaryCost {X : Type*} [AddGroup X] (ϒ : X → ℝ≥0∞) (z' z : X × BinaryLabel) : ℝ≥0∞ :=
  ϒ (z'.1 - z.1) + setIndicator {0} ((z'.2 : ℝ) - (z.2 : ℝ))

/-- Definitional equation for `extBinaryCost`. -/
theorem extBinaryCost_def {X : Type*} [AddGroup X] (ϒ : X → ℝ≥0∞) (z' z : X × BinaryLabel) :
    extBinaryCost ϒ z' z = ϒ (z'.1 - z.1) + setIndicator {0} ((z'.2 : ℝ) - (z.2 : ℝ)) := rfl

/-- When the binary labels agree, `extBinaryCost ϒ` reduces to `ϒ (z'.1 - z.1)`. -/
theorem extBinaryCost_same_snd {X : Type*} [AddGroup X] (ϒ : X → ℝ≥0∞)
    {z' z : X × BinaryLabel} (hy : z'.2 = z.2) :
    extBinaryCost ϒ z' z = ϒ (z'.1 - z.1) := by
  simp [extBinaryCost_def, hy]

/-- When the binary labels differ, `extBinaryCost ϒ` evaluates to `⊤`. -/
theorem extBinaryCost_eq_top_of_snd_ne {X : Type*} [AddGroup X] (ϒ : X → ℝ≥0∞)
    {z' z : X × BinaryLabel} (hy : z'.2 ≠ z.2) :
    extBinaryCost ϒ z' z = ⊤ := by
  have hne : (z'.2 : ℝ) - (z.2 : ℝ) ≠ 0 := fun h ↦ hy (Subtype.ext (sub_eq_zero.1 h))
  simp [extBinaryCost_def, hne]

/-- Under `IsAbsHomogeneous ϒ` and joint measurability of `(x', x) ↦ ϒ (x' - x)`,
`extBinaryCost ϒ` is a cost function on `X × BinaryLabel`. -/
theorem isCostFunction_extBinaryCost {X : Type*} [AddCommGroup X] [Module ℝ X]
    [MeasurableSpace X] {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hmeas : Measurable fun p : X × X ↦ ϒ (p.1 - p.2)) :
    IsCostFunction (extBinaryCost ϒ) := by
  have hm1 : Measurable fun q : (X × BinaryLabel) × (X × BinaryLabel) ↦ ϒ (q.1.1 - q.2.1) :=
    hmeas.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hm2_sub : Measurable fun q : (X × BinaryLabel) × (X × BinaryLabel) ↦
      (q.1.2 : ℝ) - (q.2.2 : ℝ) :=
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).sub
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
  have hm2 : Measurable fun q : (X × BinaryLabel) × (X × BinaryLabel) ↦
      setIndicator {(0 : ℝ)} ((q.1.2 : ℝ) - (q.2.2 : ℝ)) :=
    (measurable_setIndicator (measurableSet_singleton 0)).comp hm2_sub
  exact isCostFunction_iff.2 ⟨hm1.add hm2, fun z ↦ by simp [extBinaryCost_def, hϒ.map_zero]⟩

/-- Specializing `extBinaryCost` to `coordExtendedNorm e` recovers `binaryFeatureCost e`. -/
@[simp, grind =]
theorem extBinaryCost_coordExtendedNorm_eq_binaryFeatureCost {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin n → ℝ))
    (z' z : (Fin n → ℝ) × BinaryLabel) :
    extBinaryCost (coordExtendedNorm e) z' z = binaryFeatureCost e z' z := by
  rw [extBinaryCost_def, coordExtendedNorm_def, binaryFeatureCost_def]

end SharedDefs

/-! ### Internal nonexpansive, step-attainment, and Wasserstein coupling helpers -/

section PrivateHelpers

private lemma abs_max_zero_sub_le (a b τ : ℝ) :
    |max 0 (a - τ) - max 0 (b - τ)| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  rcases le_total 0 (a - τ) with ha | ha <;> rcases le_total 0 (b - τ) with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith

private lemma abs_max_zero_abs_sub_le (a b τ : ℝ) :
    |max 0 (|a| - τ) - max 0 (|b| - τ)| ≤ |a - b| :=
  (abs_max_zero_sub_le |a| |b| τ).trans (abs_abs_sub_abs_le_abs_sub a b)

private lemma isWeakLipschitzAt_of_abs_sub_le {W : Type*} {d : W → W → ℝ≥0∞} {S : Set W} {L : ℝ}
    {g f : W → ℝ} (hg : IsWeakLipschitzAt d S L g)
    (hle : ∀ w' w : W, |f w' - f w| ≤ |g w' - g w|) :
    IsWeakLipschitzAt d S L f :=
  isWeakLipschitzAt_iff.2 ⟨hg.nonneg, fun w hw w' ↦
    (ENNReal.ofReal_le_ofReal (hle w' w)).trans (hg.bound hw w')⟩

private lemma isWeakLipschitzAt_comp_of_lipschitzWith {W : Type*} {d : W → W → ℝ≥0∞} {S : Set W}
    {L : ℝ} {g : W → ℝ} (hg : IsWeakLipschitzAt d S L g) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hLip_h : LipschitzWith L_h h) :
    IsWeakLipschitzAt d S ((L_h : ℝ) * L) (fun w ↦ h (g w)) := by
  refine isWeakLipschitzAt_iff.2 ⟨mul_nonneg L_h.coe_nonneg hg.nonneg, fun w hw w' ↦ ?_⟩
  have hdist : |h (g w') - h (g w)| ≤ (L_h : ℝ) * |g w' - g w| := by
    simpa [Real.dist_eq] using hLip_h.dist_le_mul (g w') (g w)
  calc
    ENNReal.ofReal |h (g w') - h (g w)|
      ≤ ENNReal.ofReal ((L_h : ℝ) * |g w' - g w|) := ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal (L_h : ℝ) * ENNReal.ofReal |g w' - g w| :=
        ENNReal.ofReal_mul L_h.coe_nonneg
    _ ≤ ENNReal.ofReal (L_h : ℝ) * (ENNReal.ofReal L * d w' w) := by
        gcongr; exact hg.bound hw w'
    _ = ENNReal.ofReal ((L_h : ℝ) * L) * d w' w := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul L_h.coe_nonneg]

private def HasPosStep {W : Type*} (d : W → W → ℝ≥0∞) (L : ℝ) (f : W → ℝ) : Prop :=
  (∀ w : W, d w w = 0) ∧
    ∀ ε > 0, ∃ c : ℝ, L - ε / 2 ≤ c ∧
      ∀ (w : W) (σ : ℝ), 0 ≤ σ → ∃ w' : W, d w' w = ENNReal.ofReal σ ∧ f w' = f w + σ * c

private def HasSignedStep {W : Type*} (d : W → W → ℝ≥0∞) (L : ℝ) (g : W → ℝ) : Prop :=
  (∀ w : W, d w w = 0) ∧
    ∀ ε > 0, ∃ c : ℝ, L - ε / 2 ≤ c ∧
      ∀ (w : W) (s σ : ℝ), |s| = 1 → 0 ≤ σ →
        ∃ w' : W, d w' w = ENNReal.ofReal σ ∧ g w' = g w + s * (σ * c)

private lemma HasSignedStep.toPos {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ} {g : W → ℝ}
    (hg : HasSignedStep d L g) : HasPosStep d L g :=
  ⟨hg.1, fun ε hε ↦ by
    obtain ⟨c, hc, hstep⟩ := hg.2 ε hε
    exact ⟨c, hc, fun w σ hσ ↦ by
      obtain ⟨w', hd_eq, hg_eq⟩ := hstep w 1 σ (by norm_num) hσ
      exact ⟨w', hd_eq, by simpa using hg_eq⟩⟩⟩

private lemma HasSignedStep.neg_toPos {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ} {g : W → ℝ}
    (hg : HasSignedStep d L g) : HasPosStep d L (fun w ↦ -g w) :=
  ⟨hg.1, fun ε hε ↦ by
    obtain ⟨c, hc, hstep⟩ := hg.2 ε hε
    exact ⟨c, hc, fun w σ hσ ↦ by
      obtain ⟨w', hd_eq, hg_eq⟩ := hstep w (-1) σ (by norm_num) hσ
      exact ⟨w', hd_eq, by linarith⟩⟩⟩

private lemma HasSignedStep.abs_sub_toPos {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ} (hL : 0 < L)
    {g : W → ℝ} (hg : HasSignedStep d L g) (τ : ℝ) :
    HasPosStep d L (fun w ↦ |τ - g w|) := by
  refine ⟨hg.1, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min ε L
  obtain ⟨c, hc, hstep⟩ := hg.2 ε' (lt_min hε hL)
  have hc_ge : L - ε / 2 ≤ c := (by linarith [min_le_left ε L] : L - ε / 2 ≤ L - ε' / 2).trans hc
  have hc_pos : 0 < c := by linarith [min_le_right ε L]
  refine ⟨c, hc_ge, fun w σ hσ ↦ ?_⟩
  obtain ⟨w', hd_eq, hg_eq⟩ := hstep w (-paperSign (τ - g w)) σ (by simp) hσ
  refine ⟨w', hd_eq, ?_⟩
  have hval : τ - g w' = (τ - g w) + paperSign (τ - g w) * (σ * c) := by linarith
  dsimp only
  rw [hval, abs_add_paperSign_mul (mul_nonneg hσ hc_pos.le)]

private lemma HasPosStep.isApproxTightAtRadius_hinge {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ}
    (hL : 0 < L) {f : W → ℝ} (hf : HasPosStep d L f) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightAtRadius d Set.univ L δ (fun w ↦ max 0 (f w - τ)) := by
  refine isApproxTightAtRadius_iff.2 fun ε hε w _ ↦ ?_
  obtain ⟨c, hc_ge, hstep⟩ := hf.2 ε hε.1
  have hc_pos : 0 < c := by linarith [hL, hε.1, hε.2]
  rcases le_or_gt τ (f w) with hτ | hτ
  · obtain ⟨w', hd_eq, hf_eq⟩ := hstep w δ hδ.le
    refine ⟨w', hd_eq.symm.le, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
    rw [hd_eq, ENNReal.toReal_ofReal hδ.le, hf_eq,
      max_eq_right (by linarith [mul_pos hδ hc_pos]), max_eq_right (by linarith)]
    nlinarith [hε.1]
  · let σ : ℝ := 2 * (τ - f w) / ε + δ
    have hσ_ge : δ ≤ σ := by
      have hdiv : 0 < 2 * (τ - f w) / ε := div_pos (by linarith) hε.1
      dsimp [σ]; linarith
    have hσ_pos : 0 < σ := hδ.trans_le hσ_ge
    obtain ⟨w', hd_eq, hf_eq⟩ := hstep w σ hσ_pos.le
    refine ⟨w', hd_eq ▸ ENNReal.ofReal_le_ofReal hσ_ge, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
    have hw0 : max 0 (f w - τ) = 0 := max_eq_left (by linarith)
    rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le, hw0, sub_zero, hf_eq]
    have h1 : τ - f w ≤ ε / 2 * σ := by
      have hdiv : 2 * (τ - f w) / ε ≤ σ := by dsimp [σ]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hε.1.le
      rw [mul_div_cancel₀ _ hε.1.ne'] at hmul
      linarith
    exact (by nlinarith : (L - ε) * σ ≤ f w + σ * c - τ).trans (le_max_right 0 _)

private lemma HasPosStep.isApproxTightRpow_hinge {W : Type*} [MeasurableSpace W]
    (P_N : Measure W) {d : W → W → ℝ≥0∞} {L : ℝ} (hL : 0 < L) {f : W → ℝ}
    (hf : HasPosStep d L f) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightRpow P_N d Set.univ r L δ (fun w ↦ max 0 (f w - τ)) := by
  let ψ : W → ℝ := fun w ↦ max 0 (f w - τ)
  by_cases hI : ∫ u, ψ u ^ r ∂P_N = 0
  · exact (isApproxTightRpow_iff_isApproxTightAtRadius_of_integral_eq_zero hI).2
      (hf.isApproxTightAtRadius_hinge hL hδ τ)
  · refine isApproxTightRpow_iff.2 fun ε hε w _ ↦ ?_
    obtain ⟨c, hc_ge, hstep⟩ := hf.2 ε hε.1
    have hc_pos : 0 < c := by linarith [hL, hε.1, hε.2]
    have hI_pos : 0 < ∫ u, ψ u ^ r ∂P_N :=
      lt_of_le_of_ne (integral_nonneg fun u ↦ Real.rpow_nonneg (le_max_left 0 _) r) (Ne.symm hI)
    have ha_pos : 0 < (∫ u, ψ u ^ r ∂P_N) ^ (1 / r) := Real.rpow_pos_of_pos hI_pos _
    rcases le_or_gt (f w) τ with hτ | hτ
    · have hψw : ψ w = 0 := max_eq_left (by linarith)
      refine ⟨w, by simp [hf.1 w], ?_, by simp [hf.1 w]⟩
      rw [hf.1 w, ENNReal.toReal_zero, targetDistSet_of_ne_zero hI, hψw]
      simp
    · have hψw_pos : 0 < ψ w := (by linarith : 0 < f w - τ).trans_le (le_max_right 0 _)
      let σ : ℝ := ψ w / (∫ u, ψ u ^ r ∂P_N) ^ (1 / r) * δ
      have hσ_pos : 0 < σ := mul_pos (div_pos hψw_pos ha_pos) hδ
      obtain ⟨w', hd_eq, hf_eq⟩ := hstep w σ hσ_pos.le
      refine ⟨w', hd_eq ▸ ENNReal.ofReal_lt_top, ?_, ?_⟩
      · rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le, targetDistSet_of_ne_zero hI]
        exact Set.mem_singleton σ
      · rw [hd_eq, ENNReal.toReal_ofReal hσ_pos.le, hf_eq,
          max_eq_right (by linarith [mul_pos hσ_pos hc_pos]), max_eq_right (by linarith)]
        nlinarith [hε.1]

private lemma HasPosStep.isApproxTightAtRadius_of_nonneg {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ}
    (hL : 0 < L) {f : W → ℝ} (hf : HasPosStep d L f) (hf0 : ∀ w, 0 ≤ f w) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxTightAtRadius d Set.univ L δ f := by
  have heq : (fun w ↦ max 0 (f w - 0)) = f := funext fun w ↦ by simp [max_eq_right (hf0 w)]
  exact heq ▸ hf.isApproxTightAtRadius_hinge hL hδ 0

private lemma HasPosStep.isApproxTightRpow_of_nonneg {W : Type*} [MeasurableSpace W]
    (P_N : Measure W) {d : W → W → ℝ≥0∞} {L : ℝ} (hL : 0 < L) {f : W → ℝ}
    (hf : HasPosStep d L f) (hf0 : ∀ w, 0 ≤ f w) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxTightRpow P_N d Set.univ r L δ f := by
  have heq : (fun w ↦ max 0 (f w - 0)) = f := funext fun w ↦ by simp [max_eq_right (hf0 w)]
  exact heq ▸ hf.isApproxTightRpow_hinge P_N hL r hδ 0

private lemma isApproxTightAtRadius_comp_of_boundedStep {W : Type*} {d : W → W → ℝ≥0∞} {L : ℝ}
    (hL : 0 < L) (δ : ℝ) {g : W → ℝ}
    (hstep : ∀ ε > 0, ∃ c : ℝ, L - ε / 2 ≤ c ∧ c ≤ L ∧
      ∀ (w : W) (s σ : ℝ), |s| = 1 → 0 ≤ σ →
        ∃ w' : W, d w' w = ENNReal.ofReal σ ∧ g w' = g w + s * (σ * c))
    {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ}
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (L * δ) h) :
    IsApproxTightAtRadius d Set.univ ((L_h : ℝ) * L) δ (fun w ↦ h (g w)) := by
  refine isApproxTightAtRadius_iff.2 fun ε hε w _ ↦ ?_
  obtain ⟨c, hc_ge, hc_le, hmove⟩ := hstep (ε / (L_h : ℝ)) (div_pos hε.1 hLh_pos)
  have hε_div_lt : ε / (L_h : ℝ) < L := (div_lt_iff₀ hLh_pos).2 (by linarith [hε.2])
  have hc_pos : 0 < c := by linarith
  obtain ⟨t_seq, hseq, htend⟩ := hH2 (g w)
  have hev : ∀ᶠ k in atTop,
      (L_h : ℝ) - ε / (2 * c) < (h (t_seq k + g w) - h (g w)) / |t_seq k| :=
    htend.eventually (Ioi_mem_nhds (by linarith [div_pos hε.1 (by positivity : 0 < 2 * c)]))
  obtain ⟨k, hk⟩ := hev.exists
  let t : ℝ := t_seq k
  have ht_bound : L * δ ≤ |t| := (hseq k).1
  have ht_pos : 0 < |t| := abs_pos.2 (hseq k).2
  have hslope : ((L_h : ℝ) - ε / (2 * c)) * |t| ≤ h (t + g w) - h (g w) :=
    (lt_div_iff₀ ht_pos).1 hk |>.le
  obtain ⟨w', hd_eq, hg_eq⟩ := hmove w (paperSign t) (|t| / c) (abs_paperSign t)
    (div_nonneg ht_pos.le hc_pos.le)
  have hδ_le : δ ≤ |t| / c := calc
    δ = L * δ / L := (mul_div_cancel_left₀ δ hL.ne').symm
    _ ≤ |t| / L := div_le_div_of_nonneg_right ht_bound hL.le
    _ ≤ |t| / c := div_le_div_of_nonneg_left ht_pos.le hc_pos hc_le
  refine ⟨w', hd_eq ▸ ENNReal.ofReal_le_ofReal hδ_le, hd_eq ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [hd_eq, ENNReal.toReal_ofReal (div_nonneg ht_pos.le hc_pos.le)]
  have hgw' : g w' = t + g w := by
    rw [hg_eq, div_mul_cancel₀ |t| hc_pos.ne', ← paperSign_mul_self_eq_abs t, ← mul_assoc,
      paperSign_mul_self, one_mul, add_comm]
  rw [hgw']
  have hcoef : (L_h : ℝ) * L - ε ≤ (L_h : ℝ) * c - ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hc_ge hLh_pos.le
    have hsimp : (L_h : ℝ) * (L - ε / (L_h : ℝ) / 2) = (L_h : ℝ) * L - ε / 2 := by
      field_simp [hLh_pos.ne']
    linarith
  calc
    ((L_h : ℝ) * L - ε) * (|t| / c)
      ≤ ((L_h : ℝ) * c - ε / 2) * (|t| / c) :=
        mul_le_mul_of_nonneg_right hcoef (div_nonneg ht_pos.le hc_pos.le)
    _ = ((L_h : ℝ) - ε / (2 * c)) * |t| := by field_simp [hc_pos.ne']
    _ ≤ h (t + g w) - h (g w) := hslope

private lemma wdroWorstCase_eq_integral_of_eq_of_cost_ne_top {W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] {N : ℕ} (Z_data : Fin N → W) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : W → W → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) (δ : ℝ) {ℓ : W → ℝ} (hℓ_meas : Measurable ℓ)
    (hconst : ∀ w' w : W, d w' w ≠ ⊤ → ℓ w' = ℓ w) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase d r P_N δ ℓ = ((∫ w, ℓ w ∂P_N : ℝ) : EReal) ∧
      wdroWorstCaseReal d r P_N δ ℓ = ∫ w, ℓ w ∂P_N := by
  dsimp only
  let P_N : Measure W := MeasureTheory.finiteProbMeasure Z_data μ
  have hPN_prob : IsProbabilityMeasure P_N :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure Z_data hμ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hint_PN : Integrable ℓ P_N := MeasureTheory.integrable_finiteProbMeasure Z_data μ ℓ
  have hball_eq : ∀ P ∈ wassersteinBall d r P_N δ,
      Integrable ℓ P.toMeasure ∧ ∫ w, ℓ w ∂P.toMeasure = ∫ w, ℓ w ∂P_N := by
    intro P hP
    rw [mem_wassersteinBall_iff] at hP
    have hlt_cost : TauCeti.transportCost (fun p : W × W ↦ d p.1 p.2 ^ r) P.toMeasure P_N < ⊤ := by
      rw [← wassersteinDiscrepancy_rpow_eq_transportCost d hr0]
      exact ENNReal.rpow_lt_top_of_nonneg hr0.le (lt_of_le_of_lt hP ENNReal.ofReal_lt_top).ne
    obtain ⟨π, hπ, hcost_lt⟩ := TauCeti.transportCost_lt_iff.1 hlt_cost
    have hae_fin : ∀ᵐ p ∂π, d p.1 p.2 ^ r < ⊤ :=
      ae_lt_top (hd.measurable.pow_const r) hcost_lt.ne
    have hae_eq : ∀ᵐ p ∂π, ℓ p.1 = ℓ p.2 := hae_fin.mono fun p hp ↦
      hconst p.1 p.2 fun htop ↦ by
        rw [htop, ENNReal.top_rpow_of_pos hr0] at hp
        exact lt_irrefl ⊤ hp
    have hint2 : Integrable (fun p : W × W ↦ ℓ p.2) π := hπ.integrable_comp_snd hint_PN
    have hint1 : Integrable (fun p : W × W ↦ ℓ p.1) π :=
      hint2.congr (hae_eq.mono fun _ hp ↦ hp.symm)
    have hint_P : Integrable ℓ P.toMeasure :=
      (hπ.measurePreserving_fst.integrable_comp hℓ_meas.aestronglyMeasurable).1 hint1
    refine ⟨hint_P, ?_⟩
    calc
      ∫ w, ℓ w ∂P.toMeasure = ∫ p, ℓ p.1 ∂π :=
        (hπ.integral_comp_fst hℓ_meas.aestronglyMeasurable).symm
      _ = ∫ p, ℓ p.2 ∂π := integral_congr_ae hae_eq
      _ = ∫ w, ℓ w ∂P_N := hπ.integral_comp_snd hℓ_meas.aestronglyMeasurable
  let P₀ : ProbabilityMeasure W := ⟨P_N, hPN_prob⟩
  have hP₀_mem : P₀ ∈ wassersteinBall d r P_N δ := self_mem_wassersteinBall hd hr P₀ δ
  refine ⟨?_, ?_⟩
  · rw [wdroWorstCase_def]
    refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
    · obtain ⟨hint_P, heq_P⟩ := hball_eq P hP
      rw [erealExpect_of_integrable hint_P, heq_P]
    · calc
        ((∫ w, ℓ w ∂P_N : ℝ) : EReal) = erealExpect P₀.toMeasure ℓ :=
          (erealExpect_of_integrable hint_PN).symm
        _ ≤ ⨆ P ∈ wassersteinBall d r P_N δ, erealExpect P.toMeasure ℓ :=
          le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ℓ) P₀ hP₀_mem
  · rw [wdroWorstCaseReal_def]
    have himg : ((fun P : ProbabilityMeasure W ↦ ∫ w, ℓ w ∂P.toMeasure) ''
        wassersteinBall d r P_N δ) = {∫ w, ℓ w ∂P_N} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨P, hP, hy⟩ ↦ hy.symm.trans (hball_eq P hP).2, fun hy ↦ ⟨P₀, hP₀_mem, hy.symm⟩⟩
    rw [himg, csSup_singleton]

private lemma wdroWorstCase_and_real_rpow_eq_of_cases {W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] {N : ℕ} (Z_data : Fin N → W) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : W → W → ℝ≥0∞} (hd : IsCostFunction d) {r L δ : ℝ}
    (hr : 1 ≤ r) (hL : 0 ≤ L) (hδ : 0 < δ) (ψ : W → ℝ) (hψ_meas : Measurable ψ)
    (hψ0 : ∀ w, 0 ≤ ψ w)
    (hzero : L = 0 → ∀ w' w : W, d w' w ≠ ⊤ → ψ w' = ψ w)
    (hpos_lip : 0 < L → IsWeakLipschitzAt d Set.univ L ψ)
    (hpos_A2 : 0 < L → IsApproxTightAtRadius d Set.univ L δ ψ)
    (hpos_B : 0 < L → 1 < r →
      IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d Set.univ r L δ ψ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun w ↦ ψ w ^ r
    wdroWorstCaseReal d r P_N δ ℓ = ((∫ w, ℓ w ∂P_N) ^ (1 / r) + L * δ) ^ r ∧
      wdroWorstCase d r P_N δ ℓ =
        ((((∫ w, ℓ w ∂P_N) ^ (1 / r) + L * δ) ^ r : ℝ) : EReal) := by
  dsimp only
  let P_N : Measure W := MeasureTheory.finiteProbMeasure Z_data μ
  let ℓ : W → ℝ := fun w ↦ ψ w ^ r
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hℓ_meas : Measurable ℓ := (Real.continuous_rpow_const hr0).measurable.comp hψ_meas
  have hℓ0 : ∀ w, 0 ≤ ℓ w := fun w ↦ Real.rpow_nonneg (hψ0 w) r
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · subst hL0
    have hconst : ∀ w' w : W, d w' w ≠ ⊤ → ℓ w' = ℓ w := fun w' w htop ↦ by
      dsimp [ℓ]; rw [hzero rfl w' w htop]
    obtain ⟨hE, hR⟩ := wdroWorstCase_eq_integral_of_eq_of_cost_ne_top Z_data hμ hd hr δ hℓ_meas
      hconst
    have hreg : ((∫ w, ℓ w ∂P_N) ^ (1 / r) + 0 * δ) ^ r = ∫ w, ℓ w ∂P_N := by
      rw [← wdroRegBound_def]
      exact wdroRegBound_zero_lip P_N hr δ (Or.inr hℓ0)
    rw [hreg]; exact ⟨hR, hE⟩
  · have hLip_range : IsWeakLipschitzAt d (Set.range Z_data) L ψ :=
      (hpos_lip hL_pos).mono_set (Set.subset_univ (Set.range Z_data))
    rcases eq_or_lt_of_le hr with rfl | hr_gt
    · have hℓ_eq : ℓ = ψ := funext fun w ↦ Real.rpow_one (ψ w)
      have hA2_range : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ :=
        (hpos_A2 hL_pos).mono_set (Set.subset_univ (Set.range Z_data))
      have hR := wdroWorstCaseReal_one_eq Z_data hμ hd hL_pos hδ hψ_meas hLip_range hA2_range
      have hE := (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one Z_data hμ hd hL_pos hδ
        hψ_meas hLip_range hA2_range).2
      change wdroWorstCaseReal d 1 P_N δ ℓ = ((∫ w, ℓ w ∂P_N) ^ (1 / (1 : ℝ)) + L * δ) ^ (1 : ℝ) ∧
        wdroWorstCase d 1 P_N δ ℓ =
          ((((∫ w, ℓ w ∂P_N) ^ (1 / (1 : ℝ)) + L * δ) ^ (1 : ℝ) : ℝ) : EReal)
      rw [hℓ_eq]
      simp only [div_self one_ne_zero, Real.rpow_one]
      exact ⟨hR, hE⟩
    · have hB_range : IsApproxTightRpow P_N d (Set.range Z_data) r L δ ψ :=
        (hpos_B hL_pos hr_gt).mono_set (Set.subset_univ (Set.range Z_data))
      have hR := wdroWorstCaseReal_rpow_eq_wdroRegBound Z_data hμ hd hr_gt hL_pos hδ hψ_meas hψ0
        hLip_range hB_range
      have hE := wdroWorstCase_rpow_eq_wdroRegBound Z_data hμ hd hr_gt hL_pos hδ hψ_meas hψ0
        hLip_range hB_range
      rw [wdroRegBound_def] at hE
      exact ⟨hR, hE⟩

private lemma wdroWorstCase_and_real_one_eq_of_cases {W : Type*} [MeasurableSpace W]
    [MeasurableSingletonClass W] {N : ℕ} (Z_data : Fin N → W) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : W → W → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (ψ : W → ℝ) (hψ_meas : Measurable ψ)
    (hzero : L = 0 → ∀ w' w : W, d w' w ≠ ⊤ → ψ w' = ψ w)
    (hpos_lip : 0 < L → IsWeakLipschitzAt d Set.univ L ψ)
    (hpos_A2 : 0 < L → IsApproxTightAtRadius d Set.univ L δ ψ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal d 1 P_N δ ψ = ∫ w, ψ w ∂P_N + L * δ ∧
      wdroWorstCase d 1 P_N δ ψ = ((∫ w, ψ w ∂P_N + L * δ : ℝ) : EReal) := by
  dsimp only
  let P_N : Measure W := MeasureTheory.finiteProbMeasure Z_data μ
  rcases eq_or_lt_of_le hL with hL0 | hL_pos
  · subst hL0
    obtain ⟨hE, hR⟩ := wdroWorstCase_eq_integral_of_eq_of_cost_ne_top Z_data hμ hd le_rfl δ
      hψ_meas (hzero rfl)
    simp only [zero_mul, add_zero]
    exact ⟨hR, hE⟩
  · have hLip_range : IsWeakLipschitzAt d (Set.range Z_data) L ψ :=
      (hpos_lip hL_pos).mono_set (Set.subset_univ (Set.range Z_data))
    have hA2_range : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ :=
      (hpos_A2 hL_pos).mono_set (Set.subset_univ (Set.range Z_data))
    exact ⟨wdroWorstCaseReal_one_eq Z_data hμ hd hL_pos hδ hψ_meas hLip_range hA2_range,
      (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one Z_data hμ hd hL_pos hδ hψ_meas
        hLip_range hA2_range).2⟩

end PrivateHelpers

/-! ### 2. Simple piecewise linear regression loss functions -/

section PiecewiseLinearRegression

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

private lemma hasSignedStep_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ}
    (hpos : 0 < extDualNorm ϒ φ) :
    HasSignedStep (fun z' z ↦ ϒ (z' - z)) (extDualNorm ϒ φ) (fun z ↦ φ z) := by
  refine ⟨fun z ↦ by simp [hϒ.map_zero], fun ε hε ↦ ?_⟩
  obtain ⟨v, hv1, hv_ge⟩ := exists_unit_apply_ge_extDualNorm_sub hϒ hpos hε
  refine ⟨φ v, hv_ge, fun z s σ hs hσ ↦ ⟨z + (s * σ) • v, ?_, ?_⟩⟩
  · dsimp only
    rw [add_sub_cancel_left, hϒ.apply, hv1, mul_one, abs_mul, hs, one_mul, abs_of_nonneg hσ]
  · dsimp only
    rw [map_add, map_smul, smul_eq_mul, mul_assoc]

private lemma linear_eq_of_sub_ne_top {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (h0 : extDualNorm ϒ φ = 0) {z' z : Z} (htop : ϒ (z' - z) ≠ ⊤) :
    φ z' = φ z := by
  have hsub := apply_eq_zero_of_extDualNorm_eq_zero_of_ne_top hϒ hprop hker hbdd h0 htop
  rwa [map_sub, sub_eq_zero] at hsub

/-- Weak `(extDualNorm ϒ φ, d)`-Lipschitzness of the linear functional `z ↦ φ z` on `Set.univ`
under `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) (fun z ↦ φ z) := by
  refine isWeakLipschitzAt_iff.2 ⟨extDualNorm_nonneg hprop hbdd, fun z _ z' ↦ ?_⟩
  rw [← map_sub]
  exact abs_apply_le_extDualNorm_mul hϒ hprop hker hbdd hpos_or (z' - z)

/-- Weak `(extDualNorm ϒ φ, d)`-Lipschitzness of `z ↦ |φ z|` on `Set.univ` under
`0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_abs_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) (fun z ↦ |φ z|) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_linear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ abs_abs_sub_abs_le_abs_sub (φ z') (φ z)

/-- Weak `(extDualNorm ϒ φ, d)`-Lipschitzness of `z ↦ max 0 (φ z - τ)` on `Set.univ` under
`0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_hinge_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) (τ : ℝ) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ)
      (fun z ↦ max 0 (φ z - τ)) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_linear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ abs_max_zero_sub_le (φ z') (φ z) τ

/-- Weak `(extDualNorm ϒ φ, d)`-Lipschitzness of `z ↦ max 0 (|φ z| - τ)` on `Set.univ` under
`0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_insensitive_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) (τ : ℝ) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ)
      (fun z ↦ max 0 (|φ z| - τ)) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_linear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ abs_max_zero_abs_sub_le (φ z') (φ z) τ

/-- **Sharp characterization of global weak Lipschitzness for `|φ z|`**: under `IsAbsHomogeneous ϒ`,
`IsProperExtended ϒ`, zero-kernel inclusion, and `BddAbove`, `z ↦ |φ z|` is weakly
`(extDualNorm ϒ φ, d)`-Lipschitz on `Set.univ` if and only if `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_abs_linear_iff {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1})) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) (fun z ↦ |φ z|) ↔
      0 < extDualNorm ϒ φ ∨ φ = 0 := by
  refine ⟨fun hLip ↦ ?_, isWeakLipschitzAt_abs_linear hϒ hprop hker hbdd⟩
  rcases eq_or_lt_of_le hLip.nonneg with h0 | hpos
  · right
    have hLip0 : IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ 0 (fun z ↦ |φ z|) :=
      h0 ▸ hLip
    ext z
    simpa using eq_const_of_isWeakLipschitzAt_zero Set.univ_nonempty hLip0 z 0
  · exact Or.inl hpos

/-- **Counterexample at `extDualNorm ϒ φ = 0` under `0 * ∞ = 0`**: on `(Fin 1 → ℝ) × ℝ` with
`ϒ = featureOnlyNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ))` (`ϒ(x, y) = ‖x‖ + δ_{0}(y)`) and
`φ(x, y) = y` (`β = 0`), `ϒ` is absolutely homogeneous and proper, `ϒ z = 0 → φ z = 0`, the unit
sphere image is bounded above with `extDualNorm ϒ φ = 0`, yet none of `|φ|`, `max 0 (φ - τ)`, or
`max 0 (|φ| - τ)` is weakly `(extDualNorm ϒ φ, d)`-Lipschitz on `Set.univ`. -/
theorem not_isWeakLipschitzAt_featureOnlyNorm_zero_counterexample :
    let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let ϒ := featureOnlyNorm e
    let φ : ((Fin 1 → ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (Fin 1 → ℝ) ℝ
    let d := fun z' z : (Fin 1 → ℝ) × ℝ ↦ ϒ (z' - z)
    IsAbsHomogeneous ϒ ∧
      IsProperExtended ϒ ∧
      (∀ z, ϒ z = 0 → φ z = 0) ∧
      BddAbove ((fun z ↦ |φ z|) '' {z | ϒ z = 1}) ∧
      extDualNorm ϒ φ = 0 ∧
      ¬ IsWeakLipschitzAt d Set.univ (extDualNorm ϒ φ) (fun z ↦ |φ z|) ∧
      (∀ τ : ℝ, ¬ IsWeakLipschitzAt d Set.univ (extDualNorm ϒ φ) (fun z ↦ max 0 (φ z - τ))) ∧
      (∀ τ : ℝ, ¬ IsWeakLipschitzAt d Set.univ (extDualNorm ϒ φ)
        (fun z ↦ max 0 (|φ z| - τ))) := by
  dsimp only
  let e := LinearEquiv.refl ℝ (Fin 1 → ℝ)
  let ϒ := featureOnlyNorm e
  let φ : ((Fin 1 → ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (Fin 1 → ℝ) ℝ
  have hϒ : IsAbsHomogeneous ϒ := isAbsHomogeneous_featureOnlyNorm e
  have hprop : IsProperExtended ϒ := isProperExtended_featureOnlyNorm e
  have hker : ∀ z, ϒ z = 0 → φ z = 0 := fun z hz ↦ by
    rw [(featureOnlyNorm_eq_zero_iff e z).1 hz, map_zero]
  have hy_eq_zero : ∀ z : (Fin 1 → ℝ) × ℝ, ϒ z = 1 → z.2 = 0 := fun z h1 ↦ by
    by_contra hne
    dsimp only [ϒ] at h1
    rw [featureOnlyNorm_def, setIndicator_of_notMem (by simpa using hne), add_top] at h1
    exact ENNReal.top_ne_one h1
  have himg_eq : ((fun z : (Fin 1 → ℝ) × ℝ ↦ |φ z|) '' {z | ϒ z = 1}) = {0} := by
    obtain ⟨z₀, hz₀⟩ := isProperExtended_iff.1 hprop
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨z, hz, hr⟩ ↦ by simp [← hr, φ, hy_eq_zero z hz],
      fun hr ↦ ⟨z₀, hz₀, by simp [hr, φ, hy_eq_zero z₀ hz₀]⟩⟩
  have hbdd : BddAbove ((fun z ↦ |φ z|) '' {z | ϒ z = 1}) := himg_eq ▸ bddAbove_singleton
  have hL0 : extDualNorm ϒ φ = 0 := by rw [extDualNorm_def, himg_eq, csSup_singleton]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hval : φ (0, 1) = 0 := by rw [h0]; rfl
    norm_num [φ] at hval
  refine ⟨hϒ, hprop, hker, hbdd, hL0, ?_, ?_, ?_⟩
  · rw [isWeakLipschitzAt_abs_linear_iff hϒ hprop hker hbdd, hL0]
    exact fun h ↦ h.elim (lt_irrefl 0) hφ_ne
  · intro τ hLip
    rw [hL0] at hLip
    have hconst := eq_const_of_isWeakLipschitzAt_zero Set.univ_nonempty hLip (0, |τ| + 1) (0, -|τ|)
    have hge : 1 ≤ max 0 ((|τ| + 1) - τ) :=
      (by linarith [le_abs_self τ] : 1 ≤ |τ| + 1 - τ).trans (le_max_right 0 _)
    have hle0 : max 0 (-|τ| - τ) = 0 := max_eq_left (by linarith [neg_le_abs τ])
    dsimp [φ] at hconst; linarith
  · intro τ hLip
    rw [hL0] at hLip
    have hconst := eq_const_of_isWeakLipschitzAt_zero Set.univ_nonempty hLip (0, |τ| + 1) (0, 0)
    dsimp [φ] at hconst
    rw [abs_of_pos (by positivity : 0 < |τ| + 1), abs_zero, zero_sub] at hconst
    rcases le_total 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ, max_eq_right (by linarith), max_eq_left (by linarith)] at hconst
      linarith
    · rw [abs_of_nonpos hτ, max_eq_right (by linarith), max_eq_right (by linarith)] at hconst
      linarith

/-- Approximate slope attainment `(A2)` on `Set.univ` for `z ↦ |φ z|` whenever
`0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightAtRadius_abs_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ}
    (hpos : 0 < extDualNorm ϒ φ) {δ : ℝ} (hδ : 0 < δ) :
    IsApproxTightAtRadius (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) δ
      (fun z ↦ |φ z|) := by
  have heq : (fun z : Z ↦ |0 - φ z|) = fun z ↦ |φ z| := funext fun z ↦ by simp
  exact heq ▸ ((hasSignedStep_linear hϒ hpos).abs_sub_toPos hpos 0).isApproxTightAtRadius_of_nonneg
    hpos (fun _ ↦ abs_nonneg _) hδ

/-- Approximate slope attainment `(A2)` on `Set.univ` for `z ↦ max 0 (φ z - τ)` whenever
`0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightAtRadius_hinge_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightAtRadius (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) δ
      (fun z ↦ max 0 (φ z - τ)) :=
  (hasSignedStep_linear hϒ hpos).toPos.isApproxTightAtRadius_hinge hpos hδ τ

/-- Approximate slope attainment `(A2)` on `Set.univ` for `z ↦ max 0 (|φ z| - τ)` whenever
`0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightAtRadius_insensitive_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightAtRadius (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) δ
      (fun z ↦ max 0 (|φ z| - τ)) := by
  have heq : (fun z : Z ↦ max 0 (|0 - φ z| - τ)) = fun z ↦ max 0 (|φ z| - τ) :=
    funext fun z ↦ by simp
  exact heq ▸ ((hasSignedStep_linear hϒ hpos).abs_sub_toPos hpos 0).isApproxTightAtRadius_hinge
    hpos hδ τ

/-- Approximate `r`-power slope attainment `(B)` on `Set.univ` for `z ↦ |φ z|` and any measure
`P_N` whenever `0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightRpow_abs_linear [MeasurableSpace Z] (P_N : Measure Z) {ϒ : Z → ℝ≥0∞}
    (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) (r : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    IsApproxTightRpow P_N (fun z' z ↦ ϒ (z' - z)) Set.univ r (extDualNorm ϒ φ) δ
      (fun z ↦ |φ z|) := by
  have heq : (fun z : Z ↦ |0 - φ z|) = fun z ↦ |φ z| := funext fun z ↦ by simp
  exact heq ▸ ((hasSignedStep_linear hϒ hpos).abs_sub_toPos hpos 0).isApproxTightRpow_of_nonneg
    P_N hpos (fun _ ↦ abs_nonneg _) r hδ

/-- Approximate `r`-power slope attainment `(B)` on `Set.univ` for `z ↦ max 0 (φ z - τ)` and any
measure `P_N` whenever `0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightRpow_hinge_linear [MeasurableSpace Z] (P_N : Measure Z) {ϒ : Z → ℝ≥0∞}
    (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) (r : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightRpow P_N (fun z' z ↦ ϒ (z' - z)) Set.univ r (extDualNorm ϒ φ) δ
      (fun z ↦ max 0 (φ z - τ)) :=
  (hasSignedStep_linear hϒ hpos).toPos.isApproxTightRpow_hinge P_N hpos r hδ τ

/-- Approximate `r`-power slope attainment `(B)` on `Set.univ` for `z ↦ max 0 (|φ z| - τ)` and any
measure `P_N` whenever `0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightRpow_insensitive_linear [MeasurableSpace Z] (P_N : Measure Z) {ϒ : Z → ℝ≥0∞}
    (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) (r : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightRpow P_N (fun z' z ↦ ϒ (z' - z)) Set.univ r (extDualNorm ϒ φ) δ
      (fun z ↦ max 0 (|φ z| - τ)) := by
  have heq : (fun z : Z ↦ max 0 (|0 - φ z| - τ)) = fun z ↦ max 0 (|φ z| - τ) :=
    funext fun z ↦ by simp
  exact heq ▸ ((hasSignedStep_linear hϒ hpos).abs_sub_toPos hpos 0).isApproxTightRpow_hinge
    P_N hpos r hδ τ

section RegressionCorollaries

variable [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
  {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
  (hprop : IsProperExtended ϒ) (hϒ_meas : Measurable fun p : Z × Z ↦ ϒ (p.1 - p.2))
  {φ : Z →ₗ[ℝ] ℝ} (hφ_meas : Measurable φ) (hker : ∀ z, ϒ z = 0 → φ z = 0)
  (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
include hμ hϒ hprop hϒ_meas hφ_meas hker hbdd

private lemma regression_rpow_pair {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (F : ℝ → ℝ)
    (hF_meas : Measurable F) (hF0 : ∀ t, 0 ≤ F t)
    (hlip : 0 < extDualNorm ϒ φ →
      IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) (fun z ↦ F (φ z)))
    (hA2 : 0 < extDualNorm ϒ φ →
      IsApproxTightAtRadius (fun z' z ↦ ϒ (z' - z)) Set.univ (extDualNorm ϒ φ) δ (fun z ↦ F (φ z)))
    (hB : 0 < extDualNorm ϒ φ →
      IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) (fun z' z ↦ ϒ (z' - z))
        Set.univ r (extDualNorm ϒ φ) δ (fun z ↦ F (φ z))) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z ↦ F (φ z) ^ r
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r ∧
      wdroWorstCase (fun z' z ↦ ϒ (z' - z)) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  wdroWorstCase_and_real_rpow_eq_of_cases Z_data hμ
    (isCostFunction_sub_of_isAbsHomogeneous hϒ hϒ_meas) hr (extDualNorm_nonneg hprop hbdd) hδ
    (fun z ↦ F (φ z)) (hF_meas.comp hφ_meas) (fun z ↦ hF0 (φ z))
    (fun h0 _ _ htop ↦ congrArg F (linear_eq_of_sub_ne_top hϒ hprop hker hbdd h0 htop))
    hlip hA2 fun hpos _ ↦ hB hpos

/-- **Exact WDRO regularization equivalence for `|φ z| ^ r` (`ℝ` form)**: for any empirical
distribution `P_N = finiteProbMeasure Z_data μ`, `1 ≤ r`, and `0 < δ`,
`wdroWorstCaseReal` equals `((∫ z, |φ z| ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r`. -/
theorem wdroWorstCaseReal_abs_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ |φ z| ^ r) =
      ((∫ z, |φ z| ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ abs
    continuous_abs.measurable abs_nonneg
    (fun hpos ↦ isWeakLipschitzAt_abs_linear hϒ hprop hker hbdd (Or.inl hpos))
    (fun hpos ↦ isApproxTightAtRadius_abs_linear hϒ hpos hδ)
    (fun hpos ↦ isApproxTightRpow_abs_linear _ hϒ hpos r hδ)).1

/-- **Exact WDRO regularization equivalence for `|φ z| ^ r` (`EReal` form)**. -/
theorem wdroWorstCase_abs_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ |φ z| ^ r) =
      ((((∫ z, |φ z| ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ abs
    continuous_abs.measurable abs_nonneg
    (fun hpos ↦ isWeakLipschitzAt_abs_linear hϒ hprop hker hbdd (Or.inl hpos))
    (fun hpos ↦ isApproxTightAtRadius_abs_linear hϒ hpos hδ)
    (fun hpos ↦ isApproxTightRpow_abs_linear _ hϒ hpos r hδ)).2

/-- **Exact WDRO regularization equivalence for `max 0 (φ z - τ) ^ r` (`ℝ` form)**. -/
theorem wdroWorstCaseReal_hinge_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ max 0 (φ z - τ) ^ r) =
      ((∫ z, max 0 (φ z - τ) ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ max 0 (t - τ))
    (measurable_const.max (measurable_id.sub measurable_const)) (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_hinge_linear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_hinge_linear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_hinge_linear _ hϒ hpos r hδ τ)).1

/-- **Exact WDRO regularization equivalence for `max 0 (φ z - τ) ^ r` (`EReal` form)**. -/
theorem wdroWorstCase_hinge_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ max 0 (φ z - τ) ^ r) =
      ((((∫ z, max 0 (φ z - τ) ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ max 0 (t - τ))
    (measurable_const.max (measurable_id.sub measurable_const)) (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_hinge_linear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_hinge_linear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_hinge_linear _ hϒ hpos r hδ τ)).2

/-- **Exact WDRO regularization equivalence for `max 0 (|φ z| - τ) ^ r` (`ℝ` form)**. -/
theorem wdroWorstCaseReal_insensitive_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ max 0 (|φ z| - τ) ^ r) =
      ((∫ z, max 0 (|φ z| - τ) ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ
    (fun t ↦ max 0 (|t| - τ))
    (measurable_const.max (continuous_abs.measurable.sub measurable_const))
    (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_insensitive_linear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_insensitive_linear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_insensitive_linear _ hϒ hpos r hδ τ)).1

/-- **Exact WDRO regularization equivalence for `max 0 (|φ z| - τ) ^ r` (`EReal` form)**. -/
theorem wdroWorstCase_insensitive_linear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (fun z' z ↦ ϒ (z' - z)) r P_N δ (fun z ↦ max 0 (|φ z| - τ) ^ r) =
      ((((∫ z, max 0 (|φ z| - τ) ^ r ∂P_N) ^ (1 / r) +
        extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  (regression_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ
    (fun t ↦ max 0 (|t| - τ))
    (measurable_const.max (continuous_abs.measurable.sub measurable_const))
    (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_insensitive_linear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_insensitive_linear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_insensitive_linear _ hϒ hpos r hδ τ)).2

end RegressionCorollaries

end PiecewiseLinearRegression

/-! ### 3. Nonlinear regression loss functions -/

section NonlinearRegression

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Weak `((L_h : ℝ) * extDualNorm ϒ φ, d)`-Lipschitzness of the nonlinear composition
`z ↦ h (φ z)` on `Set.univ` under `LipschitzWith L_h h` and `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_comp_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : Z →ₗ[ℝ] ℝ} (hker : ∀ z, ϒ z = 0 → φ z = 0)
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hLip_h : LipschitzWith L_h h) :
    IsWeakLipschitzAt (fun z' z ↦ ϒ (z' - z)) Set.univ ((L_h : ℝ) * extDualNorm ϒ φ)
      (fun z ↦ h (φ z)) :=
  isWeakLipschitzAt_comp_of_lipschitzWith (isWeakLipschitzAt_linear hϒ hprop hker hbdd hpos_or)
    hLip_h

/-- Approximate slope attainment `(A2)` on `Set.univ` for `z ↦ h (φ z)` whenever
`0 < extDualNorm ϒ φ`, `0 < (L_h : ℝ)`, and `IsAsymptoticallyTightSlope` holds above
`extDualNorm ϒ φ * δ`. -/
theorem isApproxTightAtRadius_comp_linear {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : Z →ₗ[ℝ] ℝ}
    (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
    (hpos : 0 < extDualNorm ϒ φ) (δ : ℝ) {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ))
    {h : ℝ → ℝ} (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    IsApproxTightAtRadius (fun z' z ↦ ϒ (z' - z)) Set.univ ((L_h : ℝ) * extDualNorm ϒ φ) δ
      (fun z ↦ h (φ z)) := by
  refine isApproxTightAtRadius_comp_of_boundedStep hpos δ (fun ε hε ↦ ?_) hLh_pos hH2
  obtain ⟨v, hv1, hv_ge⟩ := exists_unit_apply_ge_extDualNorm_sub hϒ hpos hε
  refine ⟨φ v, hv_ge, (le_abs_self _).trans (abs_apply_le_extDualNorm_of_eq_one hbdd hv1),
    fun z s σ hs hσ ↦ ⟨z + (s * σ) • v, ?_, ?_⟩⟩
  · rw [add_sub_cancel_left, hϒ.apply, hv1, mul_one, abs_mul, hs, one_mul, abs_of_nonneg hσ]
  · rw [map_add, map_smul, smul_eq_mul, mul_assoc]

section NonlinearRegressionCorollaries

variable [MeasurableSpace Z] [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z)
  {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ) {ϒ : Z → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
  (hprop : IsProperExtended ϒ) (hϒ_meas : Measurable fun p : Z × Z ↦ ϒ (p.1 - p.2))
  {φ : Z →ₗ[ℝ] ℝ} (hφ_meas : Measurable φ) (hker : ∀ z, ϒ z = 0 → φ z = 0)
  (hbdd : BddAbove ((fun z : Z ↦ |φ z|) '' {z : Z | ϒ z = 1}))
include hμ hϒ hprop hϒ_meas hφ_meas hker hbdd

private lemma comp_linear_one_pair {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ))
    {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) 1 P_N δ (fun z ↦ h (φ z)) =
      ∫ z, h (φ z) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ ∧
      wdroWorstCase (fun z' z ↦ ϒ (z' - z)) 1 P_N δ (fun z ↦ h (φ z)) =
        ((∫ z, h (φ z) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ : ℝ) : EReal) :=
  wdroWorstCase_and_real_one_eq_of_cases Z_data hμ
    (isCostFunction_sub_of_isAbsHomogeneous hϒ hϒ_meas)
    (mul_nonneg L_h.coe_nonneg (extDualNorm_nonneg hprop hbdd)) hδ (fun z ↦ h (φ z))
    (hLip_h.continuous.measurable.comp hφ_meas)
    (fun h0 _ _ htop ↦ congrArg h (linear_eq_of_sub_ne_top hϒ hprop hker hbdd
      ((mul_eq_zero.1 h0).resolve_left hLh_pos.ne') htop))
    (fun hpos ↦ isWeakLipschitzAt_comp_linear hϒ hprop hker hbdd
      (Or.inl (pos_of_mul_pos_right hpos L_h.coe_nonneg)) hLip_h)
    (fun hpos ↦ isApproxTightAtRadius_comp_linear hϒ hbdd
      (pos_of_mul_pos_right hpos L_h.coe_nonneg) δ hLh_pos hH2)

/-- **Exact `r = 1` WDRO regularization equivalence for nonlinear regression `z ↦ h (φ z)` (`ℝ`
form)**: holds unconditionally for all `extDualNorm ϒ φ ≥ 0`. -/
theorem wdroWorstCaseReal_comp_linear_one {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0}
    (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (fun z' z ↦ ϒ (z' - z)) 1 P_N δ (fun z ↦ h (φ z)) =
      ∫ z, h (φ z) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ :=
  (comp_linear_one_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hδ hLh_pos hLip_h hH2).1

/-- **Exact `r = 1` WDRO regularization equivalence for nonlinear regression `z ↦ h (φ z)` (`EReal`
form)**. -/
theorem wdroWorstCase_comp_linear_one {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ))
    {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (fun z' z ↦ ϒ (z' - z)) 1 P_N δ (fun z ↦ h (φ z)) =
      ((∫ z, h (φ z) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ : ℝ) : EReal) :=
  (comp_linear_one_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hδ hLh_pos hLip_h hH2).2

end NonlinearRegressionCorollaries

end NonlinearRegression

/-! ### 4. Linear binary classification loss functions -/

section LinearClassification

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private lemma hasSignedStep_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : X →ₗ[ℝ] ℝ}
    (hpos : 0 < extDualNorm ϒ φ) :
    HasSignedStep (extBinaryCost ϒ) (extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ (z.2 : ℝ) * φ z.1) := by
  refine ⟨fun z ↦ by simp [extBinaryCost_def, hϒ.map_zero], fun ε hε ↦ ?_⟩
  obtain ⟨v, hv1, hv_ge⟩ := exists_unit_apply_ge_extDualNorm_sub hϒ hpos hε
  refine ⟨φ v, hv_ge, fun z s σ hs hσ ↦ ⟨(z.1 + (s * (z.2 : ℝ) * σ) • v, z.2), ?_, ?_⟩⟩
  · simp only [extBinaryCost_def, sub_self, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)),
      add_zero, add_sub_cancel_left]
    rw [hϒ.apply, hv1, mul_one, abs_mul, abs_mul, hs, abs_coe_binaryLabel, one_mul, one_mul,
      abs_of_nonneg hσ]
  · dsimp only
    rw [map_add, map_smul, smul_eq_mul]
    have hy2 : (z.2 : ℝ) * (z.2 : ℝ) = 1 := mul_self_coe_binaryLabel z.2
    calc
      (z.2 : ℝ) * (φ z.1 + s * (z.2 : ℝ) * σ * φ v)
        = (z.2 : ℝ) * φ z.1 + ((z.2 : ℝ) * (z.2 : ℝ)) * (s * (σ * φ v)) := by ring
      _ = (z.2 : ℝ) * φ z.1 + s * (σ * φ v) := by rw [hy2, one_mul]

private lemma binaryLinear_eq_of_extBinaryCost_ne_top {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hL0 : extDualNorm ϒ φ = 0) {z' z : X × BinaryLabel} (htop : extBinaryCost ϒ z' z ≠ ⊤) :
    (z'.2 : ℝ) * φ z'.1 = (z.2 : ℝ) * φ z.1 := by
  have hy : z'.2 = z.2 := by
    by_contra hne
    exact htop (extBinaryCost_eq_top_of_snd_ne ϒ hne)
  rw [extBinaryCost_same_snd ϒ hy] at htop
  have hx := apply_eq_zero_of_extDualNorm_eq_zero_of_ne_top hϒ hprop hker hbdd hL0 htop
  rw [map_sub, sub_eq_zero] at hx
  rw [hy, hx]

/-- Weak `(extDualNorm ϒ φ, extBinaryCost ϒ)`-Lipschitzness of `(x, y) ↦ y * φ x` on `Set.univ`
under `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) :
    IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ (z.2 : ℝ) * φ z.1) := by
  refine isWeakLipschitzAt_iff.2 ⟨extDualNorm_nonneg hprop hbdd, fun z _ z' ↦ ?_⟩
  by_cases hy : z'.2 = z.2
  · rw [extBinaryCost_same_snd ϒ hy, hy, ← mul_sub, abs_mul, abs_coe_binaryLabel, one_mul,
      ← map_sub]
    exact abs_apply_le_extDualNorm_mul hϒ hprop hker hbdd hpos_or (z'.1 - z.1)
  · rw [extBinaryCost_eq_top_of_snd_ne ϒ hy]
    rcases hpos_or with hpos | rfl
    · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']; exact le_top
    · simp

/-- Weak `(extDualNorm ϒ φ, extBinaryCost ϒ)`-Lipschitzness of `(x, y) ↦ -(y * φ x)` on `Set.univ`
under `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_neg_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) :
    IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ -((z.2 : ℝ) * φ z.1)) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_binaryLinear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ by
      have hneg : -((z'.2 : ℝ) * φ z'.1) - -((z.2 : ℝ) * φ z.1) =
          -((z'.2 : ℝ) * φ z'.1 - (z.2 : ℝ) * φ z.1) := by ring
      rw [hneg, abs_neg]

/-- Weak `(extDualNorm ϒ φ, extBinaryCost ϒ)`-Lipschitzness of `(x, y) ↦ |τ - y * φ x|` on
`Set.univ` under `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_abs_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) (τ : ℝ) :
    IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ |τ - (z.2 : ℝ) * φ z.1|) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_binaryLinear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ by
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
      have hsub : (τ - (z'.2 : ℝ) * φ z'.1) - (τ - (z.2 : ℝ) * φ z.1) =
          -((z'.2 : ℝ) * φ z'.1 - (z.2 : ℝ) * φ z.1) := by ring
      rw [hsub, abs_neg]

/-- Weak `(extDualNorm ϒ φ, extBinaryCost ϒ)`-Lipschitzness of `(x, y) ↦ max 0 (τ - y * φ x)` on
`Set.univ` under `0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_hinge_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) (τ : ℝ) :
    IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ max 0 (τ - (z.2 : ℝ) * φ z.1)) :=
  isWeakLipschitzAt_of_abs_sub_le (isWeakLipschitzAt_binaryLinear hϒ hprop hker hbdd hpos_or)
    fun z' z ↦ by
      have h := abs_max_zero_sub_le (-((z'.2 : ℝ) * φ z'.1)) (-((z.2 : ℝ) * φ z.1)) (-τ)
      have h1 : -((z'.2 : ℝ) * φ z'.1) - -τ = τ - (z'.2 : ℝ) * φ z'.1 := by ring
      have h2 : -((z.2 : ℝ) * φ z.1) - -τ = τ - (z.2 : ℝ) * φ z.1 := by ring
      have h3 : -((z'.2 : ℝ) * φ z'.1) - -((z.2 : ℝ) * φ z.1) =
          -((z'.2 : ℝ) * φ z'.1 - (z.2 : ℝ) * φ z.1) := by ring
      rwa [h1, h2, h3, abs_neg] at h

/-- Approximate slope attainment `(A2)` on `Set.univ` for `(x, y) ↦ |τ - y * φ x|` whenever
`0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightAtRadius_abs_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : X →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightAtRadius (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ) δ
      (fun z : X × BinaryLabel ↦ |τ - (z.2 : ℝ) * φ z.1|) :=
  ((hasSignedStep_binaryLinear hϒ hpos).abs_sub_toPos hpos τ).isApproxTightAtRadius_of_nonneg
    hpos (fun _ ↦ abs_nonneg _) hδ

/-- Approximate slope attainment `(A2)` on `Set.univ` for `(x, y) ↦ max 0 (τ - y * φ x)` whenever
`0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightAtRadius_hinge_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : X →ₗ[ℝ] ℝ} (hpos : 0 < extDualNorm ϒ φ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightAtRadius (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ) δ
      (fun z : X × BinaryLabel ↦ max 0 (τ - (z.2 : ℝ) * φ z.1)) := by
  have heq : (fun z : X × BinaryLabel ↦ max 0 (-((z.2 : ℝ) * φ z.1) - -τ)) =
      fun z ↦ max 0 (τ - (z.2 : ℝ) * φ z.1) := funext fun z ↦ by ring_nf
  exact heq ▸ (hasSignedStep_binaryLinear hϒ hpos).neg_toPos.isApproxTightAtRadius_hinge
    hpos hδ (-τ)

/-- Approximate `r`-power slope attainment `(B)` on `Set.univ` for `(x, y) ↦ |τ - y * φ x|` and any
measure `P_N` whenever `0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightRpow_abs_binaryLinear [MeasurableSpace X]
    (P_N : Measure (X × BinaryLabel)) {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : X →ₗ[ℝ] ℝ}
    (hpos : 0 < extDualNorm ϒ φ) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightRpow P_N (extBinaryCost ϒ) Set.univ r (extDualNorm ϒ φ) δ
      (fun z : X × BinaryLabel ↦ |τ - (z.2 : ℝ) * φ z.1|) :=
  ((hasSignedStep_binaryLinear hϒ hpos).abs_sub_toPos hpos τ).isApproxTightRpow_of_nonneg
    P_N hpos (fun _ ↦ abs_nonneg _) r hδ

/-- Approximate `r`-power slope attainment `(B)` on `Set.univ` for `(x, y) ↦ max 0 (τ - y * φ x)`
and any measure `P_N` whenever `0 < extDualNorm ϒ φ` and `0 < δ`. -/
theorem isApproxTightRpow_hinge_binaryLinear [MeasurableSpace X]
    (P_N : Measure (X × BinaryLabel)) {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) {φ : X →ₗ[ℝ] ℝ}
    (hpos : 0 < extDualNorm ϒ φ) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (τ : ℝ) :
    IsApproxTightRpow P_N (extBinaryCost ϒ) Set.univ r (extDualNorm ϒ φ) δ
      (fun z : X × BinaryLabel ↦ max 0 (τ - (z.2 : ℝ) * φ z.1)) := by
  have heq : (fun z : X × BinaryLabel ↦ max 0 (-((z.2 : ℝ) * φ z.1) - -τ)) =
      fun z ↦ max 0 (τ - (z.2 : ℝ) * φ z.1) := funext fun z ↦ by ring_nf
  exact heq ▸ (hasSignedStep_binaryLinear hϒ hpos).neg_toPos.isApproxTightRpow_hinge
    P_N hpos r hδ (-τ)

section LinearClassificationCorollaries

variable [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ}
  (Z_data : Fin N → X × BinaryLabel) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
  {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) (hprop : IsProperExtended ϒ)
  (hϒ_meas : Measurable fun p : X × X ↦ ϒ (p.1 - p.2)) {φ : X →ₗ[ℝ] ℝ}
  (hφ_meas : Measurable φ) (hker : ∀ x, ϒ x = 0 → φ x = 0)
  (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
include hμ hϒ hprop hϒ_meas hφ_meas hker hbdd

private lemma binary_rpow_pair {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (F : ℝ → ℝ)
    (hF_meas : Measurable F) (hF0 : ∀ t, 0 ≤ F t)
    (hlip : 0 < extDualNorm ϒ φ →
      IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ)
        (fun z ↦ F ((z.2 : ℝ) * φ z.1)))
    (hA2 : 0 < extDualNorm ϒ φ →
      IsApproxTightAtRadius (extBinaryCost ϒ) Set.univ (extDualNorm ϒ φ) δ
        (fun z ↦ F ((z.2 : ℝ) * φ z.1)))
    (hB : 0 < extDualNorm ϒ φ →
      IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) (extBinaryCost ϒ) Set.univ r
        (extDualNorm ϒ φ) δ (fun z ↦ F ((z.2 : ℝ) * φ z.1))) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    let ℓ := fun z : X × BinaryLabel ↦ F ((z.2 : ℝ) * φ z.1) ^ r
    wdroWorstCaseReal (extBinaryCost ϒ) r P_N δ ℓ =
      ((∫ z, ℓ z ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r ∧
      wdroWorstCase (extBinaryCost ϒ) r P_N δ ℓ =
        ((((∫ z, ℓ z ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  wdroWorstCase_and_real_rpow_eq_of_cases Z_data hμ (isCostFunction_extBinaryCost hϒ hϒ_meas) hr
    (extDualNorm_nonneg hprop hbdd) hδ (fun z ↦ F ((z.2 : ℝ) * φ z.1))
    (hF_meas.comp ((measurable_subtype_coe.comp measurable_snd).mul (hφ_meas.comp measurable_fst)))
    (fun z ↦ hF0 ((z.2 : ℝ) * φ z.1))
    (fun h0 _ _ htop ↦
      congrArg F (binaryLinear_eq_of_extBinaryCost_ne_top hϒ hprop hker hbdd h0 htop))
    hlip hA2 fun hpos _ ↦ hB hpos

/-- **Exact WDRO regularization equivalence for `|τ - y * φ x| ^ r` on `X × BinaryLabel` (`ℝ`
form)**. -/
theorem wdroWorstCaseReal_abs_binaryLinear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (extBinaryCost ϒ) r P_N δ
      (fun z ↦ |τ - (z.2 : ℝ) * φ z.1| ^ r) =
      ((∫ z, |τ - (z.2 : ℝ) * φ z.1| ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r :=
  (binary_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ |τ - t|)
    (continuous_abs.measurable.comp (measurable_const.sub measurable_id)) (fun _ ↦ abs_nonneg _)
    (fun hpos ↦ isWeakLipschitzAt_abs_binaryLinear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_abs_binaryLinear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_abs_binaryLinear _ hϒ hpos r hδ τ)).1

/-- **Exact WDRO regularization equivalence for `|τ - y * φ x| ^ r` on `X × BinaryLabel` (`EReal`
form)**. -/
theorem wdroWorstCase_abs_binaryLinear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (extBinaryCost ϒ) r P_N δ
      (fun z ↦ |τ - (z.2 : ℝ) * φ z.1| ^ r) =
      ((((∫ z, |τ - (z.2 : ℝ) * φ z.1| ^ r ∂P_N) ^ (1 / r) +
        extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  (binary_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ |τ - t|)
    (continuous_abs.measurable.comp (measurable_const.sub measurable_id)) (fun _ ↦ abs_nonneg _)
    (fun hpos ↦ isWeakLipschitzAt_abs_binaryLinear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_abs_binaryLinear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_abs_binaryLinear _ hϒ hpos r hδ τ)).2

/-- **Exact WDRO regularization equivalence for `max 0 (τ - y * φ x) ^ r` on `X × BinaryLabel`
(`ℝ` form)**. -/
theorem wdroWorstCaseReal_hinge_binaryLinear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (extBinaryCost ϒ) r P_N δ
      (fun z ↦ max 0 (τ - (z.2 : ℝ) * φ z.1) ^ r) =
      ((∫ z, max 0 (τ - (z.2 : ℝ) * φ z.1) ^ r ∂P_N) ^ (1 / r) + extDualNorm ϒ φ * δ) ^ r :=
  (binary_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ max 0 (τ - t))
    (measurable_const.max (measurable_const.sub measurable_id)) (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_hinge_binaryLinear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_hinge_binaryLinear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_hinge_binaryLinear _ hϒ hpos r hδ τ)).1

/-- **Exact WDRO regularization equivalence for `max 0 (τ - y * φ x) ^ r` on `X × BinaryLabel`
(`EReal` form)**. -/
theorem wdroWorstCase_hinge_binaryLinear_rpow {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (τ : ℝ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (extBinaryCost ϒ) r P_N δ
      (fun z ↦ max 0 (τ - (z.2 : ℝ) * φ z.1) ^ r) =
      ((((∫ z, max 0 (τ - (z.2 : ℝ) * φ z.1) ^ r ∂P_N) ^ (1 / r) +
        extDualNorm ϒ φ * δ) ^ r : ℝ) : EReal) :=
  (binary_rpow_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hr hδ (fun t ↦ max 0 (τ - t))
    (measurable_const.max (measurable_const.sub measurable_id)) (fun _ ↦ le_max_left 0 _)
    (fun hpos ↦ isWeakLipschitzAt_hinge_binaryLinear hϒ hprop hker hbdd (Or.inl hpos) τ)
    (fun hpos ↦ isApproxTightAtRadius_hinge_binaryLinear hϒ hpos hδ τ)
    (fun hpos ↦ isApproxTightRpow_hinge_binaryLinear _ hϒ hpos r hδ τ)).2

end LinearClassificationCorollaries

end LinearClassification

/-! ### 5. Nonlinear binary classification loss functions -/

section NonlinearClassification

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Weak `((L_h : ℝ) * extDualNorm ϒ φ, extBinaryCost ϒ)`-Lipschitzness of
`(x, y) ↦ h (y * φ x)` on `Set.univ` under `LipschitzWith L_h h` and
`0 < extDualNorm ϒ φ ∨ φ = 0`. -/
theorem isWeakLipschitzAt_comp_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    (hprop : IsProperExtended ϒ) {φ : X →ₗ[ℝ] ℝ} (hker : ∀ x, ϒ x = 0 → φ x = 0)
    (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos_or : 0 < extDualNorm ϒ φ ∨ φ = 0) {L_h : ℝ≥0} {h : ℝ → ℝ}
    (hLip_h : LipschitzWith L_h h) :
    IsWeakLipschitzAt (extBinaryCost ϒ) Set.univ ((L_h : ℝ) * extDualNorm ϒ φ)
      (fun z : X × BinaryLabel ↦ h ((z.2 : ℝ) * φ z.1)) :=
  isWeakLipschitzAt_comp_of_lipschitzWith
    (isWeakLipschitzAt_binaryLinear hϒ hprop hker hbdd hpos_or) hLip_h

/-- Approximate slope attainment `(A2)` on `Set.univ` for `(x, y) ↦ h (y * φ x)` whenever
`0 < extDualNorm ϒ φ`, `0 < (L_h : ℝ)`, and `IsAsymptoticallyTightSlope` holds above
`extDualNorm ϒ φ * δ`. -/
theorem isApproxTightAtRadius_comp_binaryLinear {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ)
    {φ : X →ₗ[ℝ] ℝ} (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
    (hpos : 0 < extDualNorm ϒ φ) (δ : ℝ) {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ))
    {h : ℝ → ℝ} (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    IsApproxTightAtRadius (extBinaryCost ϒ) Set.univ ((L_h : ℝ) * extDualNorm ϒ φ) δ
      (fun z : X × BinaryLabel ↦ h ((z.2 : ℝ) * φ z.1)) := by
  refine isApproxTightAtRadius_comp_of_boundedStep hpos δ (fun ε hε ↦ ?_) hLh_pos hH2
  obtain ⟨v, hv1, hv_ge⟩ := exists_unit_apply_ge_extDualNorm_sub hϒ hpos hε
  refine ⟨φ v, hv_ge, (le_abs_self _).trans (abs_apply_le_extDualNorm_of_eq_one hbdd hv1),
    fun z s σ hs hσ ↦ ⟨(z.1 + (s * (z.2 : ℝ) * σ) • v, z.2), ?_, ?_⟩⟩
  · simp only [extBinaryCost_def, sub_self, setIndicator_of_mem (Set.mem_singleton (0 : ℝ)),
      add_zero, add_sub_cancel_left]
    rw [hϒ.apply, hv1, mul_one, abs_mul, abs_mul, hs, abs_coe_binaryLabel, one_mul, one_mul,
      abs_of_nonneg hσ]
  · dsimp only; rw [map_add, map_smul, smul_eq_mul]
    have hy2 : (z.2 : ℝ) * (z.2 : ℝ) = 1 := mul_self_coe_binaryLabel z.2
    linear_combination (s * (σ * φ v)) * hy2

section NonlinearClassificationCorollaries

variable [MeasurableSpace X] [MeasurableSingletonClass X] {N : ℕ}
  (Z_data : Fin N → X × BinaryLabel) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
  {ϒ : X → ℝ≥0∞} (hϒ : IsAbsHomogeneous ϒ) (hprop : IsProperExtended ϒ)
  (hϒ_meas : Measurable fun p : X × X ↦ ϒ (p.1 - p.2)) {φ : X →ₗ[ℝ] ℝ}
  (hφ_meas : Measurable φ) (hker : ∀ x, ϒ x = 0 → φ x = 0)
  (hbdd : BddAbove ((fun x : X ↦ |φ x|) '' {x : X | ϒ x = 1}))
include hμ hϒ hprop hϒ_meas hφ_meas hker hbdd

private lemma comp_binaryLinear_one_pair {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0} (hLh_pos : 0 < (L_h : ℝ))
    {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (extBinaryCost ϒ) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * φ z.1)) =
      ∫ z, h ((z.2 : ℝ) * φ z.1) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ ∧
      wdroWorstCase (extBinaryCost ϒ) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * φ z.1)) =
        ((∫ z, h ((z.2 : ℝ) * φ z.1) ∂P_N +
          (L_h : ℝ) * extDualNorm ϒ φ * δ : ℝ) : EReal) :=
  wdroWorstCase_and_real_one_eq_of_cases Z_data hμ (isCostFunction_extBinaryCost hϒ hϒ_meas)
    (mul_nonneg L_h.coe_nonneg (extDualNorm_nonneg hprop hbdd)) hδ
    (fun z ↦ h ((z.2 : ℝ) * φ z.1))
    (hLip_h.continuous.measurable.comp
      ((measurable_subtype_coe.comp measurable_snd).mul (hφ_meas.comp measurable_fst)))
    (fun h0 _ _ htop ↦ congrArg h (binaryLinear_eq_of_extBinaryCost_ne_top hϒ hprop hker hbdd
      ((mul_eq_zero.1 h0).resolve_left hLh_pos.ne') htop))
    (fun hpos ↦ isWeakLipschitzAt_comp_binaryLinear hϒ hprop hker hbdd
      (Or.inl (pos_of_mul_pos_right hpos L_h.coe_nonneg)) hLip_h)
    (fun hpos ↦ isApproxTightAtRadius_comp_binaryLinear hϒ hbdd
      (pos_of_mul_pos_right hpos L_h.coe_nonneg) δ hLh_pos hH2)

/-- **Exact `r = 1` WDRO regularization equivalence for nonlinear binary classification
`(x, y) ↦ h (y * φ x)` (`ℝ` form)**: holds unconditionally for all `extDualNorm ϒ φ ≥ 0`. -/
theorem wdroWorstCaseReal_comp_binaryLinear_one {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0}
    (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCaseReal (extBinaryCost ϒ) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * φ z.1)) =
      ∫ z, h ((z.2 : ℝ) * φ z.1) ∂P_N + (L_h : ℝ) * extDualNorm ϒ φ * δ :=
  (comp_binaryLinear_one_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hδ hLh_pos hLip_h hH2).1

/-- **Exact `r = 1` WDRO regularization equivalence for nonlinear binary classification
`(x, y) ↦ h (y * φ x)` (`EReal` form)**. -/
theorem wdroWorstCase_comp_binaryLinear_one {δ : ℝ} (hδ : 0 < δ) {L_h : ℝ≥0}
    (hLh_pos : 0 < (L_h : ℝ)) {h : ℝ → ℝ} (hLip_h : LipschitzWith L_h h)
    (hH2 : IsAsymptoticallyTightSlope (L_h : ℝ) (extDualNorm ϒ φ * δ) h) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroWorstCase (extBinaryCost ϒ) 1 P_N δ (fun z ↦ h ((z.2 : ℝ) * φ z.1)) =
      ((∫ z, h ((z.2 : ℝ) * φ z.1) ∂P_N +
        (L_h : ℝ) * extDualNorm ϒ φ * δ : ℝ) : EReal) :=
  (comp_binaryLinear_one_pair Z_data hμ hϒ hprop hϒ_meas hφ_meas hker hbdd hδ hLh_pos hLip_h hH2).2

end NonlinearClassificationCorollaries

end NonlinearClassification

end Papers.arxiv_2402_03942
