module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Preliminaries for Nonlocal Reaction-Diffusion with Logarithmic Allee Effect

Foundational definitions, standing hypotheses, concrete intended-domain witnesses, level-set front
positions, and reusable real-analytic and tail-integral estimates for the formalization of Emeric
Bouin, Jérôme Coville, and Xi Zhang, *Acceleration or finite speed propagation in
integro-differential equations with logarithmic Allee effect* (`arXiv:2412.06505v1`).

## Main declarations

- **Elementary calculus, convexity, and tail-integral estimates**:
  `Papers.«arxiv-2412.06505».one_add_abs_log_eq_one_sub_log`,
  `Papers.«arxiv-2412.06505».one_le_one_sub_log`,
  `Papers.«arxiv-2412.06505».one_sub_log_pos`, `Papers.«arxiv-2412.06505».one_sub_rpow_ge_quad`,
  `Papers.«arxiv-2412.06505».one_sub_rpow_ge_one_sub`,
  `Papers.«arxiv-2412.06505».one_sub_rpow_ge_linear`,
  `Papers.«arxiv-2412.06505».rpow_add_le_add_rpow`,
  `Papers.«arxiv-2412.06505».rpow_sub_ge_sub_rpow`,
  `Papers.«arxiv-2412.06505».strictMonoOn_div_one_sub_log_rpow`,
  `Papers.«arxiv-2412.06505».tendsto_log_rpow_div_rpow_atTop`,
  `Papers.«arxiv-2412.06505».integrableOn_rpow_mul_exp_neg_rpow`,
  `Papers.«arxiv-2412.06505».exists_subexp_tail_bounds`,
  `Papers.«arxiv-2412.06505».integral_Ioi_rpow_neg_one_sub_two_mul`,
  `Papers.«arxiv-2412.06505».secondDiff_le_of_deriv_deriv_le`,
  `Papers.«arxiv-2412.06505».secondDiff_ge_of_deriv_deriv_ge`,
  `Papers.«arxiv-2412.06505».secondDiff_nonneg_of_convexOn`,
  `Papers.«arxiv-2412.06505».convexOn_add_deriv_mul_le`,
  `Papers.«arxiv-2412.06505».convexOn_sub_le_deriv_mul`,
  `Papers.«arxiv-2412.06505».convexOn_sub_shift_le_neg_mul_deriv`.
- **Weakly degenerate logarithmic Allee reactions**:
  `Papers.«arxiv-2412.06505».IsLogAlleeReaction`,
  `Papers.«arxiv-2412.06505».isLogAlleeReaction_def`,
  `Papers.«arxiv-2412.06505».isLogAlleeReaction_iff`, `IsLogAlleeReaction.upper_bound_one_sub_log`,
  `IsLogAlleeReaction.lower_bound_one_sub_log`, `IsLogAlleeReaction.continuousOn`,
  `IsLogAlleeReaction.exists_lipschitzOnWith`, `IsLogAlleeReaction.le_mul_one_sub`,
  `IsLogAlleeReaction.le_r`, `IsLogAlleeReaction.nonneg`,
  `Papers.«arxiv-2412.06505».canonicalLogAllee`,
  `Papers.«arxiv-2412.06505».isLogAlleeReaction_canonicalLogAllee`.
- **Symmetric dispersal kernels with controlled singularity and tail profile**:
  `Papers.«arxiv-2412.06505».IsDecayKernelHyp`, `Papers.«arxiv-2412.06505».isDecayKernelHyp_def`,
  `Papers.«arxiv-2412.06505».isDecayKernelHyp_iff`, `IsDecayKernelHyp.integrableOn_Ici_one`,
  `IsDecayKernelHyp.integrableOn_outer`, `IsDecayKernelHyp.integral_sq_Icc_zero_one_le`,
  `IsDecayKernelHyp.integrable_min_sq_one_mul`,
  `IsDecayKernelHyp.pos_integral_min_sq_one_of_pos_Z`,
  `Papers.«arxiv-2412.06505».canonicalSubexpKernel`,
  `Papers.«arxiv-2412.06505».isDecayKernelHyp_canonicalSubexpKernel`,
  `Papers.«arxiv-2412.06505».canonicalAlgKernel`,
  `Papers.«arxiv-2412.06505».isDecayKernelHyp_canonicalAlgKernel`.
- **Front-like initial data and level-set invasion positions**:
  `Papers.«arxiv-2412.06505».IsFrontInitialData`,
  `Papers.«arxiv-2412.06505».isFrontInitialData_def`,
  `Papers.«arxiv-2412.06505».isFrontInitialData_iff`,
  `Papers.«arxiv-2412.06505».exists_pos_forall_le_iff_liminf_atBot_pos`,
  `Papers.«arxiv-2412.06505».isFrontInitialData_iff_liminf_atBot_pos`,
  `Papers.«arxiv-2412.06505».canonicalFrontInitialData`,
  `Papers.«arxiv-2412.06505».isFrontInitialData_canonicalFrontInitialData`,
  `Papers.«arxiv-2412.06505».lowerLevelSet`, `Papers.«arxiv-2412.06505».frontPosition`,
  `Papers.«arxiv-2412.06505».mem_lowerLevelSet_iff`,
  `Papers.«arxiv-2412.06505».bddBelow_lowerLevelSet_of_gt`,
  `Papers.«arxiv-2412.06505».le_frontPosition_of_gt`,
  `Papers.«arxiv-2412.06505».frontPosition_le_of_le`,
  `Papers.«arxiv-2412.06505».frontPosition_mono`,
  `Papers.«arxiv-2412.06505».frontPosition_antitone_lam`.

## Source correspondence

- `main-arxiv.tex`:
  - Hypothesis `\ref{fu}` (lines 167–181) and Section 5.3 model reaction (line 2842):
    `IsLogAlleeReaction`, `canonicalLogAllee`, `isLogAlleeReaction_canonicalLogAllee`.
  - Hypothesis `\ref{ker}` (lines 267–273) and Section 5.3 singular kernels (lines 2842–2902):
    `IsDecayKernelHyp`, `canonicalSubexpKernel`, `isDecayKernelHyp_canonicalSubexpKernel`,
    `canonicalAlgKernel`, `isDecayKernelHyp_canonicalAlgKernel`.
  - Hypothesis `\ref{ic1}` (lines 297–302): `IsFrontInitialData`,
    `exists_pos_forall_le_iff_liminf_atBot_pos`, `isFrontInitialData_iff_liminf_atBot_pos`,
    `canonicalFrontInitialData`, `isFrontInitialData_canonicalFrontInitialData`.
  - Level-set notations `E_\lambda(t)` and `X_\lambda(t)` (lines 305–313): `lowerLevelSet`,
    `frontPosition`, `le_frontPosition_of_gt`, `frontPosition_le_of_le`, `frontPosition_mono`.
  - Footnote `\ref{twoineq}` (lines 3085–3086) and Section 2–4 calculus/tail estimates:
    `one_sub_rpow_ge_quad`, `one_sub_rpow_ge_one_sub`, `one_sub_rpow_ge_linear`,
    `rpow_add_le_add_rpow`, `rpow_sub_ge_sub_rpow`, `integrableOn_rpow_mul_exp_neg_rpow`,
    `exists_subexp_tail_bounds`, `integral_Ioi_rpow_neg_one_sub_two_mul`,
    `strictMonoOn_div_one_sub_log_rpow`, `tendsto_log_rpow_div_rpow_atTop`,
    `secondDiff_le_of_deriv_deriv_le`, `secondDiff_ge_of_deriv_deriv_ge`,
    `secondDiff_nonneg_of_convexOn`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2412_06505

/-! ### 1. Elementary Calculus, Convexity, and Tail Integral Lemmas -/

/-- On `(0, 1]`, `Real.log z ≤ 0`, so `1 + |Real.log z| = 1 - Real.log z`. -/
theorem one_add_abs_log_eq_one_sub_log {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    1 + |Real.log z| = 1 - Real.log z := by
  rw [abs_of_nonpos (Real.log_nonpos hz₀.le hz₁)]; ring

/-- On `(0, 1]`, `1 ≤ 1 - Real.log z`. -/
theorem one_le_one_sub_log {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) : 1 ≤ 1 - Real.log z := by
  linarith [Real.log_nonpos hz₀.le hz₁]

/-- On `(0, 1]`, `0 < 1 - Real.log z`. -/
theorem one_sub_log_pos {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) : 0 < 1 - Real.log z :=
  lt_of_lt_of_le zero_lt_one (one_le_one_sub_log hz₀ hz₁)

/-- Quadratic lower bound `1 - n * y - (1 - n) * y ^ 2 ≤ (1 - y) ^ n` for `n, y ∈ [0, 1]`. -/
theorem one_sub_rpow_ge_quad {n y : ℝ} (hn₀ : 0 ≤ n) (hn₁ : n ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    1 - n * y - (1 - n) * y ^ 2 ≤ (1 - y) ^ n := by
  rcases eq_or_lt_of_le hy₁ with rfl | hylt
  · simp only [sub_self, one_pow, mul_one]; linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) n]
  · have h1y : 0 < 1 - y := sub_pos.mpr hylt
    have hbern : (1 - y) ^ (1 - n) ≤ 1 - (1 - n) * y := by
      have h := rpow_one_add_le_one_add_mul_self (s := -y) (by linarith) (sub_nonneg.mpr hn₁)
        (by linarith)
      simpa [sub_eq_add_neg, mul_neg] using h
    have hprod : (1 - y) ^ (1 - n) * (1 + (1 - n) * y) ≤ 1 :=
      calc
        (1 - y) ^ (1 - n) * (1 + (1 - n) * y) ≤ (1 - (1 - n) * y) * (1 + (1 - n) * y) := by
          have : 0 ≤ 1 + (1 - n) * y := add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hn₁) hy₀)
          gcongr
        _ = 1 - ((1 - n) * y) ^ 2 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg ((1 - n) * y)]
    have hrp : (1 - y) ^ n * (1 - y) ^ (1 - n) = 1 - y := by
      rw [← Real.rpow_add h1y, add_sub_cancel, Real.rpow_one]
    have hsplit : 1 - n * y - (1 - n) * y ^ 2 =
        (1 - y) ^ n * ((1 - y) ^ (1 - n) * (1 + (1 - n) * y)) := by
      calc
        1 - n * y - (1 - n) * y ^ 2 = (1 - y) * (1 + (1 - n) * y) := by ring
        _ = (1 - y) ^ n * (1 - y) ^ (1 - n) * (1 + (1 - n) * y) := by rw [hrp]
        _ = (1 - y) ^ n * ((1 - y) ^ (1 - n) * (1 + (1 - n) * y)) := by ring
    rw [hsplit]
    exact mul_le_of_le_one_right (Real.rpow_nonneg h1y.le n) hprod

/-- Linear lower bound `1 - y ≤ (1 - y) ^ n` for `n, y ∈ [0, 1]`. -/
theorem one_sub_rpow_ge_one_sub {n y : ℝ} (hn₀ : 0 ≤ n) (hn₁ : n ≤ 1)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    1 - y ≤ (1 - y) ^ n := by
  have hquad : 0 ≤ (1 - n) * y * (1 - y) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn₁) hy₀) (sub_nonneg.mpr hy₁)
  exact (by linarith : 1 - y ≤ 1 - n * y - (1 - n) * y ^ 2).trans
    (one_sub_rpow_ge_quad hn₀ hn₁ hy₀ hy₁)

/-- Bernoulli lower bound `1 - p * y ≤ (1 - y) ^ p` for `1 ≤ p` and `y ≤ 1`. -/
theorem one_sub_rpow_ge_linear {p y : ℝ} (hp : 1 ≤ p) (hy : y ≤ 1) :
    1 - p * y ≤ (1 - y) ^ p := by
  simpa [sub_eq_add_neg, mul_neg] using
    one_add_mul_self_le_rpow_one_add (s := -y) (by linarith) hp

/-- Subadditivity `(a + b) ^ q ≤ a ^ q + b ^ q` for `0 ≤ a`, `0 ≤ b`, and `q ∈ [0, 1]`. -/
theorem rpow_add_le_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (a + b) ^ q ≤ a ^ q + b ^ q :=
  Real.rpow_add_le_add_rpow ha hb hq₀ hq₁

/-- Reverse difference bound `a ^ q - b ^ q ≤ (a - b) ^ q` for `0 ≤ b ≤ a` and `q ∈ [0, 1]`. -/
theorem rpow_sub_ge_sub_rpow {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    a ^ q - b ^ q ≤ (a - b) ^ q := by
  have h := rpow_add_le_add_rpow (sub_nonneg.mpr hba) hb hq₀ hq₁
  rw [sub_add_cancel] at h; linarith

/-- For `0 < α`, `z ↦ z / (1 - Real.log z) ^ α` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_div_one_sub_log_rpow {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun z ↦ z / (1 - Real.log z) ^ α) (Set.Ioc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hpos₂ : 0 < 1 - Real.log z₂ := one_sub_log_pos hz₂.1 hz₂.2
  have hrpow : (1 - Real.log z₂) ^ α < (1 - Real.log z₁) ^ α :=
    Real.rpow_lt_rpow hpos₂.le (sub_lt_sub_left (Real.log_lt_log hz₁.1 hlt) 1) hα
  have hrpow_pos₂ : 0 < (1 - Real.log z₂) ^ α := Real.rpow_pos_of_pos hpos₂ α
  exact (div_lt_div_of_pos_left hz₁.1 hrpow_pos₂ hrpow).trans
    (div_lt_div_of_pos_right hlt hrpow_pos₂)

/-- Polylogarithmic-to-power asymptotic decay `(Real.log x) ^ a / x ^ b → 0` as `x → +∞` for any
`a : ℝ` and `0 < b`. -/
theorem tendsto_log_rpow_div_rpow_atTop (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x ↦ Real.log x ^ a / x ^ b) atTop (nhds 0) :=
  (isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    Tendsto (fun y : ℝ ↦ y ^ q * Real.exp (-y ^ β)) atTop (nhds 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / β) 1 zero_lt_one).comp
    (tendsto_rpow_atTop hβ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Function.comp_apply, ← Real.rpow_mul hy.le, mul_div_cancel₀ q hβ.ne', neg_one_mul]

/-- Every algebraic moment against a sub-exponential weight `y ↦ y ^ p * Real.exp (-y ^ β)`
(`β > 0`, `p : ℝ`) is integrable on `[1, +∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_rpow {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    IntegrableOn (fun y ↦ y ^ p * Real.exp (-y ^ β)) (Set.Ici 1) volume := by
  have htend := tendsto_rpow_mul_exp_neg_rpow_atTop hβ (p + 2)
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one)) with ⟨R₀, hR₀⟩
  let R := max 1 R₀
  have h1R : 1 ≤ R := le_max_left 1 R₀
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ p * Real.exp (-y ^ β)) (Set.Ici 1) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ hy ↦
      Or.inl (lt_of_lt_of_le zero_lt_one hy).ne').mul
      (Real.continuous_exp.comp_continuousOn (ContinuousOn.neg
        (ContinuousOn.rpow_const continuousOn_id fun _ hy ↦
          Or.inl (lt_of_lt_of_le zero_lt_one hy).ne')))
  have hint_compact : IntegrableOn (fun y ↦ y ^ p * Real.exp (-y ^ β)) (Set.Icc 1 R) volume :=
    (hcont.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have hint_tail : IntegrableOn (fun y ↦ y ^ p * Real.exp (-y ^ β)) (Set.Ioi R) volume := by
    have hdom : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (lt_of_lt_of_le zero_lt_one h1R)
    have hsub_tail : Set.Ioi R ⊆ Set.Ici 1 := fun _ hy ↦ h1R.trans hy.out.le
    refine hdom.mono' ((hcont.mono hsub_tail).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : R < y)
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (h1R.trans hy.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy_pos.le p) (Real.exp_nonneg _))]
    have hbd : y ^ (p + 2) * Real.exp (-y ^ β) ≤ 1 :=
      (hR₀ y ((le_max_right 1 R₀).trans hy.le)).le
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hy_pos.le (-2 : ℝ))
    have hcol : y ^ (-2 : ℝ) * (y ^ (p + 2) * Real.exp (-y ^ β)) = y ^ p * Real.exp (-y ^ β) := by
      rw [← mul_assoc, ← Real.rpow_add hy_pos]; ring_nf
    linarith
  have hunion : Set.Icc 1 R ∪ Set.Ioi R = Set.Ici 1 := Set.ext fun y ↦
    ⟨fun h ↦ h.elim And.left fun hy ↦ h1R.trans hy.le,
      fun hy ↦ (le_or_gt y R).imp (fun hR ↦ ⟨hy, hR⟩) id⟩
  exact hunion ▸ hint_compact.union hint_tail

private lemma integrableOn_aux_subexp {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β))
      (Set.Ioi x) volume := by
  have hsub : Set.Ioi x ⊆ Set.Ici 1 := fun _ hy ↦ hx.trans hy.le
  have h1 := ((integrableOn_rpow_mul_exp_neg_rpow hβ 0).mono_set hsub).const_mul β
  have h2 := ((integrableOn_rpow_mul_exp_neg_rpow hβ (-β)).mono_set hsub).const_mul (1 - β)
  refine IntegrableOn.congr_fun (h1.sub h2) (fun _ _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.sub_apply, Real.rpow_zero, one_mul]; ring

private lemma integral_Ioi_aux_subexp {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    ∫ y in Set.Ioi x, (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β) =
      x ^ (1 - β) * Real.exp (-x ^ β) := by
  let F : ℝ → ℝ := fun y ↦ -y ^ (1 - β) * Real.exp (-y ^ β)
  let f : ℝ → ℝ := fun y ↦ (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β)
  have hd : ∀ y ∈ Set.Ici x, HasDerivAt F (f y) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hx.trans hy)
    have hd1 := (Real.hasDerivAt_rpow_const (x := y) (p := 1 - β) (Or.inl hy_pos.ne')).fun_neg
    have hd2 := ((Real.hasDerivAt_rpow_const (x := y) (p := β) (Or.inl hy_pos.ne')).fun_neg).exp
    convert hd1.fun_mul hd2 using 1
    have hmul_pow : y ^ (1 - β) * y ^ (β - 1) = 1 := by
      rw [← Real.rpow_add hy_pos, show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero]
    rw [show 1 - β - 1 = -β by ring]
    calc
      (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β)
          = -((1 - β) * y ^ (-β)) * Real.exp (-y ^ β) +
              β * (y ^ (1 - β) * y ^ (β - 1)) * Real.exp (-y ^ β) := by rw [hmul_pow]; ring
      _ = -((1 - β) * y ^ (-β)) * Real.exp (-y ^ β) +
            -y ^ (1 - β) * (Real.exp (-y ^ β) * -(β * y ^ (β - 1))) := by ring
  have htend : Tendsto F atTop (nhds 0) := by
    simpa [F, neg_mul] using (tendsto_rpow_mul_exp_neg_rpow_atTop hβ (1 - β)).neg
  simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_aux_subexp hβ hx) htend

/-- Two-sided sub-exponential tail bounds: for `0 < β < 1`, there exist constants `C₁ > 0` and
`C₂ > 0` such that for all `x ≥ 1`,
`C₁ * x ^ (1 - β) * exp (-x ^ β) ≤ ∫ y in Ioi x, exp (-y ^ β) ≤ C₂ * x ^ (1 - β) * exp (-x ^ β)`. -/
theorem exists_subexp_tail_bounds {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ x : ℝ, 1 ≤ x →
      C₁ * x ^ (1 - β) * Real.exp (-x ^ β) ≤ ∫ y in Set.Ioi x, Real.exp (-y ^ β) ∧
        ∫ y in Set.Ioi x, Real.exp (-y ^ β) ≤ C₂ * x ^ (1 - β) * Real.exp (-x ^ β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let R : ℝ := max 1 ((2 / β) ^ (1 / β))
  let I₁ : ℝ := ∫ y in Set.Ici 1, Real.exp (-y ^ β)
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ Real.exp_nonneg _
  let C₂ : ℝ := 2 / β + I₁ * Real.exp (R ^ β)
  refine ⟨β⁻¹, inv_pos.mpr hβ₀, C₂, add_pos_of_pos_of_nonneg (div_pos zero_lt_two hβ₀)
    (mul_nonneg hI₁_nn (Real.exp_pos _).le), fun x hx ↦ ?_⟩
  have hsub : Set.Ioi x ⊆ Set.Ici 1 := fun _ hy ↦ hx.trans hy.le
  have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ioi x) volume := by
    simpa using (integrableOn_rpow_mul_exp_neg_rpow hβ₀ 0).mono_set hsub
  have hint_aux := integrableOn_aux_subexp hβ₀ hx
  have hftc := integral_Ioi_aux_subexp hβ₀ hx
  constructor
  · have hle : ∫ y in Set.Ioi x, (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β) ≤
        ∫ y in Set.Ioi x, β * Real.exp (-y ^ β) :=
      setIntegral_mono_on hint_aux (hint_exp.const_mul β) measurableSet_Ioi fun y hy ↦ by
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hx.trans hy.le)
        have hterm : 0 ≤ (1 - β) * y ^ (-β) := mul_nonneg h1β.le (Real.rpow_nonneg hy_pos.le _)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    rw [hftc, integral_const_mul] at hle
    rw [mul_assoc]; exact (inv_mul_le_iff₀ hβ₀).mpr hle
  · rcases le_or_gt R x with hRx | hxR
    · have hge : ∫ y in Set.Ioi x, (β / 2) * Real.exp (-y ^ β) ≤
          ∫ y in Set.Ioi x, (β - (1 - β) * y ^ (-β)) * Real.exp (-y ^ β) :=
        setIntegral_mono_on (hint_exp.const_mul (β / 2)) hint_aux measurableSet_Ioi fun y hy ↦ by
          have hRy : R ≤ y := hRx.trans hy.le
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hRy)
          have hyβ : 2 / β ≤ y ^ β := by
            have hpow := Real.rpow_le_rpow (by positivity) ((le_max_right 1 _).trans hRy) hβ₀.le
            rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ₀.ne', Real.rpow_one] at hpow
          have hy_inv : y ^ (-β) ≤ β / 2 := by
            rw [Real.rpow_neg hy_pos.le]
            simpa [inv_div] using inv_anti₀ (div_pos zero_lt_two hβ₀) hyβ
          have hmul : (1 - β) * y ^ (-β) ≤ 1 * (β / 2) :=
            mul_le_mul (by linarith) hy_inv (Real.rpow_nonneg hy_pos.le _) zero_le_one
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      rw [hftc, integral_const_mul] at hge
      have hbound : ∫ y in Set.Ioi x, Real.exp (-y ^ β) ≤
          2 / β * x ^ (1 - β) * Real.exp (-x ^ β) :=
        ((le_div_iff₀' (half_pos hβ₀)).mpr hge).trans_eq (by ring)
      have hextra : 0 ≤ I₁ * Real.exp (R ^ β) * x ^ (1 - β) * Real.exp (-x ^ β) := by
        have hx0 : 0 ≤ x := zero_le_one.trans hx; positivity
      dsimp only [C₂]; linarith
    · have hint_Ici : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ β)) (Set.Ici 1) volume := by
        simpa using integrableOn_rpow_mul_exp_neg_rpow hβ₀ 0
      have hmono : ∫ y in Set.Ioi x, Real.exp (-y ^ β) ≤ I₁ :=
        setIntegral_mono_set hint_Ici (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
          (Eventually.of_forall hsub)
      have hx_pow : 1 ≤ x ^ (1 - β) := Real.one_le_rpow hx h1β.le
      have hexp_ge : 1 ≤ Real.exp (R ^ β) * Real.exp (-x ^ β) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [Real.rpow_le_rpow (zero_le_one.trans hx) hxR.le hβ₀.le]
      have hI₁_le : I₁ ≤ I₁ * Real.exp (R ^ β) * x ^ (1 - β) * Real.exp (-x ^ β) :=
        calc
          I₁ = I₁ * 1 * 1 := by ring
          _ ≤ I₁ * (Real.exp (R ^ β) * Real.exp (-x ^ β)) * x ^ (1 - β) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge hI₁_nn) hx_pow
                  zero_le_one (mul_nonneg hI₁_nn (by positivity))
          _ = I₁ * Real.exp (R ^ β) * x ^ (1 - β) * Real.exp (-x ^ β) := by ring
      have hextra : 0 ≤ 2 / β * x ^ (1 - β) * Real.exp (-x ^ β) := by
        have hx0 : 0 ≤ x := zero_le_one.trans hx; positivity
      dsimp only [C₂]; linarith

/-- Exact evaluation of the algebraic tail integral
`∫ y in Ioi x, y ^ (-(1 + 2 * s)) = 1 / (2 * s) * x ^ (-2 * s)` for `s > 0` and `x > 0`. -/
theorem integral_Ioi_rpow_neg_one_sub_two_mul {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    ∫ y in Set.Ioi x, y ^ (-(1 + 2 * s)) = 1 / (2 * s) * x ^ (-2 * s) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hx, show -(1 + 2 * s) + 1 = -2 * s by ring]; ring

/-- Second-difference Taylor upper bound: if `w` is continuous on `[x - |y|, x + |y|]` and twice
differentiable on `(x - |y|, x + |y|)` with `deriv (deriv w) ≤ M`, then
`w (x + y) + w (x - y) - 2 * w x ≤ M * y ^ 2`. -/
theorem secondDiff_le_of_deriv_deriv_le {w : ℝ → ℝ} {x y M : ℝ}
    (hw : ContinuousOn w (Set.Icc (x - |y|) (x + |y|)))
    (hw' : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), DifferentiableAt ℝ w z)
    (hw'' : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), DifferentiableAt ℝ (deriv w) z)
    (hM : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), deriv (deriv w) z ≤ M) :
    w (x + y) + w (x - y) - 2 * w x ≤ M * y ^ 2 := by
  let r := |y|
  have hsymm : w (x + y) + w (x - y) - 2 * w x = w (x + r) + w (x - r) - 2 * w x := by
    rcases le_or_gt 0 y with hy | hy
    · simp [r, abs_of_nonneg hy]
    · simp only [r, abs_of_neg hy, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hsq : y ^ 2 = r ^ 2 := (sq_abs y).symm
  rw [hsymm, hsq]
  rcases eq_or_lt_of_le (abs_nonneg y) with hr0 | hr
  · have hr' : r = 0 := hr0.symm
    simp only [hr', add_zero, sub_zero, sq, mul_zero]; linarith
  · change 0 < r at hr
    let g : ℝ → ℝ := fun t ↦ w (x + t) + w (x - t) - 2 * w x
    let g' : ℝ → ℝ := fun t ↦ deriv w (x + t) - deriv w (x - t)
    have hg_cont : ContinuousOn g (Set.Icc 0 r) := by
      have h1 : ContinuousOn (fun t ↦ w (x + t)) (Set.Icc 0 r) :=
        hw.comp (continuousOn_const.add continuousOn_id) fun _ ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : ContinuousOn (fun t ↦ w (x - t)) (Set.Icc 0 r) :=
        hw.comp (continuousOn_const.sub continuousOn_id) fun _ ht ↦
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (h1.add h2).sub continuousOn_const
    have hg_deriv : ∀ t ∈ Set.Ioo 0 r, HasDerivAt g (g' t) t := by
      intro t ht
      have hmem1 : x + t ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem2 : x - t ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd1 : HasDerivAt (fun s ↦ w (x + s)) (deriv w (x + t)) t := by
        convert (hw' (x + t) hmem1).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x) using 1
        · rfl
        · ring
      have hd2 : HasDerivAt (fun s ↦ w (x - s)) (-deriv w (x - t)) t := by
        convert (hw' (x - t) hmem2).hasDerivAt.comp t
          ((hasDerivAt_const t x).fun_sub (hasDerivAt_id' t)) using 1
        · rfl
        · ring
      exact (hd1.fun_add hd2).sub_const (2 * w x)
    have hq_deriv : ∀ t ∈ Set.Ioo 0 r, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t _ ↦ by
      convert hasDerivAt_pow 2 t using 1; ring
    obtain ⟨t₁, ht₁, hcauchy⟩ :=
      exists_ratio_hasDerivAt_eq_ratio_slope g g' hr hg_cont hg_deriv
        (fun s ↦ s ^ 2) (fun s ↦ 2 * s) (continuousOn_id.pow 2) hq_deriv
    have hsub_t₁ : Set.Icc (x - t₁) (x + t₁) ⊆ Set.Ioo (x - r) (x + r) := fun _ hz ↦
      ⟨by linarith [hz.1, ht₁.2], by linarith [hz.2, ht₁.2]⟩
    have hdw_cont : ContinuousOn (deriv w) (Set.Icc (x - t₁) (x + t₁)) := fun z hz ↦
      (hw'' z (hsub_t₁ hz)).continuousAt.continuousWithinAt
    have hdw_diff : DifferentiableOn ℝ (deriv w) (Set.Ioo (x - t₁) (x + t₁)) := fun z hz ↦
      (hw'' z (hsub_t₁ (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (deriv w) (by linarith [ht₁.1]) hdw_cont hdw_diff
    have hξ_mem : ξ ∈ Set.Ioo (x - r) (x + r) := hsub_t₁ (Set.Ioo_subset_Icc_self hξ)
    have hg0 : g 0 = 0 := by simp only [g, add_zero, sub_zero]; ring
    have hslope : g' t₁ = 2 * t₁ * deriv (deriv w) ξ := by
      rw [eq_div_iff (by linarith [ht₁.1] : (x + t₁) - (x - t₁) ≠ 0)] at hmvt
      dsimp only [g']; linarith
    rw [hg0, hslope] at hcauchy
    have hge : g r = deriv (deriv w) ξ * r ^ 2 :=
      mul_right_cancel₀ (by linarith [ht₁.1] : 2 * t₁ ≠ 0) (by linarith)
    exact hge.trans_le (mul_le_mul_of_nonneg_right (hM ξ hξ_mem) (sq_nonneg r))

/-- Second-difference Taylor lower bound: if `w` is continuous on `[x - |y|, x + |y|]` and twice
differentiable on `(x - |y|, x + |y|)` with `m ≤ deriv (deriv w)`, then
`m * y ^ 2 ≤ w (x + y) + w (x - y) - 2 * w x`. -/
theorem secondDiff_ge_of_deriv_deriv_ge {w : ℝ → ℝ} {x y m : ℝ}
    (hw : ContinuousOn w (Set.Icc (x - |y|) (x + |y|)))
    (hw' : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), DifferentiableAt ℝ w z)
    (hw'' : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), DifferentiableAt ℝ (deriv w) z)
    (hm : ∀ z ∈ Set.Ioo (x - |y|) (x + |y|), m ≤ deriv (deriv w) z) :
    m * y ^ 2 ≤ w (x + y) + w (x - y) - 2 * w x := by
  have hneg := secondDiff_le_of_deriv_deriv_le (w := -w) (x := x) (y := y) (M := -m) hw.neg
    (fun z hz ↦ (hw' z hz).neg)
    (fun z hz ↦ by rw [deriv.neg']; exact (hw'' z hz).fun_neg)
    (fun z hz ↦ by rw [deriv.neg', deriv.fun_neg]; linarith [hm z hz])
  simp only [Pi.neg_apply] at hneg; linarith

/-- Symmetric second differences of a convex function are nonnegative whenever `x ± y` lie in the
convexity domain. -/
theorem secondDiff_nonneg_of_convexOn {w : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hw : ConvexOn ℝ s w) (hadd : x + y ∈ s) (hsub : x - y ∈ s) :
    0 ≤ w (x + y) + w (x - y) - 2 * w x := by
  have hmid := hw.2 hadd hsub (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by
    simp only [smul_eq_mul]; ring
  rw [hpt] at hmid; simp only [smul_eq_mul] at hmid; linarith

/-- First-order tangent-line lower bound for a convex function differentiable at `x ∈ s`. -/
theorem convexOn_add_deriv_mul_le {w : ℝ → ℝ} {s : Set ℝ} {x z : ℝ}
    (hw : ConvexOn ℝ s w) (hx : x ∈ s) (hz : z ∈ s) (hd : DifferentiableAt ℝ w x) :
    w x + deriv w x * (z - x) ≤ w z := by
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · have hsl := hw.deriv_le_slope hx hz hxz hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxz)] at hsl; linarith
  · simp
  · have hsl := hw.slope_le_deriv hz hx hzx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzx)] at hsl; linarith

/-- First-order convex increment upper bound `w z - w x ≤ deriv w z * (z - x)` when `w` is convex
on `s` and differentiable at `z ∈ s`. -/
theorem convexOn_sub_le_deriv_mul {w : ℝ → ℝ} {s : Set ℝ} {x z : ℝ}
    (hw : ConvexOn ℝ s w) (hx : x ∈ s) (hz : z ∈ s) (hd : DifferentiableAt ℝ w z) :
    w z - w x ≤ deriv w z * (z - x) := by
  linarith [convexOn_add_deriv_mul_le hw hz hx hd]

/-- Shifted convex increment bound `w (x - y) - w x ≤ -y * deriv w (x - y)` for convex `w`
on `s`. -/
theorem convexOn_sub_shift_le_neg_mul_deriv {w : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hw : ConvexOn ℝ s w) (hx : x ∈ s) (hxy : x - y ∈ s) (hd : DifferentiableAt ℝ w (x - y)) :
    w (x - y) - w x ≤ -y * deriv w (x - y) := by
  linarith [convexOn_sub_le_deriv_mul hw hx hxy hd]

/-! ### 2. Weakly Degenerate Logarithmic Allee Reactions -/

/-- Standing monostable logarithmic Allee reaction hypothesis on `[0, 1]` with logarithmic
degeneracy exponent `α > 0`, intrinsic growth rate `r > 0`, and lower-bound parameters `K ≥ 0`,
`ξ₀ ∈ (0, 1)`. -/
def IsLogAlleeReaction (f : ℝ → ℝ) (α r K ξ₀ : ℝ) : Prop :=
  (0 < α ∧ 0 < r ∧ 0 ≤ K ∧ 0 < ξ₀ ∧ ξ₀ < 1) ∧
    ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧
    (f 0 = 0 ∧ f 1 = 0 ∧ derivWithin f (Set.Icc 0 1) 1 < 0) ∧
    (∀ z ∈ Set.Ioo 0 1, 0 < f z) ∧
    (∀ z ∈ Set.Ioo 0 1, f z ≤ r * z / (1 + |Real.log z|) ^ α) ∧
    (∀ z ∈ Set.Ioc 0 ξ₀, r * z * (1 - K * z) / (1 + |Real.log z|) ^ α ≤ f z)

theorem isLogAlleeReaction_def (f : ℝ → ℝ) (α r K ξ₀ : ℝ) :
    IsLogAlleeReaction f α r K ξ₀ =
      ((0 < α ∧ 0 < r ∧ 0 ≤ K ∧ 0 < ξ₀ ∧ ξ₀ < 1) ∧ ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧
        (f 0 = 0 ∧ f 1 = 0 ∧ derivWithin f (Set.Icc 0 1) 1 < 0) ∧ (∀ z ∈ Set.Ioo 0 1, 0 < f z) ∧
        (∀ z ∈ Set.Ioo 0 1, f z ≤ r * z / (1 + |Real.log z|) ^ α) ∧
        (∀ z ∈ Set.Ioc 0 ξ₀, r * z * (1 - K * z) / (1 + |Real.log z|) ^ α ≤ f z)) := rfl

@[simp, grind =]
theorem isLogAlleeReaction_iff {f : ℝ → ℝ} {α r K ξ₀ : ℝ} :
    IsLogAlleeReaction f α r K ξ₀ ↔
      (0 < α ∧ 0 < r ∧ 0 ≤ K ∧ 0 < ξ₀ ∧ ξ₀ < 1) ∧ ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧
        (f 0 = 0 ∧ f 1 = 0 ∧ derivWithin f (Set.Icc 0 1) 1 < 0) ∧ (∀ z ∈ Set.Ioo 0 1, 0 < f z) ∧
        (∀ z ∈ Set.Ioo 0 1, f z ≤ r * z / (1 + |Real.log z|) ^ α) ∧
        (∀ z ∈ Set.Ioc 0 ξ₀, r * z * (1 - K * z) / (1 + |Real.log z|) ^ α ≤ f z) := Iff.rfl

namespace IsLogAlleeReaction

section API

variable {f : ℝ → ℝ} {α r K ξ₀ : ℝ}

theorem α_pos (hf : IsLogAlleeReaction f α r K ξ₀) : 0 < α := hf.1.1
theorem r_pos (hf : IsLogAlleeReaction f α r K ξ₀) : 0 < r := hf.1.2.1
theorem K_nonneg (hf : IsLogAlleeReaction f α r K ξ₀) : 0 ≤ K := hf.1.2.2.1
theorem ξ₀_pos (hf : IsLogAlleeReaction f α r K ξ₀) : 0 < ξ₀ := hf.1.2.2.2.1
theorem ξ₀_lt_one (hf : IsLogAlleeReaction f α r K ξ₀) : ξ₀ < 1 := hf.1.2.2.2.2
theorem contDiffOn (hf : IsLogAlleeReaction f α r K ξ₀) : ContDiffOn ℝ 1 f (Set.Icc 0 1) := hf.2.1
theorem map_zero (hf : IsLogAlleeReaction f α r K ξ₀) : f 0 = 0 := hf.2.2.1.1
theorem map_one (hf : IsLogAlleeReaction f α r K ξ₀) : f 1 = 0 := hf.2.2.1.2.1
theorem derivWithin_one_lt_zero (hf : IsLogAlleeReaction f α r K ξ₀) :
    derivWithin f (Set.Icc 0 1) 1 < 0 := hf.2.2.1.2.2
theorem pos_of_mem_Ioo (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    0 < f z := hf.2.2.2.1 z hz
theorem upper_bound (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    f z ≤ r * z / (1 + |Real.log z|) ^ α := hf.2.2.2.2.1 z hz
theorem lower_bound (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ} (hz : z ∈ Set.Ioc 0 ξ₀) :
    r * z * (1 - K * z) / (1 + |Real.log z|) ^ α ≤ f z := hf.2.2.2.2.2 z hz

/-- Nonnegativity of `f` across the closed unit interval `[0, 1]`. -/
theorem nonneg (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    0 ≤ f z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz₀
  · simp [hf.map_zero]
  · rcases eq_or_lt_of_le hz.2 with rfl | hz₁
    · simp [hf.map_one]
    · exact (hf.pos_of_mem_Ioo ⟨hz₀, hz₁⟩).le

/-- Upper bound `f z ≤ r * z / (1 - Real.log z) ^ α` on `(0, 1]`. -/
theorem upper_bound_one_sub_log (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ}
    (hz : z ∈ Set.Ioc 0 1) :
    f z ≤ r * z / (1 - Real.log z) ^ α := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz₁
  · simp [hf.map_one, hf.r_pos.le]
  · rw [← one_add_abs_log_eq_one_sub_log hz.1 hz.2]
    exact hf.upper_bound ⟨hz.1, hz₁⟩

/-- Lower bound `r * z * (1 - K * z) / (1 - Real.log z) ^ α ≤ f z` on `(0, ξ₀]`. -/
theorem lower_bound_one_sub_log (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ}
    (hz : z ∈ Set.Ioc 0 ξ₀) :
    r * z * (1 - K * z) / (1 - Real.log z) ^ α ≤ f z := by
  rw [← one_add_abs_log_eq_one_sub_log hz.1 (hz.2.trans hf.ξ₀_lt_one.le)]
  exact hf.lower_bound hz

/-- Continuity of `f` on `[0, 1]`. -/
theorem continuousOn (hf : IsLogAlleeReaction f α r K ξ₀) : ContinuousOn f (Set.Icc 0 1) :=
  hf.contDiffOn.continuousOn

/-- Every `IsLogAlleeReaction` is Lipschitz on `[0, 1]`. -/
theorem exists_lipschitzOnWith (hf : IsLogAlleeReaction f α r K ξ₀) :
    ∃ L : NNReal, LipschitzOnWith L f (Set.Icc 0 1) :=
  hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc

/-- Linear upper bound across `[0, 1]`: there exists `C > 0` such that `f z ≤ C * (1 - z)` for all
`z ∈ [0, 1]`. -/
theorem le_mul_one_sub (hf : IsLogAlleeReaction f α r K ξ₀) :
    ∃ C > 0, ∀ z ∈ Set.Icc 0 1, f z ≤ C * (1 - z) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith
  refine ⟨(L : ℝ) + 1, by positivity, fun z hz ↦ ?_⟩
  have hdist := hL.dist_le_mul z hz 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.dist_eq, Real.dist_eq, hf.map_one, sub_zero,
    abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub] at hdist
  nlinarith [le_abs_self (f z), sub_nonneg.mpr hz.2]

/-- Global upper bound `f z ≤ r` across `[0, 1]`. -/
theorem le_r (hf : IsLogAlleeReaction f α r K ξ₀) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    f z ≤ r := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz₀
  · simp [hf.map_zero, hf.r_pos.le]
  · have hden : 1 ≤ (1 - Real.log z) ^ α :=
      Real.one_le_rpow (one_le_one_sub_log hz₀ hz.2) hf.α_pos.le
    calc
      f z ≤ r * z / (1 - Real.log z) ^ α := hf.upper_bound_one_sub_log ⟨hz₀, hz.2⟩
      _ ≤ r * z / 1 := div_le_div_of_nonneg_left (mul_nonneg hf.r_pos.le hz₀.le) zero_lt_one hden
      _ ≤ r := by linarith [mul_le_mul_of_nonneg_left hz.2 hf.r_pos.le]

end API

end IsLogAlleeReaction

/-- Canonical model reaction `f(z) = r * z * (1 - z) / (1 + |ln z|) ^ α` for `z > 0` and `0` for
`z ≤ 0`. -/
noncomputable def canonicalLogAllee (α r z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else r * z * (1 - z) / (1 + |Real.log z|) ^ α

theorem canonicalLogAllee_def (α r z : ℝ) :
    canonicalLogAllee α r z =
      if z ≤ 0 then 0 else r * z * (1 - z) / (1 + |Real.log z|) ^ α := rfl
@[simp, grind =] theorem canonicalLogAllee_of_nonpos {α r z : ℝ} (hz : z ≤ 0) :
    canonicalLogAllee α r z = 0 := by simp [canonicalLogAllee, hz]
theorem canonicalLogAllee_of_pos {α r z : ℝ} (hz : 0 < z) :
    canonicalLogAllee α r z = r * z * (1 - z) / (1 + |Real.log z|) ^ α := by
  simp [canonicalLogAllee, hz.not_ge]
theorem canonicalLogAllee_zero (α r : ℝ) : canonicalLogAllee α r 0 = 0 := by
  simp [canonicalLogAllee]
@[simp, grind =] theorem canonicalLogAllee_one (α r : ℝ) : canonicalLogAllee α r 1 = 0 := by
  simp [canonicalLogAllee]

private noncomputable def canonicalLogAlleeDeriv (α r z : ℝ) : ℝ :=
  if z ≤ 0 then 0
  else r * (1 - 2 * z) / (1 - Real.log z) ^ α + r * α * (1 - z) / (1 - Real.log z) ^ (α + 1)

private lemma tendsto_mul_inv_one_sub_log_rpow_nhdsGT_zero {φ : ℝ → ℝ} (hφ : Continuous φ)
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun z : ℝ ↦ φ z * ((1 - Real.log z) ^ γ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun z : ℝ ↦ 1 - Real.log z) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hinv := Filter.Tendsto.inv_tendsto_atTop ((tendsto_rpow_atTop hγ).comp h1)
  simpa using (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hinv

private lemma hasDerivWithinAt_canonicalLogAllee {α r : ℝ} (hα : 0 < α) {z : ℝ}
    (hz : z ∈ Set.Icc 0 1) :
    HasDerivWithinAt (canonicalLogAllee α r) (canonicalLogAlleeDeriv α r z) (Set.Icc 0 1) z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz₀
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    simp only [canonicalLogAlleeDeriv, le_refl, ↓reduceIte]
    have hsub : Set.Icc (0 : ℝ) 1 \ {0} = Set.Ioc 0 1 := Set.ext fun w ↦ by
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun ⟨⟨hw0, hw1⟩, hne⟩ ↦ ⟨lt_of_le_of_ne hw0 (Ne.symm hne), hw1⟩,
        fun ⟨hw0, hw1⟩ ↦ ⟨⟨hw0.le, hw1⟩, hw0.ne'⟩⟩
    rw [hsub]
    have hprod := tendsto_mul_inv_one_sub_log_rpow_nhdsGT_zero
      (φ := fun w ↦ r * (1 - w)) (by fun_prop) hα
    refine (hprod.mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [slope_def_field, canonicalLogAllee_zero, sub_zero]
    rw [canonicalLogAllee_of_pos hw.1, one_add_abs_log_eq_one_sub_log hw.1 hw.2, div_eq_mul_inv]
    field_simp [hw.1.ne']
  · have hpos_log : 0 < 1 - Real.log z := one_sub_log_pos hz₀ hz.2
    let g : ℝ → ℝ := fun w ↦ r * w * (1 - w) * (1 - Real.log w) ^ (-α)
    have hd_poly : HasDerivAt (fun w : ℝ ↦ r * w * (1 - w)) (r * (1 - 2 * z)) z := by
      have h1 : HasDerivAt (fun w : ℝ ↦ r * w) r z := by
        convert (hasDerivAt_id' z).const_mul r using 1; ring
      have h2 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z := by
        convert (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z) using 1; ring
      convert h1.fun_mul h2 using 1; ring
    have hd_log : HasDerivAt (fun w : ℝ ↦ (1 - Real.log w) ^ (-α))
        ((-α) * (1 - Real.log z) ^ (-α - 1) * (-z⁻¹)) z := by
      have h_in : HasDerivAt (fun w : ℝ ↦ 1 - Real.log w) (-z⁻¹) z := by
        convert (hasDerivAt_const z (1 : ℝ)).fun_sub (Real.hasDerivAt_log hz₀.ne') using 1; ring
      convert (Real.hasDerivAt_rpow_const (x := 1 - Real.log z) (p := -α)
        (Or.inl hpos_log.ne')).scomp z h_in using 1
      · rfl
      · simp only [smul_eq_mul]; ring
    have hd_g : HasDerivAt g (canonicalLogAlleeDeriv α r z) z := by
      convert hd_poly.fun_mul hd_log using 1
      simp only [canonicalLogAlleeDeriv, hz₀.not_ge, ↓reduceIte]
      rw [Real.rpow_neg hpos_log.le α, show -α - 1 = -(α + 1) by ring,
        Real.rpow_neg hpos_log.le (α + 1), div_eq_mul_inv, div_eq_mul_inv]
      field_simp [hz₀.ne']
    refine hd_g.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz₀), self_mem_nhdsWithin] with w hw₀ hwIcc
      rw [canonicalLogAllee_of_pos hw₀, one_add_abs_log_eq_one_sub_log hw₀ hwIcc.2]
      dsimp only [g]; rw [Real.rpow_neg (one_sub_log_pos hw₀ hwIcc.2).le, div_eq_mul_inv]
    · rw [canonicalLogAllee_of_pos hz₀, one_add_abs_log_eq_one_sub_log hz₀ hz.2]
      dsimp only [g]; rw [Real.rpow_neg hpos_log.le, div_eq_mul_inv]

/-- For every `α > 0` and `r > 0`, `canonicalLogAllee α r` satisfies `IsLogAlleeReaction` with
`K = 1` and `ξ₀ = 1 / 2`. -/
theorem isLogAlleeReaction_canonicalLogAllee {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IsLogAlleeReaction (canonicalLogAllee α r) α r 1 (1 / 2) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hderiv_eq : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (canonicalLogAllee α r) (Set.Icc 0 1) z = canonicalLogAlleeDeriv α r z :=
    fun z hz ↦ (hasDerivWithinAt_canonicalLogAllee hα hz).derivWithin (hud z hz)
  have hcont_deriv : ContinuousOn (canonicalLogAlleeDeriv α r) (Set.Icc 0 1) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz₀
    · rw [ContinuousWithinAt]
      have h0val : canonicalLogAlleeDeriv α r 0 = 0 := by simp [canonicalLogAlleeDeriv]
      rw [h0val]
      have ht1 := tendsto_mul_inv_one_sub_log_rpow_nhdsGT_zero
        (φ := fun w ↦ r * (1 - 2 * w)) (by fun_prop) hα
      have ht2 := tendsto_mul_inv_one_sub_log_rpow_nhdsGT_zero
        (φ := fun w ↦ r * α * (1 - w)) (by fun_prop) (by linarith : 0 < α + 1)
      have hsum : Tendsto
          (fun w : ℝ ↦ r * (1 - 2 * w) * ((1 - Real.log w) ^ α)⁻¹ +
            r * α * (1 - w) * ((1 - Real.log w) ^ (α + 1))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using ht1.add ht2
      have hpos_tend :
          Tendsto (canonicalLogAlleeDeriv α r) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0) := by
        refine (hsum.mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp [canonicalLogAlleeDeriv, hw.1.not_ge, div_eq_mul_inv]
      have hzero_tend :
          Tendsto (canonicalLogAlleeDeriv α r) (nhdsWithin 0 {(0 : ℝ)}) (nhds 0) := by
        rw [nhdsWithin_singleton]
        have h := tendsto_pure_nhds (canonicalLogAlleeDeriv α r) 0
        rwa [h0val] at h
      have hunion : Set.Icc (0 : ℝ) 1 = {(0 : ℝ)} ∪ Set.Ioc 0 1 := Set.ext fun w ↦ by
        simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        exact ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).imp Eq.symm fun hlt ↦ ⟨hlt, h1⟩,
          fun h ↦ h.elim (fun hw ↦ ⟨hw.ge, hw.trans_le zero_le_one⟩) fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩
      rw [hunion, nhdsWithin_union]
      exact Filter.Tendsto.sup hzero_tend hpos_tend
    · have hpos_log : 0 < 1 - Real.log z := one_sub_log_pos hz₀ hz.2
      have hlog_ca : ContinuousAt (fun w : ℝ ↦ 1 - Real.log w) z :=
        (continuous_const.continuousAt).sub (Real.continuousAt_log hz₀.ne')
      have h1_ca : ContinuousAt (fun w : ℝ ↦ r * (1 - 2 * w) / (1 - Real.log w) ^ α) z :=
        ((continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)))
          |>.continuousAt).div (hlog_ca.rpow_const (Or.inl hpos_log.ne'))
            (Real.rpow_pos_of_pos hpos_log α).ne'
      have h2_ca : ContinuousAt (fun w : ℝ ↦ r * α * (1 - w) / (1 - Real.log w) ^ (α + 1)) z :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt).div
          (hlog_ca.rpow_const (Or.inl hpos_log.ne'))
            (Real.rpow_pos_of_pos hpos_log (α + 1)).ne'
      refine (h1_ca.add h2_ca).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz₀)] with w hw
        simp [canonicalLogAlleeDeriv, hw.not_ge]
      · simp [canonicalLogAlleeDeriv, hz₀.not_ge]
  have hc1 : ContDiffOn ℝ 1 (canonicalLogAllee α r) (Set.Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun z hz ↦ (hasDerivWithinAt_canonicalLogAllee hα hz).differentiableWithinAt,
        hcont_deriv.congr hderiv_eq⟩
  refine ⟨⟨hα, hr, zero_le_one, by norm_num, by norm_num⟩, hc1,
    ⟨canonicalLogAllee_zero α r, canonicalLogAllee_one α r, ?_⟩, ?_, ?_, ?_⟩
  · rw [hderiv_eq 1 ⟨zero_le_one, le_rfl⟩]
    simp only [canonicalLogAlleeDeriv, show ¬((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, Real.log_one,
      sub_zero, Real.one_rpow, div_one, sub_self, mul_zero, add_zero]
    linarith
  · intro z hz
    rw [canonicalLogAllee_of_pos hz.1]
    have hbase : 0 < 1 + |Real.log z| := by positivity
    exact div_pos (mul_pos (mul_pos hr hz.1) (sub_pos.mpr hz.2)) (Real.rpow_pos_of_pos hbase α)
  · intro z hz
    rw [canonicalLogAllee_of_pos hz.1]
    have hbase : 0 ≤ 1 + |Real.log z| := by positivity
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hz.1] : 1 - z ≤ 1) (mul_nonneg hr.le hz.1.le))
      (Real.rpow_nonneg hbase α)).trans_eq (by ring)
  · intro z hz; rw [canonicalLogAllee_of_pos hz.1, one_mul]

/-! ### 3. Dispersal Kernels with Controlled Singularity and Decay -/

/-- Standing dispersal kernel hypothesis: `J` is measurable, nonnegative, and even with finite
second moment `∫_{|y| ≤ 1} y^2 J(y) dy ≤ 2 J₁`, controlled on `[1, +∞)` from above and on
`[R₀, +∞)` (`R₀ > 1`) from below by an antitone integrable tail profile `Z`. -/
def IsDecayKernelHyp (J Z : ℝ → ℝ) (J₀ J₁ R₀ : ℝ) : Prop :=
  (0 < J₀ ∧ 0 < J₁ ∧ 1 < R₀) ∧ (Measurable J ∧ (∀ y, 0 ≤ J y) ∧ ∀ y, J (-y) = J y) ∧
    (IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
      ∫ y in Set.Icc (-1) 1, y ^ 2 * J y ≤ 2 * J₁) ∧
    (Measurable Z ∧ AntitoneOn Z (Set.Ici 1) ∧
      (∀ z ∈ Set.Ici 1, 0 ≤ Z z) ∧ IntegrableOn Z (Set.Ici 1) volume) ∧
    (∀ z, 1 ≤ z → J z ≤ J₀ * Z z) ∧ ∀ z, R₀ ≤ z → J₀⁻¹ * Z z ≤ J z

theorem isDecayKernelHyp_def (J Z : ℝ → ℝ) (J₀ J₁ R₀ : ℝ) :
    IsDecayKernelHyp J Z J₀ J₁ R₀ =
      ((0 < J₀ ∧ 0 < J₁ ∧ 1 < R₀) ∧ (Measurable J ∧ (∀ y, 0 ≤ J y) ∧ ∀ y, J (-y) = J y) ∧
        (IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
          ∫ y in Set.Icc (-1) 1, y ^ 2 * J y ≤ 2 * J₁) ∧
        (Measurable Z ∧ AntitoneOn Z (Set.Ici 1) ∧
          (∀ z ∈ Set.Ici 1, 0 ≤ Z z) ∧ IntegrableOn Z (Set.Ici 1) volume) ∧
        (∀ z, 1 ≤ z → J z ≤ J₀ * Z z) ∧ ∀ z, R₀ ≤ z → J₀⁻¹ * Z z ≤ J z) := rfl

@[simp, grind =]
theorem isDecayKernelHyp_iff {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ} :
    IsDecayKernelHyp J Z J₀ J₁ R₀ ↔
      (0 < J₀ ∧ 0 < J₁ ∧ 1 < R₀) ∧ (Measurable J ∧ (∀ y, 0 ≤ J y) ∧ ∀ y, J (-y) = J y) ∧
        (IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
          ∫ y in Set.Icc (-1) 1, y ^ 2 * J y ≤ 2 * J₁) ∧
        (Measurable Z ∧ AntitoneOn Z (Set.Ici 1) ∧
          (∀ z ∈ Set.Ici 1, 0 ≤ Z z) ∧ IntegrableOn Z (Set.Ici 1) volume) ∧
        (∀ z, 1 ≤ z → J z ≤ J₀ * Z z) ∧ ∀ z, R₀ ≤ z → J₀⁻¹ * Z z ≤ J z := Iff.rfl

namespace IsDecayKernelHyp

section API

variable {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}

theorem J₀_pos (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : 0 < J₀ := h.1.1
theorem J₁_pos (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : 0 < J₁ := h.1.2.1
theorem one_lt_R₀ (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : 1 < R₀ := h.1.2.2
theorem measurable_J (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : Measurable J := h.2.1.1
theorem nonneg_J (h : IsDecayKernelHyp J Z J₀ J₁ R₀) (y : ℝ) : 0 ≤ J y := h.2.1.2.1 y
theorem symm_J (h : IsDecayKernelHyp J Z J₀ J₁ R₀) (y : ℝ) : J (-y) = J y := h.2.1.2.2 y
theorem integrableOn_sq_Icc (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume := h.2.2.1.1
theorem integral_sq_Icc_le (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    ∫ y in Set.Icc (-1) 1, y ^ 2 * J y ≤ 2 * J₁ := h.2.2.1.2
theorem measurable_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : Measurable Z := h.2.2.2.1.1
theorem antitoneOn_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀) : AntitoneOn Z (Set.Ici 1) :=
  h.2.2.2.1.2.1
theorem nonneg_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀) {z : ℝ} (hz : z ∈ Set.Ici 1) : 0 ≤ Z z :=
  h.2.2.2.1.2.2.1 z hz
theorem integrableOn_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IntegrableOn Z (Set.Ici 1) volume := h.2.2.2.1.2.2.2
theorem le_mul_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀) {z : ℝ} (hz : 1 ≤ z) : J z ≤ J₀ * Z z :=
  h.2.2.2.2.1 z hz
theorem inv_mul_Z_le (h : IsDecayKernelHyp J Z J₀ J₁ R₀) {z : ℝ} (hz : R₀ ≤ z) :
    J₀⁻¹ * Z z ≤ J z := h.2.2.2.2.2 z hz

/-- Integrability of `J` on `[1, +∞)`. -/
theorem integrableOn_Ici_one (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IntegrableOn J (Set.Ici 1) volume := by
  refine (h.integrableOn_Z.const_mul J₀).mono' h.measurable_J.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [Real.norm_of_nonneg (h.nonneg_J z)]
  exact h.le_mul_Z hz

/-- Integrability of `J` on the outer region `{y | 1 ≤ |y|}`. -/
theorem integrableOn_outer (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IntegrableOn J {y : ℝ | 1 ≤ |y|} volume := by
  have h_iic : IntegrableOn J (Set.Iic (-1)) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1) := Set.ext fun y ↦ by
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
    rw [← hpre, ← (funext h.symm_J : J ∘ Neg.neg = J)]
    exact hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding |>.mpr
      h.integrableOn_Ici_one
  have hunion : Set.Ici (1 : ℝ) ∪ Set.Iic (-1) = {y : ℝ | 1 ≤ |y|} := Set.ext fun y ↦ by
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_ofPred_eq, le_abs]
    exact ⟨fun hy ↦ hy.elim Or.inl fun h1 ↦ Or.inr (by linarith),
      fun hy ↦ hy.elim Or.inl fun h1 ↦ Or.inr (by linarith)⟩
  exact hunion ▸ h.integrableOn_Ici_one.union h_iic

/-- Half-interval second-moment bound `∫ y in [0, 1], y ^ 2 * J y ≤ J₁` deduced from symmetry. -/
theorem integral_sq_Icc_zero_one_le (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    ∫ y in Set.Icc 0 1, y ^ 2 * J y ≤ J₁ := by
  let g : ℝ → ℝ := fun y ↦ y ^ 2 * J y
  have hg_even : ∀ y, g (-y) = g y := fun y ↦ by simp [g, h.symm_J]
  have hint_pos : IntegrableOn g (Set.Icc 0 1) volume :=
    h.integrableOn_sq_Icc.mono_set (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hint_neg : IntegrableOn g (Set.Icc (-1) 0) volume :=
    h.integrableOn_sq_Icc.mono_set (Set.Icc_subset_Icc le_rfl zero_le_one)
  have hsplit : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Ioc 0 1 := Set.ext fun y ↦ by
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt y 0).imp (fun hy ↦ ⟨h1, hy⟩) fun hy ↦ ⟨hy, h2⟩,
      fun hy ↦ hy.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans zero_le_one⟩) fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) 0) (Set.Ioc 0 1) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.1.not_ge hy1.2
  have heq_neg : ∫ y in Set.Icc (-1) 0, g y = ∫ y in Set.Icc 0 1, g y := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (-1) 0 := Set.ext fun y ↦ by
      simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    calc
      ∫ y in Set.Icc (-1) 0, g y = ∫ y in Neg.neg ⁻¹' Set.Icc (0 : ℝ) 1, g (-y) := by
        rw [hpre]; exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ (hg_even y).symm
      _ = ∫ y in Set.Icc 0 1, g y :=
        hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding g (Set.Icc 0 1)
  have htotal : ∫ y in Set.Icc (-1) 1, g y = 2 * ∫ y in Set.Icc 0 1, g y := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_neg
      (hint_pos.mono_set Set.Ioc_subset_Icc_self), ← integral_Icc_eq_integral_Ioc, heq_neg, two_mul]
  have hle := h.integral_sq_Icc_le
  change ∫ y in Set.Icc (-1) 1, g y ≤ 2 * J₁ at hle
  change ∫ y in Set.Icc 0 1, g y ≤ J₁
  linarith

/-- Global integrability of `y ↦ min (y ^ 2) 1 * J y` on `ℝ`. -/
theorem integrable_min_sq_one_mul (h : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    Integrable (fun y ↦ min (y ^ 2) 1 * J y) volume := by
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} := Set.ext fun y ↦ by
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    exact (le_total |y| 1).imp abs_le.mp id
  rw [huniv]
  refine IntegrableOn.union ?_ ?_
  · refine h.integrableOn_sq_Icc.congr_fun (fun y hy ↦ ?_) measurableSet_Icc
    simp [min_eq_left (by nlinarith [hy.1, hy.2] : y ^ 2 ≤ 1)]
  · refine h.integrableOn_outer.congr_fun (fun y hy ↦ ?_)
      (measurableSet_le measurable_const measurable_norm)
    change 1 ≤ |y| at hy
    simp [min_eq_right (by nlinarith [sq_abs y] : 1 ≤ y ^ 2)]

/-- Strict positivity `0 < ∫ y, min (y ^ 2) 1 * J y` whenever the tail profile `Z` is strictly
positive on `[R₀, +∞)`. -/
theorem pos_integral_min_sq_one_of_pos_Z (h : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZpos : ∀ z, R₀ ≤ z → 0 < Z z) :
    0 < ∫ y, min (y ^ 2) 1 * J y := by
  let c := J₀⁻¹ * Z (R₀ + 1)
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr h.J₀_pos) (hZpos (R₀ + 1) (by linarith))
  have h1 : c ≤ ∫ y in Set.Icc R₀ (R₀ + 1), min (y ^ 2) 1 * J y := by
    have hconst : ∫ _ in Set.Icc R₀ (R₀ + 1), c = c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp))
      h.integrable_min_sq_one_mul.integrableOn measurableSet_Icc fun y hy ↦ ?_
    have hy_mem : y ∈ Set.Ici (1 : ℝ) := h.one_lt_R₀.le.trans hy.1
    have hR1_mem : R₀ + 1 ∈ Set.Ici (1 : ℝ) := by change (1 : ℝ) ≤ R₀ + 1; linarith [h.one_lt_R₀]
    rw [min_eq_right (by nlinarith [show (1 : ℝ) ≤ y from hy_mem]), one_mul]
    exact (mul_le_mul_of_nonneg_left (h.antitoneOn_Z hy_mem hR1_mem hy.2)
      (inv_pos.mpr h.J₀_pos).le).trans (h.inv_mul_Z_le hy.1)
  have h2 : ∫ y in Set.Icc R₀ (R₀ + 1), min (y ^ 2) 1 * J y ≤ ∫ y, min (y ^ 2) 1 * J y :=
    setIntegral_le_integral h.integrable_min_sq_one_mul
      (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (h.nonneg_J y))
  exact hc_pos.trans_le (h1.trans h2)

end API

end IsDecayKernelHyp

/-- Canonical singular dispersal kernel with `y⁻²` core on `|y| < 1` and sub-exponential tail
`exp (-|y| ^ β)` on `|y| ≥ 1`. -/
noncomputable def canonicalSubexpKernel (β y : ℝ) : ℝ :=
  if |y| < 1 then (y ^ 2)⁻¹ else Real.exp (-|y| ^ β)

theorem canonicalSubexpKernel_def (β y : ℝ) :
    canonicalSubexpKernel β y = if |y| < 1 then (y ^ 2)⁻¹ else Real.exp (-|y| ^ β) := rfl
theorem canonicalSubexpKernel_of_abs_lt_one {β y : ℝ} (hy : |y| < 1) :
    canonicalSubexpKernel β y = (y ^ 2)⁻¹ := by simp [canonicalSubexpKernel, hy]
theorem canonicalSubexpKernel_of_one_le_abs {β y : ℝ} (hy : 1 ≤ |y|) :
    canonicalSubexpKernel β y = Real.exp (-|y| ^ β) := by simp [canonicalSubexpKernel, hy.not_gt]
@[simp, grind =] theorem canonicalSubexpKernel_zero (β : ℝ) : canonicalSubexpKernel β 0 = 0 := by
  simp [canonicalSubexpKernel]
@[simp, grind =] theorem canonicalSubexpKernel_neg (β y : ℝ) :
    canonicalSubexpKernel β (-y) = canonicalSubexpKernel β y := by simp [canonicalSubexpKernel]

/-- Canonical singular dispersal kernel with `y⁻²` core on `|y| < 1` and algebraic tail
`|y| ^ (-(1 + 2 * s))` on `|y| ≥ 1`. -/
noncomputable def canonicalAlgKernel (s y : ℝ) : ℝ :=
  if |y| < 1 then (y ^ 2)⁻¹ else |y| ^ (-(1 + 2 * s))

theorem canonicalAlgKernel_def (s y : ℝ) :
    canonicalAlgKernel s y = if |y| < 1 then (y ^ 2)⁻¹ else |y| ^ (-(1 + 2 * s)) := rfl
theorem canonicalAlgKernel_of_abs_lt_one {s y : ℝ} (hy : |y| < 1) :
    canonicalAlgKernel s y = (y ^ 2)⁻¹ := by simp [canonicalAlgKernel, hy]
theorem canonicalAlgKernel_of_one_le_abs {s y : ℝ} (hy : 1 ≤ |y|) :
    canonicalAlgKernel s y = |y| ^ (-(1 + 2 * s)) := by simp [canonicalAlgKernel, hy.not_gt]
@[simp, grind =] theorem canonicalAlgKernel_zero (s : ℝ) : canonicalAlgKernel s 0 = 0 := by
  simp [canonicalAlgKernel]
@[simp, grind =] theorem canonicalAlgKernel_neg (s y : ℝ) :
    canonicalAlgKernel s (-y) = canonicalAlgKernel s y := by simp [canonicalAlgKernel]

private lemma isDecayKernelHyp_of_singular_core {Z : ℝ → ℝ} (hZm : Measurable Z)
    (hZanti : AntitoneOn Z (Set.Ici 1)) (hZnn : ∀ z, 0 ≤ Z |z|)
    (hZint : IntegrableOn Z (Set.Ici 1) volume) :
    IsDecayKernelHyp (fun y : ℝ ↦ if |y| < 1 then (y ^ 2)⁻¹ else Z |y|) Z 1 1 2 := by
  let J : ℝ → ℝ := fun y ↦ if |y| < 1 then (y ^ 2)⁻¹ else Z |y|
  have hJm : Measurable J :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      ((measurable_id.pow_const 2).inv) (hZm.comp measurable_norm)
  have hae_one : (fun y : ℝ ↦ y ^ 2 * J y) =ᵐ[volume.restrict (Set.Icc (-1) 1)]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hsub : {y : ℝ | y ∈ Set.Icc (-1) 1 → y ^ 2 * J y = 1}ᶜ ⊆ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hy
      rcases hy with ⟨hyIcc, hne⟩
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have habs : |y| < 1 := abs_lt.mpr
        ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hnot.1), lt_of_le_of_ne hyIcc.2 hnot.2.2⟩
      exact hne (by simp [J, habs, mul_inv_cancel₀ (pow_ne_zero 2 hnot.2.1)])
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
  have hint_sq : IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume :=
    (integrableOn_const (hs := by simp)).congr_fun_ae hae_one.symm
  have hint_val : ∫ y in Set.Icc (-1) 1, y ^ 2 * J y = 2 := by
    rw [integral_congr_ae hae_one, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  refine ⟨⟨zero_lt_one, zero_lt_one, one_lt_two⟩, ⟨hJm, fun y ↦ ?_, fun _ ↦ by simp⟩,
    ⟨hint_sq, by linarith [hint_val]⟩,
    ⟨hZm, hZanti, fun z hz ↦ ?_, hZint⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [J]; split_ifs; · positivity
    · exact hZnn y
  · simpa [abs_of_nonneg (zero_le_one.trans hz)] using hZnn z
  · simp [abs_of_nonneg (zero_le_one.trans hz), not_lt.mpr hz]
  · have hz1 : 1 ≤ z := by linarith
    simp [abs_of_nonneg (zero_le_one.trans hz1), not_lt.mpr hz1]

/-- For every `β > 0`, `canonicalSubexpKernel β` satisfies `IsDecayKernelHyp` with tail profile
`z ↦ Real.exp (-z ^ β)` and constants `J₀ = 1`, `J₁ = 1`, `R₀ = 2`. -/
theorem isDecayKernelHyp_canonicalSubexpKernel {β : ℝ} (hβ : 0 < β) :
    IsDecayKernelHyp (canonicalSubexpKernel β) (fun z ↦ Real.exp (-z ^ β)) 1 1 2 := by
  refine isDecayKernelHyp_of_singular_core (Z := fun z ↦ Real.exp (-z ^ β))
    (Real.continuous_exp.measurable.comp ((measurable_id.pow_const β).neg))
    (fun _ hz₁ _ _ hle ↦ Real.exp_le_exp.mpr
      (neg_le_neg (Real.rpow_le_rpow (zero_le_one.trans hz₁) hle hβ.le)))
    (fun _ ↦ Real.exp_nonneg _) ?_
  simpa using integrableOn_rpow_mul_exp_neg_rpow hβ 0

/-- For every `s > 0`, `canonicalAlgKernel s` satisfies `IsDecayKernelHyp` with tail profile
`z ↦ z ^ (-(1 + 2 * s))` and constants `J₀ = 1`, `J₁ = 1`, `R₀ = 2`. -/
theorem isDecayKernelHyp_canonicalAlgKernel {s : ℝ} (hs : 0 < s) :
    IsDecayKernelHyp (canonicalAlgKernel s) (fun z ↦ z ^ (-(1 + 2 * s))) 1 1 2 := by
  refine isDecayKernelHyp_of_singular_core (Z := fun z ↦ z ^ (-(1 + 2 * s)))
    (measurable_id.pow_const _)
    (fun _ hz₁ _ _ hle ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hz₁) hle
      (by linarith))
    (fun z ↦ Real.rpow_nonneg (abs_nonneg z) _) ?_
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

/-! ### 4. Front-Like Initial Data -/

/-- Standing front-like initial condition hypothesis: `u₀ : ℝ → ℝ` is of class `C¹`, takes values
in `[0, 1]`, is uniformly bounded away from `0` near `-∞`, and vanishes on `[a, +∞)`. -/
def IsFrontInitialData (u₀ : ℝ → ℝ) (a : ℝ) : Prop :=
  ContDiff ℝ 1 u₀ ∧ (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
    (∃ M > 0, ∃ b : ℝ, ∀ x ≤ b, M ≤ u₀ x) ∧ ∀ x, a ≤ x → u₀ x = 0

theorem isFrontInitialData_def (u₀ : ℝ → ℝ) (a : ℝ) :
    IsFrontInitialData u₀ a =
      (ContDiff ℝ 1 u₀ ∧ (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        (∃ M > 0, ∃ b : ℝ, ∀ x ≤ b, M ≤ u₀ x) ∧ ∀ x, a ≤ x → u₀ x = 0) := rfl

@[simp, grind =]
theorem isFrontInitialData_iff {u₀ : ℝ → ℝ} {a : ℝ} :
    IsFrontInitialData u₀ a ↔
      ContDiff ℝ 1 u₀ ∧ (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        (∃ M > 0, ∃ b : ℝ, ∀ x ≤ b, M ≤ u₀ x) ∧ ∀ x, a ≤ x → u₀ x = 0 := Iff.rfl

namespace IsFrontInitialData

variable {u₀ : ℝ → ℝ} {a : ℝ}

theorem contDiff (hu₀ : IsFrontInitialData u₀ a) : ContDiff ℝ 1 u₀ := hu₀.1
theorem continuous (hu₀ : IsFrontInitialData u₀ a) : Continuous u₀ := hu₀.contDiff.continuous
theorem nonneg (hu₀ : IsFrontInitialData u₀ a) (x : ℝ) : 0 ≤ u₀ x := (hu₀.2.1 x).1
theorem le_one (hu₀ : IsFrontInitialData u₀ a) (x : ℝ) : u₀ x ≤ 1 := (hu₀.2.1 x).2
theorem exists_left_lower_bound (hu₀ : IsFrontInitialData u₀ a) :
    ∃ M > 0, ∃ b : ℝ, ∀ x ≤ b, M ≤ u₀ x := hu₀.2.2.1
theorem eq_zero_of_le (hu₀ : IsFrontInitialData u₀ a) {x : ℝ} (hx : a ≤ x) : u₀ x = 0 :=
  hu₀.2.2.2 x hx
end IsFrontInitialData

/-- For any bounded function `u₀ : ℝ → ℝ`, uniform positivity on a left half-line `(-∞, b]` is
equivalent to `0 < Filter.liminf u₀ Filter.atBot`. -/
theorem exists_pos_forall_le_iff_liminf_atBot_pos {u₀ : ℝ → ℝ}
    (h_low : ∃ c : ℝ, ∀ x, c ≤ u₀ x) (h_high : ∃ C : ℝ, ∀ x, u₀ x ≤ C) :
    (∃ M > 0, ∃ b : ℝ, ∀ x ≤ b, M ≤ u₀ x) ↔ 0 < Filter.liminf u₀ Filter.atBot := by
  rcases h_low with ⟨c, hc⟩; rcases h_high with ⟨C, hC⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atBot u₀ :=
    ⟨c, Filter.eventually_map.mpr (Eventually.of_forall fun x ↦ hc x)⟩
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atBot u₀ :=
    ⟨C, Filter.eventually_map.mpr (Eventually.of_forall fun x ↦ hC x)⟩
  constructor
  · rintro ⟨M, hM, b, hb⟩
    exact hM.trans_le
      (Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge (Filter.eventually_atBot.mpr ⟨b, hb⟩))
  · intro hpos
    rcases Filter.eventually_atBot.mp
      (Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge) with ⟨b, hb⟩
    exact ⟨Filter.liminf u₀ Filter.atBot / 2, half_pos hpos, b, fun x hx ↦ (hb x hx).le⟩

/-- Equivalence of `IsFrontInitialData u₀ a` with the `0 < liminf_{x → -∞} u₀(x)` formulation. -/
theorem isFrontInitialData_iff_liminf_atBot_pos {u₀ : ℝ → ℝ} {a : ℝ} :
    IsFrontInitialData u₀ a ↔
      ContDiff ℝ 1 u₀ ∧ (∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) ∧
        0 < Filter.liminf u₀ Filter.atBot ∧ ∀ x, a ≤ x → u₀ x = 0 := by
  rw [isFrontInitialData_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hbdd ↦ and_congr_left fun _ ↦ ?_
  exact exists_pos_forall_le_iff_liminf_atBot_pos ⟨0, fun x ↦ (hbdd x).1⟩ ⟨1, fun x ↦ (hbdd x).2⟩

/-- Canonical smooth front-like initial profile `u₀(x) = smoothTransition(a - x)`, equal to `1` on
`(-∞, a - 1]` and `0` on `[a, +∞)`. -/
noncomputable def canonicalFrontInitialData (a x : ℝ) : ℝ :=
  Real.smoothTransition (a - x)

theorem canonicalFrontInitialData_def (a x : ℝ) :
    canonicalFrontInitialData a x = Real.smoothTransition (a - x) := rfl
@[simp, grind =] theorem canonicalFrontInitialData_apply (a x : ℝ) :
    canonicalFrontInitialData a x = Real.smoothTransition (a - x) := rfl
theorem canonicalFrontInitialData_of_le {a x : ℝ} (hx : a ≤ x) :
    canonicalFrontInitialData a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)
theorem canonicalFrontInitialData_eq_one_of_le {a x : ℝ} (hx : x ≤ a - 1) :
    canonicalFrontInitialData a x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- For every cutoff point `a : ℝ`, `canonicalFrontInitialData a` satisfies
`IsFrontInitialData (canonicalFrontInitialData a) a`. -/
theorem isFrontInitialData_canonicalFrontInitialData (a : ℝ) :
    IsFrontInitialData (canonicalFrontInitialData a) a :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id),
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨1, zero_lt_one, a - 1, fun _ hx ↦ (canonicalFrontInitialData_eq_one_of_le hx).ge⟩,
    fun _ hx ↦ canonicalFrontInitialData_of_le hx⟩

/-! ### 5. Lower Level Sets and Front Position -/

/-- Lower spatial level set `E_λ(t) = {x ∈ ℝ | u(t, x) ≤ λ}` of a space-time profile `u` at
threshold `lam` and time `t`. -/
def lowerLevelSet (u : ℝ → ℝ → ℝ) (lam t : ℝ) : Set ℝ := {x : ℝ | u t x ≤ lam}

theorem lowerLevelSet_def (u : ℝ → ℝ → ℝ) (lam t : ℝ) :
    lowerLevelSet u lam t = {x : ℝ | u t x ≤ lam} := rfl
@[simp, grind =] theorem mem_lowerLevelSet_iff {u : ℝ → ℝ → ℝ} {lam t x : ℝ} :
    x ∈ lowerLevelSet u lam t ↔ u t x ≤ lam := Iff.rfl

/-- Invasion front position `X_λ(t) = inf E_λ(t) = sInf {x ∈ ℝ | u(t, x) ≤ λ}`. -/
noncomputable def frontPosition (u : ℝ → ℝ → ℝ) (lam t : ℝ) : ℝ := sInf (lowerLevelSet u lam t)

theorem frontPosition_def (u : ℝ → ℝ → ℝ) (lam t : ℝ) :
    frontPosition u lam t = sInf (lowerLevelSet u lam t) := rfl

/-- If `u t x > lam` for all `x < b`, then `lowerLevelSet u lam t` is bounded below by `b`. -/
theorem bddBelow_lowerLevelSet_of_gt {u : ℝ → ℝ → ℝ} {lam t b : ℝ}
    (hgt : ∀ x < b, lam < u t x) :
    BddBelow (lowerLevelSet u lam t) :=
  ⟨b, fun x hx ↦ not_lt.mp fun hxb ↦ (hgt x hxb).not_ge hx⟩

/-- Lower bound on `frontPosition`: if `lowerLevelSet u lam t` is nonempty and `u t x > lam` for
all `x < b`, then `b ≤ frontPosition u lam t`. -/
theorem le_frontPosition_of_gt {u : ℝ → ℝ → ℝ} {lam t b : ℝ}
    (hne : (lowerLevelSet u lam t).Nonempty) (hgt : ∀ x < b, lam < u t x) :
    b ≤ frontPosition u lam t :=
  le_csInf hne fun x hx ↦ not_lt.mp fun hxb ↦ (hgt x hxb).not_ge hx

/-- Upper bound on `frontPosition`: if `lowerLevelSet u lam t` is bounded below and `u t B ≤ lam`,
then `frontPosition u lam t ≤ B`. -/
theorem frontPosition_le_of_le {u : ℝ → ℝ → ℝ} {lam t B : ℝ}
    (hbdd : BddBelow (lowerLevelSet u lam t)) (hB : u t B ≤ lam) :
    frontPosition u lam t ≤ B :=
  csInf_le hbdd hB

/-- Monotonicity of `frontPosition` under pointwise profile comparison `u(t, ·) ≤ v(t, ·)`. -/
theorem frontPosition_mono {u v : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hbdd : BddBelow (lowerLevelSet u lam t)) (hne : (lowerLevelSet v lam t).Nonempty)
    (huv : ∀ x, u t x ≤ v t x) :
    frontPosition u lam t ≤ frontPosition v lam t :=
  csInf_le_csInf hbdd hne fun x hx ↦ (huv x).trans hx

/-- Antitonicity of `frontPosition` in the level threshold `lam₁ ≤ lam₂`. -/
theorem frontPosition_antitone_lam {u : ℝ → ℝ → ℝ} {lam₁ lam₂ t : ℝ}
    (hbdd : BddBelow (lowerLevelSet u lam₂ t)) (hne : (lowerLevelSet u lam₁ t).Nonempty)
    (hlam : lam₁ ≤ lam₂) :
    frontPosition u lam₂ t ≤ frontPosition u lam₁ t :=
  csInf_le_csInf hbdd hne fun _ hx ↦ hx.trans hlam

end Papers.arxiv_2412_06505
