module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Hesoun, Petr Stehlík, "Heterogeneous
   carrying capacities and global extinction in metapopulations", arXiv:2412.17461,
   https://arxiv.org/abs/2412.17461. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium

/-!
# Heterogeneous Two-Patch Metapopulation Models, Reduction, and Nullcline Multiplicity

Formalization of the ODE models, reaction nonlinearities, dimensionless parameter reduction,
equilibrium box confinement, and large-capacity-ratio equilibrium multiplicity from Sections 1, 2,
and 4 of Jakub Hesoun and Petr Stehlík, *Heterogeneous carrying capacities and global extinction in
metapopulations* (`arXiv:2412.17461v1`).

## Main declarations

* **Reaction nonlinearities**: `Papers.arxiv_2412_17461.balancedCubic`,
  `Papers.arxiv_2412_17461.balancedCubic_lt_quarter_sub`,
  `Papers.arxiv_2412_17461.balancedCubic_le_sqrt_three_div_36`,
  `Papers.arxiv_2412_17461.alleeReaction`, `Papers.arxiv_2412_17461.alleeReaction_one_half`,
  `Papers.arxiv_2412_17461.sawtoothCaricature`,
  `Papers.arxiv_2412_17461.continuous_sawtoothCaricature`.
* **Planar ODE vector fields**: `Papers.arxiv_2412_17461.twoPatchField`,
  `Papers.arxiv_2412_17461.hasFDerivAt_twoPatchField`,
  `Papers.arxiv_2412_17461.hasFDerivAt_twoPatchField_zero`,
  `Papers.arxiv_2412_17461.locallyLipschitzOn_twoPatchField`,
  `Papers.arxiv_2412_17461.balancedTwoPatchField`,
  `Papers.arxiv_2412_17461.locallyLipschitzOn_balancedTwoPatchField`,
  `Papers.arxiv_2412_17461.generalAlleeField`, `Papers.arxiv_2412_17461.balancedAlleeField`,
  `Papers.arxiv_2412_17461.sawtoothTwoPatchField`,
  `Papers.arxiv_2412_17461.continuous_sawtoothTwoPatchField`.
* **Dimensionless reduction and box confinement**:
  `Papers.arxiv_2412_17461.twoPatchField_eq_zero_iff_balancedTwoPatchField`,
  `Papers.arxiv_2412_17461.generalAlleeField_eq_zero_iff_balancedAlleeField`,
  `Papers.arxiv_2412_17461.twoPatchField_eq_zero_iff_const_ode`,
  `Papers.arxiv_2412_17461.isGlobalForwardODESol_twoPatchField_iff_balanced`,
  `Papers.arxiv_2412_17461.twoPatchField_stationary_mem_box`.
* **Nullclines and equilibrium multiplicity**: `Papers.arxiv_2412_17461.nuX`,
  `Papers.arxiv_2412_17461.nuY`,
  `Papers.arxiv_2412_17461.balancedTwoPatchField_eq_zero_iff_nullclines`,
  `Papers.arxiv_2412_17461.exists_two_nonneg_stationary_balanced_of_gamma_eq_one_half`,
  `Papers.arxiv_2412_17461.exists_stationary_balanced_Ioo_of_gamma_mem_Ioo`,
  `Papers.arxiv_2412_17461.exists_three_nonneg_stationary_balanced_of_gamma_mem_Ioo`.

## Source correspondence

- `paper.tex` (`arXiv:2412.17461v1`):
  - Eq. (1): `Papers.arxiv_2412_17461.twoPatchField`,
    `Papers.arxiv_2412_17461.hasFDerivAt_twoPatchField`,
    `Papers.arxiv_2412_17461.hasFDerivAt_twoPatchField_zero`,
    `Papers.arxiv_2412_17461.locallyLipschitzOn_twoPatchField`,
    `Papers.arxiv_2412_17461.twoPatchField_eq_zero_iff_const_ode`,
    `Papers.arxiv_2412_17461.twoPatchField_stationary_mem_box`.
  - Eqs. (3)–(4): `Papers.arxiv_2412_17461.balancedCubic`,
    `Papers.arxiv_2412_17461.balancedTwoPatchField`,
    `Papers.arxiv_2412_17461.twoPatchField_eq_zero_iff_balancedTwoPatchField`,
    `Papers.arxiv_2412_17461.isGlobalForwardODESol_twoPatchField_iff_balanced`.
  - Eq. (5): `Papers.arxiv_2412_17461.nuX`, `Papers.arxiv_2412_17461.nuY`,
    `Papers.arxiv_2412_17461.balancedTwoPatchField_eq_zero_iff_nullclines`.
  - Lemma 3:
    `Papers.arxiv_2412_17461.exists_two_nonneg_stationary_balanced_of_gamma_eq_one_half`,
    `Papers.arxiv_2412_17461.exists_stationary_balanced_Ioo_of_gamma_mem_Ioo`,
    `Papers.arxiv_2412_17461.exists_three_nonneg_stationary_balanced_of_gamma_mem_Ioo`.
  - Eq. (13): `Papers.arxiv_2412_17461.alleeReaction`,
    `Papers.arxiv_2412_17461.generalAlleeField`, `Papers.arxiv_2412_17461.balancedAlleeField`,
    `Papers.arxiv_2412_17461.generalAlleeField_eq_zero_iff_balancedAlleeField`.
  - Eq. (15): `Papers.arxiv_2412_17461.sawtoothCaricature`,
    `Papers.arxiv_2412_17461.sawtoothTwoPatchField`.
-/

@[expose] public section

open Filter Metric Set Topology ODE

namespace Papers.arxiv_2412_17461

private lemma locallyLipschitzOn_univ_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 1 g) : LocallyLipschitzOn univ g := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ := hg.contDiffAt.exists_lipschitzOnWith; ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-! ### 1. Reaction Nonlinearities -/

section ReactionNonlinearities

/-- Balanced cubic Allee reaction `f(s) = s * (1 - s) * (s - 1 / 2)`. -/
noncomputable def balancedCubic (s : ℝ) : ℝ := s * (1 - s) * (s - 1 / 2)

theorem balancedCubic_def : balancedCubic = fun s : ℝ ↦ s * (1 - s) * (s - 1 / 2) := rfl
@[simp, grind =]
theorem balancedCubic_apply (s : ℝ) : balancedCubic s = s * (1 - s) * (s - 1 / 2) := rfl
/-- Evaluation of `ODE.balancedCubic` at `0`. -/
theorem balancedCubic_zero : balancedCubic 0 = 0 := by norm_num
/-- Evaluation of `ODE.balancedCubic` at `1 / 2`. -/
theorem balancedCubic_one_half : balancedCubic (1 / 2) = 0 := by norm_num
/-- Evaluation of `ODE.balancedCubic` at `1`. -/
theorem balancedCubic_one : balancedCubic 1 = 0 := by norm_num

/-- Smoothness of `ODE.balancedCubic` of arbitrary order `n`. -/
theorem contDiff_balancedCubic {n : WithTop ℕ∞} : ContDiff ℝ n balancedCubic :=
  ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_id.sub contDiff_const))
/-- Exact derivative of `ODE.balancedCubic` at `s`. -/
theorem hasDerivAt_balancedCubic (s : ℝ) :
    HasDerivAt balancedCubic (-3 * s ^ 2 + 3 * s - 1 / 2) s := by
  rw [balancedCubic_def]
  exact (((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).const_sub 1)).fun_mul
    ((hasDerivAt_id' s).sub_const (1 / 2))).congr_deriv (by ring)

/-- `ODE.balancedCubic` is strictly positive on `(-∞, 0)`. -/
theorem balancedCubic_pos_of_lt_zero {s : ℝ} (hs : s < 0) : 0 < balancedCubic s :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is nonnegative on `(-∞, 0]`. -/
theorem balancedCubic_nonneg_of_nonpos {s : ℝ} (hs : s ≤ 0) : 0 ≤ balancedCubic s :=
  mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is strictly negative on `(0, 1 / 2)`. -/
theorem balancedCubic_neg_of_Ioo_zero_one_half {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1 / 2) :
    balancedCubic s < 0 :=
  mul_neg_of_pos_of_neg (mul_pos hs₀ (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is nonpositive on `[0, 1 / 2]`. -/
theorem balancedCubic_nonpos_of_Icc_zero_one_half {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) :
    balancedCubic s ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs₀ (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is strictly positive on `(1 / 2, 1)`. -/
theorem balancedCubic_pos_of_Ioo_one_half_one {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    0 < balancedCubic s :=
  mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is nonnegative on `[1 / 2, 1]`. -/
theorem balancedCubic_nonneg_of_Icc_one_half_one {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ balancedCubic s :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is strictly negative on `(1, ∞)`. -/
theorem balancedCubic_neg_of_one_lt {s : ℝ} (hs : 1 < s) : balancedCubic s < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
/-- `ODE.balancedCubic` is nonpositive on `[1, ∞)`. -/
theorem balancedCubic_nonpos_of_one_le {s : ℝ} (hs : 1 ≤ s) : balancedCubic s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    (by linarith)

/-- Strict secant upper bound `balancedCubic s < (1 / 4) * (s - 1 / 2)` for `1 / 2 < s`. -/
theorem balancedCubic_lt_quarter_sub {s : ℝ} (hs : 1 / 2 < s) :
    balancedCubic s < (1 / 4) * (s - 1 / 2) := by
  have hdiff : (1 / 4) * (s - 1 / 2) - balancedCubic s = (s - 1 / 2) ^ 3 := by
    rw [balancedCubic_apply]; ring
  linarith [pow_pos (sub_pos.mpr hs) 3]

/-- Uniform upper bound `balancedCubic s ≤ √3 / 36` on `[0, 1]`. -/
theorem balancedCubic_le_sqrt_three_div_36 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    balancedCubic s ≤ Real.sqrt 3 / 36 := by
  by_cases hs_le : s ≤ 1 / 2
  · exact (balancedCubic_nonpos_of_Icc_zero_one_half hs.1 hs_le).trans (by positivity)
  · have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_cu : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsqrt_sq]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hid : Real.sqrt 3 / 36 - balancedCubic s =
        (s - 1 / 2 - Real.sqrt 3 / 6) ^ 2 * (s - 1 / 2 + Real.sqrt 3 / 3) := by
      calc Real.sqrt 3 / 36 - balancedCubic s
          = (s - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (s - 1 / 2) + Real.sqrt 3 / 36 := by
            rw [balancedCubic_apply]; ring
        _ = (s - 1 / 2) ^ 3 - (Real.sqrt 3 ^ 2 / 12) * (s - 1 / 2) + Real.sqrt 3 ^ 3 / 108 := by
            rw [hsqrt_sq, hsqrt_cu]; ring
        _ = (s - 1 / 2 - Real.sqrt 3 / 6) ^ 2 * (s - 1 / 2 + Real.sqrt 3 / 3) := by ring
    have hrem : 0 ≤ (s - 1 / 2 - Real.sqrt 3 / 6) ^ 2 * (s - 1 / 2 + Real.sqrt 3 / 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- General Allee cubic reaction `f_a(s) = s * (1 - s) * (s - a)` with viability threshold
`a`. -/
noncomputable def alleeReaction (a s : ℝ) : ℝ := s * (1 - s) * (s - a)

theorem alleeReaction_def (a : ℝ) : alleeReaction a = fun s : ℝ ↦ s * (1 - s) * (s - a) := rfl
@[simp, grind =]
theorem alleeReaction_apply (a s : ℝ) : alleeReaction a s = s * (1 - s) * (s - a) := rfl
/-- At `a = 1 / 2`, `ODE.alleeReaction` reduces to `ODE.balancedCubic`. -/
theorem alleeReaction_one_half (s : ℝ) : alleeReaction (1 / 2) s = balancedCubic s := rfl
/-- Evaluation of `ODE.alleeReaction a` at `0`. -/
theorem alleeReaction_zero (a : ℝ) : alleeReaction a 0 = 0 := by norm_num
/-- Evaluation of `ODE.alleeReaction a` at `a`. -/
theorem alleeReaction_self (a : ℝ) : alleeReaction a a = 0 := by simp
/-- Evaluation of `ODE.alleeReaction a` at `1`. -/
theorem alleeReaction_one (a : ℝ) : alleeReaction a 1 = 0 := by norm_num

/-- Smoothness of `ODE.alleeReaction a` of arbitrary order `n`. -/
theorem contDiff_alleeReaction {n : WithTop ℕ∞} (a : ℝ) : ContDiff ℝ n (alleeReaction a) :=
  ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_id.sub contDiff_const))
/-- Exact derivative of `ODE.alleeReaction a` at `s`. -/
theorem hasDerivAt_alleeReaction (a s : ℝ) :
    HasDerivAt (alleeReaction a) (-3 * s ^ 2 + 2 * (a + 1) * s - a) s := by
  rw [alleeReaction_def]
  exact (((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).const_sub 1)).fun_mul
    ((hasDerivAt_id' s).sub_const a)).congr_deriv (by ring)

/-- For `0 ≤ a`, `ODE.alleeReaction a` is strictly positive on `(-∞, 0)`. -/
theorem alleeReaction_pos_of_lt_zero {a s : ℝ} (ha₀ : 0 ≤ a) (hs : s < 0) :
    0 < alleeReaction a s :=
  mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hs (by linarith)) (by linarith)
/-- For `0 ≤ a`, `ODE.alleeReaction a` is nonnegative on `(-∞, 0]`. -/
theorem alleeReaction_nonneg_of_nonpos {a s : ℝ} (ha₀ : 0 ≤ a) (hs : s ≤ 0) :
    0 ≤ alleeReaction a s :=
  mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs (by linarith)) (by linarith)
/-- For `a ≤ 1`, `ODE.alleeReaction a` is strictly negative on `(0, a)`. -/
theorem alleeReaction_neg_of_Ioo_zero_left {a s : ℝ} (ha₁ : a ≤ 1) (hs₀ : 0 < s) (hs₁ : s < a) :
    alleeReaction a s < 0 :=
  mul_neg_of_pos_of_neg (mul_pos hs₀ (by linarith)) (by linarith)
/-- For `a ≤ 1`, `ODE.alleeReaction a` is nonpositive on `[0, a]`. -/
theorem alleeReaction_nonpos_of_Icc_zero_left {a s : ℝ} (ha₁ : a ≤ 1) (hs₀ : 0 ≤ s) (hs₁ : s ≤ a) :
    alleeReaction a s ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs₀ (by linarith)) (by linarith)
/-- For `0 ≤ a`, `ODE.alleeReaction a` is strictly positive on `(a, 1)`. -/
theorem alleeReaction_pos_of_Ioo_right_one {a s : ℝ} (ha₀ : 0 ≤ a) (hs₀ : a < s) (hs₁ : s < 1) :
    0 < alleeReaction a s :=
  mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
/-- For `0 ≤ a`, `ODE.alleeReaction a` is nonnegative on `[a, 1]`. -/
theorem alleeReaction_nonneg_of_Icc_right_one {a s : ℝ} (ha₀ : 0 ≤ a) (hs₀ : a ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ alleeReaction a s :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
/-- For `a ≤ 1`, `ODE.alleeReaction a` is strictly negative on `(1, ∞)`. -/
theorem alleeReaction_neg_of_one_lt {a s : ℝ} (ha₁ : a ≤ 1) (hs : 1 < s) : alleeReaction a s < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
/-- For `a ≤ 1`, `ODE.alleeReaction a` is nonpositive on `[1, ∞)`. -/
theorem alleeReaction_nonpos_of_one_le {a s : ℝ} (ha₁ : a ≤ 1) (hs : 1 ≤ s) :
    alleeReaction a s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    (by linarith)

/-- Unique continuous extension to `ℝ` of the piecewise-linear sawtooth McKean caricature
`f_CAR`. -/
noncomputable def sawtoothCaricature (s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then -s else if s < 3 / 4 then s - 1 / 2 else 1 - s

theorem sawtoothCaricature_def :
    sawtoothCaricature =
      fun s : ℝ ↦ if s ≤ 1 / 4 then -s else if s < 3 / 4 then s - 1 / 2 else 1 - s := rfl
@[simp, grind =]
theorem sawtoothCaricature_apply (s : ℝ) :
    sawtoothCaricature s = if s ≤ 1 / 4 then -s else if s < 3 / 4 then s - 1 / 2 else 1 - s := rfl

/-- Left branch of `ODE.sawtoothCaricature` for `s ≤ 1 / 4`. -/
theorem sawtoothCaricature_of_le_one_fourth {s : ℝ} (hs : s ≤ 1 / 4) :
    sawtoothCaricature s = -s := by rw [sawtoothCaricature_apply, ite_eq_left hs]
/-- Middle branch of `ODE.sawtoothCaricature` on `[1 / 4, 3 / 4]`. -/
theorem sawtoothCaricature_of_Icc_one_fourth_three_fourths {s : ℝ}
    (hs₁ : 1 / 4 ≤ s) (hs₂ : s ≤ 3 / 4) : sawtoothCaricature s = s - 1 / 2 := by
  rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- Right branch of `ODE.sawtoothCaricature` for `3 / 4 ≤ s`. -/
theorem sawtoothCaricature_of_three_fourths_le {s : ℝ} (hs : 3 / 4 ≤ s) :
    sawtoothCaricature s = 1 - s := by rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- Evaluation of `ODE.sawtoothCaricature` at `0`. -/
theorem sawtoothCaricature_zero : sawtoothCaricature 0 = 0 := by norm_num
/-- Evaluation of `ODE.sawtoothCaricature` at `1 / 4`. -/
theorem sawtoothCaricature_one_fourth : sawtoothCaricature (1 / 4) = -1 / 4 := by norm_num
/-- Evaluation of `ODE.sawtoothCaricature` at `1 / 2`. -/
theorem sawtoothCaricature_one_half : sawtoothCaricature (1 / 2) = 0 := by norm_num
/-- Evaluation of `ODE.sawtoothCaricature` at `3 / 4`. -/
theorem sawtoothCaricature_three_fourths : sawtoothCaricature (3 / 4) = 1 / 4 := by norm_num
/-- Evaluation of `ODE.sawtoothCaricature` at `1`. -/
theorem sawtoothCaricature_one : sawtoothCaricature 1 = 0 := by norm_num

/-- Continuity of `ODE.sawtoothCaricature` on `ℝ`. -/
theorem continuous_sawtoothCaricature : Continuous sawtoothCaricature := by
  have heq : sawtoothCaricature = fun s : ℝ ↦ min (1 - s) (max (-s) (s - 1 / 2)) := by
    ext s; rw [sawtoothCaricature_apply]
    split_ifs <;> [rw [max_eq_left (by linarith), min_eq_right (by linarith)];
      rw [max_eq_right (by linarith), min_eq_right (by linarith)];
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]]
  rw [heq]
  exact (continuous_const.sub continuous_id).min
    (continuous_id.neg.max (continuous_id.sub continuous_const))

/-- `ODE.sawtoothCaricature` is strictly positive on `(-∞, 0)`. -/
theorem sawtoothCaricature_pos_of_lt_zero {s : ℝ} (hs : s < 0) : 0 < sawtoothCaricature s := by
  rw [sawtoothCaricature_of_le_one_fourth (by linarith)]; linarith
/-- `ODE.sawtoothCaricature` is nonnegative on `(-∞, 0]`. -/
theorem sawtoothCaricature_nonneg_of_nonpos {s : ℝ} (hs : s ≤ 0) : 0 ≤ sawtoothCaricature s := by
  rw [sawtoothCaricature_of_le_one_fourth (by linarith)]; linarith
/-- `ODE.sawtoothCaricature` is strictly negative on `(0, 1 / 2)`. -/
theorem sawtoothCaricature_neg_of_Ioo_zero_one_half {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1 / 2) :
    sawtoothCaricature s < 0 := by rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- `ODE.sawtoothCaricature` is nonpositive on `[0, 1 / 2]`. -/
theorem sawtoothCaricature_nonpos_of_Icc_zero_one_half {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) :
    sawtoothCaricature s ≤ 0 := by rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- `ODE.sawtoothCaricature` is strictly positive on `(1 / 2, 1)`. -/
theorem sawtoothCaricature_pos_of_Ioo_one_half_one {s : ℝ} (hs₀ : 1 / 2 < s) (hs₁ : s < 1) :
    0 < sawtoothCaricature s := by rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- `ODE.sawtoothCaricature` is nonnegative on `[1 / 2, 1]`. -/
theorem sawtoothCaricature_nonneg_of_Icc_one_half_one {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ sawtoothCaricature s := by rw [sawtoothCaricature_apply]; split_ifs <;> linarith
/-- `ODE.sawtoothCaricature` is strictly negative on `(1, ∞)`. -/
theorem sawtoothCaricature_neg_of_one_lt {s : ℝ} (hs : 1 < s) : sawtoothCaricature s < 0 := by
  rw [sawtoothCaricature_of_three_fourths_le (by linarith)]; linarith
/-- `ODE.sawtoothCaricature` is nonpositive on `[1, ∞)`. -/
theorem sawtoothCaricature_nonpos_of_one_le {s : ℝ} (hs : 1 ≤ s) : sawtoothCaricature s ≤ 0 := by
  rw [sawtoothCaricature_of_three_fourths_le (by linarith)]; linarith

end ReactionNonlinearities

/-! ### 2. Two-Patch ODE Vector Fields -/

section VectorFields

/-- Heterogeneous two-patch bistable reaction-diffusion vector field with diffusion `D`, reaction
strengths `lam₁, lam₂`, and carrying capacities `k₁, k₂`. -/
noncomputable def twoPatchField (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - 1 / 2),
   D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - 1 / 2))

theorem twoPatchField_def (D lam₁ lam₂ k₁ k₂ : ℝ) :
    twoPatchField D lam₁ lam₂ k₁ k₂ = fun p : ℝ × ℝ ↦
      (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - 1 / 2),
       D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - 1 / 2)) := rfl
@[simp, grind =]
theorem twoPatchField_apply (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    twoPatchField D lam₁ lam₂ k₁ k₂ p =
      (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - 1 / 2),
       D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - 1 / 2)) := rfl
/-- The origin `(0, 0)` is an equilibrium of `ODE.twoPatchField`. -/
theorem twoPatchField_zero (D lam₁ lam₂ k₁ k₂ : ℝ) :
    twoPatchField D lam₁ lam₂ k₁ k₂ 0 = 0 := by simp

/-- Smoothness of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` of arbitrary order `n`. -/
theorem contDiff_twoPatchField {n : WithTop ℕ∞} (D lam₁ lam₂ k₁ k₂ : ℝ) :
    ContDiff ℝ n (twoPatchField D lam₁ lam₂ k₁ k₂) := by
  rw [twoPatchField_def]
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_const.mul (contDiff_snd.sub contDiff_fst)).add
      (((contDiff_const.mul contDiff_fst).mul
        (contDiff_const.sub (contDiff_fst.div_const k₁))).mul
        ((contDiff_fst.div_const k₁).sub contDiff_const))
  · exact (contDiff_const.mul (contDiff_fst.sub contDiff_snd)).add
      (((contDiff_const.mul contDiff_snd).mul
        (contDiff_const.sub (contDiff_snd.div_const k₂))).mul
        ((contDiff_snd.div_const k₂).sub contDiff_const))

private lemma hasDerivAt_patchReaction (lam : ℝ) {k : ℝ} (hk : k ≠ 0) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lam * t * (1 - t / k) * (t / k - 1 / 2))
      (lam * (-3 * (u / k) ^ 2 + 3 * (u / k) - 1 / 2)) u := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ lam * t) lam u := by simpa using (hasDerivAt_id u).const_mul lam
  have h₂ : HasDerivAt (fun t : ℝ ↦ 1 - t / k) (-(1 / k)) u := by
    simpa using ((hasDerivAt_id u).div_const k).const_sub 1
  have h₃ : HasDerivAt (fun t : ℝ ↦ t / k - 1 / 2) (1 / k) u := by
    simpa using ((hasDerivAt_id u).div_const k).sub_const (1 / 2)
  refine ((h₁.fun_mul h₂).fun_mul h₃).congr_deriv ?_; field_simp [hk]; ring

/-- Fréchet derivative of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` at `p : ℝ × ℝ` when `k₁ ≠ 0` and
`k₂ ≠ 0`, represented via `ODE.prodMatrixCLM`. -/
theorem hasFDerivAt_twoPatchField (D lam₁ lam₂ : ℝ) {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (p : ℝ × ℝ) :
    HasFDerivAt (twoPatchField D lam₁ lam₂ k₁ k₂)
      (prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then -D + lam₁ * (-3 * (p.1 / k₁) ^ 2 + 3 * (p.1 / k₁) - 1 / 2) else D)
        else
          (if j = 0 then D
           else -D + lam₂ * (-3 * (p.2 / k₂) ^ 2 + 3 * (p.2 / k₂) - 1 / 2)))) p := by
  rw [twoPatchField_def]
  have hd₁ : HasFDerivAt
      (fun q : ℝ × ℝ ↦ D * (q.2 - q.1) + lam₁ * q.1 * (1 - q.1 / k₁) * (q.1 / k₁ - 1 / 2))
      (D • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (lam₁ * (-3 * (p.1 / k₁) ^ 2 + 3 * (p.1 / k₁) - 1 / 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have hlin := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).fun_sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))).const_mul D
    have hnl := (hasDerivAt_patchReaction lam₁ hk₁ p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    convert hlin.fun_add hnl using 1; ext q; simp
  have hd₂ : HasFDerivAt
      (fun q : ℝ × ℝ ↦ D * (q.1 - q.2) + lam₂ * q.2 * (1 - q.2 / k₂) * (q.2 / k₂ - 1 / 2))
      (D • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (lam₂ * (-3 * (p.2 / k₂) ^ 2 + 3 * (p.2 / k₂) - 1 / 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hlin := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).fun_sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))).const_mul D
    have hnl := (hasDerivAt_patchReaction lam₂ hk₂ p.2).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    convert hlin.fun_add hnl using 1; ext q; simp
  convert hd₁.prodMk hd₂ using 1
  refine ContinuousLinearMap.ext fun q ↦ ?_
  simp only [prodMatrixCLM_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ext <;> ring

/-- Fréchet derivative of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` at `(0, 0)` when `k₁ ≠ 0` and
`k₂ ≠ 0`. -/
theorem hasFDerivAt_twoPatchField_zero (D lam₁ lam₂ : ℝ) {k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    HasFDerivAt (twoPatchField D lam₁ lam₂ k₁ k₂)
      (prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -D - lam₁ / 2 else D)
        else (if j = 0 then D else -D - lam₂ / 2))) 0 := by
  convert hasFDerivAt_twoPatchField D lam₁ lam₂ hk₁ hk₂ 0 using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_twoPatchField (D lam₁ lam₂ k₁ k₂ : ℝ) :
    LocallyLipschitzOn univ (twoPatchField D lam₁ lam₂ k₁ k₂) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_twoPatchField D lam₁ lam₂ k₁ k₂)

/-- Dimensionless balanced two-patch vector field with parameters `α, β, γ`. -/
noncomputable def balancedTwoPatchField (α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (γ * p.2 - p.1 + α * balancedCubic p.1, (1 / γ) * p.1 - p.2 + β * balancedCubic p.2)

theorem balancedTwoPatchField_def (α β γ : ℝ) :
    balancedTwoPatchField α β γ = fun p : ℝ × ℝ ↦
      (γ * p.2 - p.1 + α * balancedCubic p.1, (1 / γ) * p.1 - p.2 + β * balancedCubic p.2) := rfl
@[simp, grind =]
theorem balancedTwoPatchField_apply (α β γ : ℝ) (p : ℝ × ℝ) :
    balancedTwoPatchField α β γ p =
      (γ * p.2 - p.1 + α * balancedCubic p.1, (1 / γ) * p.1 - p.2 + β * balancedCubic p.2) := rfl
/-- The origin `(0, 0)` is an equilibrium of `ODE.balancedTwoPatchField`. -/
theorem balancedTwoPatchField_zero (α β γ : ℝ) : balancedTwoPatchField α β γ 0 = 0 := by simp

/-- Smoothness of `ODE.balancedTwoPatchField α β γ` of arbitrary order `n`. -/
theorem contDiff_balancedTwoPatchField {n : WithTop ℕ∞} (α β γ : ℝ) :
    ContDiff ℝ n (balancedTwoPatchField α β γ) :=
  ((contDiff_const.mul contDiff_snd).sub contDiff_fst |>.add
    (contDiff_const.mul (contDiff_balancedCubic.comp contDiff_fst))).prodMk
    (((contDiff_const.mul contDiff_fst).sub contDiff_snd).add
      (contDiff_const.mul (contDiff_balancedCubic.comp contDiff_snd)))

/-- `ODE.balancedTwoPatchField α β γ` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_balancedTwoPatchField (α β γ : ℝ) :
    LocallyLipschitzOn univ (balancedTwoPatchField α β γ) :=
  locallyLipschitzOn_univ_of_contDiff (contDiff_balancedTwoPatchField α β γ)

/-- Heterogeneous two-patch vector field with general viability threshold `a`. -/
noncomputable def generalAlleeField (a D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - a),
   D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - a))

theorem generalAlleeField_def (a D lam₁ lam₂ k₁ k₂ : ℝ) :
    generalAlleeField a D lam₁ lam₂ k₁ k₂ = fun p : ℝ × ℝ ↦
      (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - a),
       D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - a)) := rfl
@[simp, grind =]
theorem generalAlleeField_apply (a D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    generalAlleeField a D lam₁ lam₂ k₁ k₂ p =
      (D * (p.2 - p.1) + lam₁ * p.1 * (1 - p.1 / k₁) * (p.1 / k₁ - a),
       D * (p.1 - p.2) + lam₂ * p.2 * (1 - p.2 / k₂) * (p.2 / k₂ - a)) := rfl
/-- At `a = 1 / 2`, `ODE.generalAlleeField` reduces to `ODE.twoPatchField`. -/
theorem generalAlleeField_one_half (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    generalAlleeField (1 / 2) D lam₁ lam₂ k₁ k₂ p = twoPatchField D lam₁ lam₂ k₁ k₂ p := rfl
/-- The origin `(0, 0)` is an equilibrium of `ODE.generalAlleeField`. -/
theorem generalAlleeField_zero (a D lam₁ lam₂ k₁ k₂ : ℝ) :
    generalAlleeField a D lam₁ lam₂ k₁ k₂ 0 = 0 := by simp

/-- Dimensionless two-patch vector field with general Allee viability threshold `a`. -/
noncomputable def balancedAlleeField (a α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (γ * p.2 - p.1 + α * alleeReaction a p.1, (1 / γ) * p.1 - p.2 + β * alleeReaction a p.2)

theorem balancedAlleeField_def (a α β γ : ℝ) :
    balancedAlleeField a α β γ = fun p : ℝ × ℝ ↦
      (γ * p.2 - p.1 + α * alleeReaction a p.1, (1 / γ) * p.1 - p.2 + β * alleeReaction a p.2) :=
  rfl
@[simp, grind =]
theorem balancedAlleeField_apply (a α β γ : ℝ) (p : ℝ × ℝ) :
    balancedAlleeField a α β γ p =
      (γ * p.2 - p.1 + α * alleeReaction a p.1, (1 / γ) * p.1 - p.2 + β * alleeReaction a p.2) :=
  rfl
/-- At `a = 1 / 2`, `ODE.balancedAlleeField` reduces to `ODE.balancedTwoPatchField`. -/
theorem balancedAlleeField_one_half (α β γ : ℝ) (p : ℝ × ℝ) :
    balancedAlleeField (1 / 2) α β γ p = balancedTwoPatchField α β γ p := rfl
/-- The origin `(0, 0)` is an equilibrium of `ODE.balancedAlleeField`. -/
theorem balancedAlleeField_zero (a α β γ : ℝ) : balancedAlleeField a α β γ 0 = 0 := by simp

/-- Dimensionless two-patch vector field with the continuous sawtooth caricature reaction
`ODE.sawtoothCaricature`. -/
noncomputable def sawtoothTwoPatchField (α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (γ * p.2 - p.1 + α * sawtoothCaricature p.1,
   (1 / γ) * p.1 - p.2 + β * sawtoothCaricature p.2)

theorem sawtoothTwoPatchField_def (α β γ : ℝ) :
    sawtoothTwoPatchField α β γ = fun p : ℝ × ℝ ↦
      (γ * p.2 - p.1 + α * sawtoothCaricature p.1,
       (1 / γ) * p.1 - p.2 + β * sawtoothCaricature p.2) := rfl
@[simp, grind =]
theorem sawtoothTwoPatchField_apply (α β γ : ℝ) (p : ℝ × ℝ) :
    sawtoothTwoPatchField α β γ p =
      (γ * p.2 - p.1 + α * sawtoothCaricature p.1,
       (1 / γ) * p.1 - p.2 + β * sawtoothCaricature p.2) := rfl
/-- The origin `(0, 0)` is an equilibrium of `ODE.sawtoothTwoPatchField`. -/
theorem sawtoothTwoPatchField_zero (α β γ : ℝ) : sawtoothTwoPatchField α β γ 0 = 0 := by simp

/-- Continuity of `ODE.sawtoothTwoPatchField α β γ` on `ℝ × ℝ`. -/
theorem continuous_sawtoothTwoPatchField (α β γ : ℝ) :
    Continuous (sawtoothTwoPatchField α β γ) :=
  ((continuous_const.mul continuous_snd).sub continuous_fst |>.add
    (continuous_const.mul (continuous_sawtoothCaricature.comp continuous_fst))).prodMk
    (((continuous_const.mul continuous_fst).sub continuous_snd).add
      (continuous_const.mul (continuous_sawtoothCaricature.comp continuous_snd)))

end VectorFields

/-! ### 3. Dimensionless Reduction and Box Confinement -/

section ReductionAndBox

/-- Stationary points of `ODE.generalAlleeField` correspond to stationary points of
`ODE.balancedAlleeField` under `x = x₁ / k₁`, `y = x₂ / k₂`, `α = lam₁ / D`, `β = lam₂ / D`,
`γ = k₂ / k₁` when `D ≠ 0`, `k₁ ≠ 0`, `k₂ ≠ 0`. -/
theorem generalAlleeField_eq_zero_iff_balancedAlleeField
    {a D lam₁ lam₂ k₁ k₂ : ℝ} {p : ℝ × ℝ} (hD : D ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    generalAlleeField a D lam₁ lam₂ k₁ k₂ p = 0 ↔
      balancedAlleeField a (lam₁ / D) (lam₂ / D) (k₂ / k₁) (p.1 / k₁, p.2 / k₂) = 0 := by
  have h₁ : (generalAlleeField a D lam₁ lam₂ k₁ k₂ p).1 = D * k₁ *
      (balancedAlleeField a (lam₁ / D) (lam₂ / D) (k₂ / k₁) (p.1 / k₁, p.2 / k₂)).1 := by
    simp only [generalAlleeField_apply, balancedAlleeField_apply, alleeReaction_apply]
    field_simp [hD, hk₁, hk₂]
  have h₂ : (generalAlleeField a D lam₁ lam₂ k₁ k₂ p).2 = D * k₂ *
      (balancedAlleeField a (lam₁ / D) (lam₂ / D) (k₂ / k₁) (p.1 / k₁, p.2 / k₂)).2 := by
    simp only [generalAlleeField_apply, balancedAlleeField_apply, alleeReaction_apply]
    field_simp [hD, hk₁, hk₂]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h₁, h₂, mul_eq_zero]
  have hDk₁ : D * k₁ ≠ 0 := mul_ne_zero hD hk₁
  have hDk₂ : D * k₂ ≠ 0 := mul_ne_zero hD hk₂
  tauto

/-- Stationary points of `ODE.twoPatchField` correspond to stationary points of
`ODE.balancedTwoPatchField` when `D ≠ 0`, `k₁ ≠ 0`, `k₂ ≠ 0`. -/
theorem twoPatchField_eq_zero_iff_balancedTwoPatchField
    {D lam₁ lam₂ k₁ k₂ : ℝ} {p : ℝ × ℝ} (hD : D ≠ 0) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔
      balancedTwoPatchField (lam₁ / D) (lam₂ / D) (k₂ / k₁) (p.1 / k₁, p.2 / k₂) = 0 :=
  generalAlleeField_eq_zero_iff_balancedAlleeField (a := 1 / 2) hD hk₁ hk₂

/-- `p` is a stationary point of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` if and only if the constant
curve `fun _ ↦ p` is a global forward ODE solution on `Set.univ`. -/
theorem twoPatchField_eq_zero_iff_const_ode (D lam₁ lam₂ k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    twoPatchField D lam₁ lam₂ k₁ k₂ p = 0 ↔
      IsGlobalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p (fun _ ↦ p) := by
  constructor
  · intro hp; refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    rw [hp]; exact hasDerivWithinAt_const t (Ici 0) p
  · intro hsol
    have h₁ : HasDerivWithinAt (fun _ : ℝ ↦ p) (twoPatchField D lam₁ lam₂ k₁ k₂ p) (Ici 0) 0 :=
      hsol.hasDerivWithinAt le_rfl
    have h₂ : HasDerivWithinAt (fun _ : ℝ ↦ p) 0 (Ici 0) 0 := hasDerivWithinAt_const 0 (Ici 0) p
    have hu := uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici
    exact (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)

/-- Dimensionless trajectory correspondence: for `0 < D`, `0 < k₁`, `0 < k₂`, `x` is a global
forward ODE solution of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` starting at `p` if and only if
`τ ↦ ((x (τ / D)).1 / k₁, (x (τ / D)).2 / k₂)` is a global forward ODE solution of
`ODE.balancedTwoPatchField (lam₁ / D) (lam₂ / D) (k₂ / k₁)` starting at
`(p.1 / k₁, p.2 / k₂)`. -/
theorem isGlobalForwardODESol_twoPatchField_iff_balanced
    {D lam₁ lam₂ k₁ k₂ : ℝ} (hD : 0 < D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (p : ℝ × ℝ) (x : ℝ → ℝ × ℝ) :
    IsGlobalForwardODESol (twoPatchField D lam₁ lam₂ k₁ k₂) univ p x ↔
      IsGlobalForwardODESol (balancedTwoPatchField (lam₁ / D) (lam₂ / D) (k₂ / k₁)) univ
        (p.1 / k₁, p.2 / k₂) (fun τ ↦ ((x (τ / D)).1 / k₁, (x (τ / D)).2 / k₂)) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((1 / k₁) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / k₂) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Sinv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (k₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  constructor
  · intro hx
    refine ⟨by simp [hx.apply_zero], fun _ _ ↦ mem_univ _, fun τ hτ ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ s / D) (Ici 0) (Ici 0) := fun s hs ↦ div_nonneg hs hD.le
    have hx_comp : HasDerivWithinAt (fun s : ℝ ↦ x (s / D))
        ((1 / D) • twoPatchField D lam₁ lam₂ k₁ k₂ (x (τ / D))) (Ici 0) τ := by
      simpa only [Function.comp_def] using (hx.hasDerivWithinAt (hmaps hτ)).scomp τ
        (((hasDerivAt_id' τ).div_const D).hasDerivWithinAt) hmaps
    have hS_der := S.hasFDerivAt.comp_hasDerivWithinAt τ hx_comp
    rw [show (⇑S ∘ fun s : ℝ ↦ x (s / D)) = fun τ ↦ ((x (τ / D)).1 / k₁, (x (τ / D)).2 / k₂) from
      funext fun _ ↦ by simp [S, div_eq_inv_mul]] at hS_der
    refine hS_der.congr_deriv ?_
    ext <;> simp [S, twoPatchField_apply, balancedTwoPatchField_apply, balancedCubic_apply,
        smul_eq_mul] <;> field_simp [hD.ne', hk₁.ne', hk₂.ne']
  · intro hy
    have hy0 : ((x 0).1 / k₁, (x 0).2 / k₂) = (p.1 / k₁, p.2 / k₂) := by simpa using hy.apply_zero
    have hx0 : x 0 = p := by
      rw [Prod.ext_iff] at hy0 ⊢
      exact ⟨(div_left_inj₀ hk₁.ne').mp hy0.1, (div_left_inj₀ hk₂.ne').mp hy0.2⟩
    refine ⟨hx0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ D * s) (Ici 0) (Ici 0) := fun s hs ↦ mul_nonneg hD.le hs
    have hy_comp : HasDerivWithinAt
        (fun s : ℝ ↦ ((x (D * s / D)).1 / k₁, (x (D * s / D)).2 / k₂))
        (D • balancedTwoPatchField (lam₁ / D) (lam₂ / D) (k₂ / k₁)
          ((x (D * t / D)).1 / k₁, (x (D * t / D)).2 / k₂)) (Ici 0) t := by
      simpa only [Function.comp_def] using (hy.hasDerivWithinAt (hmaps ht)).scomp t
        (by simpa using ((hasDerivAt_id' t).const_mul D).hasDerivWithinAt) hmaps
    have hSinv_der := Sinv.hasFDerivAt.comp_hasDerivWithinAt t hy_comp
    rw [show (⇑Sinv ∘ fun s : ℝ ↦ ((x (D * s / D)).1 / k₁, (x (D * s / D)).2 / k₂)) = x from by
      ext s <;> simp [Sinv, mul_div_cancel_left₀ s hD.ne', mul_div_cancel₀ _ hk₁.ne',
        mul_div_cancel₀ _ hk₂.ne']] at hSinv_der
    refine hSinv_der.congr_deriv ?_
    rw [mul_div_cancel_left₀ t hD.ne']
    ext <;> simp [Sinv, balancedTwoPatchField_apply, balancedCubic_apply, twoPatchField_apply,
        smul_eq_mul] <;> field_simp [hD.ne', hk₁.ne', hk₂.ne']

private lemma twoPatch_stationary_nonneg_of {D lam₁ lam₂ k₁ k₂ x y : ℝ}
    (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : D * (y - x) + lam₁ * k₁ * balancedCubic (x / k₁) = 0)
    (h₂ : D * (x - y) + lam₂ * k₂ * balancedCubic (y / k₂) = 0) : 0 ≤ x := by
  by_contra hx; push Not at hx
  rcases le_or_gt x y with hle | hlt
  · have := add_pos_of_nonneg_of_pos (mul_nonneg hD.le (sub_nonneg.mpr hle))
      (mul_pos (mul_pos hlam₁ hk₁) (balancedCubic_pos_of_lt_zero (div_neg_of_neg_of_pos hx hk₁)))
    linarith
  · have := add_pos (mul_pos hD (sub_pos.mpr hlt)) (mul_pos (mul_pos hlam₂ hk₂)
      (balancedCubic_pos_of_lt_zero (div_neg_of_neg_of_pos (hlt.trans hx) hk₂)))
    linarith

private lemma twoPatch_stationary_le_max_of {D lam₁ lam₂ k₁ k₂ x y : ℝ}
    (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : D * (y - x) + lam₁ * k₁ * balancedCubic (x / k₁) = 0)
    (h₂ : D * (x - y) + lam₂ * k₂ * balancedCubic (y / k₂) = 0) : x ≤ max k₁ k₂ := by
  by_contra hx; push Not at hx
  rcases le_or_gt y x with hle | hlt
  · have := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hD.le (sub_nonpos.mpr hle))
      (mul_neg_of_pos_of_neg (mul_pos hlam₁ hk₁)
        (balancedCubic_neg_of_one_lt ((one_lt_div hk₁).mpr ((le_max_left k₁ k₂).trans_lt hx))))
    linarith
  · have := add_neg (mul_neg_of_pos_of_neg hD (sub_neg.mpr hlt)) (mul_neg_of_pos_of_neg
      (mul_pos hlam₂ hk₂) (balancedCubic_neg_of_one_lt
        ((one_lt_div hk₂).mpr (((le_max_right k₁ k₂).trans_lt hx).trans hlt))))
    linarith

/-- Box confinement for equilibria: for `D, lam₁, lam₂, k₁, k₂ > 0`, every stationary point
`p = (p.1, p.2)` of `ODE.twoPatchField D lam₁ lam₂ k₁ k₂` lies in
`[0, max k₁ k₂] × [0, max k₁ k₂]`. -/
theorem twoPatchField_stationary_mem_box
    {D lam₁ lam₂ k₁ k₂ : ℝ} (hD : 0 < D) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {p : ℝ × ℝ} (hp : twoPatchField D lam₁ lam₂ k₁ k₂ p = 0) :
    0 ≤ p.1 ∧ p.1 ≤ max k₁ k₂ ∧ 0 ≤ p.2 ∧ p.2 ≤ max k₁ k₂ := by
  have h₁ : D * (p.2 - p.1) + lam₁ * k₁ * balancedCubic (p.1 / k₁) = 0 := by
    have hp₁ := congrArg Prod.fst hp; simp only [twoPatchField_apply, Prod.fst_zero] at hp₁
    rw [← hp₁, balancedCubic_apply]; field_simp [hk₁.ne']
  have h₂ : D * (p.1 - p.2) + lam₂ * k₂ * balancedCubic (p.2 / k₂) = 0 := by
    have hp₂ := congrArg Prod.snd hp; simp only [twoPatchField_apply, Prod.snd_zero] at hp₂
    rw [← hp₂, balancedCubic_apply]; field_simp [hk₂.ne']
  exact ⟨twoPatch_stationary_nonneg_of hD hlam₁ hlam₂ hk₁ hk₂ h₁ h₂,
    twoPatch_stationary_le_max_of hD hlam₁ hlam₂ hk₁ hk₂ h₁ h₂,
    twoPatch_stationary_nonneg_of hD hlam₂ hlam₁ hk₂ hk₁ h₂ h₁,
    (max_comm k₁ k₂) ▸ twoPatch_stationary_le_max_of hD hlam₂ hlam₁ hk₂ hk₁ h₂ h₁⟩

end ReductionAndBox

/-! ### 4. Nullclines and Multiplicity for `γ ∈ [1 / 2, 1)` -/

section NullclinesAndMultiplicity

/-- The `x`-nullcline function `ν_x(x) = (x - α * balancedCubic x) / γ` of
`ODE.balancedTwoPatchField`. -/
noncomputable def nuX (α γ x : ℝ) : ℝ := (x - α * balancedCubic x) / γ

theorem nuX_def (α γ : ℝ) : nuX α γ = fun x : ℝ ↦ (x - α * balancedCubic x) / γ := rfl
@[simp, grind =]
theorem nuX_apply (α γ x : ℝ) : nuX α γ x = (x - α * balancedCubic x) / γ := rfl

/-- The `y`-nullcline function `ν_y(y) = γ * (y - β * balancedCubic y)` of
`ODE.balancedTwoPatchField`. -/
noncomputable def nuY (β γ y : ℝ) : ℝ := γ * (y - β * balancedCubic y)

theorem nuY_def (β γ : ℝ) : nuY β γ = fun y : ℝ ↦ γ * (y - β * balancedCubic y) := rfl
@[simp, grind =]
theorem nuY_apply (β γ y : ℝ) : nuY β γ y = γ * (y - β * balancedCubic y) := rfl

/-- When `γ ≠ 0`, `p` is a stationary point of `ODE.balancedTwoPatchField α β γ` if and only if
it lies on the intersection of the nullclines `p.2 = ODE.nuX α γ p.1` and
`p.1 = ODE.nuY β γ p.2`. -/
theorem balancedTwoPatchField_eq_zero_iff_nullclines {α β γ : ℝ} (hγ : γ ≠ 0) (p : ℝ × ℝ) :
    balancedTwoPatchField α β γ p = 0 ↔ p.2 = nuX α γ p.1 ∧ p.1 = nuY β γ p.2 := by
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, balancedTwoPatchField_apply,
    nuX_apply, nuY_apply]
  constructor
  · rintro ⟨h₁, h₂⟩; refine ⟨(eq_div_iff hγ).mpr (by linarith), ?_⟩
    have h₂' : (1 / γ) * p.1 = p.2 - β * balancedCubic p.2 := by linarith
    calc p.1 = γ * ((1 / γ) * p.1) := by field_simp [hγ]
      _ = γ * (p.2 - β * balancedCubic p.2) := by rw [h₂']
  · rintro ⟨h₁, h₂⟩
    have h₁' : p.2 * γ = p.1 - α * balancedCubic p.1 := (eq_div_iff hγ).mp h₁
    refine ⟨by linarith, ?_⟩
    rw [h₂]; field_simp [hγ]; ring

private lemma continuous_nuX (α γ : ℝ) : Continuous (nuX α γ) :=
  (continuous_id.sub
    (continuous_const.mul (contDiff_balancedCubic (n := 1)).continuous)).div_const γ
private lemma continuous_nuY (β γ : ℝ) : Continuous (nuY β γ) :=
  continuous_const.mul
    (continuous_id.sub (continuous_const.mul (contDiff_balancedCubic (n := 1)).continuous))
private lemma hasDerivAt_nuX (α γ x : ℝ) :
    HasDerivAt (nuX α γ) ((1 - α * (-3 * x ^ 2 + 3 * x - 1 / 2)) / γ) x :=
  ((hasDerivAt_id x).sub ((hasDerivAt_balancedCubic x).const_mul α)).div_const γ
private lemma hasDerivAt_nuY (β γ y : ℝ) :
    HasDerivAt (nuY β γ) (γ * (1 - β * (-3 * y ^ 2 + 3 * y - 1 / 2))) y :=
  ((hasDerivAt_id y).sub ((hasDerivAt_balancedCubic y).const_mul β)).const_mul γ

/-- For any `α, β : ℝ` and `γ = 1 / 2`, `ODE.balancedTwoPatchField α β (1 / 2)` has at least two
distinct nonnegative stationary solutions (witnessed by `(0, 0)` and `(1 / 2, 1)`). -/
theorem exists_two_nonneg_stationary_balanced_of_gamma_eq_one_half (α β : ℝ) :
    ∃ p₁ p₂ : ℝ × ℝ, p₁ ≠ p₂ ∧
      0 ≤ p₁.1 ∧ 0 ≤ p₁.2 ∧ 0 ≤ p₂.1 ∧ 0 ≤ p₂.2 ∧
      balancedTwoPatchField α β (1 / 2) p₁ = 0 ∧
      balancedTwoPatchField α β (1 / 2) p₂ = 0 := by
  refine ⟨(0, 0), (1 / 2, 1), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    balancedTwoPatchField_zero α β (1 / 2), ?_⟩
  ext <;> simp

/-- For `α, β > 0` and `γ ∈ (1 / 2, 1)`, `ODE.balancedTwoPatchField α β γ` has two strictly
positive stationary solutions `(x₂, y₂)` and `(x₃, y₃)` with `x₂ ∈ (0, 1 / 2)` and
`x₃ ∈ (γ, 1)`. -/
theorem exists_stationary_balanced_Ioo_of_gamma_mem_Ioo
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_gt : 1 / 2 < γ) (hγ_lt : γ < 1) :
    ∃ p₂ p₃ : ℝ × ℝ, p₂.1 ∈ Ioo 0 (1 / 2) ∧ 0 < p₂.2 ∧ p₃.1 ∈ Ioo γ 1 ∧ 0 < p₃.2 ∧
      balancedTwoPatchField α β γ p₂ = 0 ∧ balancedTwoPatchField α β γ p₃ = 0 := by
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  let g : ℝ → ℝ := fun x ↦ nuY β γ (nuX α γ x) - x
  have hg_cont : Continuous g := ((continuous_nuY β γ).comp (continuous_nuX α γ)).sub continuous_id
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_deriv0 : HasDerivAt g ((α + β) / 2 + α * β / 4) 0 := by
    have hx0 : HasDerivAt (nuX α γ) ((1 + α / 2) / γ) 0 := by
      convert hasDerivAt_nuX α γ 0 using 1; ring
    have hy0 : HasDerivAt (nuY β γ) (γ * (1 + β / 2)) (nuX α γ 0) := by
      rw [show nuX α γ 0 = 0 by simp]; convert hasDerivAt_nuY β γ 0 using 1; ring
    refine ((hy0.comp 0 hx0).sub (hasDerivAt_id 0)).congr_deriv ?_; field_simp [hγ_ne]; ring
  have hd_pos : 0 < (α + β) / 2 + α * β / 4 := by positivity
  have hev_slope : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε⁻¹ * (g (0 + ε) - g 0) :=
    hg_deriv0.tendsto_slope_zero_right (isOpen_Ioi.mem_nhds hd_pos)
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨ε, hε_slope, hε_Ioo⟩ := (hev_slope.and hev_Ioo).exists
  have hε_pos : 0 < g ε := by
    rw [zero_add, hg_zero, sub_zero] at hε_slope
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hε_Ioo.1)).mp hε_slope
  have hhalf_mem : 1 / (2 * γ) ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_one (by positivity)]; linarith⟩
  have hg_half : g (1 / 2) < 0 := by
    have hnu_half : nuX α γ (1 / 2) = 1 / (2 * γ) := by simp [nuX_apply]; ring
    have hg_eq : g (1 / 2) = -β * γ * balancedCubic (1 / (2 * γ)) := by
      change nuY β γ (nuX α γ (1 / 2)) - 1 / 2 = _
      rw [hnu_half, nuY_apply]; field_simp [hγ_ne]; ring
    rw [hg_eq]
    have hbc_pos := balancedCubic_pos_of_Ioo_one_half_one hhalf_mem.1 hhalf_mem.2
    nlinarith [mul_pos hβ hγ_pos]
  obtain ⟨x₂, hx₂_Icc, hx₂_zero⟩ := intermediate_value_Icc' hε_Ioo.2.le hg_cont.continuousOn
    (⟨hg_half.le, hε_pos.le⟩ : (0 : ℝ) ∈ Icc (g (1 / 2)) (g ε))
  have hx₂_pos : 0 < x₂ := hε_Ioo.1.trans_le hx₂_Icc.1
  have hx₂_lt_half : x₂ < 1 / 2 :=
    hx₂_Icc.2.lt_of_ne (fun h ↦ by rw [h] at hx₂_zero; linarith)
  let y₂ : ℝ := nuX α γ x₂
  have hy₂_pos : 0 < y₂ := by
    have hbc_neg := balancedCubic_neg_of_Ioo_zero_one_half hx₂_pos hx₂_lt_half
    exact div_pos (by nlinarith) hγ_pos
  have hp₂_stat : balancedTwoPatchField α β γ (x₂, y₂) = 0 :=
    (balancedTwoPatchField_eq_zero_iff_nullclines hγ_ne (x₂, y₂)).mpr
      ⟨rfl, by dsimp [y₂, g] at hx₂_zero ⊢; linarith⟩
  have hnu_gamma : nuX α γ γ < 1 := by
    have hbc_pos := balancedCubic_pos_of_Ioo_one_half_one hγ_gt hγ_lt
    rw [nuX_apply, div_lt_one hγ_pos]; nlinarith
  have hnu_one : 1 < nuX α γ 1 := by
    rw [nuX_apply, balancedCubic_one, mul_zero, sub_zero, one_lt_div hγ_pos]; exact hγ_lt
  obtain ⟨x₁, hx₁_Icc, hx₁_eq⟩ := intermediate_value_Icc hγ_lt.le (continuous_nuX α γ).continuousOn
    (⟨hnu_gamma.le, hnu_one.le⟩ : (1 : ℝ) ∈ Icc (nuX α γ γ) (nuX α γ 1))
  have hx₁_gt : γ < x₁ := hx₁_Icc.1.lt_of_ne' (fun h ↦ by rw [h] at hx₁_eq; linarith)
  have hg_x₁ : g x₁ < 0 := by
    change nuY β γ (nuX α γ x₁) - x₁ < 0; rw [hx₁_eq, nuY_apply, balancedCubic_one]; linarith
  have hg_one : 0 < g 1 := by
    have hnu_one_eq : nuX α γ 1 = 1 / γ := by simp [nuX_apply]
    have hg_eq : g 1 = -β * γ * balancedCubic (1 / γ) := by
      change nuY β γ (nuX α γ 1) - 1 = _; rw [hnu_one_eq, nuY_apply]; field_simp [hγ_ne]; ring
    rw [hg_eq]
    have hbc_neg := balancedCubic_neg_of_one_lt ((one_lt_div hγ_pos).mpr hγ_lt)
    nlinarith [mul_pos hβ hγ_pos]
  obtain ⟨x₃, hx₃_Icc, hx₃_zero⟩ := intermediate_value_Icc hx₁_Icc.2 hg_cont.continuousOn
    (⟨hg_x₁.le, hg_one.le⟩ : (0 : ℝ) ∈ Icc (g x₁) (g 1))
  have hx₃_gt : γ < x₃ := hx₁_gt.trans_le hx₃_Icc.1
  have hx₃_lt : x₃ < 1 := hx₃_Icc.2.lt_of_ne (fun h ↦ by rw [h] at hx₃_zero; linarith)
  let y₃ : ℝ := nuX α γ x₃
  have hnuY_y₃ : nuY β γ y₃ = x₃ := by dsimp [y₃, g] at hx₃_zero ⊢; linarith
  have hy₃_pos : 0 < y₃ := by
    by_contra hy_le; push Not at hy_le
    have hbc_nonneg := balancedCubic_nonneg_of_nonpos hy_le
    have hx₃_le : x₃ ≤ 0 := by
      rw [← hnuY_y₃, nuY_apply]; exact mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (by nlinarith)
    linarith
  exact ⟨(x₂, y₂), (x₃, y₃), ⟨hx₂_pos, hx₂_lt_half⟩, hy₂_pos, ⟨hx₃_gt, hx₃_lt⟩, hy₃_pos,
    hp₂_stat, (balancedTwoPatchField_eq_zero_iff_nullclines hγ_ne (x₃, y₃)).mpr ⟨rfl, hnuY_y₃.symm⟩⟩

/-- For `α, β > 0` and `γ ∈ (1 / 2, 1)`, `ODE.balancedTwoPatchField α β γ` has at least three
pairwise distinct nonnegative stationary solutions: `(0, 0)`, a solution with `x₂ ∈ (0, 1 / 2)`,
and a solution with `x₃ ∈ (γ, 1)`. -/
theorem exists_three_nonneg_stationary_balanced_of_gamma_mem_Ioo
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_gt : 1 / 2 < γ) (hγ_lt : γ < 1) :
    ∃ p₁ p₂ p₃ : ℝ × ℝ,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      0 ≤ p₁.1 ∧ 0 ≤ p₁.2 ∧ 0 ≤ p₂.1 ∧ 0 ≤ p₂.2 ∧ 0 ≤ p₃.1 ∧ 0 ≤ p₃.2 ∧
      balancedTwoPatchField α β γ p₁ = 0 ∧
      balancedTwoPatchField α β γ p₂ = 0 ∧
      balancedTwoPatchField α β γ p₃ = 0 := by
  obtain ⟨p₂, p₃, hp₂x, hp₂y, hp₃x, hp₃y, hp₂, hp₃⟩ :=
    exists_stationary_balanced_Ioo_of_gamma_mem_Ioo hα hβ hγ_gt hγ_lt
  refine ⟨(0, 0), p₂, p₃, ?_, ?_, ?_, le_rfl, le_rfl, hp₂x.1.le, hp₂y.le,
    (by linarith [hp₃x.1] : 0 ≤ p₃.1), hp₃y.le, balancedTwoPatchField_zero α β γ, hp₂, hp₃⟩
  · intro h; have := congrArg Prod.fst h; linarith [hp₂x.1]
  · intro h; have := congrArg Prod.fst h; linarith [hp₃x.1]
  · intro h; have := congrArg Prod.fst h; linarith [hp₂x.2, hp₃x.1]

end NullclinesAndMultiplicity

end Papers.arxiv_2412_17461
