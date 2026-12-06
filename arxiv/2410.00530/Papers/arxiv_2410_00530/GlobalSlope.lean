module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import TauCeti.Analysis.GradientFlow.Slope

/-!
# Global Slope Operator, Regularity, and Lower Semicontinuity

This module formalizes the global slope operator on metric spaces, its comparison with the local
descending slope, Lipschitz and lower-semicontinuity regularity consequences, the cubic
counterexample to the converses, and lower semicontinuity of the global slope of a lower
semicontinuous function, following Section 2 of Lê and Tapia-García (`arXiv:2410.00530v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».globalSlope`, `Papers.«arxiv-2410.00530».globalSlopeENN`: the global
  slope of `X → EReal` and `X → ℝ≥0∞` functions on a metric space.
- `Papers.«arxiv-2410.00530».descendingSlope_le_globalSlope`: the local descending slope is bounded
  above by the global slope.
- `Papers.«arxiv-2410.00530».lowerSemicontinuousAt_of_globalSlope_ne_top`,
  `Papers.«arxiv-2410.00530».lowerSemicontinuous_of_forall_globalSlope_ne_top`,
  `Papers.«arxiv-2410.00530».locallyLipschitz_of_locallyBounded_globalSlope`,
  `Papers.«arxiv-2410.00530».lipschitzWith_of_globalSlope_le`,
  `Papers.«arxiv-2410.00530».globalSlope_cube_eq_top`: regularity from finite or locally bounded
  global slope and the cubic counterexample.
- `Papers.«arxiv-2410.00530».lowerSemicontinuous_globalSlope`,
  `Papers.«arxiv-2410.00530».lowerSemicontinuous_globalSlopeENN`,
  `Papers.«arxiv-2410.00530».lowerSemicontinuous_globalSlope_coe`: lower semicontinuity of the
  global slope.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 2 (`\label{sec: preliminaries}`): Proposition `\label{prop: 21}` (and cubic remark on
  line 351), Proposition `\label{prop: 22}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section Basic

variable {X : Type*} [MetricSpace X]

/-! ### Global slope definitions and basic API -/

/-- The global slope of an extended-real function `u : X → EReal` at `x : X`:
`⨆ y ≠ x, (u x - u y)⁺ / d(x, y)` when `u x ≠ ⊤`, and `⊤` when `u x = ⊤`. -/
noncomputable def globalSlope (u : X → EReal) (x : X) : ℝ≥0∞ :=
  if u x = ⊤ then ⊤ else ⨆ (y : X) (_ : y ≠ x), (u x - u y).toENNReal / edist x y

/-- The global slope of an extended nonnegative real function `u : X → ℝ≥0∞` at `x : X`. -/
noncomputable def globalSlopeENN (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  globalSlope (fun y ↦ (u y : EReal)) x

/-- Unfolding equation for `globalSlope`. -/
theorem globalSlope_def (u : X → EReal) (x : X) :
    globalSlope u x =
      if u x = ⊤ then ⊤ else ⨆ (y : X) (_ : y ≠ x), (u x - u y).toENNReal / edist x y := by rfl

/-- Unfolding equation for `globalSlopeENN`. -/
theorem globalSlopeENN_def (u : X → ℝ≥0∞) (x : X) :
    globalSlopeENN u x = globalSlope (fun y ↦ (u y : EReal)) x := by rfl

theorem globalSlope_of_eq_top {u : X → EReal} {x : X} (hx : u x = ⊤) :
    globalSlope u x = ⊤ := by simp [globalSlope_def, hx]

theorem globalSlope_of_ne_top {u : X → EReal} {x : X} (hx : u x ≠ ⊤) :
    globalSlope u x = ⨆ (y : X) (_ : y ≠ x), (u x - u y).toENNReal / edist x y := by
  simp [globalSlope_def, hx]

theorem ne_top_of_globalSlope_ne_top {u : X → EReal} {x : X} (h : globalSlope u x ≠ ⊤) :
    u x ≠ ⊤ := fun hx ↦ h (globalSlope_of_eq_top hx)

private lemma coe_sub_coe_toENNReal {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    ((a : EReal) - (b : EReal)).toENNReal = a - b := by
  by_cases hb : b = ⊤
  · subst hb; simp [sub_eq_add_neg]
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub,
      EReal.real_coe_toENNReal, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

private lemma toENNReal_sub_self {a : EReal} (ha : a ≠ ⊤) : (a - a).toENNReal = 0 := by
  induction a using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe r => simp
  | top => exact (ha rfl).elim

@[simp]
theorem globalSlopeENN_of_eq_top {u : X → ℝ≥0∞} {x : X} (hx : u x = ⊤) :
    globalSlopeENN u x = ⊤ := by
  rw [globalSlopeENN_def, globalSlope_of_eq_top]; simp [hx]

theorem globalSlopeENN_of_ne_top {u : X → ℝ≥0∞} {x : X} (hx : u x ≠ ⊤) :
    globalSlopeENN u x = ⨆ (y : X) (_ : y ≠ x), (u x - u y) / edist x y := by
  rw [globalSlopeENN_def,
    globalSlope_of_ne_top (u := fun y ↦ (u y : EReal)) (mt EReal.coe_ennreal_eq_top_iff.1 hx)]
  simp only [coe_sub_coe_toENNReal hx]

theorem ne_top_of_globalSlopeENN_ne_top {u : X → ℝ≥0∞} {x : X} (h : globalSlopeENN u x ≠ ⊤) :
    u x ≠ ⊤ := fun hx ↦ h (globalSlopeENN_of_eq_top hx)

theorem globalSlope_coe (u : X → ℝ) (x : X) :
    globalSlope (fun y ↦ (u y : EReal)) x =
      ⨆ (y : X) (_ : y ≠ x), ENNReal.ofReal (u x - u y) / edist x y := by
  rw [globalSlope_of_ne_top (u := fun y ↦ (u y : EReal)) (EReal.coe_ne_top _)]
  simp only [← EReal.coe_sub, EReal.real_coe_toENNReal]

theorem globalSlope_le_iff {u : X → EReal} {x : X} {c : ℝ≥0∞} (hx : u x ≠ ⊤) :
    globalSlope u x ≤ c ↔ ∀ y, (u x - u y).toENNReal ≤ c * edist x y := by
  rw [globalSlope_of_ne_top hx]
  simp only [iSup_le_iff]
  refine ⟨fun h y ↦ ?_, fun h y hyx ↦ ENNReal.div_le_of_le_mul (h y)⟩
  by_cases hyx : y = x
  · subst hyx; simp [toENNReal_sub_self hx]
  · exact (ENNReal.div_le_iff_le_mul (Or.inl (edist_pos.2 (Ne.symm hyx)).ne')
      (Or.inl (edist_ne_top x y))).1 (h y hyx)

theorem globalSlopeENN_le_iff {u : X → ℝ≥0∞} {x : X} {c : ℝ≥0∞} (hx : u x ≠ ⊤) :
    globalSlopeENN u x ≤ c ↔ ∀ y, u x - u y ≤ c * edist x y := by
  rw [globalSlopeENN_def,
    globalSlope_le_iff (u := fun y ↦ (u y : EReal)) (mt EReal.coe_ennreal_eq_top_iff.1 hx)]
  simp only [coe_sub_coe_toENNReal hx]

theorem globalSlopeENN_le_iff_le_add {u : X → ℝ≥0∞} {x : X} {c : ℝ≥0∞} (hx : u x ≠ ⊤) :
    globalSlopeENN u x ≤ c ↔ ∀ y, u x ≤ u y + c * edist x y := by
  rw [globalSlopeENN_le_iff hx]; simp only [tsub_le_iff_left]

theorem globalSlope_coe_le_iff {u : X → ℝ} {x : X} {c : ℝ} (hc : 0 ≤ c) :
    globalSlope (fun y ↦ (u y : EReal)) x ≤ ENNReal.ofReal c ↔
      ∀ y, u x - u y ≤ c * dist x y := by
  rw [globalSlope_le_iff (u := fun y ↦ (u y : EReal)) (EReal.coe_ne_top _)]
  refine forall_congr' fun y ↦ ?_
  rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
    ← ENNReal.ofReal_mul hc, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc dist_nonneg)]

theorem div_edist_le_globalSlope (u : X → EReal) {x y : X} (hyx : y ≠ x) :
    (u x - u y).toENNReal / edist x y ≤ globalSlope u x := by
  by_cases hx : u x = ⊤
  · rw [globalSlope_of_eq_top hx]; exact le_top
  · rw [globalSlope_of_ne_top hx]; exact le_iSup₂_of_le y hyx le_rfl

theorem div_edist_le_globalSlopeENN (u : X → ℝ≥0∞) {x y : X} (hyx : y ≠ x) :
    (u x - u y) / edist x y ≤ globalSlopeENN u x := by
  by_cases hx : u x = ⊤
  · rw [globalSlopeENN_of_eq_top hx]; exact le_top
  · rw [globalSlopeENN_of_ne_top hx]; exact le_iSup₂_of_le y hyx le_rfl

theorem toENNReal_sub_le_globalSlope_mul_edist (u : X → EReal) (x y : X) :
    (u x - u y).toENNReal ≤ globalSlope u x * edist x y := by
  by_cases hx : u x = ⊤
  · by_cases hyx : y = x
    · subst hyx
      have htop : (⊤ : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
      simp [hx, htop]
    · rw [globalSlope_of_eq_top hx, ENNReal.top_mul (edist_pos.2 (Ne.symm hyx)).ne']; exact le_top
  · exact (globalSlope_le_iff hx).1 le_rfl y

theorem sub_le_globalSlopeENN_mul_edist (u : X → ℝ≥0∞) (x y : X) :
    u x - u y ≤ globalSlopeENN u x * edist x y := by
  by_cases hx : u x = ⊤
  · by_cases hyx : y = x
    · subst hyx; simp
    · rw [globalSlopeENN_of_eq_top hx, ENNReal.top_mul (edist_pos.2 (Ne.symm hyx)).ne']
      exact le_top
  · exact (globalSlopeENN_le_iff hx).1 le_rfl y

theorem le_add_globalSlopeENN_mul_edist (u : X → ℝ≥0∞) (x y : X) :
    u x ≤ u y + globalSlopeENN u x * edist x y :=
  tsub_le_iff_left.1 (sub_le_globalSlopeENN_mul_edist u x y)

theorem globalSlope_const {c : EReal} (hc : c ≠ ⊤) (x : X) : globalSlope (fun _ ↦ c) x = 0 := by
  rw [← nonpos_iff_eq_zero, globalSlope_le_iff hc]; intro y; simp [toENNReal_sub_self hc]

@[simp]
theorem globalSlope_const_coe (c : ℝ) (x : X) : globalSlope (fun _ ↦ (c : EReal)) x = 0 :=
  globalSlope_const (EReal.coe_ne_top c) x

theorem globalSlopeENN_const {c : ℝ≥0∞} (hc : c ≠ ⊤) (x : X) :
    globalSlopeENN (fun _ ↦ c) x = 0 :=
  globalSlope_const (mt EReal.coe_ennreal_eq_top_iff.1 hc) x

@[simp]
theorem globalSlopeENN_zero (x : X) : globalSlopeENN (0 : X → ℝ≥0∞) x = 0 :=
  globalSlopeENN_const ENNReal.zero_ne_top x

@[simp]
theorem globalSlopeENN_const_zero (x : X) : globalSlopeENN (fun _ : X ↦ (0 : ℝ≥0∞)) x = 0 :=
  globalSlopeENN_const ENNReal.zero_ne_top x

private lemma ereal_add_coe_sub_add_coe (a b : EReal) (c : ℝ) :
    (a + (c : EReal)) - (b + (c : EReal)) = a - b := by
  induction a using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe r =>
    induction b using EReal.rec with
    | bot =>
      rw [EReal.bot_add, sub_eq_add_neg, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe s => norm_cast; ring
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c), sub_eq_add_neg, sub_eq_add_neg,
        EReal.neg_top, EReal.add_bot, EReal.add_bot]
  | top =>
    induction b using EReal.rec with
    | bot => simp [sub_eq_add_neg]
    | coe r =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c), ← EReal.coe_add, sub_eq_add_neg,
        sub_eq_add_neg, EReal.top_add_of_ne_bot (by simp), EReal.top_add_of_ne_bot (by simp)]
    | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]

theorem globalSlope_add_const (u : X → EReal) (c : ℝ) (x : X) :
    globalSlope (fun y ↦ u y + (c : EReal)) x = globalSlope u x := by
  by_cases hx : u x = ⊤
  · have hx' : u x + (c : EReal) = ⊤ := hx ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)
    rw [globalSlope_of_eq_top (u := fun y ↦ u y + (c : EReal)) hx', globalSlope_of_eq_top hx]
  · have hx' : u x + (c : EReal) ≠ ⊤ := fun h ↦ hx (by
      induction hux : u x using EReal.rec with
      | bot => rw [hux, EReal.bot_add] at h; exact absurd h bot_ne_top
      | coe r => rw [hux, ← EReal.coe_add] at h; exact absurd h (EReal.coe_ne_top _)
      | top => rfl)
    rw [globalSlope_of_ne_top (u := fun y ↦ u y + (c : EReal)) hx', globalSlope_of_ne_top hx]
    simp only [ereal_add_coe_sub_add_coe]

theorem globalSlopeENN_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (u : X → ℝ≥0∞) (x : X) :
    globalSlopeENN (fun y ↦ c * u y) x = c * globalSlopeENN u x := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · by_cases hx : u x = ⊤
    · rw [globalSlopeENN_of_eq_top (u := fun y ↦ c * u y) (by rw [hx, ENNReal.mul_top hc0]),
        globalSlopeENN_of_eq_top hx, ENNReal.mul_top hc0]
    · rw [globalSlopeENN_of_ne_top (u := fun y ↦ c * u y) (ENNReal.mul_ne_top hc hx),
        globalSlopeENN_of_ne_top hx, ENNReal.mul_iSup]
      congr 1 with y; rw [ENNReal.mul_iSup]; congr 1 with hyx
      rw [← ENNReal.mul_sub (fun _ _ ↦ hc), mul_div_assoc]

theorem globalSlope_const_mul {c : ℝ} (hc : 0 ≤ c) (u : X → ℝ) (x : X) :
    globalSlope (fun y ↦ ((c * u y : ℝ) : EReal)) x =
      ENNReal.ofReal c * globalSlope (fun y ↦ (u y : EReal)) x := by
  rw [globalSlope_coe, globalSlope_coe, ENNReal.mul_iSup]
  congr 1 with y; rw [ENNReal.mul_iSup]; congr 1 with hyx
  rw [← mul_sub, ENNReal.ofReal_mul hc, mul_div_assoc]

theorem globalSlopeENN_eq_zero_iff {u : X → ℝ≥0∞} {x : X} (hx : u x ≠ ⊤) :
    globalSlopeENN u x = 0 ↔ ∀ y, u x ≤ u y := by
  rw [← nonpos_iff_eq_zero, globalSlopeENN_le_iff_le_add hx]; simp

theorem globalSlope_coe_eq_zero_iff {u : X → ℝ} {x : X} :
    globalSlope (fun y ↦ (u y : EReal)) x = 0 ↔ ∀ y, u x ≤ u y := by
  rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero, globalSlope_coe_le_iff le_rfl]
  simp only [zero_mul, sub_nonpos]

theorem globalSlopeENN_ofReal {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (x : X) :
    globalSlopeENN (fun y ↦ ENNReal.ofReal (u y)) x = globalSlope (fun y ↦ (u y : EReal)) x := by
  rw [globalSlopeENN_def]; congr 1 with y; rw [EReal.coe_ennreal_ofReal, max_eq_left (hu y)]

theorem globalSlope_toReal_eq_globalSlopeENN {u : X → ℝ≥0∞} (hu : ∀ x, u x ≠ ⊤) (x : X) :
    globalSlope (fun y ↦ ((u y).toReal : EReal)) x = globalSlopeENN u x := by
  rw [globalSlopeENN_def]; congr 1 with y; exact EReal.coe_ennreal_toReal (hu y)

theorem globalSlope_le_of_eq_and_le {u v : X → EReal} {x : X}
    (hvu : ∀ y, v y ≤ u y) (heq : v x = u x) : globalSlope u x ≤ globalSlope v x := by
  by_cases hx : u x = ⊤
  · rw [globalSlope_of_eq_top hx, globalSlope_of_eq_top (heq.trans hx)]
  · rw [globalSlope_of_ne_top hx, globalSlope_of_ne_top (heq.symm ▸ hx)]
    refine iSup₂_mono fun y _ ↦ ?_; gcongr; rw [heq, sub_eq_add_neg, sub_eq_add_neg]
    exact EReal.toENNReal_le_toENNReal (add_le_add_right (EReal.neg_le_neg_iff.2 (hvu y)) (u x))

theorem globalSlopeENN_le_of_eq_and_le {u v : X → ℝ≥0∞} {x : X}
    (hvu : ∀ y, v y ≤ u y) (heq : v x = u x) : globalSlopeENN u x ≤ globalSlopeENN v x :=
  globalSlope_le_of_eq_and_le (fun y ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (hvu y))
    (by simp [heq])

/-- The local descending slope is always bounded above by the global slope. -/
theorem descendingSlope_le_globalSlope (u : X → EReal) (x : X) :
    TauCeti.descendingSlope u x ≤ globalSlope u x := by
  by_cases hx : u x = ⊤
  · rw [globalSlope_of_eq_top hx]; exact le_top
  · refine (TauCeti.descendingSlope_le_iSup 0 u x).trans ?_
    simp only [zero_div, zero_mul, EReal.coe_zero, add_zero]
    refine iSup_le fun y ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp [toENNReal_sub_self hx]
    · exact div_edist_le_globalSlope u hyx

/-- Pulling back along an isometry does not increase the global slope. -/
theorem globalSlope_comp_le_of_isometry {Y : Type*} [MetricSpace Y] {f : X → Y}
    (hf : Isometry f) (u : Y → EReal) (x : X) :
    globalSlope (u ∘ f) x ≤ globalSlope u (f x) := by
  by_cases hx : u (f x) = ⊤
  · rw [globalSlope_of_eq_top hx]; exact le_top
  · rw [globalSlope_of_ne_top (u := u ∘ f) hx, globalSlope_of_ne_top hx]
    refine iSup₂_le fun y hyx ↦ ?_; simp only [Function.comp_apply, ← hf.edist_eq x y]
    exact le_iSup₂_of_le (f y) (fun h ↦ hyx (hf.injective h)) (by simp [hf.edist_eq])

/-- Pulling back along an isometry does not increase `globalSlopeENN`. -/
theorem globalSlopeENN_comp_le_of_isometry {Y : Type*} [MetricSpace Y] {f : X → Y}
    (hf : Isometry f) (u : Y → ℝ≥0∞) (x : X) :
    globalSlopeENN (u ∘ f) x ≤ globalSlopeENN u (f x) :=
  globalSlope_comp_le_of_isometry hf (fun y ↦ (u y : EReal)) x

/-- A surjective isometry preserves the global slope. -/
theorem globalSlope_eq_globalSlope_of_isometry {Y : Type*} [MetricSpace Y] {f : X → Y}
    (hf : Isometry f) (hsurj : Function.Surjective f) (u : Y → EReal) (x : X) :
    globalSlope (u ∘ f) x = globalSlope u (f x) := by
  refine le_antisymm (globalSlope_comp_le_of_isometry hf u x) ?_
  by_cases hx : u (f x) = ⊤
  · rw [globalSlope_of_eq_top (u := u ∘ f) hx]; exact le_top
  · rw [globalSlope_of_ne_top hx, globalSlope_of_ne_top (u := u ∘ f) hx]
    refine iSup₂_le fun z hzx ↦ ?_; obtain ⟨y, rfl⟩ := hsurj z
    exact le_iSup₂_of_le y (fun h ↦ hzx (congrArg f h)) (by simp [hf.edist_eq])

/-- Pulling back a continuous real-valued function along an isometry with dense range preserves
its global slope. -/
theorem globalSlope_comp_eq_of_isometry_denseRange {Y : Type*} [MetricSpace Y] {f : X → Y}
    (hf : Isometry f) (hdense : DenseRange f) {w : Y → ℝ} (hw : Continuous w) (x : X) :
    globalSlope (fun z ↦ (w (f z) : EReal)) x = globalSlope (fun y ↦ (w y : EReal)) (f x) := by
  refine le_antisymm (globalSlope_comp_le_of_isometry hf (fun y ↦ (w y : EReal)) x) ?_
  by_cases htop : globalSlope (fun z ↦ (w (f z) : EReal)) x = ⊤
  · rw [htop]; exact le_top
  · set M := (globalSlope (fun z ↦ (w (f z) : EReal)) x).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal htop, globalSlope_coe_le_iff hM0]
    have hclosed : IsClosed {y : Y | w (f x) - w y ≤ M * dist (f x) y} :=
      isClosed_le (continuous_const.sub hw)
        (continuous_const.mul (continuous_const.dist continuous_id))
    have hrange : range f ⊆ {y : Y | w (f x) - w y ≤ M * dist (f x) y} := by
      rintro _ ⟨z, rfl⟩; simp only [mem_ofPred_eq, hf.dist_eq]
      exact (globalSlope_coe_le_iff hM0).1 (by rw [ENNReal.ofReal_toReal htop]) z
    exact fun y ↦ (hdense.closure_eq ▸ hclosed.closure_subset_iff.2 hrange) (mem_univ y)

/-- Restricting a function to a subset does not increase its global slope. -/
theorem globalSlopeENN_subtype_le (u : X → ℝ≥0∞) {s : Set X} {x : X} (hx : x ∈ s) :
    globalSlopeENN (u ∘ Subtype.val) (⟨x, hx⟩ : s) ≤ globalSlopeENN u x :=
  globalSlopeENN_comp_le_of_isometry isometry_subtype_coe u ⟨x, hx⟩

/-! ### Regularity from finite / bounded global slope -/

/-- If a real-valued function has finite global slope at `x`, then it is lower semicontinuous
at `x`. -/
theorem lowerSemicontinuousAt_of_globalSlope_ne_top {u : X → ℝ} {x : X}
    (h : globalSlope (fun y ↦ (u y : EReal)) x ≠ ⊤) : LowerSemicontinuousAt u x := by
  rw [lowerSemicontinuousAt_iff]
  set M := (globalSlope (fun y ↦ (u y : EReal)) x).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hle : ∀ y, u x - u y ≤ M * dist x y :=
    (globalSlope_coe_le_iff hM).1 (by rw [ENNReal.ofReal_toReal h])
  intro a ha
  have hε : 0 < (u x - a) / (M + 1) := div_pos (sub_pos.2 ha) (by linarith)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  rw [Metric.mem_ball, dist_comm] at hy
  have h1 : M * dist x y < u x - a := by
    calc M * dist x y ≤ M * ((u x - a) / (M + 1)) := by gcongr
      _ < (M + 1) * ((u x - a) / (M + 1)) := mul_lt_mul_of_pos_right (by linarith) hε
      _ = u x - a := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
  linarith [hle y]

/-- If an extended nonnegative function has finite global slope at `x`, then it is lower
semicontinuous at `x`. -/
theorem lowerSemicontinuousAt_of_globalSlopeENN_ne_top {u : X → ℝ≥0∞} {x : X}
    (h : globalSlopeENN u x ≠ ⊤) : LowerSemicontinuousAt u x := by
  rw [lowerSemicontinuousAt_iff]
  intro a ha
  have hlim : Tendsto (fun y ↦ a + globalSlopeENN u x * edist x y) (𝓝 x) (𝓝 a) := by
    have hed : Tendsto (fun y ↦ edist x y) (𝓝 x) (𝓝 0) := by
      simpa [edist_self] using ((continuous_const (y := x)).edist continuous_id).tendsto x
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hed (Or.inr h))
  filter_upwards [hlim.eventually (gt_mem_nhds ha)] with y hy
  exact (ENNReal.add_lt_add_iff_right (ENNReal.mul_ne_top h (edist_ne_top x y))).1
    (lt_of_lt_of_le hy (le_add_globalSlopeENN_mul_edist u x y))

/-- A real-valued function with everywhere finite global slope is lower semicontinuous. -/
theorem lowerSemicontinuous_of_forall_globalSlope_ne_top {u : X → ℝ}
    (h : ∀ x, globalSlope (fun y ↦ (u y : EReal)) x ≠ ⊤) : LowerSemicontinuous u :=
  fun x ↦ lowerSemicontinuousAt_of_globalSlope_ne_top (h x)

/-- An extended nonnegative function with everywhere finite global slope is lower
semicontinuous. -/
theorem lowerSemicontinuous_of_forall_globalSlopeENN_ne_top {u : X → ℝ≥0∞}
    (h : ∀ x, globalSlopeENN u x ≠ ⊤) : LowerSemicontinuous u :=
  fun x ↦ lowerSemicontinuousAt_of_globalSlopeENN_ne_top (h x)

/-- A real-valued function with locally bounded global slope is locally Lipschitz. -/
theorem locallyLipschitz_of_locallyBounded_globalSlope {u : X → ℝ}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ≥0, ∀ y ∈ U, globalSlope (fun z ↦ (u z : EReal)) y ≤ M) :
    LocallyLipschitz u := fun x ↦ by
  obtain ⟨U, hU, M, hM⟩ := h x
  refine ⟨M, U, hU, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have h1 := (globalSlope_coe_le_iff M.coe_nonneg).1 (by simpa using hM y hy) z
  have h2 := (globalSlope_coe_le_iff M.coe_nonneg).1 (by simpa using hM z hz) y
  rw [dist_comm] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩

/-- A real-valued function whose global slope is uniformly bounded by `M` is `M`-Lipschitz. -/
theorem lipschitzWith_of_globalSlope_le {u : X → ℝ} {M : ℝ≥0}
    (h : ∀ x, globalSlope (fun z ↦ (u z : EReal)) x ≤ M) : LipschitzWith M u := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  have h1 := (globalSlope_coe_le_iff M.coe_nonneg).1 (by simpa using h y) z
  have h2 := (globalSlope_coe_le_iff M.coe_nonneg).1 (by simpa using h z) y
  rw [dist_comm] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, h1⟩

/-- The cubic function `y ↦ y ^ 3` on `ℝ` has infinite global slope at every point, witnessing
that lower semicontinuity and local Lipschitzness do not imply finite global slope. -/
theorem globalSlope_cube_eq_top (x : ℝ) :
    globalSlope (fun y : ℝ ↦ ((y ^ 3 : ℝ) : EReal)) x = ⊤ := by
  by_contra hne
  set M := (globalSlope (fun y : ℝ ↦ ((y ^ 3 : ℝ) : EReal)) x).toReal
  have hle : ∀ y : ℝ, x ^ 3 - y ^ 3 ≤ M * dist x y :=
    (globalSlope_coe_le_iff ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal hne])
  set y : ℝ := -max (|x| + 1) (2 * M + 2)
  have hy_lt : y < x := by
    have := le_max_left (|x| + 1) (2 * M + 2); have := neg_le_abs x; linarith
  have hy_le : y ≤ -(2 * M + 2) := by
    have := le_max_right (|x| + 1) (2 * M + 2); linarith
  have hdist : dist x y = x - y := by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy_lt)]
  have hquad : M < x ^ 2 + x * y + y ^ 2 := by
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hsq : (2 * M + 2) ^ 2 ≤ y ^ 2 := by nlinarith
    have hident : x ^ 2 + x * y + y ^ 2 = (x + y / 2) ^ 2 + 3 / 4 * y ^ 2 := by ring
    nlinarith [sq_nonneg (x + y / 2)]
  have hsub : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have hlt : M * dist x y < x ^ 3 - y ^ 3 := by rw [hdist, hsub]; nlinarith
  linarith [hle y]

/-! ### Lower semicontinuity of the global slope -/

/-- The global slope of a lower semicontinuous function `u : X → EReal` avoiding `⊥` is lower
semicontinuous. -/
theorem lowerSemicontinuous_globalSlope {u : X → EReal}
    (hu : LowerSemicontinuous u) (hbot : ∀ x, u x ≠ ⊥) : LowerSemicontinuous (globalSlope u) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  by_cases hall : ∀ y, u y = ⊤
  · exact Eventually.of_forall fun z ↦ (globalSlope_of_eq_top (hall z)).symm ▸ ha.trans_le le_top
  · have ha_ne : a ≠ ⊤ := ha.ne_top
    obtain ⟨y, hyx, huy_ne, hlt⟩ :
        ∃ y : X, y ≠ x ∧ u y ≠ ⊤ ∧ ((u y).toReal + a.toReal * dist x y : ℝ) < u x := by
      by_cases hx : u x = ⊤
      · push Not at hall; obtain ⟨y, hy⟩ := hall
        exact ⟨y, fun h ↦ hy (h ▸ hx), hy, hx ▸ EReal.coe_lt_top _⟩
      · rw [globalSlope_of_ne_top hx, lt_iSup_iff] at ha
        obtain ⟨y, ha'⟩ := ha; rw [lt_iSup_iff] at ha'; obtain ⟨hyx, hdiv⟩ := ha'
        have hpos : 0 < (u x - u y).toENNReal := by
          by_contra h0; push Not at h0
          rw [nonpos_iff_eq_zero.1 h0, ENNReal.zero_div] at hdiv; exact not_lt_bot hdiv
        have huy_ne : u y ≠ ⊤ := fun htop ↦ by
          rw [htop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot] at hpos; simp at hpos
        have hux_eq : ((u x).toReal : EReal) = u x := EReal.coe_toReal hx (hbot x)
        have huy_eq : ((u y).toReal : EReal) = u y := EReal.coe_toReal huy_ne (hbot y)
        have hmul : a * edist x y < (u x - u y).toENNReal :=
          (ENNReal.lt_div_iff_mul_lt (Or.inl (edist_pos.2 (Ne.symm hyx)).ne')
            (Or.inl (edist_ne_top x y))).1 hdiv
        have hsub : 0 < (u x).toReal - (u y).toReal := by
          by_contra hle; push Not at hle
          rw [← hux_eq, ← huy_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
            ENNReal.ofReal_of_nonpos hle] at hpos; exact lt_irrefl 0 hpos
        rw [← hux_eq, ← huy_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
          ← ENNReal.ofReal_toReal ha_ne, edist_dist, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_lt_ofReal_iff hsub] at hmul
        exact ⟨y, hyx, huy_ne, hux_eq ▸ EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨t, ht1, ht2⟩ :
        ∃ t : ℝ, (u y).toReal + a.toReal * dist x y < t ∧ (t : EReal) < u x := by
      induction hux : u x using EReal.rec with
      | bot => exact absurd hux (hbot x)
      | coe r =>
        rw [hux, EReal.coe_lt_coe_iff] at hlt
        exact ⟨((u y).toReal + a.toReal * dist x y + r) / 2, by linarith,
          EReal.coe_lt_coe_iff.2 (by linarith)⟩
      | top => exact ⟨(u y).toReal + a.toReal * dist x y + 1, by linarith, EReal.coe_lt_top _⟩
    have hcont : Continuous (fun z : X ↦ (u y).toReal + a.toReal * dist z y) :=
      continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) (t : EReal) ht2,
      eventually_ne_nhds (Ne.symm hyx), (hcont.tendsto x).eventually (gt_mem_nhds ht1)] with
        z hz1 hz2 hz3
    by_cases huz : u z = ⊤
    · exact (globalSlope_of_eq_top huz).symm ▸ ha.trans_le le_top
    · have huz_eq : ((u z).toReal : EReal) = u z := EReal.coe_toReal huz (hbot z)
      have huy_eq : ((u y).toReal : EReal) = u y := EReal.coe_toReal huy_ne (hbot y)
      rw [← huz_eq, EReal.coe_lt_coe_iff] at hz1
      have hsub_pos : 0 < (u z).toReal - (u y).toReal := by
        have := mul_nonneg (ENNReal.toReal_nonneg (a := a)) (dist_nonneg (x := z) (y := y))
        linarith
      have hmul : a * edist z y < (u z - u y).toENNReal := by
        rw [← huz_eq, ← huy_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
          ← ENNReal.ofReal_toReal ha_ne, edist_dist, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_lt_ofReal_iff hsub_pos]
        linarith
      exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (edist_pos.2 hz2).ne')
        (Or.inl (edist_ne_top z y))).2 hmul).trans_le (div_edist_le_globalSlope u (Ne.symm hz2))

private lemma lowerSemicontinuous_coe_ennreal {u : X → ℝ≥0∞} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe_ennreal _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    by_cases hr : r < 0
    · exact Eventually.of_forall fun y ↦
        (EReal.coe_lt_coe_iff.2 hr).trans_le (EReal.coe_ennreal_nonneg (u y))
    · push Not at hr
      have hr' : (ENNReal.ofReal r : EReal) = (r : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
      have ha' : ENNReal.ofReal r < u x := by
        rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff] at ha
      filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x))
        (ENNReal.ofReal r) ha'] with y hy
      rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff]

private lemma lowerSemicontinuous_coe_real {u : X → ℝ} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) r
      (EReal.coe_lt_coe_iff.1 ha)] with y hy
    exact EReal.coe_lt_coe_iff.2 hy

/-- The global slope of a lower semicontinuous function `u : X → ℝ≥0∞` is lower semicontinuous. -/
theorem lowerSemicontinuous_globalSlopeENN {u : X → ℝ≥0∞} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (globalSlopeENN u) :=
  lowerSemicontinuous_globalSlope (lowerSemicontinuous_coe_ennreal hu)
    (fun y ↦ EReal.coe_ennreal_ne_bot (u y))

/-- The global slope of a lower semicontinuous function `u : X → ℝ` is lower semicontinuous. -/
theorem lowerSemicontinuous_globalSlope_coe {u : X → ℝ} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (globalSlope (fun y ↦ (u y : EReal))) :=
  lowerSemicontinuous_globalSlope (lowerSemicontinuous_coe_real hu) (fun y ↦ EReal.coe_ne_bot (u y))

end Basic

end Papers.arxiv_2410_00530
