module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Gołębiowski, "Remetrizing
   dynamical systems to control distances of points in time", arXiv:2412.03711,
   https://arxiv.org/abs/2412.03711. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Quasiconcave Functions, Moduli of Continuity, and Simple Moduli

Theory of moduli of continuity `(MC1)`–`(MC3)`, quasiconcave functions, derivatives at `0`,
suprema, subadditivity, convexity/lattice closure, and simple moduli of continuity
`t ↦ min(α t, β)` for Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances
of points in time* (`arXiv:2412.03711`, 2025-03-19), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03711.IsQuasiconcave`: nonnegative nondecreasing functions on `ℝ≥0`
  vanishing at `0` with `t ↦ ω(t) / t` antitone on `(0, +∞)`.
* `Papers.arxiv_2412_03711.ModulusOfContinuity`: bundled moduli of continuity `ω : ℝ≥0 → ℝ≥0`
  satisfying `(MC1)`–`(MC3)`, together with subadditivity, `Convex` closure, pointwise infima
  `iInfFamily`, bounded-above suprema `iSupFamily`, derivative at zero `derivAtZero`, and
  supremum `supVal`.
* `Papers.arxiv_2412_03711.ModulusOfContinuity.IsSimple`,
  `Papers.arxiv_2412_03711.ModulusOfContinuity.simpleModulus`,
  `Papers.arxiv_2412_03711.ModulusOfContinuity.linearModulus`: simple and linear moduli of
  continuity and their `derivAtZero` and `supVal` identities.

## Source correspondence

* Notation and terminology (`main.tex`, lines 82–93):
  `IsQuasiconcave`, `ModulusOfContinuity`, `ModulusOfContinuity.tendsto_div_nhdsWithin_zero`,
  `ModulusOfContinuity.coe_apply_le_derivAtZero_mul`, `ModulusOfContinuity.subadditive`,
  `ModulusOfContinuity.convex_range_coe`, `ModulusOfContinuity.iInfFamily`,
  `ModulusOfContinuity.iSupFamily`.
* Definition of simple modulus of continuity (`main.tex`,
  lines 176–178): `ModulusOfContinuity.IsSimple`, `ModulusOfContinuity.simpleModulus`,
  `ModulusOfContinuity.derivAtZero_simpleModulus_of_pos`,
  `ModulusOfContinuity.IsSimple.coe_apply_eq_min`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_03711

open Filter Set Topology
open scoped NNReal ENNReal

/-! ### Quasiconcave functions and moduli of continuity -/

/-- A function `ω : ℝ≥0 → ℝ≥0` is quasiconcave when `ω 0 = 0`, `ω` is nondecreasing, and
`t ↦ ω t / t` is nonincreasing on `(0, +∞)`. -/
def IsQuasiconcave (ω : ℝ≥0 → ℝ≥0) : Prop :=
  ω 0 = 0 ∧ Monotone ω ∧ ∀ ⦃x y : ℝ≥0⦄, 0 < x → x ≤ y → ω y / y ≤ ω x / x

theorem isQuasiconcave_def (ω : ℝ≥0 → ℝ≥0) :
    IsQuasiconcave ω =
      (ω 0 = 0 ∧ Monotone ω ∧ ∀ ⦃x y : ℝ≥0⦄, 0 < x → x ≤ y → ω y / y ≤ ω x / x) := by
  rfl

@[simp, grind =]
theorem isQuasiconcave_iff {ω : ℝ≥0 → ℝ≥0} :
    IsQuasiconcave ω ↔
      ω 0 = 0 ∧ Monotone ω ∧ ∀ ⦃x y : ℝ≥0⦄, 0 < x → x ≤ y → ω y / y ≤ ω x / x := by
  rfl

/-- A modulus of continuity on `ℝ≥0 = [0, +∞)` satisfying `(MC1)` `ω 0 = 0 = lim_{t → 0⁺} ω t`,
`(MC2)` monotonicity of `ω`, and `(MC3)` antitonicity of `t ↦ ω t / t` on `(0, +∞)`. -/
structure ModulusOfContinuity where
  /-- Underlying function `[0, +∞) → [0, +∞)`. -/
  toFun : ℝ≥0 → ℝ≥0
  /-- Vanishing at zero (`MC1`). -/
  map_zero' : toFun 0 = 0
  /-- Right-continuity at zero (`MC1`). -/
  tendsto_zero' : Tendsto toFun (𝓝 0) (𝓝 0)
  /-- Nondecreasing monotonicity (`MC2`). -/
  monotone' : Monotone toFun
  /-- Antitonicity of difference quotients `t ↦ ω t / t` on `(0, +∞)` (`MC3`). -/
  div_antitone' : ∀ ⦃x y : ℝ≥0⦄, 0 < x → x ≤ y → toFun y / y ≤ toFun x / x

namespace ModulusOfContinuity

/-- Coercion of a `ModulusOfContinuity` to a function `ℝ≥0 → ℝ≥0`. -/
instance instFunLike : FunLike ModulusOfContinuity ℝ≥0 ℝ≥0 where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {ω₁ ω₂ : ModulusOfContinuity} (h : ∀ t : ℝ≥0, ω₁ t = ω₂ t) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

@[simp]
theorem coe_mk (f : ℝ≥0 → ℝ≥0) (h0 ht hm hd) :
    ⇑(mk f h0 ht hm hd) = f := by
  rfl

@[simp, grind =]
theorem map_zero (ω : ModulusOfContinuity) : ω 0 = 0 :=
  ω.map_zero'

theorem tendsto_zero (ω : ModulusOfContinuity) : Tendsto ω (𝓝 0) (𝓝 0) :=
  ω.tendsto_zero'

theorem continuousAt_zero (ω : ModulusOfContinuity) : ContinuousAt ω 0 := by
  simpa [ContinuousAt] using ω.tendsto_zero

theorem monotone (ω : ModulusOfContinuity) : Monotone ω :=
  ω.monotone'

theorem div_antitone (ω : ModulusOfContinuity) {x y : ℝ≥0} (hx : 0 < x) (hxy : x ≤ y) :
    ω y / y ≤ ω x / x :=
  ω.div_antitone' hx hxy

theorem mul_le_mul_of_le (ω : ModulusOfContinuity) {x y : ℝ≥0} (hxy : x ≤ y) :
    ω y * x ≤ ω x * y := by
  rcases eq_zero_or_pos x with rfl | hx
  · simp
  · have hy : 0 < y := hx.trans_le hxy
    have hdiv := ω.div_antitone hx hxy
    rwa [div_le_div_iff₀ hy hx] at hdiv

/-- Every modulus of continuity is quasiconcave. -/
theorem isQuasiconcave (ω : ModulusOfContinuity) : IsQuasiconcave ω :=
  ⟨ω.map_zero, ω.monotone, ω.div_antitone'⟩

/-- Every modulus of continuity is subadditive on `ℝ≥0`. -/
theorem map_add_le (ω : ModulusOfContinuity) (x y : ℝ≥0) : ω (x + y) ≤ ω x + ω y := by
  rcases eq_zero_or_pos x with rfl | hx
  · simp
  rcases eq_zero_or_pos y with rfl | hy
  · simp
  have hxy : 0 < x + y := add_pos hx hy
  have h1 : ω (x + y) * x ≤ ω x * (x + y) := ω.mul_le_mul_of_le le_self_add
  have h2 : ω (x + y) * y ≤ ω y * (x + y) := ω.mul_le_mul_of_le le_add_self
  have hsum : ω (x + y) * (x + y) ≤ (ω x + ω y) * (x + y) := by
    calc
      ω (x + y) * (x + y) = ω (x + y) * x + ω (x + y) * y := mul_add _ _ _
      _ ≤ ω x * (x + y) + ω y * (x + y) := add_le_add h1 h2
      _ = (ω x + ω y) * (x + y) := (add_mul _ _ _).symm
  exact le_of_mul_le_mul_right hsum hxy

/-- Bundled `Subadditive` witness for a modulus of continuity. -/
theorem subadditive (ω : ModulusOfContinuity) : Subadditive ω :=
  ω.map_add_le

/-- Pointwise order on `ModulusOfContinuity`. -/
instance instPartialOrder : PartialOrder ModulusOfContinuity :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

@[simp, grind =]
theorem le_iff {ω₁ ω₂ : ModulusOfContinuity} : ω₁ ≤ ω₂ ↔ ∀ t : ℝ≥0, ω₁ t ≤ ω₂ t := by
  rfl

/-- The identically zero modulus of continuity. -/
instance instZero : Zero ModulusOfContinuity where
  zero :=
    { toFun := 0
      map_zero' := rfl
      tendsto_zero' := tendsto_const_nhds
      monotone' := monotone_const
      div_antitone' := fun _ _ _ _ ↦ by simp }

@[simp, grind =]
theorem zero_apply (t : ℝ≥0) : (0 : ModulusOfContinuity) t = 0 := by
  rfl

/-- Any nonzero modulus of continuity is strictly positive at every strictly positive argument. -/
theorem pos_of_ne_zero {ω : ModulusOfContinuity} (hω : ω ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    0 < ω t := by
  have hex : ∃ t₀ : ℝ≥0, ω t₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hω (ext fun x ↦ h x)
  rcases hex with ⟨t₀, ht₀⟩
  have hω₀ : 0 < ω t₀ := pos_iff_ne_zero.mpr ht₀
  rcases le_total t₀ t with hle | hle
  · exact hω₀.trans_le (ω.monotone hle)
  · have hmul : ω t₀ * t ≤ ω t * t₀ := ω.mul_le_mul_of_le hle
    have hpos : 0 < ω t₀ * t := mul_pos hω₀ ht
    exact pos_of_mul_pos_left (hpos.trans_le hmul) NNReal.zero_le_coe

@[simp]
theorem apply_eq_zero_iff_of_ne_zero {ω : ModulusOfContinuity} (hω : ω ≠ 0) {t : ℝ≥0} :
    ω t = 0 ↔ t = 0 :=
  ⟨fun ht ↦ by
    rcases eq_zero_or_pos t with rfl | hp
    · rfl
    · exact False.elim ((ω.pos_of_ne_zero hω hp).ne' ht),
    fun ht ↦ by simp [ht]⟩

/-- Pointwise sum of two moduli of continuity. -/
instance instAdd : Add ModulusOfContinuity where
  add ω₁ ω₂ :=
    { toFun := fun t ↦ ω₁ t + ω₂ t
      map_zero' := by simp
      tendsto_zero' := by simpa using ω₁.tendsto_zero.add ω₂.tendsto_zero
      monotone' := ω₁.monotone.add ω₂.monotone
      div_antitone' := fun x y hx hxy ↦ by
        rw [add_div, add_div]
        exact add_le_add (ω₁.div_antitone hx hxy) (ω₂.div_antitone hx hxy) }

@[simp, grind =]
theorem add_apply (ω₁ ω₂ : ModulusOfContinuity) (t : ℝ≥0) : (ω₁ + ω₂) t = ω₁ t + ω₂ t := by
  rfl

/-- Nonnegative scalar multiplication of a modulus of continuity. -/
instance instSMulNNReal : SMul ℝ≥0 ModulusOfContinuity where
  smul c ω :=
    { toFun := fun t ↦ c * ω t
      map_zero' := by simp
      tendsto_zero' := by simpa using tendsto_const_nhds.mul ω.tendsto_zero
      monotone' := fun _ _ hxy ↦ mul_le_mul_of_nonneg_left (ω.monotone hxy) (by positivity)
      div_antitone' := fun x y hx hxy ↦ by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (ω.div_antitone hx hxy) (by positivity) }

@[simp, grind =]
theorem smul_apply (c : ℝ≥0) (ω : ModulusOfContinuity) (t : ℝ≥0) : (c • ω) t = c * ω t := by
  rfl

/-- The set `MC` of moduli of continuity is a convex subset of `ℝ≥0 → ℝ≥0`. -/
theorem convex_range_coe :
    Convex ℝ≥0 (Set.range (DFunLike.coe : ModulusOfContinuity → ℝ≥0 → ℝ≥0)) := by
  rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ a b _ _ _
  refine ⟨a • ω₁ + b • ω₂, ?_⟩
  ext t
  rfl

/-- Pointwise infimum of any nonempty family of moduli of continuity is a modulus of continuity. -/
noncomputable def iInfFamily {ι : Type*} [Nonempty ι] (F : ι → ModulusOfContinuity) :
    ModulusOfContinuity where
  toFun t := ⨅ i, F i t
  map_zero' := by simp
  tendsto_zero' := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (F i₀).tendsto_zero
      (fun _ ↦ by positivity)
      (fun t ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩ i₀)
  monotone' x y hxy :=
    ciInf_mono ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩ fun i ↦ (F i).monotone hxy
  div_antitone' x y hx hxy := by
    rw [le_div_iff₀ hx]
    refine le_ciInf fun i ↦ ?_
    have hle : ⨅ j, F j y ≤ F i y :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩ i
    calc
      (⨅ j, F j y) / y * x ≤ F i y / y * x :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity)) (by positivity)
      _ ≤ F i x := (le_div_iff₀ hx).mp ((F i).div_antitone hx hxy)

@[simp, grind =]
theorem iInfFamily_apply {ι : Type*} [Nonempty ι] (F : ι → ModulusOfContinuity) (t : ℝ≥0) :
    iInfFamily F t = ⨅ i, F i t := by
  rfl

/-- Pointwise supremum of a nonempty family of moduli of continuity bounded above by a modulus of
continuity `B` is again a modulus of continuity. -/
noncomputable def iSupFamily {ι : Type*} [Nonempty ι] (F : ι → ModulusOfContinuity)
    (B : ModulusOfContinuity) (hFB : ∀ i, F i ≤ B) : ModulusOfContinuity where
  toFun t := ⨆ i, F i t
  map_zero' := by simp
  tendsto_zero' :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds B.tendsto_zero
      (fun _ ↦ by positivity) (fun t ↦ ciSup_le fun i ↦ hFB i t)
  monotone' x y hxy :=
    ciSup_mono ⟨B y, Set.forall_mem_range.mpr fun i ↦ hFB i y⟩ fun i ↦ (F i).monotone hxy
  div_antitone' x y hx hxy := by
    have hy : 0 < y := hx.trans_le hxy
    rw [div_le_iff₀ hy]
    refine ciSup_le fun i ↦ ?_
    have hle : F i x ≤ ⨆ j, F j x :=
      le_ciSup ⟨B x, Set.forall_mem_range.mpr fun j ↦ hFB j x⟩ i
    calc
      F i y ≤ F i x / x * y := (div_le_iff₀ hy).mp ((F i).div_antitone hx hxy)
      _ ≤ (⨆ j, F j x) / x * y :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity)) (by positivity)

@[simp, grind =]
theorem iSupFamily_apply {ι : Type*} [Nonempty ι] (F : ι → ModulusOfContinuity)
    (B : ModulusOfContinuity) (hFB : ∀ i, F i ≤ B) (t : ℝ≥0) :
    iSupFamily F B hFB t = ⨆ i, F i t := by
  rfl

/-! ### Derivative at `0`, supremum, and simple moduli of continuity -/

/-- The derivative at `0` of a modulus of continuity,
`ω'(0) = lim_{t → 0⁺} ω(t) / t ∈ [0, +∞] = ℝ≥0∞`. -/
noncomputable def derivAtZero (ω : ModulusOfContinuity) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ≥0), ((ω t / t : ℝ≥0) : ℝ≥0∞)

theorem derivAtZero_def (ω : ModulusOfContinuity) :
    ω.derivAtZero = ⨆ t : Ioi (0 : ℝ≥0), ((ω t / t : ℝ≥0) : ℝ≥0∞) := by
  rfl

theorem coe_div_le_derivAtZero (ω : ModulusOfContinuity) {t : ℝ≥0} (ht : 0 < t) :
    ((ω t / t : ℝ≥0) : ℝ≥0∞) ≤ ω.derivAtZero :=
  le_iSup (fun s : Ioi (0 : ℝ≥0) ↦ ((ω s / s : ℝ≥0) : ℝ≥0∞)) ⟨t, ht⟩

/-- Right-hand limit formula `lim_{t → 0⁺} ω(t) / t = ω'(0)` in `ℝ≥0∞`. -/
theorem tendsto_div_nhdsWithin_zero (ω : ModulusOfContinuity) :
    Tendsto (fun t : ℝ≥0 ↦ ((ω t / t : ℝ≥0) : ℝ≥0∞)) (𝓝[>] 0) (𝓝 ω.derivAtZero) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [derivAtZero_def, lt_iSup_iff] at ha
    rcases ha with ⟨⟨t₀, ht₀⟩, hat₀⟩
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀), self_mem_nhdsWithin] with t ht₁ ht₂
    exact hat₀.trans_le (ENNReal.coe_le_coe.mpr (ω.div_antitone ht₂ ht₁.le))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ω.coe_div_le_derivAtZero ht).trans_lt hb

/-- Upper bound `ω(t) ≤ ω'(0) · t` in `ℝ≥0∞` for all `t ∈ ℝ≥0`. -/
theorem coe_apply_le_derivAtZero_mul (ω : ModulusOfContinuity) (t : ℝ≥0) :
    (ω t : ℝ≥0∞) ≤ ω.derivAtZero * t := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  · calc
      (ω t : ℝ≥0∞) = ((ω t / t : ℝ≥0) : ℝ≥0∞) * t := by
        rw [← ENNReal.coe_mul, div_mul_cancel₀ _ ht.ne']
      _ ≤ ω.derivAtZero * t := mul_le_mul_of_nonneg_right (ω.coe_div_le_derivAtZero ht) bot_le

/-- Real-valued linear upper bound `ω(t) ≤ ω'(0) · t` whenever `ω'(0) < +∞`. -/
theorem apply_le_toNNReal_derivAtZero_mul {ω : ModulusOfContinuity} (hfin : ω.derivAtZero ≠ ⊤)
    (t : ℝ≥0) : ω t ≤ ω.derivAtZero.toNNReal * t := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]
  exact ω.coe_apply_le_derivAtZero_mul t

/-- Supremum `sup_{t ∈ ℝ≥0} ω(t) ∈ [0, +∞] = ℝ≥0∞` of a modulus of continuity. -/
noncomputable def supVal (ω : ModulusOfContinuity) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (ω t : ℝ≥0∞)

theorem supVal_def (ω : ModulusOfContinuity) : ω.supVal = ⨆ t : ℝ≥0, (ω t : ℝ≥0∞) := by
  rfl

theorem coe_apply_le_supVal (ω : ModulusOfContinuity) (t : ℝ≥0) :
    (ω t : ℝ≥0∞) ≤ ω.supVal :=
  le_iSup (fun s : ℝ≥0 ↦ (ω s : ℝ≥0∞)) t

/-- A modulus of continuity `ω` is a *simple modulus of continuity* if
`ω(t) = min(α t, β)` for some `α ∈ ℝ≥0` and `β ∈ ℝ≥0∞ = ℝ_+ ∪ {+∞}`. -/
def IsSimple (ω : ModulusOfContinuity) : Prop :=
  ∃ (α : ℝ≥0) (β : ℝ≥0∞), ∀ t : ℝ≥0, (ω t : ℝ≥0∞) = min ((α : ℝ≥0∞) * t) β

theorem isSimple_def (ω : ModulusOfContinuity) :
    ω.IsSimple = ∃ (α : ℝ≥0) (β : ℝ≥0∞), ∀ t : ℝ≥0, (ω t : ℝ≥0∞) = min ((α : ℝ≥0∞) * t) β := by
  rfl

@[simp, grind =]
theorem isSimple_iff {ω : ModulusOfContinuity} :
    ω.IsSimple ↔ ∃ (α : ℝ≥0) (β : ℝ≥0∞), ∀ t : ℝ≥0, (ω t : ℝ≥0∞) = min ((α : ℝ≥0∞) * t) β := by
  rfl

/-- Constructor for the simple modulus of continuity `t ↦ min(α t, β)` with `α ∈ ℝ≥0` and
`β ∈ ℝ≥0∞`. -/
noncomputable def simpleModulus (α : ℝ≥0) (β : ℝ≥0∞) : ModulusOfContinuity where
  toFun t := (min ((α : ℝ≥0∞) * t) β).toNNReal
  map_zero' := by simp
  tendsto_zero' := by
    have hle : ∀ t : ℝ≥0, (min ((α : ℝ≥0∞) * t) β).toNNReal ≤ α * t := fun t ↦ by
      have hne : min ((α : ℝ≥0∞) * t) β ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
          (min_le_left _ _)
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne, ENNReal.coe_mul]
      exact min_le_left _ _
    have hcont : Continuous (fun t : ℝ≥0 ↦ α * t) := continuous_const.mul continuous_id
    have hlim : Tendsto (fun t : ℝ≥0 ↦ α * t) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by positivity) hle
  monotone' x y hxy := by
    have hne_y : min ((α : ℝ≥0∞) * y) β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (min_le_left _ _)
    have hne_x : min ((α : ℝ≥0∞) * x) β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (min_le_left _ _)
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne_x, ENNReal.coe_toNNReal hne_y]
    exact min_le_min_right β
      (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr hxy) (by positivity))
  div_antitone' x y hx hxy := by
    have hy : 0 < y := hx.trans_le hxy
    rw [div_le_div_iff₀ hy hx, ← ENNReal.coe_le_coe, ENNReal.coe_mul, ENNReal.coe_mul]
    have hne_y : min ((α : ℝ≥0∞) * y) β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (min_le_left _ _)
    have hne_x : min ((α : ℝ≥0∞) * x) β ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (min_le_left _ _)
    rw [ENNReal.coe_toNNReal hne_y, ENNReal.coe_toNNReal hne_x]
    rcases le_total ((α : ℝ≥0∞) * x) β with hle | hle
    · rw [min_eq_left hle]
      calc
        min ((α : ℝ≥0∞) * y) β * x ≤ ((α : ℝ≥0∞) * y) * x :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ((α : ℝ≥0∞) * x) * y := by ring
    · have hle_y : β ≤ (α : ℝ≥0∞) * y :=
        hle.trans (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr hxy) (by positivity))
      rw [min_eq_right hle, min_eq_right hle_y]
      exact mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.mpr hxy) (by positivity)

@[simp, grind =]
theorem coe_simpleModulus_apply (α : ℝ≥0) (β : ℝ≥0∞) (t : ℝ≥0) :
    ((simpleModulus α β t : ℝ≥0) : ℝ≥0∞) = min ((α : ℝ≥0∞) * t) β := by
  have hne : min ((α : ℝ≥0∞) * t) β ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      (min_le_left _ _)
  exact ENNReal.coe_toNNReal hne

theorem simpleModulus_apply_of_coe (α b : ℝ≥0) (t : ℝ≥0) :
    simpleModulus α (b : ℝ≥0∞) t = min (α * t) b := by
  rw [← ENNReal.coe_inj, coe_simpleModulus_apply, ENNReal.coe_min, ENNReal.coe_mul]

theorem isSimple_simpleModulus (α : ℝ≥0) (β : ℝ≥0∞) : (simpleModulus α β).IsSimple :=
  ⟨α, β, coe_simpleModulus_apply α β⟩

/-- When `0 < β`, the derivative at `0` of `t ↦ min(α t, β)` equals `α`. -/
theorem derivAtZero_simpleModulus_of_pos (α : ℝ≥0) {β : ℝ≥0∞} (hβ : 0 < β) :
    (simpleModulus α β).derivAtZero = α := by
  refine le_antisymm ?_ ?_
  · rw [derivAtZero_def]
    refine iSup_le fun s ↦ ?_
    rcases s with ⟨t, ht⟩
    change ((simpleModulus α β t / t : ℝ≥0) : ℝ≥0∞) ≤ α
    have hle : simpleModulus α β t ≤ α * t := by
      rw [← ENNReal.coe_le_coe, coe_simpleModulus_apply, ENNReal.coe_mul]
      exact min_le_left _ _
    exact ENNReal.coe_le_coe.mpr ((div_le_iff₀ ht).mpr hle)
  · rcases eq_zero_or_pos α with rfl | hα
    · simp
    · rcases eq_or_ne β ⊤ with rfl | hβ_top
      · have h1 : (0 : ℝ≥0) < 1 := zero_lt_one
        have hval : simpleModulus α ⊤ 1 / 1 = α := by
          rw [div_one, ← ENNReal.coe_inj, coe_simpleModulus_apply]
          simp
        calc
          (α : ℝ≥0∞) = ((simpleModulus α ⊤ 1 / 1 : ℝ≥0) : ℝ≥0∞) := by rw [hval]
          _ ≤ (simpleModulus α ⊤).derivAtZero :=
            (simpleModulus α ⊤).coe_div_le_derivAtZero h1
      · lift β to ℝ≥0 using hβ_top
        have hβ_nn : 0 < β := ENNReal.coe_pos.mp hβ
        set t₀ : ℝ≥0 := β / α
        have ht₀ : 0 < t₀ := div_pos hβ_nn hα
        have hval : simpleModulus α (β : ℝ≥0∞) t₀ = β := by
          rw [simpleModulus_apply_of_coe, mul_div_cancel₀ _ hα.ne', min_self]
        calc
          (α : ℝ≥0∞) = ((simpleModulus α (β : ℝ≥0∞) t₀ / t₀ : ℝ≥0) : ℝ≥0∞) := by
            rw [hval]
            congr 1
            exact (div_div_cancel₀ hβ_nn.ne').symm
          _ ≤ (simpleModulus α (β : ℝ≥0∞)).derivAtZero :=
            (simpleModulus α (β : ℝ≥0∞)).coe_div_le_derivAtZero ht₀

/-- When `0 < α`, the supremum of `t ↦ min(α t, β)` equals `β`. -/
theorem supVal_simpleModulus_of_pos {α : ℝ≥0} (hα : 0 < α) (β : ℝ≥0∞) :
    (simpleModulus α β).supVal = β := by
  refine le_antisymm ?_ ?_
  · rw [supVal_def]
    exact iSup_le fun t ↦ by rw [coe_simpleModulus_apply]; exact min_le_right _ _
  · rcases eq_or_ne β ⊤ with rfl | hβ_top
    · refine le_of_forall_lt fun b hb ↦ ?_
      have hb_top : b ≠ ⊤ := hb.ne
      lift b to ℝ≥0 using hb_top
      have hlt : (b : ℝ≥0∞) < (simpleModulus α ⊤ ((b + 1) / α) : ℝ≥0∞) := by
        rw [coe_simpleModulus_apply, min_top_right, ← ENNReal.coe_mul,
          mul_div_cancel₀ _ hα.ne', ENNReal.coe_lt_coe]
        exact lt_add_one b
      exact hlt.trans_le ((simpleModulus α ⊤).coe_apply_le_supVal _)
    · lift β to ℝ≥0 using hβ_top
      calc
        (β : ℝ≥0∞) = (simpleModulus α (β : ℝ≥0∞) (β / α) : ℝ≥0∞) := by
          rw [simpleModulus_apply_of_coe, mul_div_cancel₀ _ hα.ne', min_self]
        _ ≤ (simpleModulus α (β : ℝ≥0∞)).supVal :=
          (simpleModulus α (β : ℝ≥0∞)).coe_apply_le_supVal (β / α)

/-- Every simple modulus of continuity satisfies `ω(t) = min(ω'(0) · t, sup ω)` on `ℝ≥0`. -/
theorem IsSimple.coe_apply_eq_min {ω : ModulusOfContinuity} (h : ω.IsSimple) (t : ℝ≥0) :
    (ω t : ℝ≥0∞) = min (ω.derivAtZero * t) ω.supVal := by
  rcases h with ⟨α, β, hω⟩
  have h_eq : ω = simpleModulus α β :=
    ext fun s ↦ ENNReal.coe_inj.mp ((hω s).trans (coe_simpleModulus_apply α β s).symm)
  subst h_eq
  rcases eq_zero_or_pos α with rfl | hα
  · have hzero : simpleModulus 0 β = 0 :=
      ext fun s ↦ ENNReal.coe_inj.mp (by simp [coe_simpleModulus_apply])
    rw [hzero]
    have hd : (0 : ModulusOfContinuity).derivAtZero = 0 := by simp [derivAtZero_def]
    have hs : (0 : ModulusOfContinuity).supVal = 0 := by simp [supVal_def]
    simp [hd, hs]
  · rcases eq_zero_or_pos β with rfl | hβ
    · have hzero : simpleModulus α 0 = 0 :=
        ext fun s ↦ ENNReal.coe_inj.mp (by simp [coe_simpleModulus_apply])
      rw [hzero]
      have hd : (0 : ModulusOfContinuity).derivAtZero = 0 := by simp [derivAtZero_def]
      have hs : (0 : ModulusOfContinuity).supVal = 0 := by simp [supVal_def]
      simp [hd, hs]
    · rw [coe_simpleModulus_apply, derivAtZero_simpleModulus_of_pos α hβ,
        supVal_simpleModulus_of_pos hα β]

/-- Every simple modulus of continuity has finite derivative at `0`. -/
theorem IsSimple.derivAtZero_ne_top {ω : ModulusOfContinuity} (h : ω.IsSimple) :
    ω.derivAtZero ≠ ⊤ := by
  rcases h with ⟨α, β, hω⟩
  have h_eq : ω = simpleModulus α β :=
    ext fun s ↦ ENNReal.coe_inj.mp ((hω s).trans (coe_simpleModulus_apply α β s).symm)
  subst h_eq
  rcases eq_zero_or_pos β with rfl | hβ
  · have hzero : simpleModulus α 0 = 0 :=
      ext fun s ↦ ENNReal.coe_inj.mp (by simp [coe_simpleModulus_apply])
    rw [hzero]
    simp [derivAtZero_def]
  · rw [derivAtZero_simpleModulus_of_pos α hβ]
    exact ENNReal.coe_ne_top

/-- Linear modulus of continuity `t ↦ α t` (`β = +∞`). -/
noncomputable def linearModulus (α : ℝ≥0) : ModulusOfContinuity :=
  simpleModulus α ⊤

@[simp, grind =]
theorem linearModulus_apply (α t : ℝ≥0) : linearModulus α t = α * t := by
  rw [← ENNReal.coe_inj, linearModulus, coe_simpleModulus_apply, min_top_right, ENNReal.coe_mul]

theorem derivAtZero_linearModulus (α : ℝ≥0) : (linearModulus α).derivAtZero = α :=
  derivAtZero_simpleModulus_of_pos α ENNReal.zero_lt_top

end ModulusOfContinuity

end Papers.arxiv_2412_03711
