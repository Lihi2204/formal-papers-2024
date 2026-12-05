module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Daniel Morales
   González, "A natural correspondence between quasiconcave functions and fuzzy norms",
   arXiv:2402.01283, https://arxiv.org/abs/2402.01283, DOI:
   https://doi.org/10.1016/j.fss.2022.10.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Fuzzy Norms, Standard Examples, and Fuzzy Continuity

This module formalizes the foundational definitions, examples, separation conditions, and
continuity theory of fuzzy normed linear spaces (FNLS) in the sense of Bag and Samanta from
Sections 1 and 3 of Javier Cabello Sánchez and Daniel Morales González, *A natural correspondence
between quasiconcave functions and fuzzy norms* (`arXiv:2402.01283v1`):

1. **Fuzzy sets and fuzzy norms (`FuzzyNorm`)**: unit-interval-valued fuzzy sets, Bag–Samanta fuzzy
   norms on real or complex vector spaces satisfying `(N1)`–`(N5)`, monotonicity in the scale
   parameter, and the equivalence with real-line fuzzy norms vanishing on `(-∞, 0)`.
2. **Canonical examples (`FuzzyNorm.standard`, `FuzzyNorm.scalarField`)**: the standard fuzzy norm
   `t / (t + ‖x‖)` on any normed space and the step-function fuzzy norm `N_𝕜` on `ℝ` or `ℂ`.
3. **Regularity and separation conditions (`IsN6`, `IsN6Prime`, `IsN7`)**: vanishing near zero
   `(N6)` and its eventual-vanishing characterization, right-continuity at zero `(N6')`, continuity
   and strict monotonicity on `(0, 1)`-levels `(N7)`, and strict separation between `(N6)` and
   `(N7)` witnessed by `scalarField` and `standard`.
4. **Fuzzy convergence and continuity (`TendstoFuzzy`, `FuzzyContinuous`, `SeqFuzzyContinuous`)**:
   equivalence of fuzzy continuity and sequential fuzzy continuity for arbitrary mappings between
   fuzzy normed linear spaces.

## Main declarations

- `FuzzyNorm`, `FuzzyNorm.FuzzySet`, `FuzzyNorm.toUnitInterval`, `FuzzyNorm.mono`.
- `FuzzyNorm.extendReal`, `FuzzyNorm.IsRealFuzzyNorm`, `FuzzyNorm.equivRealFuzzyNorm`,
  `FuzzyNorm.continuous_extendReal_iff`, `FuzzyNorm.continuousAt_extendReal_iff`.
- `FuzzyNorm.standard`, `FuzzyNorm.scalarField`.
- `FuzzyNorm.IsN6`, `FuzzyNorm.isN6_iff_eventually_zero`, `FuzzyNorm.IsN6Prime`,
  `FuzzyNorm.isN6Prime_iff_continuousAt_zero`,
  `FuzzyNorm.isN6Prime_iff_extendReal_continuousAt_zero`, `FuzzyNorm.IsN6.isN6Prime`,
  `FuzzyNorm.IsN7`, `FuzzyNorm.isN7_iff_nnreal`, `FuzzyNorm.IsN7.isN6Prime`.
- `FuzzyNorm.isN6_scalarField`, `FuzzyNorm.not_isN7_scalarField`, `FuzzyNorm.isN7_standard`,
  `FuzzyNorm.not_isN6_standard`.
- `FuzzyNorm.TendstoFuzzy`, `FuzzyNorm.FuzzyContinuousAt`, `FuzzyNorm.FuzzyContinuous`,
  `FuzzyNorm.SeqFuzzyContinuousAt`, `FuzzyNorm.SeqFuzzyContinuous`,
  `FuzzyNorm.fuzzyContinuousAt_iff_seqFuzzyContinuousAt`,
  `FuzzyNorm.fuzzyContinuous_iff_seqFuzzyContinuous`.

## Source correspondence

All references point to `QCfuzzyv2.tex` (`arXiv:2402.01283v1`); declarations reside in
`namespace Papers.arxiv_2402_01283`:

- Definition 1.1 (fuzzy set): `FuzzyNorm.FuzzySet`, `FuzzyNorm.toUnitInterval`.
- Definition 1.2 (fuzzy norm and FNLS): `FuzzyNorm`.
- Remark 1.3 (equivalence with `X × ℝ → [0, 1]` vanishing for `t < 0`):
  `FuzzyNorm.extendReal`, `FuzzyNorm.IsRealFuzzyNorm`, `FuzzyNorm.equivRealFuzzyNorm`.
- Section 1, monotonicity observation (lines 156–159): `FuzzyNorm.mono`.
- Example 1.4 (standard fuzzy norm `N_{‖·‖}`): `FuzzyNorm.standard`.
- Section 3.1, Conditions `(N6)` and `(N7)` (lines 254–258): `FuzzyNorm.IsN6`, `FuzzyNorm.IsN7`,
  `FuzzyNorm.isN7_iff_nnreal`.
- Definition 3.3, Eq. (1) (scalar field fuzzy norm `N_𝕜`): `FuzzyNorm.scalarField`.
- Definitions 3.4 & 3.5, Eq. (2) (fuzzy and sequential fuzzy continuity):
  `FuzzyNorm.TendstoFuzzy`, `FuzzyNorm.FuzzyContinuousAt`, `FuzzyNorm.FuzzyContinuous`,
  `FuzzyNorm.SeqFuzzyContinuousAt`, `FuzzyNorm.SeqFuzzyContinuous`.
- Theorem 3.6 (fuzzy continuity iff sequential fuzzy continuity):
  `FuzzyNorm.fuzzyContinuousAt_iff_seqFuzzyContinuousAt`,
  `FuzzyNorm.fuzzyContinuous_iff_seqFuzzyContinuous`.
- Section 3.2, Condition `(N6')` and Remark 3.12 (lines 434, 481–488): `FuzzyNorm.IsN6Prime`,
  `FuzzyNorm.isN6_iff_eventually_zero`, `FuzzyNorm.IsN6.isN6Prime`, `FuzzyNorm.IsN7.isN6Prime`.
- Section 3.3, separation of `(N6)` and `(N7)` on `N_𝕜` vs `N_{‖·‖}` (lines 499–512):
  `FuzzyNorm.isN6_scalarField`, `FuzzyNorm.not_isN7_scalarField`, `FuzzyNorm.isN7_standard`,
  `FuzzyNorm.not_isN6_standard`.
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2402_01283

/-- A fuzzy norm in the sense of Bag and Samanta on a vector space `X` over `𝕜` (`ℝ` or `ℂ`),
modeled as a membership function `X → ℝ≥0 → ℝ` with values in `[0, 1]` satisfying `(N1)`–`(N5)`. -/
structure FuzzyNorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The underlying membership grade function `X → [0, ∞) → ℝ`. -/
  toFun : X → ℝ≥0 → ℝ
  /-- Membership grades are nonnegative. -/
  nonneg' : ∀ (x : X) (t : ℝ≥0), 0 ≤ toFun x t
  /-- Membership grades are bounded above by `1`. -/
  le_one' : ∀ (x : X) (t : ℝ≥0), toFun x t ≤ 1
  /-- Condition `(N1)`: `N(x, 0) = 0` for every `x ∈ X`. -/
  apply_zero' : ∀ x : X, toFun x 0 = 0
  /-- Condition `(N2)`: `(∀ t > 0, N(x, t) = 1) ↔ x = 0`. -/
  eq_one_iff' : ∀ x : X, (∀ t : ℝ≥0, 0 < t → toFun x t = 1) ↔ x = 0
  /-- Condition `(N3)`: `N(c • x, t) = N(x, t / ‖c‖₊)` for every `c ≠ 0`. -/
  smul' : ∀ (c : 𝕜) (x : X) (t : ℝ≥0), c ≠ 0 → toFun (c • x) t = toFun x (t / ‖c‖₊)
  /-- Condition `(N4)`: `min (N(x, t)) (N(y, s)) ≤ N(x + y, t + s)`. -/
  min_le_add' : ∀ (x y : X) (t s : ℝ≥0),
    min (toFun x t) (toFun y s) ≤ toFun (x + y) (t + s)
  /-- Condition `(N5)`: `lim_{t → ∞} N(x, t) = 1` for every `x ∈ X`. -/
  tendsto_atTop' : ∀ x : X, Filter.Tendsto (toFun x) Filter.atTop (nhds 1)

namespace FuzzyNorm

/-- A fuzzy set in a universe `α`, represented as a membership function `α → unitInterval`. -/
abbrev FuzzySet (α : Type*) := α → unitInterval

section Basic

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Coercion of a `FuzzyNorm` to its underlying function `X → ℝ≥0 → ℝ`. -/
instance instCoeFun : CoeFun (FuzzyNorm 𝕜 X) (fun _ ↦ X → ℝ≥0 → ℝ) where
  coe := toFun

@[simp] lemma coe_mk (f : X → ℝ≥0 → ℝ) (h1 h2 h3 h4 h5 h6 h7) :
    ⇑(FuzzyNorm.mk f h1 h2 h3 h4 h5 h6 h7 : FuzzyNorm 𝕜 X) = f := rfl

lemma mk_apply (f : X → ℝ≥0 → ℝ) (h1 h2 h3 h4 h5 h6 h7) (x : X) (t : ℝ≥0) :
    (FuzzyNorm.mk f h1 h2 h3 h4 h5 h6 h7 : FuzzyNorm 𝕜 X) x t = f x t := rfl

/-- Two fuzzy norms are equal if they agree at every vector and scale parameter. -/
@[ext]
theorem ext {N₁ N₂ : FuzzyNorm 𝕜 X} (h : ∀ (x : X) (t : ℝ≥0), N₁ x t = N₂ x t) : N₁ = N₂ := by
  cases N₁; cases N₂; congr; ext x t; exact h x t

/-- Every fuzzy norm takes nonnegative values. -/
theorem nonneg (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ≥0) : 0 ≤ N x t := N.nonneg' x t

/-- Every fuzzy norm is bounded above by `1`. -/
theorem le_one (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ≥0) : N x t ≤ 1 := N.le_one' x t

/-- Every fuzzy norm takes values in the closed unit interval `[0, 1]`. -/
theorem mem_Icc (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ≥0) : N x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨N.nonneg x t, N.le_one x t⟩

/-- A fuzzy norm `N` viewed as a unit-interval-valued fuzzy set on `X × ℝ≥0`. -/
def toUnitInterval (N : FuzzyNorm 𝕜 X) : FuzzySet (X × ℝ≥0) :=
  fun p ↦ ⟨N p.1 p.2, N.mem_Icc p.1 p.2⟩

lemma toUnitInterval_def (N : FuzzyNorm 𝕜 X) :
    N.toUnitInterval = fun p ↦ ⟨N p.1 p.2, N.mem_Icc p.1 p.2⟩ := rfl

@[simp, grind =] lemma coe_toUnitInterval (N : FuzzyNorm 𝕜 X) (p : X × ℝ≥0) :
    (N.toUnitInterval p : ℝ) = N p.1 p.2 := rfl

/-- Condition `(N1)`: `N(x, 0) = 0` for every `x : X`. -/
@[simp, grind =] theorem apply_zero (N : FuzzyNorm 𝕜 X) (x : X) : N x 0 = 0 := N.apply_zero' x

/-- Condition `(N2)`: `N(x, t) = 1` for all `t > 0` if and only if `x = 0`. -/
theorem eq_one_iff (N : FuzzyNorm 𝕜 X) {x : X} : (∀ t : ℝ≥0, 0 < t → N x t = 1) ↔ x = 0 :=
  N.eq_one_iff' x

/-- At the zero vector, `N(0, t) = 1` for every `t > 0`. -/
theorem zero_apply_of_pos (N : FuzzyNorm 𝕜 X) {t : ℝ≥0} (ht : 0 < t) : N 0 t = 1 :=
  N.eq_one_iff.mpr rfl t ht

/-- For any nonzero vector `x`, there exists `t > 0` with `N(x, t) < 1`. -/
theorem exists_lt_one_of_ne_zero (N : FuzzyNorm 𝕜 X) {x : X} (hx : x ≠ 0) :
    ∃ t : ℝ≥0, 0 < t ∧ N x t < 1 := by
  have hnot : ¬ ∀ t : ℝ≥0, 0 < t → N x t = 1 := mt N.eq_one_iff.mp hx
  push Not at hnot
  obtain ⟨t, ht, hne⟩ := hnot
  exact ⟨t, ht, (N.le_one x t).lt_of_ne hne⟩

/-- If `N(x, t) < 1` at some `t > 0`, then `x ≠ 0`. -/
theorem ne_zero_of_lt_one (N : FuzzyNorm 𝕜 X) {x : X} {t : ℝ≥0} (ht : 0 < t) (h : N x t < 1) :
    x ≠ 0 := by
  rintro rfl
  exact h.ne (N.zero_apply_of_pos ht)

/-- Condition `(N3)`: scaling by a nonzero scalar `c` rescales the parameter `t` by `‖c‖₊⁻¹`. -/
theorem map_smul (N : FuzzyNorm 𝕜 X) {c : 𝕜} (hc : c ≠ 0) (x : X) (t : ℝ≥0) :
    N (c • x) t = N x (t / ‖c‖₊) :=
  N.smul' c x t hc

/-- Scaling by a nonzero real scalar via `algebraMap ℝ 𝕜` rescales `t` by `‖r‖₊⁻¹`. -/
theorem map_ofReal_smul (N : FuzzyNorm 𝕜 X) {r : ℝ} (hr : r ≠ 0) (x : X) (t : ℝ≥0) :
    N ((r : 𝕜) • x) t = N x (t / ‖r‖₊) := by
  have hc : (r : 𝕜) ≠ 0 := by exact_mod_cast hr
  rw [N.map_smul hc]
  congr 2
  ext
  simp

/-- Scaling by a nonzero `r : ℝ≥0` cast to `𝕜` rescales `t` to `t / r`. -/
theorem map_nnreal_smul (N : FuzzyNorm 𝕜 X) {r : ℝ≥0} (hr : r ≠ 0) (x : X) (t : ℝ≥0) :
    N (((r : ℝ) : 𝕜) • x) t = N x (t / r) := by
  have hr' : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
  rw [N.map_ofReal_smul hr']
  simp

/-- For `t > 0`, evaluating `N x t` agrees with evaluating `N` at `((t : ℝ) : 𝕜)⁻¹ • x` and `1`. -/
theorem apply_eq_inv_smul_one (N : FuzzyNorm 𝕜 X) (x : X) {t : ℝ≥0} (ht : 0 < t) :
    N x t = N (((t : ℝ) : 𝕜)⁻¹ • x) 1 := by
  have ht_ne : ((t : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast NNReal.coe_ne_zero.mpr ht.ne'
  rw [N.map_smul (inv_ne_zero ht_ne), nnNorm_inv, div_inv_eq_mul, one_mul]
  congr 1
  ext
  simp

/-- Every fuzzy norm is symmetric under negation: `N(-x, t) = N(x, t)`. -/
@[simp, grind =]
theorem map_neg (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ≥0) : N (-x) t = N x t := by
  have h1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← neg_one_smul 𝕜 x, N.map_smul h1]
  simp

/-- Condition `(N4)`: super-minitivity of `N` under vector and scale addition. -/
theorem min_le_add (N : FuzzyNorm 𝕜 X) (x y : X) (t s : ℝ≥0) :
    min (N x t) (N y s) ≤ N (x + y) (t + s) :=
  N.min_le_add' x y t s

/-- Condition `(N5)`: for every `x : X`, `N(x, t) → 1` as `t → ∞`. -/
theorem tendsto_atTop (N : FuzzyNorm 𝕜 X) (x : X) :
    Filter.Tendsto (N x) Filter.atTop (nhds 1) :=
  N.tendsto_atTop' x

/-- For every fixed vector `x : X`, the function `t ↦ N(x, t)` on `[0, ∞)` is nondecreasing. -/
theorem mono (N : FuzzyNorm 𝕜 X) (x : X) : Monotone (N x) := by
  intro t s hts
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact le_rfl
  · have hpos : 0 < s - t := tsub_pos_of_lt hlt
    have hmin := N.min_le_add 0 x (s - t) t
    rw [zero_add, tsub_add_cancel_of_le hts, N.zero_apply_of_pos hpos,
      min_eq_right (N.le_one x t)] at hmin
    exact hmin

/-! ### Extension to the whole real line -/

/-- Extension of a fuzzy norm `N : X → ℝ≥0 → ℝ` to `X → ℝ → ℝ` by setting `N(x, t) = 0` for
`t < 0` via `Real.toNNReal`. -/
def extendReal (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ) : ℝ := N x t.toNNReal

lemma extendReal_def (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ) :
    N.extendReal x t = N x t.toNNReal := rfl

@[simp, grind =] lemma extendReal_coe (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ≥0) :
    N.extendReal x (t : ℝ) = N x t := by simp [extendReal]

/-- On nonpositive real arguments `t ≤ 0`, `N.extendReal x t` vanishes. -/
theorem extendReal_of_nonpos (N : FuzzyNorm 𝕜 X) (x : X) {t : ℝ} (ht : t ≤ 0) :
    N.extendReal x t = 0 := by rw [extendReal_def, Real.toNNReal_of_nonpos ht, N.apply_zero]

/-- On strictly negative real arguments `t < 0`, `N.extendReal x t` vanishes. -/
theorem extendReal_of_neg (N : FuzzyNorm 𝕜 X) (x : X) {t : ℝ} (ht : t < 0) :
    N.extendReal x t = 0 := N.extendReal_of_nonpos x ht.le

@[simp, grind =] lemma extendReal_zero (N : FuzzyNorm 𝕜 X) (x : X) : N.extendReal x 0 = 0 :=
  N.extendReal_of_nonpos x le_rfl

/-- Every extended fuzzy norm takes nonnegative values on `ℝ`. -/
theorem extendReal_nonneg (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ) : 0 ≤ N.extendReal x t :=
  N.nonneg x t.toNNReal

/-- Every extended fuzzy norm is bounded above by `1` on `ℝ`. -/
theorem extendReal_le_one (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ) : N.extendReal x t ≤ 1 :=
  N.le_one x t.toNNReal

/-- Every extended fuzzy norm takes values in `[0, 1]` on `ℝ`. -/
theorem extendReal_mem_Icc (N : FuzzyNorm 𝕜 X) (x : X) (t : ℝ) :
    N.extendReal x t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨N.extendReal_nonneg x t, N.extendReal_le_one x t⟩

/-- For every fixed `x : X`, the extended function `N.extendReal x : ℝ → ℝ` is nondecreasing. -/
theorem extendReal_mono (N : FuzzyNorm 𝕜 X) (x : X) : Monotone (N.extendReal x) :=
  (N.mono x).comp fun _ _ h ↦ Real.toNNReal_mono h

private lemma continuous_real_toNNReal : Continuous Real.toNNReal :=
  Continuous.subtype_mk (continuous_id.max continuous_const) fun x ↦ le_max_right x 0

/-- The extended map `N.extendReal x : ℝ → ℝ` is continuous at `(t₀ : ℝ)` if and only if
`N x : ℝ≥0 → ℝ` is continuous at `t₀ : ℝ≥0`. -/
theorem continuousAt_extendReal_iff (N : FuzzyNorm 𝕜 X) (x : X) (t₀ : ℝ≥0) :
    ContinuousAt (N.extendReal x) (t₀ : ℝ) ↔ ContinuousAt (N x) t₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := h.comp NNReal.continuous_coe.continuousAt
    simpa [Function.comp_def] using hcomp
  · have hEq : Real.toNNReal (t₀ : ℝ) = t₀ := Real.toNNReal_coe
    exact (hEq ▸ h).comp continuous_real_toNNReal.continuousAt

/-- The extended map `N.extendReal x : ℝ → ℝ` is continuous on `ℝ` if and only if
`N x : ℝ≥0 → ℝ` is continuous on `ℝ≥0`. -/
theorem continuous_extendReal_iff (N : FuzzyNorm 𝕜 X) (x : X) :
    Continuous (N.extendReal x) ↔ Continuous (N x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_real_toNNReal⟩
  simpa [Function.comp_def] using h.comp NNReal.continuous_coe

end Basic

/-- Predicate characterizing real-line fuzzy norms `M : X → ℝ → ℝ`: membership in `[0, 1]`,
vanishing for `t < 0`, and Conditions `(N1)`–`(N5)` on `[0, ∞)`. -/
def IsRealFuzzyNorm (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    (M : X → ℝ → ℝ) : Prop :=
  (∀ (x : X) (t : ℝ), M x t ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ (x : X) {t : ℝ}, t < 0 → M x t = 0) ∧
  (∀ x : X, M x 0 = 0) ∧
  (∀ x : X, (∀ t : ℝ, 0 < t → M x t = 1) ↔ x = 0) ∧
  (∀ (c : 𝕜) (x : X) {t : ℝ}, 0 ≤ t → c ≠ 0 → M (c • x) t = M x (t / ‖c‖)) ∧
  (∀ (x y : X) {t s : ℝ}, 0 ≤ t → 0 ≤ s → min (M x t) (M y s) ≤ M (x + y) (t + s)) ∧
  (∀ x : X, Filter.Tendsto (M x) Filter.atTop (nhds 1))

lemma isRealFuzzyNorm_def (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X]
    (M : X → ℝ → ℝ) :
    IsRealFuzzyNorm 𝕜 M ↔
      (∀ (x : X) (t : ℝ), M x t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (x : X) {t : ℝ}, t < 0 → M x t = 0) ∧
      (∀ x : X, M x 0 = 0) ∧
      (∀ x : X, (∀ t : ℝ, 0 < t → M x t = 1) ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : X) {t : ℝ}, 0 ≤ t → c ≠ 0 → M (c • x) t = M x (t / ‖c‖)) ∧
      (∀ (x y : X) {t s : ℝ}, 0 ≤ t → 0 ≤ s → min (M x t) (M y s) ≤ M (x + y) (t + s)) ∧
      (∀ x : X, Filter.Tendsto (M x) Filter.atTop (nhds 1)) := Iff.rfl

section RealFuzzyNormAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

@[simp, grind =]
lemma isRealFuzzyNorm_iff {M : X → ℝ → ℝ} :
    IsRealFuzzyNorm 𝕜 M ↔
      (∀ (x : X) (t : ℝ), M x t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (x : X) {t : ℝ}, t < 0 → M x t = 0) ∧
      (∀ x : X, M x 0 = 0) ∧
      (∀ x : X, (∀ t : ℝ, 0 < t → M x t = 1) ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : X) {t : ℝ}, 0 ≤ t → c ≠ 0 → M (c • x) t = M x (t / ‖c‖)) ∧
      (∀ (x y : X) {t s : ℝ}, 0 ≤ t → 0 ≤ s → min (M x t) (M y s) ≤ M (x + y) (t + s)) ∧
      (∀ x : X, Filter.Tendsto (M x) Filter.atTop (nhds 1)) := Iff.rfl

/-- For every fuzzy norm `N`, its extension `N.extendReal` satisfies `IsRealFuzzyNorm`. -/
theorem isRealFuzzyNorm_extendReal (N : FuzzyNorm 𝕜 X) :
    IsRealFuzzyNorm 𝕜 N.extendReal := by
  refine ⟨N.extendReal_mem_Icc, fun x _ ht ↦ N.extendReal_of_neg x ht, N.extendReal_zero,
    fun x ↦ ?_, fun c x {t} ht hc ↦ ?_, fun x y {t s} ht hs ↦ ?_, fun x ↦ ?_⟩
  · rw [← N.eq_one_iff]
    refine ⟨fun h s hs ↦ ?_, fun h t ht ↦ ?_⟩
    · simpa using h (s : ℝ) (NNReal.coe_pos.mpr hs)
    · rw [extendReal_def]
      exact h t.toNNReal (Real.toNNReal_pos.mpr ht)
  · rw [extendReal_def, extendReal_def, N.map_smul hc]
    congr 1
    rw [Real.toNNReal_div ht, ← coe_nnNorm, Real.toNNReal_coe]
  · rw [extendReal_def, extendReal_def, extendReal_def, Real.toNNReal_add ht hs]
    exact N.min_le_add x y t.toNNReal s.toNNReal
  · have htop : Filter.Tendsto Real.toNNReal Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun a ha ↦ (Real.le_toNNReal_iff_coe_le
        ((NNReal.coe_nonneg b).trans ha)).mpr ha⟩
    exact (N.tendsto_atTop x).comp htop

end RealFuzzyNormAPI

/-- Canonical bijection between fuzzy norms on `X × [0, ∞)` and real-line fuzzy norms on `X × ℝ`
vanishing for `t < 0`. -/
def equivRealFuzzyNorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    FuzzyNorm 𝕜 X ≃ {M : X → ℝ → ℝ // IsRealFuzzyNorm 𝕜 M} where
  toFun N := ⟨N.extendReal, N.isRealFuzzyNorm_extendReal⟩
  invFun M :=
    { toFun := fun x t ↦ M.1 x (t : ℝ)
      nonneg' := fun x t ↦ (M.2.1 x (t : ℝ)).1
      le_one' := fun x t ↦ (M.2.1 x (t : ℝ)).2
      apply_zero' := fun x ↦ by simpa using M.2.2.2.1 x
      eq_one_iff' := fun x ↦ by
        rw [← M.2.2.2.2.1 x]
        refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ h (t : ℝ) (NNReal.coe_pos.mpr ht)⟩
        simpa [Real.coe_toNNReal t ht.le] using h t.toNNReal (Real.toNNReal_pos.mpr ht)
      smul' := fun c x t hc ↦ by
        simpa [NNReal.coe_div] using M.2.2.2.2.2.1 c x (NNReal.coe_nonneg t) hc
      min_le_add' := fun x y t s ↦ by
        simpa [NNReal.coe_add] using
          M.2.2.2.2.2.2.1 x y (NNReal.coe_nonneg t) (NNReal.coe_nonneg s)
      tendsto_atTop' := fun x ↦
        (M.2.2.2.2.2.2.2 x).comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id) }
  left_inv N := by ext x t; simp
  right_inv M := by
    ext x t
    rcases lt_or_ge t 0 with ht | ht
    · simp [extendReal_def, Real.toNNReal_of_nonpos ht.le, M.2.2.2.1 x, M.2.2.1 x ht]
    · simp [extendReal_def, Real.coe_toNNReal t ht]

section RegularityConditions

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

@[simp, grind =]
lemma equivRealFuzzyNorm_apply (N : FuzzyNorm 𝕜 X) :
    (equivRealFuzzyNorm 𝕜 X N : X → ℝ → ℝ) = N.extendReal := rfl

@[simp, grind =]
lemma equivRealFuzzyNorm_symm_apply (M : {M : X → ℝ → ℝ // IsRealFuzzyNorm 𝕜 M})
    (x : X) (t : ℝ≥0) :
    (equivRealFuzzyNorm 𝕜 X).symm M x t = M.1 x (t : ℝ) := rfl

/-! ### Regularity and separation conditions `(N6)`, `(N6')`, and `(N7)` -/

/-- Condition `(N6)`: if `N(x, t) > 0` for all `t > 0`, then `x = 0`. -/
def IsN6 (N : FuzzyNorm 𝕜 X) : Prop :=
  ∀ x : X, (∀ t : ℝ≥0, 0 < t → 0 < N x t) → x = 0

lemma isN6_def (N : FuzzyNorm 𝕜 X) :
    N.IsN6 ↔ ∀ x : X, (∀ t : ℝ≥0, 0 < t → 0 < N x t) → x = 0 := Iff.rfl

@[simp, grind =]
lemma isN6_iff {N : FuzzyNorm 𝕜 X} :
    N.IsN6 ↔ ∀ x : X, (∀ t : ℝ≥0, 0 < t → 0 < N x t) → x = 0 := Iff.rfl

/-- Condition `(N6)` holds if and only if for every nonzero `x : X`, `N(x, ·)` vanishes identically
on `[0, t₀]` for some `t₀ > 0`. -/
theorem isN6_iff_eventually_zero {N : FuzzyNorm 𝕜 X} :
    N.IsN6 ↔ ∀ x : X, x ≠ 0 → ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t ≤ t₀, N x t = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h x hpos ↦ ?_⟩
  · have hnot : ¬ ∀ t : ℝ≥0, 0 < t → 0 < N x t := mt (h x) hx
    push Not at hnot
    obtain ⟨t₀, ht₀, hle⟩ := hnot
    exact ⟨t₀, ht₀, fun t ht ↦ le_antisymm ((N.mono x ht).trans hle) (N.nonneg x t)⟩
  · by_contra hx
    obtain ⟨t₀, ht₀, hzero⟩ := h x hx
    exact (hpos t₀ ht₀).ne' (hzero t₀ le_rfl)

/-- Condition `(N6')`: for every nonzero `x : X`, `N(x, t) → 0` as `t → 0⁺`. -/
def IsN6Prime (N : FuzzyNorm 𝕜 X) : Prop :=
  ∀ x : X, x ≠ 0 → Filter.Tendsto (N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

lemma isN6Prime_def (N : FuzzyNorm 𝕜 X) :
    N.IsN6Prime ↔ ∀ x : X, x ≠ 0 → Filter.Tendsto (N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

@[simp, grind =]
lemma isN6Prime_iff {N : FuzzyNorm 𝕜 X} :
    N.IsN6Prime ↔ ∀ x : X, x ≠ 0 → Filter.Tendsto (N x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- Condition `(N6')` is equivalent to continuity of `N(x, ·) : ℝ≥0 → ℝ` at `0` for all `x ≠ 0`. -/
theorem isN6Prime_iff_continuousAt_zero {N : FuzzyNorm 𝕜 X} :
    N.IsN6Prime ↔ ∀ x : X, x ≠ 0 → ContinuousAt (N x) 0 := by
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  have huniv : insert (0 : ℝ≥0) (Set.Ioi 0) = Set.univ := by
    ext t
    simp
  rw [← continuousWithinAt_univ, ← huniv, continuousWithinAt_insert_self, ContinuousWithinAt,
    N.apply_zero x]

/-- Condition `(N6')` is equivalent to continuity of `N.extendReal x : ℝ → ℝ` at `0` for all
`x ≠ 0`. -/
theorem isN6Prime_iff_extendReal_continuousAt_zero {N : FuzzyNorm 𝕜 X} :
    N.IsN6Prime ↔ ∀ x : X, x ≠ 0 → ContinuousAt (N.extendReal x) 0 := by
  rw [isN6Prime_iff_continuousAt_zero]
  exact forall_congr' fun x ↦ imp_congr_right fun _ ↦
    (N.continuousAt_extendReal_iff x 0).symm

/-- Condition `(N6)` implies Condition `(N6')`. -/
theorem IsN6.isN6Prime {N : FuzzyNorm 𝕜 X} (h : N.IsN6) : N.IsN6Prime := by
  rw [isN6Prime_iff_continuousAt_zero]
  intro x hx
  obtain ⟨t₀, ht₀, hzero⟩ := isN6_iff_eventually_zero.mp h x hx
  have hev : N x =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Iic_mem_nhds ht₀) fun t ht ↦ hzero t ht
  rw [ContinuousAt, N.apply_zero x]
  exact tendsto_const_nhds.congr' hev.symm

/-- Condition `(N7)`: for every nonzero `x : X`, `N.extendReal x` is continuous on `ℝ` and strictly
increasing on `{t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1}`. -/
def IsN7 (N : FuzzyNorm 𝕜 X) : Prop :=
  ∀ x : X, x ≠ 0 →
    Continuous (N.extendReal x) ∧
      StrictMonoOn (N.extendReal x) {t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1}

lemma isN7_def (N : FuzzyNorm 𝕜 X) :
    N.IsN7 ↔ ∀ x : X, x ≠ 0 →
      Continuous (N.extendReal x) ∧
        StrictMonoOn (N.extendReal x) {t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1} :=
  Iff.rfl

@[simp, grind =]
lemma isN7_iff {N : FuzzyNorm 𝕜 X} :
    N.IsN7 ↔ ∀ x : X, x ≠ 0 →
      Continuous (N.extendReal x) ∧
        StrictMonoOn (N.extendReal x) {t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1} :=
  Iff.rfl

/-- Condition `(N7)` formulated on `ℝ` is equivalent to continuity of `N x` on `ℝ≥0` together with
strict monotonicity on `{t : ℝ≥0 | 0 < N x t ∧ N x t < 1}` for every `x ≠ 0`. -/
theorem isN7_iff_nnreal {N : FuzzyNorm 𝕜 X} :
    N.IsN7 ↔ ∀ x : X, x ≠ 0 →
      Continuous (N x) ∧ StrictMonoOn (N x) {t : ℝ≥0 | 0 < N x t ∧ N x t < 1} := by
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ and_congr (N.continuous_extendReal_iff x) ?_
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
  · have ha' : (a : ℝ) ∈ {t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1} := by
      simpa using ha
    have hb' : (b : ℝ) ∈ {t : ℝ | 0 < N.extendReal x t ∧ N.extendReal x t < 1} := by
      simpa using hb
    simpa using h ha' hb' (NNReal.coe_lt_coe.mpr hab)
  · have ha_pos : 0 < a := by
      by_contra hle
      exact ha.1.ne' (N.extendReal_of_nonpos x (not_lt.mp hle))
    have hb_pos : 0 < b := ha_pos.trans hab
    have hlt : a.toNNReal < b.toNNReal := (Real.toNNReal_lt_toNNReal_iff hb_pos).mpr hab
    exact h ha hb hlt

/-- Condition `(N7)` implies Condition `(N6')`. -/
theorem IsN7.isN6Prime {N : FuzzyNorm 𝕜 X} (h : N.IsN7) : N.IsN6Prime :=
  isN6Prime_iff_extendReal_continuousAt_zero.mpr fun x hx ↦ (h x hx).1.continuousAt

end RegularityConditions

/-! ### Standard fuzzy norm on a normed space and step fuzzy norm on `𝕜` -/

/-- The standard fuzzy norm on a normed space `X` over `𝕜`, defined by `N(x, 0) = 0` and
`N(x, t) = t / (t + ‖x‖)` for `t > 0`. -/
noncomputable def standard (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    FuzzyNorm 𝕜 X where
  toFun x t := if t = 0 then 0 else (t : ℝ) / ((t : ℝ) + ‖x‖)
  nonneg' x t := by
    split_ifs with ht
    · exact le_rfl
    · exact div_nonneg t.2 (add_nonneg t.2 (norm_nonneg x))
  le_one' x t := by
    split_ifs with ht
    · exact zero_le_one
    · have hpos : 0 < (t : ℝ) + ‖x‖ :=
        add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) (norm_nonneg x)
      exact (div_le_one hpos).mpr (le_add_of_nonneg_right (norm_nonneg x))
  apply_zero' _ := by simp
  eq_one_iff' x := by
    refine ⟨fun h ↦ ?_, fun hx t ht ↦ ?_⟩
    · have h1 := h 1 zero_lt_one
      simp only [one_ne_zero, ↓reduceIte, NNReal.coe_one] at h1
      have hpos : (1 : ℝ) + ‖x‖ ≠ 0 := by positivity
      have hnorm : ‖x‖ = 0 := by
        rw [div_eq_one_iff_eq hpos] at h1
        linarith
      exact norm_eq_zero.mp hnorm
    · subst hx
      have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
      simp [ht.ne', ht']
  smul' c x t hc := by
    have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    by_cases ht : t = 0
    · simp [ht]
    · have hdiv_ne : t / ‖c‖₊ ≠ 0 := div_ne_zero ht hc_nn
      simp only [ht, hdiv_ne, ↓reduceIte, norm_smul, NNReal.coe_div, coe_nnNorm]
      field_simp [hc_pos.ne']
  min_le_add' x y t s := by
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, zero_add]
      refine (min_le_left 0 _).trans ?_
      split_ifs <;> positivity
    · by_cases hs : s = 0
      · subst hs
        simp only [ht, ↓reduceIte, add_zero]
        exact (min_le_right _ 0).trans (by positivity)
      · have hts : t + s ≠ 0 := add_ne_zero.mpr (Or.inl ht)
        simp only [ht, hs, hts, ↓reduceIte, NNReal.coe_add]
        have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
        have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
        have hA : 0 < (t : ℝ) + ‖x‖ := add_pos_of_pos_of_nonneg ht_pos (norm_nonneg x)
        have hB : 0 < (s : ℝ) + ‖y‖ := add_pos_of_pos_of_nonneg hs_pos (norm_nonneg y)
        let m := min ((t : ℝ) / ((t : ℝ) + ‖x‖)) ((s : ℝ) / ((s : ℝ) + ‖y‖))
        have hmA : m * ((t : ℝ) + ‖x‖) ≤ (t : ℝ) := (le_div_iff₀ hA).mp (min_le_left _ _)
        have hmB : m * ((s : ℝ) + ‖y‖) ≤ (s : ℝ) := (le_div_iff₀ hB).mp (min_le_right _ _)
        have hmAB : m ≤ ((t : ℝ) + (s : ℝ)) / (((t : ℝ) + ‖x‖) + ((s : ℝ) + ‖y‖)) :=
          (le_div_iff₀ (add_pos hA hB)).mpr (by linarith)
        have htri : (t : ℝ) + (s : ℝ) + ‖x + y‖ ≤ ((t : ℝ) + ‖x‖) + ((s : ℝ) + ‖y‖) := by
          linarith [norm_add_le x y]
        have hC : 0 < (t : ℝ) + (s : ℝ) + ‖x + y‖ := by positivity
        exact hmAB.trans (div_le_div_of_nonneg_left (by positivity) hC htri)
  tendsto_atTop' x := by
    have hcoe : Filter.Tendsto ((↑) : ℝ≥0 → ℝ) Filter.atTop Filter.atTop :=
      NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
    have hlow : Filter.Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) - ‖x‖ / (t : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := ‖x‖)).div_atTop hcoe)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht)
      have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      have hden : 0 < (t : ℝ) + ‖x‖ := add_pos_of_pos_of_nonneg ht_pos (norm_nonneg x)
      simp only [ht0, ↓reduceIte]
      rw [sub_le_iff_le_add, div_add_div _ _ hden.ne' ht_pos.ne', one_le_div (mul_pos hden ht_pos)]
      nlinarith [norm_nonneg x]
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with t ht
      have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht)
      have hden : 0 < (t : ℝ) + ‖x‖ := by
        have : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        positivity
      simp only [ht0, ↓reduceIte]
      exact (div_le_one hden).mpr (le_add_of_nonneg_right (norm_nonneg x))

section StandardAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma standard_def (x : X) (t : ℝ≥0) :
    standard 𝕜 X x t = if t = 0 then 0 else (t : ℝ) / ((t : ℝ) + ‖x‖) := rfl

@[simp, grind =] lemma standard_apply (x : X) (t : ℝ≥0) :
    standard 𝕜 X x t = if t = 0 then 0 else (t : ℝ) / ((t : ℝ) + ‖x‖) := rfl

lemma standard_apply_zero (x : X) : standard 𝕜 X x 0 = 0 :=
  (standard 𝕜 X).apply_zero x

/-- Evaluation of `standard 𝕜 X` for `t > 0`. -/
theorem standard_apply_of_pos (x : X) {t : ℝ≥0} (ht : 0 < t) :
    standard 𝕜 X x t = (t : ℝ) / ((t : ℝ) + ‖x‖) := by
  simp [ht.ne']

/-- Evaluation of `standard 𝕜 X` for `t ≠ 0`. -/
theorem standard_apply_ne_zero (x : X) {t : ℝ≥0} (ht : t ≠ 0) :
    standard 𝕜 X x t = (t : ℝ) / ((t : ℝ) + ‖x‖) := by
  simp [ht]

lemma standard_zero_zero : standard 𝕜 X 0 0 = 0 :=
  (standard 𝕜 X).apply_zero 0

/-- Evaluation of `standard 𝕜 X` at the zero vector for `t > 0`. -/
theorem standard_zero_of_pos {t : ℝ≥0} (ht : 0 < t) : standard 𝕜 X 0 t = 1 :=
  (standard 𝕜 X).zero_apply_of_pos ht

private lemma standard_eq_div (x : X) (t : ℝ≥0) :
    standard 𝕜 X x t = (t : ℝ) / ((t : ℝ) + ‖x‖) := by
  by_cases ht : t = 0
  · subst ht; simp
  · exact standard_apply_ne_zero x ht

end StandardAPI

/-- The standard fuzzy norm on any normed space satisfies Condition `(N7)`. -/
theorem isN7_standard (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (standard 𝕜 X).IsN7 := by
  rw [isN7_iff_nnreal]
  intro x hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfun : standard 𝕜 X x = fun t : ℝ≥0 ↦ (t : ℝ) / ((t : ℝ) + ‖x‖) := by
    ext t
    exact standard_eq_div x t
  rw [hfun]
  refine ⟨NNReal.continuous_coe.div (NNReal.continuous_coe.add continuous_const)
    fun t ↦ by positivity, ?_⟩
  refine StrictMono.strictMonoOn (fun (a b : ℝ≥0) hab ↦ ?_) _
  have hab' : (a : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr hab
  have ha_den : 0 < (a : ℝ) + ‖x‖ := by positivity
  have hb_den : 0 < (b : ℝ) + ‖x‖ := by positivity
  rw [div_lt_div_iff₀ ha_den hb_den]
  nlinarith

/-- The standard fuzzy norm on any normed space satisfies Condition `(N6')`. -/
theorem isN6Prime_standard (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (standard 𝕜 X).IsN6Prime :=
  (isN7_standard 𝕜 X).isN6Prime

/-- On any nontrivial normed space `X`, the standard fuzzy norm fails Condition `(N6)`. -/
theorem not_isN6_standard (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] : ¬ (standard 𝕜 X).IsN6 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine hx (h x fun t ht ↦ ?_)
  rw [standard_apply_of_pos x ht]
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  positivity

/-- The step-function fuzzy norm `N_𝕜` on `𝕜` (`ℝ` or `ℂ`), equal to `0` when `t ≤ ‖x‖` and `1`
when `‖x‖ < t`. -/
noncomputable def scalarField (𝕜 : Type*) [RCLike 𝕜] : FuzzyNorm 𝕜 𝕜 where
  toFun x t := if (t : ℝ) ≤ ‖x‖ then 0 else 1
  nonneg' x t := by split_ifs <;> norm_num
  le_one' x t := by split_ifs <;> norm_num
  apply_zero' x := by simp
  eq_one_iff' x := by
    refine ⟨fun h ↦ ?_, fun hx t ht ↦ ?_⟩
    · by_contra hx
      have hpos : 0 < ‖x‖₊ := nnNorm_pos.mpr hx
      have h1 := h ‖x‖₊ hpos
      simp at h1
    · subst hx
      have ht' : ¬ ((t : ℝ) ≤ 0) := not_le.mpr (NNReal.coe_pos.mpr ht)
      simp [ht']
  smul' c x t hc := by
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    simp only [norm_smul, NNReal.coe_div, coe_nnNorm]
    have hiff : (t : ℝ) ≤ ‖c‖ * ‖x‖ ↔ (t : ℝ) / ‖c‖ ≤ ‖x‖ := by
      rw [div_le_iff₀ hc_pos, mul_comm]
    exact if_congr hiff rfl rfl
  min_le_add' x y t s := by
    by_cases ht : (t : ℝ) ≤ ‖x‖
    · simp only [ht, ↓reduceIte]
      refine (min_le_left 0 _).trans ?_
      split_ifs <;> norm_num
    · by_cases hs : (s : ℝ) ≤ ‖y‖
      · simp only [hs, ↓reduceIte]
        refine (min_le_right _ 0).trans ?_
        split_ifs <;> norm_num
      · have hts : ¬ ((t : ℝ) + (s : ℝ) ≤ ‖x + y‖) := by
          linarith [not_le.mp ht, not_le.mp hs, norm_add_le x y]
        simp [ht, hs, NNReal.coe_add, hts]
  tendsto_atTop' x := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (‖x‖₊ + 1)] with t ht
    have hlt : ¬ ((t : ℝ) ≤ ‖x‖) := by
      have ht' : (‖x‖₊ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
      linarith [coe_nnNorm x]
    simp [hlt]

section ScalarFieldAPI

variable {𝕜 : Type*} [RCLike 𝕜]

lemma scalarField_def (x : 𝕜) (t : ℝ≥0) :
    scalarField 𝕜 x t = if (t : ℝ) ≤ ‖x‖ then 0 else 1 := rfl

@[simp, grind =] lemma scalarField_apply (x : 𝕜) (t : ℝ≥0) :
    scalarField 𝕜 x t = if (t : ℝ) ≤ ‖x‖ then 0 else 1 := rfl

/-- When `(t : ℝ) ≤ ‖x‖`, `scalarField 𝕜 x t = 0`. -/
theorem scalarField_apply_of_le {x : 𝕜} {t : ℝ≥0} (h : (t : ℝ) ≤ ‖x‖) :
    scalarField 𝕜 x t = 0 := by
  simp [h]

/-- When `‖x‖ < (t : ℝ)`, `scalarField 𝕜 x t = 1`. -/
theorem scalarField_apply_of_lt {x : 𝕜} {t : ℝ≥0} (h : ‖x‖ < (t : ℝ)) :
    scalarField 𝕜 x t = 1 := by
  simp [not_le.mpr h]

end ScalarFieldAPI

/-- The step fuzzy norm `scalarField 𝕜` satisfies Condition `(N6)`. -/
theorem isN6_scalarField (𝕜 : Type*) [RCLike 𝕜] : (scalarField 𝕜).IsN6 := by
  intro x hpos
  by_contra hx
  have hlt := hpos ‖x‖₊ (nnNorm_pos.mpr hx)
  rw [scalarField_apply_of_le (le_refl ‖x‖)] at hlt
  exact lt_irrefl 0 hlt

/-- The step fuzzy norm `scalarField 𝕜` satisfies Condition `(N6')`. -/
theorem isN6Prime_scalarField (𝕜 : Type*) [RCLike 𝕜] : (scalarField 𝕜).IsN6Prime :=
  (isN6_scalarField 𝕜).isN6Prime

/-- The step fuzzy norm `scalarField 𝕜` fails Condition `(N7)` because `N_𝕜(1, ·)` jumps from `0`
to `1` at `t = 1`. -/
theorem not_isN7_scalarField (𝕜 : Type*) [RCLike 𝕜] : ¬ (scalarField 𝕜).IsN7 := by
  rw [isN7_iff_nnreal]
  intro h
  have hcont : Continuous (scalarField 𝕜 1) := (h 1 one_ne_zero).1
  have hopen : IsOpen (scalarField 𝕜 1 ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage hcont
  have hmem : (1 : ℝ≥0) ∈ scalarField 𝕜 1 ⁻¹' Set.Iio (1 / 2 : ℝ) := by
    rw [Set.mem_preimage, scalarField_apply_of_le (by simp)]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 1 hmem
  let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hδ : (δ : ℝ) = ε / 2 := rfl
  have hdist : 1 + δ ∈ Metric.ball (1 : ℝ≥0) ε := by
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_add, NNReal.coe_one, hδ, add_sub_cancel_left,
      abs_of_pos (half_pos hε)]
    linarith
  have hval := Set.mem_preimage.mp (hball hdist)
  have hgt : ‖(1 : 𝕜)‖ < ((1 + δ : ℝ≥0) : ℝ) := by
    rw [norm_one, NNReal.coe_add, NNReal.coe_one, hδ]
    linarith
  rw [scalarField_apply_of_lt hgt] at hval
  norm_num at hval

/-! ### Fuzzy convergence, fuzzy continuity, and sequential fuzzy continuity -/

section Continuity

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable {𝕜₁ U 𝕜₂ V : Type*} [RCLike 𝕜₁] [AddCommGroup U] [Module 𝕜₁ U]
  [RCLike 𝕜₂] [AddCommGroup V] [Module 𝕜₂ V]

/-- A sequence `u : ℕ → X` fuzzy-converges to `x₀ : X` with respect to `N` if
`lim_{n → ∞} N(u n - x₀, t) = 1` for every `t > 0`. -/
def TendstoFuzzy (N : FuzzyNorm 𝕜 X) (u : ℕ → X) (x₀ : X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → Filter.Tendsto (fun n ↦ N (u n - x₀) t) Filter.atTop (nhds 1)

lemma tendstoFuzzy_def (N : FuzzyNorm 𝕜 X) (u : ℕ → X) (x₀ : X) :
    N.TendstoFuzzy u x₀ ↔
      ∀ t : ℝ≥0, 0 < t → Filter.Tendsto (fun n ↦ N (u n - x₀) t) Filter.atTop (nhds 1) :=
  Iff.rfl

@[simp, grind =]
lemma tendstoFuzzy_iff {N : FuzzyNorm 𝕜 X} {u : ℕ → X} {x₀ : X} :
    N.TendstoFuzzy u x₀ ↔
      ∀ t : ℝ≥0, 0 < t → Filter.Tendsto (fun n ↦ N (u n - x₀) t) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- Every constant sequence fuzzy-converges to its value. -/
theorem tendstoFuzzy_const (N : FuzzyNorm 𝕜 X) (x₀ : X) :
    N.TendstoFuzzy (fun _ ↦ x₀) x₀ := by
  intro t ht
  simp [N.zero_apply_of_pos ht]

/-- Fuzzy convergence to `0` means `N(u n, t) → 1` for every `t > 0`. -/
theorem tendstoFuzzy_zero_iff (N : FuzzyNorm 𝕜 X) (u : ℕ → X) :
    N.TendstoFuzzy u 0 ↔
      ∀ t : ℝ≥0, 0 < t → Filter.Tendsto (fun n ↦ N (u n) t) Filter.atTop (nhds 1) := by
  simp [TendstoFuzzy]

/-- A sequence `u` fuzzy-converges to `x₀` if and only if `n ↦ u n - x₀` fuzzy-converges to `0`. -/
theorem tendstoFuzzy_sub_zero_iff (N : FuzzyNorm 𝕜 X) (u : ℕ → X) (x₀ : X) :
    N.TendstoFuzzy (fun n ↦ u n - x₀) 0 ↔ N.TendstoFuzzy u x₀ := by
  simp [TendstoFuzzy]

/-- With respect to `scalarField 𝕜`, fuzzy convergence coincides with norm convergence in `𝕜`. -/
theorem tendstoFuzzy_scalarField_iff (u : ℕ → 𝕜) (x₀ : 𝕜) :
    (scalarField 𝕜).TendstoFuzzy u x₀ ↔ Filter.Tendsto u Filter.atTop (nhds x₀) := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h t ht ↦ ?_⟩
  · let t : ℝ≥0 := ⟨ε, hε.le⟩
    have ht : 0 < t := Subtype.mk_lt_mk.mpr hε
    have hev := (h t ht).eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hgt : (0 : ℝ) < scalarField 𝕜 (u n - x₀) t := hN₀ n hn
    rw [dist_eq_norm]
    by_contra hle
    rw [scalarField_apply_of_le (not_lt.mp hle)] at hgt
    exact lt_irrefl 0 hgt
  · obtain ⟨N₀, hN₀⟩ := h (t : ℝ) (NNReal.coe_pos.mpr ht)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    have hlt : ‖u n - x₀‖ < (t : ℝ) := by simpa [dist_eq_norm] using hN₀ n hn
    exact (scalarField_apply_of_lt hlt).symm

/-- With respect to `standard 𝕜 Y` on a normed space `Y`, fuzzy convergence coincides with norm
convergence in `Y`. -/
theorem tendstoFuzzy_standard_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (u : ℕ → Y) (x₀ : Y) :
    (standard 𝕜 Y).TendstoFuzzy u x₀ ↔ Filter.Tendsto u Filter.atTop (nhds x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · have h1 := h 1 zero_lt_one
    simp only [standard_apply_of_pos _ zero_lt_one, NNReal.coe_one] at h1
    have hinv : Filter.Tendsto (fun n ↦ ((1 : ℝ) / (1 + ‖u n - x₀‖))⁻¹ - 1)
        Filter.atTop (nhds (1⁻¹ - 1)) :=
      (h1.inv₀ one_ne_zero).sub tendsto_const_nhds
    rw [inv_one, sub_self] at hinv
    refine hinv.congr fun n ↦ ?_
    have hpos : (1 : ℝ) + ‖u n - x₀‖ ≠ 0 := by positivity
    field_simp [hpos]
    ring
  · simp only [standard_apply_of_pos _ ht]
    have ht_pos : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht.ne'
    have hden : Filter.Tendsto (fun n ↦ (t : ℝ) + ‖u n - x₀‖) Filter.atTop (nhds ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add h
    rw [add_zero] at hden
    rw [← div_self ht_pos]
    exact Filter.Tendsto.div tendsto_const_nhds hden ht_pos

/-- A mapping `T : U → V` between fuzzy normed linear spaces `(U, N₁)` and `(V, N₂)` is fuzzy
continuous at `x₀ : U` if for every `t > 0` and `α ∈ (0, 1)` there exist `s > 0` and `β ∈ (0, 1)`
such that `β < N₁ (x - x₀) s` implies `α < N₂ (T x - T x₀) t`. -/
def FuzzyContinuousAt (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) (x₀ : U) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    ∃ s : ℝ≥0, 0 < s ∧ ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : U, β < N₁ (x - x₀) s → α < N₂ (T x - T x₀) t

lemma fuzzyContinuousAt_def (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) (x₀ : U) :
    FuzzyContinuousAt N₁ N₂ T x₀ ↔
      ∀ t : ℝ≥0, 0 < t → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∃ s : ℝ≥0, 0 < s ∧ ∃ β ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x : U, β < N₁ (x - x₀) s → α < N₂ (T x - T x₀) t :=
  Iff.rfl

@[simp, grind =]
lemma fuzzyContinuousAt_iff {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V} {T : U → V} {x₀ : U} :
    FuzzyContinuousAt N₁ N₂ T x₀ ↔
      ∀ t : ℝ≥0, 0 < t → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∃ s : ℝ≥0, 0 < s ∧ ∃ β ∈ Set.Ioo (0 : ℝ) 1,
          ∀ x : U, β < N₁ (x - x₀) s → α < N₂ (T x - T x₀) t :=
  Iff.rfl

/-- A mapping `T : U → V` between fuzzy normed linear spaces `(U, N₁)` and `(V, N₂)` is fuzzy
continuous if it is fuzzy continuous at every `x₀ : U`. -/
def FuzzyContinuous (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) : Prop :=
  ∀ x₀ : U, FuzzyContinuousAt N₁ N₂ T x₀

lemma fuzzyContinuous_def (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) :
    FuzzyContinuous N₁ N₂ T ↔ ∀ x₀ : U, FuzzyContinuousAt N₁ N₂ T x₀ := Iff.rfl

@[simp, grind =]
lemma fuzzyContinuous_iff {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V} {T : U → V} :
    FuzzyContinuous N₁ N₂ T ↔ ∀ x₀ : U, FuzzyContinuousAt N₁ N₂ T x₀ := Iff.rfl

/-- A mapping `T : U → V` between fuzzy normed linear spaces `(U, N₁)` and `(V, N₂)` is
sequentially fuzzy continuous at `x₀ : U` if for every sequence `u : ℕ → U` fuzzy-converging to
`x₀`, the image sequence `T ∘ u` fuzzy-converges to `T x₀`. -/
def SeqFuzzyContinuousAt (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) (x₀ : U) :
    Prop :=
  ∀ u : ℕ → U, N₁.TendstoFuzzy u x₀ → N₂.TendstoFuzzy (T ∘ u) (T x₀)

lemma seqFuzzyContinuousAt_def (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) (x₀ : U) :
    SeqFuzzyContinuousAt N₁ N₂ T x₀ ↔
      ∀ u : ℕ → U, N₁.TendstoFuzzy u x₀ → N₂.TendstoFuzzy (T ∘ u) (T x₀) :=
  Iff.rfl

@[simp, grind =]
lemma seqFuzzyContinuousAt_iff {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V} {T : U → V} {x₀ : U} :
    SeqFuzzyContinuousAt N₁ N₂ T x₀ ↔
      ∀ u : ℕ → U, N₁.TendstoFuzzy u x₀ → N₂.TendstoFuzzy (T ∘ u) (T x₀) :=
  Iff.rfl

/-- A mapping `T : U → V` between fuzzy normed linear spaces `(U, N₁)` and `(V, N₂)` is
sequentially fuzzy continuous if it is sequentially fuzzy continuous at every `x₀ : U`. -/
def SeqFuzzyContinuous (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) : Prop :=
  ∀ x₀ : U, SeqFuzzyContinuousAt N₁ N₂ T x₀

lemma seqFuzzyContinuous_def (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) (T : U → V) :
    SeqFuzzyContinuous N₁ N₂ T ↔ ∀ x₀ : U, SeqFuzzyContinuousAt N₁ N₂ T x₀ := Iff.rfl

@[simp, grind =]
lemma seqFuzzyContinuous_iff {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V} {T : U → V} :
    SeqFuzzyContinuous N₁ N₂ T ↔ ∀ x₀ : U, SeqFuzzyContinuousAt N₁ N₂ T x₀ := Iff.rfl

/-- Pointwise Bag–Samanta equivalence: a map `T : U → V` between fuzzy normed linear spaces is
fuzzy continuous at `x₀` if and only if it is sequentially fuzzy continuous at `x₀`. -/
theorem fuzzyContinuousAt_iff_seqFuzzyContinuousAt {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V}
    {T : U → V} {x₀ : U} :
    FuzzyContinuousAt N₁ N₂ T x₀ ↔ SeqFuzzyContinuousAt N₁ N₂ T x₀ := by
  refine ⟨fun hfc u hu t ht ↦ ?_, fun hseq ↦ ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun n ↦
      (N₂.le_one (T (u n) - T x₀) t).trans_lt hb⟩
    let α : ℝ := max a (1 / 2)
    have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, max_lt ha (by norm_num)⟩
    obtain ⟨s, hs, β, hβ_mem, himp⟩ := hfc t ht α hα_mem
    filter_upwards [(hu s hs).eventually (Ioi_mem_nhds hβ_mem.2)] with n hn
    exact (le_max_left a (1 / 2)).trans_lt (himp (u n) hn)
  · by_contra hnot
    rw [fuzzyContinuousAt_def] at hnot
    push Not at hnot
    obtain ⟨t, ht, α, hα, hbad⟩ := hnot
    have hex : ∀ n : ℕ, ∃ x : U,
        (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2) < N₁ (x - x₀) (1 / ((n : ℝ≥0) + 1)) ∧
          N₂ (T x - T x₀) t ≤ α := by
      intro n
      have hs_pos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
      have hβ_mem : (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hn2
        have hdiv_pos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith, by linarith⟩
      exact hbad (1 / ((n : ℝ≥0) + 1)) hs_pos ((1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2)) hβ_mem
    choose u hu_gt hu_le using hex
    have hu_conv : N₁.TendstoFuzzy u x₀ := by
      intro r hr
      have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦
          let ⟨N, hN⟩ := exists_nat_gt b
          ⟨N, fun n hn ↦ by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]⟩
      have hlow : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 2))
          Filter.atTop (nhds 1) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun n ↦ N₁.le_one (u n - x₀) r)
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (r : ℝ))
      filter_upwards [Filter.eventually_ge_atTop K] with n hn
      have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
      have hn_pos : 0 < (n : ℝ) + 1 := by positivity
      have hle_scale : 1 / ((n : ℝ≥0) + 1) ≤ r := by
        rw [← NNReal.coe_le_coe]
        simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
        rw [div_le_iff₀ hn_pos]
        have hKn : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hlt : 1 / (r : ℝ) < (n : ℝ) + 1 := hK.trans_le (by linarith)
        linarith [(div_lt_iff₀ hr_pos).mp hlt]
      exact (hu_gt n).le.trans (N₁.mono (u n - x₀) hle_scale)
    have hT_conv := hseq u hu_conv t ht
    have hev := hT_conv.eventually (Ioi_mem_nhds hα.2)
    obtain ⟨n, hn⟩ := hev.exists
    exact not_lt_of_ge (hu_le n) hn

/-- Bag–Samanta Theorem: a mapping `T : U → V` between fuzzy normed linear spaces is fuzzy
continuous if and only if it is sequentially fuzzy continuous. -/
theorem fuzzyContinuous_iff_seqFuzzyContinuous {N₁ : FuzzyNorm 𝕜₁ U} {N₂ : FuzzyNorm 𝕜₂ V}
    {T : U → V} :
    FuzzyContinuous N₁ N₂ T ↔ SeqFuzzyContinuous N₁ N₂ T :=
  forall_congr' fun _ ↦ fuzzyContinuousAt_iff_seqFuzzyContinuousAt

end Continuity

end FuzzyNorm

end Papers.arxiv_2402_01283
