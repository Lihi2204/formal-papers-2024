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

public import Mathlib.Analysis.Convex.Quasiconvex
public import Papers.arxiv_2402_01283.FuzzyNorm

/-!
# Characterization of Fuzzy Norms via Quasiconcave Functions

This module formalizes the natural bijection between Bag–Samanta fuzzy norms and admissible
quasiconcave functions from Section 1 (Definition 1.5), Section 2 (Theorem 2.1), and Section 3
(Remark 3.10 and Section 3.2 superlevel remarks) of Javier Cabello Sánchez and Daniel Morales
González, *A natural correspondence between quasiconcave functions and fuzzy norms*
(`arXiv:2402.01283v1`):

1. **Quasiconcavity characterizations**: equivalence of `QuasiconcaveOn ℝ Set.univ f` with the
   strict open-segment inequality `min (f x) (f y) ≤ f (t • x + (1 - t) • y)` for `0 < t < 1` and
   with convexity of all superlevel sets `{x : X | r ≤ f x}`, together with automatic upper bounds
   at the origin for even quasiconcave functions and ray antitonicity along `[0, ∞)`.
2. **Admissible quasiconcave functions (`AdmissibleQuasiconcave`, `IsAdmissibleQuasiconcave`)**:
   nonnegative quasiconcave functions `f : X → ℝ` satisfying `(A1)`–`(A3)`, automatic upper bound
   `f x ≤ 1`, convex symmetric superlevel sets, and ray antitonicity.
3. **Bijection between `𝒜` and `ℱ` (`admissibleQuasiconcaveEquiv`, `bijective_toFuzzyNorm`)**:
   mutually inverse maps `f ↦ N_f` (`N_f(x, t) = f(t⁻¹ • x)` for `t > 0`, `N_f(x, 0) = 0`) and
   `N ↦ f_N` (`f_N(x) = N(x, 1)`), specialized to `FuzzyNorm.standard` and `FuzzyNorm.scalarField`.
4. **Necessity of nonnegativity (`normComplementFun`)**: `f(x) = 1 - ‖x‖` is concave (hence
   quasiconcave) and satisfies `(A1)`–`(A3)` on every normed space, yet without `0 ≤ f x` its
   induced map `N_f` takes negative values and violates Condition `(N4)` on every nontrivial normed
   space.

## Main declarations

- `FuzzyNorm.quasiconcaveOn_univ_iff_open_segment`,
  `FuzzyNorm.quasiconcaveOn_univ_iff_convex_superlevel`,
  `FuzzyNorm.le_map_zero_of_quasiconcaveOn_of_even`,
  `FuzzyNorm.antitoneOn_smul_Ici_of_quasiconcaveOn_of_le_zero`.
- `FuzzyNorm.IsAdmissibleQuasiconcave`, `FuzzyNorm.AdmissibleQuasiconcave`,
  `FuzzyNorm.AdmissibleQuasiconcave.equivSubtype`,
  `FuzzyNorm.AdmissibleQuasiconcave.toFuzzyNorm`.
- `FuzzyNorm.associatedFun`, `FuzzyNorm.toAdmissibleQuasiconcave`,
  `FuzzyNorm.admissibleQuasiconcaveEquiv`, `FuzzyNorm.bijective_toFuzzyNorm`,
  `FuzzyNorm.subtypeAdmissibleQuasiconcaveEquiv`,
  `FuzzyNorm.toAdmissibleQuasiconcave_standard_apply`,
  `FuzzyNorm.toAdmissibleQuasiconcave_scalarField_apply`.
- `FuzzyNorm.rawFuzzyNormOfFun`, `FuzzyNorm.normComplementFun`,
  `FuzzyNorm.concaveOn_normComplementFun`, `FuzzyNorm.quasiconcaveOn_normComplementFun`,
  `FuzzyNorm.exists_rawFuzzyNormOfFun_normComplementFun_neg`,
  `FuzzyNorm.exists_rawFuzzyNormOfFun_normComplementFun_not_min_le_add`,
  `FuzzyNorm.not_exists_fuzzyNorm_eq_rawFuzzyNormOfFun_normComplementFun`.

## Source correspondence

All references point to `QCfuzzyv2.tex` (`arXiv:2402.01283v1`); declarations reside in
`namespace Papers.arxiv_2402_01283`:

- Definition 1.5 (quasiconcave function on a real or complex linear space, lines 168–173):
  `FuzzyNorm.quasiconcaveOn_univ_iff_open_segment`.
- Section 2, class `𝒜` and Conditions `(A1)`–`(A3)` (lines 180–185):
  `FuzzyNorm.IsAdmissibleQuasiconcave`, `FuzzyNorm.AdmissibleQuasiconcave`.
- Theorem 2.1 (bijective correspondence between `𝒜` and `ℱ`, lines 187–241):
  `FuzzyNorm.AdmissibleQuasiconcave.toFuzzyNorm`, `FuzzyNorm.associatedFun`,
  `FuzzyNorm.toAdmissibleQuasiconcave`, `FuzzyNorm.admissibleQuasiconcaveEquiv`,
  `FuzzyNorm.bijective_toFuzzyNorm`, `FuzzyNorm.subtypeAdmissibleQuasiconcaveEquiv`.
- Remark 3.10 (associated quasiconcave function `f_ℝ` of `N_ℝ`, lines 401–408):
  `FuzzyNorm.toAdmissibleQuasiconcave_scalarField_apply`.
- Section 3.2 (convex symmetric superlevel sets of `f_N`, lines 422–425):
  `FuzzyNorm.quasiconcaveOn_univ_iff_convex_superlevel`,
  `FuzzyNorm.AdmissibleQuasiconcave.convex_superlevel`,
  `FuzzyNorm.AdmissibleQuasiconcave.neg_mem_superlevel`.
-/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2402_01283

namespace FuzzyNorm

/-! ### Quasiconcavity, superlevel convexity, and ray antitonicity -/

section QuasiconcaveBridges

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {f : X → ℝ}

/-- On a real vector space `X`, `QuasiconcaveOn ℝ Set.univ f` is equivalent to the strict
open-segment inequality `min (f x) (f y) ≤ f (t • x + (1 - t) • y)` for all `x, y : X` and
`0 < t < 1`. -/
theorem quasiconcaveOn_univ_iff_open_segment :
    QuasiconcaveOn ℝ Set.univ f ↔
      ∀ x y : X, ∀ t : ℝ, 0 < t → t < 1 → min (f x) (f y) ≤ f (t • x + (1 - t) • y) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨fun ⟨_, h⟩ x y t ht0 ht1 ↦
    h (Set.mem_univ x) (Set.mem_univ y) ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1),
    fun h ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · have hb_eq : b = 1 - a := by linarith
      have ha_lt : a < 1 := by linarith
      rw [hb_eq]
      exact h x y a ha_pos ha_lt

/-- A real-valued function on `X` is quasiconcave on `Set.univ` if and only if every superlevel set
`{x : X | r ≤ f x}` is convex. -/
theorem quasiconcaveOn_univ_iff_convex_superlevel :
    QuasiconcaveOn ℝ Set.univ f ↔ ∀ r : ℝ, Convex ℝ {x : X | r ≤ f x} := by
  refine forall_congr' fun r ↦ ?_
  have hset : {x ∈ (Set.univ : Set X) | r ≤ f x} = {x : X | r ≤ f x} := by ext; simp
  rw [hset]

/-- Every even quasiconcave function on a real vector space attains its global maximum at `0`. -/
theorem le_map_zero_of_quasiconcaveOn_of_even (hf : QuasiconcaveOn ℝ Set.univ f)
    (heven : ∀ x : X, f (-x) = f x) (x : X) : f x ≤ f 0 := by
  have hseg := quasiconcaveOn_univ_iff_open_segment.mp hf x (-x) (1 / 2) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • (-x) = 0 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_neg, add_neg_cancel]
  rw [heven x, min_self, hmid] at hseg
  exact hseg

/-- If `f` is quasiconcave on `X` and bounded above by `f 0`, then `t ↦ f (t • x)` is nonincreasing
on `[0, ∞)` for every `x : X`. -/
theorem antitoneOn_smul_Ici_of_quasiconcaveOn_of_le_zero (hf : QuasiconcaveOn ℝ Set.univ f)
    (h0 : ∀ x : X, f x ≤ f 0) (x : X) : AntitoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 0 := le_antisymm hab ha
    exact le_rfl
  · let θ : ℝ := a / b
    have hθ0 : 0 ≤ θ := div_nonneg ha hb_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hb_pos).mpr hab
    have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (Set.mem_univ (b • x)) (Set.mem_univ 0)
      hθ0 (sub_nonneg.mpr hθ1) (add_sub_cancel θ 1)
    have hsmul : θ • (b • x) + (1 - θ) • (0 : X) = a • x := by
      rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ a hb_pos.ne']
    rw [min_eq_left (h0 (b • x)), hsmul] at hmin
    exact hmin

end QuasiconcaveBridges

/-! ### Admissible quasiconcave functions `𝒜` -/

/-- Predicate characterizing admissible quasiconcave functions `f : X → ℝ` associated to fuzzy
norms on a vector space `X` over `𝕜`: nonnegativity, quasiconcavity, and Conditions `(A1)`–`(A3)`.
-/
def IsAdmissibleQuasiconcave (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Module 𝕜 X] (f : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ f x) ∧
  QuasiconcaveOn ℝ Set.univ f ∧
  f 0 = 1 ∧
  (∀ x : X, (∀ t : ℝ, f (t • x) = 1) → x = 0) ∧
  (∀ x : X, Filter.Tendsto (fun t : ℝ ↦ f (t • x)) (nhds 0) (nhds 1)) ∧
  (∀ (c : 𝕜) (x : X), f (c • x) = f (‖c‖ • x))

lemma isAdmissibleQuasiconcave_def (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [Module ℝ X] [Module 𝕜 X] (f : X → ℝ) :
    IsAdmissibleQuasiconcave 𝕜 f ↔
      (∀ x : X, 0 ≤ f x) ∧
      QuasiconcaveOn ℝ Set.univ f ∧
      f 0 = 1 ∧
      (∀ x : X, (∀ t : ℝ, f (t • x) = 1) → x = 0) ∧
      (∀ x : X, Filter.Tendsto (fun t : ℝ ↦ f (t • x)) (nhds 0) (nhds 1)) ∧
      (∀ (c : 𝕜) (x : X), f (c • x) = f (‖c‖ • x)) := Iff.rfl

@[simp, grind =]
lemma isAdmissibleQuasiconcave_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X]
    [Module 𝕜 X] {f : X → ℝ} :
    IsAdmissibleQuasiconcave 𝕜 f ↔
      (∀ x : X, 0 ≤ f x) ∧
      QuasiconcaveOn ℝ Set.univ f ∧
      f 0 = 1 ∧
      (∀ x : X, (∀ t : ℝ, f (t • x) = 1) → x = 0) ∧
      (∀ x : X, Filter.Tendsto (fun t : ℝ ↦ f (t • x)) (nhds 0) (nhds 1)) ∧
      (∀ (c : 𝕜) (x : X), f (c • x) = f (‖c‖ • x)) := Iff.rfl

/-- An admissible quasiconcave function in the class `𝒜` on a vector space `X` over `𝕜` (`ℝ` or
`ℂ`), i.e., a nonnegative quasiconcave function `f : X → ℝ` satisfying `(A1)`–`(A3)`. -/
structure AdmissibleQuasiconcave (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module ℝ X]
    [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X] where
  /-- The underlying function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Membership grades are nonnegative (`0 ≤ f x`). -/
  nonneg' : ∀ x : X, 0 ≤ toFun x
  /-- `f` is quasiconcave on `X`. -/
  quasiconcaveOn' : QuasiconcaveOn ℝ Set.univ toFun
  /-- Condition `(A1)` at the origin: `f(0) = 1`. -/
  map_zero' : toFun 0 = 1
  /-- Condition `(A1)` ray separation: if `f(t • x) = 1` for all `t : ℝ`, then `x = 0`. -/
  eq_zero_of_forall_smul' : ∀ x : X, (∀ t : ℝ, toFun (t • x) = 1) → x = 0
  /-- Condition `(A2)`: `lim_{t → 0} f(t • x) = 1` for every `x ∈ X`. -/
  tendsto_zero' : ∀ x : X, Filter.Tendsto (fun t : ℝ ↦ toFun (t • x)) (nhds 0) (nhds 1)
  /-- Condition `(A3)`: `f(c • x) = f(‖c‖ • x)` for all `c ∈ 𝕜` and `x ∈ X`. -/
  map_smul_eq_norm_smul' : ∀ (c : 𝕜) (x : X), toFun (c • x) = toFun (‖c‖ • x)

section AdmissibleAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]

namespace AdmissibleQuasiconcave

/-- Coercion of an `AdmissibleQuasiconcave` element to its underlying function `X → ℝ`. -/
instance instCoeFun : CoeFun (AdmissibleQuasiconcave 𝕜 X) (fun _ ↦ X → ℝ) where
  coe := toFun

@[simp] lemma coe_mk (f : X → ℝ) (h1 h2 h3 h4 h5 h6) :
    ⇑(AdmissibleQuasiconcave.mk f h1 h2 h3 h4 h5 h6 : AdmissibleQuasiconcave 𝕜 X) = f := rfl

lemma mk_apply (f : X → ℝ) (h1 h2 h3 h4 h5 h6) (x : X) :
    (AdmissibleQuasiconcave.mk f h1 h2 h3 h4 h5 h6 : AdmissibleQuasiconcave 𝕜 X) x = f x := rfl

/-- Two admissible quasiconcave functions are equal if they agree pointwise on `X`. -/
@[ext]
theorem ext {f₁ f₂ : AdmissibleQuasiconcave 𝕜 X} (h : ∀ x : X, f₁ x = f₂ x) : f₁ = f₂ := by
  cases f₁; cases f₂; congr; ext x; exact h x

/-- Every admissible quasiconcave function takes nonnegative values. -/
theorem nonneg (f : AdmissibleQuasiconcave 𝕜 X) (x : X) : 0 ≤ f x := f.nonneg' x

/-- Every admissible quasiconcave function is quasiconcave on `Set.univ`. -/
theorem quasiconcaveOn (f : AdmissibleQuasiconcave 𝕜 X) : QuasiconcaveOn ℝ Set.univ f :=
  f.quasiconcaveOn'

/-- Condition `(A1)` at the origin: `f 0 = 1`. -/
@[simp, grind =] theorem map_zero (f : AdmissibleQuasiconcave 𝕜 X) : f 0 = 1 := f.map_zero'

/-- Condition `(A1)` ray separation: if `f (t • x) = 1` for every `t : ℝ`, then `x = 0`. -/
theorem eq_zero_of_forall_smul (f : AdmissibleQuasiconcave 𝕜 X) {x : X}
    (h : ∀ t : ℝ, f (t • x) = 1) : x = 0 :=
  f.eq_zero_of_forall_smul' x h

/-- Condition `(A2)`: `f (t • x) → 1` as `t → 0` in `ℝ`. -/
theorem tendsto_zero (f : AdmissibleQuasiconcave 𝕜 X) (x : X) :
    Filter.Tendsto (fun t : ℝ ↦ f (t • x)) (nhds 0) (nhds 1) :=
  f.tendsto_zero' x

/-- Condition `(A3)` with real scalar action: `f (c • x) = f (‖c‖ • x)`. -/
theorem map_smul_eq_norm_smul (f : AdmissibleQuasiconcave 𝕜 X) (c : 𝕜) (x : X) :
    f (c • x) = f (‖c‖ • x) :=
  f.map_smul_eq_norm_smul' c x

/-- Condition `(A3)` with `𝕜`-scalar action: `f (c • x) = f ((‖c‖ : 𝕜) • x)`. -/
theorem map_smul_eq_coe_norm_smul (f : AdmissibleQuasiconcave 𝕜 X) (c : 𝕜) (x : X) :
    f (c • x) = f ((‖c‖ : 𝕜) • x) := by
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖c‖ x, f.map_smul_eq_norm_smul]

/-- Real-scalar radial symmetry: `f (r • x) = f (|r| • x)` for all `r : ℝ` and `x : X`. -/
theorem map_real_smul_eq_abs_smul (f : AdmissibleQuasiconcave 𝕜 X) (r : ℝ) (x : X) :
    f (r • x) = f (|r| • x) := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r x, f.map_smul_eq_norm_smul, RCLike.norm_ofReal]

/-- Every admissible quasiconcave function is symmetric: `f (-x) = f x`. -/
@[simp, grind =] theorem map_neg (f : AdmissibleQuasiconcave 𝕜 X) (x : X) : f (-x) = f x := by
  rw [← neg_one_smul ℝ x, f.map_real_smul_eq_abs_smul]
  simp

/-- Automatic upper bound: every admissible quasiconcave function satisfies `f x ≤ 1`. -/
theorem le_one (f : AdmissibleQuasiconcave 𝕜 X) (x : X) : f x ≤ 1 :=
  (le_map_zero_of_quasiconcaveOn_of_even f.quasiconcaveOn f.map_neg x).trans_eq f.map_zero

/-- Every admissible quasiconcave function takes values in `[0, 1]`. -/
theorem mem_Icc (f : AdmissibleQuasiconcave 𝕜 X) (x : X) : f x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨f.nonneg x, f.le_one x⟩

/-- For every nonzero vector `x : X`, there exists `t > 0` in `ℝ` such that `f (t • x) < 1`. -/
theorem exists_smul_lt_one_of_ne_zero (f : AdmissibleQuasiconcave 𝕜 X) {x : X} (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ f (t • x) < 1 := by
  have hnot : ¬ ∀ s : ℝ, f (s • x) = 1 := mt f.eq_zero_of_forall_smul hx
  push Not at hnot
  obtain ⟨s, hs_ne⟩ := hnot
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs_ne
  refine ⟨|s|, abs_pos.mpr hs0, ?_⟩
  rw [← f.map_real_smul_eq_abs_smul s x]
  exact (f.le_one (s • x)).lt_of_ne hs_ne

/-- Along every ray `t ↦ t • x`, an admissible quasiconcave function is nonincreasing on `[0, ∞)`.
-/
theorem antitoneOn_smul_Ici (f : AdmissibleQuasiconcave 𝕜 X) (x : X) :
    AntitoneOn (fun t : ℝ ↦ f (t • x)) (Set.Ici 0) :=
  antitoneOn_smul_Ici_of_quasiconcaveOn_of_le_zero f.quasiconcaveOn
    (fun y ↦ (f.le_one y).trans_eq f.map_zero.symm) x

/-- Every superlevel set `{x : X | r ≤ f x}` of an admissible quasiconcave function is convex. -/
theorem convex_superlevel (f : AdmissibleQuasiconcave 𝕜 X) (r : ℝ) :
    Convex ℝ {x : X | r ≤ f x} :=
  quasiconcaveOn_univ_iff_convex_superlevel.mp f.quasiconcaveOn r

/-- Every superlevel set `{x : X | r ≤ f x}` of an admissible quasiconcave function is centrally
symmetric (`x ∈ S → -x ∈ S`). -/
theorem neg_mem_superlevel (f : AdmissibleQuasiconcave 𝕜 X) {r : ℝ} {x : X}
    (hx : x ∈ {y : X | r ≤ f y}) : -x ∈ {y : X | r ≤ f y} := by
  simpa using hx

/-- Every `f : AdmissibleQuasiconcave 𝕜 X` satisfies `IsAdmissibleQuasiconcave 𝕜 f`. -/
theorem isAdmissibleQuasiconcave (f : AdmissibleQuasiconcave 𝕜 X) :
    IsAdmissibleQuasiconcave 𝕜 f :=
  ⟨f.nonneg, f.quasiconcaveOn, f.map_zero, fun _ ↦ f.eq_zero_of_forall_smul, f.tendsto_zero,
    f.map_smul_eq_norm_smul⟩

/-- Canonical equivalence between bundled `AdmissibleQuasiconcave 𝕜 X` and the subtype
`{f : X → ℝ // IsAdmissibleQuasiconcave 𝕜 f}`. -/
def equivSubtype : AdmissibleQuasiconcave 𝕜 X ≃ {f : X → ℝ // IsAdmissibleQuasiconcave 𝕜 f} where
  toFun f := ⟨f, f.isAdmissibleQuasiconcave⟩
  invFun f :=
    { toFun := f.1
      nonneg' := f.2.1
      quasiconcaveOn' := f.2.2.1
      map_zero' := f.2.2.2.1
      eq_zero_of_forall_smul' := f.2.2.2.2.1
      tendsto_zero' := f.2.2.2.2.2.1
      map_smul_eq_norm_smul' := f.2.2.2.2.2.2 }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

@[simp, grind =] lemma coe_equivSubtype_apply (f : AdmissibleQuasiconcave 𝕜 X) :
    (equivSubtype f : X → ℝ) = ⇑f := rfl

@[simp, grind =] lemma equivSubtype_symm_apply (f : {g : X → ℝ // IsAdmissibleQuasiconcave 𝕜 g})
    (x : X) : (equivSubtype (𝕜 := 𝕜) (X := X)).symm f x = f.1 x := rfl

end AdmissibleQuasiconcave

end AdmissibleAPI

/-! ### Bijection between admissible quasiconcave functions and fuzzy norms -/

/-- The raw two-variable formula `N_f(x, t) = f(t⁻¹ • x)` for `t ≠ 0` and `0` for `t = 0`
assigning a candidate fuzzy norm to any function `f : X → ℝ`. -/
noncomputable def rawFuzzyNormOfFun {X : Type*} [SMul ℝ X] (f : X → ℝ) (x : X) (t : ℝ≥0) : ℝ :=
  if t = 0 then 0 else f ((t : ℝ)⁻¹ • x)

lemma rawFuzzyNormOfFun_def {X : Type*} [SMul ℝ X] (f : X → ℝ) (x : X) (t : ℝ≥0) :
    rawFuzzyNormOfFun f x t = if t = 0 then 0 else f ((t : ℝ)⁻¹ • x) := rfl

@[simp, grind =] lemma rawFuzzyNormOfFun_apply {X : Type*} [SMul ℝ X] (f : X → ℝ) (x : X)
    (t : ℝ≥0) : rawFuzzyNormOfFun f x t = if t = 0 then 0 else f ((t : ℝ)⁻¹ • x) := rfl

namespace AdmissibleQuasiconcave

section ToFuzzyNorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- The fuzzy norm `N_f` induced by an admissible quasiconcave function `f`, given by
`N_f(x, 0) = 0` and `N_f(x, t) = f(t⁻¹ • x)` for `t ≠ 0`. -/
noncomputable def toFuzzyNorm (f : AdmissibleQuasiconcave 𝕜 X) : FuzzyNorm 𝕜 X where
  toFun := rawFuzzyNormOfFun f
  nonneg' x t := by
    rw [rawFuzzyNormOfFun_def]
    split_ifs
    · exact le_rfl
    · exact f.nonneg _
  le_one' x t := by
    rw [rawFuzzyNormOfFun_def]
    split_ifs
    · exact zero_le_one
    · exact f.le_one _
  apply_zero' _ := by simp
  eq_one_iff' x := by
    refine ⟨fun h ↦ ?_, fun hx t ht ↦ ?_⟩
    · by_contra hx
      obtain ⟨s, hs_pos, hs_lt⟩ := f.exists_smul_lt_one_of_ne_zero hx
      let t : ℝ≥0 := ⟨s⁻¹, inv_nonneg.mpr hs_pos.le⟩
      have ht_coe : (t : ℝ) = s⁻¹ := rfl
      have ht_pos : 0 < t := Subtype.mk_lt_mk.mpr (inv_pos.mpr hs_pos)
      have h1 := h t ht_pos
      simp only [rawFuzzyNormOfFun_apply, ht_pos.ne', ↓reduceIte] at h1
      rw [ht_coe, inv_inv] at h1
      exact hs_lt.ne h1
    · subst hx
      simp [ht.ne']
  smul' c x t hc := by
    have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
    by_cases ht : t = 0
    · simp [ht]
    · have hdiv : t / ‖c‖₊ ≠ 0 := div_ne_zero ht hc_nn
      have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      simp only [rawFuzzyNormOfFun_apply, ht, hdiv, ↓reduceIte, NNReal.coe_div, coe_nnNorm, inv_div]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (t : ℝ)⁻¹ (c • x), smul_smul,
        f.map_smul_eq_norm_smul]
      congr 2
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ht_pos), inv_mul_eq_div]
  min_le_add' x y t s := by
    by_cases ht : t = 0
    · subst ht
      simp only [rawFuzzyNormOfFun_apply, ↓reduceIte, zero_add]
      rw [min_eq_left (by split_ifs; exacts [le_rfl, f.nonneg _])]
      split_ifs
      · exact le_rfl
      · exact f.nonneg _
    · by_cases hs : s = 0
      · subst hs
        simp only [rawFuzzyNormOfFun_apply, ht, ↓reduceIte, add_zero]
        exact (min_le_right _ 0).trans (f.nonneg _)
      · have hts : t + s ≠ 0 := add_ne_zero.mpr (Or.inl ht)
        have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
        have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
        have hsum_pos : 0 < (t : ℝ) + (s : ℝ) := add_pos ht_pos hs_pos
        simp only [rawFuzzyNormOfFun_apply, ht, hs, hts, ↓reduceIte, NNReal.coe_add]
        let θ : ℝ := (t : ℝ) / ((t : ℝ) + (s : ℝ))
        have hθ0 : 0 < θ := div_pos ht_pos hsum_pos
        have hθ1 : θ < 1 := (div_lt_one hsum_pos).mpr (lt_add_of_pos_right _ hs_pos)
        have h1θ : 1 - θ = (s : ℝ) / ((t : ℝ) + (s : ℝ)) := by
          dsimp only [θ]
          field_simp [hsum_pos.ne']
          ring
        have hseg := quasiconcaveOn_univ_iff_open_segment.mp f.quasiconcaveOn
          ((t : ℝ)⁻¹ • x) ((s : ℝ)⁻¹ • y) θ hθ0 hθ1
        have hc1 : θ * (t : ℝ)⁻¹ = ((t : ℝ) + (s : ℝ))⁻¹ := by
          dsimp only [θ]; field_simp [ht_pos.ne', hsum_pos.ne']
        have hc2 : (1 - θ) * (s : ℝ)⁻¹ = ((t : ℝ) + (s : ℝ))⁻¹ := by
          rw [h1θ]; field_simp [hs_pos.ne', hsum_pos.ne']
        have hcomb : θ • ((t : ℝ)⁻¹ • x) + (1 - θ) • ((s : ℝ)⁻¹ • y) =
            ((t : ℝ) + (s : ℝ))⁻¹ • (x + y) := by
          rw [smul_smul, smul_smul, hc1, hc2, ← smul_add]
        rwa [hcomb] at hseg
  tendsto_atTop' x := by
    have hcoe : Filter.Tendsto ((↑) : ℝ≥0 → ℝ) Filter.atTop Filter.atTop :=
      NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
    have hinv : Filter.Tendsto (fun t : ℝ≥0 ↦ ((t : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hcoe
    have hcomp : Filter.Tendsto (fun t : ℝ≥0 ↦ f ((t : ℝ)⁻¹ • x)) Filter.atTop (nhds 1) :=
      (f.tendsto_zero x).comp hinv
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht)
    simp [ht0]

lemma toFuzzyNorm_def (f : AdmissibleQuasiconcave 𝕜 X) (x : X) (t : ℝ≥0) :
    f.toFuzzyNorm x t = if t = 0 then 0 else f ((t : ℝ)⁻¹ • x) := rfl

@[simp, grind =] lemma toFuzzyNorm_apply (f : AdmissibleQuasiconcave 𝕜 X) (x : X) (t : ℝ≥0) :
    f.toFuzzyNorm x t = if t = 0 then 0 else f ((t : ℝ)⁻¹ • x) := rfl

lemma toFuzzyNorm_apply_zero (f : AdmissibleQuasiconcave 𝕜 X) (x : X) :
    f.toFuzzyNorm x 0 = 0 := f.toFuzzyNorm.apply_zero x

/-- Evaluation of `f.toFuzzyNorm` at `t > 0`. -/
theorem toFuzzyNorm_apply_of_pos (f : AdmissibleQuasiconcave 𝕜 X) (x : X) {t : ℝ≥0} (ht : 0 < t) :
    f.toFuzzyNorm x t = f ((t : ℝ)⁻¹ • x) := by simp [ht.ne']

/-- Evaluation of `f.toFuzzyNorm` at `t ≠ 0`. -/
theorem toFuzzyNorm_apply_ne_zero (f : AdmissibleQuasiconcave 𝕜 X) (x : X) {t : ℝ≥0} (ht : t ≠ 0) :
    f.toFuzzyNorm x t = f ((t : ℝ)⁻¹ • x) := by simp [ht]

end ToFuzzyNorm

end AdmissibleQuasiconcave

section AssociatedFun

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- The function `f_N : X → ℝ` associated to a fuzzy norm `N`, defined by `f_N(x) = N(x, 1)`. -/
def associatedFun (N : FuzzyNorm 𝕜 X) (x : X) : ℝ := N x 1

lemma associatedFun_def (N : FuzzyNorm 𝕜 X) (x : X) : N.associatedFun x = N x 1 := rfl

@[simp, grind =] lemma associatedFun_apply (N : FuzzyNorm 𝕜 X) (x : X) :
    N.associatedFun x = N x 1 := rfl

/-- At the origin, `N.associatedFun 0 = 1`. -/
theorem associatedFun_zero (N : FuzzyNorm 𝕜 X) : N.associatedFun 0 = 1 :=
  N.zero_apply_of_pos zero_lt_one

/-- Symmetry of `N.associatedFun`: `N.associatedFun (-x) = N.associatedFun x`. -/
theorem associatedFun_neg (N : FuzzyNorm 𝕜 X) (x : X) :
    N.associatedFun (-x) = N.associatedFun x := by simp

/-- Every `N.associatedFun` takes nonnegative values. -/
theorem associatedFun_nonneg (N : FuzzyNorm 𝕜 X) (x : X) : 0 ≤ N.associatedFun x :=
  N.nonneg x 1

/-- Every `N.associatedFun` is bounded above by `1`. -/
theorem associatedFun_le_one (N : FuzzyNorm 𝕜 X) (x : X) : N.associatedFun x ≤ 1 :=
  N.le_one x 1

/-- Recovering `N(x, t)` for `t > 0` from `N.associatedFun` via `(((t : ℝ) : 𝕜)⁻¹) • x`. -/
theorem apply_of_pos_eq_associatedFun (N : FuzzyNorm 𝕜 X) (x : X) {t : ℝ≥0} (ht : 0 < t) :
    N x t = N.associatedFun (((t : ℝ) : 𝕜)⁻¹ • x) :=
  N.apply_eq_inv_smul_one x ht

end AssociatedFun

section ToAdmissible

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]

/-- The admissible quasiconcave function `f_N ∈ 𝒜` associated to a fuzzy norm `N ∈ ℱ`, defined by
`f_N(x) = N(x, 1)`. -/
def toAdmissibleQuasiconcave (N : FuzzyNorm 𝕜 X) : AdmissibleQuasiconcave 𝕜 X where
  toFun := N.associatedFun
  nonneg' x := N.nonneg x 1
  quasiconcaveOn' := by
    rw [quasiconcaveOn_univ_iff_open_segment]
    intro x y t ht0 ht1
    let t' : ℝ≥0 := ⟨t, ht0.le⟩
    let s' : ℝ≥0 := ⟨1 - t, (sub_pos.mpr ht1).le⟩
    have ht'_ne : t' ≠ 0 := ne_of_gt (Subtype.mk_lt_mk.mpr ht0)
    have hs'_ne : s' ≠ 0 := ne_of_gt (Subtype.mk_lt_mk.mpr (sub_pos.mpr ht1))
    have hsum : t' + s' = 1 := by
      ext
      change t + (1 - t) = 1
      ring
    have hmin := N.min_le_add (t • x) ((1 - t) • y) t' s'
    have htx : N (t • x) t' = N x 1 := by
      have heq : t • x = (((t' : ℝ) : 𝕜)) • x := RCLike.real_smul_eq_coe_smul (K := 𝕜) t x
      rw [heq, N.map_nnreal_smul ht'_ne x t', div_self ht'_ne]
    have hsy : N ((1 - t) • y) s' = N y 1 := by
      have heq : (1 - t) • y = (((s' : ℝ) : 𝕜)) • y :=
        RCLike.real_smul_eq_coe_smul (K := 𝕜) (1 - t) y
      rw [heq, N.map_nnreal_smul hs'_ne y s', div_self hs'_ne]
    rw [htx, hsy, hsum] at hmin
    exact hmin
  map_zero' := N.zero_apply_of_pos zero_lt_one
  eq_zero_of_forall_smul' x h := by
    refine N.eq_one_iff.mp fun t ht ↦ ?_
    rw [N.apply_of_pos_eq_associatedFun x ht, ← RCLike.ofReal_inv,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact h (t : ℝ)⁻¹
  tendsto_zero' x := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((N.tendsto_atTop x).eventually hU)
    let B : ℝ≥0 := max M 1
    have hB_pos : 0 < (B : ℝ) := by
      have : (1 : ℝ≥0) ≤ B := le_max_right M 1
      exact zero_lt_one.trans_le (by exact_mod_cast this)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr hB_pos)) ?_
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [associatedFun_apply, zero_smul, N.zero_apply_of_pos zero_lt_one]
      exact mem_of_mem_nhds hU
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hB_lt : (B : ℝ) < 1 / |t| := (lt_one_div hB_pos habs_pos).mpr ht
      have hM_le : M ≤ 1 / ‖t‖₊ := by
        refine (le_max_left M 1).trans ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
        exact hB_lt.le
      rw [associatedFun_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜) t x,
        N.map_ofReal_smul ht0 x 1]
      exact hM (1 / ‖t‖₊) hM_le
  map_smul_eq_norm_smul' c x := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hnorm_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      rw [associatedFun_apply, associatedFun_apply, N.map_smul hc x 1,
        RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖c‖ x, N.map_ofReal_smul hnorm_ne x 1, nnNorm_norm]

lemma toAdmissibleQuasiconcave_def (N : FuzzyNorm 𝕜 X) (x : X) :
    N.toAdmissibleQuasiconcave x = N x 1 := rfl

@[simp, grind =] lemma toAdmissibleQuasiconcave_apply (N : FuzzyNorm 𝕜 X) (x : X) :
    N.toAdmissibleQuasiconcave x = N x 1 := rfl

/-- Recovering `N(x, t)` for `t > 0` from `N.toAdmissibleQuasiconcave` via `(t : ℝ)⁻¹ • x`. -/
theorem apply_of_pos_eq_toAdmissibleQuasiconcave (N : FuzzyNorm 𝕜 X) (x : X) {t : ℝ≥0}
    (ht : 0 < t) : N x t = N.toAdmissibleQuasiconcave ((t : ℝ)⁻¹ • x) := by
  rw [toAdmissibleQuasiconcave_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.ofReal_inv,
    ← N.apply_eq_inv_smul_one x ht]

end ToAdmissible

/-- Canonical bijection between admissible quasiconcave functions `AdmissibleQuasiconcave 𝕜 X` and
fuzzy norms `FuzzyNorm 𝕜 X`. -/
noncomputable def admissibleQuasiconcaveEquiv (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X] :
    AdmissibleQuasiconcave 𝕜 X ≃ FuzzyNorm 𝕜 X where
  toFun := AdmissibleQuasiconcave.toFuzzyNorm
  invFun := toAdmissibleQuasiconcave
  left_inv f := by ext x; simp
  right_inv N := by
    ext x t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · simp
    · rw [AdmissibleQuasiconcave.toFuzzyNorm_apply_of_pos _ x ht,
        N.apply_of_pos_eq_toAdmissibleQuasiconcave x ht]

section EquivAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module ℝ X] [Module 𝕜 X] [IsScalarTower ℝ 𝕜 X]

@[simp, grind =] lemma admissibleQuasiconcaveEquiv_apply (f : AdmissibleQuasiconcave 𝕜 X) :
    admissibleQuasiconcaveEquiv 𝕜 X f = f.toFuzzyNorm := rfl

@[simp, grind =] lemma admissibleQuasiconcaveEquiv_symm_apply (N : FuzzyNorm 𝕜 X) :
    (admissibleQuasiconcaveEquiv 𝕜 X).symm N = N.toAdmissibleQuasiconcave := rfl

/-- The map `f ↦ N_f` from `AdmissibleQuasiconcave 𝕜 X` to `FuzzyNorm 𝕜 X` is bijective. -/
theorem bijective_toFuzzyNorm :
    Function.Bijective (AdmissibleQuasiconcave.toFuzzyNorm (𝕜 := 𝕜) (X := X)) :=
  (admissibleQuasiconcaveEquiv 𝕜 X).bijective

/-- Subtype form of the bijection between `{f : X → ℝ // IsAdmissibleQuasiconcave 𝕜 f}` and
`FuzzyNorm 𝕜 X`. -/
noncomputable def subtypeAdmissibleQuasiconcaveEquiv :
    {f : X → ℝ // IsAdmissibleQuasiconcave 𝕜 f} ≃ FuzzyNorm 𝕜 X :=
  AdmissibleQuasiconcave.equivSubtype.symm.trans (admissibleQuasiconcaveEquiv 𝕜 X)

@[simp, grind =] lemma subtypeAdmissibleQuasiconcaveEquiv_apply
    (f : {g : X → ℝ // IsAdmissibleQuasiconcave 𝕜 g}) (x : X) (t : ℝ≥0) :
    subtypeAdmissibleQuasiconcaveEquiv f x t = rawFuzzyNormOfFun f.1 x t := rfl

@[simp, grind =] lemma coe_subtypeAdmissibleQuasiconcaveEquiv_symm_apply (N : FuzzyNorm 𝕜 X)
    (x : X) : (subtypeAdmissibleQuasiconcaveEquiv.symm N : X → ℝ) x = N x 1 := rfl

end EquivAPI

section ConcreteExamples

/-- The admissible quasiconcave function associated to the standard fuzzy norm on a normed space
evaluates to `1 / (1 + ‖x‖)`. -/
theorem toAdmissibleQuasiconcave_standard_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (x : X) :
    (standard 𝕜 X).toAdmissibleQuasiconcave x = 1 / (1 + ‖x‖) := by
  simp [one_div]

/-- The admissible quasiconcave function `f_𝕜` associated to `scalarField 𝕜` evaluates to `0` when
`1 ≤ ‖x‖` and `1` when `‖x‖ < 1`. -/
theorem toAdmissibleQuasiconcave_scalarField_apply {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (scalarField 𝕜).toAdmissibleQuasiconcave x = if 1 ≤ ‖x‖ then 0 else 1 := by
  rw [toAdmissibleQuasiconcave_apply, scalarField_apply, NNReal.coe_one]

end ConcreteExamples

/-! ### Necessity of nonnegativity (`f(x) = 1 - ‖x‖` counterexample) -/

/-- The function `f(x) = 1 - ‖x‖` on a seminormed group, witnessing that quasiconcavity together
with Conditions `(A1)`–`(A3)` does not imply `0 ≤ f x` or yield a valid fuzzy norm without an
explicit nonnegativity requirement. -/
def normComplementFun (X : Type*) [SeminormedAddCommGroup X] (x : X) : ℝ := 1 - ‖x‖

lemma normComplementFun_def (X : Type*) [SeminormedAddCommGroup X] (x : X) :
    normComplementFun X x = 1 - ‖x‖ := rfl

@[simp, grind =] lemma normComplementFun_apply {X : Type*} [SeminormedAddCommGroup X] (x : X) :
    normComplementFun X x = 1 - ‖x‖ := rfl

/-- Condition `(A1)` at the origin for `normComplementFun`: `normComplementFun X 0 = 1`. -/
theorem normComplementFun_zero (X : Type*) [SeminormedAddCommGroup X] :
    normComplementFun X 0 = 1 := by simp

section NormComplementProperties

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- On any real seminormed space `X`, `normComplementFun X` is concave on `Set.univ`. -/
theorem concaveOn_normComplementFun : ConcaveOn ℝ Set.univ (normComplementFun X) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, normComplementFun_apply]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  nlinarith

/-- On any real seminormed space `X`, `normComplementFun X` is quasiconcave on `Set.univ`. -/
theorem quasiconcaveOn_normComplementFun : QuasiconcaveOn ℝ Set.univ (normComplementFun X) :=
  concaveOn_normComplementFun.quasiconcaveOn

/-- Condition `(A2)` for `normComplementFun`: `normComplementFun X (t • x) → 1` as `t → 0`. -/
theorem tendsto_normComplementFun_smul_zero (x : X) :
    Filter.Tendsto (fun t : ℝ ↦ normComplementFun X (t • x)) (nhds 0) (nhds 1) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 : ℝ) - |t| * ‖x‖) :=
    continuous_const.sub (continuous_abs.mul continuous_const)
  have h0 : (1 : ℝ) - |(0 : ℝ)| * ‖x‖ = 1 := by simp
  have htend := h0 ▸ hcont.continuousAt.tendsto
  refine htend.congr fun t ↦ ?_
  simp [norm_smul]

end NormComplementProperties

/-- Condition `(A1)` ray separation for `normComplementFun` on a normed space: if
`normComplementFun X (t • x) = 1` for all `t : ℝ`, then `x = 0`. -/
theorem eq_zero_of_forall_normComplementFun_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (x : X) (h : ∀ t : ℝ, normComplementFun X (t • x) = 1) : x = 0 := by
  have h1 := h 1
  simp only [one_smul, normComplementFun_apply, sub_eq_self, norm_eq_zero] at h1
  exact h1

/-- Condition `(A3)` for `normComplementFun`: `normComplementFun X (c • x) =
normComplementFun X (‖c‖ • x)` for all `c ∈ 𝕜` and `x ∈ X`. -/
theorem normComplementFun_smul_eq_norm_smul {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] (c : 𝕜) (x : X) :
    normComplementFun X (c • x) = normComplementFun X (‖c‖ • x) := by
  simp [norm_smul]

section NormComplementCounterexample

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- On any nontrivial normed space `X`, the induced map `rawFuzzyNormOfFun (normComplementFun X)`
takes a strictly negative value at `t = 1` (hence leaves `[0, 1]`). -/
theorem exists_rawFuzzyNormOfFun_normComplementFun_neg :
    ∃ x : X, rawFuzzyNormOfFun (normComplementFun X) x 1 < 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨(2 / ‖v‖) • v, ?_⟩
  simp only [rawFuzzyNormOfFun_apply, one_ne_zero, ↓reduceIte, NNReal.coe_one, inv_one, one_smul,
    normComplementFun_apply, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hv_pos.le),
    div_mul_cancel₀ _ hv_pos.ne']
  norm_num

/-- On any nontrivial normed space `X`, the induced map `rawFuzzyNormOfFun (normComplementFun X)`
violates Condition `(N4)` (`min (N_f x t) (N_f y s) ≤ N_f (x + y) (t + s)`). -/
theorem exists_rawFuzzyNormOfFun_normComplementFun_not_min_le_add :
    ∃ (x y : X) (t s : ℝ≥0),
      rawFuzzyNormOfFun (normComplementFun X) (x + y) (t + s) <
        min (rawFuzzyNormOfFun (normComplementFun X) x t)
          (rawFuzzyNormOfFun (normComplementFun X) y s) := by
  obtain ⟨x, hx⟩ := exists_rawFuzzyNormOfFun_normComplementFun_neg (X := X)
  refine ⟨x, 0, 0, 1, ?_⟩
  simpa using hx

/-- On any nontrivial normed `𝕜`-space `X`, `rawFuzzyNormOfFun (normComplementFun X)` cannot be
represented by any `FuzzyNorm 𝕜 X`. -/
theorem not_exists_fuzzyNorm_eq_rawFuzzyNormOfFun_normComplementFun {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 X] :
    ¬ ∃ N : FuzzyNorm 𝕜 X, ∀ (x : X) (t : ℝ≥0),
      N x t = rawFuzzyNormOfFun (normComplementFun X) x t := by
  rintro ⟨N, hN⟩
  obtain ⟨x, hx⟩ := exists_rawFuzzyNormOfFun_normComplementFun_neg (X := X)
  exact not_lt_of_ge (N.nonneg x 1) ((hN x 1).trans_lt hx)

end NormComplementCounterexample

/-- Concrete evaluation on `X = ℝ`: at `x = 2` and `t = 1`, `rawFuzzyNormOfFun` applied to
`normComplementFun ℝ` equals `-1 ∉ [0, 1]` and violates Condition `(N4)` at `(2, 0, 0, 1)`. -/
theorem rawFuzzyNormOfFun_normComplementFun_real_two :
    rawFuzzyNormOfFun (normComplementFun ℝ) 2 1 = -1 ∧
      rawFuzzyNormOfFun (normComplementFun ℝ) 2 1 ∉ Set.Icc (0 : ℝ) 1 ∧
      rawFuzzyNormOfFun (normComplementFun ℝ) ((2 : ℝ) + 0) (0 + 1) <
        min (rawFuzzyNormOfFun (normComplementFun ℝ) 2 0)
          (rawFuzzyNormOfFun (normComplementFun ℝ) 0 1) := by
  norm_num [rawFuzzyNormOfFun_apply, normComplementFun_apply]

end FuzzyNorm

end Papers.arxiv_2402_01283
