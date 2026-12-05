module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Mercuri, "Formalising the local
   compactness of the adele ring", arXiv:2405.19270 (v1), https://arxiv.org/abs/2405.19270, DOI:
   https://doi.org/10.46298/afm.14840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Analysis.Real.Cardinality

/-!
# Valuations, Equivalence, Places, and Abstract Completions

Formalization of Section 2 ("Preliminaries") of Salvatore Mercuri, *Formalising the local
compactness of the adele ring* (`arXiv:2405.19270v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19270.mulValuationOfAddValuation`,
  `Papers.arxiv_2405_19270.absValOfDiscreteValuation`,
  `Papers.arxiv_2405_19270.absValOfAddValuation`, and
  `Papers.arxiv_2405_19270.isNonarchimedean_absValOfAddValuation`: multiplicative valuations and
  non-Archimedean real absolute values built from discrete additive valuations.
* `Papers.arxiv_2405_19270.ratPadicAddValuation`,
  `Papers.arxiv_2405_19270.absValOfAddValuation_ratPadicAddValuation`, and
  `Papers.arxiv_2405_19270.mulValuationOfAddValuation_ratPadicAddValuation`: additive `p`-adic
  valuation on `ℚ` and compatibility with `Rat.AbsoluteValue.padic` and `Rat.padicValuation`.
* `Papers.arxiv_2405_19270.absVal_isEquiv_iff_exists_rpow`,
  `Papers.arxiv_2405_19270.withAbsUniformEquivOfIsEquiv`,
  `Papers.arxiv_2405_19270.withAbsHomeomorphOfIsEquiv`,
  `Papers.arxiv_2405_19270.absVal_isEquiv_iff_uniformSpace_comap_eq`,
  `Papers.arxiv_2405_19270.completionRingEquivOfIsEquiv`,
  `Papers.arxiv_2405_19270.completionHomeomorphOfIsEquiv`,
  `Papers.arxiv_2405_19270.discreteValuation_isEquiv_iff_exists_rpow`,
  `Papers.arxiv_2405_19270.discreteValuation_isEquiv_iff_uniformSpace_eq`,
  `Papers.arxiv_2405_19270.valuationCompletionRingEquivOfIsEquiv`, and
  `Papers.arxiv_2405_19270.finitePlace_mk_eq_iff_valuation_isEquiv`: positive-power equivalence,
  equality of induced uniformities, completion topological ring isomorphisms, and finite places.
* `Papers.arxiv_2405_19270.adicAddValuation`,
  `Papers.arxiv_2405_19270.adicAddValuation_algebraMap_of_ne_zero`,
  `Papers.arxiv_2405_19270.adicAddValuation_div`, and
  `Papers.arxiv_2405_19270.mulValuationOfAddValuation_adicAddValuation`: additive `𝔭`-adic
  valuation on the fraction field of a Dedekind domain.
* `Papers.arxiv_2405_19270.not_nonempty_uniformEquiv_discrete_rat_real`,
  `Papers.arxiv_2405_19270.abstractCompletion_uniformContinuous_counterexample`,
  `Papers.arxiv_2405_19270.not_isUniformInducing_discrete_rat_cast_real`,
  `Papers.arxiv_2405_19270.ratRealCompletionRingEquiv`,
  `Papers.arxiv_2405_19270.ratRealCompletionIsometryEquiv`, and
  `Papers.arxiv_2405_19270.closure_intCast_padic_eq_mulValuation_le_one`: abstract completion
  uniqueness counterexample and completions of `ℚ` at `∞` and `p`.

## Source correspondence

* `sections/preliminaries.tex` (Section 2.1): Definitions 2.1, 2.2, 2.4, 2.6, 2.7, and L35–85.
* `sections/preliminaries.tex` (Section 2.2): Definition 2.9 (L93–97).
* `sections/preliminaries.tex` (Section 2.3): Definition 2.10, Theorem 2.11, and L112–131.

## Formalization notes

* In `sections/preliminaries.tex:112-116` (Definition 2.10 and Theorem 2.11), the prose states the
  map condition on an abstract completion `(Y, ι : X → Y)` as `UniformContinuous ι`, whereas
  `[BCM20]` and Mathlib's `AbstractCompletion` require `IsUniformInducing ι`. Equipping `ℚ` with
  the discrete uniformity `⊥`, both `id : ℚ → (ℚ, ⊥)` and `Rat.cast : ℚ → ℝ` have dense range,
  uniform continuity, and complete separated targets, yet `¬ Nonempty (@UniformEquiv ℚ ℝ ⊥ _)`.
-/

public section

namespace Papers.arxiv_2405_19270

open WithZero
open scoped NNReal NumberField Topology Uniformity

section DiscreteValuations

private def withTopToMulInt : WithTop ℤ → ℤᵐ⁰
  | ⊤ => 0
  | (m : ℤ) => exp (-m)

private lemma withTopToMulInt_antitone : Antitone withTopToMulInt := fun w₁ w₂ h => by
  cases w₁ using WithTop.recTopCoe <;> cases w₂ using WithTop.recTopCoe
  · exact le_rfl
  · exact absurd h (by simp)
  · exact zero_le
  · exact exp_le_exp.mpr (neg_le_neg (WithTop.coe_le_coe.mp h))

/-- Multiplicative valuation `Valuation R ℤᵐ⁰` built from `a : AddValuation R (WithTop ℤ)`. -/
def mulValuationOfAddValuation {R : Type*} [Ring R]
    (a : AddValuation R (WithTop ℤ)) : Valuation R ℤᵐ⁰ where
  toFun x := withTopToMulInt (a x)
  map_zero' := by rw [a.map_zero]; rfl
  map_one' := by rw [a.map_one]; rfl
  map_mul' x y := by
    rw [a.map_mul]; cases a x using WithTop.recTopCoe <;> cases a y using WithTop.recTopCoe <;>
      simp [withTopToMulInt, ← WithTop.coe_add, exp_add, mul_comm]
  map_add_le_max' x y :=
    (withTopToMulInt_antitone (a.map_add x y)).trans_eq withTopToMulInt_antitone.map_min

/-- Evaluating `mulValuationOfAddValuation a` at `0` yields `0`. -/
theorem mulValuationOfAddValuation_zero {R : Type*} [Ring R] (a : AddValuation R (WithTop ℤ)) :
    mulValuationOfAddValuation a 0 = 0 := map_zero (mulValuationOfAddValuation a)

/-- When `a x = (m : WithTop ℤ)`, `mulValuationOfAddValuation a x` equals `WithZero.exp (-m)`. -/
theorem mulValuationOfAddValuation_of_coe {R : Type*} [Ring R]
    (a : AddValuation R (WithTop ℤ)) {x : R} {m : ℤ} (hx : a x = m) :
    mulValuationOfAddValuation a x = exp (-m) := by
  change withTopToMulInt (a x) = exp (-m); rw [hx]; rfl

/-- For nonzero `x : K`, `mulValuationOfAddValuation a x` equals `exp (-(a x).untop _)`. -/
theorem mulValuationOfAddValuation_ne_zero {K : Type*} [Field K]
    (a : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    mulValuationOfAddValuation a x = exp (-((a x).untop (a.ne_top_iff.mpr hx))) :=
  mulValuationOfAddValuation_of_coe a (WithTop.coe_untop (a x) (a.ne_top_iff.mpr hx)).symm

section FieldValuations

variable {K : Type*} [Field K]

/-- Real non-Archimedean absolute value obtained from `v : Valuation K ℤᵐ⁰` at base `c > 1`. -/
noncomputable def absValOfDiscreteValuation (v : Valuation K ℤᵐ⁰) {c : ℝ≥0} (hc1 : 1 < c) :
    AbsoluteValue K ℝ where
  toFun x := (WithZeroMulInt.toNNReal (ne_zero_of_lt hc1) (v x) : ℝ)
  map_mul' x y := by simp
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := by
    rw [NNReal.coe_eq_zero]
    exact ⟨fun h => by_contra fun hx =>
      WithZeroMulInt.toNNReal_ne_zero (ne_zero_of_lt hc1) (v.ne_zero_iff.mpr hx) h,
      fun hx => by simp [hx]⟩
  add_le' x y := by
    have hmono := (WithZeroMulInt.toNNReal_strictMono hc1).monotone
    have hmax := (hmono (v.map_add x y)).trans_eq hmono.map_max
    exact mod_cast hmax.trans (max_le_add_of_nonneg (by positivity) (by positivity))

@[simp]
theorem absValOfDiscreteValuation_apply (v : Valuation K ℤᵐ⁰) {c : ℝ≥0} (hc1 : 1 < c) (x : K) :
    absValOfDiscreteValuation v hc1 x =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hc1) (v x) : ℝ) := by rfl

/-- The absolute value `absValOfDiscreteValuation v hc1` satisfies the ultrametric inequality. -/
theorem isNonarchimedean_absValOfDiscreteValuation (v : Valuation K ℤᵐ⁰)
    {c : ℝ≥0} (hc1 : 1 < c) : IsNonarchimedean (absValOfDiscreteValuation v hc1) := fun x y => by
  have hmono := (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  exact mod_cast (hmono (v.map_add x y)).trans_eq hmono.map_max

/-- Non-Archimedean absolute value `|x|_a = c ^ (-a(x))` built from `a` and real base `c > 1`. -/
noncomputable def absValOfAddValuation (a : AddValuation K (WithTop ℤ)) {c : ℝ} (hc : 1 < c) :
    AbsoluteValue K ℝ :=
  absValOfDiscreteValuation (mulValuationOfAddValuation a) ((Real.lt_toNNReal_iff_coe_lt).mpr hc)

/-- Evaluating `absValOfAddValuation a hc` at `0` yields `0`. -/
theorem absValOfAddValuation_zero (a : AddValuation K (WithTop ℤ)) {c : ℝ} (hc : 1 < c) :
    absValOfAddValuation a hc 0 = 0 := map_zero (absValOfAddValuation a hc)

/-- When `a x = (m : WithTop ℤ)`, `absValOfAddValuation a hc x` evaluates to `c ^ (-m)`. -/
theorem absValOfAddValuation_of_coe (a : AddValuation K (WithTop ℤ)) {c : ℝ} (hc : 1 < c)
    {x : K} {m : ℤ} (hx : a x = m) : absValOfAddValuation a hc x = c ^ (-m) := by
  rw [absValOfAddValuation, absValOfDiscreteValuation_apply, mulValuationOfAddValuation_of_coe a hx,
    WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero, log_exp, NNReal.coe_zpow,
    Real.coe_toNNReal c (zero_lt_one.trans hc).le]

/-- For nonzero `x : K`, `absValOfAddValuation a hc x` equals `c ^ (-(a x).untop _)`. -/
theorem absValOfAddValuation_ne_zero (a : AddValuation K (WithTop ℤ)) {c : ℝ} (hc : 1 < c)
    {x : K} (hx : x ≠ 0) :
    absValOfAddValuation a hc x = c ^ (-((a x).untop (a.ne_top_iff.mpr hx))) :=
  absValOfAddValuation_of_coe a hc (WithTop.coe_untop (a x) (a.ne_top_iff.mpr hx)).symm

/-- The absolute value `absValOfAddValuation a hc` satisfies the ultrametric inequality. -/
theorem isNonarchimedean_absValOfAddValuation (a : AddValuation K (WithTop ℤ))
    {c : ℝ} (hc : 1 < c) : IsNonarchimedean (absValOfAddValuation a hc) :=
  isNonarchimedean_absValOfDiscreteValuation (mulValuationOfAddValuation a)
    ((Real.lt_toNNReal_iff_coe_lt).mpr hc)

/-- At base `c > 1`, `absValOfAddValuation a` equals `toNNReal ∘ mulValuationOfAddValuation a`. -/
theorem absValOfAddValuation_eq_toNNReal_mulValuation (a : AddValuation K (WithTop ℤ))
    {c : ℝ≥0} (hc1 : 1 < c) (x : K) :
    absValOfAddValuation a (show (1 : ℝ) < c from mod_cast hc1) x =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hc1) (mulValuationOfAddValuation a x) : ℝ) := by
  have htc : Real.toNNReal (c : ℝ) = c := Real.toNNReal_coe
  simp only [absValOfAddValuation, absValOfDiscreteValuation_apply, htc]

end FieldValuations

section RatPadic

variable (p : ℕ) [Fact p.Prime]

/-- Discrete additive `p`-adic valuation on `ℚ`, sending `0 ↦ ⊤` and `x ≠ 0` to `padicValRat`. -/
noncomputable def ratPadicAddValuation : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.of (fun x : ℚ => if x = 0 then ⊤ else (padicValRat p x : WithTop ℤ))
    (by simp) (by simp)
    (fun x y => by
      by_cases hxy : x + y = 0; · simp [hxy]
      by_cases hx : x = 0; · simp [hx]
      by_cases hy : y = 0; · simp [hy]
      simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact padicValRat.min_le_padicValRat_add hxy)
    (fun x y => by
      by_cases hx : x = 0; · simp [hx]
      by_cases hy : y = 0; · simp [hy]
      simp [hx, hy, mul_ne_zero hx hy, ← WithTop.coe_add, padicValRat.mul hx hy])

@[simp]
theorem ratPadicAddValuation_of_ne_zero {x : ℚ} (hx : x ≠ 0) :
    ratPadicAddValuation p x = (padicValRat p x : WithTop ℤ) := by
  simp [ratPadicAddValuation, hx]

/-- On nonzero integers `a, b`, `ratPadicAddValuation p (a / b)` is `padicValInt` difference. -/
theorem ratPadicAddValuation_div (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ratPadicAddValuation p ((a : ℚ) / (b : ℚ)) =
      ((padicValInt p a - padicValInt p b : ℤ) : WithTop ℤ) := by
  rw [ratPadicAddValuation_of_ne_zero p (div_ne_zero (Int.cast_ne_zero.mpr ha)
    (Int.cast_ne_zero.mpr hb)), padicValRat.div (Int.cast_ne_zero.mpr ha)
    (Int.cast_ne_zero.mpr hb), padicValRat.of_int, padicValRat.of_int]

/-- `absValOfAddValuation (ratPadicAddValuation p)` at base `p` gives `Rat.AbsoluteValue.padic`. -/
theorem absValOfAddValuation_ratPadicAddValuation :
    absValOfAddValuation (ratPadicAddValuation p)
        (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt) = Rat.AbsoluteValue.padic p := by
  ext x; rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [absValOfAddValuation_of_coe _ _ (ratPadicAddValuation_of_ne_zero p hx),
    Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hx,
    Rat.cast_zpow, Rat.cast_natCast]

/-- `mulValuationOfAddValuation (ratPadicAddValuation p)` recovers `Rat.padicValuation p`. -/
theorem mulValuationOfAddValuation_ratPadicAddValuation :
    mulValuationOfAddValuation (ratPadicAddValuation p) = Rat.padicValuation p := by
  ext x; rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [mulValuationOfAddValuation_of_coe _ (ratPadicAddValuation_of_ne_zero p hx)]
  simp [Rat.padicValuation, hx]

/-- A nonzero rational `x : ℚ` satisfies `Rat.padicValuation p x = 1` iff `padicValRat p x = 0`. -/
theorem ratPadicValuation_eq_one_iff_padicValRat_eq_zero {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = 1 ↔ padicValRat p x = 0 := by
  rw [← mulValuationOfAddValuation_ratPadicAddValuation p,
    mulValuationOfAddValuation_of_coe _ (ratPadicAddValuation_of_ne_zero p hx),
    exp_eq_one, neg_eq_zero]

/-- A rational `x : ℚ` satisfies `Rat.padicValuation p x ≤ 1` iff `0 ≤ ratPadicAddValuation p x`. -/
theorem ratPadicValuation_le_one_iff_ratPadicAddValuation_nonneg (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ (0 : WithTop ℤ) ≤ ratPadicAddValuation p x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [← mulValuationOfAddValuation_ratPadicAddValuation p,
    mulValuationOfAddValuation_of_coe _ (ratPadicAddValuation_of_ne_zero p hx),
    ratPadicAddValuation_of_ne_zero p hx,
    ← exp_zero, exp_le_exp, neg_nonpos, ← WithTop.coe_zero, WithTop.coe_le_coe]

/-- For nonzero `x : ℚ`, `Rat.padicValuation p x ≤ 1` iff `0 ≤ padicValRat p x`. -/
theorem ratPadicValuation_le_one_iff_padicValRat_nonneg {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x ≤ 1 ↔ 0 ≤ padicValRat p x := by
  rw [ratPadicValuation_le_one_iff_ratPadicAddValuation_nonneg p x,
    ratPadicAddValuation_of_ne_zero p hx, ← WithTop.coe_zero, WithTop.coe_le_coe]

end RatPadic

end DiscreteValuations

section Equivalence

variable {K : Type*} [Field K]

/-- Two real absolute values `v₁, v₂` on `K` are equivalent iff `∃ α > 0, ∀ x, v₁ x = v₂ x ^ α`. -/
theorem absVal_isEquiv_iff_exists_rpow (v₁ v₂ : AbsoluteValue K ℝ) :
    v₁.IsEquiv v₂ ↔ ∃ α : ℝ, 0 < α ∧ ∀ x : K, v₁ x = v₂ x ^ α := by
  rw [show v₁.IsEquiv v₂ ↔ v₂.IsEquiv v₁ from ⟨AbsoluteValue.IsEquiv.symm,
    AbsoluteValue.IsEquiv.symm⟩, AbsoluteValue.isEquiv_iff_exists_rpow_eq]
  simp_rw [funext_iff, eq_comm]

/-- Uniform equivalence `WithAbs v₁ ≃ᵤ WithAbs v₂` induced by equivalent absolute values. -/
noncomputable def withAbsUniformEquivOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ} (h : v₁.IsEquiv v₂) :
    WithAbs v₁ ≃ᵤ WithAbs v₂ where
  toEquiv := (WithAbs.congr v₁ v₂ (.refl K)).toEquiv
  uniformContinuous_toFun :=
    uniformContinuous_of_continuousAt_zero (WithAbs.congr v₁ v₂ (.refl K)).toAddMonoidHom
      h.isEmbedding_equivWithAbs.continuous.continuousAt
  uniformContinuous_invFun :=
    uniformContinuous_of_continuousAt_zero (WithAbs.congr v₂ v₁ (.refl K)).toAddMonoidHom
      h.symm.isEmbedding_equivWithAbs.continuous.continuousAt

/-- Homeomorphism `WithAbs v₁ ≃ₜ WithAbs v₂` induced by equivalent absolute values. -/
noncomputable def withAbsHomeomorphOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ} (h : v₁.IsEquiv v₂) :
    WithAbs v₁ ≃ₜ WithAbs v₂ := (withAbsUniformEquivOfIsEquiv h).toHomeomorph

@[simp]
theorem withAbsUniformEquivOfIsEquiv_apply {v₁ v₂ : AbsoluteValue K ℝ}
    (h : v₁.IsEquiv v₂) (x : WithAbs v₁) :
    withAbsUniformEquivOfIsEquiv h x = WithAbs.congr v₁ v₂ (.refl K) x := by rfl

@[simp]
theorem withAbsHomeomorphOfIsEquiv_apply {v₁ v₂ : AbsoluteValue K ℝ}
    (h : v₁.IsEquiv v₂) (x : WithAbs v₁) :
    withAbsHomeomorphOfIsEquiv h x = WithAbs.congr v₁ v₂ (.refl K) x := by rfl

/-- Two real absolute values on `K` are equivalent iff they induce the same pullback uniformity. -/
theorem absVal_isEquiv_iff_uniformSpace_comap_eq (v₁ v₂ : AbsoluteValue K ℝ) :
    v₁.IsEquiv v₂ ↔
      UniformSpace.comap (WithAbs.toAbs v₁) (inferInstance : UniformSpace (WithAbs v₁)) =
        UniformSpace.comap (WithAbs.toAbs v₂) (inferInstance : UniformSpace (WithAbs v₂)) := by
  let u₁ : UniformSpace (WithAbs v₁) := inferInstance
  let u₂ : UniformSpace (WithAbs v₂) := inferInstance
  refine ⟨fun h => ?_, fun hu => ?_⟩
  · have heq : (WithAbs.toAbs v₂ : K → WithAbs v₂) =
        withAbsUniformEquivOfIsEquiv h ∘ WithAbs.toAbs v₁ :=
      funext fun x => (withAbsUniformEquivOfIsEquiv_apply h (WithAbs.toAbs v₁ x)).symm
    calc UniformSpace.comap (WithAbs.toAbs v₁) u₁
        = UniformSpace.comap (WithAbs.toAbs v₁)
            (UniformSpace.comap (withAbsUniformEquivOfIsEquiv h) u₂) := by
          rw [(withAbsUniformEquivOfIsEquiv h).comap_eq]
      _ = UniformSpace.comap (WithAbs.toAbs v₂) u₂ := by rw [← UniformSpace.comap_comap, ← heq]
  · rw [AbsoluteValue.isEquiv_iff_isHomeomorph]
    have h_ind : IsUniformInducing (WithAbs.congr v₁ v₂ (.refl K)) := by
      rw [isUniformInducing_iff_uniformSpace]
      have hid : WithAbs.toAbs v₁ ∘ (WithAbs.ofAbs : WithAbs v₁ → K) = id := rfl
      have hcongr : (WithAbs.congr v₁ v₂ (.refl K) : WithAbs v₁ → WithAbs v₂) =
          WithAbs.toAbs v₂ ∘ WithAbs.ofAbs := rfl
      calc UniformSpace.comap (WithAbs.congr v₁ v₂ (.refl K)) u₂
          = UniformSpace.comap WithAbs.ofAbs (UniformSpace.comap (WithAbs.toAbs v₁) u₁) := by
            rw [hcongr, UniformSpace.comap_comap, ← hu]
        _ = u₁ := by rw [← UniformSpace.comap_comap, hid]; exact congrFun UniformSpace.comap_id u₁
    exact isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨h_ind.isInducing.isEmbedding, (WithAbs.congr v₁ v₂ (.refl K)).surjective⟩

/-- Ring isomorphism `v₁.Completion ≃+* v₂.Completion` for equivalent real absolute values. -/
noncomputable def completionRingEquivOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ} (h : v₁.IsEquiv v₂) :
    v₁.Completion ≃+* v₂.Completion :=
  (AbsoluteValue.Completion.equiv v₁).trans <|
    (UniformSpace.Completion.mapRingEquiv (WithAbs.congr v₁ v₂ (.refl K))
      h.isEmbedding_equivWithAbs.continuous h.symm.isEmbedding_equivWithAbs.continuous).trans
      (AbsoluteValue.Completion.equiv v₂).symm

private lemma isometry_completionEquiv (v : AbsoluteValue K ℝ) :
    Isometry (AbsoluteValue.Completion.equiv v) := fun x y => by
  rw [AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.equiv_apply]
  exact (AbsoluteValue.Completion.isometry_toCompletion (v := v)) x y

/-- Uniform equivalence `v₁.Completion ≃ᵤ v₂.Completion` for equivalent real absolute values. -/
noncomputable def completionUniformEquivOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ}
    (h : v₁.IsEquiv v₂) : v₁.Completion ≃ᵤ v₂.Completion :=
  ((AbsoluteValue.Completion.equiv v₁).toEquiv.toUniformEquivOfIsUniformInducing
      (isometry_completionEquiv v₁).isUniformInducing).trans <|
    (UniformSpace.Completion.mapEquiv (withAbsUniformEquivOfIsEquiv h)).trans
      ((AbsoluteValue.Completion.equiv v₂).toEquiv.toUniformEquivOfIsUniformInducing
        (isometry_completionEquiv v₂).isUniformInducing).symm

/-- Homeomorphism `v₁.Completion ≃ₜ v₂.Completion` for equivalent real absolute values. -/
noncomputable def completionHomeomorphOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ} (h : v₁.IsEquiv v₂) :
    v₁.Completion ≃ₜ v₂.Completion := (completionUniformEquivOfIsEquiv h).toHomeomorph

@[simp]
theorem completionRingEquivOfIsEquiv_coe {v₁ v₂ : AbsoluteValue K ℝ}
    (h : v₁.IsEquiv v₂) (x : WithAbs v₁) :
    completionRingEquivOfIsEquiv h (x : v₁.Completion) =
      (WithAbs.congr v₁ v₂ (.refl K) x : v₂.Completion) := by
  simp only [completionRingEquivOfIsEquiv, RingEquiv.trans_apply,
    AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.toCompletion_coe]
  erw [UniformSpace.Completion.mapRingHom_coe h.isEmbedding_equivWithAbs.continuous x]
  simp [AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.ofCompletion_coe]

/-- `completionHomeomorphOfIsEquiv h` and `completionRingEquivOfIsEquiv h` agree pointwise. -/
theorem coe_completionHomeomorphOfIsEquiv {v₁ v₂ : AbsoluteValue K ℝ} (h : v₁.IsEquiv v₂) :
    (completionHomeomorphOfIsEquiv h : v₁.Completion → v₂.Completion) =
      completionRingEquivOfIsEquiv h := by
  have hcont₂ : Continuous (completionRingEquivOfIsEquiv h) := by
    have heq : (completionRingEquivOfIsEquiv h : v₁.Completion → v₂.Completion) =
        AbsoluteValue.Completion.ofCompletion (v := v₂) ∘
          UniformSpace.Completion.map (WithAbs.congr v₁ v₂ (.refl K)) ∘
            AbsoluteValue.Completion.toCompletion (v := v₁) := by
      funext z; simp only [completionRingEquivOfIsEquiv, RingEquiv.trans_apply,
        Function.comp_apply, AbsoluteValue.Completion.equiv_apply,
        AbsoluteValue.Completion.equiv_symm_apply]; rfl
    rw [heq]; exact (AbsoluteValue.Completion.continuous_ofCompletion (v := v₂)).comp
      (UniformSpace.Completion.continuous_map.comp
        (AbsoluteValue.Completion.continuous_toCompletion (v := v₁)))
  refine AbsoluteValue.Completion.ext (completionHomeomorphOfIsEquiv h).continuous hcont₂ fun a =>
    ?_
  rw [completionRingEquivOfIsEquiv_coe]
  simp only [completionHomeomorphOfIsEquiv, UniformEquiv.toHomeomorph_apply,
    completionUniformEquivOfIsEquiv, UniformEquiv.trans_apply]
  change (AbsoluteValue.Completion.equiv v₂).symm
      (UniformSpace.Completion.mapEquiv (withAbsUniformEquivOfIsEquiv h)
        (AbsoluteValue.Completion.equiv v₁ (a : v₁.Completion))) = _
  rw [AbsoluteValue.Completion.equiv_apply, AbsoluteValue.Completion.toCompletion_coe,
    UniformSpace.Completion.mapEquiv_coe, withAbsUniformEquivOfIsEquiv_apply,
    AbsoluteValue.Completion.equiv_symm_apply, AbsoluteValue.Completion.ofCompletion_coe]

/-- Two discrete multiplicative valuations `v₁, v₂ : Valuation K ℤᵐ⁰` are equivalent iff
`∃ α > 0, ∀ x, toNNReal (v₁ x) = toNNReal (v₂ x) ^ α`. -/
theorem discreteValuation_isEquiv_iff_exists_rpow (v₁ v₂ : Valuation K ℤᵐ⁰)
    {c : ℝ≥0} (hc : c ≠ 0) (hc1 : 1 < c) :
    v₁.IsEquiv v₂ ↔ ∃ α : ℝ, 0 < α ∧ ∀ x : K,
      (WithZeroMulInt.toNNReal hc (v₁ x) : ℝ) = (WithZeroMulInt.toNNReal hc (v₂ x) : ℝ) ^ α := by
  have hsm := WithZeroMulInt.toNNReal_strictMono hc1
  have heq : v₁.IsEquiv v₂ ↔
      (absValOfDiscreteValuation v₁ hc1).IsEquiv (absValOfDiscreteValuation v₂ hc1) :=
    ⟨fun h x y => by simp [absValOfDiscreteValuation_apply, hsm.le_iff_le, h.le_iff_le],
      fun h x y => by simpa [absValOfDiscreteValuation_apply, hsm.le_iff_le] using h x y⟩
  rw [heq, absVal_isEquiv_iff_exists_rpow]; rfl

private lemma discreteValuation_lt_one_iff_tendsto_pow (v : Valuation K ℤᵐ⁰) (x : K) :
    v x < 1 ↔ @Filter.Tendsto ℕ K (fun n => x ^ n) Filter.atTop
      (@nhds K (Valued.mk' v).toUniformSpace.toTopologicalSpace 0) := by
  let hv : Valued K ℤᵐ⁰ := Valued.mk' v
  change v x < 1 ↔ Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 0)
  rw [(Valued.hasBasis_nhds_zero K ℤᵐ⁰).tendsto_right_iff]
  refine ⟨fun hx1 γ _ => ?_, fun htend => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        simp [zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)), Units.zero_lt]⟩
    · have hvx0 : v x ≠ 0 := v.ne_zero_iff.mpr hx0
      have hlog : log (v x) ≤ -1 := by
        have hlt : exp (log (v x)) < exp 0 := by rwa [exp_log hvx0, exp_zero]
        rw [exp_lt_exp] at hlt; omega
      obtain ⟨r, s, hr0, hs0, hrs⟩ := Valuation.restrict_exists_div_eq hv.v γ
      have hvr0 : v r ≠ 0 := ne_of_gt hr0
      have hvs0 : v s ≠ 0 := ne_of_gt hs0
      have htoNat : log (v s) - log (v r) ≤ Int.toNat (log (v s) - log (v r)) := by omega
      refine Filter.eventually_atTop.mpr ⟨Int.toNat (log (v s) - log (v r)) + 1, fun n hn => ?_⟩
      change hv.v.restrict (x ^ n) < γ.1
      rw [← hrs, lt_div_iff₀ ((Valuation.restrict_pos_iff hv.v s).mpr hs0), ← map_mul,
        Valuation.restrict_lt_iff]
      change v (x ^ n * s) < v r
      rw [map_mul, map_pow, ← exp_log hvx0, ← exp_nsmul, ← exp_log hvs0, ← exp_add,
        ← exp_log hvr0, exp_lt_exp]
      change (n : ℤ) * log (v x) + log (v s) < log (v r); nlinarith
  · by_contra hge
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend 1 trivial)
    have hlt : hv.v.restrict (x ^ N) < (1 : hv.v.ValueGroup₀ˣ).1 := hN N le_rfl
    have hlt' : v (x ^ N) < 1 := by rwa [Units.val_one, Valuation.restrict_lt_one_iff] at hlt
    exact not_le_of_gt (map_pow v x N ▸ hlt') (one_le_pow₀ (not_lt.mp hge))

/-- Discrete multiplicative valuations on `K` are equivalent iff they induce equal uniformities. -/
theorem discreteValuation_isEquiv_iff_uniformSpace_eq (v₁ v₂ : Valuation K ℤᵐ⁰) :
    v₁.IsEquiv v₂ ↔ (Valued.mk' v₁).toUniformSpace = (Valued.mk' v₂).toUniformSpace := by
  refine ⟨fun h => le_antisymm (UniformSpace.le_def.mpr h.symm.uniformContinuous)
    (UniformSpace.le_def.mpr h.uniformContinuous), fun hu => ?_⟩
  rw [Valuation.isEquiv_iff_val_lt_one]; intro x
  rw [discreteValuation_lt_one_iff_tendsto_pow v₁ x,
    discreteValuation_lt_one_iff_tendsto_pow v₂ x, hu]

/-- Ring isomorphism `v₁.Completion ≃+* v₂.Completion` for equivalent discrete valuations. -/
noncomputable def valuationCompletionRingEquivOfIsEquiv {v₁ v₂ : Valuation K ℤᵐ⁰}
    (h : v₁.IsEquiv v₂) : v₁.Completion ≃+* v₂.Completion :=
  UniformSpace.Completion.mapRingEquiv (WithVal.congr v₁ v₂ (.refl K))
    h.uniformContinuous_congr.continuous h.symm.uniformContinuous_congr.continuous

@[simp]
theorem valuationCompletionRingEquivOfIsEquiv_coe {v₁ v₂ : Valuation K ℤᵐ⁰}
    (h : v₁.IsEquiv v₂) (x : WithVal v₁) :
    valuationCompletionRingEquivOfIsEquiv h (x : v₁.Completion) =
      (WithVal.congr v₁ v₂ (.refl K) x : v₂.Completion) :=
  UniformSpace.Completion.mapRingHom_coe h.uniformContinuous_congr.continuous x

/-- For height-one primes `v₁, v₂` of `𝓞 K`, `FinitePlace.mk v₁ = FinitePlace.mk v₂` iff
`v₁.valuation K` and `v₂.valuation K` are equivalent. -/
theorem finitePlace_mk_eq_iff_valuation_isEquiv [NumberField K]
    (v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    NumberField.FinitePlace.mk v₁ = NumberField.FinitePlace.mk v₂ ↔
      (v₁.valuation K).IsEquiv (v₂.valuation K) :=
  NumberField.FinitePlace.mk_eq_iff.trans ⟨fun h => h ▸ Valuation.IsEquiv.refl,
    IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation⟩

end Equivalence

section AdicAddValuation

private def mulIntToWithTop (z : ℤᵐ⁰) : WithTop ℤ := expRecOn z ⊤ fun n => ((-n : ℤ) : WithTop ℤ)

private lemma mulIntToWithTop_antitone : Antitone mulIntToWithTop := fun z₁ z₂ h => by
  refine expRecOn z₁ (fun _ => le_top) (fun m₁ h => ?_) h
  refine expRecOn z₂ (fun h0 => absurd (le_antisymm h0 zero_le) exp_ne_zero) (fun m₂ h => ?_) h
  exact WithTop.coe_le_coe.mpr (neg_le_neg (exp_le_exp.mp h))

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- Discrete additive `v`-adic valuation on the fraction field `K` of a Dedekind domain `R`. -/
noncomputable def adicAddValuation (v : IsDedekindDomain.HeightOneSpectrum R) :
    AddValuation K (WithTop ℤ) :=
  AddValuation.of (fun x => mulIntToWithTop (v.valuation K x))
    (by simp [mulIntToWithTop]) (by rw [map_one, ← exp_zero]; rfl)
    (fun x y => mulIntToWithTop_antitone.map_max ▸
      mulIntToWithTop_antitone ((v.valuation K).map_add x y))
    (fun x y => by
      rw [map_mul]
      refine expRecOn (v.valuation K x) (by simp [mulIntToWithTop]) fun m₁ => ?_
      refine expRecOn (v.valuation K y) (by simp [mulIntToWithTop]) fun m₂ => ?_
      simp [mulIntToWithTop, ← exp_add, WithTop.coe_add, add_comm])

@[simp]
theorem adicAddValuation_of_ne_zero (v : IsDedekindDomain.HeightOneSpectrum R)
    {x : K} (hx : x ≠ 0) :
    adicAddValuation K v x = ((-log (v.valuation K x) : ℤ) : WithTop ℤ) := by
  rw [adicAddValuation, AddValuation.of_apply]
  conv_lhs => rw [← exp_log ((v.valuation K).ne_zero_iff.mpr hx)]
  rfl

/-- Applying `mulValuationOfAddValuation` to `adicAddValuation K v` recovers `v.valuation K`. -/
@[simp]
theorem mulValuationOfAddValuation_adicAddValuation (v : IsDedekindDomain.HeightOneSpectrum R) :
    mulValuationOfAddValuation (adicAddValuation K v) = v.valuation K := by
  ext x; rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [mulValuationOfAddValuation_of_coe _ (adicAddValuation_of_ne_zero K v hx), neg_neg,
    exp_log ((v.valuation K).ne_zero_iff.mpr hx)]

/-- On nonzero `r : R`, `adicAddValuation K v (algebraMap R K r)` equals the ideal multiplicity. -/
theorem adicAddValuation_algebraMap_of_ne_zero (v : IsDedekindDomain.HeightOneSpectrum R)
    {r : R} (hr : r ≠ 0) :
    adicAddValuation K v (algebraMap R K r) =
      (multiplicity v.asIdeal (Ideal.span {r}) : WithTop ℤ) := by
  rw [adicAddValuation_of_ne_zero K v
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr), v.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity hr, log_exp, neg_neg, WithTop.coe_natCast]

/-- Fraction-extension formula `a_v(a / b) = a_v(a) - a_v(b)` for nonzero `a, b : R`. -/
theorem adicAddValuation_div (v : IsDedekindDomain.HeightOneSpectrum R)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    adicAddValuation K v (algebraMap R K a / algebraMap R K b) =
      adicAddValuation K v (algebraMap R K a) - adicAddValuation K v (algebraMap R K b) := by
  have haK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
  have hbK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb
  rw [adicAddValuation_of_ne_zero K v (div_ne_zero haK hbK), adicAddValuation_of_ne_zero K v haK,
    adicAddValuation_of_ne_zero K v hbK]
  change ((-log (v.valuation K (algebraMap R K a / algebraMap R K b)) : ℤ) : WithTop ℤ) =
    ((-log (v.valuation K (algebraMap R K a)) -
      -log (v.valuation K (algebraMap R K b)) : ℤ) : WithTop ℤ)
  rw [map_div₀, ← exp_log ((v.valuation K).ne_zero_iff.mpr haK),
    ← exp_log ((v.valuation K).ne_zero_iff.mpr hbK), ← exp_sub, log_exp, log_exp, log_exp]
  congr 1; omega

end AdicAddValuation

section AbstractCompletions

/-- There is no uniform equivalence `(ℚ, ⊥) ≃ᵤ ℝ` since `ℚ` is countable and `ℝ` is uncountable. -/
theorem not_nonempty_uniformEquiv_discrete_rat_real :
    ¬ Nonempty (@UniformEquiv ℚ ℝ ⊥ inferInstance) := fun ⟨e⟩ =>
  not_countable (@UniformEquiv.toEquiv ℚ ℝ ⊥ inferInstance e).symm.injective.countable

/-- Equipping `ℚ` with discrete uniformity `⊥`, both `id : ℚ → (ℚ, ⊥)` and `Rat.cast : ℚ → ℝ`
have complete separated targets, dense range, and uniform continuity, yet `(ℚ, ⊥) ≄ᵤ ℝ`. -/
theorem abstractCompletion_uniformContinuous_counterexample :
    @CompleteSpace ℚ ⊥ ∧ @T0Space ℚ (@UniformSpace.toTopologicalSpace ℚ ⊥) ∧
      @DenseRange ℚ (@UniformSpace.toTopologicalSpace ℚ ⊥) ℚ id ∧
      @UniformContinuous ℚ ℚ ⊥ ⊥ id ∧
      CompleteSpace ℝ ∧ T0Space ℝ ∧ DenseRange (Rat.cast : ℚ → ℝ) ∧
      @UniformContinuous ℚ ℝ ⊥ inferInstance Rat.cast ∧
      ¬ Nonempty (@UniformEquiv ℚ ℝ ⊥ inferInstance) := by
  let t₀ : TopologicalSpace ℚ := @UniformSpace.toTopologicalSpace ℚ ⊥
  have hnhds : ∀ q : ℚ, @nhds ℚ t₀ q = Filter.principal {q} := fun q => by
    rw [@nhds_eq_comap_uniformity ℚ ⊥ q, bot_uniformity, Filter.comap_principal]
    ext y; simp [SetRel.id]
  have hcomp : @CompleteSpace ℚ ⊥ := @CompleteSpace.mk ℚ ⊥ fun {f} ⟨hne, hle⟩ => by
    rw [bot_uniformity, Filter.le_principal_iff, Filter.mem_prod_self_iff] at hle
    obtain ⟨s, hs, hsub⟩ := hle; obtain ⟨q, hq⟩ := hne.nonempty_of_mem hs
    exact ⟨q, (hnhds q).symm ▸ Filter.le_principal_iff.mpr
      (Filter.mem_of_superset hs fun y hy => (hsub (Set.mk_mem_prod hq hy)).symm)⟩
  have ht0 : @T0Space ℚ t₀ := @T0Space.mk ℚ t₀ fun x y hxy => by
    have heq : Filter.principal {x} = Filter.principal {y} := by
      rw [← hnhds x, ← hnhds y]; exact @Inseparable.nhds_eq ℚ t₀ x y hxy
    simpa using Filter.principal_eq_iff_eq.mp heq
  refine ⟨hcomp, ht0, fun x => @subset_closure ℚ t₀ (Set.range id) x ⟨x, rfl⟩,
    @uniformContinuous_id ℚ ⊥, inferInstance, inferInstance, Rat.denseRange_cast, ?_,
    not_nonempty_uniformEquiv_discrete_rat_real⟩
  intro r hr; rw [Filter.mem_map, bot_uniformity, Filter.mem_principal]
  rintro ⟨q₁, q₂⟩ (rfl : q₁ = q₂); change ((q₁ : ℝ), (q₁ : ℝ)) ∈ r; exact refl_mem_uniformity hr

/-- The dense, uniformly continuous inclusion `Rat.cast : (ℚ, ⊥) → ℝ` is not uniform inducing. -/
theorem not_isUniformInducing_discrete_rat_cast_real :
    ¬ @IsUniformInducing ℚ ℝ ⊥ inferInstance Rat.cast := fun hind => by
  let c := abstractCompletion_uniformContinuous_counterexample
  let pkg₁ := @AbstractCompletion.mk ℚ ⊥ ℚ id ⊥ c.1 c.2.1
    (@IsUniformInducing.mk ℚ ℚ ⊥ ⊥ id Filter.comap_id) c.2.2.1
  let pkg₂ := @AbstractCompletion.mk ℚ ⊥ ℝ Rat.cast inferInstance inferInstance inferInstance hind
    Rat.denseRange_cast
  exact not_nonempty_uniformEquiv_discrete_rat_real
    (@Nonempty.intro (@UniformEquiv ℚ ℝ ⊥ inferInstance)
      (@AbstractCompletion.compareEquiv ℚ ⊥ pkg₁ pkg₂))

private noncomputable def withAbsRatRealHom : WithAbs Rat.AbsoluteValue.real →+* ℝ :=
  (Rat.castHom ℝ).comp (WithAbs.equiv Rat.AbsoluteValue.real).toRingHom

private lemma isometry_withAbsRatRealHom : Isometry withAbsRatRealHom :=
  AddMonoidHomClass.isometry_of_norm withAbsRatRealHom fun x => by
    change ‖((WithAbs.ofAbs x : ℚ) : ℝ)‖ = ‖x‖
    rw [Real.norm_eq_abs, WithAbs.norm_eq_apply_ofAbs, Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]

private noncomputable def ratRealCompletionHom : (Rat.AbsoluteValue.real).Completion →+* ℝ :=
  (UniformSpace.Completion.extensionHom withAbsRatRealHom
    isometry_withAbsRatRealHom.continuous).comp AbsoluteValue.Completion.toCompletion

private lemma ratRealCompletionHom_coe (a : WithAbs Rat.AbsoluteValue.real) :
    ratRealCompletionHom (a : (Rat.AbsoluteValue.real).Completion) = (a.ofAbs : ℝ) := by
  change UniformSpace.Completion.extensionHom withAbsRatRealHom
    isometry_withAbsRatRealHom.continuous (a : (Rat.AbsoluteValue.real).Completion).toCompletion = _
  rw [AbsoluteValue.Completion.toCompletion_coe, UniformSpace.Completion.extensionHom_coe]; rfl

private lemma isometry_ratRealCompletionHom : Isometry ratRealCompletionHom := by
  have hcont : Continuous ratRealCompletionHom :=
    UniformSpace.Completion.continuous_extension.comp
      (AbsoluteValue.Completion.continuous_toCompletion (v := Rat.AbsoluteValue.real))
  refine AddMonoidHomClass.isometry_of_norm ratRealCompletionHom fun z => ?_
  refine AbsoluteValue.Completion.induction_on z (isClosed_eq hcont.norm continuous_norm)
    fun a => ?_
  rw [ratRealCompletionHom_coe, Real.norm_eq_abs, AbsoluteValue.Completion.norm_coe,
    Rat.AbsoluteValue.real_eq_abs, Rat.cast_abs]

/-- Ring isomorphism `(Rat.AbsoluteValue.real).Completion ≃+* ℝ`. -/
noncomputable def ratRealCompletionRingEquiv : (Rat.AbsoluteValue.real).Completion ≃+* ℝ :=
  RingEquiv.ofBijective ratRealCompletionHom ⟨isometry_ratRealCompletionHom.injective, fun y => by
    have hcl : IsClosed (Set.range ratRealCompletionHom) :=
      isometry_ratRealCompletionHom.isClosedEmbedding.isClosed_range
    have hsub : Set.range (Rat.cast : ℚ → ℝ) ⊆ Set.range ratRealCompletionHom := by
      rintro _ ⟨q, rfl⟩
      exact ⟨((WithAbs.toAbs Rat.AbsoluteValue.real q : WithAbs _) : _),
        ratRealCompletionHom_coe _⟩
    exact (hcl.closure_eq ▸ closure_mono hsub) (Rat.denseRange_cast y)⟩

@[simp]
theorem ratRealCompletionRingEquiv_coe (q : ℚ) :
    ratRealCompletionRingEquiv
        ((WithAbs.toAbs Rat.AbsoluteValue.real q : WithAbs Rat.AbsoluteValue.real) :
          (Rat.AbsoluteValue.real).Completion) = (q : ℝ) :=
  ratRealCompletionHom_coe (WithAbs.toAbs Rat.AbsoluteValue.real q)

/-- Isometric equivalence `(Rat.AbsoluteValue.real).Completion ≃ᵢ ℝ`. -/
noncomputable def ratRealCompletionIsometryEquiv : (Rat.AbsoluteValue.real).Completion ≃ᵢ ℝ where
  toEquiv := ratRealCompletionRingEquiv.toEquiv
  isometry_toFun := isometry_ratRealCompletionHom

@[simp]
theorem coe_ratRealCompletionIsometryEquiv :
    (ratRealCompletionIsometryEquiv : (Rat.AbsoluteValue.real).Completion → ℝ) =
      ratRealCompletionRingEquiv := by rfl

/-- In `ℚ_[p]`, the closure of `ℤ` equals `{x : ℚ_[p] | Padic.mulValuation x ≤ 1}`. -/
theorem closure_intCast_padic_eq_mulValuation_le_one (p : ℕ) [Fact p.Prime] :
    closure (Set.range (Int.cast : ℤ → ℚ_[p])) = {x : ℚ_[p] | Padic.mulValuation x ≤ 1} := by
  have hset : {x : ℚ_[p] | Padic.mulValuation x ≤ 1} = Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext x
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff, ← not_lt, ← not_lt (a := (1 : ℝ)), not_iff_not]
    simpa using (Padic.norm_lt_norm_iff_mulValuation_lt (p := p) (x := 1) (y := x)).symm
  rw [hset]
  refine Set.Subset.antisymm (closure_minimal ?_ Metric.isClosed_closedBall) fun x hx => ?_
  · rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff, ← PadicInt.coe_intCast, PadicInt.norm_coe]
    exact PadicInt.norm_le_one (z : ℤ_[p])
  · rw [mem_closedBall_zero_iff] at hx; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
    obtain ⟨q_rat, hq_pos_real, hq_lt⟩ := exists_rat_btwn (lt_min hε zero_lt_one)
    obtain ⟨r, hr⟩ := Padic.rat_dense' (p := p) x (by exact_mod_cast hq_pos_real)
    have hdist_xr : dist x (r : ℚ_[p]) < min ε 1 := by
      rw [dist_eq_norm, show ‖x - (r : ℚ_[p])‖ = (padicNormE (x - (r : ℚ_[p])) : ℝ) from rfl]
      exact (Rat.cast_lt.mpr hr).trans hq_lt
    have hr_norm : ‖(r : ℚ_[p])‖ ≤ 1 := by
      have hsub : ‖(r : ℚ_[p]) - x‖ < 1 :=
        (norm_sub_rev x (r : ℚ_[p])).symm ▸ hdist_xr.trans_le (min_le_right ε 1)
      exact (by ring_nf : ‖(r : ℚ_[p])‖ = ‖((r : ℚ_[p]) - x) + x‖).trans_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub.le hx))
    have hcop_nat : Nat.Coprime p r.den := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Rat.padicValuation_le_one_iff.mp ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp
        hr_norm))
    obtain ⟨u, v, huv⟩ : IsCoprime (r.den : ℤ) ((p : ℤ) ^ k) :=
      (Nat.coprime_comm.mp hcop_nat).cast.pow_right
    refine ⟨(r.num * u : ℤ), ⟨r.num * u, rfl⟩, ?_⟩
    have hrz : (r : ℚ_[p]) - ((r.num * u : ℤ) : ℚ_[p]) =
        ((r.num * v : ℤ) : ℚ_[p]) * (p : ℚ_[p]) ^ k / (r.den : ℚ_[p]) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz)]
      have hr_eq : (r : ℚ_[p]) * (r.den : ℚ_[p]) = (r.num : ℚ_[p]) := by
        exact_mod_cast Rat.mul_den_eq_num r
      have huv' : (u : ℚ_[p]) * (r.den : ℚ_[p]) + (v : ℚ_[p]) * (p : ℚ_[p]) ^ k = 1 := by
        exact_mod_cast huv
      push_cast; linear_combination (norm := ring) hr_eq - (r.num : ℚ_[p]) * huv'
    have hden_norm : ‖(r.den : ℚ_[p])‖ = 1 := by
      rw [← PadicInt.coe_natCast, PadicInt.norm_coe]
      exact (PadicInt.norm_natCast_eq_one_iff (p := p)).mpr hcop_nat
    have hdist_rz : dist (r : ℚ_[p]) ((r.num * u : ℤ) : ℚ_[p]) < ε := by
      rw [dist_eq_norm, hrz, norm_div, norm_mul, hden_norm, div_one]
      have hnv : ‖((r.num * v : ℤ) : ℚ_[p])‖ ≤ 1 := by
        rw [← PadicInt.coe_intCast, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      have hpk : ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-(k : ℤ)) := by
        rw [← PadicInt.coe_natCast, ← PadicInt.coe_pow, PadicInt.norm_coe, PadicInt.norm_p_pow]
      rw [hpk]
      exact (mul_le_mul_of_nonneg_right hnv (zpow_nonneg (Nat.cast_nonneg p) _)).trans_lt
        (by simpa using hk)
    exact (IsUltrametricDist.dist_triangle_max x (r : ℚ_[p]) _).trans_lt
      (max_lt (hdist_xr.trans_le (min_le_left ε 1)) hdist_rz)

/-- Concrete `p = 2` witness identifying the `v`-adic completion of `ℚ` and its ring of integers
at `2` with `ℚ_[2]` and `ℤ_[2]`, and evaluating `ratPadicAddValuation 2 12`. -/
theorem rat_twoAdic_completion_witness :
    ratPadicAddValuation 2 (12 : ℚ) = (2 : WithTop ℤ) ∧
      absValOfAddValuation (ratPadicAddValuation 2) one_lt_two (12 : ℚ) = (1 / 4 : ℝ) ∧
      Nonempty ((((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
          ⟨2, Nat.prime_two⟩).adicCompletion ℚ) ≃A[ℚ] ℚ_[2]) ∧
      Nonempty ((((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm
          ⟨2, Nat.prime_two⟩).adicCompletionIntegers ℚ) ≃A[ℤ] ℤ_[2]) := by
  have h12_val : ratPadicAddValuation 2 (12 : ℚ) = ((2 : ℤ) : WithTop ℤ) := by
    have h12 : (12 : ℚ) = (2 : ℚ) ^ 2 * ((3 : ℤ) : ℚ) := by norm_num
    have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self one_lt_two
    have h3 : padicValRat 2 ((3 : ℤ) : ℚ) = 0 := by
      rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by decide)]; rfl
    rw [ratPadicAddValuation_of_ne_zero 2 (by norm_num), h12,
      padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, h3]; norm_num
  refine ⟨h12_val, ?_, ⟨(Padic.adicCompletionEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm⟩,
    ⟨(PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm⟩⟩
  rw [absValOfAddValuation_of_coe (ratPadicAddValuation 2) one_lt_two h12_val]; norm_num

end AbstractCompletions

end Papers.arxiv_2405_19270
