module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Basic
public import Mathlib.MeasureTheory.Function.EssSup

import Mathlib.Topology.MetricSpace.Basic

/-!
# Wiener Algebra `W` and Continuous Wiener Algebra `W₀`

Formalization of Definition 2 (`W` and `W₀ = W ∩ C(ℝ)`), basic Wiener norm estimates, and
compatibility with `Gabor.MemWienerShiftSpace` from Aleksei Kulikov, *Openness of the frame set
on the hyperbolas* (`arXiv:2404.00585v1`).

## Main declarations

- `Papers.arxiv_2404_00585.wienerBlock`: essential supremum of `‖f x‖` on `(n, n + 1)`.
- `Papers.arxiv_2404_00585.wienerENorm`: extended real Wiener norm `∑' n : ℤ, wienerBlock f n`.
- `Papers.arxiv_2404_00585.MemWienerAlgebra`: membership in the Wiener algebra `W`.
- `Papers.arxiv_2404_00585.wienerNorm`: finite real Wiener norm `‖f‖_W`.
- `Papers.arxiv_2404_00585.MemContinuousWienerAlgebra`: membership in `W₀ = W ∩ C(ℝ)`.
- `Papers.arxiv_2404_00585.MemContinuousWienerAlgebra.memWienerShiftSpace`: embedding of `W₀`
  into `Gabor.MemWienerShiftSpace`.
- `Papers.arxiv_2404_00585.MemWienerAlgebra.exists_ae_eq_memWienerShiftSpace`: almost-everywhere
  representative in `Gabor.MemWienerShiftSpace` for any `G ∈ W`.

## Source correspondence

From `main.tex`:
- Definition 2 (`main.tex:209-212`): `wienerBlock`, `wienerENorm`, `MemWienerAlgebra`,
  `wienerNorm`, `MemContinuousWienerAlgebra`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00585

/-! ### Wiener Algebra Definitions (`Definition 2`) -/

/-- Essential supremum of `‖f x‖` on the open unit interval `(n, n + 1)` as an element of
`ℝ≥0∞`. -/
def wienerBlock (f : ℝ → ℂ) (n : ℤ) : ℝ≥0∞ :=
  essSup (fun x : ℝ ↦ (‖f x‖₊ : ℝ≥0∞)) (volume.restrict (Set.Ioo (n : ℝ) ((n : ℝ) + 1)))

/-- Definitional equation for `wienerBlock`. -/
theorem wienerBlock_def (f : ℝ → ℂ) (n : ℤ) :
    wienerBlock f n =
      essSup (fun x : ℝ ↦ (‖f x‖₊ : ℝ≥0∞)) (volume.restrict (Set.Ioo (n : ℝ) ((n : ℝ) + 1))) := by
  rfl

/-- Extended-real Wiener norm `∑' n : ℤ, essSup_{n < x < n + 1} |f(x)|`. -/
def wienerENorm (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℤ, wienerBlock f n

/-- Definitional equation for `wienerENorm`. -/
theorem wienerENorm_def (f : ℝ → ℂ) : wienerENorm f = ∑' n : ℤ, wienerBlock f n := by
  rfl

/-- A measurable function `f : ℝ → ℂ` belongs to the Wiener algebra `W` if
`∑' n : ℤ, essSup_{n < x < n + 1} |f(x)| < ∞`. -/
def MemWienerAlgebra (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ wienerENorm f < ⊤

/-- Definitional equation for `MemWienerAlgebra`. -/
theorem memWienerAlgebra_def (f : ℝ → ℂ) :
    MemWienerAlgebra f = (Measurable f ∧ wienerENorm f < ⊤) := by
  rfl

/-- Characterization of membership in the Wiener algebra `W`. -/
@[simp, grind =]
theorem memWienerAlgebra_iff {f : ℝ → ℂ} :
    MemWienerAlgebra f ↔ Measurable f ∧ wienerENorm f < ⊤ := by
  rfl

/-- Real-valued Wiener norm `‖f‖_W = ∑' n : ℤ, (essSup_{n < x < n + 1} |f(x)|).toReal`. -/
def wienerNorm (f : ℝ → ℂ) : ℝ :=
  (wienerENorm f).toReal

/-- Definitional equation for `wienerNorm`. -/
theorem wienerNorm_def (f : ℝ → ℂ) : wienerNorm f = (wienerENorm f).toReal := by
  rfl

/-- The continuous Wiener algebra `W₀ = W ∩ C(ℝ)`. -/
def MemContinuousWienerAlgebra (f : ℝ → ℂ) : Prop :=
  MemWienerAlgebra f ∧ Continuous f

/-- Definitional equation for `MemContinuousWienerAlgebra`. -/
theorem memContinuousWienerAlgebra_def (f : ℝ → ℂ) :
    MemContinuousWienerAlgebra f = (MemWienerAlgebra f ∧ Continuous f) := by
  rfl

/-- Characterization of membership in the continuous Wiener algebra `W₀`. -/
@[simp, grind =]
theorem memContinuousWienerAlgebra_iff {f : ℝ → ℂ} :
    MemContinuousWienerAlgebra f ↔ MemWienerAlgebra f ∧ Continuous f := by
  rfl

/-! ### Basic Norm and Algebra Properties -/

/-- The Wiener norm is always nonnegative. -/
theorem wienerNorm_nonneg (f : ℝ → ℂ) : 0 ≤ wienerNorm f :=
  ENNReal.toReal_nonneg

/-- Every block of a function in `W` is finite (`≠ ⊤`). -/
theorem MemWienerAlgebra.wienerBlock_ne_top {f : ℝ → ℂ} (hf : MemWienerAlgebra f) (n : ℤ) :
    wienerBlock f n ≠ ⊤ :=
  ne_top_of_le_ne_top hf.2.ne (le_tsum (wienerBlock f) n)

/-- The sequence of real block suprema of `f ∈ W` is summable over `ℤ`. -/
theorem MemWienerAlgebra.summable_wienerBlock_toReal {f : ℝ → ℂ} (hf : MemWienerAlgebra f) :
    Summable (fun n : ℤ ↦ (wienerBlock f n).toReal) :=
  ENNReal.summable_toReal hf.2.ne

/-- For `f ∈ W`, `wienerNorm f` equals `∑' n : ℤ, (wienerBlock f n).toReal`. -/
theorem MemWienerAlgebra.wienerNorm_eq_tsum {f : ℝ → ℂ} (hf : MemWienerAlgebra f) :
    wienerNorm f = ∑' n : ℤ, (wienerBlock f n).toReal := by
  rw [wienerNorm_def, wienerENorm_def, ENNReal.tsum_toReal_eq hf.wienerBlock_ne_top]

/-- `wienerENorm` of the zero function is `0`. -/
@[simp]
theorem wienerENorm_zero : wienerENorm 0 = 0 := by
  have hb : ∀ n : ℤ, wienerBlock 0 n = 0 := fun n ↦
    le_antisymm (essSup_le_of_ae_le 0 (.of_forall fun _ ↦ by simp)) zero_le
  simp [wienerENorm_def, hb]

/-- `wienerNorm` of the zero function is `0`. -/
@[simp]
theorem wienerNorm_zero : wienerNorm 0 = 0 := by
  simp [wienerNorm_def]

/-- The zero function belongs to `W`. -/
theorem memWienerAlgebra_zero : MemWienerAlgebra 0 :=
  ⟨measurable_zero, by simp⟩

/-- The zero function belongs to `W₀`. -/
theorem memContinuousWienerAlgebra_zero : MemContinuousWienerAlgebra 0 :=
  ⟨memWienerAlgebra_zero, continuous_zero⟩

/-- Subadditivity of `wienerBlock`. -/
theorem wienerBlock_add_le (f g : ℝ → ℂ) (n : ℤ) :
    wienerBlock (fun x ↦ f x + g x) n ≤ wienerBlock f n + wienerBlock g n := by
  simp only [wienerBlock_def]
  refine (essSup_mono_ae (.of_forall fun x ↦ ?_)).trans (ENNReal.essSup_add_le _ _)
  have h1 : (‖f x + g x‖₊ : ℝ≥0∞) ≤ (‖f x‖₊ : ℝ≥0∞) + (‖g x‖₊ : ℝ≥0∞) := by
    exact_mod_cast nnNorm_add_le (f x) (g x)
  exact h1

/-- Subadditivity of `wienerENorm`. -/
theorem wienerENorm_add_le (f g : ℝ → ℂ) :
    wienerENorm (fun x ↦ f x + g x) ≤ wienerENorm f + wienerENorm g := by
  simp only [wienerENorm_def,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  exact CompleteLattice.summable.tsum_le_tsum (wienerBlock_add_le f g) CompleteLattice.summable

/-- `W` is closed under addition. -/
theorem MemWienerAlgebra.add {f g : ℝ → ℂ} (hf : MemWienerAlgebra f) (hg : MemWienerAlgebra g) :
    MemWienerAlgebra (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, (wienerENorm_add_le f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-- Triangle inequality for `wienerNorm` on `W`. -/
theorem MemWienerAlgebra.wienerNorm_add_le {f g : ℝ → ℂ} (hf : MemWienerAlgebra f)
    (hg : MemWienerAlgebra g) :
    wienerNorm (fun x ↦ f x + g x) ≤ wienerNorm f + wienerNorm g := by
  rw [wienerNorm_def, wienerNorm_def, wienerNorm_def,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩)
    (wienerENorm_add_le f g)

/-- Homogeneity of `wienerBlock` under scalar multiplication. -/
theorem wienerBlock_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    wienerBlock (fun x ↦ c * f x) n = (‖c‖₊ : ℝ≥0∞) * wienerBlock f n := by
  simp only [wienerBlock_def]
  have hmul : (fun x : ℝ ↦ (‖c * f x‖₊ : ℝ≥0∞)) =
      fun x : ℝ ↦ (‖c‖₊ : ℝ≥0∞) * (‖f x‖₊ : ℝ≥0∞) := by
    funext x; simp [nnNorm_mul]
  rw [hmul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [nnNorm_zero, ENNReal.coe_zero, zero_mul]
    exact le_antisymm (essSup_le_of_ae_le 0 (.of_forall fun _ ↦ le_rfl)) zero_le
  · have hc0 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simp [hc]
    have hctop : (‖c‖₊ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    let g : ℝ≥0∞ ≃o ℝ≥0∞ :=
      { toFun := fun y ↦ (‖c‖₊ : ℝ≥0∞) * y
        invFun := fun y ↦ ((‖c‖₊ : ℝ≥0∞))⁻¹ * y
        left_inv := fun y ↦ by
          dsimp only; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
        right_inv := fun y ↦ by
          dsimp only; rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
        map_rel_iff' := fun {a b} ↦ ENNReal.mul_le_mul_iff_right hc0 hctop }
    exact (OrderIso.essSup_apply (fun x : ℝ ↦ (‖f x‖₊ : ℝ≥0∞))
      (volume.restrict (Set.Ioo (n : ℝ) ((n : ℝ) + 1))) g).symm

/-- Homogeneity of `wienerENorm` under scalar multiplication. -/
theorem wienerENorm_const_mul (c : ℂ) (f : ℝ → ℂ) :
    wienerENorm (fun x ↦ c * f x) = (‖c‖₊ : ℝ≥0∞) * wienerENorm f := by
  simp only [wienerENorm_def, wienerBlock_const_mul, ENNReal.tsum_mul_left]

/-- `W` is closed under scalar multiplication. -/
theorem MemWienerAlgebra.const_mul {f : ℝ → ℂ} (hf : MemWienerAlgebra f) (c : ℂ) :
    MemWienerAlgebra (fun x ↦ c * f x) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [wienerENorm_const_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2

/-- Homogeneity of `wienerNorm` under scalar multiplication. -/
theorem wienerNorm_const_mul (c : ℂ) (f : ℝ → ℂ) :
    wienerNorm (fun x ↦ c * f x) = ‖c‖ * wienerNorm f := by
  rw [wienerNorm_def, wienerNorm_def, wienerENorm_const_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_nnNorm]

/-- `W` is closed under subtraction. -/
theorem MemWienerAlgebra.sub {f g : ℝ → ℂ} (hf : MemWienerAlgebra f) (hg : MemWienerAlgebra g) :
    MemWienerAlgebra (fun x ↦ f x - g x) := by
  have hsub : (fun x ↦ f x - g x) = (fun x ↦ f x + (-1 : ℂ) * g x) := by
    funext x; ring
  rw [hsub]
  exact hf.add (hg.const_mul (-1))

/-- `W₀` is closed under addition. -/
theorem MemContinuousWienerAlgebra.add {f g : ℝ → ℂ} (hf : MemContinuousWienerAlgebra f)
    (hg : MemContinuousWienerAlgebra g) :
    MemContinuousWienerAlgebra (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- `W₀` is closed under scalar multiplication. -/
theorem MemContinuousWienerAlgebra.const_mul {f : ℝ → ℂ} (hf : MemContinuousWienerAlgebra f)
    (c : ℂ) : MemContinuousWienerAlgebra (fun x ↦ c * f x) :=
  ⟨hf.1.const_mul c, continuous_const.mul hf.2⟩

/-- `W₀` is closed under subtraction. -/
theorem MemContinuousWienerAlgebra.sub {f g : ℝ → ℂ} (hf : MemContinuousWienerAlgebra f)
    (hg : MemContinuousWienerAlgebra g) :
    MemContinuousWienerAlgebra (fun x ↦ f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Sufficient condition for `MemWienerAlgebra`: if `f` is measurable and bounded on `(n, n + 1)`
by a nonnegative summable sequence `w : ℤ → ℝ`, then `f ∈ W` and `‖f‖_W ≤ ∑' n, w n`. -/
theorem memWienerAlgebra_of_dom {f : ℝ → ℂ} (hf : Measurable f) {w : ℤ → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hdom : ∀ (n : ℤ) (x : ℝ), x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) → ‖f x‖ ≤ w n) :
    MemWienerAlgebra f ∧ wienerNorm f ≤ ∑' n : ℤ, w n := by
  have hblock : ∀ n : ℤ, wienerBlock f n ≤ ENNReal.ofReal (w n) := fun n ↦ by
    rw [wienerBlock_def]
    refine essSup_le_of_ae_le _ ?_
    refine Filter.mem_of_superset (self_mem_ae_restrict measurableSet_Ioo) fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hdom n x hx)
  have henorm : wienerENorm f ≤ ENNReal.ofReal (∑' n : ℤ, w n) := by
    rw [wienerENorm_def, ENNReal.ofReal_tsum_of_nonneg hw0 hwsum]
    exact CompleteLattice.summable.tsum_le_tsum hblock CompleteLattice.summable
  have hfin : wienerENorm f < ⊤ := henorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf, hfin⟩, ?_⟩
  rw [wienerNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hw0))

/-- For a continuous function `f ∈ W₀`, `‖f x‖ ≤ (wienerBlock f n).toReal` at every point
`x ∈ [n, n + 1]`. -/
theorem MemContinuousWienerAlgebra.norm_le_wienerBlock_toReal {f : ℝ → ℂ}
    (hf : MemContinuousWienerAlgebra f) {n : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    ‖f x‖ ≤ (wienerBlock f n).toReal := by
  by_contra! hlt
  have hcont : ContinuousAt (fun y : ℝ ↦ ‖f y‖) x := hf.2.norm.continuousAt
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hcont
    ((‖f x‖ - (wienerBlock f n).toReal) / 2) (by linarith)
  let U : Set ℝ := Metric.ball x r ∩ Set.Ioo (n : ℝ) ((n : ℝ) + 1)
  have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_Ioo
  have hU_ne : U.Nonempty := by
    let δr : ℝ := min (r / 2) (1 / 2)
    have hδr0 : 0 < δr := lt_min (half_pos hr0) (by norm_num)
    have hδr_lt : δr < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
    have hδr_half : δr ≤ 1 / 2 := min_le_right _ _
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · refine ⟨(n : ℝ) + δr, ?_, ?_⟩
      · simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδr0]
        exact hδr_lt
      · exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hx.2 with hx2 | hx2
      · refine ⟨(n : ℝ) + 1 - δr, ?_, ?_⟩
        · simp only [Metric.mem_ball, Real.dist_eq]
          rw [hx2, show (n : ℝ) + 1 - δr - ((n : ℝ) + 1) = -δr by ring, abs_neg,
            abs_of_pos hδr0]
          exact hδr_lt
        · exact ⟨by linarith, by linarith⟩
      · exact ⟨x, Metric.mem_ball_self hr0, hx1, hx2⟩
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioo (n : ℝ) ((n : ℝ) + 1))),
      (‖f y‖₊ : ℝ≥0∞) ≤ wienerBlock f n := ae_le_essSup
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  have hsub : U ⊆ {y : ℝ | ¬(y ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) →
      (‖f y‖₊ : ℝ≥0∞) ≤ wienerBlock f n)} := fun y ⟨hy1, hy2⟩ himp ↦ by
    have hle := himp hy2
    have hy_le : ‖f y‖ ≤ (wienerBlock f n).toReal := by
      have h1 := ENNReal.toReal_mono (hf.1.wienerBlock_ne_top n) hle
      simpa using h1
    have hdist := hr hy1
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  exact hU_pos.ne' (measure_mono_null hsub hae)

/-! ### Bridge to `Gabor.MemWienerShiftSpace` -/

/-- Every function in `W₀ = W ∩ C(ℝ)` belongs to `Gabor.MemWienerShiftSpace`. -/
theorem MemContinuousWienerAlgebra.memWienerShiftSpace {f : ℝ → ℂ}
    (hf : MemContinuousWienerAlgebra f) :
    Gabor.MemWienerShiftSpace f := by
  refine Gabor.memWienerShiftSpace_iff.mpr
    ⟨hf.2.aestronglyMeasurable, fun k ↦ (wienerBlock f k).toReal,
      fun _ ↦ ENNReal.toReal_nonneg, hf.1.summable_wienerBlock_toReal, fun k x hx ↦ ?_⟩
  refine hf.norm_le_wienerBlock_toReal ⟨?_, ?_⟩
  · linarith [hx.1]
  · linarith [hx.2]

/-- Any measurable `G ∈ W` agrees almost everywhere with a function `G' ∈ Gabor.MemWienerShiftSpace`
pointwise bounded on `[k, k + 1)` by `(wienerBlock G k).toReal`. -/
theorem MemWienerAlgebra.exists_ae_eq_memWienerShiftSpace {G : ℝ → ℂ}
    (hG : MemWienerAlgebra G) :
    ∃ G' : ℝ → ℂ, G' =ᵐ[volume] G ∧ Gabor.MemWienerShiftSpace G' ∧
      ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖G' (x + k)‖ ≤ (wienerBlock G k).toReal := by
  let w : ℤ → ℝ := fun k ↦ (wienerBlock G k).toReal
  let G' : ℝ → ℂ := fun x ↦ if ‖G x‖ ≤ w ⌊x⌋ then G x else 0
  have hG'_meas : Measurable G' := by
    have hfloor_meas : Measurable (fun x : ℝ ↦ ⌊x⌋) :=
      Monotone.measurable fun _ _ hab ↦ Int.floor_mono hab
    have hfl : Measurable (fun x : ℝ ↦ w ⌊x⌋) :=
      (measurable_from_top (α := ℤ) (β := ℝ) (f := w)).comp hfloor_meas
    exact Measurable.ite (measurableSet_le hG.1.norm hfl) hG.1 measurable_zero
  have hae_block : ∀ k : ℤ, ∀ᵐ x ∂(volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))),
      G' x = G x := fun k ↦ by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    have hae := ae_le_essSup
      (f := fun x : ℝ ↦ (‖G x‖₊ : ℝ≥0∞))
      (μ := volume.restrict (Set.Ioo (k : ℝ) ((k : ℝ) + 1)))
    rw [ae_restrict_iff' measurableSet_Ioo] at hae ⊢
    filter_upwards [hae] with x hx hmem
    have hle : ‖G x‖ ≤ w k := by
      have h1 := ENNReal.toReal_mono (hG.wienerBlock_ne_top k) (hx hmem)
      simpa [w, wienerBlock_def] using h1
    have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hmem.1.le, hmem.2⟩
    simp [G', hfl, hle]
  have hae : G' =ᵐ[volume] G := by
    rw [Filter.EventuallyEq, ae_iff]
    have huniv : {x : ℝ | ¬G' x = G x} =
        ⋃ k : ℤ, ({x : ℝ | ¬G' x = G x} ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ico]
      exact ⟨fun h ↦ ⟨⌊x⌋, h, Int.floor_le x, Int.lt_floor_add_one x⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [huniv]
    refine measure_iUnion_null fun k ↦ ?_
    have hk := (ae_restrict_iff' measurableSet_Ico).mp (hae_block k)
    rw [ae_iff] at hk
    simpa only [not_imp, and_comm, Set.inter_def, Set.mem_ofPred_eq] using hk
  have hdom : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖G' (x + k)‖ ≤ w k := fun k x hx ↦ by
    have hfl : ⌊x + (k : ℝ)⌋ = k := Int.floor_eq_iff.mpr
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    dsimp only [G']
    rw [hfl]
    split_ifs with hle
    · exact hle
    · simp only [norm_zero]; exact ENNReal.toReal_nonneg
  exact ⟨G', hae, Gabor.memWienerShiftSpace_iff.mpr
    ⟨hG'_meas.aestronglyMeasurable, w, fun _ ↦ ENNReal.toReal_nonneg,
      hG.summable_wienerBlock_toReal, hdom⟩, hdom⟩

end Papers.arxiv_2404_00585
