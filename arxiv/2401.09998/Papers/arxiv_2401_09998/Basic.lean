module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, and Yuan Tan,
   "On the anti-concentration functions of some familiar families of distributions",
   arXiv:2401.09998 (2024-01-18), https://arxiv.org/abs/2401.09998.
   Original paper copyright (c) 2024 Ze-Chun Hu, Renming Song, and Yuan Tan, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf

import TauCeti.MeasureTheory.Measure.Real

/-!
# Anti-Concentration Functions of Families of Distributions

Common definitions and general measure-transport/infimum lemmas for the anti-concentration
function
$A(y) = \inf_\alpha \mathbf{P}(|X_\alpha - \mathbf{E}[X_\alpha]| \ge y
\sqrt{\mathrm{Var}(X_\alpha)})$
studied in Ze-Chun Hu, Renming Song, and Yuan Tan, *On the anti-concentration functions of some
familiar families of distributions* (`arXiv:2401.09998`, staged at
`main.tex`, dated `2024-01-18`).

## Main declarations

- `Papers.arxiv_2401_09998.antiConcProb`: standardized tail probability
  $\mathbf{P}(|X - \mathbf{E}[X]| \ge y \sqrt{\mathrm{Var}(X)})$ for a real random variable `X`
  under `P`.
- `Papers.arxiv_2401_09998.HasLaw.antiConcProb_eq`: invariance of `antiConcProb` under `HasLaw`.
- `Papers.arxiv_2401_09998.antiConcProb_eq_one_sub_measureReal_Ioo`,
  `Papers.arxiv_2401_09998.antiConcProb_eq_cdf_add_one_sub_cdf`,
  `Papers.arxiv_2401_09998.antiConcProb_eq_measureReal_Ici_of_ae_pos`,
  `Papers.arxiv_2401_09998.antiConcProb_map_natCast_le_one_sub_zero`: complementary-interval, CDF,
  positive-support, and natural-valued upper-bound reductions.
- `Papers.arxiv_2401_09998.antiConcFun`: infimum
  $\inf_\alpha \mathbf{P}(|X_\alpha - \mathbf{E}[X_\alpha]| \ge
  y \sqrt{\mathrm{Var}(X_\alpha)})$ over a parameter family.
- `Papers.arxiv_2401_09998.antiConcFun_congr_law`, `Papers.arxiv_2401_09998.antiConcFun_eq_const`,
  `Papers.arxiv_2401_09998.antiConcFun_eq_zero_of_le_tendsto`: law-congruence, constant-family, and
  vanishing-limit criteria for evaluating `antiConcFun`.

## Source correspondence

- `main.tex`, Abstract and Section 1 (`lines 70-125`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2401_09998

/-! ### Standardized Anti-Concentration Probability -/

section AntiConcProb

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The standardized anti-concentration probability
$\mathbf{P}(|X - \mathbf{E}[X]| \ge y \sqrt{\mathrm{Var}(X)})$ of a real-valued random variable
`X` under a measure `P`. -/
def antiConcProb (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) : ℝ :=
  P.real {ω | y * √Var[X; P] ≤ |X ω - P[X]|}

/-- Definitional unfolding of `Papers.arxiv_2401_09998.antiConcProb`. -/
theorem antiConcProb_def (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    antiConcProb P X y = P.real {ω | y * √Var[X; P] ≤ |X ω - P[X]|} :=
  rfl

/-- Every anti-concentration probability is nonnegative. -/
theorem antiConcProb_nonneg (P : Measure Ω) (X : Ω → ℝ) (y : ℝ) :
    0 ≤ antiConcProb P X y :=
  measureReal_nonneg

/-- Under a probability measure, every anti-concentration probability is at most `1`. -/
theorem antiConcProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (y : ℝ) :
    antiConcProb P X y ≤ 1 := by
  rw [antiConcProb_def]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Two random variables with the same law have the same anti-concentration probability. -/
theorem HasLaw.antiConcProb_eq {P : Measure Ω} {X : Ω → ℝ} {μ : Measure ℝ}
    (hX : HasLaw X μ P) (y : ℝ) :
    antiConcProb P X y = antiConcProb μ id y := by
  rw [antiConcProb_def, antiConcProb_def, hX.integral_eq, hX.variance_eq]
  simpa only [id_eq] using hX.measureReal_eq (p := fun x : ℝ ↦ y * √Var[id; μ] ≤ |x - ∫ t, t ∂μ|)
    (by measurability)

/-- `antiConcProb μ id y` is `1` minus the measure of the open central interval
`(m - y * √v, m + y * √v)`. -/
theorem antiConcProb_eq_one_sub_measureReal_Ioo (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (y : ℝ) :
    antiConcProb μ id y =
      1 - μ.real (Ioo (∫ x, x ∂μ - y * √Var[id; μ]) (∫ x, x ∂μ + y * √Var[id; μ])) := by
  set m := ∫ x, x ∂μ
  set r := y * √Var[id; μ]
  have hcompl : {x : ℝ | r ≤ |x - m|} = (Ioo (m - r) (m + r))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Ioo, not_and, not_lt]
    constructor
    · intro h hx
      rcases le_abs'.mp h with h1 | h1 <;> linarith
    · intro h
      by_contra! hlt
      rcases abs_lt.mp hlt with ⟨h1, h2⟩
      exact (h (by linarith)).not_gt (by linarith)
  rw [antiConcProb_def]
  change μ.real {x : ℝ | r ≤ |x - m|} = 1 - μ.real (Ioo (m - r) (m + r))
  rw [hcompl, measureReal_compl measurableSet_Ioo, probReal_univ]

/-- For an atomless probability measure on `ℝ` and `0 ≤ y`, `antiConcProb μ id y` splits into the
sum of the left CDF and right survival tail. -/
theorem antiConcProb_eq_cdf_add_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {y : ℝ} (hy : 0 ≤ y) :
    antiConcProb μ id y =
      cdf μ (∫ x, x ∂μ - y * √Var[id; μ]) + (1 - cdf μ (∫ x, x ∂μ + y * √Var[id; μ])) := by
  set m := ∫ x, x ∂μ
  set r := y * √Var[id; μ]
  have hr : 0 ≤ r := mul_nonneg hy (Real.sqrt_nonneg _)
  have hsplit : {x : ℝ | r ≤ |x - m|} = Iic (m - r) ∪ Ici (m + r) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs']
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have hic : μ.real (Ici (m + r)) = 1 - cdf μ (m + r) := by
    rw [measureReal_congr (Ioi_ae_eq_Ici.symm), Measure.measureReal_Ioi_eq_one_sub_cdf]
  rcases hr.eq_or_lt with hr0 | hrpos
  · have hcompl : Iic (m - r) ∪ Ici (m + r) = univ := by
      ext x
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true, ← hr0, sub_zero, add_zero]
      exact le_total x m
    rw [antiConcProb_def]
    change μ.real {x : ℝ | r ≤ |x - m|} = cdf μ (m - r) + (1 - cdf μ (m + r))
    rw [hsplit, hcompl, probReal_univ, ← hr0, sub_zero, add_zero]
    ring
  · have hdisj : Disjoint (Iic (m - r)) (Ici (m + r)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [mem_Iic.mp hx1, mem_Ici.mp hx2]
    rw [antiConcProb_def]
    change μ.real {x : ℝ | r ≤ |x - m|} = cdf μ (m - r) + (1 - cdf μ (m + r))
    rw [hsplit, measureReal_union hdisj measurableSet_Ici, ← cdf_eq_real, hic]

/-- When a probability measure is supported on `(0, ∞)` and the lower threshold is nonpositive,
`antiConcProb` reduces to the upper tail `[m + y * √v, ∞)`. -/
theorem antiConcProb_eq_measureReal_Ici_of_ae_pos (μ : Measure ℝ)
    (hpos : ∀ᵐ x ∂μ, 0 < x) {y : ℝ} (hy : 0 ≤ y)
    (hlow : ∫ x, x ∂μ - y * √Var[id; μ] ≤ 0) :
    antiConcProb μ id y = μ.real (Ici (∫ x, x ∂μ + y * √Var[id; μ])) := by
  set m := ∫ x, x ∂μ
  set r := y * √Var[id; μ]
  have hr : 0 ≤ r := mul_nonneg hy (Real.sqrt_nonneg _)
  have hae : {x : ℝ | r ≤ |x - m|} =ᵐ[μ] Ici (m + r) := by
    filter_upwards [hpos] with x hx
    simp only [Set.mem_Ici]
    change r ≤ |x - m| ↔ m + r ≤ x
    constructor
    · intro h
      rcases le_abs'.mp h with h1 | h1
      · exfalso
        linarith
      · linarith
    · intro h
      exact le_trans (by linarith) (le_abs_self (x - m))
  rw [antiConcProb_def]
  exact measureReal_congr hae

/-- For a natural-number-valued law whose central window strictly contains `0`, the
anti-concentration probability is bounded above by `1 - μ {0}`. -/
theorem antiConcProb_map_natCast_le_one_sub_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (y : ℝ)
    (hlow : ∫ x, x ∂μ.map (Nat.cast : ℕ → ℝ) - y * √Var[id; μ.map (Nat.cast : ℕ → ℝ)] < 0)
    (hhigh : 0 < ∫ x, x ∂μ.map (Nat.cast : ℕ → ℝ) + y * √Var[id; μ.map (Nat.cast : ℕ → ℝ)]) :
    antiConcProb (μ.map (Nat.cast : ℕ → ℝ)) id y ≤ 1 - μ.real {0} := by
  set ν := μ.map (Nat.cast : ℕ → ℝ)
  set m := ∫ x, x ∂ν
  set r := y * √Var[id; ν]
  have hle : 1 - ν.real (Ioo (m - r) (m + r)) ≤ 1 - μ.real {0} := by
    refine sub_le_sub_left ?_ 1
    have h0 : μ.real {0} ≤ ν.real {(0 : ℝ)} := by
      rw [map_measureReal_apply (Measurable.of_discrete) (measurableSet_singleton (0 : ℝ))]
      refine measureReal_mono ?_
      intro k hk
      simp_all
    have hmem : (0 : ℝ) ∈ Ioo (m - r) (m + r) := ⟨hlow, hhigh⟩
    exact h0.trans (measureReal_mono (singleton_subset_iff.mpr hmem))
  rw [antiConcProb_eq_one_sub_measureReal_Ioo ν y]
  simpa [ν, m, r] using hle

end AntiConcProb

/-! ### Anti-Concentration Function of a Parameterized Family -/

section AntiConcFun

/-- The anti-concentration function
`A(y) = \inf_{i} \mathbf{P}_i(|X_i - \mathbf{E}[X_i]| \ge y \sqrt{\mathrm{Var}(X_i)})`
of a parameterized family of random variables. -/
def antiConcFun {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ) : ℝ :=
  ⨅ i, antiConcProb (P i) (X i) y

/-- Definitional unfolding of `Papers.arxiv_2401_09998.antiConcFun`. -/
theorem antiConcFun_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ) :
    antiConcFun P X y = ⨅ i, antiConcProb (P i) (X i) y :=
  rfl

/-- Two families of random variables with identical pointwise laws have the same anti-concentration
function. -/
theorem antiConcFun_congr_law {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℝ} {μ : ι → Measure ℝ}
    (hX : ∀ i, HasLaw (X i) (μ i) (P i)) (y : ℝ) :
    antiConcFun P X y = antiConcFun μ (fun _ ↦ id) y := by
  rw [antiConcFun_def, antiConcFun_def]
  congr 1 with i
  exact HasLaw.antiConcProb_eq (hX i) y

/-- Every anti-concentration function takes nonnegative values. -/
theorem antiConcFun_nonneg {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ) :
    0 ≤ antiConcFun P X y := by
  rw [antiConcFun_def]
  exact Real.iInf_nonneg fun i ↦ antiConcProb_nonneg (P i) (X i) y

/-- Over a nonempty index type, `antiConcFun P X y` is the greatest lower bound of the pointwise
anti-concentration probabilities. -/
theorem isGLB_antiConcFun {ι : Type*} [Nonempty ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ) :
    IsGLB (Set.range fun i ↦ antiConcProb (P i) (X i) y) (antiConcFun P X y) := by
  rw [antiConcFun_def]
  exact isGLB_ciInf ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ antiConcProb_nonneg (P i) (X i) y⟩

/-- If every member of a nonempty family has the same anti-concentration probability `c`, then the
anti-concentration function equals `c`. -/
theorem antiConcFun_eq_const {ι : Type*} [Nonempty ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) {y c : ℝ}
    (h : ∀ i, antiConcProb (P i) (X i) y = c) :
    antiConcFun P X y = c := by
  rw [antiConcFun_def]
  simp_rw [h]
  exact ciInf_const

/-- If along a nontrivial filter in a parameter family the anti-concentration probabilities are
bounded above by a function tending to `0`, then `antiConcFun P X y = 0`. -/
theorem antiConcFun_eq_zero_of_le_tendsto {ι κ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ)
    {l : Filter κ} [l.NeBot] {f : κ → ι} {g : κ → ℝ}
    (hle : ∀ᶠ k in l, antiConcProb (P (f k)) (X (f k)) y ≤ g k)
    (hg : Tendsto g l (𝓝 0)) :
    antiConcFun P X y = 0 := by
  refine le_antisymm ?_ (antiConcFun_nonneg P X y)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨k, hle_k, hg_k⟩ := (hle.and (hg.eventually_lt_const hε)).exists
  have hbdd : BddBelow (Set.range fun i ↦ antiConcProb (P i) (X i) y) :=
    ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ antiConcProb_nonneg (P i) (X i) y⟩
  rw [antiConcFun_def]
  exact (ciInf_le hbdd (f k)).trans (hle_k.trans hg_k.le)

/-- Direct limit criterion for `antiConcFun P X y = 0`. -/
theorem antiConcFun_eq_zero_of_tendsto {ι κ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (y : ℝ)
    {l : Filter κ} [l.NeBot] {f : κ → ι}
    (h : Tendsto (fun k ↦ antiConcProb (P (f k)) (X (f k)) y) l (𝓝 0)) :
    antiConcFun P X y = 0 :=
  antiConcFun_eq_zero_of_le_tendsto P X y (Eventually.of_forall fun _ ↦ le_rfl) h

end AntiConcFun

end Papers.arxiv_2401_09998

end
