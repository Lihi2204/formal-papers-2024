module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.Defs

import Mathlib.Analysis.PSeries

/-!
# Weight Sequence Examples and Guarded Lorentz Norm Properties

This module develops concrete weight sequences (`harmonicWeight`, `invSqrtWeight`, `shiftedWeight`),
the weighted rearranged sequence bridge `lorentzTermSeq` / `lorentzTermLp` to Mathlib's `lp`, and
the algebraic, monotonicity, and Minkowski inequalities for `eLorentzPermSum`, `eLorentzNorm`, and
`MemLorentzSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal

/-! ### Concrete weight sequences and shifted weights -/

/-- The harmonic weight sequence `i ↦ 1 / (i + 1 : ℝ)`. -/
noncomputable def harmonicWeight : WeightSequence where
  toFun i := 1 / (i + 1 : ℝ)
  pos' _ := by positivity
  zero_eq_one' := by simp
  antitone' _ _ hij := by dsimp only; gcongr
  tendsto_zero' := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  not_summable' := by
    intro h
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using h))

@[simp]
theorem harmonicWeight_apply (i : ℕ) : harmonicWeight i = 1 / (i + 1 : ℝ) :=
  rfl

/-- The inverse square-root weight sequence `i ↦ 1 / Real.sqrt (i + 1 : ℝ)`. -/
noncomputable def invSqrtWeight : WeightSequence where
  toFun i := 1 / Real.sqrt (i + 1 : ℝ)
  pos' _ := by positivity
  zero_eq_one' := by simp
  antitone' _ _ hij := by dsimp only; gcongr
  tendsto_zero' := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  not_summable' := by
    intro h
    apply harmonicWeight.not_summable
    refine h.of_nonneg_of_le (fun i ↦ harmonicWeight.nonneg i) fun i ↦ ?_
    have hpos : (0 : ℝ) < Real.sqrt (i + 1 : ℝ) := by positivity
    have hle : Real.sqrt (i + 1 : ℝ) ≤ i + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      nlinarith
    exact one_div_le_one_div_of_le hpos hle

@[simp]
theorem invSqrtWeight_apply (i : ℕ) : invSqrtWeight i = 1 / Real.sqrt (i + 1 : ℝ) :=
  rfl

/-- The tail-shifted weight `i ↦ w (k + i)` associated to a weight sequence `w` and offset `k`. -/
def shiftedWeight (w : WeightSequence) (k : ℕ) : ℕ → ℝ :=
  fun i ↦ w (k + i)

/-- Definitional unfolding of `shiftedWeight`. -/
theorem shiftedWeight_def (w : WeightSequence) (k : ℕ) :
    shiftedWeight w k = fun i ↦ w (k + i) :=
  rfl

/-- Pointwise evaluation of `shiftedWeight`. -/
@[simp, grind =]
theorem shiftedWeight_apply (w : WeightSequence) (k i : ℕ) :
    shiftedWeight w k i = w (k + i) :=
  rfl

/-- Every entry of a shifted weight sequence is strictly positive. -/
theorem shiftedWeight_pos (w : WeightSequence) (k i : ℕ) : 0 < shiftedWeight w k i :=
  w.pos (k + i)

/-- Every entry of a shifted weight sequence is nonnegative. -/
theorem shiftedWeight_nonneg (w : WeightSequence) (k i : ℕ) : 0 ≤ shiftedWeight w k i :=
  w.nonneg (k + i)

/-- A shifted weight sequence is antitone. -/
theorem shiftedWeight_antitone (w : WeightSequence) (k : ℕ) : Antitone (shiftedWeight w k) :=
  fun _ _ hij ↦ w.antitone (Nat.add_le_add_left hij k)

/-- Any shifted weight entry is bounded above by the corresponding unshifted weight entry. -/
theorem shiftedWeight_le (w : WeightSequence) (k i : ℕ) : shiftedWeight w k i ≤ w i :=
  w.antitone (Nat.le_add_left i k)

/-- Shifting by `0` leaves a weight sequence unchanged. -/
@[simp]
theorem shiftedWeight_zero (w : WeightSequence) : shiftedWeight w 0 = w := by
  ext i
  simp [shiftedWeight_apply]

/-- The shifted weight sequence still has a divergent series. -/
theorem shiftedWeight_not_summable (w : WeightSequence) (k : ℕ) :
    ¬ Summable (shiftedWeight w k) := by
  intro h
  apply w.not_summable
  rw [← summable_nat_add_iff k]
  exact h.congr fun n ↦ by simp [shiftedWeight_apply, add_comm]

/-! ### Weighted rearranged sequences and bridge to Mathlib's `lp` -/

/-- The weighted rearranged sequence `i ↦ a (σ i) * (w i) ^ (1 / p)` entering the Lorentz
`(p, w)`-norm. -/
noncomputable def lorentzTermSeq (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) : ℕ → ℝ :=
  fun i ↦ a (σ i) * (w i) ^ (1 / p)

/-- Definitional unfolding of `lorentzTermSeq`. -/
theorem lorentzTermSeq_def (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) :
    lorentzTermSeq a p w σ = fun i ↦ a (σ i) * (w i) ^ (1 / p) :=
  rfl

/-- Pointwise evaluation of `lorentzTermSeq`. -/
@[simp, grind =]
theorem lorentzTermSeq_apply (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ) :
    lorentzTermSeq a p w σ i = a (σ i) * (w i) ^ (1 / p) :=
  rfl

/-- Raising `|lorentzTermSeq a p w σ i|` to the `p`-th power recovers `|a (σ i)| ^ p * w i`. -/
theorem abs_lorentzTermSeq_rpow {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} {i : ℕ}
    (hw : 0 ≤ w i) (σ : ℕ → ℕ) :
    |lorentzTermSeq a p w σ i| ^ p = |a (σ i)| ^ p * w i := by
  have hw_rpow : 0 ≤ (w i) ^ (1 / p) := Real.rpow_nonneg hw _
  rw [lorentzTermSeq_apply, abs_mul, abs_of_nonneg hw_rpow,
    Real.mul_rpow (abs_nonneg _) hw_rpow, ← Real.rpow_mul hw, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Characterization of `Memℓp` for `lorentzTermSeq` when `0 < p` and `w` is nonnegative. -/
theorem memℓp_lorentzTermSeq_iff_of_pos {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) (σ : ℕ → ℕ) :
    Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p) ↔
      Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [memℓp_gen_iff hp_toReal, ENNReal.toReal_ofReal hp.le]
  refine summable_congr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_lorentzTermSeq_rpow hp (hw i) σ]

/-- Characterization of `Memℓp` for `lorentzTermSeq` when `1 ≤ p` and `w` is nonnegative. -/
theorem memℓp_lorentzTermSeq_iff {a : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) (σ : ℕ → ℕ) :
    Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p) ↔
      Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) :=
  memℓp_lorentzTermSeq_iff_of_pos (zero_lt_one.trans_le hp) hw σ

/-- View `lorentzTermSeq a p w σ` as an element of `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p)`. -/
noncomputable def lorentzTermLp (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p) :=
  ⟨lorentzTermSeq a p w σ, h⟩

/-- Definitional unfolding of `lorentzTermLp`. -/
theorem lorentzTermLp_def (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) :
    lorentzTermLp a p w σ h = ⟨lorentzTermSeq a p w σ, h⟩ :=
  rfl

@[simp]
theorem coeFn_lorentzTermLp (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) :
    ⇑(lorentzTermLp a p w σ h) = lorentzTermSeq a p w σ :=
  rfl

@[simp, grind =]
theorem lorentzTermLp_apply (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) (i : ℕ) :
    lorentzTermLp a p w σ h i = a (σ i) * (w i) ^ (1 / p) :=
  rfl

/-- The `p`-th power of the `ℓ^p`-norm of `⟨lorentzTermSeq a p w σ, h⟩` equals the weighted series
`∑' i, |a (σ i)| ^ p * w i`. -/
theorem norm_lorentzTermLp_rpow {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) :
    ‖(⟨lorentzTermSeq a p w σ, h⟩ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))‖ ^ p =
      ∑' i : ℕ, |a (σ i)| ^ p * w i := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  have hnorm := lp.norm_rpow_eq_tsum hp_toReal
    (⟨lorentzTermSeq a p w σ, h⟩ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
  rw [ENNReal.toReal_ofReal hp.le] at hnorm
  rw [hnorm]
  refine tsum_congr fun i ↦ ?_
  exact abs_lorentzTermSeq_rpow hp (hw i) σ

/-- The `ℓ^p`-norm of `lorentzTermLp a p w σ h` equals `(∑' i, |a (σ i)| ^ p * w i) ^ (1 / p)`. -/
theorem norm_lorentzTermLp_eq {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) (σ : ℕ → ℕ)
    (h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p)) :
    ‖lorentzTermLp a p w σ h‖ = (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) := by
  have hnonneg : 0 ≤ ‖lorentzTermLp a p w σ h‖ := lp.norm_nonneg' _
  have hrpow := norm_lorentzTermLp_rpow hp hw σ h
  calc
    ‖lorentzTermLp a p w σ h‖ = (‖lorentzTermLp a p w σ h‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hnonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ = (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) := by
      rw [lorentzTermLp_def, hrpow]

/-! ### Guarded `ℝ≥0∞`-valued Lorentz norm and membership properties -/

/-- Any finite partial sum of `|a (σ i)| ^ p * w i` is bounded by `eLorentzPermSum a p w σ`. -/
theorem sum_le_eLorentzPermSum {a : ℕ → ℝ} {p : ℝ} {w : ℕ → ℝ} {σ : ℕ → ℕ} {s : Finset ℕ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ENNReal.ofReal (∑ i ∈ s, |a (σ i)| ^ p * w i) ≤ eLorentzPermSum a p w σ := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ mul_nonneg (by positivity) (hw i hi))]
  exact sum_le_tsum s

/-- Any prefix partial sum `∑ i ∈ range n, |a (σ i)| ^ p * w i` is bounded by
`eLorentzPermSum a p w σ`. -/
theorem sum_range_le_eLorentzPermSum (a : ℕ → ℝ) (p : ℝ) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (σ : ℕ → ℕ) (n : ℕ) :
    ENNReal.ofReal (∑ i ∈ range n, |a (σ i)| ^ p * w i) ≤ eLorentzPermSum a p w σ :=
  sum_le_eLorentzPermSum fun i _ ↦ hw i

/-- When `i ↦ |a (σ i)| ^ p * w i` is summable and nonnegative, `eLorentzPermSum` equals
`ENNReal.ofReal (∑' i, |a (σ i)| ^ p * w i)`. -/
theorem eLorentzPermSum_eq_of_summable {a : ℕ → ℝ} {p : ℝ} {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) {σ : ℕ → ℕ}
    (hs : Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i)) :
    eLorentzPermSum a p w σ = ENNReal.ofReal (∑' i : ℕ, |a (σ i)| ^ p * w i) := by
  rw [eLorentzPermSum_def,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (by positivity) (hw i)) hs]

/-- For nonnegative weights, `eLorentzPermSum a p w σ ≠ ⊤` if and only if the corresponding real
series is summable. -/
theorem eLorentzPermSum_ne_top_iff {a : ℕ → ℝ} {p : ℝ} {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (σ : ℕ → ℕ) :
    eLorentzPermSum a p w σ ≠ ⊤ ↔ Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) := by
  let g : ℕ → ℝ≥0 := fun i ↦ ⟨|a (σ i)| ^ p * w i, mul_nonneg (by positivity) (hw i)⟩
  have hcast : ∀ i : ℕ, ENNReal.ofReal (|a (σ i)| ^ p * w i) = (g i : ℝ≥0∞) := fun i ↦
    (ENNReal.coe_nnreal_eq (g i)).symm
  rw [eLorentzPermSum_def]
  simp_rw [hcast]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  rfl

/-- For nonnegative weights, `eLorentzPermSum a p w σ < ⊤` if and only if the corresponding real
series is summable. -/
theorem eLorentzPermSum_lt_top_iff {a : ℕ → ℝ} {p : ℝ} {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (σ : ℕ → ℕ) :
    eLorentzPermSum a p w σ < ⊤ ↔ Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) := by
  rw [lt_top_iff_ne_top, eLorentzPermSum_ne_top_iff hw]

/-- `eLorentzPermSum` vanishes on the zero sequence for `p > 0`. -/
theorem eLorentzPermSum_zero {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (σ : ℕ → ℕ) :
    eLorentzPermSum 0 p w σ = 0 := by
  simp [eLorentzPermSum_def, Real.zero_rpow hp.ne']

/-- `eLorentzPermSum` is invariant under negation. -/
theorem eLorentzPermSum_neg (a : ℕ → ℝ) (p : ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) :
    eLorentzPermSum (-a) p w σ = eLorentzPermSum a p w σ := by
  simp [eLorentzPermSum_def]

/-- Scaling behavior of `eLorentzPermSum`. -/
theorem eLorentzPermSum_smul (p : ℝ) (c : ℝ) (a : ℕ → ℝ) (w : ℕ → ℝ) (σ : ℕ → ℕ) :
    eLorentzPermSum (c • a) p w σ = ENNReal.ofReal (|c| ^ p) * eLorentzPermSum a p w σ := by
  rw [eLorentzPermSum_def, eLorentzPermSum_def, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hc : 0 ≤ |c| ^ p := Real.rpow_nonneg (abs_nonneg c) p
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _), mul_assoc,
    ENNReal.ofReal_mul hc]

/-- Monotonicity of `eLorentzPermSum` under pointwise coordinate and weight inequalities. -/
theorem eLorentzPermSum_mono {a b : ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p) {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ i : ℕ, 0 ≤ w₁ i) (hab : ∀ i : ℕ, |a i| ≤ |b i|) (hw : ∀ i : ℕ, w₁ i ≤ w₂ i)
    (σ : ℕ → ℕ) :
    eLorentzPermSum a p w₁ σ ≤ eLorentzPermSum b p w₂ σ := by
  refine tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hab (σ i)) hp) (hw i) (hw₁ i) (by positivity)

/-- Raising `eLorentzNorm p w a` to the `p`-th power gives the supremum over permutations. -/
theorem eLorentzNorm_rpow {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (a : ℕ → ℝ) :
    eLorentzNorm p w a ^ p = ⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ := by
  rw [eLorentzNorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Every permutation sum is bounded by `eLorentzNorm p w a ^ p`. -/
theorem eLorentzPermSum_perm_le_eLorentzNorm_rpow {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (a : ℕ → ℝ)
    (τ : Equiv.Perm ℕ) :
    eLorentzPermSum a p w τ ≤ eLorentzNorm p w a ^ p := by
  rw [eLorentzNorm_rpow hp]
  exact le_iSup (fun σ : Equiv.Perm ℕ ↦ eLorentzPermSum a p w σ) τ

/-- The `ℝ≥0∞`-valued Lorentz norm of `0` is `0`. -/
@[simp]
theorem eLorentzNorm_zero {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) : eLorentzNorm p w 0 = 0 := by
  rw [eLorentzNorm_def]
  have hzero : (⨆ σ : Equiv.Perm ℕ, eLorentzPermSum 0 p w σ) = 0 := by
    simp [eLorentzPermSum_zero hp]
  rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- The `ℝ≥0∞`-valued Lorentz norm is invariant under negation. -/
@[simp]
theorem eLorentzNorm_neg (p : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) :
    eLorentzNorm p w (-a) = eLorentzNorm p w a := by
  simp [eLorentzNorm_def, eLorentzPermSum_neg]

/-- Positive homogeneity of `eLorentzNorm`. -/
theorem eLorentzNorm_smul {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    eLorentzNorm p w (c • a) = ENNReal.ofReal |c| * eLorentzNorm p w a := by
  rw [eLorentzNorm_def, eLorentzNorm_def]
  have hsum : (⨆ σ : Equiv.Perm ℕ, eLorentzPermSum (c • a) p w σ) =
      ENNReal.ofReal (|c| ^ p) * ⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ := by
    simp_rw [eLorentzPermSum_smul p c a w]
    rw [← ENNReal.mul_iSup]
  rw [hsum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg c) hp.le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Minkowski's triangle inequality for `eLorentzNorm` when `1 ≤ p` and `w ≥ 0`. -/
theorem eLorentzNorm_add_le {p : ℝ} (hp : 1 ≤ p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    (a b : ℕ → ℝ) :
    eLorentzNorm p w (a + b) ≤ eLorentzNorm p w a + eLorentzNorm p w b := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [eLorentzNorm_def, one_div, ENNReal.rpow_inv_le_iff hp_pos]
  refine iSup_le fun σ ↦ ?_
  rw [eLorentzPermSum_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp_pos, ← one_div]
  let f : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (|a (σ i)| * (w i) ^ (1 / p))
  let g : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (|b (σ i)| * (w i) ^ (1 / p))
  have hterm : ∀ i : ℕ, ENNReal.ofReal (|(a + b) (σ i)| ^ p * w i) ≤ (f i + g i) ^ p := by
    intro i
    have hwi : 0 ≤ (w i) ^ (1 / p) := Real.rpow_nonneg (hw i) _
    have hmul_eq : ∀ x : ℝ, (|x| * (w i) ^ (1 / p)) ^ p = |x| ^ p * w i := fun x ↦ by
      rw [Real.mul_rpow (abs_nonneg x) hwi, ← Real.rpow_mul (hw i), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
    have hle_real : |(a + b) (σ i)| * (w i) ^ (1 / p) ≤
        |a (σ i)| * (w i) ^ (1 / p) + |b (σ i)| * (w i) ^ (1 / p) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le (a (σ i)) (b (σ i))) hwi
    have hle_enn : ENNReal.ofReal (|(a + b) (σ i)| * (w i) ^ (1 / p)) ≤ f i + g i := by
      rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hwi) (mul_nonneg (abs_nonneg _) hwi)]
      exact ENNReal.ofReal_le_ofReal hle_real
    calc
      ENNReal.ofReal (|(a + b) (σ i)| ^ p * w i)
        = (ENNReal.ofReal (|(a + b) (σ i)| * (w i) ^ (1 / p))) ^ p := by
          rw [← hmul_eq ((a + b) (σ i)),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) hwi) hp_pos.le]
      _ ≤ (f i + g i) ^ p := ENNReal.rpow_le_rpow hle_enn hp_pos.le
  have hfp : ∀ i : ℕ, f i ^ p = ENNReal.ofReal (|a (σ i)| ^ p * w i) := fun i ↦ by
    have hwi : 0 ≤ (w i) ^ (1 / p) := Real.rpow_nonneg (hw i) _
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) hwi) hp_pos.le,
      Real.mul_rpow (abs_nonneg _) hwi, ← Real.rpow_mul (hw i), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  have hgp : ∀ i : ℕ, g i ^ p = ENNReal.ofReal (|b (σ i)| ^ p * w i) := fun i ↦ by
    have hwi : 0 ≤ (w i) ^ (1 / p) := Real.rpow_nonneg (hw i) _
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) hwi) hp_pos.le,
      Real.mul_rpow (abs_nonneg _) hwi, ← Real.rpow_mul (hw i), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  have hfa : (∑ i ∈ s, f i ^ p) ^ (1 / p) ≤ eLorentzNorm p w a := by
    rw [one_div, ENNReal.rpow_inv_le_iff hp_pos]
    refine le_trans ?_ (eLorentzPermSum_perm_le_eLorentzNorm_rpow hp_pos w a σ)
    simp_rw [hfp]
    exact sum_le_tsum s
  have hgb : (∑ i ∈ s, g i ^ p) ^ (1 / p) ≤ eLorentzNorm p w b := by
    rw [one_div, ENNReal.rpow_inv_le_iff hp_pos]
    refine le_trans ?_ (eLorentzPermSum_perm_le_eLorentzNorm_rpow hp_pos w b σ)
    simp_rw [hgp]
    exact sum_le_tsum s
  calc
    (∑ i ∈ s, ENNReal.ofReal (|(a + b) (σ i)| ^ p * w i)) ^ (1 / p)
      ≤ (∑ i ∈ s, (f i + g i) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ ↦ hterm i) (one_div_nonneg.mpr hp_pos.le)
    _ ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) + (∑ i ∈ s, g i ^ p) ^ (1 / p) := ENNReal.Lp_add_le s f g hp
    _ ≤ eLorentzNorm p w a + eLorentzNorm p w b := add_le_add hfa hgb

/-- Monotonicity of `eLorentzNorm` under pointwise coordinate and weight bounds. -/
theorem eLorentzNorm_mono {a b : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w₁ w₂ : ℕ → ℝ}
    (hw₁ : ∀ i : ℕ, 0 ≤ w₁ i) (hab : ∀ i : ℕ, |a i| ≤ |b i|) (hw : ∀ i : ℕ, w₁ i ≤ w₂ i) :
    eLorentzNorm p w₁ a ≤ eLorentzNorm p w₂ b := by
  rw [eLorentzNorm_def, eLorentzNorm_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp.le)
  exact iSup_mono fun σ ↦ eLorentzPermSum_mono hp.le hw₁ hab hw σ

/-- If `eLorentzNorm p w a = 0` with `0 < p` and `0 < w 0`, then `a` vanishes everywhere. -/
theorem eq_zero_of_eLorentzNorm_eq_zero {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} (hw0 : 0 < w 0)
    {a : ℕ → ℝ} (ha : eLorentzNorm p w a = 0) :
    a = 0 := by
  ext k
  let τ : Equiv.Perm ℕ := Equiv.swap 0 k
  have hle : ENNReal.ofReal (|a k| ^ p * w 0) ≤ eLorentzNorm p w a ^ p := by
    calc
      ENNReal.ofReal (|a k| ^ p * w 0) = ENNReal.ofReal (|a (τ 0)| ^ p * w 0) := by
        simp [τ]
      _ ≤ eLorentzPermSum a p w τ :=
        le_tsum (fun i : ℕ ↦ ENNReal.ofReal (|a (τ i)| ^ p * w i)) 0
      _ ≤ eLorentzNorm p w a ^ p := eLorentzPermSum_perm_le_eLorentzNorm_rpow hp w a τ
  rw [ha, ENNReal.zero_rpow_of_pos hp, le_zero_iff, ENNReal.ofReal_eq_zero] at hle
  have hzero : |a k| ^ p * w 0 = 0 := le_antisymm hle (mul_nonneg (by positivity) hw0.le)
  rcases mul_eq_zero.mp hzero with hpow | hwz
  · exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hpow)
  · exact absurd hwz hw0.ne'

/-- `MemLorentzSeq` holds if and only if all finite partial sums over permutations and finite
index sets share a uniform upper bound. -/
theorem memLorentzSeq_iff_exists_finset_le {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) {a : ℕ → ℝ} :
    MemLorentzSeq p w a ↔
      ∃ C : ℝ, ∀ (σ : Equiv.Perm ℕ) (s : Finset ℕ), ∑ i ∈ s, |a (σ i)| ^ p * w i ≤ C := by
  constructor
  · intro ha
    have hrpow_lt : eLorentzNorm p w a ^ p < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp.le ha.ne
    refine ⟨(eLorentzNorm p w a ^ p).toReal, fun σ s ↦ ?_⟩
    have hle : ENNReal.ofReal (∑ i ∈ s, |a (σ i)| ^ p * w i) ≤ eLorentzNorm p w a ^ p :=
      (sum_le_eLorentzPermSum fun i _ ↦ hw i).trans
        (eLorentzPermSum_perm_le_eLorentzNorm_rpow hp w a σ)
    rw [← ENNReal.ofReal_toReal hrpow_lt.ne] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  · rintro ⟨C, hC⟩
    have hsup : (⨆ σ : Equiv.Perm ℕ, eLorentzPermSum a p w σ) ≤ ENNReal.ofReal C := by
      refine iSup_le fun σ ↦ ?_
      rw [eLorentzPermSum_def, tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity) (hw i)]
      exact ENNReal.ofReal_le_ofReal (hC σ s)
    rw [memLorentzSeq_iff, eLorentzNorm_def]
    exact lt_of_le_of_lt (ENNReal.rpow_le_rpow hsup (one_div_nonneg.mpr hp.le))
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top)

/-- `MemLorentzSeq` holds if and only if the set of finite partial sums over all permutations and
`Finset ℕ` is bounded above. -/
theorem memLorentzSeq_iff_bddAbove_finset {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw : ∀ i : ℕ, 0 ≤ w i) {a : ℕ → ℝ} :
    MemLorentzSeq p w a ↔
      BddAbove (Set.range fun x : Equiv.Perm ℕ × Finset ℕ ↦ ∑ i ∈ x.2, |a (x.1 i)| ^ p * w i) := by
  rw [memLorentzSeq_iff_exists_finset_le hp hw]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨⟨σ, s⟩, rfl⟩
    exact hC σ s
  · rintro ⟨C, hC⟩
    exact ⟨C, fun σ s ↦ hC ⟨(σ, s), rfl⟩⟩

namespace MemLorentzSeq

/-- The zero sequence belongs to every Lorentz space (`p > 0`). -/
theorem zero {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) : MemLorentzSeq p w 0 := by
  rw [memLorentzSeq_iff, eLorentzNorm_zero hp]
  exact ENNReal.zero_lt_top

/-- `MemLorentzSeq` is closed under negation. -/
theorem neg {p : ℝ} {w : ℕ → ℝ} {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) :
    MemLorentzSeq p w (-a) := by
  simpa [memLorentzSeq_iff, eLorentzNorm_neg] using ha

/-- `MemLorentzSeq` is closed under addition when `1 ≤ p` and `w ≥ 0`. -/
theorem add {p : ℝ} (hp : 1 ≤ p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i) {a b : ℕ → ℝ}
    (ha : MemLorentzSeq p w a) (hb : MemLorentzSeq p w b) :
    MemLorentzSeq p w (a + b) :=
  lt_of_le_of_lt (eLorentzNorm_add_le hp hw a b) (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)

/-- `MemLorentzSeq` is closed under subtraction when `1 ≤ p` and `w ≥ 0`. -/
theorem sub {p : ℝ} (hp : 1 ≤ p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i) {a b : ℕ → ℝ}
    (ha : MemLorentzSeq p w a) (hb : MemLorentzSeq p w b) :
    MemLorentzSeq p w (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hp hw hb.neg

/-- `MemLorentzSeq` is closed under scalar multiplication when `0 < p`. -/
theorem smul {p : ℝ} (hp : 0 < p) (w : ℕ → ℝ) (c : ℝ) {a : ℕ → ℝ}
    (ha : MemLorentzSeq p w a) :
    MemLorentzSeq p w (c • a) := by
  rw [memLorentzSeq_iff, eLorentzNorm_smul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha

/-- Domination: if `|a i| ≤ |b i|` and `w₁ i ≤ w₂ i` for all `i`, then `MemLorentzSeq p w₂ b`
implies `MemLorentzSeq p w₁ a`. -/
theorem mono {p : ℝ} (hp : 0 < p) {w₁ w₂ : ℕ → ℝ} (hw₁ : ∀ i : ℕ, 0 ≤ w₁ i)
    {a b : ℕ → ℝ} (hb : MemLorentzSeq p w₂ b) (hab : ∀ i : ℕ, |a i| ≤ |b i|)
    (hw : ∀ i : ℕ, w₁ i ≤ w₂ i) :
    MemLorentzSeq p w₁ a :=
  lt_of_le_of_lt (eLorentzNorm_mono hp hw₁ hab hw) hb

/-- Every permutation produces a summable weighted `p`-power series when `MemLorentzSeq p w a`. -/
theorem summable_perm {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) (σ : Equiv.Perm ℕ) :
    Summable (fun i : ℕ ↦ |a (σ i)| ^ p * w i) := by
  rw [← eLorentzPermSum_lt_top_iff hw σ]
  exact lt_of_le_of_lt (eLorentzPermSum_perm_le_eLorentzNorm_rpow hp w a σ)
    (ENNReal.rpow_lt_top_of_nonneg hp.le ha.ne)

/-- Bridge to `Memℓp`: when `MemLorentzSeq p w a`, `lorentzTermSeq a p w σ` lies in `ℓ^p`. -/
theorem memℓp_lorentzTermSeq {p : ℝ} (hp : 1 ≤ p) {w : ℕ → ℝ} (hw : ∀ i : ℕ, 0 ≤ w i)
    {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) (σ : Equiv.Perm ℕ) :
    Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p) :=
  (memℓp_lorentzTermSeq_iff hp hw σ).mpr (ha.summable_perm (zero_lt_one.trans_le hp) hw σ)

end MemLorentzSeq

end Papers.arxiv_2406_09565
