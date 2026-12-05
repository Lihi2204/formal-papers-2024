module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_02062.Defs
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling Concentration and Randomized Rounding Lemmas for `arXiv:2402.02062`

This module formalizes the three probabilistic building blocks used throughout `arXiv:2402.02062`,
proved unconditionally under standard Lean axioms via `CslibFrontier.Probability.Chernoff` and
`CslibFrontier.Probability.BoundedDifferences`:

## Main definitions

* `Papers.arxiv_2402_02062.samplePMF`: uniform with-replacement sample `S : Fin s → Fin n`.
* `Papers.arxiv_2402_02062.bernoulliBool`, `Papers.arxiv_2402_02062.roundingPMF`:
  independent Bernoulli randomized rounding of a fractional vector `y ∈ [0, 1]^n`.

## Main results

* `Papers.arxiv_2402_02062.sampling_lemma_1`: Sampling lemma for `Max-CUT`
  (`main.tex:233-238`).
* `Papers.arxiv_2402_02062.general_sampling`: General Sampling lemma for bounded real weights
  (`main.tex:473-478`).
* `Papers.arxiv_2402_02062.randomized_rounding_linear_tight`,
  `Papers.arxiv_2402_02062.randomized_rounding_linear`: Randomized Rounding lemma for linear
  constraints (`main.tex:305-308`).
-/

public section

namespace Papers.arxiv_2402_02062

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Sampling and Randomized Rounding Distributions -/

/-- Uniform with-replacement sample of `s` indices from `Fin n`. -/
noncomputable def samplePMF (n s : ℕ) [NeZero n] : PMF (Fin s → Fin n) :=
  Cslib.Probability.PMF.pi (fun _ : Fin s ↦ PMF.uniformOfFintype (Fin n))

/-- `samplePMF n s` coincides with `PMF.uniformOfFintype (Fin s → Fin n)`. -/
theorem samplePMF_eq_uniform (n s : ℕ) [NeZero n] :
    samplePMF n s = PMF.uniformOfFintype (Fin s → Fin n) := by
  simpa only [samplePMF] using
    (Cslib.Probability.PMF.pi_uniformOfFintype (ι := Fin s) (α := fun _ ↦ Fin n))

/-- Bernoulli distribution on `Bool` assigning probability `y` to `true` and `1 - y` to `false`,
for `y ∈ [0, 1]`. -/
noncomputable def bernoulliBool (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal y else ENNReal.ofReal (1 - y)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hy.1 (sub_nonneg.mpr hy.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Probability of `true` under `bernoulliBool y hy`. -/
@[simp] theorem bernoulliBool_true_toReal (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBool y hy true).toReal = y := by
  simp only [bernoulliBool, PMF.ofFintype_apply, ↓reduceIte, ENNReal.toReal_ofReal hy.1]

/-- Probability of `false` under `bernoulliBool y hy`. -/
@[simp] theorem bernoulliBool_false_toReal (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBool y hy false).toReal = 1 - y := by
  simp only [bernoulliBool, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hy.2)]

/-- Expected value of `boolToReal` under `bernoulliBool y hy` is `y`. -/
theorem bernoulliBool_expect_boolToReal (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b : Bool, (bernoulliBool y hy b).toReal * boolToReal b = y := by
  simp only [Fintype.sum_bool, bernoulliBool_true_toReal, bernoulliBool_false_toReal,
    boolToReal_true, boolToReal_false, mul_one, mul_zero, add_zero]

/-- Independent Bernoulli randomized rounding distribution of a fractional vector
`y : Fin n → [0, 1]` into `{0, 1}^n` (`main.tex:306-307`). -/
noncomputable def roundingPMF {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun i ↦ bernoulliBool (y i) (hy i))

/-- Linearity of expectation for linear forms under `roundingPMF`. -/
theorem roundingPMF_expect_linear {n : ℕ} (a y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ z : Fin n → Bool, (roundingPMF y hy z).toReal * (∑ i : Fin n, a i * boolToReal (z i)) =
      ∑ i : Fin n, a i * y i := by
  rw [roundingPMF, Cslib.Probability.PMF.sum_pi_mul_sum
    (p := fun i ↦ bernoulliBool (y i) (hy i)) (score := fun i b ↦ a i * boolToReal b)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ b : Bool, (bernoulliBool (y i) (hy i) b).toReal * (a i * boolToReal b)
      = a i * ∑ b : Bool, (bernoulliBool (y i) (hy i) b).toReal * boolToReal b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = a i * y i := by rw [bernoulliBool_expect_boolToReal]

/-! ### Core Multiplicative–Additive Chernoff Lemma for Uniform Sampling -/

/-- The mean of a sum of `s` i.i.d. uniform evaluations of `score : Fin n → ℝ`. -/
private theorem mean_samplePMF_sum {n s : ℕ} [NeZero n] (score : Fin n → ℝ) :
    ∑ _k : Fin s, ∑ j : Fin n, (PMF.uniformOfFintype (Fin n) j).toReal * score j =
      (s : ℝ) / (n : ℝ) * ∑ j : Fin n, score j := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcoord :
      ∑ j : Fin n, (PMF.uniformOfFintype (Fin n) j).toReal * score j =
        (∑ j : Fin n, score j) / (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul]
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Helper algebraic lower bound: `ε ^ 2 / (2 + ε) ≥ min ε (ε ^ 2) / 3` for all `ε > 0`. -/
private theorem min_div_three_le_sq_div_two_add {ε : ℝ} (hε : 0 < ε) :
    min ε (ε ^ 2) / 3 ≤ ε ^ 2 / (2 + ε) := by
  have h2ε : 0 < 2 + ε := by linarith
  rcases le_or_gt ε 1 with hle | hgt
  · have hmin : min ε (ε ^ 2) = ε ^ 2 := min_eq_right (by nlinarith)
    rw [hmin]
    exact div_le_div_of_nonneg_left (sq_nonneg ε) h2ε (by linarith)
  · have hmin : min ε (ε ^ 2) = ε := min_eq_left (by nlinarith)
    rw [hmin, div_le_div_iff₀ (by norm_num) h2ε]
    nlinarith

/-- Two-sided multiplicative–additive Chernoff bound for uniform with-replacement sampling of a
`[0, 1]`-valued function `score : Fin n → ℝ`. -/
private theorem samplePMF_sum_abs_sub_ge_le {n s : ℕ} [NeZero n]
    (score : Fin n → ℝ) (hscore : ∀ j, score j ∈ Set.Icc (0 : ℝ) 1)
    {A B ε : ℝ} (hA : (s : ℝ) / (n : ℝ) * (∑ j : Fin n, score j) ≤ A)
    (hB : 0 < B) (hε : 0 < ε) :
    ((samplePMF n s).toOuterMeasure
      {S | ε * (A + B) ≤
        |∑ k : Fin s, score (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, score j|}).toReal ≤
      2 * Real.exp (-(min ε (ε ^ 2) * B / 3)) := by
  set p := fun _ : Fin s ↦ PMF.uniformOfFintype (Fin n)
  set m := (s : ℝ) / (n : ℝ) * ∑ j : Fin n, score j
  set Δ := ε * (A + B)
  have hm_eq : ∑ k : Fin s, ∑ j : Fin n, (p k j).toReal * score j = m :=
    mean_samplePMF_sum score
  have hm0 : 0 ≤ m := by
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg n)) ?_
    exact Finset.sum_nonneg fun j _ ↦ (hscore j).1
  have hA0 : 0 ≤ A := hm0.trans hA
  have hΔpos : 0 < Δ := mul_pos hε (by linarith)
  have hscore' : ∀ (k : Fin s) (j : Fin n), j ∈ (p k).support → score j ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ j _ ↦ hscore j
  have hupper : ((pi p).toOuterMeasure {S | m + Δ ≤ ∑ k : Fin s, score (S k)}).toReal ≤
      Real.exp (-(min ε (ε ^ 2) * B / 3)) := by
    rcases eq_or_lt_of_le hm0 with hm_zero | hm_pos
    · have hall0 : ∀ S : Fin s → Fin n, ∑ k : Fin s, score (S k) = 0 := by
        have hsum_zero : (s : ℝ) = 0 ∨ ∑ j : Fin n, score j = 0 := by
          have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          have hmul : (s : ℝ) / (n : ℝ) * ∑ j : Fin n, score j = 0 := hm_zero.symm
          rcases mul_eq_zero.mp hmul with hsn | hsj
          · exact Or.inl ((div_eq_zero_iff.mp hsn).resolve_right hn)
          · exact Or.inr hsj
        intro S
        rcases hsum_zero with hs0 | hsj
        · have hs_nat : s = 0 := Nat.cast_eq_zero.mp hs0
          subst hs_nat
          simp
        · have hpt : ∀ j : Fin n, score j = 0 := fun j ↦
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hscore i).1).mp hsj j (Finset.mem_univ j)
          exact Finset.sum_eq_zero fun k _ ↦ hpt (S k)
      have hempty : {S : Fin s → Fin n | m + Δ ≤ ∑ k : Fin s, score (S k)} = ∅ := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hall0 S,
          ← hm_zero, zero_add]
        exact hΔpos
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · set δ := Δ / m
      have hδ0 : 0 ≤ δ := div_nonneg hΔpos.le hm_pos.le
      have h1δ : (1 + δ) * m = m + Δ := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        dsimp only [δ]
        field_simp
      have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul p (fun _ j ↦ score j) hscore'
        (μ := m) (δ := δ) (hm_eq.le) hδ0
      rw [h1δ] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum : δ ^ 2 * m / (2 + δ) = Δ ^ 2 / (2 * m + Δ) := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        have h2δ : 2 + Δ / m ≠ 0 := by positivity
        have h2mΔ : 2 * m + Δ ≠ 0 := by positivity
        dsimp only [δ]
        field_simp
      rw [hnum]
      have hden_le : 2 * m + Δ ≤ (2 + ε) * (A + B) := by
        dsimp only [Δ]
        nlinarith
      have h1 : ε ^ 2 * (A + B) / (2 + ε) ≤ Δ ^ 2 / (2 * m + Δ) := by
        have h2mΔ : 0 < 2 * m + Δ := by positivity
        have h2ε : 0 < 2 + ε := by linarith
        rw [div_le_div_iff₀ h2ε h2mΔ]
        have hΔsq : Δ ^ 2 = ε ^ 2 * (A + B) ^ 2 := by dsimp only [Δ]; ring
        rw [hΔsq]
        have : ε ^ 2 * (A + B) * (2 * m + Δ) ≤ ε ^ 2 * (A + B) * ((2 + ε) * (A + B)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
        linarith
      have h2 : min ε (ε ^ 2) * B / 3 ≤ ε ^ 2 * (A + B) / (2 + ε) := by
        calc
          min ε (ε ^ 2) * B / 3 = (min ε (ε ^ 2) / 3) * B := by ring
          _ ≤ (ε ^ 2 / (2 + ε)) * B :=
            mul_le_mul_of_nonneg_right (min_div_three_le_sq_div_two_add hε) hB.le
          _ ≤ (ε ^ 2 / (2 + ε)) * (A + B) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε ^ 2 * (A + B) / (2 + ε) := by ring
      exact h2.trans h1
  have hlower : ((pi p).toOuterMeasure {S | ∑ k : Fin s, score (S k) ≤ m - Δ}).toReal ≤
      Real.exp (-(min ε (ε ^ 2) * B / 3)) := by
    rcases lt_or_ge m Δ with hlt | hge
    · have hempty : {S : Fin s → Fin n | ∑ k : Fin s, score (S k) ≤ m - Δ} = ∅ := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hsum_nonneg : 0 ≤ ∑ k : Fin s, score (S k) :=
          Finset.sum_nonneg fun k _ ↦ (hscore (S k)).1
        linarith
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · have hm_pos : 0 < m := lt_of_lt_of_le hΔpos hge
      have hA_pos : 0 < A := lt_of_lt_of_le hm_pos hA
      set δ := Δ / m
      have hδ0 : 0 ≤ δ := div_nonneg hΔpos.le hm_pos.le
      have h1δ : (1 - δ) * m = m - Δ := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        dsimp only [δ]
        field_simp
      have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p (fun _ j ↦ score j) hscore'
        (μ := m) (δ := δ) (hm_eq.ge) hδ0
      rw [h1δ] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum : δ ^ 2 * m / 2 = Δ ^ 2 / (2 * m) := by
        have hm_ne : m ≠ 0 := hm_pos.ne'
        dsimp only [δ]
        field_simp
      rw [hnum]
      have h2B : 2 * ε ^ 2 * B ≤ Δ ^ 2 / (2 * m) := by
        rw [le_div_iff₀ (by positivity)]
        have hamgm : 4 * A * B ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
        have hΔsq : Δ ^ 2 = ε ^ 2 * (A + B) ^ 2 := by dsimp only [Δ]; ring
        rw [hΔsq]
        nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ 4 * ε ^ 2 * B by positivity)]
      have hmin_le : min ε (ε ^ 2) * B / 3 ≤ 2 * ε ^ 2 * B := by
        have hle : min ε (ε ^ 2) ≤ ε ^ 2 := min_le_right ε (ε ^ 2)
        have h1 : min ε (ε ^ 2) * B ≤ ε ^ 2 * B := mul_le_mul_of_nonneg_right hle hB.le
        linarith [mul_nonneg (sq_nonneg ε) hB.le]
      exact hmin_le.trans h2B
  have hunion := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le (pi p)
    (fun S ↦ ∑ k : Fin s, score (S k)) m Δ
  simpa only [samplePMF] using hunion.trans (by linarith)

/-! ### Lemma `sampling_lemma_1` (`main.tex:233-238`) -/

/-- Exact neighbor-side sum `ρ_i = ∑_{j ∈ N(i)} a_j` of a vector `a : Fin n → ℝ`. -/
noncomputable def neighborSum {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if G.Adj i j then x j else 0

/-- Evaluation formula for `neighborSum` for any `DecidableRel G.Adj`. -/
theorem neighborSum_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → ℝ) (i : Fin n) :
    neighborSum G x i = ∑ j : Fin n, if G.Adj i j then x j else 0 := by
  classical
  simp only [neighborSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : G.Adj i j <;> simp [h]

/-- Empirical sampled neighbor sum `e_i = (n / |S|) ∑_{k : S k ∈ N(i)} a_{S k}`
(`main.tex:234`). -/
noncomputable def sampleNeighborEst {n s : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin s → Fin n) (x : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, if G.Adj i (S k) then x (S k) else 0

/-- Evaluation formula for `sampleNeighborEst` for any `DecidableRel G.Adj`. -/
theorem sampleNeighborEst_eq {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin s → Fin n) (x : Fin n → ℝ) (i : Fin n) :
    sampleNeighborEst G S x i =
      ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, if G.Adj i (S k) then x (S k) else 0 := by
  classical
  simp only [sampleNeighborEst]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : G.Adj i (S k) <;> simp [h]

/-- **Sampling lemma for `Max-CUT`** (`main.tex:233-238`):
for a binary vector `a` on a `δ`-dense graph `G` (`n ≥ 2`, `δ > 0`) and a uniform
with-replacement sample `S : Fin s → Fin n` of size
`s ≥ 36 * Real.log n / (min ε 1 ^ 2 * δ)` (note `Θ(ln n / (ε³ δ))` for `0 < ε ≤ 1`),
the empirical estimate `e_i = (n / s) ∑_{k : S k ∈ N(i)} a (S k)` approximates
`ρ_i = ∑_{j ∈ N(i)} a j` within `(1 - ε) e_i - ε δ n ≤ ρ_i ≤ (1 + ε) e_i + ε δ n`
with probability at least `1 - 2 / n ^ 3`. -/
theorem sampling_lemma_1 {n s : ℕ} [NeZero n] (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (a : Fin n → Bool) (i : Fin n)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hs : 36 * Real.log n / (min ε 1 ^ 2 * δ) ≤ (s : ℝ)) :
    1 - 2 / (n : ℝ) ^ 3 ≤
      ((samplePMF n s).toOuterMeasure
        {S | let e := sampleNeighborEst G S (vecToReal a) i
             let ρ := neighborSum G (vecToReal a) i
             (1 - ε) * e - ε * δ * n ≤ ρ ∧ ρ ≤ (1 + ε) * e + ε * δ * n}).toReal := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_eps : 2 * η ≤ ε := by
    have : η ≤ ε / 2 := min_le_left _ _
    linarith
  have hη_eq : η = min ε 1 / 2 := by
    dsimp only [η]
    rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_pos : (0 : ℝ) < s := by
    have hpos : 0 < 36 * Real.log n / (min ε 1 ^ 2 * δ) := by
      have : 0 < min ε 1 := lt_min hε zero_lt_one
      positivity
    exact hpos.trans_le hs
  let score : Fin n → ℝ := fun j ↦ if G.Adj i j then boolToReal (a j) else 0
  have hscore : ∀ j, score j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    dsimp only [score]
    split_ifs
    · exact boolToReal_mem_Icc (a j)
    · exact ⟨le_rfl, zero_le_one⟩
  have hρ_eq : neighborSum G (vecToReal a) i = ∑ j : Fin n, score j := by
    simp only [neighborSum, score, vecToReal_apply]
  have he_eq : ∀ S : Fin s → Fin n,
      sampleNeighborEst G S (vecToReal a) i = ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, score (S k) := by
    intro S
    simp only [sampleNeighborEst, score, vecToReal_apply]
  set ρ : ℝ := ∑ j : Fin n, score j
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun j _ ↦ (hscore j).1
  have hch := samplePMF_sum_abs_sub_ge_le (n := n) (s := s) score hscore
    (A := (s : ℝ) / (n : ℝ) * ρ) (B := (s : ℝ) * δ) le_rfl (mul_pos hs_pos hδ) hη_pos
  have hexp : 3 * Real.log n ≤ min η (η ^ 2) * ((s : ℝ) * δ) / 3 := by
    have hη_le1 : η ≤ 1 := hη_half.trans (by norm_num)
    have hmin_η : min η (η ^ 2) = η ^ 2 := min_eq_right (by nlinarith)
    rw [hmin_η, hη_eq]
    have hmin1_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hden_pos : 0 < min ε 1 ^ 2 * δ := by positivity
    have hs' : 36 * Real.log n ≤ (s : ℝ) * (min ε 1 ^ 2 * δ) :=
      (div_le_iff₀ hden_pos).mp hs
    linarith [show (min ε 1 / 2) ^ 2 * ((s : ℝ) * δ) / 3 =
      (s : ℝ) * (min ε 1 ^ 2 * δ) / 12 by ring]
  have hbound : 2 * Real.exp (-(min η (η ^ 2) * ((s : ℝ) * δ) / 3)) ≤ 2 / (n : ℝ) ^ 3 := by
    calc
      2 * Real.exp (-(min η (η ^ 2) * ((s : ℝ) * δ) / 3))
        ≤ 2 * Real.exp (-(3 * Real.log n)) := by gcongr
      _ = 2 / (n : ℝ) ^ 3 := by
        rw [Real.exp_neg, show (3 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 3) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), div_eq_mul_inv]
  let good : Set (Fin s → Fin n) :=
    {S | let e := sampleNeighborEst G S (vecToReal a) i
         let ρ' := neighborSum G (vecToReal a) i
         (1 - ε) * e - ε * δ * n ≤ ρ' ∧ ρ' ≤ (1 + ε) * e + ε * δ * n}
  let bad : Set (Fin s → Fin n) :=
    {S | η * ((s : ℝ) / (n : ℝ) * ρ + (s : ℝ) * δ) ≤
      |∑ k : Fin s, score (S k) - (s : ℝ) / (n : ℝ) * ρ|}
  have hcompl_sub : goodᶜ ⊆ bad := by
    intro S hS
    by_contra hnotbad
    apply hS
    have hlt : |∑ k : Fin s, score (S k) - (s : ℝ) / (n : ℝ) * ρ| <
        η * ((s : ℝ) / (n : ℝ) * ρ + (s : ℝ) * δ) := not_le.mp hnotbad
    set e : ℝ := ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, score (S k)
    have he0 : 0 ≤ e :=
      mul_nonneg (div_nonneg hn_pos.le hs_pos.le) (Finset.sum_nonneg fun k _ ↦ (hscore (S k)).1)
    have hscale : |e - ρ| < η * (ρ + δ * n) := by
      have hfactor : e - ρ = ((n : ℝ) / (s : ℝ)) *
          (∑ k : Fin s, score (S k) - (s : ℝ) / (n : ℝ) * ρ) := by
        dsimp only [e]
        field_simp
      rw [hfactor, abs_mul, abs_of_pos (div_pos hn_pos hs_pos)]
      have hmul := mul_lt_mul_of_pos_left hlt (div_pos hn_pos hs_pos)
      refine hmul.trans_eq ?_
      field_simp
    have hlow_e : ρ - η * (ρ + δ * n) ≤ e := by linarith [(abs_lt.mp hscale).1]
    have hhi_e : e ≤ ρ + η * (ρ + δ * n) := by linarith [(abs_lt.mp hscale).2]
    change (1 - ε) * sampleNeighborEst G S (vecToReal a) i - ε * δ * n ≤
        neighborSum G (vecToReal a) i ∧
      neighborSum G (vecToReal a) i ≤
        (1 + ε) * sampleNeighborEst G S (vecToReal a) i + ε * δ * n
    rw [he_eq S, hρ_eq]
    refine ⟨?_, ?_⟩
    · rcases le_or_gt 1 ε with hε1 | hε1
      · nlinarith [mul_nonneg (show 0 ≤ ε * δ by positivity) hn_pos.le]
      · have h1 : (1 - ε) * e ≤ (1 - ε) * ((1 + η) * ρ + η * (δ * n)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : (1 - ε) * (1 + η) ≤ 1 := by
          have : η = ε / 2 := min_eq_left (by linarith)
          nlinarith
        have h3 : (1 - ε) * η ≤ ε := by nlinarith
        nlinarith [mul_nonneg hδ.le hn_pos.le]
    · have h1 : (1 - η) * ρ ≤ e + η * (δ * n) := by linarith
      have h2 : (1 + 2 * η) * ((1 - η) * ρ) ≤ (1 + 2 * η) * (e + η * (δ * n)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 1 ≤ (1 + 2 * η) * (1 - η) := by nlinarith
      have h4 : (1 + 2 * η) * η ≤ 2 * η := by nlinarith
      nlinarith [mul_nonneg hδ.le hn_pos.le]
  have hbad_le : ((samplePMF n s).toOuterMeasure goodᶜ).toReal ≤ 2 / (n : ℝ) ^ 3 := by
    have hmono : (samplePMF n s).toOuterMeasure goodᶜ ≤ (samplePMF n s).toOuterMeasure bad :=
      MeasureTheory.measure_mono hcompl_sub
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono).trans
      (hch.trans hbound)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePMF n s) good
  change 1 - 2 / (n : ℝ) ^ 3 ≤ ((samplePMF n s).toOuterMeasure good).toReal
  linarith

/-! ### Lemma `general_sampling` (`main.tex:473-478`) -/

/-- **General Sampling lemma** (`main.tex:473-478`):
given `a : Fin n → Bool`, real weights `ρ : Fin n → ℝ` bounded by
`|ρ j| ≤ (d + 1) * β * n ^ d` (`β ≥ 1`, `n ≥ 2`, `f ≥ 1`, `ε > 0`), and a uniform
with-replacement sample `S : Fin s → Fin n` of size
`s ≥ 6 * (f + 1) * (d + 1) * β * Real.log n / min ε (ε ^ 2)` (which is `Θ(f d β / ε³ ln n)`
when `0 < ε ≤ 1`, `d ≥ 1`), the empirical estimator `(n / s) ∑_{k} ρ (S k) a (S k)` lies within
`∑ j, ρ j a j ± (ε ∑ j, |ρ j| + ε n ^ (d + 1))` with probability at least `1 - 4 / n ^ (f + 1)`. -/
theorem general_sampling {n s d f : ℕ} [NeZero n] (hn : 2 ≤ n)
    (a : Fin n → Bool) (ρ : Fin n → ℝ) {β ε : ℝ}
    (hβ : 1 ≤ β) (hρ : ∀ j : Fin n, |ρ j| ≤ ((d : ℝ) + 1) * β * (n : ℝ) ^ d)
    (hε : 0 < ε)
    (hs : 6 * ((f : ℝ) + 1) * ((d : ℝ) + 1) * β * Real.log n / min ε (ε ^ 2) ≤ (s : ℝ)) :
    1 - 4 / (n : ℝ) ^ (f + 1) ≤
      ((samplePMF n s).toOuterMeasure
        {S | |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
                ∑ j : Fin n, ρ j * boolToReal (a j)| ≤
              ε * (∑ j : Fin n, |ρ j|) + ε * (n : ℝ) ^ (d + 1)}).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hβ_pos : 0 < β := by linarith
  have hmin_pos : 0 < min ε (ε ^ 2) := lt_min hε (sq_pos_of_pos hε)
  have hs_pos : (0 : ℝ) < s := by
    have : 0 < 6 * ((f : ℝ) + 1) * ((d : ℝ) + 1) * β * Real.log n / min ε (ε ^ 2) := by positivity
    exact this.trans_le hs
  set M : ℝ := ((d : ℝ) + 1) * β * (n : ℝ) ^ d
  have hM_pos : 0 < M := by positivity
  let posPart : Fin n → ℝ := fun j ↦ max (ρ j) 0
  let negPart : Fin n → ℝ := fun j ↦ max (-ρ j) 0
  have hpos_nonneg : ∀ j, 0 ≤ posPart j := fun j ↦ le_max_right _ _
  have hneg_nonneg : ∀ j, 0 ≤ negPart j := fun j ↦ le_max_right _ _
  have hpos_le : ∀ j, posPart j ≤ M := fun j ↦
    max_le ((le_abs_self (ρ j)).trans (hρ j)) hM_pos.le
  have hneg_le : ∀ j, negPart j ≤ M := fun j ↦
    max_le ((neg_le_abs (ρ j)).trans (hρ j)) hM_pos.le
  have hsub_eq : ∀ j, posPart j - negPart j = ρ j := fun j ↦ by
    dsimp only [posPart, negPart]
    rcases le_total 0 (ρ j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hadd_eq : ∀ j, posPart j + negPart j = |ρ j| := fun j ↦ by
    dsimp only [posPart, negPart]
    rcases le_total 0 (ρ j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  let scorePos : Fin n → ℝ := fun j ↦ posPart j * boolToReal (a j) / M
  let scoreNeg : Fin n → ℝ := fun j ↦ negPart j * boolToReal (a j) / M
  have hscorePos : ∀ j, scorePos j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨div_nonneg (mul_nonneg (hpos_nonneg j) (boolToReal_nonneg _)) hM_pos.le,
     (div_le_one hM_pos).mpr
       ((mul_le_of_le_one_right (hpos_nonneg j) (boolToReal_le_one _)).trans (hpos_le j))⟩
  have hscoreNeg : ∀ j, scoreNeg j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨div_nonneg (mul_nonneg (hneg_nonneg j) (boolToReal_nonneg _)) hM_pos.le,
     (div_le_one hM_pos).mpr
       ((mul_le_of_le_one_right (hneg_nonneg j) (boolToReal_le_one _)).trans (hneg_le j))⟩
  set Apos : ℝ := (s : ℝ) / ((n : ℝ) * M) * ∑ j : Fin n, posPart j
  set Aneg : ℝ := (s : ℝ) / ((n : ℝ) * M) * ∑ j : Fin n, negPart j
  set B : ℝ := (s : ℝ) / (2 * ((d : ℝ) + 1) * β)
  have hB_pos : 0 < B := by positivity
  have hApos : (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scorePos j ≤ Apos := by
    have hsum : ∑ j : Fin n, scorePos j ≤ (∑ j : Fin n, posPart j) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (hpos_nonneg j) (boolToReal_le_one _)) hM_pos.le
    calc
      (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scorePos j
        ≤ (s : ℝ) / (n : ℝ) * ((∑ j : Fin n, posPart j) / M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Apos := by dsimp only [Apos]; field_simp
  have hAneg : (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scoreNeg j ≤ Aneg := by
    have hsum : ∑ j : Fin n, scoreNeg j ≤ (∑ j : Fin n, negPart j) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (hneg_nonneg j) (boolToReal_le_one _)) hM_pos.le
    calc
      (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scoreNeg j
        ≤ (s : ℝ) / (n : ℝ) * ((∑ j : Fin n, negPart j) / M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Aneg := by dsimp only [Aneg]; field_simp
  have hchPos := samplePMF_sum_abs_sub_ge_le scorePos hscorePos hApos hB_pos hε
  have hchNeg := samplePMF_sum_abs_sub_ge_le scoreNeg hscoreNeg hAneg hB_pos hε
  have hexp : ((f : ℝ) + 1) * Real.log n ≤ min ε (ε ^ 2) * B / 3 := by
    have hs' : 6 * ((f : ℝ) + 1) * ((d : ℝ) + 1) * β * Real.log n ≤ (s : ℝ) * min ε (ε ^ 2) :=
      (div_le_iff₀ hmin_pos).mp hs
    have hden : (0 : ℝ) < 6 * ((d : ℝ) + 1) * β := by positivity
    rw [show min ε (ε ^ 2) * B / 3 = (s : ℝ) * min ε (ε ^ 2) / (6 * ((d : ℝ) + 1) * β) by
      dsimp only [B]; field_simp; ring]
    rw [le_div_iff₀ hden]
    linarith
  have htail : 2 * Real.exp (-(min ε (ε ^ 2) * B / 3)) ≤ 2 / (n : ℝ) ^ (f + 1) := by
    calc
      2 * Real.exp (-(min ε (ε ^ 2) * B / 3))
        ≤ 2 * Real.exp (-(((f : ℝ) + 1) * Real.log n)) := by gcongr
      _ = 2 / (n : ℝ) ^ (f + 1) := by
        rw [Real.exp_neg, show ((f : ℝ) + 1) * Real.log n = Real.log ((n : ℝ) ^ (f + 1)) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), div_eq_mul_inv]
  let badPos : Set (Fin s → Fin n) :=
    {S | ε * (Apos + B) ≤
      |∑ k : Fin s, scorePos (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scorePos j|}
  let badNeg : Set (Fin s → Fin n) :=
    {S | ε * (Aneg + B) ≤
      |∑ k : Fin s, scoreNeg (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scoreNeg j|}
  let good : Set (Fin s → Fin n) :=
    {S | |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
            ∑ j : Fin n, ρ j * boolToReal (a j)| ≤
          ε * (∑ j : Fin n, |ρ j|) + ε * (n : ℝ) ^ (d + 1)}
  have hcompl_sub : goodᶜ ⊆ badPos ∪ badNeg := by
    intro S hS
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    apply hS
    have hltPos : |∑ k : Fin s, scorePos (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scorePos j| <
        ε * (Apos + B) := not_le.mp hnot.1
    have hltNeg : |∑ k : Fin s, scoreNeg (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scoreNeg j| <
        ε * (Aneg + B) := not_le.mp hnot.2
    have hscalePos : |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, posPart (S k) * boolToReal (a (S k)) -
        ∑ j : Fin n, posPart j * boolToReal (a j)| <
        ε * (∑ j : Fin n, posPart j) + (ε / 2) * (n : ℝ) ^ (d + 1) := by
      have hfac : ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, posPart (S k) * boolToReal (a (S k)) -
          ∑ j : Fin n, posPart j * boolToReal (a j) =
          ((n : ℝ) * M / (s : ℝ)) *
            (∑ k : Fin s, scorePos (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scorePos j) := by
        simp only [scorePos, ← Finset.sum_div]
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hltPos (show 0 < (n : ℝ) * M / (s : ℝ) by positivity)
      refine hmul.trans_eq ?_
      dsimp only [Apos, B, M]
      field_simp
      ring
    have hscaleNeg : |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, negPart (S k) * boolToReal (a (S k)) -
        ∑ j : Fin n, negPart j * boolToReal (a j)| <
        ε * (∑ j : Fin n, negPart j) + (ε / 2) * (n : ℝ) ^ (d + 1) := by
      have hfac : ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, negPart (S k) * boolToReal (a (S k)) -
          ∑ j : Fin n, negPart j * boolToReal (a j) =
          ((n : ℝ) * M / (s : ℝ)) *
            (∑ k : Fin s, scoreNeg (S k) - (s : ℝ) / (n : ℝ) * ∑ j : Fin n, scoreNeg j) := by
        simp only [scoreNeg, ← Finset.sum_div]
        field_simp
      rw [hfac, abs_mul, abs_of_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hltNeg (show 0 < (n : ℝ) * M / (s : ℝ) by positivity)
      refine hmul.trans_eq ?_
      dsimp only [Aneg, B, M]
      field_simp
      ring
    have hdiff : ((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
        ∑ j : Fin n, ρ j * boolToReal (a j) =
        (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, posPart (S k) * boolToReal (a (S k)) -
          ∑ j : Fin n, posPart j * boolToReal (a j)) -
        (((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, negPart (S k) * boolToReal (a (S k)) -
          ∑ j : Fin n, negPart j * boolToReal (a j)) := by
      have h1 : ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) =
          (∑ k : Fin s, posPart (S k) * boolToReal (a (S k))) -
          ∑ k : Fin s, negPart (S k) * boolToReal (a (S k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, hsub_eq]
      have h2 : ∑ j : Fin n, ρ j * boolToReal (a j) =
          (∑ j : Fin n, posPart j * boolToReal (a j)) -
          ∑ j : Fin n, negPart j * boolToReal (a j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul, hsub_eq]
      rw [h1, h2]
      ring
    have habs_sum : ∑ j : Fin n, |ρ j| = (∑ j : Fin n, posPart j) + ∑ j : Fin n, negPart j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ (hadd_eq j).symm
    change |((n : ℝ) / (s : ℝ)) * ∑ k : Fin s, ρ (S k) * boolToReal (a (S k)) -
        ∑ j : Fin n, ρ j * boolToReal (a j)| ≤
      ε * (∑ j : Fin n, |ρ j|) + ε * (n : ℝ) ^ (d + 1)
    rw [hdiff, habs_sum]
    calc
      |_ - _| ≤ |_| + |_| := abs_sub _ _
      _ ≤ (ε * (∑ j : Fin n, posPart j) + (ε / 2) * (n : ℝ) ^ (d + 1)) +
          (ε * (∑ j : Fin n, negPart j) + (ε / 2) * (n : ℝ) ^ (d + 1)) := by linarith
      _ = ε * ((∑ j : Fin n, posPart j) + ∑ j : Fin n, negPart j) + ε * (n : ℝ) ^ (d + 1) := by
        ring
  have hbad_le : ((samplePMF n s).toOuterMeasure goodᶜ).toReal ≤ 4 / (n : ℝ) ^ (f + 1) := by
    have h1 : (samplePMF n s).toOuterMeasure goodᶜ ≤
        (samplePMF n s).toOuterMeasure badPos + (samplePMF n s).toOuterMeasure badNeg :=
      (MeasureTheory.measure_mono hcompl_sub).trans (MeasureTheory.measure_union_le _ _)
    have h2 := ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hpos_b : ((samplePMF n s).toOuterMeasure badPos).toReal ≤ 2 / (n : ℝ) ^ (f + 1) :=
      hchPos.trans htail
    have hneg_b : ((samplePMF n s).toOuterMeasure badNeg).toReal ≤ 2 / (n : ℝ) ^ (f + 1) :=
      hchNeg.trans htail
    have h4 : 2 / (n : ℝ) ^ (f + 1) + 2 / (n : ℝ) ^ (f + 1) = 4 / (n : ℝ) ^ (f + 1) := by ring
    linarith
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (samplePMF n s) good
  linarith

/-! ### Lemma `randomized_rounding_linear` (`main.tex:305-308`) -/

/-- Tight Hoeffding failure bound for independent Bernoulli randomized rounding of a linear form:
for `n ≥ 1`, `c ≥ 0`, `y ∈ [0, 1]^n`, and `|a_i| ≤ c`, the deviation
`|a^T z - a^T y| > c * √(f * n * ln n)` occurs with probability at most `2 / n ^ (2 * f)`
(for `n ≥ 2`). -/
theorem randomized_rounding_linear_tight {n f : ℕ} (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (a y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i, |a i| ≤ c) :
    ((roundingPMF y hy).toOuterMeasure
      {z | c * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
            |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i|}).toReal ≤
      2 / (n : ℝ) ^ (2 * f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have ha0 : ∀ i, a i = 0 := fun i ↦ abs_nonpos_iff.mp (ha i)
    have hempty : {z : Fin n → Bool | 0 * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
        |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i|} = ∅ := by
      ext z
      simp [ha0]
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · set t : ℝ := c * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)
    have ht0 : 0 ≤ t := by positivity
    have hbd : HasBoundedDifferences (fun z : Fin n → Bool ↦ ∑ i : Fin n, a i * boolToReal (z i))
        (fun _ : Fin n ↦ c) := by
      refine hasBoundedDifferences_sum (score := fun i b ↦ a i * boolToReal b) fun i b₁ b₂ ↦ ?_
      rw [← mul_sub, abs_mul]
      calc
        |a i| * |boolToReal b₁ - boolToReal b₂| ≤ |a i| * 1 :=
          mul_le_mul_of_nonneg_left (abs_boolToReal_sub_le_one b₁ b₂) (abs_nonneg _)
        _ = |a i| := mul_one _
        _ ≤ c := ha i
    have hmcd := hbd.pi_abs_sub_mean_ge (fun i ↦ bernoulliBool (y i) (hy i)) ht0
    have hmean : ∑ z : Fin n → Bool, (roundingPMF y hy z).toReal *
        (∑ i : Fin n, a i * boolToReal (z i)) = ∑ i : Fin n, a i * y i :=
      roundingPMF_expect_linear a y hy
    change ((roundingPMF y hy).toOuterMeasure _).toReal ≤ _
    have hsub : {z : Fin n → Bool | t < |∑ i : Fin n, a i * boolToReal (z i) - ∑ i, a i * y i|} ⊆
        {z : Fin n → Bool | t ≤ |∑ i : Fin n, a i * boolToReal (z i) - ∑ i, a i * y i|} :=
      fun _ hz ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hz))
    have hmono : ((roundingPMF y hy).toOuterMeasure
        {z | t < |∑ i : Fin n, a i * boolToReal (z i) - ∑ i, a i * y i|}).toReal ≤
        ((roundingPMF y hy).toOuterMeasure
        {z | t ≤ |∑ i : Fin n, a i * boolToReal (z i) - ∑ i, a i * y i|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    rw [← roundingPMF, hmean] at hmcd
    refine (hmono.trans hmcd).trans_eq ?_
    have hsum_c : ∑ _i : Fin n, c ^ 2 = (n : ℝ) * c ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_c]
    have htsq : t ^ 2 = c ^ 2 * ((f : ℝ) * (n : ℝ) * Real.log n) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp_arg : -2 * t ^ 2 / ((n : ℝ) * c ^ 2) = -Real.log ((n : ℝ) ^ (2 * f)) := by
      rw [htsq, Real.log_pow]
      push_cast
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]

/-- **Randomized Rounding lemma for linear constraints** (`main.tex:305-308`, Raghavan–Thompson and
Arora–Karger–Karpinski): for `n ≥ 1`, `f ≥ 1`, `c ≥ 0`, `y ∈ [0, 1]^n`, and `|a_i| ≤ c`,
independent Bernoulli rounding `z` satisfies `|a^T z - a^T y| ≤ c * √(f * n * ln n)` with
probability at least `1 - n ^ (-f)`. -/
theorem randomized_rounding_linear {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f)
    {c : ℝ} (hc : 0 ≤ c) (a y : Fin n → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (ha : ∀ i, |a i| ≤ c) :
    1 - 1 / (n : ℝ) ^ f ≤
      ((roundingPMF y hy).toOuterMeasure
        {z | |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i| ≤
              c * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)}).toReal := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one, one_pow, div_one, sub_self]
    exact ENNReal.toReal_nonneg
  · have htight := randomized_rounding_linear_tight (f := f) hn2 hc a y hy ha
    have h2le : (2 : ℝ) ≤ (n : ℝ) ^ f := by
      have h1 : (2 : ℕ) ≤ n ^ f :=
        calc
          2 ≤ n := hn2
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ f := Nat.pow_le_pow_right (by omega) hf
      exact_mod_cast h1
    have hfrac : 2 / (n : ℝ) ^ (2 * f) ≤ 1 / (n : ℝ) ^ f := by
      have hpow : (n : ℝ) ^ (2 * f) = (n : ℝ) ^ f * (n : ℝ) ^ f := by
        rw [two_mul, pow_add]
      have hpos : (0 : ℝ) < (n : ℝ) ^ f := by positivity
      rw [hpow, div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    let good : Set (Fin n → Bool) :=
      {z | |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i| ≤
            c * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n)}
    have hcompl : goodᶜ =
        {z | c * Real.sqrt ((f : ℝ) * (n : ℝ) * Real.log n) <
              |∑ i : Fin n, a i * boolToReal (z i) - ∑ i : Fin n, a i * y i|} := by
      ext z
      simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (roundingPMF y hy) good
    rw [hcompl] at hadd
    linarith

end Papers.arxiv_2402_02062
