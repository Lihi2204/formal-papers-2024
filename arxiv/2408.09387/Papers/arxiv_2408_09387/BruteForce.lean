module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.Expectations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Brute-Force Series Proof and Rational Formulas (`arXiv:2408.09387v1`, Section 2.3)

This module formalizes Section 2.3 of the paper:
1. Decomposition of `B(n, k, p)` for `1 ≤ n, 1 ≤ k` into the two series `S₁(n, k, p)` and
   `S₂(n, k, p)` (`bruteForceS1`, `bruteForceS2`).
2. The telescoping series relation
   `(1 - p) S₂(n, k, p) = (n + k - 1) ⋯ n · p^(n - 1) + k S₁(k, n, 1 - p)`
   and the resulting symmetry `(1 - p) B(n, k, p) = p B(k, n, 1 - p)` for all `(n, k) ≠ (0, 0)`
   (including the boundary cases `n = 0` or `k = 0`).
3. Deduction of Theorem 1: `r(n, k, p) = p / (1 - p)`
   (`IsBirthProcess.genderRatio_eq_of_bruteForce`).
4. Remark 1 (`\begin{remark}`, lines 561–582): repeated-derivative representations of the
   falling-factorial geometric series and explicit rational formulas for `B(n, k, p)` and
   `G(n, k, p)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section BruteForceSeries

/-- First auxiliary series `S₁(n, k, p)` in Section 2.3 (line 501):
`S₁(n, k, p) = ∑_{ℓ = n + k - 1}^∞ ℓ (ℓ - 1) ⋯ (ℓ - n + 2) (1 - p)^{ℓ - n + 1}`. -/
noncomputable def bruteForceS1 (n k : ℕ) (p : ℝ) : ℝ :=
  ∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) (n - 1) : ℝ) *
    (1 - p) ^ (n + k - 1 + ℓ - n + 1))

theorem bruteForceS1_def (n k : ℕ) (p : ℝ) :
    bruteForceS1 n k p =
      ∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) (n - 1) : ℝ) *
        (1 - p) ^ (n + k - 1 + ℓ - n + 1)) := by
  unfold bruteForceS1
  rfl

/-- Second auxiliary series `S₂(n, k, p)` in Section 2.3 (line 503):
`S₂(n, k, p) = ∑_{ℓ = n + k - 1}^∞ ℓ (ℓ - 1) ⋯ (ℓ - k + 1) p^{ℓ - k}`. -/
noncomputable def bruteForceS2 (n k : ℕ) (p : ℝ) : ℝ :=
  ∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) * p ^ (n + k - 1 + ℓ - k))

theorem bruteForceS2_def (n k : ℕ) (p : ℝ) :
    bruteForceS2 n k p =
      ∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) * p ^ (n + k - 1 + ℓ - k)) := by
  unfold bruteForceS2
  rfl

/-- Summability of `descFactorial (N + ℓ) c * r ^ (N + ℓ - c)` for `0 ≤ r < 1`. -/
lemma summable_descFactorial_shift_mul_pow (N c : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun ℓ : ℕ ↦ ((Nat.descFactorial (N + ℓ) c : ℝ) * r ^ (N + ℓ - c))) := by
  have hbase : Summable (fun j : ℕ ↦ ((Nat.descFactorial (c + j) c : ℝ) * r ^ j)) := by
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.notMem_singleton.mp hj
      simp [zero_pow hj0]
    · have hshift := (summable_nat_add_iff c).mpr (summable_choose_mul_pow c hr0 hr1)
      refine (hshift.mul_left ((Nat.factorial c : ℝ) * (r ^ c)⁻¹)).congr fun j ↦ ?_
      have hfac : (Nat.descFactorial (c + j) c : ℝ) =
          (Nat.factorial c : ℝ) * (Nat.choose (c + j) c : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (c + j) c)
      rw [Nat.add_comm j c, hfac, pow_add]
      field_simp [pow_ne_zero c hr_zero]
  have hshift_N : Summable (fun m : ℕ ↦ ((Nat.descFactorial m c : ℝ) * r ^ (m - c))) := by
    rw [← summable_nat_add_iff c]
    refine hbase.congr fun j ↦ ?_
    rw [Nat.add_comm j c, Nat.add_sub_cancel_left]
  refine ((summable_nat_add_iff N).mpr hshift_N).congr fun ℓ ↦ ?_
  rw [Nat.add_comm ℓ N]

/-- Summability of the terms defining `S₁(n, k, p)` for `1 ≤ n, 1 ≤ k, p ∈ (0, 1)`. -/
lemma summable_bruteForceS1 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun ℓ : ℕ ↦ ((Nat.descFactorial (n + k - 1 + ℓ) (n - 1) : ℝ) *
      (1 - p) ^ (n + k - 1 + ℓ - n + 1))) := by
  have hs := summable_descFactorial_shift_mul_pow (n + k - 1) (n - 1)
    (sub_nonneg.mpr hp1.le) (sub_lt_self 1 hp0)
  refine hs.congr fun ℓ ↦ ?_
  have hexp : n + k - 1 + ℓ - (n - 1) = n + k - 1 + ℓ - n + 1 := by omega
  rw [hexp]

/-- Summability of the terms defining `S₂(n, k, p)` for `p ∈ (0, 1)`. -/
lemma summable_bruteForceS2 (n k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun ℓ : ℕ ↦ ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) *
      p ^ (n + k - 1 + ℓ - k))) :=
  summable_descFactorial_shift_mul_pow (n + k - 1) k hp0.le hp1

private lemma succ_mul_descFactorial_succ (n k : ℕ) :
    (n + 1) * Nat.descFactorial n k = Nat.descFactorial (n + 1) (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ (n + 1) (k + 1), Nat.descFactorial_succ n k,
      Nat.add_sub_add_right, ← ih]
    ring

/-- Representation of `B(n, k, p)` in terms of `S₁(n, k, p)` and `S₂(n, k, p)`
in Section 2.3 (line 508) for `1 ≤ n, 1 ≤ k`. -/
theorem IsBirthProcess.expectedBoys_eq_bruteForce_series
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    expectedBoys μ ξ n k =
      ((n : ℝ) / (Nat.factorial (n - 1) : ℝ)) * p ^ n * bruteForceS1 n k p +
      (1 / (Nat.factorial (k - 1) : ℝ)) * p * (1 - p) ^ k * bruteForceS2 n k p := by
  rw [h.expectedBoys_eq_tsum (Or.inl (by omega))]
  have hshift := (summable_boysStepPmf h.pos h.lt_one n k).sum_add_tsum_nat_add (n + k - 1)
  have hzero : ∑ i ∈ Finset.range (n + k - 1), boysStepPmf p n k i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [boysStepPmf_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      add_zero]
  rw [← hshift, hzero, zero_add]
  have hs1 := (summable_bruteForceS1 hn hk h.pos h.lt_one).mul_left
    (((n : ℝ) / (Nat.factorial (n - 1) : ℝ)) * p ^ n)
  have hs2 := (summable_bruteForceS2 n k h.pos h.lt_one).mul_left
    ((1 / (Nat.factorial (k - 1) : ℝ)) * p * (1 - p) ^ k)
  rw [bruteForceS1_def, bruteForceS2_def, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
  refine tsum_congr fun ℓ ↦ ?_
  have hcomm : ℓ + (n + k - 1) = n + k - 1 + ℓ := Nat.add_comm ℓ (n + k - 1)
  rw [boysStepPmf_def, hcomm]
  have hc1 : 1 ≤ n ∧ n - 1 + k ≤ n + k - 1 + ℓ := ⟨hn, by omega⟩
  have hc2 : 1 ≤ k ∧ n + (k - 1) ≤ n + k - 1 + ℓ := ⟨hk, by omega⟩
  rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot),
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hc2 hnot)]
  have hfac1 : (Nat.descFactorial (n + k - 1 + ℓ) (n - 1) : ℝ) =
      (Nat.factorial (n - 1) : ℝ) * (Nat.choose (n + k - 1 + ℓ) (n - 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k - 1 + ℓ) (n - 1))
  have hfac2 : (Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) =
      (Nat.factorial k : ℝ) * (Nat.choose (n + k - 1 + ℓ) k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + k - 1 + ℓ) k)
  have hch_k : ((n + k - 1 + ℓ + 1 - k : ℕ) : ℝ) *
      (Nat.choose (n + k - 1 + ℓ) (k - 1) : ℝ) =
      (k : ℝ) * (Nat.choose (n + k - 1 + ℓ) k : ℝ) := by
    have hnat : (n + k - 1 + ℓ + 1 - k) * Nat.choose (n + k - 1 + ℓ) (k - 1) =
        k * Nat.choose (n + k - 1 + ℓ) k := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hsub : n + k - 1 + ℓ + 1 - k = n + k - 1 + ℓ - (k - 1) := by omega
      have hmul := Nat.choose_succ_right_eq (n + k - 1 + ℓ) (k - 1)
      rw [hk1] at hmul
      rw [hsub]
      linarith
    exact_mod_cast hnat
  have hfk : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  have hexp1 : n + k - 1 + ℓ + 1 - n = n + k - 1 + ℓ - n + 1 := by omega
  have hexp2 : n + k - 1 + ℓ + 1 - k = (n + k - 1 + ℓ - k) + 1 := by omega
  have hpow_k : p ^ (n + k - 1 + ℓ + 1 - k) = p ^ (n + k - 1 + ℓ - k) * p := by
    rw [hexp2, pow_succ]
  have hfn_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac1, hfac2, hfk, hexp1, hpow_k]
  calc (n : ℝ) * ((n + k - 1 + ℓ).choose (n - 1) : ℝ) * p ^ n *
          (1 - p) ^ (n + k - 1 + ℓ - n + 1) +
        ((n + k - 1 + ℓ + 1 - k : ℕ) : ℝ) * ((n + k - 1 + ℓ).choose (k - 1) : ℝ) *
          (p ^ (n + k - 1 + ℓ - k) * p) * (1 - p) ^ k
      = (n : ℝ) * ((n + k - 1 + ℓ).choose (n - 1) : ℝ) * p ^ n *
          (1 - p) ^ (n + k - 1 + ℓ - n + 1) +
        ((k : ℝ) * ((n + k - 1 + ℓ).choose k : ℝ)) *
          (p ^ (n + k - 1 + ℓ - k) * p) * (1 - p) ^ k := by rw [hch_k]
    _ = (n : ℝ) / ((n - 1).factorial : ℝ) * p ^ n *
          (((n - 1).factorial : ℝ) * ((n + k - 1 + ℓ).choose (n - 1) : ℝ) *
            (1 - p) ^ (n + k - 1 + ℓ - n + 1)) +
        1 / ((k - 1).factorial : ℝ) * p * (1 - p) ^ k *
          ((k : ℝ) * ((k - 1).factorial : ℝ) * ((n + k - 1 + ℓ).choose k : ℝ) *
            p ^ (n + k - 1 + ℓ - k)) := by
        field_simp [hfn_ne, hfk_ne]

/-- Telescoping relation between `S₂(n, k, p)` and `S₁(k, n, 1 - p)` in Section 2.3 (line 529):
`(1 - p) S₂(n, k, p) = (n + k - 1) ⋯ n · p^(n - 1) + k S₁(k, n, 1 - p)`. -/
theorem bruteForce_telescoping {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * bruteForceS2 n k p =
      ((Nat.descFactorial (n + k - 1) k : ℝ) * p ^ (n - 1)) +
      (k : ℝ) * bruteForceS1 k n (1 - p) := by
  have hs2 := summable_bruteForceS2 n k hp0 hp1
  have hs2_mul : Summable (fun ℓ : ℕ ↦ ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) *
      p ^ (n + k - 1 + ℓ - k + 1))) := by
    refine (hs2.mul_left p).congr fun ℓ ↦ ?_
    rw [pow_succ]; ring
  rw [bruteForceS2_def]
  have hdiff : (1 - p) * (∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) *
      p ^ (n + k - 1 + ℓ - k))) =
      (∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) *
        p ^ (n + k - 1 + ℓ - k))) -
      (∑' ℓ : ℕ, ((Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) *
        p ^ (n + k - 1 + ℓ - k + 1))) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun ℓ ↦ ?_
    rw [pow_succ]; ring
  rw [hdiff, hs2.tsum_eq_zero_add]
  have h0_exp : n + k - 1 - k = n - 1 := by omega
  simp only [add_zero]
  rw [h0_exp, add_sub_assoc]
  congr 1
  have hs2_shift : Summable (fun ℓ : ℕ ↦ ((Nat.descFactorial (n + k - 1 + (ℓ + 1)) k : ℝ) *
      p ^ (n + k - 1 + (ℓ + 1) - k))) := by
    refine ((summable_nat_add_iff 1).mpr hs2).congr fun ℓ ↦ ?_
    rw [Nat.add_comm ℓ 1]
  rw [← hs2_shift.tsum_sub hs2_mul, bruteForceS1_def, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  have h1p : 1 - (1 - p) = p := by ring
  have hexp1 : n + k - 1 + (ℓ + 1) - k = n + k - 1 + ℓ - k + 1 := by omega
  have hexp2 : k + n - 1 + ℓ - k + 1 = n + k - 1 + ℓ - k + 1 := by omega
  have heqN : k + n - 1 + ℓ = n + k - 1 + ℓ := by omega
  rw [h1p, hexp1, hexp2, heqN]
  have hdesc_diff : (Nat.descFactorial (n + k - 1 + ℓ + 1) k : ℝ) -
      (Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) =
      (k : ℝ) * (Nat.descFactorial (n + k - 1 + ℓ) (k - 1) : ℝ) := by
    have hnat : Nat.descFactorial (n + k - 1 + ℓ + 1) k =
        Nat.descFactorial (n + k - 1 + ℓ) k +
        k * Nat.descFactorial (n + k - 1 + ℓ) (k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        change Nat.descFactorial (n + k' + ℓ + 1) (k' + 1) =
          Nat.descFactorial (n + k' + ℓ) (k' + 1) +
          (k' + 1) * Nat.descFactorial (n + k' + ℓ) k'
        set M := n + k' + ℓ
        have hM : k' ≤ M := by omega
        have h1 := succ_mul_descFactorial_succ M k'
        have h2 := Nat.descFactorial_succ M k'
        have hlin : (M + 1) * Nat.descFactorial M k' =
            (M - k') * Nat.descFactorial M k' + (k' + 1) * Nat.descFactorial M k' := by
          have : M + 1 = (M - k') + (k' + 1) := by omega
          conv_lhs => rw [this]
          ring
        linarith
    have hcast : (Nat.descFactorial (n + k - 1 + ℓ + 1) k : ℝ) =
        (Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) +
        (k : ℝ) * (Nat.descFactorial (n + k - 1 + ℓ) (k - 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hadd_assoc : n + k - 1 + (ℓ + 1) = n + k - 1 + ℓ + 1 := by omega
  rw [hadd_assoc]
  calc (Nat.descFactorial (n + k - 1 + ℓ + 1) k : ℝ) * p ^ (n + k - 1 + ℓ - k + 1) -
        (Nat.descFactorial (n + k - 1 + ℓ) k : ℝ) * p ^ (n + k - 1 + ℓ - k + 1)
      = ((Nat.descFactorial (n + k - 1 + ℓ + 1) k : ℝ) -
          (Nat.descFactorial (n + k - 1 + ℓ) k : ℝ)) * p ^ (n + k - 1 + ℓ - k + 1) := by ring
    _ = ((k : ℝ) * (Nat.descFactorial (n + k - 1 + ℓ) (k - 1) : ℝ)) *
          p ^ (n + k - 1 + ℓ - k + 1) := by rw [hdesc_diff]
    _ = (k : ℝ) * ((Nat.descFactorial (n + k - 1 + ℓ) (k - 1) : ℝ) *
          p ^ (n + k - 1 + ℓ - k + 1)) := by ring

private lemma tsum_stoppingTimePmf_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    (∑' ℓ : ℕ, stoppingTimePmf p n k ℓ) = 1 := by
  let hcan := isBirthProcess_canonical hp0 hp1
  let μ₀ := canonicalBirthMeasure p hp0.le hp1.le
  have hmeas_can : ∀ i : ℕ, Measurable (canonicalBirthSeq i) := fun i ↦ by
    have : canonicalBirthSeq i = fun f : ℕ → Bool ↦ f i := by ext f; simp
    rw [this]; exact measurable_pi_apply i
  let E : ℕ → Set (ℕ → Bool) :=
    fun ℓ ↦ {ω | familyStoppingTime canonicalBirthSeq n k ω = ((ℓ + 1 : ℕ) : ℕ∞)}
  have hmeasE : ∀ ℓ : ℕ, MeasurableSet (E ℓ) := fun ℓ ↦
    (birthFiltration canonicalBirthSeq hmeas_can).le (ℓ + 1) _
      ((isStoppingTime_familyStoppingTime canonicalBirthSeq
        hmeas_can n k).measurableSet_eq_of_countable (ℓ + 1))
  have hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (E ℓ₁) (E ℓ₂) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hsucc : ℓ₁ + 1 = ℓ₂ + 1 := ENat.natCast_inj.mp (h1.symm.trans h2)
    omega
  have hcompl : (⋃ ℓ : ℕ, E ℓ)ᶜ =
      {ω : ℕ → Bool | familyStoppingTime canonicalBirthSeq n k ω = ⊤} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, E, Set.mem_ofPred_eq]
    cases hT : familyStoppingTime canonicalBirthSeq n k ω with
    | top => exact ⟨fun _ ↦ rfl, fun _ ⟨i, hi⟩ ↦ ENat.top_ne_natCast (i + 1) hi⟩
    | coe m =>
      have hm0 : m ≠ 0 := by
        intro hm; subst hm
        have hbg := boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hT
        simp only [boysCount_zero, girlsCount_zero, nonpos_iff_eq_zero] at hbg
        rcases hnk with hn | hk
        · exact hn hbg.1
        · exact hk hbg.2
      simp only [ENat.natCast_ne_top, iff_false, not_not]
      refine ⟨m - 1, ?_⟩
      congr 1; omega
  have hnull : μ₀ (⋃ ℓ : ℕ, E ℓ)ᶜ = 0 := by
    rw [hcompl]
    have hae := hcan.ae_familyStoppingTime_ne_top n k
    simp only [ae_iff, not_not] at hae
    exact hae
  have hterm : ∀ ℓ : ℕ, stoppingTimePmf p n k ℓ = μ₀.real (E ℓ) := fun ℓ ↦
    (hcan.measureReal_familyStoppingTime_eq_succ n k ℓ).symm
  simp_rw [hterm, measureReal_def]
  have hunion : μ₀ (⋃ ℓ : ℕ, E ℓ) = 1 := by
    have h1 := measure_add_measure_compl (MeasurableSet.iUnion hmeasE) (μ := μ₀)
    rw [hnull, add_zero, measure_univ] at h1
    exact h1
  rw [← ENNReal.tsum_toReal_eq (fun ℓ ↦ measure_ne_top μ₀ (E ℓ)),
    ← measure_iUnion hdisj hmeasE, hunion, ENNReal.toReal_one]

/-- Hidden symmetry `(1 - p) B(n, k, p) = p B(k, n, 1 - p)` in Section 2.3 (line 549),
proved via `bruteForce_telescoping` for `1 ≤ n, 1 ≤ k` and directly for the boundary cases
`n = 0` or `k = 0` (`(n, k) ≠ (0, 0)`, lines 555–557). -/
theorem IsBirthProcess.one_sub_mul_expectedBoys_eq_mul_expectedBoys_swap
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    (1 - p) * expectedBoys μ ξ n k =
      p * expectedBoys
        (canonicalBirthMeasure (1 - p) (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.pos.le))
        canonicalBirthSeq k n := by
  let hswap := isBirthProcess_canonical (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos)
  have h1p : 1 - (1 - p) = p := by ring
  rcases eq_or_ne n 0 with rfl | hn0
  · have hk0 : k ≠ 0 := hnk.resolve_left (not_not.mpr rfl)
    rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨k', rfl⟩
    have hB_swap : expectedBoys
        (canonicalBirthMeasure (1 - p) (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.pos.le))
        canonicalBirthSeq (k' + 1) 0 = ((k' + 1 : ℕ) : ℝ) := by
      rw [hswap.expectedBoys_eq_tsum (Or.inl hk0)]
      have hterm : ∀ ℓ : ℕ, boysStepPmf (1 - p) (k' + 1) 0 ℓ =
          ((k' + 1 : ℕ) : ℝ) * stoppingTimePmf (1 - p) (k' + 1) 0 ℓ := fun ℓ ↦ by
        rw [boysStepPmf_def, stoppingTimePmf_def]
        simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, add_zero]
        split_ifs <;> ring
      simp_rw [hterm, tsum_mul_left,
        tsum_stoppingTimePmf_eq_one (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos) (Or.inl hk0),
        mul_one]
    have hB_0k : (1 - p) * expectedBoys μ ξ 0 (k' + 1) = ((k' + 1 : ℕ) : ℝ) * p := by
      rw [h.expectedBoys_eq_tsum (Or.inr hk0), ← tsum_mul_left]
      have hterm : ∀ ℓ : ℕ, (1 - p) * boysStepPmf p 0 (k' + 1) ℓ =
          (((k' + 1 : ℕ) : ℝ) * p) * stoppingTimePmf p 0 (k' + 2) ℓ := fun ℓ ↦ by
        rw [boysStepPmf_def, stoppingTimePmf_def]
        have hsub2 : k' + 2 - 1 = k' + 1 := rfl
        simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, zero_add,
          Nat.add_sub_cancel, hsub2]
        by_cases hcond : k' ≤ ℓ
        · have hc1 : 1 ≤ k' + 1 ∧ k' ≤ ℓ := ⟨Nat.succ_pos k', hcond⟩
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot)]
          by_cases hcond2 : k' + 1 ≤ ℓ
          · have hc2 : 1 ≤ k' + 2 ∧ k' + 1 ≤ ℓ := ⟨Nat.succ_pos _, hcond2⟩
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc2 hnot)]
            have hch : ((ℓ + 1 - (k' + 1) : ℕ) : ℝ) * (ℓ.choose k' : ℝ) =
                ((k' + 1 : ℕ) : ℝ) * (ℓ.choose (k' + 1) : ℝ) := by
              have hnat : (ℓ + 1 - (k' + 1)) * ℓ.choose k' = (k' + 1) * ℓ.choose (k' + 1) := by
                have hsub : ℓ + 1 - (k' + 1) = ℓ - k' := by omega
                have hmul := Nat.choose_succ_right_eq ℓ k'
                rw [hsub]
                linarith
              exact_mod_cast hnat
            have hpow1 : p ^ (ℓ + 1 - (k' + 1)) = p ^ (ℓ + 1 - (k' + 2)) * p := by
              have hexp1 : ℓ + 1 - (k' + 1) = (ℓ + 1 - (k' + 2)) + 1 := by omega
              rw [hexp1, pow_succ]
            rw [hpow1]
            calc (1 - p) * (((ℓ + 1 - (k' + 1) : ℕ) : ℝ) * (ℓ.choose k' : ℝ) *
                  (p ^ (ℓ + 1 - (k' + 2)) * p) * (1 - p) ^ (k' + 1))
                = (((ℓ + 1 - (k' + 1) : ℕ) : ℝ) * (ℓ.choose k' : ℝ)) *
                    p * p ^ (ℓ + 1 - (k' + 2)) * ((1 - p) ^ (k' + 1) * (1 - p)) := by ring
              _ = (((k' + 1 : ℕ) : ℝ) * (ℓ.choose (k' + 1) : ℝ)) *
                    p * p ^ (ℓ + 1 - (k' + 2)) * (1 - p) ^ (k' + 2) := by rw [hch, ← pow_succ]
              _ = ((k' + 1 : ℕ) : ℝ) * p *
                    ((ℓ.choose (k' + 1) : ℝ) * p ^ (ℓ + 1 - (k' + 2)) * (1 - p) ^ (k' + 2)) := by
                  ring
          · have hc2 : ¬ (1 ≤ k' + 2 ∧ k' + 1 ≤ ℓ) := fun h2 ↦ hcond2 h2.2
            have hzero_sub : ℓ + 1 - (k' + 1) = 0 := by omega
            rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2), hzero_sub]
            simp
        · have hc1 : ¬ (1 ≤ k' + 1 ∧ k' ≤ ℓ) := by omega
          have hc2 : ¬ (1 ≤ k' + 2 ∧ k' + 1 ≤ ℓ) := by omega
          rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc1),
            ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2)]
          ring
      simp_rw [hterm, tsum_mul_left,
        tsum_stoppingTimePmf_eq_one h.pos h.lt_one (Or.inr (Nat.succ_ne_zero (k' + 1))), mul_one]
    rw [hB_0k, hB_swap, mul_comm]
  · rcases eq_or_ne k 0 with rfl | hk0
    · rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨n', rfl⟩
      have hB_n0 : expectedBoys μ ξ (n' + 1) 0 = ((n' + 1 : ℕ) : ℝ) := by
        rw [h.expectedBoys_eq_tsum (Or.inl hn0)]
        have hterm : ∀ ℓ : ℕ, boysStepPmf p (n' + 1) 0 ℓ =
            ((n' + 1 : ℕ) : ℝ) * stoppingTimePmf p (n' + 1) 0 ℓ := fun ℓ ↦ by
          rw [boysStepPmf_def, stoppingTimePmf_def]
          simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, add_zero]
          split_ifs <;> ring
        simp_rw [hterm, tsum_mul_left,
          tsum_stoppingTimePmf_eq_one h.pos h.lt_one (Or.inl hn0), mul_one]
      have hB_swap : p * expectedBoys
          (canonicalBirthMeasure (1 - p) (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.pos.le))
          canonicalBirthSeq 0 (n' + 1) = ((n' + 1 : ℕ) : ℝ) * (1 - p) := by
        rw [hswap.expectedBoys_eq_tsum (Or.inr hn0), ← tsum_mul_left]
        have hterm : ∀ ℓ : ℕ, p * boysStepPmf (1 - p) 0 (n' + 1) ℓ =
            (((n' + 1 : ℕ) : ℝ) * (1 - p)) * stoppingTimePmf (1 - p) 0 (n' + 2) ℓ := fun ℓ ↦ by
          rw [boysStepPmf_def, stoppingTimePmf_def, h1p]
          have hsub2 : n' + 2 - 1 = n' + 1 := rfl
          simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, ↓reduceIte, zero_add,
            Nat.add_sub_cancel, hsub2]
          by_cases hcond : n' ≤ ℓ
          · have hc1 : 1 ≤ n' + 1 ∧ n' ≤ ℓ := ⟨Nat.succ_pos n', hcond⟩
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot)]
            by_cases hcond2 : n' + 1 ≤ ℓ
            · have hc2 : 1 ≤ n' + 2 ∧ n' + 1 ≤ ℓ := ⟨Nat.succ_pos _, hcond2⟩
              rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc2 hnot)]
              have hch : ((ℓ + 1 - (n' + 1) : ℕ) : ℝ) * (ℓ.choose n' : ℝ) =
                  ((n' + 1 : ℕ) : ℝ) * (ℓ.choose (n' + 1) : ℝ) := by
                have hnat : (ℓ + 1 - (n' + 1)) * ℓ.choose n' = (n' + 1) * ℓ.choose (n' + 1) := by
                  have hsub : ℓ + 1 - (n' + 1) = ℓ - n' := by omega
                  have hmul := Nat.choose_succ_right_eq ℓ n'
                  rw [hsub]
                  linarith
                exact_mod_cast hnat
              have hpow1 : (1 - p) ^ (ℓ + 1 - (n' + 1)) =
                  (1 - p) ^ (ℓ + 1 - (n' + 2)) * (1 - p) := by
                have hexp1 : ℓ + 1 - (n' + 1) = (ℓ + 1 - (n' + 2)) + 1 := by omega
                rw [hexp1, pow_succ]
              rw [hpow1]
              calc p * (((ℓ + 1 - (n' + 1) : ℕ) : ℝ) * (ℓ.choose n' : ℝ) *
                    ((1 - p) ^ (ℓ + 1 - (n' + 2)) * (1 - p)) * p ^ (n' + 1))
                  = (((ℓ + 1 - (n' + 1) : ℕ) : ℝ) * (ℓ.choose n' : ℝ)) *
                      (1 - p) * (1 - p) ^ (ℓ + 1 - (n' + 2)) * (p ^ (n' + 1) * p) := by ring
                _ = (((n' + 1 : ℕ) : ℝ) * (ℓ.choose (n' + 1) : ℝ)) *
                      (1 - p) * (1 - p) ^ (ℓ + 1 - (n' + 2)) * p ^ (n' + 2) := by
                    rw [hch, ← pow_succ]
                _ = ((n' + 1 : ℕ) : ℝ) * (1 - p) *
                      ((ℓ.choose (n' + 1) : ℝ) * (1 - p) ^ (ℓ + 1 - (n' + 2)) * p ^ (n' + 2)) := by
                    ring
            · have hc2 : ¬ (1 ≤ n' + 2 ∧ n' + 1 ≤ ℓ) := fun h2 ↦ hcond2 h2.2
              have hzero_sub : ℓ + 1 - (n' + 1) = 0 := by omega
              rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2), hzero_sub]
              simp
          · have hc1 : ¬ (1 ≤ n' + 1 ∧ n' ≤ ℓ) := by omega
            have hc2 : ¬ (1 ≤ n' + 2 ∧ n' + 1 ≤ ℓ) := by omega
            rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc1),
              ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hc2)]
            ring
        simp_rw [hterm, tsum_mul_left,
          tsum_stoppingTimePmf_eq_one (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos)
            (Or.inr (Nat.succ_ne_zero (n' + 1))), mul_one]
      rw [hB_n0, hB_swap, mul_comm]
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [h.expectedBoys_eq_bruteForce_series hn hk,
        hswap.expectedBoys_eq_bruteForce_series hk hn, h1p]
      have htel1 := bruteForce_telescoping hn hk h.pos h.lt_one
      have htel2 := bruteForce_telescoping hk hn (sub_pos.mpr h.lt_one) (sub_lt_self 1 h.pos)
      rw [h1p] at htel2
      have hmid1 : (1 / (Nat.factorial (k - 1) : ℝ)) * p * (1 - p) ^ k *
          ((Nat.descFactorial (n + k - 1) k : ℝ) * p ^ (n - 1)) =
          ((n + k - 1 : ℝ) * (Nat.choose (n + k - 2) (k - 1) : ℝ)) * p ^ n * (1 - p) ^ k := by
        have hdesc : (Nat.descFactorial (n + k - 1) k : ℝ) =
            (n + k - 1 : ℝ) * (Nat.factorial (k - 1) : ℝ) *
              (Nat.choose (n + k - 2) (k - 1) : ℝ) := by
          have hnat : Nat.descFactorial (n + k - 1) k =
              (n + k - 1) * (Nat.factorial (k - 1) * Nat.choose (n + k - 2) (k - 1)) := by
            have heq1 : n + k - 1 = (n + k - 2) + 1 := by omega
            have heq2 : k = (k - 1) + 1 := by omega
            rw [heq1, heq2, ← succ_mul_descFactorial_succ,
              Nat.descFactorial_eq_factorial_mul_choose]
            simp only [Nat.add_sub_cancel]
          have hcast : ((Nat.descFactorial (n + k - 1) k : ℕ) : ℝ) =
              (((n + k - 1) * (Nat.factorial (k - 1) * Nat.choose (n + k - 2) (k - 1)) : ℕ) : ℝ) :=
            congrArg Nat.cast hnat
          push_cast [Nat.cast_sub (by omega : 1 ≤ n + k)] at hcast
          linarith
        have hfk_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow : p * p ^ (n - 1) = p ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [hdesc]
        calc 1 / ((k - 1).factorial : ℝ) * p * (1 - p) ^ k *
              ((n + k - 1 : ℝ) * ((k - 1).factorial : ℝ) * ((n + k - 2).choose (k - 1) : ℝ) *
                p ^ (n - 1))
            = ((n + k - 1 : ℝ) * ((n + k - 2).choose (k - 1) : ℝ)) * (p * p ^ (n - 1)) *
                (1 - p) ^ k := by field_simp [hfk_ne]
          _ = ((n + k - 1 : ℝ) * ((n + k - 2).choose (k - 1) : ℝ)) * p ^ n * (1 - p) ^ k := by
              rw [hpow]
      have hmid2 : (1 / (Nat.factorial (n - 1) : ℝ)) * (1 - p) * p ^ n *
          ((Nat.descFactorial (k + n - 1) n : ℝ) * (1 - p) ^ (k - 1)) =
          ((n + k - 1 : ℝ) * (Nat.choose (n + k - 2) (n - 1) : ℝ)) * p ^ n * (1 - p) ^ k := by
        have hdesc : (Nat.descFactorial (k + n - 1) n : ℝ) =
            (n + k - 1 : ℝ) * (Nat.factorial (n - 1) : ℝ) *
              (Nat.choose (n + k - 2) (n - 1) : ℝ) := by
          have hnat : Nat.descFactorial (k + n - 1) n =
              (n + k - 1) * (Nat.factorial (n - 1) * Nat.choose (n + k - 2) (n - 1)) := by
            have heq1 : k + n - 1 = (n + k - 2) + 1 := by omega
            have heq2 : n = (n - 1) + 1 := by omega
            rw [heq1, heq2, ← succ_mul_descFactorial_succ,
              Nat.descFactorial_eq_factorial_mul_choose]
            simp only [Nat.add_sub_cancel]
            congr 1; omega
          have hcast : ((Nat.descFactorial (k + n - 1) n : ℕ) : ℝ) =
              (((n + k - 1) * (Nat.factorial (n - 1) * Nat.choose (n + k - 2) (n - 1)) : ℕ) : ℝ) :=
            congrArg Nat.cast hnat
          push_cast [Nat.cast_sub (by omega : 1 ≤ n + k)] at hcast
          linarith
        have hfn_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow : (1 - p) * (1 - p) ^ (k - 1) = (1 - p) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [hdesc]
        calc 1 / ((n - 1).factorial : ℝ) * (1 - p) * p ^ n *
              ((n + k - 1 : ℝ) * ((n - 1).factorial : ℝ) * ((n + k - 2).choose (n - 1) : ℝ) *
                (1 - p) ^ (k - 1))
            = ((n + k - 1 : ℝ) * ((n + k - 2).choose (n - 1) : ℝ)) * p ^ n *
                ((1 - p) * (1 - p) ^ (k - 1)) := by field_simp [hfn_ne]
          _ = ((n + k - 1 : ℝ) * ((n + k - 2).choose (n - 1) : ℝ)) * p ^ n * (1 - p) ^ k := by
              rw [hpow]
      have hbin_symm : (Nat.choose (n + k - 2) (k - 1) : ℝ) =
          (Nat.choose (n + k - 2) (n - 1) : ℝ) := by
        have hsub : n + k - 2 - (k - 1) = n - 1 := by omega
        exact_mod_cast (by rw [← Nat.choose_symm (by omega : k - 1 ≤ n + k - 2), hsub])
      calc (1 - p) * (((n : ℝ) / ((n - 1).factorial : ℝ)) * p ^ n * bruteForceS1 n k p +
              (1 / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k * bruteForceS2 n k p)
          = ((n : ℝ) / ((n - 1).factorial : ℝ)) * p ^ n * (1 - p) * bruteForceS1 n k p +
              (1 / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k * ((1 - p) * bruteForceS2 n k p) := by
            ring
        _ = ((n : ℝ) / ((n - 1).factorial : ℝ)) * p ^ n * (1 - p) * bruteForceS1 n k p +
              (1 / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k *
                ((Nat.descFactorial (n + k - 1) k : ℝ) * p ^ (n - 1)) +
              ((k : ℝ) / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k *
                bruteForceS1 k n (1 - p) := by
            rw [htel1]; ring
        _ = ((n : ℝ) / ((n - 1).factorial : ℝ)) * p ^ n * (1 - p) * bruteForceS1 n k p +
              ((n + k - 1 : ℝ) * (Nat.choose (n + k - 2) (n - 1) : ℝ)) * p ^ n * (1 - p) ^ k +
              ((k : ℝ) / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k *
                bruteForceS1 k n (1 - p) := by
            rw [hmid1, hbin_symm]
        _ = ((k : ℝ) / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k * bruteForceS1 k n (1 - p) +
              (1 / ((n - 1).factorial : ℝ)) * (1 - p) * p ^ n *
                ((Nat.descFactorial (k + n - 1) n : ℝ) * (1 - p) ^ (k - 1)) +
              ((n : ℝ) / ((n - 1).factorial : ℝ)) * (1 - p) * p ^ n * bruteForceS1 n k p := by
            rw [← hmid2]; ring
        _ = ((k : ℝ) / ((k - 1).factorial : ℝ)) * p * (1 - p) ^ k * bruteForceS1 k n (1 - p) +
              (1 / ((n - 1).factorial : ℝ)) * (1 - p) * p ^ n *
                (p * bruteForceS2 k n (1 - p)) := by
            rw [htel2]; ring
        _ = p * (((k : ℝ) / ((k - 1).factorial : ℝ)) * (1 - p) ^ k * bruteForceS1 k n (1 - p) +
              (1 / ((n - 1).factorial : ℝ)) * (1 - p) * p ^ n * bruteForceS2 k n (1 - p)) := by
            ring

/-- **Theorem 1 via the brute-force series method (Section 2.3)**:
for any family planning `(n, k, p)`-rule with `p ∈ (0, 1)` and `(n, k) ≠ (0, 0)`,
`r(n, k, p) = p / (1 - p)`. -/
theorem IsBirthProcess.genderRatio_eq_of_bruteForce
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    genderRatio μ ξ n k = p / (1 - p) := by
  have hsym := h.one_sub_mul_expectedBoys_eq_mul_expectedBoys_swap hnk
  rw [← h.expectedGirls_eq_expectedBoys_swap n k] at hsym
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr h.lt_one).ne'
  have hG0 : expectedGirls μ ξ n k ≠ 0 := (h.expectedGirls_pos hnk).ne'
  rw [genderRatio_def, div_eq_div_iff hG0 h1p0]
  linarith

end BruteForceSeries

section RationalDerivativeFormulas

private lemma hasDerivAt_descFactorial_pow (j m : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ((Nat.descFactorial j m : ℝ) * z ^ (j - m)))
      ((Nat.descFactorial j (m + 1) : ℝ) * x ^ (j - (m + 1))) x := by
  by_cases hm : m + 1 ≤ j
  · have hsub : j - m = (j - (m + 1)) + 1 := by omega
    rw [hsub]
    have hd := (hasDerivAt_pow (j - (m + 1) + 1) x).const_mul (Nat.descFactorial j m : ℝ)
    simp only [Nat.add_sub_cancel] at hd
    have hcoeff : (Nat.descFactorial j m : ℝ) * ((j - (m + 1) + 1 : ℕ) : ℝ) =
        (Nat.descFactorial j (m + 1) : ℝ) := by
      have hnat : Nat.descFactorial j m * (j - m) = Nat.descFactorial j (m + 1) := by
        rw [Nat.descFactorial_succ, Nat.mul_comm]
      rw [hsub] at hnat
      exact_mod_cast hnat
    convert hd using 1
    rw [← hcoeff]
    ring
  · have hzero : Nat.descFactorial j (m + 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hm)
    rw [hzero, Nat.cast_zero, zero_mul]
    by_cases hjm : j < m
    · have hzero' : Nat.descFactorial j m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hjm
      simp only [hzero', Nat.cast_zero, zero_mul]
      exact hasDerivAt_const x 0
    · have heq : j = m := by omega
      subst heq
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact hasDerivAt_const x _

/-- Differentiating `∑' ℓ, (N + ℓ).descFactorial m * x ^ (N + ℓ - m)` on `(-1, 1)` yields
the `(m + 1)`-st falling-factorial series (Remark 1, line 565). -/
private lemma hasDerivAt_tsum_descFactorial_pow (N m : ℕ) {p : ℝ} (hp : |p| < 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∑' ℓ : ℕ, ((Nat.descFactorial (N + ℓ) m : ℝ) * x ^ (N + ℓ - m)))
      (∑' ℓ : ℕ, ((Nat.descFactorial (N + ℓ) (m + 1) : ℝ) * p ^ (N + ℓ - (m + 1)))) p := by
  let r : ℝ := (|p| + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [abs_nonneg p]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hpr : |p| < r := by dsimp [r]; linarith
  have hball : p ∈ Metric.ball (0 : ℝ) r := by simpa [Real.dist_eq] using hpr
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun ℓ : ℕ ↦ ((Nat.descFactorial (N + ℓ) (m + 1) : ℝ) * r ^ (N + ℓ - (m + 1))))
    (t := Metric.ball (0 : ℝ) r)
    (summable_descFactorial_shift_mul_pow N (m + 1) hr0 hr1)
    Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    (fun ℓ y _ ↦ hasDerivAt_descFactorial_pow (N + ℓ) m y) ?_
    hball
    (by
      have hs0 := summable_descFactorial_shift_mul_pow N m hr0 hr1
      refine hs0.of_norm_bounded fun ℓ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg p) hpr.le _) (Nat.cast_nonneg _))
    hball
  intro ℓ y hy
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg y) hy.le _) (Nat.cast_nonneg _)

/-- Repeated derivative identity in Remark 1 (line 565): for `|p| < 1`,
`∑' ℓ, (N + ℓ).descFactorial m * p ^ (N + ℓ - m) = iteratedDeriv m (fun x ↦ x ^ N / (1 - x)) p`. -/
theorem iteratedDeriv_pow_div_one_sub (N m : ℕ) {p : ℝ} (hp : |p| < 1) :
    (∑' ℓ : ℕ, ((Nat.descFactorial (N + ℓ) m : ℝ) * p ^ (N + ℓ - m))) =
      iteratedDeriv m (fun x : ℝ ↦ x ^ N / (1 - x)) p := by
  induction m generalizing p with
  | zero =>
    rw [iteratedDeriv_zero]
    have hgeom : (∑' ℓ : ℕ, ((Nat.descFactorial (N + ℓ) 0 : ℝ) * p ^ (N + ℓ - 0))) =
        p ^ N * ∑' ℓ : ℕ, p ^ ℓ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun ℓ ↦ ?_
      simp [pow_add]
    rw [hgeom, (hasSum_geometric_of_abs_lt_one hp).tsum_eq, div_eq_mul_inv]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv m (fun x : ℝ ↦ x ^ N / (1 - x))) =ᶠ[𝓝 p]
        (fun x : ℝ ↦ ∑' ℓ : ℕ, ((Nat.descFactorial (N + ℓ) m : ℝ) * x ^ (N + ℓ - m))) := by
      filter_upwards [(Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)).mem_nhds
        (by simpa [Real.dist_eq] using hp)] with x hx
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      exact (ih hx).symm
    rw [hev.deriv_eq, (hasDerivAt_tsum_descFactorial_pow N m hp).deriv]

/-- Explicit repeated-derivative formula for `B(n, k, p)` in Remark 1 (line 571):
for `1 ≤ n, 1 ≤ k`,
`B(n, k, p) = n / (n - 1)! * p^n * (-1)^(n - 1) * d^{n - 1}/dp^{n - 1} ((1 - p)^{n + k - 1} / p)
  + p (1 - p)^k / (k - 1)! * d^k/dp^k (p^{n + k - 1} / (1 - p))`. -/
theorem IsBirthProcess.expectedBoys_eq_iteratedDeriv
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    expectedBoys μ ξ n k =
      ((n : ℝ) / (Nat.factorial (n - 1) : ℝ)) * p ^ n * (-1 : ℝ) ^ (n - 1) *
        iteratedDeriv (n - 1) (fun x : ℝ ↦ (1 - x) ^ (n + k - 1) / x) p +
      (p * (1 - p) ^ k / (Nat.factorial (k - 1) : ℝ)) *
        iteratedDeriv k (fun x : ℝ ↦ x ^ (n + k - 1) / (1 - x)) p := by
  rw [h.expectedBoys_eq_bruteForce_series hn hk]
  have hp_abs : |p| < 1 := abs_lt.mpr ⟨by linarith [h.pos], h.lt_one⟩
  have h1p_abs : |1 - p| < 1 := abs_lt.mpr ⟨by linarith [h.lt_one], by linarith [h.pos]⟩
  have hS2 : bruteForceS2 n k p =
      iteratedDeriv k (fun x : ℝ ↦ x ^ (n + k - 1) / (1 - x)) p := by
    rw [bruteForceS2_def, iteratedDeriv_pow_div_one_sub (n + k - 1) k hp_abs]
  have hS1 : bruteForceS1 n k p =
      (-1 : ℝ) ^ (n - 1) *
        iteratedDeriv (n - 1) (fun x : ℝ ↦ (1 - x) ^ (n + k - 1) / x) p := by
    have h1 : bruteForceS1 n k p =
        iteratedDeriv (n - 1) (fun y : ℝ ↦ y ^ (n + k - 1) / (1 - y)) (1 - p) := by
      rw [bruteForceS1_def, ← iteratedDeriv_pow_div_one_sub (n + k - 1) (n - 1) h1p_abs]
      refine tsum_congr fun ℓ ↦ ?_
      have hexp : n + k - 1 + ℓ - (n - 1) = n + k - 1 + ℓ - n + 1 := by omega
      rw [hexp]
    have hcomp := congrFun
      (iteratedDeriv_comp_const_sub (n := n - 1)
        (f := fun y : ℝ ↦ y ^ (n + k - 1) / (1 - y)) (s := (1 : ℝ))) p
    have hfun : (fun z : ℝ ↦ (1 - z) ^ (n + k - 1) / (1 - (1 - z))) =
        (fun z : ℝ ↦ (1 - z) ^ (n + k - 1) / z) := by
      ext z; ring_nf
    rw [hfun, smul_eq_mul, ← h1] at hcomp
    rw [hcomp, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n - 1, rfl⟩, one_mul]
  rw [hS1, hS2]
  ring

end RationalDerivativeFormulas

end Papers.arxiv_2408_09387
