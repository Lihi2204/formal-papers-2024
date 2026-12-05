module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "A probabilistic
   proof of a recurrence relation for sums of values of degenerate falling factorials",
   arXiv:2409.07742 (v1), https://arxiv.org/abs/2409.07742v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2409_07742.ClassicalAndAlgebraic
public import Papers.arxiv_2409_07742.DegenerateMoment
public import Papers.arxiv_2409_07742.Defs

/-!
# Probabilistic Proof of a Recurrence Relation for Degenerate Falling Factorial Sums

Formalization of the probabilistic proof of Theorem 3.2 (Equations `(23)`–`(24)` and Theorem 3.2),
the classical $\lambda \to 0$ limiting recurrence relations of Section 4 (recovering Equations
`(4-1)`, `(4-2)`, and the new recurrence relation for $S_k(n)$), and non-vacuity and sharpness
witnesses for Kim and Kim (`arXiv:2409.07742v1`).

## Main declarations

- `Papers.arxiv_2409_07742.isProbabilityMeasure_uniformRange`,
  `Papers.arxiv_2409_07742.uniformRange_tail_prob`: canonical discrete uniform distribution on
  $\{0, 1, \dots, n\}$ via `MeasureTheory.Measure.uniformOfFinset`.
- `Papers.arxiv_2409_07742.sum_degenerateDescFactorial_div_succ_of_uniform`,
  `Papers.arxiv_2409_07742.sum_degenerateDescFactorial_div_succ_eq`: Equation `(23)`.
- `Papers.arxiv_2409_07742.degFallingSum_eq_prob_expansion`: Equation `(24)`.
- `Papers.arxiv_2409_07742.degFallingSum_recurrence_prob`: Theorem 3.2.
- `Papers.arxiv_2409_07742.powerSum_recurrence_forward`,
  `Papers.arxiv_2409_07742.powerSum_recurrence_backward`,
  `Papers.arxiv_2409_07742.powerSum_recurrence_prob`: Equations `(4-1)`, `(4-2)`, and the
  Section 4 Conclusion recurrence derived by letting $\lambda \to 0$.
- `Papers.arxiv_2409_07742.exists_infinite_support_degenerateMoment_witness`,
  `Papers.arxiv_2409_07742.exists_hypothesis_sharpness_witness`: intended-domain non-vacuity
  and boundary-sharpness checks.

## Source correspondence

Source: `main.tex` (`arXiv:2409.07742v1`):

- Section 3 (lines 246–255, Eq. `(23)`): `isProbabilityMeasure_uniformRange`,
  `uniformRange_tail_prob`, `sum_degenerateDescFactorial_div_succ_of_uniform`,
  `sum_degenerateDescFactorial_div_succ_eq`.
- Section 3 (lines 256–271, Eq. `(24)`): `degFallingSum_eq_prob_expansion`.
- Section 3, Theorem 3.2 (lines 273–281): `degFallingSum_recurrence_prob`.
- Section 1, Eqs. `(4-1)`–`(4-2)` (`\label{4-1}`, lines 110–111) and Section 4
  Conclusion (lines 282–288): `powerSum_recurrence_forward`,
  `tendsto_degFallingSum_recurrence_forward_zero`, `powerSum_recurrence_backward`,
  `tendsto_degFallingSum_recurrence_backward_zero`, `powerSum_recurrence_prob`,
  `tendsto_degFallingSum_recurrence_prob_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07742

open Finset MeasureTheory
open scoped Topology ENNReal

/-! ### Uniform random variable on $\{0, 1, \dots, n\}$ and Equation `(23)` -/

section UniformDistribution

/-- The canonical uniform measure on $\{0, 1, \dots, n\}$ is a probability measure. -/
theorem isProbabilityMeasure_uniformRange (n : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.range (n + 1))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_range]
  exact ENNReal.div_self (by positivity) (ENNReal.natCast_ne_top (n + 1))

/-- Point mass of the uniform measure on $\{0, 1, \dots, n\}$:
$P\{X = x\} = \frac{1}{n + 1}$ for $x \le n$ and $0$ otherwise. -/
theorem uniformRange_apply_singleton (n x : ℕ) :
    (Measure.uniformOfFinset (Finset.range (n + 1))).real {x} =
      if x ≤ n then 1 / ((n : ℝ) + 1) else 0 := by
  by_cases hx : x ≤ n
  · have hmem : x ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
    simp only [Measure.real, Measure.uniformOfFinset_apply_singleton, hmem, ↓reduceIte,
      Finset.card_range, ENNReal.toReal_inv, ENNReal.toReal_natCast, hx, one_div]
    rw [Nat.cast_add, Nat.cast_one]
  · have hmem : x ∉ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      omega
    simp only [Measure.real, Measure.uniformOfFinset_apply_singleton, hmem, ↓reduceIte,
      ENNReal.toReal_zero, hx]

/-- The uniform measure on $\{0, 1, \dots, n\}$ is supported almost surely on $\{0, \dots, n\}$. -/
theorem uniformRange_ae_le (n : ℕ) :
    ∀ᵐ x ∂Measure.uniformOfFinset (Finset.range (n + 1)), x ≤ n := by
  rw [ae_iff, Measure.uniformOfFinset_apply]
  simp

/-- Tail probability of any random variable uniformly distributed on $\{0, 1, \dots, n\}$:
for $x \le n$, $\sum_{y = x + 1}^{n} P\{X = y\} = \frac{n - x}{n + 1}$. -/
theorem sum_tail_uniform_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {n : ℕ}
    (hunif : ∀ y ≤ n, μ.real {ω | X ω = y} = 1 / ((n : ℝ) + 1)) {x : ℕ} (hx : x ≤ n) :
    ∑ y ∈ Finset.Icc (x + 1) n, μ.real {ω | X ω = y} =
      ((n : ℝ) - (x : ℝ)) / ((n : ℝ) + 1) := by
  have hcongr : ∑ y ∈ Finset.Icc (x + 1) n, μ.real {ω | X ω = y} =
      ∑ _y ∈ Finset.Icc (x + 1) n, (1 / ((n : ℝ) + 1)) :=
    Finset.sum_congr rfl fun y hy ↦ hunif y (Finset.mem_Icc.mp hy).2
  rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hsub : n + 1 - (x + 1) = n - x := by omega
  rw [hsub, Nat.cast_sub hx]
  ring

/-- Tail probability of the canonical uniform distribution on $\{0, 1, \dots, n\}$:
for $x \le n$, $\sum_{y = x + 1}^{n} P\{X = y\} = \frac{n - x}{n + 1}$. -/
theorem uniformRange_tail_prob {n x : ℕ} (hx : x ≤ n) :
    ∑ y ∈ Finset.Icc (x + 1) n,
        (Measure.uniformOfFinset (Finset.range (n + 1))).real {y} =
      ((n : ℝ) - (x : ℝ)) / ((n : ℝ) + 1) := by
  have hset : ∀ y : ℕ, {ω : ℕ | id ω = y} = ({y} : Set ℕ) := fun y ↦ by ext ω; simp
  have hunif : ∀ y ≤ n,
      (Measure.uniformOfFinset (Finset.range (n + 1))).real {ω | id ω = y} =
        1 / ((n : ℝ) + 1) := fun y hy ↦ by
    simp [uniformRange_apply_singleton, hy]
  have h := sum_tail_uniform_eq (X := id) hunif hx
  simpa only [hset] using h

/-- Tail-sum identity for any random variable $X$ uniformly distributed on $\{0, 1, \dots, n\}$:
for $k \ge 1$,
$\sum_{x=0}^{n} (x)_{k,\lambda} \frac{1}{n + 1} =
\sum_{x=0}^{n} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) \frac{n - x}{n + 1}$. -/
theorem sum_degenerateDescFactorial_div_succ_of_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : Measurable X) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hsupp : ∀ᵐ ω ∂μ, X ω ≤ n)
    (hunif : ∀ y ≤ n, μ.real {ω | X ω = y} = 1 / ((n : ℝ) + 1)) :
    ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k * (1 / ((n : ℝ) + 1)) =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          (((n : ℝ) - (x : ℝ)) / ((n : ℝ) + 1)) := by
  have h22 := sum_degenerateDescFactorial_mul_prob_eq_double_sum hX lam hk hsupp
  have hlhs : ∑ x ∈ Finset.range (n + 1),
      degenerateDescFactorial lam (x : ℝ) k * μ.real {ω | X ω = x} =
      ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k * (1 / ((n : ℝ) + 1)) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [hunif x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
  have hrhs : ∑ x ∈ Finset.range (n + 1),
      (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
        ∑ y ∈ Finset.Icc (x + 1) n, μ.real {ω | X ω = y} =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          (((n : ℝ) - (x : ℝ)) / ((n : ℝ) + 1)) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [sum_tail_uniform_eq hunif (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
  rw [← hlhs, ← hrhs]
  exact h22

/-- Tail-sum identity instantiated on the canonical Mathlib uniform distribution
`Measure.uniformOfFinset (Finset.range (n + 1))`: for $k \ge 1$,
$\sum_{x=0}^{n} (x)_{k,\lambda} \frac{1}{n + 1} =
\sum_{x=0}^{n} ((x + 1)_{k,\lambda} - (x)_{k,\lambda}) \frac{n - x}{n + 1}$. -/
theorem sum_degenerateDescFactorial_div_succ_eq (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k * (1 / ((n : ℝ) + 1)) =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          (((n : ℝ) - (x : ℝ)) / ((n : ℝ) + 1)) := by
  have _inst : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.range (n + 1))) :=
    isProbabilityMeasure_uniformRange n
  refine sum_degenerateDescFactorial_div_succ_of_uniform (X := id) measurable_id lam hk
    (uniformRange_ae_le n) ?_
  intro y hy
  simp [uniformRange_apply_singleton, hy]

end UniformDistribution

/-! ### Equation `(24)` and Theorem 3.2 (Probabilistic Recurrence) -/

section ProbabilisticRecurrenceProof

private lemma mul_degenerateDescFactorial_diff_succ (lam : ℝ) (k x : ℕ) :
    (x : ℝ) * (degenerateDescFactorial lam ((x : ℝ) + 1) k -
        degenerateDescFactorial lam (x : ℝ) k) =
      (∑ r ∈ Finset.range k,
        (k.choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) (r + 1) *
          degenerateDescFactorial lam 1 (k - r)) +
        lam * ∑ r ∈ Finset.range k,
          (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) r *
            degenerateDescFactorial lam 1 (k - r) := by
  have hadd := degenerateDescFactorial_add lam (x : ℝ) 1 k
  rw [Finset.sum_range_succ] at hadd
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, degenerateDescFactorial_zero,
    mul_one] at hadd
  have hsub : degenerateDescFactorial lam ((x : ℝ) + 1) k -
      degenerateDescFactorial lam (x : ℝ) k =
      ∑ r ∈ Finset.range k,
        (k.choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) r *
          degenerateDescFactorial lam 1 (k - r) := by
    linarith
  rw [hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [degenerateDescFactorial_succ lam (x : ℝ) r]
  ring

private lemma sum_range_choose_mul_degFalling_succ (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ r ∈ Finset.range k,
        ∑ x ∈ Finset.range (n + 1),
          (k.choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) (r + 1) *
            degenerateDescFactorial lam 1 (k - r) =
      (∑ r ∈ Finset.Ico 1 k,
        degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
          degFallingSum lam r n) +
        (k : ℝ) * degFallingSum lam k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ]
  have hlast :
      ∑ x ∈ Finset.range (n + 1),
          ((m + 1).choose m : ℝ) * degenerateDescFactorial lam (x : ℝ) (m + 1) *
            degenerateDescFactorial lam 1 (m + 1 - m) =
        ((m + 1 : ℕ) : ℝ) * degFallingSum lam (m + 1) n := by
    simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, degenerateDescFactorial_one,
      mul_one]
    rw [← Finset.mul_sum, ← degFallingSum_eq_sum_range_succ lam (Nat.succ_pos m) n]
  rw [hlast]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr
    simp only [Finset.mem_Ico]
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    have hpull :
        ∑ x ∈ Finset.range (n + 1),
            ((m + 1).choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) (r + 1) *
              degenerateDescFactorial lam 1 (m + 1 - r) =
          degenerateDescFactorial lam 1 (m + 1 - r) * ((m + 1).choose r : ℝ) *
            ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) (r + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpull, ← degFallingSum_eq_sum_range_succ lam (Nat.succ_pos r) n]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.succ_eq_add_one]

private lemma sum_range_mul_choose_mul_degFalling (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ r ∈ Finset.range k,
        ∑ x ∈ Finset.range (n + 1),
          (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam (x : ℝ) r *
            degenerateDescFactorial lam 1 (k - r) =
      ∑ r ∈ Finset.Ico 1 k,
        (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
          degFallingSum lam r n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_range] at hr
    simp only [Finset.mem_Ico]
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r _
    have hpull :
        ∑ x ∈ Finset.range (n + 1),
            ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) *
              degenerateDescFactorial lam (x : ℝ) (r + 1) *
              degenerateDescFactorial lam 1 (m + 1 - (r + 1)) =
          ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) *
            degenerateDescFactorial lam 1 (m + 1 - (r + 1)) *
            ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) (r + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hpull, ← degFallingSum_eq_sum_range_succ lam (Nat.succ_pos r) n]

/-- Probabilistic expansion of $S_{k,\lambda}(n)$ derived from the uniform tail-sum identity:
for $k \ge 1$ and $n \in \mathbb{N}$,
$S_{k,\lambda}(n) = n (n + 1)_{k,\lambda} -
\sum_{r=1}^{k-1} (1)_{k + 1 - r, \lambda} \binom{k}{r - 1} S_{r,\lambda}(n) -
k S_{k,\lambda}(n) -
\lambda \sum_{r=1}^{k-1} r \binom{k}{r} (1)_{k - r, \lambda} S_{r,\lambda}(n)$. -/
theorem degFallingSum_eq_prob_expansion (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    degFallingSum lam k n =
      (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k -
        (∑ r ∈ Finset.Ico 1 k,
          degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
            degFallingSum lam r n) -
        (k : ℝ) * degFallingSum lam k n -
        lam * ∑ r ∈ Finset.Ico 1 k,
          (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
            degFallingSum lam r n := by
  have h23 := sum_degenerateDescFactorial_div_succ_eq lam hk n
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hmul : ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k =
      ∑ x ∈ Finset.range (n + 1),
        (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
          ((n : ℝ) - (x : ℝ)) := by
    have h := congr_arg (fun z ↦ z * ((n : ℝ) + 1)) h23
    rw [Finset.sum_mul, Finset.sum_mul] at h
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).symm.trans
      (h.trans (Finset.sum_congr rfl fun x _ ↦ ?_))
    · field_simp [hn1]
    · field_simp [hn1]
  have hsplit_nx :
      ∑ x ∈ Finset.range (n + 1),
          (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
            ((n : ℝ) - (x : ℝ)) =
        (n : ℝ) * ∑ x ∈ Finset.range (n + 1),
            (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) -
          ∑ x ∈ Finset.range (n + 1),
            (x : ℝ) * (degenerateDescFactorial lam ((x : ℝ) + 1) k -
              degenerateDescFactorial lam (x : ℝ) k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have htelesc :
      ∑ x ∈ Finset.range (n + 1),
          (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) =
        degenerateDescFactorial lam ((n : ℝ) + 1) k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hsub := Finset.sum_range_sub (fun x : ℕ ↦ degenerateDescFactorial lam (x : ℝ) (m + 1))
      (n + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, degenerateDescFactorial_zero_arg_succ,
      sub_zero] at hsub
    exact hsub
  have hchain :
      degFallingSum lam k n =
        (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k -
          ((∑ r ∈ Finset.Ico 1 k,
              degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
                degFallingSum lam r n) +
            (k : ℝ) * degFallingSum lam k n +
            lam * ∑ r ∈ Finset.Ico 1 k,
              (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
                degFallingSum lam r n) := by
    calc degFallingSum lam k n
        = ∑ x ∈ Finset.range (n + 1), degenerateDescFactorial lam (x : ℝ) k :=
          degFallingSum_eq_sum_range_succ lam hk n
      _ = ∑ x ∈ Finset.range (n + 1),
            (degenerateDescFactorial lam ((x : ℝ) + 1) k - degenerateDescFactorial lam (x : ℝ) k) *
              ((n : ℝ) - (x : ℝ)) := hmul
      _ = (n : ℝ) * ∑ x ∈ Finset.range (n + 1),
              (degenerateDescFactorial lam ((x : ℝ) + 1) k -
                degenerateDescFactorial lam (x : ℝ) k) -
            ∑ x ∈ Finset.range (n + 1),
              (x : ℝ) * (degenerateDescFactorial lam ((x : ℝ) + 1) k -
                degenerateDescFactorial lam (x : ℝ) k) := hsplit_nx
      _ = (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k -
            ((∑ r ∈ Finset.Ico 1 k,
                degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
                  degFallingSum lam r n) +
              (k : ℝ) * degFallingSum lam k n +
              lam * ∑ r ∈ Finset.Ico 1 k,
                (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
                  degFallingSum lam r n) := by
          rw [htelesc, Finset.sum_congr rfl fun x _ ↦ mul_degenerateDescFactorial_diff_succ lam k x,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
            sum_range_choose_mul_degFalling_succ lam hk n, Finset.sum_comm,
            sum_range_mul_choose_mul_degFalling lam hk n]
  linarith

/-- Probabilistic recurrence relation for sums of degenerate falling factorials:
for any $\lambda \in \mathbb{R}$ and $k, n \in \mathbb{N}$,
$S_{k,\lambda}(n) = \frac{n (n + 1)_{k,\lambda}}{k + 1} -
\frac{1}{k + 1} \sum_{r=1}^{k-1} (1)_{k + 1 - r, \lambda} \binom{k}{r - 1} S_{r,\lambda}(n) -
\frac{\lambda}{k + 1} \sum_{r=1}^{k-1} r \binom{k}{r} (1)_{k - r, \lambda} S_{r,\lambda}(n)$. -/
theorem degFallingSum_recurrence_prob (lam : ℝ) (k n : ℕ) :
    degFallingSum lam k n =
      (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k / ((k : ℝ) + 1) -
        (1 / ((k : ℝ) + 1)) *
          ∑ r ∈ Finset.Ico 1 k,
            degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
              degFallingSum lam r n -
        (lam / ((k : ℝ) + 1)) *
          ∑ r ∈ Finset.Ico 1 k,
            (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
              degFallingSum lam r n := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have h24 := degFallingSum_eq_prob_expansion lam (Nat.succ_pos m) n
    have hk0 : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk0]
    linear_combination h24

end ProbabilisticRecurrenceProof

/-! ### Section 4 Conclusion: $\lambda \to 0$ limits and classical power-sum recurrences -/

section ClassicalLimits

/-- First classical power-sum recurrence, recovered by specializing the forward degenerate
recurrence at $\lambda = 0$:
$S_k(n) = \frac{(n + 1)^{k + 1} - 1}{k + 1} -
\frac{1}{k + 1} \sum_{r=0}^{k-1} \binom{k + 1}{r} S_r(n)$. -/
theorem powerSum_recurrence_forward {K : Type*} [Field K] [CharZero K] (k n : ℕ) :
    (powerSum k n : K) =
      (((n : K) + 1) ^ (k + 1) - 1) / ((k : K) + 1) -
        (1 / ((k : K) + 1)) *
          ∑ r ∈ Finset.range k, ((k + 1).choose r : K) * (powerSum r n : K) := by
  have h := degFallingSum_recurrence_forward (0 : K) k n
  simpa only [degFallingSum_zero_param, degenerateDescFactorial_zero_left, one_pow, mul_one] using h

/-- Limit statement showing that the right-hand side of the forward degenerate recurrence
converges to the right-hand side of the classical forward power-sum recurrence as
$\lambda \to 0$. -/
theorem tendsto_degFallingSum_recurrence_forward_zero (k n : ℕ) :
    Filter.Tendsto
      (fun lam : ℝ ↦
        (degenerateDescFactorial lam ((n : ℝ) + 1) (k + 1) -
            degenerateDescFactorial lam 1 (k + 1)) / ((k : ℝ) + 1) -
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.range k,
              ((k + 1).choose r : ℝ) * degenerateDescFactorial lam 1 (k + 1 - r) *
                degFallingSum lam r n)
      (𝓝 0)
      (𝓝 ((((n : ℝ) + 1) ^ (k + 1) - 1) / ((k : ℝ) + 1) -
        (1 / ((k : ℝ) + 1)) *
          ∑ r ∈ Finset.range k, ((k + 1).choose r : ℝ) * (powerSum r n : ℝ))) := by
  have heq : (fun lam : ℝ ↦
        (degenerateDescFactorial lam ((n : ℝ) + 1) (k + 1) -
            degenerateDescFactorial lam 1 (k + 1)) / ((k : ℝ) + 1) -
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.range k,
              ((k + 1).choose r : ℝ) * degenerateDescFactorial lam 1 (k + 1 - r) *
                degFallingSum lam r n) =
      fun lam : ℝ ↦ degFallingSum lam k n := by
    ext lam
    exact (degFallingSum_recurrence_forward lam k n).symm
  rw [heq, ← powerSum_recurrence_forward]
  exact tendsto_degFallingSum_zero k n

private lemma binomial_div_identity {K : Type*} [Field K] [CharZero K] {k r : ℕ} (hr : r < k) :
    (1 / ((k : K) + 1)) * ((k + 1).choose r : K) =
      (k.choose r : K) / ((k - r : K) + 1) := by
  have hnat : (k + 1 - r) * (k + 1).choose r = (k + 1) * k.choose r := by
    have hsym1 : (k + 1).choose (k - r + 1) = (k + 1).choose r := by
      have hle : r ≤ k + 1 := by omega
      have heq : k - r + 1 = k + 1 - r := by omega
      rw [heq, Nat.choose_symm hle]
    have hsym2 : k.choose (k - r) = k.choose r := Nat.choose_symm (le_of_lt hr)
    have hsub : k + 1 - r = k - r + 1 := by omega
    have hmul := Nat.add_one_mul_choose_eq k (k - r)
    rw [hsym1, hsym2] at hmul
    rw [hsub, mul_comm]
    exact hmul.symm
  have hcast : (((k + 1 - r : ℕ) : K)) * ((k + 1).choose r : K) =
      ((k : K) + 1) * (k.choose r : K) := by
    exact_mod_cast hnat
  have hkr : ((k + 1 - r : ℕ) : K) = (k - r : K) + 1 := by
    have h1 : k + 1 - r = k - r + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hr)]
  rw [hkr] at hcast
  have hk0 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkr0 : ((k : K) - (r : K) + 1) ≠ 0 := by
    have hpos : (k - r + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
    have hc : (((k - r + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr hpos
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hr)] using hc
  field_simp [hk0, hkr0]
  linear_combination hcast

/-- Second classical power-sum recurrence, recovered by specializing the backward degenerate
recurrence at $\lambda = 0$:
$S_k(n) = \frac{n^{k + 1}}{k + 1} +
\sum_{r=0}^{k-1} \binom{k}{r} \frac{(-1)^{k - r + 1}}{k - r + 1} S_r(n)$. -/
theorem powerSum_recurrence_backward {K : Type*} [Field K] [CharZero K] (k n : ℕ) :
    (powerSum k n : K) =
      (n : K) ^ (k + 1) / ((k : K) + 1) +
        ∑ r ∈ Finset.range k,
          (k.choose r : K) * ((-1 : K) ^ (k - r + 1) / ((k : K) - (r : K) + 1)) *
            (powerSum r n : K) := by
  have h := degFallingSum_recurrence_backward (0 : K) k n
  simp only [degFallingSum_zero_param, degenerateDescFactorial_zero_left,
    Combinatorics.degenerateAscFactorial_zero_left, one_pow, mul_one] at h
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r < k := Finset.mem_range.mp hr
  have hexp : k + 1 - r = k - r + 1 := by omega
  have hbin := binomial_div_identity (K := K) hrk
  rw [hexp]
  calc
    (1 / ((k : K) + 1)) * (((k + 1).choose r : K) * (-1 : K) ^ (k - r + 1) * (powerSum r n : K))
        = ((1 / ((k : K) + 1)) * ((k + 1).choose r : K)) * (-1 : K) ^ (k - r + 1) *
            (powerSum r n : K) := by ring
    _ = ((k.choose r : K) / ((k : K) - (r : K) + 1)) * (-1 : K) ^ (k - r + 1) *
          (powerSum r n : K) := by rw [hbin]
    _ = (k.choose r : K) * ((-1 : K) ^ (k - r + 1) / ((k : K) - (r : K) + 1)) *
          (powerSum r n : K) := by ring

/-- Limit statement showing that the right-hand side of the backward degenerate recurrence
converges to the right-hand side of the classical backward power-sum recurrence as
$\lambda \to 0$. -/
theorem tendsto_degFallingSum_recurrence_backward_zero (k n : ℕ) :
    Filter.Tendsto
      (fun lam : ℝ ↦
        degenerateDescFactorial lam (n : ℝ) (k + 1) / ((k : ℝ) + 1) +
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.range k,
              ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ (k + 1 - r) *
                Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
                degFallingSum lam r n)
      (𝓝 0)
      (𝓝 ((n : ℝ) ^ (k + 1) / ((k : ℝ) + 1) +
        ∑ r ∈ Finset.range k,
          (k.choose r : ℝ) * ((-1 : ℝ) ^ (k - r + 1) / ((k : ℝ) - (r : ℝ) + 1)) *
            (powerSum r n : ℝ))) := by
  have heq : (fun lam : ℝ ↦
        degenerateDescFactorial lam (n : ℝ) (k + 1) / ((k : ℝ) + 1) +
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.range k,
              ((k + 1).choose r : ℝ) * (-1 : ℝ) ^ (k + 1 - r) *
                Combinatorics.degenerateAscFactorial lam 1 (k + 1 - r) *
                degFallingSum lam r n) =
      fun lam : ℝ ↦ degFallingSum lam k n := by
    ext lam
    exact (degFallingSum_recurrence_backward lam k n).symm
  rw [heq, ← powerSum_recurrence_backward]
  exact tendsto_degFallingSum_zero k n

/-- Classical power-sum recurrence obtained by specializing the probabilistic degenerate
recurrence at $\lambda = 0$:
$S_k(n) = \frac{n (n + 1)^k}{k + 1} -
\frac{1}{k + 1} \sum_{r=1}^{k-1} \binom{k}{r - 1} S_r(n)$. -/
theorem powerSum_recurrence_prob (k n : ℕ) :
    (powerSum k n : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) ^ k / ((k : ℝ) + 1) -
        (1 / ((k : ℝ) + 1)) *
          ∑ r ∈ Finset.Ico 1 k, (k.choose (r - 1) : ℝ) * (powerSum r n : ℝ) := by
  have h := degFallingSum_recurrence_prob (0 : ℝ) k n
  simpa only [degFallingSum_zero_param, degenerateDescFactorial_zero_left, one_pow, one_mul,
    zero_div, zero_mul, sub_zero] using h

/-- Limit statement showing that the right-hand side of the probabilistic degenerate recurrence
converges to the classical power-sum recurrence as $\lambda \to 0$. -/
theorem tendsto_degFallingSum_recurrence_prob_zero (k n : ℕ) :
    Filter.Tendsto
      (fun lam : ℝ ↦
        (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k / ((k : ℝ) + 1) -
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.Ico 1 k,
              degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
                degFallingSum lam r n -
          (lam / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.Ico 1 k,
              (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
                degFallingSum lam r n)
      (𝓝 0)
      (𝓝 ((n : ℝ) * ((n : ℝ) + 1) ^ k / ((k : ℝ) + 1) -
        (1 / ((k : ℝ) + 1)) *
          ∑ r ∈ Finset.Ico 1 k, (k.choose (r - 1) : ℝ) * (powerSum r n : ℝ))) := by
  have heq : (fun lam : ℝ ↦
        (n : ℝ) * degenerateDescFactorial lam ((n : ℝ) + 1) k / ((k : ℝ) + 1) -
          (1 / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.Ico 1 k,
              degenerateDescFactorial lam 1 (k + 1 - r) * (k.choose (r - 1) : ℝ) *
                degFallingSum lam r n -
          (lam / ((k : ℝ) + 1)) *
            ∑ r ∈ Finset.Ico 1 k,
              (r : ℝ) * (k.choose r : ℝ) * degenerateDescFactorial lam 1 (k - r) *
                degFallingSum lam r n) =
      fun lam : ℝ ↦ degFallingSum lam k n := by
    ext lam
    exact (degFallingSum_recurrence_prob lam k n).symm
  rw [heq, ← powerSum_recurrence_prob]
  exact tendsto_degFallingSum_zero k n

end ClassicalLimits

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def geomHalfPMF : PMF ℕ :=
  ⟨fun x : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (x + 1), by
    have htsum : ∑' x : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (x + 1) = 1 := by
      have hfac : (fun x : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (x + 1)) =
          fun x : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ x := by
        ext x
        rw [pow_succ']
      have hhalf : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.sub_eq_of_eq_add (by simp)]
        rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
      rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hhalf,
        ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

private lemma geomHalf_apply_singleton (x : ℕ) :
    geomHalfPMF.toMeasure.real {x} = (1 / 2 : ℝ) ^ (x + 1) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton geomHalfPMF x (measurableSet_singleton x)]
  change ((2 : ℝ≥0∞)⁻¹ ^ (x + 1)).toReal = (1 / 2 : ℝ) ^ (x + 1)
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private lemma natCast_le_two_mul_three_halves_pow (x : ℕ) :
    (x : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ x := by
  induction x with
  | zero => norm_num
  | succ x ih =>
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ x := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

private lemma geomHalf_integrable_two :
    Integrable (fun ω : ℕ ↦ degenerateDescFactorial (2 : ℝ) (id ω : ℝ) 2)
      geomHalfPMF.toMeasure := by
  have htail_summable : Summable (fun x : ℕ ↦
      (degenerateDescFactorial (2 : ℝ) ((x : ℝ) + 1) 2 -
        degenerateDescFactorial (2 : ℝ) (x : ℝ) 2) *
        geomHalfPMF.toMeasure.real {ω : ℕ | x < id ω}) := by
    have hbound : ∀ x : ℕ,
        ‖(degenerateDescFactorial (2 : ℝ) ((x : ℝ) + 1) 2 -
            degenerateDescFactorial (2 : ℝ) (x : ℝ) 2) *
            geomHalfPMF.toMeasure.real {ω : ℕ | x < id ω}‖ ≤
          (5 / 2 : ℝ) * (3 / 4 : ℝ) ^ x := by
      intro x
      have hdiff : degenerateDescFactorial (2 : ℝ) ((x : ℝ) + 1) 2 -
          degenerateDescFactorial (2 : ℝ) (x : ℝ) 2 = 2 * (x : ℝ) - 1 := by
        rw [degenerateDescFactorial_two, degenerateDescFactorial_two]
        ring
      have htail_le : geomHalfPMF.toMeasure.real {ω : ℕ | x < id ω} ≤ (1 / 2 : ℝ) ^ (x + 1) := by
        have hunion : {ω : ℕ | x < id ω} = ⋃ m : ℕ, ({x + 1 + m} : Set ℕ) := by
          ext ω
          simp only [Set.mem_ofPred_eq, id_eq, Set.mem_iUnion, Set.mem_singleton_iff]
          constructor
          · intro h; exact ⟨ω - (x + 1), by omega⟩
          · rintro ⟨m, rfl⟩; omega
        have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ ({x + 1 + m} : Set ℕ)) := by
          intro m₁ m₂ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2
          simp only [Set.mem_singleton_iff] at h1 h2
          exact hne (by omega)
        have hmeas : geomHalfPMF.toMeasure {ω : ℕ | x < id ω} =
            ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (x + 1 + m + 1) := by
          rw [hunion, MeasureTheory.measure_iUnion hdisj (fun m ↦ measurableSet_singleton _)]
          refine tsum_congr fun m ↦ ?_
          rw [PMF.toMeasure_apply_singleton geomHalfPMF _ (measurableSet_singleton _)]
          rfl
        have htsum : ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (x + 1 + m + 1) = (2 : ℝ≥0∞)⁻¹ ^ (x + 1) := by
          have hfac : (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (x + 1 + m + 1)) =
              fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (x + 1) * (2 : ℝ≥0∞)⁻¹ ^ (m + 1) := by
            ext m
            rw [← pow_add]
            congr 1
          rw [hfac, ENNReal.tsum_mul_left, show (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) = 1 from
            geomHalfPMF.tsum_coe, mul_one]
        rw [Measure.real, hmeas, htsum, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat, one_div]
      rw [hdiff, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg MeasureTheory.measureReal_nonneg]
      have habs : |2 * (x : ℝ) - 1| ≤ 2 * (x : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x]
      have h1 : |2 * (x : ℝ) - 1| * geomHalfPMF.toMeasure.real {ω : ℕ | x < id ω} ≤
          (2 * (x : ℝ) + 1) * (1 / 2 : ℝ) ^ (x + 1) :=
        mul_le_mul habs htail_le MeasureTheory.measureReal_nonneg (by positivity)
      have hx_le := natCast_le_two_mul_three_halves_pow x
      have hpow_ge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ x := one_le_pow₀ (by norm_num)
      have h2 : (2 * (x : ℝ) + 1) * (1 / 2 : ℝ) ^ (x + 1) ≤ (5 / 2 : ℝ) * (3 / 4 : ℝ) ^ x := by
        have h34 : (3 / 2 : ℝ) ^ x * (1 / 2 : ℝ) ^ x = (3 / 4 : ℝ) ^ x := by
          rw [← mul_pow]
          norm_num
        rw [pow_succ, ← mul_assoc]
        have hlin : (2 * (x : ℝ) + 1) ≤ 5 * (3 / 2 : ℝ) ^ x := by linarith
        have hmul := mul_le_mul_of_nonneg_right hlin (by positivity : 0 ≤ (1 / 2 : ℝ) ^ x * (1 / 2))
        calc (2 * (x : ℝ) + 1) * (1 / 2 : ℝ) ^ x * (1 / 2)
            = (2 * (x : ℝ) + 1) * ((1 / 2 : ℝ) ^ x * (1 / 2)) := by ring
          _ ≤ 5 * (3 / 2 : ℝ) ^ x * ((1 / 2 : ℝ) ^ x * (1 / 2)) := hmul
          _ = (5 / 2 : ℝ) * ((3 / 2 : ℝ) ^ x * (1 / 2 : ℝ) ^ x) := by ring
          _ = (5 / 2 : ℝ) * (3 / 4 : ℝ) ^ x := by rw [h34]
      exact le_trans h1 h2
    have hdom : Summable (fun x : ℕ ↦ (5 / 2 : ℝ) * (3 / 4 : ℝ) ^ x) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (5 / 2 : ℝ)
    exact Summable.of_norm_bounded hdom hbound
  exact (integrable_degenerateDescFactorial_iff_summable_tail measurable_id (2 : ℝ)
    (by omega : 1 ≤ 2)).mpr htail_summable

/-- Joint intended-domain non-vacuity witness for the degenerate-moment tail-sum identity on an
infinite-support geometric random variable $X \sim \mathrm{Geom}(1/2)$ on $\mathbb{N}$ with
$k = 2$ and $\lambda = 2$, where $(x)_{2,2} = x(x - 2)$ changes sign at $x = 1$ (taking value
$-1 < 0$) and has convergent tail series matching $E[(X)_{2,2}]$. -/
theorem exists_infinite_support_degenerateMoment_witness :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (X : ℕ → ℕ),
      Measurable X ∧
      (∀ x : ℕ, 0 < μ.real {ω | X ω = x}) ∧
      degenerateDescFactorial (2 : ℝ) (1 : ℝ) 2 < 0 ∧
      Integrable (fun ω ↦ degenerateDescFactorial (2 : ℝ) (X ω : ℝ) 2) μ ∧
      HasSum
        (fun x : ℕ ↦
          (degenerateDescFactorial (2 : ℝ) ((x : ℝ) + 1) 2 -
              degenerateDescFactorial (2 : ℝ) (x : ℝ) 2) * μ.real {ω | x < X ω})
        (∫ ω, degenerateDescFactorial (2 : ℝ) (X ω : ℝ) 2 ∂μ) := by
  refine ⟨geomHalfPMF.toMeasure, inferInstance, id, measurable_id, ?_, ?_,
    geomHalf_integrable_two,
    hasSum_degenerateMoment measurable_id (2 : ℝ) (by omega : 1 ≤ 2) geomHalf_integrable_two⟩
  · intro x
    have hset : {ω : ℕ | id ω = x} = ({x} : Set ℕ) := by ext ω; simp
    rw [hset, geomHalf_apply_singleton]
    positivity
  · rw [degenerateDescFactorial_two]
    norm_num

/-- Concrete numerical evaluation and sharpness of the positivity hypotheses $m \ge 1$ / $k \ge 1$
in the degenerate Bernoulli sum, degenerate Stirling expansion, and degenerate-moment tail-sum
formulas (each fails at index $0$). -/
theorem exists_hypothesis_sharpness_witness :
    degFallingSum (3 : ℝ) 2 2 = -4 ∧
    (degFallingSum (3 : ℝ) 0 (2 - 1) ≠
      (1 / ((0 : ℝ) + 1)) *
        ∑ l ∈ Finset.range (0 + 1),
          ((0 + 1).choose l : ℝ) * degenerateDescFactorial (3 : ℝ) (2 : ℝ) (0 + 1 - l) *
            Bernoulli.degenerateBernoulliNum (3 : ℝ) l) ∧
    (degFallingSum (3 : ℝ) 0 2 ≠
      ∑ l ∈ Finset.Icc 1 0,
        degenerateStirlingSecond (3 : ℝ) 0 l * ((2 + 1).choose (l + 1) : ℝ) * (l.factorial : ℝ)) ∧
    (∫ ω : ℕ, degenerateDescFactorial (3 : ℝ) (ω : ℝ) 0 ∂(Measure.dirac (1 : ℕ)) ≠
      ∑' x : ℕ,
        (degenerateDescFactorial (3 : ℝ) ((x : ℝ) + 1) 0 -
            degenerateDescFactorial (3 : ℝ) (x : ℝ) 0) *
          (Measure.dirac (1 : ℕ)).real {ω : ℕ | x < ω}) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [degFallingSum_succ_right, degFallingSum_one_right, degenerateDescFactorial_two,
      degenerateDescFactorial_two]
    norm_num
  · simp
  · simp
  · simp

end Witnesses

end Papers.arxiv_2409_07742
