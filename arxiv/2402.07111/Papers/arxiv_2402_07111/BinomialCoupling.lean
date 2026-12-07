module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Monotone Binomial Expectations and Simultaneous Mother–Daughter Couplings

This module develops discrete binomial expectation operators and explicit probability-space
couplings of binomial distributions used to establish monotonicity of rejuvenation intervals,
expected replicative lifespans, and Perron–Frobenius population growth rates.

## Main declarations

- `Papers.arxiv_2402_07111.binomExpect`: expectation of a function `f : ℕ → ℝ`
  under the binomial distribution with `k` trials and success probability `p`.
- `Papers.arxiv_2402_07111.binomExpect_antitone_trials`,
  `Papers.arxiv_2402_07111.binomExpect_strictAnti_trials`,
  `Papers.arxiv_2402_07111.binomExpect_strictAnti_trials_of_strictAnti`,
  `Papers.arxiv_2402_07111.binomExpect_antitone_prob`,
  `Papers.arxiv_2402_07111.binomExpect_strictAnti_prob`: monotone and strictly
  monotone stochastic comparisons for `binomExpect` on antitone functions.
- `Papers.arxiv_2402_07111.binomExpect_ge_eval`,
  `Papers.arxiv_2402_07111.binomExpect_gt_eval`: lower bounds comparing
  `binomExpect k p f` to the endpoint value `f k`.
- `Papers.arxiv_2402_07111.symBinomExpect`: symmetric mother–daughter binomial
  expectation `binomExpect k p f + binomExpect k (1 - p) f`, together with its monotonicity
  and strict lower-bound properties.
- `Papers.arxiv_2402_07111.exists_monotone_binomial_coupling`,
  `Papers.arxiv_2402_07111.exists_strict_prob_binomial_coupling`: explicit
  common-probability-space monotone (and strictly separating) couplings of `Bin(k, p)` and
  `Bin(k', p')`.
- `Papers.arxiv_2402_07111.exists_simultaneous_mother_daughter_coupling`:
  explicit common-probability-space coupling of `Bin(k, p)` and `Bin(k', p)` for `k ≤ k'`
  such that both the success counts `B ≤ B'` and the complementary failure counts
  `k - B ≤ k' - B'` are ordered everywhere.

## Source correspondence

Supports the coupling arguments in the proofs of Propositions `\ref{cop}`, `\ref{coup}`, and
`\ref{cou}` (including equation `\eqref{p7}`) of Sagitov, Eriksson, and Cvijovic,
arXiv:2402.07111v2.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2402_07111

section BinomExpect

/-- Binomial expectation of a real-valued function `f : ℕ → ℝ` with `k` trials and
success probability `p : ℝ`. -/
def binomExpect (k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) * f j

lemma binomExpect_def (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binomExpect k p f =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) * f j := rfl

@[simp]
lemma binomExpect_zero (p : ℝ) (f : ℕ → ℝ) : binomExpect 0 p f = f 0 := by
  simp [binomExpect]

/-- Pascal recurrence for the binomial expectation operator: conditioning on the first trial
splits `binomExpect (k + 1) p f` into a convex combination of `f` and its shift. -/
theorem binomExpect_succ (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binomExpect (k + 1) p f =
      (1 - p) * binomExpect k p f + p * binomExpect k p (fun j ↦ f (j + 1)) := by
  rw [binomExpect_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
  have hsplit :
      ∑ j ∈ Finset.range (k + 1),
        ((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) * f (j + 1) =
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j) * f (j + 1)) +
      (∑ j ∈ Finset.range (k + 1),
        (k.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j) * f (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [hsplit]
  have hshift :
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j) * f (j + 1) =
      p * binomExpect k p (fun j ↦ f (j + 1)) := by
    rw [binomExpect_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have hstay :
      (∑ j ∈ Finset.range (k + 1),
        (k.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j) * f (j + 1)) +
        (1 - p) ^ (k + 1) * f 0 =
      (1 - p) * binomExpect k p f := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul,
      zero_mul, add_zero]
    rw [binomExpect_def, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · rw [pow_succ]
      ring
  linarith

@[simp]
lemma binomExpect_const (k : ℕ) (p c : ℝ) : binomExpect k p (fun _ ↦ c) = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomExpect_succ, ih]
    ring

lemma binomExpect_add (k : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binomExpect k p (fun j ↦ f j + g j) = binomExpect k p f + binomExpect k p g := by
  simp only [binomExpect_def, mul_add, Finset.sum_add_distrib]

lemma binomExpect_sub (k : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binomExpect k p (fun j ↦ f j - g j) = binomExpect k p f - binomExpect k p g := by
  simp only [binomExpect_def, mul_sub, Finset.sum_sub_distrib]

lemma binomExpect_smul (k : ℕ) (p c : ℝ) (f : ℕ → ℝ) :
    binomExpect k p (fun j ↦ c * f j) = c * binomExpect k p f := by
  rw [binomExpect_def, binomExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Congruence for `binomExpect`: two functions agreeing on `{0, ..., k}` have equal
binomial expectations. -/
lemma binomExpect_congr {k : ℕ} {p : ℝ} {f g : ℕ → ℝ} (h : ∀ j ≤ k, f j = g j) :
    binomExpect k p f = binomExpect k p g := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Nonnegativity of `binomExpect` when `p ∈ [0, 1]` and `f` is nonnegative on `{0, ..., k}`. -/
lemma binomExpect_nonneg {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ j ≤ k, 0 ≤ f j) :
    0 ≤ binomExpect k p f := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg h1p _)) (hf j hjk)

/-- Expectation of the identity function under `Bin(k, p)` is `k * p`. -/
@[simp]
lemma binomExpect_id (k : ℕ) (p : ℝ) : binomExpect k p (fun j ↦ (j : ℝ)) = (k : ℝ) * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [binomExpect_succ, ih]
    have hshift :
        binomExpect k p (fun j ↦ ((j + 1 : ℕ) : ℝ)) = (k : ℝ) * p + 1 := by
      have heq : (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) = fun j : ℕ ↦ (j : ℝ) + 1 := by
        ext j; push_cast; rfl
      rw [heq, binomExpect_add, ih, binomExpect_const]
    rw [hshift]
    push_cast
    ring

/-- Reflecting the success probability `p ↦ 1 - p` reflects the argument `j ↦ k - j`. -/
lemma binomExpect_one_sub (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binomExpect k (1 - p) f = binomExpect k p (fun j ↦ f (k - j)) := by
  rw [binomExpect_def, binomExpect_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm hjk, Nat.sub_sub_self hjk, sub_sub_cancel]
  ring

@[simp]
lemma binomExpect_zero_prob (k : ℕ) (f : ℕ → ℝ) : binomExpect k 0 f = f 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [binomExpect_succ, ih]

@[simp]
lemma binomExpect_one_prob (k : ℕ) (f : ℕ → ℝ) : binomExpect k 1 f = f k := by
  rw [← sub_zero (1 : ℝ), binomExpect_one_sub, binomExpect_zero_prob, Nat.sub_zero]

/-- Pointwise monotonicity of `binomExpect` in the integrand when `p ∈ [0, 1]`. -/
lemma binomExpect_le_binomExpect {k : ℕ} {p : ℝ} {f g : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hfg : ∀ j ≤ k, f j ≤ g j) :
    binomExpect k p f ≤ binomExpect k p g := by
  have hdiff : 0 ≤ binomExpect k p (fun j ↦ g j - f j) :=
    binomExpect_nonneg hp0 hp1 fun j hj ↦ sub_nonneg.mpr (hfg j hj)
  rw [binomExpect_sub] at hdiff
  linarith

/-- On `unitInterval`, `binomExpect k p f` coincides with the Bochner integral of `f` against
Mathlib's binomial measure `Bin(k, p)`. -/
lemma integral_binomial_eq_binomExpect (k : ℕ) (p : I) (f : ℕ → ℝ) :
    ∫ j, f j ∂Bin(k, p) = binomExpect k (p : ℝ) f := by
  rw [integral_binomial, binomExpect_def, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul]

end BinomExpect

section Monotonicity

/-- Increasing the trial count decreases `binomExpect` on antitone functions. -/
theorem binomExpect_antitone_trials {k k' : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkk' : k ≤ k')
    (hf : ∀ a b, a ≤ b → b ≤ k' → f b ≤ f a) :
    binomExpect k' p f ≤ binomExpect k p f := by
  induction hkk' with
  | refl => exact le_rfl
  | @step m hkm ih =>
    have hstep : binomExpect (m + 1) p f ≤ binomExpect m p f := by
      rw [binomExpect_succ]
      have hshift : binomExpect m p (fun j ↦ f (j + 1)) ≤ binomExpect m p f :=
        binomExpect_le_binomExpect hp0 hp1 fun j hj ↦
          hf j (j + 1) (Nat.le_succ j) (Nat.succ_le_succ hj)
      have hmul : p * binomExpect m p (fun j ↦ f (j + 1)) ≤ p * binomExpect m p f :=
        mul_le_mul_of_nonneg_left hshift hp0
      linarith
    exact hstep.trans (ih fun a b hab hbm ↦ hf a b hab (hbm.trans (Nat.le_succ m)))

/-- Strictly increasing the trial count strictly decreases `binomExpect` on antitone functions
when `0 < p < 1` and `f (k + 1) < f 0`. -/
theorem binomExpect_strictAnti_trials {k k' : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hkk' : k < k')
    (hf : ∀ a b, a ≤ b → b ≤ k' → f b ≤ f a) (hstrict : f (k + 1) < f 0) :
    binomExpect k' p f < binomExpect k p f := by
  have hk'1 : k + 1 ≤ k' := Nat.succ_le_of_lt hkk'
  have hle_tail : binomExpect k' p f ≤ binomExpect (k + 1) p f :=
    binomExpect_antitone_trials hp0.le hp1.le hk'1 hf
  have hstep : binomExpect (k + 1) p f < binomExpect k p f := by
    rw [binomExpect_succ]
    have hshift_lt : binomExpect k p (fun j ↦ f (j + 1)) < binomExpect k p f := by
      rw [← sub_pos, ← binomExpect_sub, binomExpect_def]
      have hnonneg : ∀ j ∈ Finset.range (k + 1),
          0 ≤ (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (f j - f (j + 1)) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
          (pow_nonneg (sub_nonneg.mpr hp1.le) _))
          (sub_nonneg.mpr (hf j (j + 1) (Nat.le_succ j)
            ((Nat.succ_le_succ hjk).trans hk'1)))
      obtain ⟨j₀, hj₀k, hj₀pos⟩ : ∃ j₀ ≤ k, f (j₀ + 1) < f j₀ := by
        by_contra hall
        push Not at hall
        have hconst : ∀ j ≤ k + 1, f 0 ≤ f j := by
          intro j hj
          induction j with
          | zero => exact le_rfl
          | succ j ih =>
            exact (ih (Nat.le_of_succ_le hj)).trans (hall j (Nat.lt_succ_iff.mp hj))
        linarith [hconst (k + 1) le_rfl]
      have hj₀mem : j₀ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀k)
      have hterm_pos :
          0 < (k.choose j₀ : ℝ) * p ^ j₀ * (1 - p) ^ (k - j₀) * (f j₀ - f (j₀ + 1)) := by
        have hchoose : 0 < (k.choose j₀ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj₀k)
        exact mul_pos (mul_pos (mul_pos hchoose (pow_pos hp0 _))
          (pow_pos (sub_pos.mpr hp1) _)) (sub_pos.mpr hj₀pos)
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hj₀mem)
    have hmul : p * binomExpect k p (fun j ↦ f (j + 1)) < p * binomExpect k p f :=
      mul_lt_mul_of_pos_left hshift_lt hp0
    linarith
  exact lt_of_le_of_lt hle_tail hstep

/-- Strictly increasing the trial count strictly decreases `binomExpect` on functions that are
strictly antitone on `{0, ..., k'}` whenever `0 < p ≤ 1`. -/
theorem binomExpect_strictAnti_trials_of_strictAnti {k k' : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hkk' : k < k')
    (hf : ∀ a b, a < b → b ≤ k' → f b < f a) :
    binomExpect k' p f < binomExpect k p f := by
  have hanti : ∀ a b, a ≤ b → b ≤ k' → f b ≤ f a := by
    intro a b hab hbk'
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hf a b hlt hbk').le
  by_cases hp : p < 1
  · exact binomExpect_strictAnti_trials hp0 hp hkk' hanti
      (hf 0 (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt hkk'))
  · have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hp)
    subst hp_eq
    simp only [binomExpect_one_prob]
    exact hf k k' hkk' le_rfl

/-- Increasing the success probability decreases `binomExpect` on antitone functions. -/
theorem binomExpect_antitone_prob {k : ℕ} {p p' : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hpp' : p ≤ p') (hp'1 : p' ≤ 1)
    (hf : ∀ a b, a ≤ b → b ≤ k → f b ≤ f a) :
    binomExpect k p' f ≤ binomExpect k p f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [binomExpect_succ, binomExpect_succ]
    have h1 : binomExpect k p' f ≤ binomExpect k p f :=
      ih fun a b hab hbk ↦ hf a b hab (hbk.trans (Nat.le_succ k))
    have h2 : binomExpect k p' (fun j ↦ f (j + 1)) ≤ binomExpect k p (fun j ↦ f (j + 1)) :=
      ih fun a b hab hbk ↦ hf (a + 1) (b + 1) (Nat.succ_le_succ hab) (Nat.succ_le_succ hbk)
    have h3 : binomExpect k p (fun j ↦ f (j + 1)) ≤ binomExpect k p f :=
      binomExpect_le_binomExpect hp0 (hpp'.trans hp'1) fun j hj ↦
        hf j (j + 1) (Nat.le_succ j) (Nat.succ_le_succ hj)
    have hdiff : 0 ≤ p' - p := sub_nonneg.mpr hpp'
    have h1p' : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
    have hp'0 : 0 ≤ p' := hp0.trans hpp'
    have hstep1 : (1 - p') * binomExpect k p' f ≤ (1 - p') * binomExpect k p f :=
      mul_le_mul_of_nonneg_left h1 h1p'
    have hstep2 :
        p' * binomExpect k p' (fun j ↦ f (j + 1)) ≤
          p' * binomExpect k p (fun j ↦ f (j + 1)) :=
      mul_le_mul_of_nonneg_left h2 hp'0
    have hstep3 :
        (p' - p) * binomExpect k p (fun j ↦ f (j + 1)) ≤ (p' - p) * binomExpect k p f :=
      mul_le_mul_of_nonneg_left h3 hdiff
    linarith

/-- Strictly increasing the success probability strictly decreases `binomExpect` on antitone
functions that are non-constant on `{0, ..., k}` when `1 ≤ k`. -/
theorem binomExpect_strictAnti_prob {k : ℕ} {p p' : ℝ} {f : ℕ → ℝ}
    (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hpp' : p < p') (hp'1 : p' ≤ 1)
    (hf : ∀ a b, a ≤ b → b ≤ k → f b ≤ f a) (hstrict : f k < f 0) :
    binomExpect k p' f < binomExpect k p f := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [binomExpect_succ, binomExpect_zero]
      nlinarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [binomExpect_succ, binomExpect_succ]
      have hf0 : ∀ a b, a ≤ b → b ≤ k → f b ≤ f a :=
        fun a b hab hbk ↦ hf a b hab (hbk.trans (Nat.le_succ k))
      have hf1 : ∀ a b, a ≤ b → b ≤ k → f (b + 1) ≤ f (a + 1) :=
        fun a b hab hbk ↦ hf (a + 1) (b + 1) (Nat.succ_le_succ hab) (Nat.succ_le_succ hbk)
      have h1 : binomExpect k p' f ≤ binomExpect k p f :=
        binomExpect_antitone_prob hp0 hpp'.le hp'1 hf0
      have h2 : binomExpect k p' (fun j ↦ f (j + 1)) ≤ binomExpect k p (fun j ↦ f (j + 1)) :=
        binomExpect_antitone_prob hp0 hpp'.le hp'1 hf1
      have h3 : binomExpect k p (fun j ↦ f (j + 1)) ≤ binomExpect k p f :=
        binomExpect_le_binomExpect hp0 (hpp'.le.trans hp'1) fun j hj ↦
          hf j (j + 1) (Nat.le_succ j) (Nat.succ_le_succ hj)
      have hdiff : 0 < p' - p := sub_pos.mpr hpp'
      have h1p' : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1
      have hp'0 : 0 < p' := lt_of_le_of_lt hp0 hpp'
      have hmid : f (k + 1) < f 1 ∨ f k < f 0 := by
        by_contra hcon
        push Not at hcon
        have hle1 : f 1 ≤ f (k + 1) := hcon.1
        have hle2 : f 0 ≤ f k := hcon.2
        have h1k : f k ≤ f 1 := hf 1 k hk1 (Nat.le_succ k)
        linarith
      rcases hmid with hlt1 | hlt0
      · have h2s :
            binomExpect k p' (fun j ↦ f (j + 1)) < binomExpect k p (fun j ↦ f (j + 1)) :=
          ih hk1 hf1 hlt1
        have hstep1 : (1 - p') * binomExpect k p' f ≤ (1 - p') * binomExpect k p f :=
          mul_le_mul_of_nonneg_left h1 h1p'
        have hstep2 :
            p' * binomExpect k p' (fun j ↦ f (j + 1)) <
              p' * binomExpect k p (fun j ↦ f (j + 1)) :=
          mul_lt_mul_of_pos_left h2s hp'0
        have hstep3 :
            (p' - p) * binomExpect k p (fun j ↦ f (j + 1)) ≤ (p' - p) * binomExpect k p f :=
          mul_le_mul_of_nonneg_left h3 hdiff.le
        linarith
      · by_cases hp'eq : p' = 1
        · subst hp'eq
          have hgap : f (k + 1) < f 0 := hstrict
          have h2le :
              binomExpect k 1 (fun j ↦ f (j + 1)) ≤ binomExpect k p (fun j ↦ f (j + 1)) := h2
          by_cases h1lt : f (k + 1) < f 1
          · have h2s :
                binomExpect k 1 (fun j ↦ f (j + 1)) < binomExpect k p (fun j ↦ f (j + 1)) :=
              ih hk1 hf1 h1lt
            nlinarith
          · push Not at h1lt
            have h1eq : f 1 ≤ f (k + 1) := h1lt
            have h3s : binomExpect k p (fun j ↦ f (j + 1)) < binomExpect k p f := by
              rw [← sub_pos, ← binomExpect_sub, binomExpect_def]
              have hnonneg : ∀ j ∈ Finset.range (k + 1),
                  0 ≤ (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (f j - f (j + 1)) := by
                intro j hj
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hpp'.le
                exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg hp0 _)) (pow_nonneg h1p _))
                  (sub_nonneg.mpr (hf j (j + 1) (Nat.le_succ j) (Nat.succ_le_succ hjk)))
              have h0mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
              have h0pos :
                  0 < (k.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (k - 0) * (f 0 - f 1) := by
                simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
                  Nat.sub_zero, one_mul]
                exact mul_pos (pow_pos (sub_pos.mpr hpp') k) (by linarith)
              exact lt_of_lt_of_le h0pos
                (Finset.single_le_sum hnonneg h0mem)
            have hstep3 :
                (1 - p) * binomExpect k p (fun j ↦ f (j + 1)) <
                  (1 - p) * binomExpect k p f :=
              mul_lt_mul_of_pos_left h3s hdiff
            nlinarith
        · have h1p'pos : 0 < 1 - p' := sub_pos.mpr (lt_of_le_of_ne hp'1 hp'eq)
          have h1s : binomExpect k p' f < binomExpect k p f := ih hk1 hf0 hlt0
          have hstep1 : (1 - p') * binomExpect k p' f < (1 - p') * binomExpect k p f :=
            mul_lt_mul_of_pos_left h1s h1p'pos
          have hstep2 :
              p' * binomExpect k p' (fun j ↦ f (j + 1)) ≤
                p' * binomExpect k p (fun j ↦ f (j + 1)) :=
            mul_le_mul_of_nonneg_left h2 hp'0.le
          have hstep3 :
              (p' - p) * binomExpect k p (fun j ↦ f (j + 1)) ≤ (p' - p) * binomExpect k p f :=
            mul_le_mul_of_nonneg_left h3 hdiff.le
          linarith

/-- Lower bound comparing `binomExpect k p f` to the endpoint value `f k` when `f k` minimizes
`f` on `{0, ..., k}`. -/
theorem binomExpect_ge_eval {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ j ≤ k, f k ≤ f j) :
    f k ≤ binomExpect k p f := by
  calc
    f k = binomExpect k p (fun _ ↦ f k) := (binomExpect_const k p (f k)).symm
    _ ≤ binomExpect k p f := binomExpect_le_binomExpect hp0 hp1 hf

/-- Strict lower bound comparing `binomExpect k p f` to `f k` when `1 ≤ k`, `0 ≤ p < 1`,
`f k` minimizes `f` on `{0, ..., k}`, and `f k < f 0`. -/
theorem binomExpect_gt_eval {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hf : ∀ j ≤ k, f k ≤ f j) (hstrict : f k < f 0) :
    f k < binomExpect k p f := by
  rw [← sub_pos, ← binomExpect_const k p (f k), ← binomExpect_sub, binomExpect_def]
  have hnonneg : ∀ j ∈ Finset.range (k + 1),
      0 ≤ (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) * (f j - f k) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg h1p _)) (sub_nonneg.mpr (hf j hjk))
  have hkpos : 0 < k := hk
  have h0pos : 0 < (k.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (k - 0) * (f 0 - f k) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, one_mul]
    exact mul_pos (pow_pos (sub_pos.mpr hp1) k) (sub_pos.mpr hstrict)
  exact lt_of_lt_of_le h0pos
    (Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_trans hkpos (Nat.lt_succ_self k))))

end Monotonicity

section SymBinomExpect

/-- Symmetric mother–daughter binomial expectation: the sum of binomial expectations under
retention probability `p` (mother) and `1 - p` (daughter). -/
def symBinomExpect (k : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  binomExpect k p f + binomExpect k (1 - p) f

lemma symBinomExpect_def (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    symBinomExpect k p f = binomExpect k p f + binomExpect k (1 - p) f := rfl

@[simp]
lemma symBinomExpect_symm (k : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    symBinomExpect k (1 - p) f = symBinomExpect k p f := by
  rw [symBinomExpect_def, symBinomExpect_def, sub_sub_cancel, add_comm]

/-- Increasing the trial count decreases the symmetric mother–daughter binomial expectation
on antitone functions. -/
theorem symBinomExpect_antitone_trials {k k' : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hkk' : k ≤ k')
    (hf : ∀ a b, a ≤ b → b ≤ k' → f b ≤ f a) :
    symBinomExpect k' p f ≤ symBinomExpect k p f := by
  rw [symBinomExpect_def, symBinomExpect_def]
  exact add_le_add
    (binomExpect_antitone_trials hp0 hp1 hkk' hf)
    (binomExpect_antitone_trials (sub_nonneg.mpr hp1) (by linarith) hkk' hf)

/-- Lower bound comparing `symBinomExpect k p f` to `2 * f k` when `f k` minimizes `f` on
`{0, ..., k}`. -/
theorem symBinomExpect_ge_two_mul_eval {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ j ≤ k, f k ≤ f j) :
    2 * f k ≤ symBinomExpect k p f := by
  rw [symBinomExpect_def]
  have h1 : f k ≤ binomExpect k p f := binomExpect_ge_eval hp0 hp1 hf
  have h2 : f k ≤ binomExpect k (1 - p) f :=
    binomExpect_ge_eval (sub_nonneg.mpr hp1) (by linarith) hf
  linarith

/-- Lower bound comparing `symBinomExpect k p f` to `f k` when `0 ≤ f k` and `f k` minimizes
`f` on `{0, ..., k}`. -/
theorem symBinomExpect_ge_eval {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ j ≤ k, f k ≤ f j) (hfk : 0 ≤ f k) :
    f k ≤ symBinomExpect k p f := by
  linarith [symBinomExpect_ge_two_mul_eval hp0 hp1 hf]

/-- Strict lower bound comparing `symBinomExpect k p f` to `f k` for all `p ∈ [0, 1]` when
`1 ≤ k`, `0 ≤ f k`, `f k` minimizes `f` on `{0, ..., k}`, and `f k < f 0`. -/
theorem symBinomExpect_gt_eval {k : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hk : 1 ≤ k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hf : ∀ j ≤ k, f k ≤ f j) (hfk : 0 ≤ f k) (hstrict : f k < f 0) :
    f k < symBinomExpect k p f := by
  rw [symBinomExpect_def]
  by_cases hp : p < 1
  · have h1 : f k < binomExpect k p f := binomExpect_gt_eval hk hp0 hp hf hstrict
    have h2 : f k ≤ binomExpect k (1 - p) f :=
      binomExpect_ge_eval (sub_nonneg.mpr hp1) (by linarith) hf
    linarith
  · have hp_eq : p = 1 := le_antisymm hp1 (not_lt.mp hp)
    subst hp_eq
    simp only [binomExpect_one_prob, sub_self, binomExpect_zero_prob]
    linarith

end SymBinomExpect

section MeasureCoupling

private lemma uniformMeasure_real_Iic (r : I) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Iic (r : ℝ)) = r := by
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
  split_ifs with hzero hone
  · exact (le_antisymm hzero r.property.1).symm
  · exact (le_antisymm r.property.2 hone).symm
  · simp

private lemma hasLaw_card_filter_castLE {k k' : ℕ} (hkk' : k ≤ k') (r : I) :
    HasLaw
      (fun z : Fin k' → ℝ ↦
        (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ (r : ℝ)).card)
      Bin(k, r)
      (Measure.pi fun _ : Fin k' ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  classical
  let P : Measure (Fin k' → ℝ) :=
    Measure.pi fun _ : Fin k' ↦ TauCeti.Probability.uniformMeasure 0 1
  have hpi : iIndepFun (fun i : Fin k' ↦ fun z : Fin k' → ℝ ↦ z i) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun j : Fin k ↦ fun z : Fin k' → ℝ ↦ z (Fin.castLE hkk' j)) P :=
    hpi.precomp (Fin.castLE_injective hkk')
  have hlaw : ∀ j : Fin k,
      HasLaw (fun z : Fin k' → ℝ ↦ z (Fin.castLE hkk' j))
        (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin k' ↦
      TauCeti.Probability.uniformMeasure 0 1) (Fin.castLE hkk' j)).hasLaw
  simpa only [TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin,
    uniformMeasure_real_Iic, Subtype.coe_eta, mem_Iic] using
    (hindep.hasLaw_card_filter_mem hlaw (s := fun _ ↦ Iic (r : ℝ)) (fun _ ↦ measurableSet_Iic))

private lemma measurable_card_filter_castLE {k k' : ℕ} (hkk' : k ≤ k') (r : ℝ)
    [DecidablePred (· ≤ r)] :
    Measurable (fun z : Fin k' → ℝ ↦
      (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ r).card) := by
  have hsum :
      (fun z : Fin k' → ℝ ↦
        (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ r).card) =
      fun z ↦ ∑ j : Fin k, (Iic r).indicator (1 : ℝ → ℕ) (z (Fin.castLE hkk' j)) := by
    ext z
    simp [Set.indicator_apply]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply _)

/-- Explicit common-probability-space monotone coupling of two binomial distributions
`Bin(k, p)` and `Bin(k', p')` whenever `k ≤ k'` and `p ≤ p'` in `unitInterval`. -/
theorem exists_monotone_binomial_coupling {k k' : ℕ} {p p' : I}
    (hkk' : k ≤ k') (hpp' : p ≤ p') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B B' : Ω → ℕ),
      Measurable B ∧ Measurable B' ∧
      HasLaw B Bin(k, p) P ∧ HasLaw B' Bin(k', p') P ∧
      ∀ ω, B ω ≤ B' ω := by
  classical
  let P : Measure (Fin k' → ℝ) :=
    Measure.pi fun _ : Fin k' ↦ TauCeti.Probability.uniformMeasure 0 1
  let B : (Fin k' → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ (p : ℝ)).card
  let B' : (Fin k' → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k' ↦ z j ≤ (p' : ℝ)).card
  have hmeas_B : Measurable B := measurable_card_filter_castLE hkk' (p : ℝ)
  have hmeas_B' : Measurable B' := by
    simpa only [Fin.castLE_refl, id_eq] using measurable_card_filter_castLE (le_refl k') (p' : ℝ)
  refine ⟨Fin k' → ℝ, inferInstance, P, inferInstance, B, B', hmeas_B, hmeas_B',
    hasLaw_card_filter_castLE hkk' p, ?_, fun z ↦ ?_⟩
  · simpa only [Fin.castLE_refl, id_eq] using hasLaw_card_filter_castLE (le_refl k') p'
  · refine Finset.card_le_card_of_injOn (Fin.castLE hkk') ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hpp'
    · intro a _ b _ hab
      exact Fin.castLE_injective hkk' hab

/-- Explicit common-probability-space monotone coupling of `Bin(k, p)` and `Bin(k, p')` when
`1 ≤ k` and `p < p'` in `unitInterval`, satisfying `B ≤ B'` everywhere together with strictly
positive probability `P {ω | B ω < B' ω} > 0`. -/
theorem exists_strict_prob_binomial_coupling {k : ℕ} {p p' : I}
    (hk : 1 ≤ k) (hpp' : p < p') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B B' : Ω → ℕ),
      Measurable B ∧ Measurable B' ∧
      HasLaw B Bin(k, p) P ∧ HasLaw B' Bin(k, p') P ∧
      (∀ ω, B ω ≤ B' ω) ∧ 0 < P {ω | B ω < B' ω} := by
  classical
  let P : Measure (Fin k → ℝ) :=
    Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1
  let B : (Fin k → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k ↦ z j ≤ (p : ℝ)).card
  let B' : (Fin k → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k ↦ z j ≤ (p' : ℝ)).card
  have hmeas_B : Measurable B := by
    simpa only [Fin.castLE_refl, id_eq] using measurable_card_filter_castLE (le_refl k) (p : ℝ)
  have hmeas_B' : Measurable B' := by
    simpa only [Fin.castLE_refl, id_eq] using measurable_card_filter_castLE (le_refl k) (p' : ℝ)
  have hlaw_B : HasLaw B Bin(k, p) P := by
    simpa only [Fin.castLE_refl, id_eq] using hasLaw_card_filter_castLE (le_refl k) p
  have hlaw_B' : HasLaw B' Bin(k, p') P := by
    simpa only [Fin.castLE_refl, id_eq] using hasLaw_card_filter_castLE (le_refl k) p'
  refine ⟨Fin k → ℝ, inferInstance, P, inferInstance, B, B', hmeas_B, hmeas_B',
    hlaw_B, hlaw_B', fun z ↦ ?_, ?_⟩
  · exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hj ↦ hj.trans hpp'.le)
  · have hsub : (Set.univ.pi fun _ : Fin k ↦ Ioc (p : ℝ) (p' : ℝ)) ⊆ {z | B z < B' z} := by
      intro z hz
      have h0 : 0 < k := hk
      let j₀ : Fin k := ⟨0, h0⟩
      have hj₀ : z j₀ ∈ Ioc (p : ℝ) (p' : ℝ) := hz j₀ (mem_univ j₀)
      refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun _ _ hj ↦ hj.trans hpp'.le, ?_⟩
      intro hrev
      have hmem' : j₀ ∈ Finset.univ.filter (fun j : Fin k ↦ z j ≤ (p' : ℝ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.2⟩
      have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin k ↦ z j ≤ (p : ℝ)) := hrev hmem'
      exact not_le_of_gt hj₀.1 (Finset.mem_filter.mp hmem).2
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hinter : Ioc (p : ℝ) (p' : ℝ) ∩ Ioc 0 1 = Ioc (p : ℝ) (p' : ℝ) :=
      inter_eq_self_of_subset_left fun x hx ↦
        ⟨lt_of_le_of_lt p.property.1 hx.1, hx.2.trans p'.property.2⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpp')).ne'

/-- Explicit common-probability-space simultaneous mother–daughter coupling of `Bin(k, p)` and
`Bin(k', p)` for `k ≤ k'` and `p : unitInterval`: both the mother protein counts `B ≤ B'`
and the daughter protein counts `k - B ≤ k' - B'` hold pointwise everywhere, and the
complementary daughter counts have laws `Bin(k, 1 - p)` and `Bin(k', 1 - p)`. -/
theorem exists_simultaneous_mother_daughter_coupling {k k' : ℕ} (hkk' : k ≤ k') (p : I) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B B' : Ω → ℕ),
      Measurable B ∧ Measurable B' ∧
      HasLaw B Bin(k, p) P ∧ HasLaw B' Bin(k', p) P ∧
      HasLaw (fun ω ↦ k - B ω) Bin(k, unitInterval.symm p) P ∧
      HasLaw (fun ω ↦ k' - B' ω) Bin(k', unitInterval.symm p) P ∧
      (∀ ω, B ω ≤ B' ω) ∧ (∀ ω, k - B ω ≤ k' - B' ω) := by
  classical
  let P : Measure (Fin k' → ℝ) :=
    Measure.pi fun _ : Fin k' ↦ TauCeti.Probability.uniformMeasure 0 1
  let B : (Fin k' → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ (p : ℝ)).card
  let B' : (Fin k' → ℝ) → ℕ :=
    fun z ↦ (Finset.univ.filter fun j : Fin k' ↦ z j ≤ (p : ℝ)).card
  have hmeas_B : Measurable B := measurable_card_filter_castLE hkk' (p : ℝ)
  have hmeas_B' : Measurable B' := by
    simpa only [Fin.castLE_refl, id_eq] using measurable_card_filter_castLE (le_refl k') (p : ℝ)
  have hlaw_B : HasLaw B Bin(k, p) P := hasLaw_card_filter_castLE hkk' p
  have hlaw_B' : HasLaw B' Bin(k', p) P := by
    simpa only [Fin.castLE_refl, id_eq] using hasLaw_card_filter_castLE (le_refl k') p
  refine ⟨Fin k' → ℝ, inferInstance, P, inferInstance, B, B', hmeas_B, hmeas_B',
    hlaw_B, hlaw_B', hlaw_B.sub_binomial, hlaw_B'.sub_binomial, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine Finset.card_le_card_of_injOn (Fin.castLE hkk') ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact Fin.castLE_injective hkk' hab
  · have hcomp_k :
        k - B z = (Finset.univ.filter fun j : Fin k ↦ ¬ z (Fin.castLE hkk' j) ≤ (p : ℝ)).card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun j ↦ z (Fin.castLE hkk' j) ≤ (p : ℝ))
      rw [Finset.card_univ, Fintype.card_fin] at htot
      change k - (Finset.univ.filter fun j : Fin k ↦ z (Fin.castLE hkk' j) ≤ (p : ℝ)).card = _
      omega
    have hcomp_k' :
        k' - B' z = (Finset.univ.filter fun j : Fin k' ↦ ¬ z j ≤ (p : ℝ)).card := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k'))) (p := fun j ↦ z j ≤ (p : ℝ))
      rw [Finset.card_univ, Fintype.card_fin] at htot
      change k' - (Finset.univ.filter fun j : Fin k' ↦ z j ≤ (p : ℝ)).card = _
      omega
    rw [hcomp_k, hcomp_k']
    refine Finset.card_le_card_of_injOn (Fin.castLE hkk') ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact Fin.castLE_injective hkk' hab

end MeasureCoupling

end Papers.arxiv_2402_07111
