module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Uddalok Sarkar, Divesh Aggarwal,
   Sourav Chakraborty, Kuldeep S. Meel, Maciej Obremski, "Engineering an Efficient Approximate
   DNF-Counter", arXiv:2407.19946, https://arxiv.org/abs/2407.19946. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Multiset.Count
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Equivalence of the Three Poisson Multiset Sampling Processes

Formalization of Algorithms 1–3 (`algo:rp1`, `algo:rp2`, `algo:rp4`, `main.tex:183-211`) and
Claim 2 (`cl:poissonrp`, `main.tex:220-242`) from `arXiv:2407.19946` ("Engineering an Efficient
Approximate DNF-Counter"), together with reusable Poisson thinning and multiset-thinning lemmas.

All results are proved under standard Lean axioms using Mathlib's `PMF`,
`ProbabilityTheory.binomial`, `ProbabilityTheory.bernoulliMeasure`,
`ProbabilityTheory.poissonMeasure`, and `Cslib.Probability.PMF.uniformOfFinset`.

## Main definitions

* `Papers.arxiv_2407_19946.poissonPMF`: `PMF ℕ` associated to `ProbabilityTheory.poissonMeasure`.
* `Papers.arxiv_2407_19946.bernoulliPMF`: `PMF Bool` associated to `bernoulliMeasure`.
* `Papers.arxiv_2407_19946.binomialNatPMF`: `PMF ℕ` associated to `ProbabilityTheory.binomial`.
* `Papers.arxiv_2407_19946.sampleWithReplacement`: drawing `N` i.i.d. uniform samples with
  replacement from a finite set `S` into a `Multiset`.
* `Papers.arxiv_2407_19946.thinMultiset`: retaining each element of a `Multiset` independently
  with probability `q`.
* `Papers.arxiv_2407_19946.process1`, `Papers.arxiv_2407_19946.process2`,
  `Papers.arxiv_2407_19946.process3`: Algorithms 1, 2, and 3 (`main.tex:183-211`).

## Main results

* `Papers.arxiv_2407_19946.poisson_thin_eq`: binomial thinning of a Poisson random variable.
* `Papers.arxiv_2407_19946.poisson_split_eq_thin`: joint distribution identity equating
  independent Poisson splitting `(A + B, A)` with Poisson-then-binomial thinning.
* `Papers.arxiv_2407_19946.process1_eq_process3`,
  `Papers.arxiv_2407_19946.process2_eq_process1`,
  `Papers.arxiv_2407_19946.process_equiv`: Claim 2 (`cl:poissonrp`, `main.tex:220-242`).
-/

public section

namespace Papers.arxiv_2407_19946

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal Nat unitInterval

/-! ### Poisson, Bernoulli, and Binomial `PMF` primitives -/

/-- The Poisson probability mass function on `ℕ` with rate `r : ℝ≥0`, obtained from Mathlib's
`ProbabilityTheory.poissonMeasure`. -/
noncomputable def poissonPMF (r : ℝ≥0) : PMF ℕ :=
  (poissonMeasure r).toPMF

/-- Pointwise evaluation of `poissonPMF`. -/
@[simp]
theorem poissonPMF_apply (r : ℝ≥0) (k : ℕ) :
    poissonPMF r k = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / ((k ! : ℕ) : ℝ)) := by
  rw [poissonPMF, Measure.toPMF_apply, poissonMeasure_singleton]

/-- `poissonPMF 0` is the Dirac mass at `0`. -/
@[simp]
theorem poissonPMF_zero : poissonPMF 0 = PMF.pure 0 := by
  ext k
  rw [poissonPMF, Measure.toPMF_apply, TauCeti.Probability.poissonMeasure_zero,
    Measure.dirac_apply' _ (MeasurableSet.singleton k)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

/-- The Bernoulli `PMF Bool` returning `true` with probability `q : I` and `false` with
probability `1 - q`, built from Mathlib's `ProbabilityTheory.bernoulliMeasure`. -/
noncomputable def bernoulliPMF (q : I) : PMF Bool :=
  (bernoulliMeasure true false q).toPMF

/-- Pointwise evaluation of `bernoulliPMF` at `true`. -/
@[simp]
theorem bernoulliPMF_true (q : I) :
    bernoulliPMF q true = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliPMF, Measure.toPMF_apply, bernoulliMeasure_apply _ (MeasurableSet.singleton true)]
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, unitInterval.toNNReal]
  rw [ENNReal.ofReal_eq_coe_nnreal q.2.1]
  rfl

/-- Pointwise evaluation of `bernoulliPMF` at `false`. -/
@[simp]
theorem bernoulliPMF_false (q : I) :
    bernoulliPMF q false = ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [bernoulliPMF, Measure.toPMF_apply, bernoulliMeasure_apply _ (MeasurableSet.singleton false)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, unitInterval.toNNReal]
  rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr q.2.2)]
  rfl

/-- The `ℕ`-valued binomial distribution `Binomial(n, q)` built from Mathlib's
`ProbabilityTheory.binomial`. -/
noncomputable def binomialNatPMF (q : I) (n : ℕ) : PMF ℕ :=
  (ProbabilityTheory.binomial n q).toPMF

/-- Pointwise evaluation of `binomialNatPMF` for all `k : ℕ`. -/
theorem binomialNatPMF_apply (q : I) (n k : ℕ) :
    binomialNatPMF q n k =
      ENNReal.ofReal ((n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k)) := by
  rw [binomialNatPMF, Measure.toPMF_apply, binomial_singleton]

/-- `binomialNatPMF q n k = 0` whenever `n < k`. -/
theorem binomialNatPMF_apply_of_gt {q : I} {k n : ℕ} (h : n < k) :
    binomialNatPMF q n k = 0 := by
  rw [binomialNatPMF_apply, Nat.choose_eq_zero_of_lt h]
  simp

/-- `Binomial(0, q)` is the Dirac mass at `0`. -/
@[simp]
theorem binomialNatPMF_zero (q : I) :
    binomialNatPMF q 0 = PMF.pure 0 := by
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [binomialNatPMF_apply]
    simp
  · rw [binomialNatPMF_apply_of_gt (Nat.pos_of_ne_zero hk)]
    simp [hk]

/-- Recursive step for `Binomial(n + 1, q)` via one Bernoulli(`q`) trial. -/
theorem binomialNatPMF_succ (q : I) (n : ℕ) :
    binomialNatPMF q (n + 1) =
      (bernoulliPMF q).bind fun b ↦
        (binomialNatPMF q n).map fun k ↦ if b then k + 1 else k := by
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have h1q : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  ext k
  rw [PMF.bind_apply, tsum_bool, bernoulliPMF_false, bernoulliPMF_true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmap_id : ((binomialNatPMF q n).map fun j ↦ j) k = binomialNatPMF q n k := by
    rw [show (fun j : ℕ ↦ j) = id from rfl, PMF.map_id]
  rw [hmap_id]
  cases k with
  | zero =>
    have hmap0 : ((binomialNatPMF q n).map (· + 1)) 0 = 0 := by
      rw [PMF.map_apply]
      simp
    rw [hmap0, mul_zero, add_zero, binomialNatPMF_apply, binomialNatPMF_apply,
      ← ENNReal.ofReal_mul h1q]
    congr 1
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, pow_succ']
    ring
  | succ m =>
    have hmap_succ : ((binomialNatPMF q n).map (· + 1)) (m + 1) = binomialNatPMF q n m := by
      rw [PMF.map_apply, tsum_eq_single m]
      · simp
      · intro j hj
        simp [Ne.symm hj]
    rw [hmap_succ]
    rcases lt_trichotomy m n with hlt | heq | hgt
    · rw [binomialNatPMF_apply, binomialNatPMF_apply, binomialNatPMF_apply,
        ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul h1q,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have hsub1 : n + 1 - (m + 1) = n - m := by omega
      have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
      rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, pow_succ (q : ℝ) m, hsub2,
        pow_succ (1 - (q : ℝ)) (n - (m + 1))]
      ring
    · subst heq
      rw [binomialNatPMF_apply_of_gt (Nat.lt_succ_self m), mul_zero, zero_add,
        binomialNatPMF_apply, binomialNatPMF_apply, ← ENNReal.ofReal_mul hq0]
      congr 1
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        pow_succ']
    · rw [binomialNatPMF_apply_of_gt (Nat.succ_lt_succ hgt),
        binomialNatPMF_apply_of_gt hgt,
        binomialNatPMF_apply_of_gt (Nat.lt_succ_of_lt hgt),
        mul_zero, mul_zero, add_zero]

/-! ### Poisson thinning and splitting identities -/

private lemma tsum_shift_of_lt_eq_zero {f : ℕ → ℝ≥0∞} (k : ℕ) (h : ∀ t < k, f t = 0) :
    ∑' t : ℕ, f t = ∑' j : ℕ, f (k + j) := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun j ↦ k + j.1) ?_ ?_ ?_
  · intro j₁ j₂ heq
    exact Subtype.ext (Nat.add_left_cancel heq)
  · intro t ht
    have hkt : k ≤ t := by
      by_contra hlt
      exact ht (h t (Nat.lt_of_not_ge hlt))
    refine ⟨⟨t - k, ?_⟩, Nat.add_sub_of_le hkt⟩
    change f (k + (t - k)) ≠ 0
    rwa [Nat.add_sub_of_le hkt]
  · intro _; rfl

/-- Canonical element `1 / 2` in the unit interval `I`. -/
noncomputable def halfUnit : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion of `halfUnit` to `ℝ` is `1 / 2`. -/
@[simp]
theorem coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := by
  unfold halfUnit
  rfl

/-- Binomial thinning of a Poisson distribution (`main.tex:231-237`): if `N ~ Poisson(r)` and
`M | N ~ Binomial(N, q)`, then `M ~ Poisson(q * r)`. -/
theorem poisson_thin_eq (r : ℝ≥0) (q : I) :
    (poissonPMF r).bind (binomialNatPMF q) = poissonPMF (unitInterval.toNNReal q * r) := by
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have h1q : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  ext k
  rw [PMF.bind_apply]
  rw [tsum_shift_of_lt_eq_zero k (fun t ht ↦ by rw [binomialNatPMF_apply_of_gt ht, mul_zero])]
  have hterm : ∀ j : ℕ,
      poissonPMF r (k + j) * binomialNatPMF q (k + j) k =
        ENNReal.ofReal (((q : ℝ) * (r : ℝ)) ^ k / ((k ! : ℕ) : ℝ)) *
          ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / ((j ! : ℕ) : ℝ) *
            (1 - (q : ℝ)) ^ j) := by
    intro j
    rw [poissonPMF_apply, binomialNatPMF_apply,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hchoose : (((k + j).choose k : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) * ((j ! : ℕ) : ℝ) =
        (((k + j)! : ℕ) : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hfac_kj : (((k + j)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_k : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_j : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub : k + j - k = j := Nat.add_sub_cancel_left k j
    rw [hsub, pow_add, mul_pow]
    have hchoose_eq : (((k + j).choose k : ℕ) : ℝ) =
        (((k + j)! : ℕ) : ℝ) / (((k ! : ℕ) : ℝ) * ((j ! : ℕ) : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hfac_k hfac_j)]
      linarith
    rw [hchoose_eq]
    field_simp
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure r (1 - (q : ℝ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity), poissonPMF_apply]
  congr 1
  have hq_coe : ((unitInterval.toNNReal q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
  have hexp : (1 - (q : ℝ) - 1) * (r : ℝ) = -((unitInterval.toNNReal q * r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, hq_coe]
    ring
  rw [hexp, NNReal.coe_mul, hq_coe]
  ring

/-- Special case `q = 1 / 2` of `poisson_thin_eq` (`main.tex:231-237`). -/
theorem poisson_thin_half (r : ℝ≥0) :
    (poissonPMF r).bind (binomialNatPMF halfUnit) = poissonPMF (r / 2) := by
  rw [poisson_thin_eq]
  congr 1
  ext
  change (halfUnit : ℝ) * (r : ℝ) = (r : ℝ) / 2
  rw [coe_halfUnit]
  ring

/-- Joint Poisson-splitting identity: if `A ~ Poisson(q * r)` and `B ~ Poisson((1 - q) * r)` are
independent, then `(A + B, A)` has the same joint distribution as drawing `N ~ Poisson(r)` and
thinning `A | N ~ Binomial(N, q)`. -/
theorem poisson_split_eq_thin (r : ℝ≥0) (q : I) :
    ((poissonPMF (unitInterval.toNNReal q * r)).bind fun a ↦
      (poissonPMF (unitInterval.toNNReal (unitInterval.symm q) * r)).map fun b ↦ (a + b, a)) =
    ((poissonPMF r).bind fun n ↦
      (binomialNatPMF q n).map fun a ↦ (n, a)) := by
  have hq0 : (0 : ℝ) ≤ q := q.2.1
  have h1q : (0 : ℝ) ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have hq_coe : ((unitInterval.toNNReal q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
  have h1q_coe : ((unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0) : ℝ) = 1 - (q : ℝ) := rfl
  ext ⟨n, a⟩
  rw [PMF.bind_apply, PMF.bind_apply]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single n]
    · simp only [PMF.map_apply]
      by_cases han : a ≤ n
      · rw [tsum_eq_single (n - a)]
        · rw [tsum_eq_single a]
          · simp only [Nat.add_sub_of_le han, ↓reduceIte]
            rw [poissonPMF_apply, poissonPMF_apply, poissonPMF_apply, binomialNatPMF_apply,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hchoose : ((n.choose a : ℕ) : ℝ) * ((a ! : ℕ) : ℝ) * (((n - a)! : ℕ) : ℝ) =
                ((n ! : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
            have hfac_n : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfac_a : ((a ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfac_na : (((n - a)! : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hchoose_eq : ((n.choose a : ℕ) : ℝ) =
                ((n ! : ℕ) : ℝ) / (((a ! : ℕ) : ℝ) * (((n - a)! : ℕ) : ℝ)) := by
              rw [eq_div_iff (mul_ne_zero hfac_a hfac_na)]
              linarith
            have hpow : (r : ℝ) ^ n = (r : ℝ) ^ a * (r : ℝ) ^ (n - a) := by
              rw [← pow_add, Nat.add_sub_of_le han]
            have hexp : Real.exp (-((q : ℝ) * (r : ℝ))) *
                Real.exp (-((1 - (q : ℝ)) * (r : ℝ))) = Real.exp (-(r : ℝ)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hchoose_eq, NNReal.coe_mul, NNReal.coe_mul, hq_coe, h1q_coe, mul_pow, mul_pow, hpow]
            calc Real.exp (-((q : ℝ) * (r : ℝ))) * ((q : ℝ) ^ a * (r : ℝ) ^ a) / ((a ! : ℕ) : ℝ) *
                  (Real.exp (-((1 - (q : ℝ)) * (r : ℝ))) *
                    ((1 - (q : ℝ)) ^ (n - a) * (r : ℝ) ^ (n - a)) / (((n - a)! : ℕ) : ℝ))
                = (Real.exp (-((q : ℝ) * (r : ℝ))) * Real.exp (-((1 - (q : ℝ)) * (r : ℝ)))) *
                    ((q : ℝ) ^ a * (1 - (q : ℝ)) ^ (n - a) *
                      ((r : ℝ) ^ a * (r : ℝ) ^ (n - a))) /
                    (((a ! : ℕ) : ℝ) * (((n - a)! : ℕ) : ℝ)) := by ring
              _ = Real.exp (-(r : ℝ)) *
                    ((q : ℝ) ^ a * (1 - (q : ℝ)) ^ (n - a) *
                      ((r : ℝ) ^ a * (r : ℝ) ^ (n - a))) /
                    (((a ! : ℕ) : ℝ) * (((n - a)! : ℕ) : ℝ)) := by rw [hexp]
              _ = Real.exp (-(r : ℝ)) * ((r : ℝ) ^ a * (r : ℝ) ^ (n - a)) / ((n ! : ℕ) : ℝ) *
                    (((n ! : ℕ) : ℝ) / (((a ! : ℕ) : ℝ) * (((n - a)! : ℕ) : ℝ)) *
                      (q : ℝ) ^ a * (1 - (q : ℝ)) ^ (n - a)) := by
                  field_simp
          · intro x hx; simp [Ne.symm hx]
        · intro b hb
          have hne : (n, a) ≠ (a + b, a) := by
            intro h
            apply hb
            have h1 : n = a + b := congrArg Prod.fst h
            omega
          simp [hne]
      · have hgt : n < a := Nat.lt_of_not_ge han
        have hzero1 : (∑' b : ℕ,
            @ite ℝ≥0∞ ((n, a) = (a + b, a)) (Classical.propDecidable _)
              (poissonPMF (unitInterval.toNNReal (unitInterval.symm q) * r) b) 0) = 0 := by
          refine (tsum_congr fun b ↦ ?_).trans tsum_zero
          split_ifs with h
          · exfalso
            have h1 : n = a + b := congrArg Prod.fst h
            omega
          · rfl
        have hzero2 : (∑' x : ℕ,
            @ite ℝ≥0∞ ((n, a) = (n, x)) (Classical.propDecidable _)
              (binomialNatPMF q n x) 0) = 0 := by
          refine (tsum_congr fun x ↦ ?_).trans tsum_zero
          split_ifs with h
          · have hxa : a = x := congrArg Prod.snd h
            subst hxa
            exact binomialNatPMF_apply_of_gt hgt
          · rfl
        rw [hzero1, hzero2, mul_zero, mul_zero]
    · intro m hm
      have hzero : ((binomialNatPMF q m).map fun x ↦ (m, x)) (n, a) = 0 := by
        rw [PMF.map_apply]
        simp [Ne.symm hm]
      rw [hzero, mul_zero]
  · intro x hx
    have hzero : ((poissonPMF (unitInterval.toNNReal (unitInterval.symm q) * r)).map
        fun b ↦ (x + b, x)) (n, a) = 0 := by
      rw [PMF.map_apply]
      simp [Ne.symm hx]
    rw [hzero, mul_zero]

/-! ### Multiset sampling with replacement and independent thinning -/

/-- Multiset convolution of two distributions on `Multiset α`. -/
noncomputable def pmfAdd {α : Type*} (μ ν : PMF (Multiset α)) : PMF (Multiset α) :=
  μ.bind fun m₁ ↦ ν.map fun m₂ ↦ m₁ + m₂

/-- `PMF.pure 0` is a left identity for `pmfAdd`. -/
@[simp]
theorem pmfAdd_pure_zero_left {α : Type*} (μ : PMF (Multiset α)) :
    pmfAdd (PMF.pure 0) μ = μ := by
  simp only [pmfAdd, PMF.pure_bind, zero_add]
  exact PMF.map_id μ

/-- `PMF.pure 0` is a right identity for `pmfAdd`. -/
@[simp]
theorem pmfAdd_pure_zero_right {α : Type*} (μ : PMF (Multiset α)) :
    pmfAdd μ (PMF.pure 0) = μ := by
  simp only [pmfAdd, PMF.pure_map, add_zero]
  exact PMF.bind_pure μ

/-- `pmfAdd` is commutative. -/
theorem pmfAdd_comm {α : Type*} (μ ν : PMF (Multiset α)) :
    pmfAdd μ ν = pmfAdd ν μ := by
  unfold pmfAdd
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  congr 1
  funext m₂
  congr 1
  funext m₁
  simp [add_comm]

/-- `pmfAdd` is associative. -/
theorem pmfAdd_assoc {α : Type*} (μ ν ρ : PMF (Multiset α)) :
    pmfAdd (pmfAdd μ ν) ρ = pmfAdd μ (pmfAdd ν ρ) := by
  unfold pmfAdd
  simp only [PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, add_assoc]

/-- Draw `N` independent uniform samples with replacement from `S : Finset α`, returning the
resulting multiset (`main.tex:187, 195`). For `S = ∅`, returns the empty multiset. -/
noncomputable def sampleWithReplacement {α : Type*} (S : Finset α) : ℕ → PMF (Multiset α)
  | 0 => PMF.pure 0
  | n + 1 =>
    if hS : S.Nonempty then
      (Cslib.Probability.PMF.uniformOfFinset S hS).bind fun x ↦
        (sampleWithReplacement S n).map (x ::ₘ ·)
    else
      PMF.pure 0

/-- Exact multinomial mass of `sampleWithReplacement S k` at a multiset `m`. -/
theorem sampleWithReplacement_apply {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) (k : ℕ) (m : Multiset α) :
    sampleWithReplacement S k m =
      if m.card = k ∧ ∀ x ∈ m, x ∈ S then
        ENNReal.ofReal (((k ! : ℕ) : ℝ) / (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) *
          ((S.card : ℝ)⁻¹) ^ k)
      else 0 := by
  induction k generalizing m with
  | zero =>
    simp only [sampleWithReplacement, PMF.pure_apply, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one]
    by_cases hm : m = 0
    · subst hm
      simp only [Multiset.card_zero, Multiset.notMem_zero, IsEmpty.forall_iff, implies_true,
        and_self, ↓reduceIte, Multiset.count_zero, Nat.factorial_zero, Nat.cast_one,
        Finset.prod_const_one, div_one, ENNReal.ofReal_one]
    · have hcard : m.card ≠ 0 := fun hc ↦ hm (Multiset.card_eq_zero.mp hc)
      simp [hm, hcard]
  | succ k ih =>
    simp only [sampleWithReplacement, hS, ↓reduceDIte, PMF.bind_apply]
    by_cases hcond : m.card = k + 1 ∧ ∀ x ∈ m, x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨hcard, hmem⟩ := hcond
      have hterm : ∀ x : α,
          Cslib.Probability.PMF.uniformOfFinset S hS x *
              ((sampleWithReplacement S k).map (x ::ₘ ·)) m =
            if x ∈ S then
              ((S.card : ℝ≥0∞)⁻¹) *
                if x ∈ m then
                  ENNReal.ofReal (((k ! : ℕ) : ℝ) /
                    (∏ s ∈ S, ((((m.erase x).count s)! : ℕ) : ℝ)) *
                    ((S.card : ℝ)⁻¹) ^ k)
                else 0
            else 0 := by
        intro x
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte, Cslib.Probability.PMF.uniformOfFinset_apply]
          congr 1
          rw [PMF.map_apply]
          by_cases hxm : x ∈ m
          · simp only [hxm, ↓reduceIte]
            rw [tsum_eq_single (m.erase x)]
            · have hcard' : (m.erase x).card = k := by
                rw [Multiset.card_erase_of_mem hxm, hcard]; rfl
              have hmem' : ∀ y ∈ m.erase x, y ∈ S :=
                fun y hy ↦ hmem y (Multiset.mem_of_mem_erase hy)
              split_ifs with heq
              · rw [ih (m.erase x)]
                exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard', hmem'⟩ h
              · exact (heq (Multiset.cons_erase hxm).symm).elim
            · intro m' hm'
              split_ifs with heq
              · exact (hm' (by rw [heq, Multiset.erase_cons_head])).elim
              · rfl
          · simp only [hxm, ↓reduceIte]
            refine (tsum_congr fun m' ↦ ?_).trans tsum_zero
            split_ifs with heq
            · exact (hxm (heq ▸ Multiset.mem_cons_self x m')).elim
            · rfl
        · simp [hxS, Cslib.Probability.PMF.uniformOfFinset_apply]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := S) (fun x hx ↦ by simp [hx])]
      have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      have hinv : (S.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((S.card : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hScard_pos, ENNReal.ofReal_natCast]
      have hsum_term : ∀ x ∈ S,
          (if x ∈ S then
            (S.card : ℝ≥0∞)⁻¹ *
              if x ∈ m then
                ENNReal.ofReal (((k ! : ℕ) : ℝ) /
                  (∏ s ∈ S, ((((m.erase x).count s)! : ℕ) : ℝ)) *
                  ((S.card : ℝ)⁻¹) ^ k)
              else 0
          else 0) =
          ENNReal.ofReal ((m.count x : ℝ) * ((k ! : ℕ) : ℝ) /
            (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) * ((S.card : ℝ)⁻¹) ^ (k + 1)) := by
        intro x hxS
        simp only [hxS, ↓reduceIte, hinv]
        by_cases hxm : x ∈ m
        · simp only [hxm, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcx_pos : 0 < m.count x := Multiset.count_pos.mpr hxm
          have hprod : ∏ s ∈ S, (((m.count s)! : ℕ) : ℝ) =
              (m.count x : ℝ) * ∏ s ∈ S, ((((m.erase x).count s)! : ℕ) : ℝ) := by
            rw [← Finset.mul_prod_erase S _ hxS, ← Finset.mul_prod_erase S _ hxS]
            have hrest : ∏ s ∈ S.erase x, ((((m.erase x).count s)! : ℕ) : ℝ) =
                ∏ s ∈ S.erase x, (((m.count s)! : ℕ) : ℝ) := by
              refine Finset.prod_congr rfl fun s hs ↦ ?_
              rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hs)]
            rw [hrest, ← mul_assoc]
            congr 1
            rw [Multiset.count_erase_self]
            have hfac : (m.count x)! = m.count x * (m.count x - 1)! :=
              (Nat.mul_factorial_pred hcx_pos.ne').symm
            exact_mod_cast hfac
          have hprod_ne : ∏ s ∈ S, ((((m.erase x).count s)! : ℕ) : ℝ) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun s _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hcx_ne : (m.count x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcx_pos.ne'
          rw [hprod, pow_succ']
          field_simp
        · simp only [hxm, ↓reduceIte, mul_zero]
          have hcx0 : m.count x = 0 := Multiset.count_eq_zero.mpr hxm
          simp [hcx0]
      rw [Finset.sum_congr rfl hsum_term,
        ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by positivity)]
      congr 1
      have hcount_sum : ∑ x ∈ S, (m.count x : ℝ) = (k + 1 : ℝ) := by
        have hnat : ∑ x ∈ S, m.count x = m.card := by
          rw [← Multiset.toFinset_sum_count_eq m]
          refine (Finset.sum_subset (fun x hx ↦ hmem x (Multiset.mem_toFinset.mp hx)) ?_).symm
          intro x _ hxnot
          exact Multiset.count_eq_zero.mpr fun hm ↦ hxnot (Multiset.mem_toFinset.mpr hm)
        rw [← Nat.cast_sum, hnat, hcard]
        push_cast
        rfl
      calc ∑ x ∈ S, (m.count x : ℝ) * ((k ! : ℕ) : ℝ) /
              (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) * ((S.card : ℝ)⁻¹) ^ (k + 1)
          = (∑ x ∈ S, (m.count x : ℝ)) *
              (((k ! : ℕ) : ℝ) / (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) *
                ((S.card : ℝ)⁻¹) ^ (k + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (k + 1 : ℝ) * (((k ! : ℕ) : ℝ) / (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) *
              ((S.card : ℝ)⁻¹) ^ (k + 1)) := by rw [hcount_sum]
        _ = (((k + 1)! : ℕ) : ℝ) / (∏ s ∈ S, (((m.count s)! : ℕ) : ℝ)) *
              ((S.card : ℝ)⁻¹) ^ (k + 1) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      by_cases hxS : x ∈ S
      · simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hxS, ↓reduceIte, PMF.map_apply]
        have hzero : (∑' m' : Multiset α,
            @ite ℝ≥0∞ (m = x ::ₘ m') (Classical.propDecidable _)
              (sampleWithReplacement S k m') 0) = 0 := by
          refine (tsum_congr fun m' ↦ ?_).trans tsum_zero
          split_ifs with heq
          · rw [ih m']
            have hnot : ¬(m'.card = k ∧ ∀ y ∈ m', y ∈ S) := by
              intro ⟨hc', hm'⟩
              apply hcond
              refine ⟨by rw [heq, Multiset.card_cons, hc'], fun y hy ↦ ?_⟩
              rw [heq, Multiset.mem_cons] at hy
              rcases hy with rfl | hy'
              · exact hxS
              · exact hm' y hy'
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
          · rfl
        rw [hzero, mul_zero]
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hxS]

/-- The cardinality of `sampleWithReplacement S k` is deterministically `k` when `S.Nonempty`. -/
theorem sampleWithReplacement_map_card {α : Type*} {S : Finset α} (hS : S.Nonempty) (k : ℕ) :
    (sampleWithReplacement S k).map Multiset.card = PMF.pure k := by
  induction k with
  | zero =>
    rw [sampleWithReplacement, PMF.pure_map]
    rfl
  | succ k ih =>
    simp only [sampleWithReplacement, hS, ↓reduceDIte, PMF.map_bind]
    have hstep : ∀ x : α,
        ((sampleWithReplacement S k).map (x ::ₘ ·)).map Multiset.card = PMF.pure (k + 1) := by
      intro x
      rw [PMF.map_comp,
        show Multiset.card ∘ (x ::ₘ ·) = (· + 1) ∘ Multiset.card from
          funext fun m ↦ Multiset.card_cons x m,
        ← PMF.map_comp, ih, PMF.pure_map]
    simp_rw [hstep]
    exact PMF.bind_const _ _

private noncomputable def thinList {α : Type*} (q : I) :
    List α → PMF (Multiset α)
  | [] => PMF.pure 0
  | a :: l =>
    (bernoulliPMF q).bind fun b ↦
      (thinList q l).map fun m ↦ if b then a ::ₘ m else m

private lemma thinList_perm {α : Type*} (q : I) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : thinList q l₁ = thinList q l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [thinList, ih]
  | swap a b l =>
    simp only [thinList, PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    congr 1
    funext b₁
    congr 1
    funext b₂
    congr 1
    funext m
    cases b₁ <;> cases b₂ <;> simp [Multiset.cons_swap]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Independently retain each element of a multiset with probability `q : I` (removing it with
probability `1 - q`), corresponding to Step 3 of Algorithm 2 (`main.tex:196`) and Lines 8 and 12
of Algorithm 5 (`main.tex:356, 363`). -/
noncomputable def thinMultiset {α : Type*} (q : I) (m : Multiset α) :
    PMF (Multiset α) :=
  Quotient.liftOn m (thinList q) (fun _ _ h ↦ thinList_perm q h)

/-- Thinning the empty multiset returns the empty multiset deterministically. -/
@[simp]
theorem thinMultiset_zero {α : Type*} (q : I) :
    thinMultiset q (0 : Multiset α) = PMF.pure 0 := by
  unfold thinMultiset
  rfl

/-- Thinning a `cons` multiset flips one Bernoulli(`q`) coin for the head element. -/
@[simp]
theorem thinMultiset_cons {α : Type*} (q : I) (a : α) (m : Multiset α) :
    thinMultiset q (a ::ₘ m) =
      (bernoulliPMF q).bind fun b ↦
        (thinMultiset q m).map fun m' ↦ if b then a ::ₘ m' else m' :=
  Quotient.inductionOn m fun _ ↦ by unfold thinMultiset; rfl

/-- Thinning distributes over multiset addition as independent convolution. -/
theorem thinMultiset_add {α : Type*} (q : I) (m₁ m₂ : Multiset α) :
    thinMultiset q (m₁ + m₂) = pmfAdd (thinMultiset q m₁) (thinMultiset q m₂) := by
  induction m₁ using Multiset.induction_on with
  | empty =>
    rw [zero_add, thinMultiset_zero, pmfAdd_pure_zero_left]
  | cons a m₁ ih =>
    rw [Multiset.cons_add, thinMultiset_cons, thinMultiset_cons, ih]
    unfold pmfAdd
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.map_comp, Function.comp_def]
    congr 1
    funext b
    congr 1
    funext t₁
    congr 1
    funext t₂
    cases b <;> simp

/-- Thinning `k` copies of `a` yields `Binomial(k, q)` copies of `a`. -/
theorem thinMultiset_replicate {α : Type*} (q : I) (k : ℕ) (a : α) :
    thinMultiset q (Multiset.replicate k a) =
      (binomialNatPMF q k).map (Multiset.replicate · a) := by
  induction k with
  | zero =>
    rw [Multiset.replicate_zero, thinMultiset_zero, binomialNatPMF_zero, PMF.pure_map,
      Multiset.replicate_zero]
  | succ k ih =>
    rw [Multiset.replicate_succ, thinMultiset_cons, ih, binomialNatPMF_succ, PMF.map_bind]
    congr 1
    funext b
    simp only [PMF.map_comp, Function.comp_def]
    congr 1
    funext j
    cases b <;> simp [Multiset.replicate_succ]

/-- The cardinality of a thinned multiset follows `Binomial(m.card, q)`. -/
theorem thinMultiset_map_card {α : Type*} (q : I) (m : Multiset α) :
    (thinMultiset q m).map Multiset.card = binomialNatPMF q m.card := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [thinMultiset_zero, PMF.pure_map, Multiset.card_zero, binomialNatPMF_zero]
  | cons a m ih =>
    rw [thinMultiset_cons, Multiset.card_cons, binomialNatPMF_succ, PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_comp, ← ih, PMF.map_comp]
    congr 1
    funext m'
    cases b <;> simp

/-- Filtering a multiset commutes with independent thinning. -/
theorem thinMultiset_map_filter {α : Type*} (q : I) (P : α → Prop)
    [DecidablePred P] (m : Multiset α) :
    (thinMultiset q m).map (Multiset.filter P) = thinMultiset q (m.filter P) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [thinMultiset_zero, PMF.pure_map, Multiset.filter_zero, thinMultiset_zero]
  | cons a m ih =>
    rw [thinMultiset_cons, PMF.map_bind]
    by_cases ha : P a
    · rw [Multiset.filter_cons_of_pos m ha, thinMultiset_cons]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih, PMF.map_comp]
      congr 1
      funext m'
      cases b <;> simp [Multiset.filter_cons_of_pos m' ha]
    · rw [Multiset.filter_cons_of_neg m ha]
      have hconst : ∀ b : Bool,
          ((thinMultiset q m).map fun m' ↦ if b then a ::ₘ m' else m').map (Multiset.filter P) =
            thinMultiset q (m.filter P) := by
        intro b
        rw [PMF.map_comp, ← ih]
        congr 1
        funext m'
        cases b <;> simp [Multiset.filter_cons_of_neg m' ha]
      simp_rw [hconst]
      rw [PMF.bind_const]

/-! ### Algorithms 1, 2, and 3 (`main.tex:183-211`) and Claim 2 (`main.tex:220-242`) -/

/-- Algorithm 1 (`algo:rp1`, `Process1`, `main.tex:183-189`): draw `N ~ Poisson(|S| * p / 2)`
and sample `N` elements from `S` uniformly at random with replacement. -/
noncomputable def process1 {α : Type*} (S : Finset α) (p : ℝ≥0) : PMF (Multiset α) :=
  (poissonPMF ((S.card : ℝ≥0) * p / 2)).bind (sampleWithReplacement S)

/-- Algorithm 2 (`algo:rp2`, `Process2`, `main.tex:191-198`): draw `N ~ Poisson(|S| * p)`,
sample `N` elements from `S` with replacement, and keep each independently with probability
`1 / 2`. -/
noncomputable def process2 {α : Type*} (S : Finset α) (p : ℝ≥0) : PMF (Multiset α) :=
  ((poissonPMF ((S.card : ℝ≥0) * p)).bind (sampleWithReplacement S)).bind
    (thinMultiset halfUnit)

private instance instStdCommPmfAdd {α : Type*} : Std.Commutative (pmfAdd (α := α)) where
  comm := pmfAdd_comm

private instance instStdAssocPmfAdd {α : Type*} : Std.Associative (pmfAdd (α := α)) where
  assoc := pmfAdd_assoc

/-- Algorithm 3 (`algo:rp4`, `Process3`, `main.tex:200-211`): for each `s ∈ S`, independently draw
`N_s ~ Poisson(p / 2)` and insert `N_s` copies of `s` into the multiset `T`. -/
noncomputable def process3 {α : Type*} (S : Finset α) (p : ℝ≥0) : PMF (Multiset α) :=
  S.fold pmfAdd (PMF.pure 0) (fun s ↦ (poissonPMF (p / 2)).map (Multiset.replicate · s))

/-- Exact pointwise formula for `process3 S p`: independent `Poisson(p / 2)` multiplicities on
`S`, and zero outside multisets supported on `S`. -/
theorem process3_apply {α : Type*} [DecidableEq α] (S : Finset α) (p : ℝ≥0) (m : Multiset α) :
    process3 S p m =
      if ∀ x ∈ m, x ∈ S then ∏ s ∈ S, poissonPMF (p / 2) (m.count s) else 0 := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    simp only [process3, Finset.fold_empty, PMF.pure_apply, Finset.notMem_empty, imp_false,
      Finset.prod_empty]
    by_cases hm : m = 0
    · subst hm; simp
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
      have hex : ¬∀ y ∈ m, False := fun h ↦ h x hx
      simp [hm, hex]
  | insert a S ha ih =>
    rw [process3, Finset.fold_insert ha]
    change pmfAdd ((poissonPMF (p / 2)).map (Multiset.replicate · a)) (process3 S p) m = _
    unfold pmfAdd
    rw [PMF.bind_apply]
    have hsplit : ∀ m₁ : Multiset α,
        ((poissonPMF (p / 2)).map (Multiset.replicate · a)) m₁ *
          ((process3 S p).map (fun m₂ ↦ m₁ + m₂)) m =
        if m₁ = Multiset.replicate (m.count a) a then
          poissonPMF (p / 2) (m.count a) * process3 S p (m - Multiset.replicate (m.count a) a)
        else 0 := by
      intro m₁
      by_cases hm₁ : m₁ = Multiset.replicate (m.count a) a
      · simp only [hm₁, ↓reduceIte]
        have h1 : ((poissonPMF (p / 2)).map (Multiset.replicate · a))
            (Multiset.replicate (m.count a) a) = poissonPMF (p / 2) (m.count a) := by
          rw [PMF.map_apply, tsum_eq_single (m.count a)]
          · simp
          · intro k hk
            have hne : Multiset.replicate (m.count a) a ≠ Multiset.replicate k a := by
              intro h
              apply hk
              have hc := congrArg Multiset.card h
              simpa using hc.symm
            simp [hne]
        have h2 : ((process3 S p).map (fun m₂ ↦ Multiset.replicate (m.count a) a + m₂)) m =
            process3 S p (m - Multiset.replicate (m.count a) a) := by
          rw [PMF.map_apply, tsum_eq_single (m - Multiset.replicate (m.count a) a)]
          · have hle : Multiset.replicate (m.count a) a ≤ m :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            have heq : m = Multiset.replicate (m.count a) a +
                (m - Multiset.replicate (m.count a) a) := (add_tsub_cancel_of_le hle).symm
            split_ifs
            rfl
          · intro m₂ hm₂
            split_ifs with h
            · exfalso
              apply hm₂
              have hsub : m - Multiset.replicate (m.count a) a = m₂ := by
                nth_rw 1 [h]
                exact add_tsub_cancel_left _ _
              exact hsub.symm
            · rfl
        rw [h1, h2]
      · simp only [hm₁, ↓reduceIte]
        by_cases hrep : ∃ k : ℕ, m₁ = Multiset.replicate k a
        · obtain ⟨k, rfl⟩ := hrep
          have hk_ne : k ≠ m.count a := fun hk ↦ hm₁ (by rw [hk])
          have h2 : ((process3 S p).map (fun m₂ ↦ Multiset.replicate k a + m₂)) m = 0 := by
            rw [PMF.map_apply]
            refine (tsum_congr fun m₂ ↦ ?_).trans tsum_zero
            by_cases heq : m = Multiset.replicate k a + m₂
            · simp only [heq, ↓reduceIte, ih m₂]
              have ha_mem : a ∈ m₂ := by
                have hc := congrArg (Multiset.count a) heq
                simp only [Multiset.count_add, Multiset.count_replicate_self] at hc
                have hpos : 0 < m₂.count a := by omega
                exact Multiset.count_pos.mp hpos
              have hnot : ¬∀ x ∈ m₂, x ∈ S := fun h ↦ ha (h a ha_mem)
              simp [hnot]
            · simp [heq]
          rw [h2, mul_zero]
        · have h1 : ((poissonPMF (p / 2)).map (Multiset.replicate · a)) m₁ = 0 := by
            rw [PMF.map_apply]
            refine (tsum_congr fun k ↦ ?_).trans tsum_zero
            have hne : m₁ ≠ Multiset.replicate k a := fun h ↦ hrep ⟨k, h⟩
            simp [hne]
          rw [h1, zero_mul]
    simp_rw [hsplit]
    rw [tsum_ite_eq, ih]
    set m' := m - Multiset.replicate (m.count a) a with hm'_def
    have hiff : (∀ x ∈ m', x ∈ S) ↔ (∀ x ∈ m, x ∈ insert a S) := by
      constructor
      · intro h x hx
        by_cases hxa : x = a
        · subst hxa; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (h x ?_)
          rw [hm'_def, ← Multiset.count_pos, Multiset.count_sub, Multiset.count_replicate]
          simp only [Ne.symm hxa, ↓reduceIte, Nat.sub_zero]
          exact Multiset.count_pos.mpr hx
      · intro h x hx
        have hxm : x ∈ m := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
        have hxa : x ≠ a := by
          intro hxa
          subst hxa
          have hpos : 0 < m'.count x := Multiset.count_pos.mpr hx
          rw [hm'_def, Multiset.count_sub, Multiset.count_replicate_self, Nat.sub_self] at hpos
          omega
        rcases Finset.mem_insert.mp (h x hxm) with rfl | hxS
        · exact (hxa rfl).elim
        · exact hxS
    by_cases hcond : ∀ x ∈ m, x ∈ insert a S
    · have hcond' : ∀ x ∈ m', x ∈ S := hiff.mpr hcond
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsa : a ≠ s := fun h ↦ ha (h ▸ hs)
      rw [hm'_def, Multiset.count_sub, Multiset.count_replicate]
      simp [hsa]
    · have hnot' : ¬∀ x ∈ m', x ∈ S := fun h ↦ hcond (hiff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), mul_zero]

/-- Thinning `process3 S (2 * p)` independently with probability `1 / 2` yields `process3 S p`. -/
theorem process3_bind_thinHalf {α : Type*} (S : Finset α) (p : ℝ≥0) :
    (process3 S (2 * p)).bind (thinMultiset halfUnit) = process3 S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [process3, Finset.fold_empty, PMF.pure_bind, thinMultiset_zero, process3, Finset.fold_empty]
  | insert a S ha ih =>
    rw [process3, Finset.fold_insert ha, process3, Finset.fold_insert ha]
    change (pmfAdd ((poissonPMF (2 * p / 2)).map (Multiset.replicate · a))
        (process3 S (2 * p))).bind (thinMultiset halfUnit) =
      pmfAdd ((poissonPMF (p / 2)).map (Multiset.replicate · a)) (process3 S p)
    have h2p : 2 * p / 2 = p := by
      ext
      push_cast
      ring
    rw [h2p]
    unfold pmfAdd
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def]
    have hstep : ∀ k : ℕ,
        ((process3 S (2 * p)).bind fun m₂ ↦
          thinMultiset halfUnit (Multiset.replicate k a + m₂)) =
        (thinMultiset halfUnit (Multiset.replicate k a)).bind fun t₁ ↦
          (process3 S p).map fun t₂ ↦ t₁ + t₂ := by
      intro k
      simp_rw [thinMultiset_add, pmfAdd, ← PMF.bind_pure_comp]
      rw [PMF.bind_comm]
      congr 1
      funext t₁
      rw [← ih, PMF.bind_bind]
    simp_rw [hstep, thinMultiset_replicate]
    simp only [PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_bind, poisson_thin_half]

/-- Claim 2, part 1 (`cl:poissonrp`, `main.tex:220-242`): `Process1` and `Process3` induce the
exact same distribution on multisets over `S`. -/
theorem process1_eq_process3 {α : Type*} (S : Finset α) (p : ℝ≥0) :
    process1 S p = process3 S p := by
  classical
  by_cases hS : S.Nonempty
  · ext m
    rw [process1, PMF.bind_apply, process3_apply]
    split_ifs with hmem
    · rw [tsum_eq_single m.card]
      · rw [sampleWithReplacement_apply hS m.card m, poissonPMF_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hmem⟩ h, ← ENNReal.ofReal_mul (by positivity)]
        have hprod_pos : ∀ s ∈ S,
            0 ≤ Real.exp (-((p / 2 : ℝ≥0) : ℝ)) * ((p / 2 : ℝ≥0) : ℝ) ^ m.count s /
              (((m.count s)! : ℕ) : ℝ) := fun s _ ↦ by positivity
        have hrhs : ∏ s ∈ S, poissonPMF (p / 2) (m.count s) =
            ENNReal.ofReal (∏ s ∈ S,
              Real.exp (-((p / 2 : ℝ≥0) : ℝ)) * ((p / 2 : ℝ≥0) : ℝ) ^ m.count s /
                (((m.count s)! : ℕ) : ℝ)) := by
          simp_rw [poissonPMF_apply]
          rw [ENNReal.ofReal_prod_of_nonneg hprod_pos]
        rw [hrhs]
        congr 1
        have hcount_sum : ∑ s ∈ S, m.count s = m.card := by
          rw [← Multiset.toFinset_sum_count_eq m]
          refine (Finset.sum_subset (fun x hx ↦ hmem x (Multiset.mem_toFinset.mp hx)) ?_).symm
          intro x _ hxnot
          exact Multiset.count_eq_zero.mpr fun hm ↦ hxnot (Multiset.mem_toFinset.mpr hm)
        have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
        have hfac_ne : ((m.card ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hprod_exp : ∏ s ∈ S, Real.exp (-((p / 2 : ℝ≥0) : ℝ)) =
            Real.exp (-(((S.card : ℝ≥0) * p / 2 : ℝ≥0) : ℝ)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        have hprod_pow : ∏ s ∈ S, ((p / 2 : ℝ≥0) : ℝ) ^ m.count s =
            ((p / 2 : ℝ≥0) : ℝ) ^ m.card := by
          rw [Finset.prod_pow_eq_pow_sum, hcount_sum]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hprod_exp, hprod_pow]
        have hrate : (((S.card : ℝ≥0) * p / 2 : ℝ≥0) : ℝ) =
            (S.card : ℝ) * ((p / 2 : ℝ≥0) : ℝ) := by
          push_cast
          ring
        rw [hrate, mul_pow, inv_pow]
        field_simp
      · intro k hk
        rw [sampleWithReplacement_apply hS k m]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hk, mul_zero]
    · refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      rw [sampleWithReplacement_apply hS k m]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hmem, mul_zero]
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    rw [process1, process3, Finset.fold_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
      zero_div, poissonPMF_zero, PMF.pure_bind, sampleWithReplacement]

/-- Claim 2, part 2 (`cl:poissonrp`, `main.tex:220-242`): `Process2` and `Process1` induce the
exact same distribution on multisets over `S`. -/
theorem process2_eq_process1 {α : Type*} (S : Finset α) (p : ℝ≥0) :
    process2 S p = process1 S p := by
  have h1 : (poissonPMF ((S.card : ℝ≥0) * p)).bind (sampleWithReplacement S) =
      process1 S (2 * p) := by
    rw [process1]
    congr 2
    ext
    push_cast
    ring
  rw [process2, h1, process1_eq_process3, process3_bind_thinHalf, ← process1_eq_process3]

/-- Claim 2 (`cl:poissonrp`, `main.tex:220-242`): for any finite set `S` and rate `p : ℝ≥0`,
the three random processes `Process1`, `Process2`, and `Process3` have identical output multiset
distributions. -/
theorem process_equiv {α : Type*} (S : Finset α) (p : ℝ≥0) :
    process1 S p = process2 S p ∧ process2 S p = process3 S p :=
  ⟨(process2_eq_process1 S p).symm, (process2_eq_process1 S p).trans (process1_eq_process3 S p)⟩

/-- Cardinality law of `Process1`: `|T| ~ Poisson(|S| * p / 2)` (`main.tex:229`). -/
theorem process1_map_card {α : Type*} (S : Finset α) (p : ℝ≥0) :
    (process1 S p).map Multiset.card = poissonPMF ((S.card : ℝ≥0) * p / 2) := by
  by_cases hS : S.Nonempty
  · rw [process1, PMF.map_bind]
    simp_rw [sampleWithReplacement_map_card hS]
    exact PMF.bind_pure _
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    rw [process1, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div, poissonPMF_zero,
      PMF.pure_bind, sampleWithReplacement, PMF.pure_map, Multiset.card_zero]

/-- Cardinality law of `Process2`: `|T| ~ Poisson(|S| * p / 2)` (`main.tex:231-238`). -/
theorem process2_map_card {α : Type*} (S : Finset α) (p : ℝ≥0) :
    (process2 S p).map Multiset.card = poissonPMF ((S.card : ℝ≥0) * p / 2) := by
  rw [process2_eq_process1, process1_map_card]

/-- Cardinality law of `Process3`: `|T| ~ Poisson(|S| * p / 2)`. -/
theorem process3_map_card {α : Type*} (S : Finset α) (p : ℝ≥0) :
    (process3 S p).map Multiset.card = poissonPMF ((S.card : ℝ≥0) * p / 2) := by
  rw [← process1_eq_process3, process1_map_card]

end Papers.arxiv_2407_19946
