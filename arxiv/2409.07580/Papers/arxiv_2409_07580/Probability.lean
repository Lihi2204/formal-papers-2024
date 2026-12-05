module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.IID.Distinct
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Basic

/-!
# Probability, Hypergeometric Concentration, and Krawtchouk Parity-Bias Bounds

This module formalizes Section 2.1–2.2 and Appendix B of Ghentiyala and Guruswami,
*New constructions of pseudorandom codes* (`arXiv:2409.07580`).

## Main definitions

* `Papers.arxiv_2409_07580.hammingWeight`, `hammingDist`, `hammingSphere`: binary Hamming
  geometry.
* `Papers.arxiv_2409_07580.IsDeltaBiased`: `δ`-biased strings (`prelims.tex:9-11`).
* `Papers.arxiv_2409_07580.boolParity`, `bernoulliPMF`, `bernoulliPi`: parity and independent
  Bernoulli product laws.
* `Papers.arxiv_2409_07580.hypergeometricPMF`, `hypergeometricParityBias`: `PMF` form and
  signed parity bias `E[(-1)^X]` for `TauCeti.Probability.hypergeometricMeasure`.

## Main results

* `xoring_bias` (`lem: xoring_bias`, `prelims.tex:13-17`): piling-up lemma.
* `chernoff_upper`, `chernoff_lower` (`lem: chernoff`, `prelims.tex:19-26`): multiplicative
  Chernoff bounds.
* `hypergeometric_hoeffding_upper` (`lem: hypergeometric_chernoff`, `prelims.tex:29-33`):
  Hoeffding's hypergeometric tail bound proved via factorial-moment domination.
* `counterexample_xor_bias_no_replacement` & `counterexample_cor_xor_bias_no_replacement`:
  compiling counterexamples to literal `lem: xor_bias_no_replacement` (`n = 6, m = 2, t = 2`) and
  `cor: xor_bias_no_replacement` (`n = 100, m = 50, t = 2`), with sharp Krawtchouk repairs
  `hypergeometric_parity_bias_abs_le` and `hypergeometric_parity_bias_ge_alternating`.
* `birthday_bound` (`lem: birthday_bound`, `prelims.tex:47-51`) and `rejection_sample_sd`
  (`fact: rejection_sample_SD`, `prelims.tex:58-61`).
-/

public section

namespace Papers.arxiv_2409_07580

open MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Polynomial Cslib.Probability.PMF

/-! ### Binary strings, Hamming spheres, and `δ`-biasedness -/

/-- Hamming weight of a binary vector `x : Fin n → Bool`. -/
@[expose]
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

/-- Hamming distance between two binary vectors `x, y : Fin n → Bool`. -/
@[expose]
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- The Hamming sphere `S_{t, n} = {x ∈ {0, 1}^n : |x| = t}`. -/
@[expose]
def hammingSphere (t n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x = t

/-- `hammingWeight x` equals the number of `true` coordinates of `x`. -/
theorem hammingWeight_eq_card_filter {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (Finset.univ.filter fun i => x i = true).card := by
  simp [hammingWeight]

/-- `hammingWeight x` is at most the string length `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

/-- Cast of `hammingWeight x` to `ℝ` as a sum of `0`/`1` indicators. -/
theorem hammingWeight_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (hammingWeight x : ℝ) = ∑ i : Fin n, if x i then (1 : ℝ) else 0 := by
  simp [hammingWeight]

/-- `hammingWeight` of the bitwise XOR equals `hammingDist`. -/
theorem hammingWeight_xor_eq_hammingDist {n : ℕ} (x y : Fin n → Bool) :
    hammingWeight (fun i => xor (x i) (y i)) = hammingDist x y := by
  simp only [hammingWeight, hammingDist]
  refine congrArg Finset.card ?_
  ext i
  cases x i <;> cases y i <;> simp

/-- Membership characterization for `hammingSphere t n`. -/
@[simp] theorem mem_hammingSphere {t n : ℕ} {x : Fin n → Bool} :
    x ∈ hammingSphere t n ↔ hammingWeight x = t := by
  simp [hammingSphere]

/-- Cardinality of the Hamming sphere `S_{t, n}` equals `n.choose t`. -/
theorem card_hammingSphere (t n : ℕ) : (hammingSphere t n).card = n.choose t := by
  classical
  have hbij : (hammingSphere t n).card =
      (Finset.powersetCard t (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      rw [hammingSphere, Finset.mem_filter] at hx
      exact ⟨Finset.subset_univ _, hx.2⟩
    · intro x _ y _ hxy
      funext i
      have hi : i ∈ (Finset.univ.filter fun j => x j = true) ↔
          i ∈ (Finset.univ.filter fun j => y j = true) := by rw [hxy]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [hammingSphere, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ s) = true) = s := by
          ext i
          simp
        rw [hammingWeight, hfilt]
        exact hs.2
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The Hamming sphere `S_{t, n}` is nonempty whenever `t ≤ n`. -/
theorem hammingSphere_nonempty {t n : ℕ} (ht : t ≤ n) : (hammingSphere t n).Nonempty := by
  rw [← Finset.card_pos, card_hammingSphere]
  exact Nat.choose_pos ht

/-- A string `a : Fin n → Bool` is `δ`-biased (`prelims.tex:9-11`) if
`|#{i | a i = 0} - #{i | a i = 1}| ≤ δ * n`. -/
@[expose]
def IsDeltaBiased {n : ℕ} (δ : ℝ) (a : Fin n → Bool) : Prop :=
  |((Finset.univ.filter fun i => a i = false).card : ℝ) -
    ((Finset.univ.filter fun i => a i = true).card : ℝ)| ≤ δ * n

/-- Characterization of `δ`-biasedness in terms of Hamming weight. -/
theorem isDeltaBiased_iff_hammingWeight {n : ℕ} {δ : ℝ} {a : Fin n → Bool} :
    IsDeltaBiased δ a ↔ |(n : ℝ) - 2 * (hammingWeight a : ℝ)| ≤ δ * n := by
  have hsum : (Finset.univ.filter fun i => a i = false).card +
      (Finset.univ.filter fun i => a i = true).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun i => a i = false)
        (Finset.univ.filter fun i => a i = true) := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1
      simp [h0] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    convert Finset.card_fin n
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases a i <;> simp
  have hreal : ((Finset.univ.filter fun i => a i = false).card : ℝ) =
      (n : ℝ) - (hammingWeight a : ℝ) := by
    have hcast : ((Finset.univ.filter fun i => a i = false).card : ℝ) +
        (hammingWeight a : ℝ) = n := by exact_mod_cast hsum
    linarith
  have hsub : ((Finset.univ.filter fun i => a i = false).card : ℝ) -
      ((Finset.univ.filter fun i => a i = true).card : ℝ) =
      (n : ℝ) - 2 * (hammingWeight a : ℝ) := by
    rw [hreal, hammingWeight]
    ring
  rw [IsDeltaBiased, hsub]

/-- A uniformly random `n`-bit string fails to be `δ`-biased with probability at most
`2 * exp (-δ² * n / 2)`. -/
theorem uniform_not_isDeltaBiased_le {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      {a | ¬ IsDeltaBiased δ a}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * n / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : {a : Fin 0 → Bool | ¬ IsDeltaBiased δ a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [isDeltaBiased_iff_hammingWeight]
      simp [hammingWeight]
    rw [hemp]
    simp
  have hpi : Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool) =
      Cslib.Probability.PMF.pi (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype Bool) :=
    Cslib.Probability.PMF.pi_uniformOfFintype.symm
  rw [hpi]
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i a, a ∈ (Cslib.Probability.PMF.uniformOfFintype Bool).support →
      score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases a <;> simp [score]
  have hmean : ∑ i : Fin n,
      ∑ a : Bool, ((Cslib.Probability.PMF.uniformOfFintype Bool) a).toReal * score i a =
      (n : ℝ) / 2 := by
    have h1 : ∀ i : Fin n,
        ∑ a : Bool, ((Cslib.Probability.PMF.uniformOfFintype Bool) a).toReal * score i a =
          1 / 2 := by
      intro i
      simp [score, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hsum_eq : ∀ a : Fin n → Bool, ∑ i : Fin n, score i (a i) = (hammingWeight a : ℝ) := by
    intro a
    simp [score, hammingWeight]
  have hsub : {a : Fin n → Bool | ¬ IsDeltaBiased δ a} ⊆
      {a | (δ * n / 2) ≤ |(∑ i : Fin n, score i (a i)) -
        ∑ i : Fin n, ∑ b : Bool,
          ((Cslib.Probability.PMF.uniformOfFintype Bool) b).toReal * score i b|} := by
    intro a ha
    rw [Set.mem_ofPred_eq, isDeltaBiased_iff_hammingWeight, not_le] at ha
    rw [Set.mem_ofPred_eq, hsum_eq, hmean]
    have h2 : |(n : ℝ) - 2 * (hammingWeight a : ℝ)| =
        2 * |(hammingWeight a : ℝ) - (n : ℝ) / 2| := by
      have : (n : ℝ) - 2 * (hammingWeight a : ℝ) =
          -2 * ((hammingWeight a : ℝ) - (n : ℝ) / 2) := by ring
      rw [this, abs_mul]
      norm_num
    linarith
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
    (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype Bool)
    score (bound := 1) (ε := δ * n / 2) (by norm_num) hscore (by positivity)
  have htop : (Cslib.Probability.PMF.pi (fun _ : Fin n =>
      Cslib.Probability.PMF.uniformOfFintype Bool)).toOuterMeasure
        {a | δ * n / 2 ≤ |(∑ i : Fin n, score i (a i)) -
          ∑ i : Fin n, ∑ b : Bool,
            ((Cslib.Probability.PMF.uniformOfFintype Bool) b).toReal * score i b|} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc _ ≤ (Cslib.Probability.PMF.pi (fun _ : Fin n =>
              Cslib.Probability.PMF.uniformOfFintype Bool)).toOuterMeasure Set.univ :=
            OuterMeasure.mono _ (Set.subset_univ _)
      _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
  have hmono : ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
      Cslib.Probability.PMF.uniformOfFintype Bool)).toOuterMeasure
      {a | ¬ IsDeltaBiased δ a}).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin n =>
      Cslib.Probability.PMF.uniformOfFintype Bool)).toOuterMeasure
        {a | δ * n / 2 ≤ |(∑ i : Fin n, score i (a i)) -
          ∑ i : Fin n, ∑ b : Bool,
            ((Cslib.Probability.PMF.uniformOfFintype Bool) b).toReal * score i b|}).toReal :=
    ENNReal.toReal_mono htop ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub)
  refine hmono.trans (hhoeff.trans ?_)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_eq
  congr 1
  rw [Fintype.card_fin]
  congr 1
  field_simp

/-! ### Bernoulli PMFs and piling-up lemma (`lem: xoring_bias`) -/

/-- Bernoulli distribution `Ber(p)` on `Bool` returning `true` with probability `p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then (p : ℝ≥0∞) else (1 - p : ℝ≥0∞), by
    convert hasSum_fintype (fun b : Bool => if b then (p : ℝ≥0∞) else (1 - p : ℝ≥0∞))
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact (add_tsub_cancel_of_le (by exact_mod_cast hp)).symm⟩

/-- Value of `bernoulliPMF p hp` at `true`. -/
@[simp] theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by
  change (if true then (p : ℝ≥0∞) else (1 - p : ℝ≥0∞)) = (p : ℝ≥0∞)
  simp

/-- Value of `bernoulliPMF p hp` at `false`. -/
@[simp] theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = (1 - (p : ℝ≥0∞)) := by
  change (if false then (p : ℝ≥0∞) else (1 - p : ℝ≥0∞)) = 1 - (p : ℝ≥0∞)
  simp

/-- Real value of `bernoulliPMF p hp` at `true`. -/
theorem bernoulliPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp

/-- Real value of `bernoulliPMF p hp` at `false`. -/
theorem bernoulliPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  rw [bernoulliPMF_false, ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.coe_toReal]

/-- Parity (XOR) of a binary vector `x : Fin n → Bool` (`false` iff Hamming weight is even). -/
@[expose]
def boolParity {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (Odd (hammingWeight x))

theorem boolParity_eq_decide {n : ℕ} (x : Fin n → Bool) :
    boolParity x = decide (Odd (hammingWeight x)) :=
  rfl

/-- Parity of `Fin.cons b y` is `xor b (boolParity y)`. -/
theorem boolParity_cons {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    boolParity (Fin.cons b y) = xor b (boolParity y) := by
  have hw : hammingWeight (Fin.cons b y) = (if b then 1 else 0) + hammingWeight y := by
    let v : Fin (n + 1) → Bool := Fin.cons b y
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => v i = true).card =
        ∑ i : Fin (n + 1), if v i = true then 1 else 0 := Finset.card_filter _ _
    have hcard_y : (Finset.univ.filter fun i : Fin n => y i = true).card =
        ∑ i : Fin n, if y i = true then 1 else 0 := Finset.card_filter _ _
    change (Finset.univ.filter fun i : Fin (n + 1) => v i = true).card = _
    rw [hammingWeight, hcard, hcard_y, Fin.sum_univ_succ]
    simp [v]
  simp only [boolParity, hw]
  cases b
  · simp
  · simp only [↓reduceIte, Bool.true_xor]
    by_cases h : Odd (hammingWeight y)
    · have h1 : ¬ Odd (1 + hammingWeight y) := by
        rw [Nat.odd_add]
        simp [h]
      simp [h, h1]
    · have h1 : Odd (1 + hammingWeight y) := by
        rw [Nat.odd_add]
        have hev : Even (hammingWeight y) := Nat.not_odd_iff_even.mp h
        simp [hev]
      simp [h, h1]

/-- Product of `n` independent Bernoulli distributions `Ber(p_i)`. -/
@[expose]
noncomputable def bernoulliPi {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∀ i, p i ≤ 1) :
    PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi fun i => bernoulliPMF (p i) (hp i)

theorem bernoulliPi_apply {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∀ i, p i ≤ 1) (x : Fin n → Bool) :
    bernoulliPi p hp x = ∏ i : Fin n, bernoulliPMF (p i) (hp i) (x i) := by
  rw [bernoulliPi, Cslib.Probability.PMF.pi_apply]

/-- **Two-variable piling-up identity**: for independent `X, Y : PMF Bool`,
`Pr[X ⊕ Y = 0] = (1 + (2 Pr[X = 0] - 1)(2 Pr[Y = 0] - 1)) / 2`. -/
theorem xor_two_indep_prob (X Y : PMF Bool) :
    ((X.bind fun a => Y.map fun b => xor a b) false).toReal =
      (1 + (2 * (X false).toReal - 1) * (2 * (Y false).toReal - 1)) / 2 := by
  have hX : (X true).toReal + (X false).toReal = 1 :=
    Cslib.Probability.PMF.toReal_true_add_toReal_false X
  have hY : (Y true).toReal + (Y false).toReal = 1 :=
    Cslib.Probability.PMF.toReal_true_add_toReal_false Y
  have hbind : ((X.bind fun a => Y.map fun b => xor a b) false).toReal =
      (X false).toReal * (Y false).toReal + (X true).toReal * (Y true).toReal := by
    rw [PMF.bind_apply, tsum_bool]
    simp only [PMF.map_apply, tsum_bool, Bool.true_xor, Bool.false_xor]
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (X.apply_ne_top _) (Y.apply_ne_top _))
      (ENNReal.mul_ne_top (X.apply_ne_top _) (Y.apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, add_comm]
  rw [hbind]
  have hXt : (X true).toReal = 1 - (X false).toReal := by linarith
  have hYt : (Y true).toReal = 1 - (Y false).toReal := by linarith
  rw [hXt, hYt]
  ring

/-- **Lemma 2.2 (`lem: xoring_bias`, `prelims.tex:13-17`)**: Piling-up lemma for independent
Bernoulli random variables `X_i ~ Bern(p_i)`. -/
theorem xoring_bias : ∀ {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∀ i, p i ≤ 1),
    ((bernoulliPi p hp).map boolParity false).toReal =
      (1 + ∏ i : Fin n, (1 - 2 * (p i : ℝ))) / 2
  | 0, p, hp => by
    have hmap : (bernoulliPi p hp).map boolParity = PMF.pure false := by
      ext b
      cases b <;> simp [bernoulliPi, Cslib.Probability.PMF.pi, boolParity, hammingWeight]
    rw [hmap]
    simp
  | n + 1, p, hp => by
    have hsplit : (bernoulliPi p hp).map boolParity =
        (bernoulliPMF (p 0) (hp 0)).bind fun a =>
          ((bernoulliPi (fun i : Fin n => p i.succ) (fun i => hp i.succ)).map boolParity).map
            fun b => xor a b := by
      unfold bernoulliPi
      rw [Cslib.Probability.PMF.pi_fin_succ_dep, PMF.map_bind]
      congr 1
      funext a
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext y
      exact boolParity_cons a y
    rw [hsplit, xor_two_indep_prob, bernoulliPMF_false_toReal,
      xoring_bias (fun i : Fin n => p i.succ) (fun i => hp i.succ), Fin.prod_univ_succ]
    ring

/-! ### Multiplicative Chernoff bounds (`lem: chernoff`, `prelims.tex:19-26`) -/

/-- **Lemma 2.3a (`lem: chernoff`, upper tail, `prelims.tex:23`)**: for independent Bernoulli
random variables `X_i ~ Bern(p)` with mean `μ = n * p` and `δ ≥ 0`,
`Pr[∑ X_i ≥ (1 + δ) μ] ≤ exp (-δ² μ / (2 + δ))`. -/
theorem chernoff_upper {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((bernoulliPi (fun _ : Fin n => p) (fun _ => hp)).toOuterMeasure
      {x | (1 + δ) * (n * (p : ℝ)) ≤ (hammingWeight x : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * (n * (p : ℝ)) / (2 + δ))) := by
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i a, a ∈ (bernoulliPMF p hp).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases a <;> simp [score]
  have hmean : ∑ i : Fin n, ∑ a : Bool, ((bernoulliPMF p hp) a).toReal * score i a =
      n * (p : ℝ) := by
    have h1 : ∀ i : Fin n,
        ∑ a : Bool, ((bernoulliPMF p hp) a).toReal * score i a = (p : ℝ) := by
      intro i
      rw [Fintype.sum_bool]
      simp [score]
    simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hset : {x : Fin n → Bool | (1 + δ) * (n * (p : ℝ)) ≤ (hammingWeight x : ℝ)} =
      {x | (1 + δ) * (n * (p : ℝ)) ≤ ∑ i : Fin n, score i (x i)} := by
    ext x
    simp [score, hammingWeight]
  rw [hset]
  exact Cslib.Probability.PMF.pi_sum_ge_one_add_mul (fun _ : Fin n => bernoulliPMF p hp)
    score hscore hmean.le hδ

/-- **Lemma 2.3b (`lem: chernoff`, lower tail, `prelims.tex:25`)**: for independent Bernoulli
random variables `X_i ~ Bern(p)` with mean `μ = n * p` and `0 < δ < 1`,
`Pr[∑ X_i ≤ (1 - δ) μ] ≤ exp (-δ² μ / 3)`. -/
theorem chernoff_lower {n : ℕ} (p : ℝ≥0) (hp : p ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    ((bernoulliPi (fun _ : Fin n => p) (fun _ => hp)).toOuterMeasure
      {x | (hammingWeight x : ℝ) ≤ (1 - δ) * (n * (p : ℝ))}).toReal ≤
      Real.exp (-(δ ^ 2 * (n * (p : ℝ)) / 3)) := by
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ i a, a ∈ (bernoulliPMF p hp).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    cases a <;> simp [score]
  have hmean : ∑ i : Fin n, ∑ a : Bool, ((bernoulliPMF p hp) a).toReal * score i a =
      n * (p : ℝ) := by
    have h1 : ∀ i : Fin n,
        ∑ a : Bool, ((bernoulliPMF p hp) a).toReal * score i a = (p : ℝ) := by
      intro i
      rw [Fintype.sum_bool]
      simp [score]
    simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hset : {x : Fin n → Bool | (hammingWeight x : ℝ) ≤ (1 - δ) * (n * (p : ℝ))} =
      {x | ∑ i : Fin n, score i (x i) ≤ (1 - δ) * (n * (p : ℝ))} := by
    ext x
    simp [score, hammingWeight]
  rw [hset]
  refine (Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin n => bernoulliPMF p hp)
    score hscore hmean.ge hδ0.le).trans (Real.exp_le_exp.mpr ?_)
  have hμ0 : 0 ≤ (n : ℝ) * (p : ℝ) := by positivity
  linarith [mul_nonneg (sq_nonneg δ) hμ0]

/-! ### Hypergeometric distribution and Hoeffding bound (`lem: hypergeometric_chernoff`) -/

/-- `PMF` presentation of the hypergeometric distribution `Hyp(N, K, n)` agreeing with
`TauCeti.Probability.hypergeometricMeasure N K n`. -/
noncomputable def hypergeometricPMF (N K n : ℕ) (hK : K ≤ N) (hn : n ≤ N) : PMF ℕ :=
  ⟨hypergeometricWeight N K n, by
    rw [← sum_hypergeometricWeight hK hn]
    exact hasSum_sum_of_ne_finset_zero fun k hk =>
      hypergeometricWeight_of_not_le (by simp [Finset.mem_range] at hk; omega)⟩

/-- Point mass of `hypergeometricPMF N K n` at `k` equals `hypergeometricWeight N K n k`. -/
@[simp] theorem hypergeometricPMF_apply (N K n k : ℕ) (hK : K ≤ N) (hn : n ≤ N) :
    hypergeometricPMF N K n hK hn k = hypergeometricWeight N K n k := by
  rfl

private theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (S : Finset ι)
    (μ : ι → Measure α) (s : Set α) : (∑ i ∈ S, μ i) s = ∑ i ∈ S, μ i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private theorem hypergeometricMeasure_apply_eq_sum {N K n : ℕ} (hK : K ≤ N) (s : Set ℕ) :
    hypergeometricMeasure N K n s =
      ∑ k ∈ Finset.range (n + 1), s.indicator (hypergeometricWeight N K n) k := by
  rw [hypergeometricMeasure_eq_sum_dirac hK, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hk : k ∈ s <;> simp [Set.indicator, hk]

/-- The measure induced by `hypergeometricPMF N K n` equals
`TauCeti.Probability.hypergeometricMeasure N K n`. -/
theorem toMeasure_hypergeometricPMF (N K n : ℕ) (hK : K ≤ N) (hn : n ≤ N) :
    (hypergeometricPMF N K n hK hn).toMeasure = hypergeometricMeasure N K n := by
  ext s hs
  rw [PMF.toMeasure_apply _ hs, hypergeometricMeasure_apply_eq_sum hK s]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ s
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]; rfl
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
  · intro k hk
    have h0 : hypergeometricWeight N K n k = 0 :=
      hypergeometricWeight_of_not_le (by simp [Finset.mem_range] at hk; omega)
    by_cases hks : k ∈ s
    · rw [Set.indicator_of_mem hks]; exact h0
    · rw [Set.indicator_of_notMem hks]

/-- Exact binomial-moment identity for the hypergeometric distribution:
`E[C(X, k)] = C(n, k) * C(K, k) / C(N, k)` for `k ≤ n ≤ N` and `K ≤ N`. -/
private theorem hypergeometric_choose_expect {N K n k : ℕ} (hK : K ≤ N) (hn : n ≤ N)
    (hk : k ≤ n) :
    ∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * (j.choose k : ℝ) =
      (n.choose k : ℝ) * (K.choose k : ℝ) / (N.choose k : ℝ) := by
  have hNpos : (N.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hNkpos : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hk.trans hn)).ne'
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hnat_sum := Nat.sum_range_descFactorial_mul_choose_mul_choose hk K (N - K)
  rw [Nat.add_sub_of_le hK] at hnat_sum
  have hreal_sum :
      ∑ j ∈ Finset.range (n + 1),
          (j.descFactorial k : ℝ) * ((K.choose j : ℝ) * ((N - K).choose (n - j) : ℝ)) =
        (K.descFactorial k : ℝ) * ((N - k).choose (n - k) : ℝ) := by
    exact_mod_cast hnat_sum
  have hlhs :
      ∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * (j.choose k : ℝ) =
        (∑ j ∈ Finset.range (n + 1),
          (j.descFactorial k : ℝ) * ((K.choose j : ℝ) * ((N - K).choose (n - j) : ℝ))) /
          ((k.factorial : ℝ) * (N.choose n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hypergeometricWeight_of_le hjn, ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    have hdf : (j.descFactorial k : ℝ) = (k.factorial : ℝ) * (j.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
    rw [hdf]
    field_simp
  rw [hlhs, hreal_sum]
  have hKdf : (K.descFactorial k : ℝ) = (k.factorial : ℝ) * (K.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose K k
  have hNcm : (N.choose n : ℝ) * (n.choose k : ℝ) =
      (N.choose k : ℝ) * ((N - k).choose (n - k) : ℝ) := by
    have := Nat.descFactorial_mul_choose hk N
    rw [Nat.descFactorial_eq_factorial_mul_choose n k,
      Nat.descFactorial_eq_factorial_mul_choose N k] at this
    have hmul : k.factorial * (N.choose n * n.choose k) =
        k.factorial * (N.choose k * (N - k).choose (n - k)) := by linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) hmul
    exact_mod_cast hcancel
  rw [hKdf]
  field_simp
  nlinarith

/-- **Hypergeometric MGF domination (Chvátal 1979 / Hoeffding 1963)**: for every `t ≥ 0`,
`E[exp (t * X)] ≤ (1 - p + p * exp t) ^ n` where `X ~ Hyp(N, K, n)` and `p = K / N`. -/
theorem hypergeometric_mgf_le_binomial {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * Real.exp (t * j) ≤
      (1 - (K : ℝ) / N + ((K : ℝ) / N) * Real.exp t) ^ n := by
  set u := Real.exp t - 1
  have hu : 0 ≤ u := sub_nonneg.mpr (Real.one_le_exp ht)
  have hexp_pow : ∀ j : ℕ, Real.exp (t * j) = (1 + u) ^ j := by
    intro j
    rw [show 1 + u = Real.exp t by simp [u], ← Real.exp_nat_mul, mul_comm]
  have h1 : ∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * Real.exp (t * j) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * (j.choose k : ℝ)) *
          u ^ k := by
    have hinner : ∀ j ∈ Finset.range (n + 1),
        (hypergeometricWeight N K n j).toReal * Real.exp (t * j) =
          ∑ k ∈ Finset.range (n + 1),
            (hypergeometricWeight N K n j).toReal * (j.choose k : ℝ) * u ^ k := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hexp_pow j, add_comm 1 u, add_pow, Finset.mul_sum]
      have hpad : ∑ k ∈ Finset.range (j + 1),
            (hypergeometricWeight N K n j).toReal * (u ^ k * 1 ^ (j - k) * (j.choose k : ℝ)) =
          ∑ k ∈ Finset.range (n + 1),
            (hypergeometricWeight N K n j).toReal * (u ^ k * 1 ^ (j - k) * (j.choose k : ℝ)) := by
        refine Finset.sum_subset (fun k hk => by simp only [Finset.mem_range] at hk ⊢; omega) ?_
        intro k hk hnot
        simp only [Finset.mem_range, not_lt] at hk hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : j < k)]
        simp
      rw [hpad]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [one_pow, mul_one]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  rw [h1]
  have hdom : ∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * (j.choose k : ℝ)) *
        u ^ k ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (((K : ℝ) / N) * u) ^ k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hypergeometric_choose_expect hK hn hkn, mul_pow]
    have hle : (K.choose k : ℝ) / (N.choose k : ℝ) ≤ ((K : ℝ) / N) ^ k := by
      have hNkpos : (0 : ℝ) < (N.choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos (hkn.trans hn)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      rw [div_pow, div_le_div_iff₀ hNkpos (by positivity)]
      have hdf : (K.descFactorial k : ℝ) * (N : ℝ) ^ k ≤
          (K : ℝ) ^ k * (N.descFactorial k : ℝ) := by
        exact_mod_cast Nat.descFactorial_mul_pow_le hK k
      rw [Nat.descFactorial_eq_factorial_mul_choose K k,
        Nat.descFactorial_eq_factorial_mul_choose N k] at hdf
      push_cast at hdf
      nlinarith
    have hmul : (n.choose k : ℝ) * ((K.choose k : ℝ) / (N.choose k : ℝ)) ≤
        (n.choose k : ℝ) * ((K : ℝ) / N) ^ k :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    calc (n.choose k : ℝ) * (K.choose k : ℝ) / (N.choose k : ℝ) * u ^ k
        = (n.choose k : ℝ) * ((K.choose k : ℝ) / (N.choose k : ℝ)) * u ^ k := by ring
      _ ≤ (n.choose k : ℝ) * ((K : ℝ) / N) ^ k * u ^ k :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hu k)
      _ = (n.choose k : ℝ) * (((K : ℝ) / N) ^ k * u ^ k) := by ring
  refine hdom.trans (le_of_eq ?_)
  have hbin := add_pow (((K : ℝ) / N) * u) 1 n
  have heq : ((K : ℝ) / N) * u + 1 = 1 - (K : ℝ) / N + ((K : ℝ) / N) * Real.exp t := by
    simp only [u]; ring
  rw [heq] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [one_pow, mul_one]; ring

private theorem bernoulli_mgf_le_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    1 - p + p * Real.exp t ≤ Real.exp (p * t + t ^ 2 / 8) := by
  let pnn : ℝ≥0 := ⟨p, hp0⟩
  have hpnn : pnn ≤ 1 := by exact_mod_cast hp1
  have hp_coe : (pnn : ℝ) = p := rfl
  have hhoeff := Cslib.Probability.PMF.sum_mul_exp_sub_mean_le (bernoulliPMF pnn hpnn)
    (fun b : Bool => if b then (1 : ℝ) else 0) (a := 0) (b := 1)
    (fun x _ => by cases x <;> simp) t
  have hmean : ∑ y : Bool, ((bernoulliPMF pnn hpnn) y).toReal * (if y then (1 : ℝ) else 0) = p := by
    rw [Fintype.sum_bool, bernoulliPMF_true_toReal, hp_coe]
    simp
  rw [hmean] at hhoeff
  have hsum : ∑ x : Bool, ((bernoulliPMF pnn hpnn) x).toReal *
      Real.exp (t * ((if x then (1 : ℝ) else 0) - p)) =
      (1 - p + p * Real.exp t) * Real.exp (-(p * t)) := by
    rw [Fintype.sum_bool, bernoulliPMF_true_toReal, bernoulliPMF_false_toReal, hp_coe]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [show t * (1 - p) = t + -(p * t) by ring, Real.exp_add, show t * (0 - p) = -(p * t) by ring]
    ring
  rw [hsum] at hhoeff
  have hpos : 0 < Real.exp (p * t) := Real.exp_pos _
  calc 1 - p + p * Real.exp t
      = ((1 - p + p * Real.exp t) * Real.exp (-(p * t))) * Real.exp (p * t) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (t ^ 2 * (1 - 0) ^ 2 / 8) * Real.exp (p * t) :=
        mul_le_mul_of_nonneg_right hhoeff hpos.le
    _ = Real.exp (p * t + t ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

/-- **Lemma 2.4 (`lem: hypergeometric_chernoff`, `prelims.tex:29-33`)**: Hoeffding's tail bound
for `X ~ Hyp(N, K, n)` with `p = K / N`: for every `ε ≥ 0`,
`Pr[X ≥ (p + ε) n] ≤ exp (-2 ε² n)`. -/
theorem hypergeometric_hoeffding_upper {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (hypergeometricMeasure N K n).real {j : ℕ | ((K : ℝ) / N + ε) * n ≤ (j : ℝ)} ≤
      Real.exp (-2 * ε ^ 2 * n) := by
  set p : ℝ := (K : ℝ) / N
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hK)
  set t : ℝ := 4 * ε
  have ht : 0 ≤ t := by positivity
  have hprob : (hypergeometricMeasure N K n).real {j : ℕ | (p + ε) * n ≤ (j : ℝ)} =
      ∑ j ∈ Finset.range (n + 1),
        if (p + ε) * n ≤ (j : ℝ) then (hypergeometricWeight N K n j).toReal else 0 := by
    rw [Measure.real, hypergeometricMeasure_apply_eq_sum hK]
    rw [ENNReal.toReal_sum fun j _ => by
      by_cases hj : (p + ε) * n ≤ (j : ℝ)
      · rw [Set.indicator_of_mem hj]; exact hypergeometricWeight_ne_top N K n j hn
      · rw [Set.indicator_of_notMem hj]; exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (p + ε) * n ≤ (j : ℝ)
    · rw [Set.indicator_of_mem hj]; simp only [hj, ↓reduceIte]
    · rw [Set.indicator_of_notMem hj]; simp only [hj, ↓reduceIte, ENNReal.toReal_zero]
  rw [hprob]
  have hmarkov : ∑ j ∈ Finset.range (n + 1),
      (if (p + ε) * n ≤ (j : ℝ) then (hypergeometricWeight N K n j).toReal else 0) ≤
      Real.exp (-(t * ((p + ε) * n))) *
        ∑ j ∈ Finset.range (n + 1), (hypergeometricWeight N K n j).toReal * Real.exp (t * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (p + ε) * n ≤ (j : ℝ)
    · simp only [hj, ↓reduceIte]
      have hexp : 1 ≤ Real.exp (-(t * ((p + ε) * n))) * Real.exp (t * j) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      calc (hypergeometricWeight N K n j).toReal
          = (hypergeometricWeight N K n j).toReal * 1 := (mul_one _).symm
        _ ≤ (hypergeometricWeight N K n j).toReal *
              (Real.exp (-(t * ((p + ε) * n))) * Real.exp (t * j)) :=
            mul_le_mul_of_nonneg_left hexp ENNReal.toReal_nonneg
        _ = Real.exp (-(t * ((p + ε) * n))) *
              ((hypergeometricWeight N K n j).toReal * Real.exp (t * j)) := by ring
    · simp only [hj, ↓reduceIte]; positivity
  have hmgf := (hypergeometric_mgf_le_binomial hK hn hN ht).trans
    (pow_le_pow_left₀ (by have : 1 ≤ Real.exp t := Real.one_le_exp ht; nlinarith)
      (bernoulli_mgf_le_hoeffding hp0 hp1 t) n)
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply le_of_eq
  congr 1
  simp only [t]; ring

/-! ### Hypergeometric parity bias, Krawtchouk bounds, and Case-1 counterexamples
(`lem: xor_bias_no_replacement`, `cor: xor_bias_no_replacement`, `prelims.tex:34-44`) -/

/-- The signed parity bias `E_{X ~ Hyp(n, m, t)}[(-1)^X]`. -/
@[expose]
noncomputable def hypergeometricParityBias (n m t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal

theorem hypergeometricParityBias_eq_sum (n m t : ℕ) :
    hypergeometricParityBias n m t =
      ∑ k ∈ Finset.range (t + 1), (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal :=
  rfl

/-- Relation between `Pr[X is even]` and `hypergeometricParityBias n m t`. -/
theorem hypergeometric_even_prob_eq {n m t : ℕ} (hm : m ≤ n) (ht : t ≤ n) :
    (hypergeometricMeasure n m t).real {k : ℕ | Even k} =
      (1 + hypergeometricParityBias n m t) / 2 := by
  have hsum1 : ∑ k ∈ Finset.range (t + 1), (hypergeometricWeight n m t k).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun k _ => hypergeometricWeight_ne_top n m t k ht,
      sum_hypergeometricWeight hm ht, ENNReal.toReal_one]
  have hprob : (hypergeometricMeasure n m t).real {k : ℕ | Even k} =
      ∑ k ∈ Finset.range (t + 1),
        (if Even k then (hypergeometricWeight n m t k).toReal else 0) := by
    rw [Measure.real, hypergeometricMeasure_apply_eq_sum hm]
    rw [ENNReal.toReal_sum fun k _ => by
      by_cases hk : Even k
      · rw [Set.indicator_of_mem hk]; exact hypergeometricWeight_ne_top n m t k ht
      · rw [Set.indicator_of_notMem hk]; exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : Even k
    · rw [Set.indicator_of_mem hk]; simp only [hk, ↓reduceIte]
    · rw [Set.indicator_of_notMem hk]; simp only [hk, ↓reduceIte, ENNReal.toReal_zero]
  rw [hprob]
  calc ∑ k ∈ Finset.range (t + 1),
          (if Even k then (hypergeometricWeight n m t k).toReal else 0)
      = (∑ k ∈ Finset.range (t + 1),
          ((hypergeometricWeight n m t k).toReal +
            (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : Even k
        · simp only [hk, ↓reduceIte, hk.neg_one_pow]; ring
        · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
          simp only [hk, ↓reduceIte, hodd.neg_one_pow]; ring
    _ = (1 + hypergeometricParityBias n m t) / 2 := by
        rw [Finset.sum_add_distrib, hsum1, hypergeometricParityBias]

/-- Relation between `Pr[X is odd]` and `hypergeometricParityBias n m t`. -/
theorem hypergeometric_odd_prob_eq {n m t : ℕ} (hm : m ≤ n) (ht : t ≤ n) :
    (hypergeometricMeasure n m t).real {k : ℕ | Odd k} =
      (1 - hypergeometricParityBias n m t) / 2 := by
  have hcompl : {k : ℕ | Odd k} = ({k : ℕ | Even k})ᶜ := by
    ext k; simp [Nat.not_even_iff_odd]
  have : IsProbabilityMeasure (hypergeometricMeasure n m t) :=
    isProbabilityMeasure_hypergeometricMeasure hm ht
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    hypergeometric_even_prob_eq hm ht]
  ring

/-- **Counterexample to literal Lemma 2.5 (`lem: xor_bias_no_replacement`, `prelims.tex:34-38`)**:
for `n = 6, m = 2, t = 2` (satisfying `0 ≤ t ≤ m ≤ n`), `Pr[X is even] = 7 / 15 < 1 / 2`, whereas
for every `p₁, p₂ ∈ [(m - t) / n, m / (n - t)] = [0, 1/2]` one has
`1 / 2 ≤ 1 / 2 + (1 / 2) * (1 - 2 p₁) (1 - 2 p₂)`. -/
theorem counterexample_xor_bias_no_replacement :
    (hypergeometricMeasure 6 2 2).real {k : ℕ | Even k} = 7 / 15 ∧
    (∀ p : Fin 2 → ℝ, (∀ i, ((2 - 2 : ℝ) / 6) ≤ p i ∧ p i ≤ (2 : ℝ) / (6 - 2)) →
      (hypergeometricMeasure 6 2 2).real {k : ℕ | Even k} <
        (1 : ℝ) / 2 + (1 / 2) * ∏ i : Fin 2, (1 - 2 * p i)) := by
  have hev : (hypergeometricMeasure 6 2 2).real {k : ℕ | Even k} = 7 / 15 := by
    rw [hypergeometric_even_prob_eq (by omega) (by omega), hypergeometricParityBias,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hypergeometricWeight_of_le (by omega : 0 ≤ 2),
      hypergeometricWeight_of_le (by omega : 1 ≤ 2),
      hypergeometricWeight_of_le (by omega : 2 ≤ 2),
      ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    norm_num [Nat.choose]
  refine ⟨hev, fun p hp => ?_⟩
  rw [hev, Fin.prod_univ_two]
  have h0 : 0 ≤ 1 - 2 * p 0 := by linarith [(hp 0).2]
  have h1 : 0 ≤ 1 - 2 * p 1 := by linarith [(hp 1).2]
  nlinarith [mul_nonneg h0 h1]

/-- **Counterexample to literal Corollary 2.6 (`cor: xor_bias_no_replacement`,
`prelims.tex:39-44`)**: for `n = 100, m = 50, t = 2` (satisfying `0 ≤ t ≤ m ≤ n`),
`p = 48 / 100` maximizes `|1 - 2 p|` on `[(m - t)/n, m/(n - t)] = [48/100, 50/98]` with
`|1 - 2 p| = 4 / 100`, yet
`Pr[X is odd] = 50 / 99 > 1 / 2 + (1 / 2) * |1 - 2 * (48 / 100)| ^ 2`. -/
theorem counterexample_cor_xor_bias_no_replacement :
    (∀ q : ℝ, (50 - 2 : ℝ) / 100 ≤ q → q ≤ (50 : ℝ) / (100 - 2) →
      |1 - 2 * q| ≤ |1 - 2 * ((48 : ℝ) / 100)|) ∧
    (1 : ℝ) / 2 + (1 / 2) * |1 - 2 * ((48 : ℝ) / 100)| ^ 2 <
      (hypergeometricMeasure 100 50 2).real {k : ℕ | Odd k} := by
  refine ⟨fun q hq1 hq2 => ?_, ?_⟩
  · rw [abs_le]
    have habs : |1 - 2 * ((48 : ℝ) / 100)| = 4 / 100 := by norm_num
    rw [habs]
    constructor <;> linarith
  · have hodd : (hypergeometricMeasure 100 50 2).real {k : ℕ | Odd k} = 50 / 99 := by
      rw [hypergeometric_odd_prob_eq (by omega) (by omega), hypergeometricParityBias,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hypergeometricWeight_of_le (by omega : 0 ≤ 2),
        hypergeometricWeight_of_le (by omega : 1 ≤ 2),
        hypergeometricWeight_of_le (by omega : 2 ≤ 2),
        ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      norm_num [Nat.choose]
    rw [hodd]
    norm_num

/-- Exact Krawtchouk identity via `(1 - X)^m (1 + X)^(n - m) = (1 - X^2)^m (1 + X)^(n - 2 m)`
for `2 m ≤ n`. -/
private theorem krawtchouk_poly_coeff {n m t : ℕ} (h2m : 2 * m ≤ n) :
    ∑ k ∈ Finset.range (t + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((n - m).choose (t - k) : ℝ) =
      ∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((n - 2 * m).choose (t - 2 * k) : ℝ) := by
  have hpoly : ((1 - Polynomial.X : ℝ[X]) ^ m) * ((1 + Polynomial.X : ℝ[X]) ^ (n - m)) =
      ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ m) * ((1 + Polynomial.X : ℝ[X]) ^ (n - 2 * m)) := by
    have hsplit : n - m = m + (n - 2 * m) := by omega
    rw [hsplit, pow_add, ← mul_assoc, ← mul_pow]
    congr 2; ring
  have hcoeff := congrArg (fun P : ℝ[X] => P.coeff t) hpoly
  have h1 : ∀ a k : ℕ, ((1 + Polynomial.X : ℝ[X]) ^ a).coeff k = (a.choose k : ℝ) := by
    intro a k
    rw [add_comm 1 Polynomial.X, add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ b : ℕ,
        ((Polynomial.X : ℝ[X]) ^ b * 1 ^ (a - b) * (a.choose b : ℝ[X])).coeff k =
          if b = k then (a.choose k : ℝ) else 0 := by
      intro b
      simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      by_cases hbk : b = k
      · subst hbk; simp
      · simp [hbk, Ne.symm hbk]
    simp_rw [hterm]
    by_cases hka : k ≤ a
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]
      simp only [Nat.cast_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp [show b ≠ k by omega]
  have h2 : ∀ a k : ℕ, ((1 - Polynomial.X : ℝ[X]) ^ a).coeff k =
      (-1 : ℝ) ^ k * (a.choose k : ℝ) := by
    intro a k
    rw [sub_eq_add_neg, add_comm 1 (-Polynomial.X), add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ b : ℕ,
        ((-Polynomial.X : ℝ[X]) ^ b * 1 ^ (a - b) * (a.choose b : ℝ[X])).coeff k =
          if b = k then (-1 : ℝ) ^ k * (a.choose k : ℝ) else 0 := by
      intro b
      simp only [one_pow, mul_one]
      rw [show (-Polynomial.X : ℝ[X]) ^ b = Polynomial.C ((-1 : ℝ) ^ b) * Polynomial.X ^ b by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]]
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      by_cases hbk : b = k
      · subst hbk; simp
      · simp [hbk, Ne.symm hbk]
    simp_rw [hterm]
    by_cases hka : k ≤ a
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < k)]
      simp only [Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp [show b ≠ k by omega]
  have h3 : ∀ a j : ℕ, ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ a).coeff j =
      if Even j then (-1 : ℝ) ^ (j / 2) * (a.choose (j / 2) : ℝ) else 0 := by
    intro a j
    rw [sub_eq_add_neg, add_comm 1 (-(Polynomial.X ^ 2)), add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ b : ℕ,
        ((-(Polynomial.X ^ 2 : ℝ[X])) ^ b * 1 ^ (a - b) * (a.choose b : ℝ[X])).coeff j =
          if 2 * b = j then (-1 : ℝ) ^ b * (a.choose b : ℝ) else 0 := by
      intro b
      simp only [one_pow, mul_one]
      rw [show (-(Polynomial.X ^ 2 : ℝ[X])) ^ b =
          Polynomial.C ((-1 : ℝ) ^ b) * Polynomial.X ^ (2 * b) by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, map_pow, map_neg, map_one]]
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      by_cases hbj : 2 * b = j
      · simp [hbj]
      · simp [hbj, Ne.symm hbj]
    simp_rw [hterm]
    by_cases hj : Even j
    · simp only [hj, ↓reduceIte]
      rcases hj with ⟨r, rfl⟩
      have hr : (r + r) / 2 = r := by omega
      rw [hr]
      by_cases hra : r ≤ a
      · rw [Finset.sum_eq_single r]
        · simp [show 2 * r = r + r by omega]
        · intro b _ hbr; simp [show 2 * b ≠ r + r by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < r)]
        simp only [Nat.cast_zero, mul_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        simp [show 2 * b ≠ r + r by omega]
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : 2 * b ≠ j := fun h => hj ⟨b, by omega⟩
      simp [hne]
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 - Polynomial.X : ℝ[X]) ^ m).coeff a *
        ((1 + Polynomial.X : ℝ[X]) ^ (n - m)).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ m).coeff a *
        ((1 + Polynomial.X : ℝ[X]) ^ (n - 2 * m)).coeff b)] at hcoeff
  simp_rw [h1, h2, h3] at hcoeff
  rw [hcoeff]
  have heven_filter :
      ∑ j ∈ Finset.range (t + 1),
          (if Even j then (-1 : ℝ) ^ (j / 2) * (m.choose (j / 2) : ℝ) else 0) *
            ((n - 2 * m).choose (t - j) : ℝ) =
        ∑ j ∈ (Finset.range (t + 1)).filter Even,
          (-1 : ℝ) ^ (j / 2) * (m.choose (j / 2) : ℝ) * ((n - 2 * m).choose (t - j) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Even j <;> simp [hj]
  rw [heven_filter]
  refine (Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, ⟨k, by omega⟩⟩
  · intro k₁ _ k₂ _ h; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rcases hj.2 with ⟨r, rfl⟩
    exact ⟨r, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro k _; simp

/-- Symmetry of the hypergeometric parity bias under `m ↦ n - m`. -/
theorem hypergeometricParityBias_compl {n m t : ℕ} (hm : m ≤ n) :
    hypergeometricParityBias n (n - m) t = (-1 : ℝ) ^ t * hypergeometricParityBias n m t := by
  have h1 : ∀ k ∈ Finset.range (t + 1),
      (-1 : ℝ) ^ k * (hypergeometricWeight n (n - m) t k).toReal =
        (-1 : ℝ) ^ t * ((-1 : ℝ) ^ (t - k) * (hypergeometricWeight n m t (t - k)).toReal) := by
    intro k hk
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hypergeometricWeight_of_le hkt, hypergeometricWeight_of_le (Nat.sub_le t k),
      Nat.sub_sub_self hm, Nat.sub_sub_self hkt]
    have hpow : (-1 : ℝ) ^ t * (-1 : ℝ) ^ (t - k) = (-1 : ℝ) ^ k := by
      rw [← pow_add, show t + (t - k) = 2 * (t - k) + k by omega, pow_add, pow_mul]
      norm_num
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul]
    calc (-1 : ℝ) ^ k * ((↑((n - m).choose k) : ℝ≥0∞).toReal * (↑(m.choose (t - k)) : ℝ≥0∞).toReal /
            (↑(n.choose t) : ℝ≥0∞).toReal)
        = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ (t - k)) *
            ((↑(m.choose (t - k)) : ℝ≥0∞).toReal * (↑((n - m).choose k) : ℝ≥0∞).toReal /
              (↑(n.choose t) : ℝ≥0∞).toReal) := by rw [hpow]; ring
      _ = (-1 : ℝ) ^ t * ((-1 : ℝ) ^ (t - k) *
            ((↑(m.choose (t - k)) : ℝ≥0∞).toReal * (↑((n - m).choose k) : ℝ≥0∞).toReal /
              (↑(n.choose t) : ℝ≥0∞).toReal)) := by ring
  unfold hypergeometricParityBias
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_range_reflect (fun k => (-1 : ℝ) ^ k * (hypergeometricWeight n m t k).toReal)
    (t + 1)

private theorem choose_le_pow_div_factorial (a k : ℕ) :
    (a.choose k : ℝ) ≤ (a : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfac]
  have hnat : a.choose k * k.factorial ≤ a ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow a k
  exact_mod_cast hnat

private theorem pow_div_factorial_le_choose {n t : ℕ} (ht : t ≤ n) :
    ((n - t : ℕ) : ℝ) ^ t / (t.factorial : ℝ) ≤ (n.choose t : ℝ) := by
  have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  rw [div_le_iff₀ hfac]
  have hnat : (n - t) ^ t ≤ n.choose t * t.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    clear hfac
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ]
      have h1 : (n - (k + 1)) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left (by omega) k
      have h2 : (n - k) ^ k ≤ n.descFactorial k := ih (by omega)
      have h3 : n - (k + 1) ≤ n - k := by omega
      calc (n - (k + 1)) ^ k * (n - (k + 1))
          ≤ n.descFactorial k * (n - k) := Nat.mul_le_mul (h1.trans h2) h3
        _ = (n - k) * n.descFactorial k := mul_comm _ _
  exact_mod_cast hnat

private theorem factorial_two_mul_le_mul_pow (k : ℕ) :
    ((2 * k).factorial : ℝ) ≤ (k.factorial : ℝ) * ((2 * k : ℕ) : ℝ) ^ k := by
  have hnat : (2 * k).factorial ≤ k.factorial * (2 * k) ^ k := by
    have h1 : (2 * k).factorial = (2 * k).descFactorial k * k.factorial := by
      have h := Nat.descFactorial_mul_descFactorial (n := 2 * k) (m := 2 * k) (k := k) (by omega)
      rw [Nat.descFactorial_self, show 2 * k - k = k by omega, Nat.descFactorial_self] at h
      exact h.symm.trans (mul_comm _ _)
    rw [h1, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow (2 * k) k)
  exact_mod_cast hnat

/-- **Sharp Krawtchouk upper bound (repair of `cor: xor_bias_no_replacement`)**:
for any `t < n` and `m ≤ n`,
`|E_{X ~ Hyp(n, m, t)}[(-1)^X]| ≤ ((|n - 2 m| + √(t * min m (n - m))) / (n - t)) ^ t`. -/
theorem hypergeometric_parity_bias_abs_le {n m t : ℕ} (hm : m ≤ n) (ht : t < n) :
    |hypergeometricParityBias n m t| ≤
      ((|(n : ℝ) - 2 * m| + Real.sqrt ((t : ℝ) * (min m (n - m) : ℕ))) /
        ((n - t : ℕ) : ℝ)) ^ t := by
  suffices hhalf : ∀ m' ≤ n, 2 * m' ≤ n →
      |hypergeometricParityBias n m' t| ≤
        ((((n - 2 * m' : ℕ) : ℝ) + Real.sqrt ((t : ℝ) * m')) / ((n - t : ℕ) : ℝ)) ^ t by
    by_cases h2m : 2 * m ≤ n
    · have hmin : min m (n - m) = m := min_eq_left (by omega)
      have habs : |(n : ℝ) - 2 * m| = ((n - 2 * m : ℕ) : ℝ) := by
        rw [Nat.cast_sub h2m, Nat.cast_mul, Nat.cast_ofNat, abs_of_nonneg]
        have : (2 : ℝ) * m ≤ n := by exact_mod_cast h2m
        linarith
      rw [hmin, habs]
      exact hhalf m hm h2m
    · have h2mc : 2 * (n - m) ≤ n := by omega
      have hmin : min m (n - m) = n - m := min_eq_right (by omega)
      have habs : |(n : ℝ) - 2 * m| = ((n - 2 * (n - m) : ℕ) : ℝ) := by
        have hgt : (n : ℝ) ≤ 2 * m := by exact_mod_cast (show n ≤ 2 * m by omega)
        rw [abs_of_nonpos (by linarith), Nat.cast_sub h2mc, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub hm]
        ring
      have hsym : |hypergeometricParityBias n m t| = |hypergeometricParityBias n (n - m) t| := by
        rw [hypergeometricParityBias_compl hm, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul]
      rw [hsym, hmin, habs]
      exact hhalf (n - m) (Nat.sub_le n m) h2mc
  intro m' hm' h2m'
  have hNpos : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - t by omega)
  have hbias_eq : hypergeometricParityBias n m' t =
      (∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ k * (m'.choose k : ℝ) * ((n - 2 * m').choose (t - 2 * k) : ℝ)) /
        (n.choose t : ℝ) := by
    rw [← krawtchouk_poly_coeff h2m', hypergeometricParityBias, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hypergeometricWeight_of_le hkt, ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]; ring
  rw [hbias_eq, abs_div, abs_of_pos hNpos]
  set d : ℕ := n - 2 * m'
  set s : ℝ := Real.sqrt ((t : ℝ) * m')
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsum_le : |∑ k ∈ Finset.range (t / 2 + 1),
      (-1 : ℝ) ^ k * (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ)| ≤
      ((d : ℝ) + s) ^ t / (t.factorial : ℝ) := by
    have htri : |∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ k * (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ)| ≤
        ∑ k ∈ Finset.range (t / 2 + 1),
          (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm_le : ∀ k ∈ Finset.range (t / 2 + 1),
        (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ) ≤
          (t.choose (2 * k) : ℝ) * s ^ (2 * k) * (d : ℝ) ^ (t - 2 * k) / (t.factorial : ℝ) := by
      intro k hk
      have h2kt : 2 * k ≤ t := by simp only [Finset.mem_range] at hk; omega
      have h1 := choose_le_pow_div_factorial m' k
      have h2 := choose_le_pow_div_factorial d (t - 2 * k)
      have hfac_t : (t.choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) *
          ((t - 2 * k).factorial : ℝ) = (t.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial h2kt
      have hfac_2k := factorial_two_mul_le_mul_pow k
      have h2k_le : ((2 * k : ℕ) : ℝ) ^ k ≤ (t : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h2kt) k
      have hs2k : s ^ (2 * k) = ((t : ℝ) * m') ^ k := by
        rw [pow_mul, Real.sq_sqrt (by positivity)]
      have hprod : (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ) ≤
          ((m' : ℝ) ^ k / (k.factorial : ℝ)) *
            ((d : ℝ) ^ (t - 2 * k) / ((t - 2 * k).factorial : ℝ)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      refine hprod.trans ?_
      rw [hs2k, mul_pow]
      have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have htkf : (0 : ℝ) < (t - 2 * k).factorial := by
        exact_mod_cast Nat.factorial_pos (t - 2 * k)
      have htf : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) htf]
      have hkey : ((2 * k).factorial : ℝ) ≤ (k.factorial : ℝ) * (t : ℝ) ^ k :=
        hfac_2k.trans (mul_le_mul_of_nonneg_left h2k_le (Nat.cast_nonneg _))
      calc (m' : ℝ) ^ k * (d : ℝ) ^ (t - 2 * k) * (t.factorial : ℝ)
          = (m' : ℝ) ^ k * (d : ℝ) ^ (t - 2 * k) *
              ((t.choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) *
                ((t - 2 * k).factorial : ℝ)) := by rw [hfac_t]
        _ ≤ (m' : ℝ) ^ k * (d : ℝ) ^ (t - 2 * k) *
              ((t.choose (2 * k) : ℝ) * ((k.factorial : ℝ) * (t : ℝ) ^ k) *
                ((t - 2 * k).factorial : ℝ)) := by gcongr
        _ = (t.choose (2 * k) : ℝ) * ((t : ℝ) ^ k * (m' : ℝ) ^ k) * (d : ℝ) ^ (t - 2 * k) *
              ((k.factorial : ℝ) * ((t - 2 * k).factorial : ℝ)) := by ring
    refine htri.trans ((Finset.sum_le_sum hterm_le).trans ?_)
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hbin : ((d : ℝ) + s) ^ t =
        ∑ j ∈ Finset.range (t + 1), (t.choose j : ℝ) * s ^ j * (d : ℝ) ^ (t - j) := by
      rw [add_comm (d : ℝ) s, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hbin]
    have hsub_sum :
        ∑ k ∈ Finset.range (t / 2 + 1),
            (t.choose (2 * k) : ℝ) * s ^ (2 * k) * (d : ℝ) ^ (t - 2 * k) =
          ∑ j ∈ (Finset.range (t + 1)).filter Even,
            (t.choose j : ℝ) * s ^ j * (d : ℝ) ^ (t - j) := by
      refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨by omega, ⟨k, by omega⟩⟩
      · intro k₁ _ k₂ _ h; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj.2 with ⟨r, rfl⟩
        exact ⟨r, by simp only [Finset.mem_range]; omega, by omega⟩
      · intro k _; rfl
    rw [hsub_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => by
      positivity
  have hchoose_lb := pow_div_factorial_le_choose ht.le
  rw [div_pow]
  calc |∑ k ∈ Finset.range (t / 2 + 1),
          (-1 : ℝ) ^ k * (m'.choose k : ℝ) * (d.choose (t - 2 * k) : ℝ)| / (n.choose t : ℝ)
      ≤ (((d : ℝ) + s) ^ t / (t.factorial : ℝ)) / (n.choose t : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hNpos.le
    _ ≤ (((d : ℝ) + s) ^ t / (t.factorial : ℝ)) /
          (((n - t : ℕ) : ℝ) ^ t / (t.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hchoose_lb
    _ = ((d : ℝ) + s) ^ t / ((n - t : ℕ) : ℝ) ^ t := by
        have htf : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
        field_simp

private theorem alternating_sum_ge_zero_of_antitone {T : ℕ → ℝ} (h0 : ∀ k, 0 ≤ T k)
    (hdec : ∀ k, T (k + 1) ≤ T k) :
    ∀ M : ℕ, 0 ≤ ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * T k
  | 0 => by simp
  | 1 => by simpa using h0 0
  | M + 2 => by
    have hshift : ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * T k =
        (T 0 - T 1) + ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * T (k + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
      have hpow : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := fun k => by
        rw [pow_succ, pow_succ]; ring
      simp_rw [hpow]
      ring
    rw [hshift]
    have htail := alternating_sum_ge_zero_of_antitone (T := fun k => T (k + 2))
      (fun k => h0 (k + 2)) (fun k => hdec (k + 2)) M
    linarith [hdec 0]

private theorem alternating_sum_ge_sub {T : ℕ → ℝ} (h0 : ∀ k, 0 ≤ T k)
    (hdec : ∀ k, T (k + 1) ≤ T k) (M : ℕ) :
    T 0 - T 1 ≤ ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * T k := by
  cases M with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
    linarith [h0 1]
  | succ M' =>
    have hshift : ∑ k ∈ Finset.range (M' + 2), (-1 : ℝ) ^ k * T k =
        (T 0 - T 1) + ∑ k ∈ Finset.range M', (-1 : ℝ) ^ k * T (k + 2) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
      have hpow : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := fun k => by
        rw [pow_succ, pow_succ]; ring
      simp_rw [hpow]
      ring
    rw [hshift]
    have htail := alternating_sum_ge_zero_of_antitone (T := fun k => T (k + 2))
      (fun k => h0 (k + 2)) (fun k => hdec (k + 2)) M'
    linarith

/-- **Sharp Krawtchouk lower bound (repair of `lem: xor_bias_no_replacement`)**:
when `2 m + t < n` and `2 m t² ≤ (n - 2 m - t)²`, the hypergeometric parity bias satisfies
`E_{X ~ Hyp(n, m, t)}[(-1)^X] ≥ (1 / 2) * (1 - (2 m + t) / n) ^ t`. -/
theorem hypergeometric_parity_bias_ge_alternating {n m t : ℕ}
    (hmt : 2 * m + t < n)
    (hquad : 2 * m * t ^ 2 ≤ (n - 2 * m - t) ^ 2) :
    (1 / 2 : ℝ) * (1 - (2 * m + t : ℝ) / n) ^ t ≤ hypergeometricParityBias n m t := by
  set D : ℕ := n - 2 * m
  have h2m : 2 * m ≤ n := by omega
  have htD : t < D := by omega
  have ht : t ≤ n := by omega
  have hNpos : (0 : ℝ) < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hbias_eq : hypergeometricParityBias n m t =
      (∑ k ∈ Finset.range (t / 2 + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * (D.choose (t - 2 * k) : ℝ)) / (n.choose t : ℝ) := by
    rw [← krawtchouk_poly_coeff h2m, hypergeometricParityBias, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hypergeometricWeight_of_le hkt, ENNReal.toReal_div, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]; ring
  let T : ℕ → ℝ := fun k =>
    if 2 * k ≤ t then (m.choose k : ℝ) * (D.choose (t - 2 * k) : ℝ) else 0
  have hT0 : ∀ k, 0 ≤ T k := fun k => by dsimp only [T]; split_ifs <;> positivity
  have hTstep : ∀ k, 2 * T (k + 1) ≤ T k := by
    intro k
    dsimp only [T]
    by_cases hk1 : 2 * (k + 1) ≤ t
    · have hk : 2 * k ≤ t := by omega
      simp only [hk1, hk, ↓reduceIte]
      have hm_step : (m.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
          (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq m k
      set r := t - 2 * (k + 1)
      have hr2 : t - 2 * k = r + 2 := by omega
      have hD_step1 : (D.choose (r + 1) : ℝ) * (r + 1 : ℝ) =
          (D.choose r : ℝ) * ((D - r : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq D r
      have hD_step2 : (D.choose (r + 2) : ℝ) * (r + 2 : ℝ) =
          (D.choose (r + 1) : ℝ) * ((D - (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq D (r + 1)
      rw [hr2]
      have hD_prod : (D.choose (r + 2) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ)) =
          (D.choose r : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)) := by
        calc (D.choose (r + 2) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))
            = ((D.choose (r + 2) : ℝ) * (r + 2 : ℝ)) * (r + 1 : ℝ) := by ring
          _ = ((D.choose (r + 1) : ℝ) * (r + 1 : ℝ)) * ((D - (r + 1) : ℕ) : ℝ) := by
              rw [hD_step2]; ring
          _ = (D.choose r : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)) := by
              rw [hD_step1]; ring
      have hbound : 2 * ((m - k : ℕ) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ)) ≤
          (k + 1 : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)) := by
        have hmk : ((m - k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m k
        have hr1 : (r + 1 : ℝ) ≤ t := by exact_mod_cast (show r + 1 ≤ t by omega)
        have hr2' : (r + 2 : ℝ) ≤ t := by exact_mod_cast (show r + 2 ≤ t by omega)
        have hDr1 : ((D - t : ℕ) : ℝ) ≤ ((D - (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show D - t ≤ D - (r + 1) by omega)
        have hDr0 : ((D - t : ℕ) : ℝ) ≤ ((D - r : ℕ) : ℝ) := by
          exact_mod_cast (show D - t ≤ D - r by omega)
        have hq : (2 : ℝ) * m * t ^ 2 ≤ ((D - t : ℕ) : ℝ) ^ 2 := by
          have : D - t = n - 2 * m - t := rfl
          rw [this]; exact_mod_cast hquad
        have h1 : 2 * ((m - k : ℕ) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ)) ≤ 2 * (m : ℝ) * t ^ 2 := by
          have hrr : (r + 2 : ℝ) * (r + 1 : ℝ) ≤ (t : ℝ) * t :=
            mul_le_mul hr2' hr1 (by positivity) (by positivity)
          calc 2 * ((m - k : ℕ) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))
              ≤ 2 * (m : ℝ) * ((t : ℝ) * t) := by gcongr
            _ = 2 * (m : ℝ) * t ^ 2 := by ring
        have h2 : ((D - t : ℕ) : ℝ) ^ 2 ≤
            (k + 1 : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)) := by
          have hk1' : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have hdd : ((D - t : ℕ) : ℝ) * ((D - t : ℕ) : ℝ) ≤
              ((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ) :=
            mul_le_mul hDr1 hDr0 (by positivity) (by positivity)
          calc ((D - t : ℕ) : ℝ) ^ 2
              = 1 * (((D - t : ℕ) : ℝ) * ((D - t : ℕ) : ℝ)) := by ring
            _ ≤ (k + 1 : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)) :=
                mul_le_mul hk1' hdd (by positivity) (by positivity)
        exact h1.trans (hq.trans h2)
      have hpos_lhs : 0 < (k + 1 : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbound
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (m.choose k))
          (Nat.cast_nonneg (α := ℝ) (D.choose r)))
      have heq1 : (m.choose k : ℝ) * (D.choose r : ℝ) *
          (2 * ((m - k : ℕ) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) =
          (2 * ((m.choose (k + 1) : ℝ) * (D.choose r : ℝ))) *
            ((k + 1 : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) := by
        calc (m.choose k : ℝ) * (D.choose r : ℝ) *
              (2 * ((m - k : ℕ) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ)))
            = 2 * ((m.choose k : ℝ) * ((m - k : ℕ) : ℝ)) * (D.choose r : ℝ) *
                ((r + 2 : ℝ) * (r + 1 : ℝ)) := by ring
          _ = 2 * ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * (D.choose r : ℝ) *
                ((r + 2 : ℝ) * (r + 1 : ℝ)) := by rw [← hm_step]
          _ = (2 * ((m.choose (k + 1) : ℝ) * (D.choose r : ℝ))) *
                ((k + 1 : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) := by ring
      have heq2 : (m.choose k : ℝ) * (D.choose r : ℝ) *
          ((k + 1 : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ))) =
          ((m.choose k : ℝ) * (D.choose (r + 2) : ℝ)) *
            ((k + 1 : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) := by
        calc (m.choose k : ℝ) * (D.choose r : ℝ) *
              ((k + 1 : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ)))
            = (m.choose k : ℝ) *
                ((D.choose r : ℝ) * (((D - (r + 1) : ℕ) : ℝ) * ((D - r : ℕ) : ℝ))) *
                (k + 1 : ℝ) := by ring
          _ = (m.choose k : ℝ) *
                ((D.choose (r + 2) : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) * (k + 1 : ℝ) := by
              rw [← hD_prod]
          _ = ((m.choose k : ℝ) * (D.choose (r + 2) : ℝ)) *
                ((k + 1 : ℝ) * ((r + 2 : ℝ) * (r + 1 : ℝ))) := by ring
      rw [heq1, heq2] at hmul
      exact le_of_mul_le_mul_right hmul hpos_lhs
    · simp only [hk1, ↓reduceIte, mul_zero]; split_ifs <;> positivity
  have hdec : ∀ k, T (k + 1) ≤ T k := fun k => by linarith [hTstep k, hT0 (k + 1)]
  have halt := alternating_sum_ge_sub hT0 hdec (t / 2)
  have hsum_eq : ∑ k ∈ Finset.range (t / 2 + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * (D.choose (t - 2 * k) : ℝ) =
      ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ k * T k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 2 * k ≤ t := by simp only [Finset.mem_range] at hk; omega
    simp [T, hk', mul_assoc]
  have hT0_eq : T 0 = (D.choose t : ℝ) := by simp [T]
  have hhalf_T0 : (1 / 2 : ℝ) * (D.choose t : ℝ) ≤ T 0 - T 1 := by linarith [hTstep 0, hT0_eq]
  have hratio : (1 - (2 * m + t : ℝ) / n) ^ t ≤ (D.choose t : ℝ) / (n.choose t : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : 1 - (2 * m + t : ℝ) / n = ((D - t : ℕ) : ℝ) / n := by
      have hDt : ((D - t : ℕ) : ℝ) = (n : ℝ) - (2 * m + t : ℝ) := by
        rw [show D - t = n - (2 * m + t) by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hDt]; field_simp
    rw [h1]
    have hdesc : (((D - t : ℕ) : ℝ) / n) ^ t ≤
        (D.descFactorial t : ℝ) / (n.descFactorial t : ℝ) := by
      have hdesc_n : (0 : ℝ) < (n.descFactorial t : ℝ) := by
        exact_mod_cast (Nat.descFactorial_pos.mpr ht)
      rw [div_pow, div_le_div_iff₀ (by positivity) hdesc_n]
      have hnat : (D - t) ^ t * n.descFactorial t ≤ D.descFactorial t * n ^ t := by
        have h_each : ∀ j : ℕ, j < t → (D - t) * (n - j) ≤ (D - j) * n := fun j hj =>
          Nat.mul_le_mul (by omega) (Nat.sub_le n j)
        have hind : ∀ s ≤ t, (D - t) ^ s * n.descFactorial s ≤ D.descFactorial s * n ^ s := by
          intro s hs
          induction s with
          | zero => simp
          | succ r ih =>
            rw [pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
            calc (D - t) ^ r * (D - t) * ((n - r) * n.descFactorial r)
                = ((D - t) ^ r * n.descFactorial r) * ((D - t) * (n - r)) := by ring
              _ ≤ (D.descFactorial r * n ^ r) * ((D - r) * n) :=
                  Nat.mul_le_mul (ih (by omega)) (h_each r (by omega))
              _ = (D - r) * D.descFactorial r * (n ^ r * n) := by ring
        exact hind t le_rfl
      exact_mod_cast hnat
    have heq_choose : (D.choose t : ℝ) / (n.choose t : ℝ) =
        (D.descFactorial t : ℝ) / (n.descFactorial t : ℝ) := by
      have htf : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
      have hD_eq : (t.factorial : ℝ) * (D.choose t : ℝ) = (D.descFactorial t : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose D t).symm
      have hn_eq : (t.factorial : ℝ) * (n.choose t : ℝ) = (n.descFactorial t : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n t).symm
      rw [← hD_eq, ← hn_eq]; field_simp
    rwa [heq_choose]
  rw [hbias_eq, hsum_eq]
  calc (1 / 2 : ℝ) * (1 - (2 * m + t : ℝ) / n) ^ t
      ≤ (1 / 2 : ℝ) * ((D.choose t : ℝ) / (n.choose t : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by norm_num)
    _ = ((1 / 2 : ℝ) * (D.choose t : ℝ)) / (n.choose t : ℝ) := by ring
    _ ≤ (T 0 - T 1) / (n.choose t : ℝ) := div_le_div_of_nonneg_right hhalf_T0 hNpos.le
    _ ≤ (∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ k * T k) / (n.choose t : ℝ) :=
        div_le_div_of_nonneg_right halt hNpos.le

/-! ### Birthday bound (`lem: birthday_bound`) and rejection sampling SD
(`fact: rejection_sample_SD`) -/

/-- **Lemma 2.7 (`lem: birthday_bound`, `prelims.tex:47-51`)**: for `Q` independent uniform samples
from a finite nonempty domain `α`, the probability of a collision is at most `Q² / |α|`. -/
theorem birthday_bound {α : Type*} [Fintype α] [Nonempty α] (Q : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) Q).toOuterMeasure
      {x | ¬ Function.Injective x}).toReal ≤
      (Q : ℝ) ^ 2 / (Fintype.card α : ℝ) := by
  have h1 := Cslib.Probability.PMF.iid_not_injective_le_of_mass_le
    (Cslib.Probability.PMF.uniformOfFintype α) Q
    (bound := ((Fintype.card α : ℝ)⁻¹)) (fun a => by
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast])
  refine h1.trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hnat : Q.choose 2 ≤ Q ^ 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (by nlinarith [Nat.sub_le Q 1])
  exact_mod_cast hnat

/-- **Fact 2.9 (`fact: rejection_sample_SD`, `prelims.tex:58-61`)**: if `B ⊆ A` is nonempty, the
statistical distance between `Unif(A)` and `Unif(B)` equals `1 - |B| / |A|`. -/
theorem rejection_sample_sd {α : Type*} [Fintype α] [Nonempty α]
    (B : Finset α) (hB : B.Nonempty) :
    dist (Cslib.Probability.PMF.uniformOfFintype α)
        (Cslib.Probability.PMF.uniformOfFinset B hB) =
      1 - (B.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have hevent : ∃ a ∈ (B : Set α), a ∈ (Cslib.Probability.PMF.uniformOfFintype α).support := by
    rcases hB with ⟨a, ha⟩
    exact ⟨a, ha, by simp [Cslib.Probability.PMF.uniformOfFintype_apply]⟩
  have hfilt : (Cslib.Probability.PMF.uniformOfFintype α).filter (B : Set α) hevent =
      Cslib.Probability.PMF.uniformOfFinset B hB := by
    ext a
    simp only [PMF.filter_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
    have hmeas : ∑' a', (B : Set α).indicator (Cslib.Probability.PMF.uniformOfFintype α) a' =
        (B.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
      rw [← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_finset]
      simp [Cslib.Probability.PMF.uniformOfFintype_apply, div_eq_mul_inv]
    rw [hmeas]
    have hN0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hNtop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    by_cases ha : a ∈ B
    · simp only [Finset.mem_coe, ha, Set.indicator_of_mem, ↓reduceIte,
        Cslib.Probability.PMF.uniformOfFintype_apply]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by exact_mod_cast hB.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), inv_inv, mul_comm ((B.card : ℝ≥0∞)⁻¹), ← mul_assoc,
        ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
    · simp [ha]
  rw [← hfilt,
    Cslib.Probability.PMF.dist_filter (Cslib.Probability.PMF.uniformOfFintype α) (B : Set α) hevent]
  have hset : ((B : Set α)ᶜ) = ((Finset.univ \ B : Finset α) : Set α) := by ext a; simp
  rw [hset, PMF.toOuterMeasure_apply_finset]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_sub (Finset.card_le_univ B), sub_mul,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ) ≠ 0),
    div_eq_mul_inv]

end Papers.arxiv_2409_07580
