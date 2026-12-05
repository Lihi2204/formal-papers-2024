module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Noisy Quantum Fourier Sampling and Agnostic Parity Learning

This module sets up the Boolean-function, Fourier-analytic, agnostic parity loss, and
independent bit-flip noise channel definitions for arXiv:2411.09210 (*Classical Verification
of Quantum Learning Advantages with Noises* by Yinghao Ma, Jiaxi Su, and Dong-Ling Deng).

## Main definitions

* `Papers.arxiv_2411_09210.supportEquiv`: equivalence between `Cslib.BitString n` and
  `Finset (Fin n)`.
* `Papers.arxiv_2411_09210.parityFn`: parity hypothesis `x ↦ s · x mod 2`.
* `Papers.arxiv_2411_09210.signOfBool`, `Papers.arxiv_2411_09210.chiBit`,
  `Papers.arxiv_2411_09210.fourierHat`: `±1` encoding `g(x) = 1 - 2 f(x)`, parity character
  `χ_s(x) = (-1)^{s · x}`, and Fourier coefficient `ĝ(s)`.
* `Papers.arxiv_2411_09210.qfsDist`: noise-free QFS distribution `p₀(s) = |ĝ(s)|²`.
* `Papers.arxiv_2411_09210.parityLoss`, `Papers.arxiv_2411_09210.optParityLoss`: uniform
  agnostic loss `L_f(h)` and optimal parity loss `min_s L_f(s · x)`.
* `Papers.arxiv_2411_09210.bitFlipVec`, `Papers.arxiv_2411_09210.bitFlipNoiseDist`:
  independent bit-flip noise channel `p_η` (Eq. (3)).
* `Papers.arxiv_2411_09210.heavySet`, `Papers.arxiv_2411_09210.IsFourierGranular`: heavy
  Fourier support `{s | p₀(s) ≥ θ}` and `τ`-granularity promise.
* `Papers.arxiv_2411_09210.prefixBits`, `Papers.arxiv_2411_09210.prefixMarginal`: prefix
  projection and marginal distribution `p_m`.

## Main results

* `Papers.arxiv_2411_09210.parityLoss_parityFn`: `L_f(s · x) = (1 - ĝ(s)) / 2`.
* `Papers.arxiv_2411_09210.bitFlipNoiseDist_apply_toReal`: closed-form Hamming-distance
  expression for `p_η(s)` (Eq. (3)).
* `Papers.arxiv_2411_09210.bitFlipNoiseDist_prefixMarginal`: prefix marginal commutes with
  independent bit-flip noise.
* `Papers.arxiv_2411_09210.IsFourierGranular.le_one`: any `τ`-granular Boolean function
  satisfies `τ ≤ 1`.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Bit strings, parities, and Fourier coefficients -/

/-- The support of a bit string `s : BitString n` as a `Finset (Fin n)`. -/
def supportFinset {n : ℕ} (s : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i => s i = true

/-- The indicator bit string of a `Finset (Fin n)`. -/
def ofFinset {n : ℕ} (S : Finset (Fin n)) : BitString n :=
  fun i => decide (i ∈ S)

@[simp]
theorem mem_supportFinset {n : ℕ} (s : BitString n) (i : Fin n) :
    i ∈ supportFinset s ↔ s i = true := by
  simp [supportFinset]

@[simp]
theorem ofFinset_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    ofFinset S i = decide (i ∈ S) := by
  rfl

/-- Canonical equivalence between `BitString n` and `Finset (Fin n)`. -/
def supportEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := supportFinset
  invFun := ofFinset
  left_inv s := by
    funext i
    simp [supportFinset, ofFinset]
  right_inv S := by
    ext i
    simp [supportFinset, ofFinset]

@[simp]
theorem supportEquiv_apply {n : ℕ} (s : BitString n) :
    supportEquiv n s = supportFinset s := by
  rfl

@[simp]
theorem supportEquiv_symm_apply {n : ℕ} (S : Finset (Fin n)) :
    (supportEquiv n).symm S = ofFinset S := by
  rfl

@[simp]
theorem supportFinset_zero {n : ℕ} : supportFinset (0 : BitString n) = ∅ := by
  ext i
  simp [supportFinset, Bool.zero_eq_false]

/-- The parity function `x ↦ s · x mod 2` as a Boolean function on `n` bits. -/
def parityFn {n : ℕ} (s : BitString n) : BooleanFunction n :=
  parityOn (supportFinset s)

/-- The `±1` sign encoding `g(x) = 1 - 2 f(x)` of a Boolean function `f`. -/
def signOfBool {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℝ :=
  signVal (f x)

theorem signOfBool_eq_one_sub_two_mul {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    signOfBool f x = 1 - 2 * bitVal ℝ (f x) :=
  signVal_eq_one_sub_two_mul_bitVal (f x)

@[simp]
theorem abs_signOfBool {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    |signOfBool f x| = 1 :=
  abs_signVal (f x)

/-- The parity character `χ_s(x) = (-1)^{s · x}` indexed by a bit string `s : BitString n`. -/
def chiBit {n : ℕ} (s x : BitString n) : ℝ :=
  chi ℝ (supportFinset s) x

theorem chiBit_eq_signVal_parityFn {n : ℕ} (s x : BitString n) :
    chiBit s x = signVal (parityFn s x) :=
  chi_eq_signVal_parityOn (supportFinset s) x

@[simp]
theorem abs_chiBit {n : ℕ} (s x : BitString n) : |chiBit s x| = 1 :=
  abs_chi (supportFinset s) x

theorem chiBit_eq_neg_one_pow {n : ℕ} (s x : BitString n) :
    chiBit s x = (-1 : ℝ) ^ (parityFn s x).toNat :=
  chi_eq_neg_one_pow_parityOn (supportFinset s) x

theorem chiBit_eq_prod_univ {n : ℕ} (s x : BitString n) :
    chiBit s x = ∏ i : Fin n, if s i = true then (-1 : ℝ) ^ (x i).toNat else 1 := by
  have h := chi_eq_prod_univ (R := ℝ) (supportFinset s) x
  simpa [chiBit, mem_supportFinset] using h

/-- The Fourier coefficient `ĝ(s) = 2⁻ⁿ ∑_x g(x) χ_s(x)` indexed by `s : BitString n`. -/
noncomputable def fourierHat {n : ℕ} (f : BooleanFunction n) (s : BitString n) : ℝ :=
  fourierCoeff (signOfBool f) (supportFinset s)

theorem fourierHat_eq_expect {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    fourierHat f s = 𝔼 x : BitString n, signOfBool f x * chiBit s x := by
  rfl

theorem fourierHat_eq_sum {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    fourierHat f s = (∑ x : BitString n, signOfBool f x * chiBit s x) / 2 ^ n := by
  simpa [fourierHat, chiBit, Fintype.card_fin] using
    fourierCoeff_eq_sum (signOfBool f) (supportFinset s)

/-- Parseval's identity for `fourierHat`: `∑_s ĝ(s)² = 1`. -/
theorem sum_fourierHat_sq {n : ℕ} (f : BooleanFunction n) :
    ∑ s : BitString n, fourierHat f s ^ 2 = 1 := by
  have h := Fintype.sum_equiv (supportEquiv n)
    (fun s : BitString n => fourierHat f s ^ 2)
    (fun S : Finset (Fin n) => fourierCoeff (signOfBool f) S ^ 2)
    (fun s => rfl)
  rw [h]
  exact sum_fourierCoeff_sq_signVal f

theorem abs_fourierHat_le_one {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    |fourierHat f s| ≤ 1 :=
  abs_fourierCoeff_signVal_le_one f (supportFinset s)

theorem fourierHat_sq_le_one {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    fourierHat f s ^ 2 ≤ 1 :=
  fourierCoeff_sq_signVal_le_one f (supportFinset s)

/-- The noise-free quantum Fourier sampling distribution `p₀(s) = |ĝ(s)|²`. -/
noncomputable def qfsDist {n : ℕ} (f : BooleanFunction n) : PMF (BitString n) :=
  PMF.ofFintype (fun s => ENNReal.ofReal (fourierHat f s ^ 2)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), sum_fourierHat_sq,
      ENNReal.ofReal_one]

@[simp]
theorem qfsDist_apply {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    qfsDist f s = ENNReal.ofReal (fourierHat f s ^ 2) := by
  rfl

theorem qfsDist_apply_toReal {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    (qfsDist f s).toReal = fourierHat f s ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

/-! ### Uniform agnostic parity loss -/

/-- The uniform-distribution loss `L_f(h) = Pr_{x ~ U_n}[h(x) ≠ f(x)]`. -/
noncomputable def parityLoss {n : ℕ} (f h : BooleanFunction n) : ℝ :=
  ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {x | h x ≠ f x}).toReal

theorem parityLoss_eq_hammingDist {n : ℕ} (f h : BooleanFunction n) :
    parityLoss f h = (hammingDist f h : ℝ) / 2 ^ n := by
  classical
  rw [parityLoss, Probability.PMF.toOuterMeasure_apply_toReal]
  have hcard : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have hunif : ∀ x : BitString n,
      (PMF.uniformOfFintype (BitString n) x).toReal = (1 : ℝ) / 2 ^ n := by
    intro x
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, one_div]
  simp only [hunif]
  have hsum :
      (∑ x : BitString n, if h x ≠ f x then (1 : ℝ) / 2 ^ n else 0) =
        ((Finset.univ.filter fun x : BitString n => f x ≠ h x).card : ℝ) / 2 ^ n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one_div]
    congr 2
    refine congrArg Finset.card ?_
    ext x
    simp [ne_comm]
  simpa [hammingDist] using hsum

/-- Key identity (`main.tex:215`): `L_f(s · x) = (1 - ĝ(s)) / 2`. -/
theorem parityLoss_parityFn {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    parityLoss f (parityFn s) = (1 - fourierHat f s) / 2 := by
  rw [parityLoss_eq_hammingDist]
  have h := fourierCoeff_signVal f (supportFinset s)
  change fourierHat f s = 1 - 2 * (hammingDist f (parityFn s) : ℝ) / 2 ^ Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  have hmul : 2 * (hammingDist f (parityFn s) : ℝ) / 2 ^ n =
      2 * ((hammingDist f (parityFn s) : ℝ) / 2 ^ n) := by ring
  rw [hmul] at h
  linarith

/-- The optimal parity loss `min_{s ∈ {0,1}ⁿ} L_f(s · x)`. -/
noncomputable def optParityLoss {n : ℕ} (f : BooleanFunction n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun s : BitString n => parityLoss f (parityFn s)

theorem optParityLoss_le {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    optParityLoss f ≤ parityLoss f (parityFn s) :=
  Finset.inf'_le _ (Finset.mem_univ s)

theorem exists_parityLoss_eq_optParityLoss {n : ℕ} (f : BooleanFunction n) :
    ∃ s : BitString n, parityLoss f (parityFn s) = optParityLoss f := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : BitString n => parityLoss f (parityFn s))
  exact ⟨s, hs.symm⟩

/-! ### Independent bit-flip noise channel (Eq. (3)) -/

/-- Single-bit Bernoulli(`η`) distribution (`true` with probability `η`, `false` with `1 - η`). -/
noncomputable def bernBoolPMF (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal η else ENNReal.ofReal (1 - η)) <| by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hη₀ (sub_nonneg.mpr hη₁)]
    simp

@[simp]
theorem bernBoolPMF_true {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    bernBoolPMF η hη₀ hη₁ true = ENNReal.ofReal η := by
  rfl

@[simp]
theorem bernBoolPMF_false {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    bernBoolPMF η hη₀ hη₁ false = ENNReal.ofReal (1 - η) := by
  rfl

theorem bernBoolPMF_toReal_true {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (bernBoolPMF η hη₀ hη₁ true).toReal = η :=
  ENNReal.toReal_ofReal hη₀

theorem bernBoolPMF_toReal_false {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (bernBoolPMF η hη₀ hη₁ false).toReal = 1 - η :=
  ENNReal.toReal_ofReal (sub_nonneg.mpr hη₁)

/-- Independent bit-flip noise vector on `n` qubits: each bit flips independently with
probability `η`. -/
noncomputable def bitFlipVec (n : ℕ) (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) : PMF (BitString n) :=
  Probability.PMF.pi fun _ : Fin n => bernBoolPMF η hη₀ hη₁

theorem bitFlipVec_apply {n : ℕ} {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (e : BitString n) :
    bitFlipVec n η hη₀ hη₁ e = ∏ i : Fin n, bernBoolPMF η hη₀ hη₁ (e i) := by
  rw [bitFlipVec, Probability.PMF.pi_apply]

/-- Hamming weight `|{i | e i = true}|` of a bit string. -/
def hammingWeight {n : ℕ} (e : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => e i = true).card

theorem card_supportFinset_eq_hammingWeight {n : ℕ} (e : BitString n) :
    (supportFinset e).card = hammingWeight e := by
  rfl

theorem hammingWeight_eq_hammingDist_zero {n : ℕ} (e : BitString n) :
    hammingWeight e = hammingDist e 0 := by
  simp [hammingWeight, hammingDist, Bool.zero_eq_false]

theorem hammingWeight_zero (n : ℕ) : hammingWeight (0 : BitString n) = 0 := by
  simp [hammingWeight, Bool.zero_eq_false]

theorem hammingWeight_le {n : ℕ} (e : BitString n) : hammingWeight e ≤ n := by
  rw [← card_supportFinset_eq_hammingWeight]
  simpa [Fintype.card_fin] using Finset.card_le_univ (supportFinset e)

theorem hammingDist_add_eq_hammingWeight {n : ℕ} (s s' : BitString n) :
    hammingDist s s' = hammingWeight (s + s') := by
  simp only [hammingDist, hammingWeight]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Bool.add_eq_xor]
  cases s i <;> cases s' i <;> decide

theorem bitFlipVec_apply_toReal {n : ℕ} {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (e : BitString n) :
    (bitFlipVec n η hη₀ hη₁ e).toReal =
      η ^ hammingWeight e * (1 - η) ^ (n - hammingWeight e) := by
  rw [bitFlipVec, Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have h1 : ∀ i : Fin n,
      (bernBoolPMF η hη₀ hη₁ (e i)).toReal = if e i = true then η else 1 - η := by
    intro i
    cases e i
    · simp [hη₁]
    · simp [hη₀]
  simp only [h1]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcompl : (Finset.univ.filter fun i : Fin n => ¬e i = true).card = n - hammingWeight e := by
    have hsum : hammingWeight e + (Finset.univ.filter fun i : Fin n => ¬e i = true).card = n := by
      simpa [hammingWeight, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun i => e i = true)
    omega
  rw [hcompl]
  rfl

/-- Noisy distribution `p_η` obtained by passing `p₀` through the independent bit-flip channel
with flip probability `η` (Eq. (3)). -/
noncomputable def bitFlipNoiseDist {n : ℕ} (p₀ : PMF (BitString n))
    (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) : PMF (BitString n) :=
  p₀.bind fun s' => (bitFlipVec n η hη₀ hη₁).map fun e => s' + e

/-- Closed-form Hamming-distance formula for `p_η(s)` (Eq. (3) in `main.tex:155`). -/
theorem bitFlipNoiseDist_apply_toReal {n : ℕ} (p₀ : PMF (BitString n))
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (s : BitString n) :
    (bitFlipNoiseDist p₀ η hη₀ hη₁ s).toReal =
      ∑ s' : BitString n,
        η ^ hammingDist s s' * (1 - η) ^ (n - hammingDist s s') * (p₀ s').toReal := by
  classical
  rw [bitFlipNoiseDist, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum
      (fun s' _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
  have huniq :
      (∑ e : BitString n, if s = s' + e then bitFlipVec n η hη₀ hη₁ e else 0) =
        bitFlipVec n η hη₀ hη₁ (s + s') := by
    rw [Finset.sum_eq_single (s + s')]
    · have hadd : s' + (s + s') = s := by
        funext i
        simp only [Pi.add_apply, Bool.add_eq_xor]
        cases s i <;> cases s' i <;> decide
      simp [hadd]
    · intro e _ he
      have hne : s ≠ s' + e := by
        intro hEq
        apply he
        funext i
        have hi := congrFun hEq i
        simp only [Pi.add_apply, Bool.add_eq_xor] at hi ⊢
        rw [hi]
        cases s' i <;> cases e i <;> decide
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcongr :
      (∑ b : BitString n, @ite ℝ≥0∞ (s = s' + b) (Classical.propDecidable _)
        (bitFlipVec n η hη₀ hη₁ b) 0) =
        bitFlipVec n η hη₀ hη₁ (s + s') := by
    refine (Finset.sum_congr rfl fun e _ => ?_).trans huniq
    by_cases h : s = s' + e <;> simp [h]
  rw [hcongr, bitFlipVec_apply_toReal hη₀ hη₁, ← hammingDist_add_eq_hammingWeight, mul_comm]

/-! ### Heavy Fourier support, `τ`-granularity, and prefix marginals -/

/-- The set `H = {s ∈ {0,1}ⁿ | p₀(s) ≥ θ}` of heavy elements of `p₀`. -/
noncomputable def heavySet {n : ℕ} (p₀ : PMF (BitString n)) (θ : ℝ) : Finset (BitString n) :=
  by
    classical
    exact Finset.univ.filter fun s => θ ≤ (p₀ s).toReal

theorem mem_heavySet_iff {n : ℕ} (p₀ : PMF (BitString n)) (θ : ℝ) (s : BitString n) :
    s ∈ heavySet p₀ θ ↔ θ ≤ (p₀ s).toReal := by
  classical
  simp [heavySet]

/-- The cardinality of `heavySet p₀ θ` is at most `1 / θ` (and `⌊1 / θ⌋`). -/
theorem card_heavySet_le {n : ℕ} (p₀ : PMF (BitString n)) {θ : ℝ} (hθ : 0 < θ) :
    ((heavySet p₀ θ).card : ℝ) ≤ 1 / θ := by
  have hsum : ∑ s ∈ heavySet p₀ θ, (p₀ s).toReal ≤ 1 := by
    calc
      ∑ s ∈ heavySet p₀ θ, (p₀ s).toReal ≤ ∑ s : BitString n, (p₀ s).toReal :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
      _ = 1 := Probability.PMF.sum_toReal p₀
  have hlow : ((heavySet p₀ θ).card : ℝ) * θ ≤ ∑ s ∈ heavySet p₀ θ, (p₀ s).toReal := by
    calc
      ((heavySet p₀ θ).card : ℝ) * θ = ∑ _s ∈ heavySet p₀ θ, θ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ heavySet p₀ θ, (p₀ s).toReal :=
        Finset.sum_le_sum fun s hs => (mem_heavySet_iff p₀ θ s).mp hs
  rw [le_div_iff₀ hθ]
  linarith

/-- The Fourier granularity promise from `main.tex:225`: every non-zero Fourier coefficient of
`g = 1 - 2f` has magnitude at least `τ`. -/
def IsFourierGranular {n : ℕ} (f : BooleanFunction n) (τ : ℝ) : Prop :=
  ∀ s : BitString n, fourierHat f s = 0 ∨ τ ≤ |fourierHat f s|

theorem isFourierGranular_iff {n : ℕ} (f : BooleanFunction n) (τ : ℝ) :
    IsFourierGranular f τ ↔ ∀ s : BitString n, fourierHat f s = 0 ∨ τ ≤ |fourierHat f s| :=
  Iff.rfl

/-- Every `τ`-granular Boolean function automatically satisfies `τ ≤ 1`. -/
theorem IsFourierGranular.le_one {n : ℕ} {f : BooleanFunction n} {τ : ℝ}
    (hf : IsFourierGranular f τ) : τ ≤ 1 := by
  by_contra h
  push Not at h
  have hzero : ∀ s : BitString n, fourierHat f s = 0 := by
    intro s
    rcases hf s with h0 | hτ
    · exact h0
    · linarith [abs_fourierHat_le_one f s]
  have hsum := sum_fourierHat_sq f
  simp [hzero] at hsum

theorem heavySet_qfsDist_eq_support {n : ℕ} {f : BooleanFunction n} {τ : ℝ}
    (hτ : 0 < τ) (hf : IsFourierGranular f τ) (s : BitString n) :
    s ∈ heavySet (qfsDist f) (τ ^ 2) ↔ fourierHat f s ≠ 0 := by
  rw [mem_heavySet_iff, qfsDist_apply_toReal]
  constructor
  · intro h h0
    rw [h0] at h
    nlinarith
  · intro hne
    rcases hf s with h0 | hτs
    · exact absurd h0 hne
    · have : τ ^ 2 ≤ |fourierHat f s| ^ 2 := by nlinarith
      simpa [sq_abs] using this

/-- Projection of an `n`-bit string onto its first `m` bits (`m ≤ n`). -/
def prefixBits {n m : ℕ} (hm : m ≤ n) (x : BitString n) : BitString m :=
  fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

/-- The marginal distribution `p_m` of `p₀` on the first `m` bits. -/
noncomputable def prefixMarginal {n m : ℕ} (p₀ : PMF (BitString n)) (hm : m ≤ n) :
    PMF (BitString m) :=
  p₀.map (prefixBits hm)

theorem prefixMarginal_eq_map {n m : ℕ} (p₀ : PMF (BitString n)) (hm : m ≤ n) :
    prefixMarginal p₀ hm = p₀.map (prefixBits hm) := by
  rfl

theorem prefixMarginal_refl {n : ℕ} (p₀ : PMF (BitString n)) :
    prefixMarginal p₀ (le_refl n) = p₀ := by
  rw [prefixMarginal]
  have hfun : prefixBits (le_refl n) = id := by funext x i; rfl
  rw [hfun, PMF.map_id]

theorem prefixBits_add {n m : ℕ} (hm : m ≤ n) (x y : BitString n) :
    prefixBits hm (x + y) = prefixBits hm x + prefixBits hm y := by
  funext i
  rfl

/-- Restricting an independent bit-flip vector on `n` bits to its first `m` bits yields an
independent bit-flip vector on `m` bits. -/
theorem bitFlipVec_map_prefixBits {n m : ℕ} (hm : m ≤ n)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    (bitFlipVec n η hη₀ hη₁).map (prefixBits hm) = bitFlipVec m η hη₀ hη₁ := by
  classical
  ext v
  let hsplit : (Fin n) ≃ (Fin m) ⊕ Fin (n - m) :=
    (finCongr (Nat.add_sub_of_le hm).symm).trans finSumFinEquiv.symm
  have hsplit_inl : ∀ i : Fin m, hsplit.symm (Sum.inl i) = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by
    intro i
    ext
    simp [hsplit]
  rw [PMF.map_apply, tsum_fintype, bitFlipVec, bitFlipVec, Probability.PMF.pi_apply]
  have hterm : ∀ e : BitString n,
      (if v = prefixBits hm e then Probability.PMF.pi (fun _ : Fin n => bernBoolPMF η hη₀ hη₁) e
        else 0) =
      if (fun i : Fin m => e (hsplit.symm (Sum.inl i))) = v then
        (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inl i)))) *
        (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inr j))))
      else 0 := by
    intro e
    have heq : (v = prefixBits hm e) ↔ (fun i : Fin m => e (hsplit.symm (Sum.inl i))) = v := by
      constructor <;> intro h
      · funext i
        rw [hsplit_inl i]
        exact (congrFun h i).symm
      · funext i
        simpa [prefixBits, hsplit_inl i] using (congrFun h i).symm
    rw [Probability.PMF.pi_apply]
    have hprod :
        (∏ k : Fin n, bernBoolPMF η hη₀ hη₁ (e k)) =
          (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inl i)))) *
          (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inr j)))) := by
      rw [← Fintype.prod_equiv hsplit.symm _ (fun k => bernBoolPMF η hη₀ hη₁ (e k)) (fun _ => rfl),
        Fintype.prod_sum_type]
    by_cases hv : v = prefixBits hm e
    · simp only [hv, ite_true, heq.mp hv, hprod]
    · simp only [hv, ite_false, mt heq.mpr hv]
  have hsum_congr :
      (∑ b : BitString n, @ite ℝ≥0∞ (v = prefixBits hm b) (Classical.propDecidable _)
        (Probability.PMF.pi (fun _ : Fin n => bernBoolPMF η hη₀ hη₁) b) 0) =
      ∑ e : BitString n,
        if (fun i : Fin m => e (hsplit.symm (Sum.inl i))) = v then
          (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inl i)))) *
          (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inr j))))
        else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Eq.trans ?_ (hterm e)
    by_cases h : v = prefixBits hm e <;> simp [h]
  rw [hsum_congr]
  let equivPi : (BitString n) ≃ (BitString m × BitString (n - m)) :=
    { toFun := fun e =>
        (fun i => e (hsplit.symm (Sum.inl i)), fun j => e (hsplit.symm (Sum.inr j)))
      invFun := fun p k => Sum.elim p.1 p.2 (hsplit k)
      left_inv := fun e => by
        funext k
        cases hk : hsplit k with
        | inl i =>
          have : hsplit.symm (Sum.inl i) = k := by rw [← hk, Equiv.symm_apply_apply]
          simp [hk, this]
        | inr j =>
          have : hsplit.symm (Sum.inr j) = k := by rw [← hk, Equiv.symm_apply_apply]
          simp [hk, this]
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp) (funext fun j => by simp) }
  rw [← Fintype.sum_equiv equivPi.symm
    (fun p : BitString m × BitString (n - m) =>
      if p.1 = v then
        (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (p.1 i)) *
        (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (p.2 j))
      else 0)
    (fun e =>
      if (fun i : Fin m => e (hsplit.symm (Sum.inl i))) = v then
        (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inl i)))) *
        (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (e (hsplit.symm (Sum.inr j))))
      else 0)
    (fun p => by simp [equivPi])]
  rw [Fintype.sum_prod_type]
  have hsum_v :
      (∑ x : BitString m, ∑ y : BitString (n - m),
        if x = v then
          (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (x i)) *
          (∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (y j))
        else 0) =
      (∏ i : Fin m, bernBoolPMF η hη₀ hη₁ (v i)) *
        ∑ w : BitString (n - m), ∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (w j) := by
    rw [Finset.sum_eq_single v]
    · simp [Finset.mul_sum]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_v]
  have hrest :
      (∑ w : BitString (n - m), ∏ j : Fin (n - m), bernBoolPMF η hη₀ hη₁ (w j)) = 1 := by
    have hpi := (Probability.PMF.pi (fun _ : Fin (n - m) => bernBoolPMF η hη₀ hη₁)).tsum_coe
    rw [tsum_fintype] at hpi
    simpa [Probability.PMF.pi_apply] using hpi
  rw [hrest, mul_one]

/-- The prefix marginal commutes with the independent bit-flip noise channel. -/
theorem bitFlipNoiseDist_prefixMarginal {n m : ℕ} (p₀ : PMF (BitString n)) (hm : m ≤ n)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    prefixMarginal (bitFlipNoiseDist p₀ η hη₀ hη₁) hm =
      bitFlipNoiseDist (prefixMarginal p₀ hm) η hη₀ hη₁ := by
  simp only [prefixMarginal, bitFlipNoiseDist, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  congr 1
  funext s'
  dsimp only [Function.comp_apply]
  rw [← bitFlipVec_map_prefixBits hm hη₀ hη₁, PMF.map_comp]
  rfl

/-- Extending a prefix `s : BitString m` by one bit `b : Bool`. -/
def snocBit {m : ℕ} (s : BitString m) (b : Bool) : BitString (m + 1) :=
  Fin.snoc s b

@[simp]
theorem snocBit_last {m : ℕ} (s : BitString m) (b : Bool) :
    snocBit s b (Fin.last m) = b := by
  simp [snocBit]

@[simp]
theorem snocBit_castSucc {m : ℕ} (s : BitString m) (b : Bool) (i : Fin m) :
    snocBit s b i.castSucc = s i := by
  simp [snocBit]

theorem prefixBits_le_succ_snocBit {m : ℕ} (s : BitString m) (b : Bool) :
    prefixBits (Nat.le_succ m) (snocBit s b) = s := by
  funext i
  simp [prefixBits, snocBit, Fin.snoc]

theorem snocBit_prefixBits_last {m : ℕ} (s : BitString (m + 1)) :
    snocBit (prefixBits (Nat.le_succ m) s) (s (Fin.last m)) = s := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocBit, Fin.snoc]
  · intro j
    simp [snocBit, prefixBits, Fin.snoc]
    rfl

/-- Extension of a candidate prefix set `L ⊆ {0,1}^m` to `L × {0,1} ⊆ {0,1}^{m+1}`. -/
def extendFinset {m : ℕ} (L : Finset (BitString m)) : Finset (BitString (m + 1)) :=
  L.biUnion fun s => {snocBit s false, snocBit s true}

theorem mem_extendFinset_iff {m : ℕ} (L : Finset (BitString m)) (s : BitString (m + 1)) :
    s ∈ extendFinset L ↔ prefixBits (Nat.le_succ m) s ∈ L := by
  simp only [extendFinset, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl | rfl⟩ <;> simpa [prefixBits_le_succ_snocBit] using hu
  · intro h
    refine ⟨prefixBits (Nat.le_succ m) s, h, ?_⟩
    cases hb : s (Fin.last m)
    · left; rw [← hb, snocBit_prefixBits_last]
    · right; rw [← hb, snocBit_prefixBits_last]

theorem card_extendFinset {m : ℕ} (L : Finset (BitString m)) :
    (extendFinset L).card = 2 * L.card := by
  rw [extendFinset, Finset.card_biUnion]
  · have hpair : ∀ s : BitString m, ({snocBit s false, snocBit s true} : Finset _).card = 2 := by
      intro s
      rw [Finset.card_pair]
      intro h
      have := congrFun h (Fin.last m)
      simp [snocBit, Fin.snoc] at this
    simp [hpair, mul_comm]
  · intro u _ v _ huv
    change Disjoint ({snocBit u false, snocBit u true} : Finset _) {snocBit v false, snocBit v true}
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    have hu : prefixBits (Nat.le_succ m) x = u := by
      rcases hxu with rfl | rfl <;> exact prefixBits_le_succ_snocBit u _
    have hv : prefixBits (Nat.le_succ m) x = v := by
      rcases hxv with rfl | rfl <;> exact prefixBits_le_succ_snocBit v _
    exact huv (hu.symm.trans hv)

/-- Heavy prefixes are closed under taking shorter prefixes: `H_{m+1} ⊆ extendFinset H_m`. -/
theorem heavySet_prefixMarginal_subset_extend {n m : ℕ} (p₀ : PMF (BitString n))
    (hm : m + 1 ≤ n) (θ : ℝ) :
    heavySet (prefixMarginal p₀ hm) θ ⊆
      extendFinset (heavySet (prefixMarginal p₀ (Nat.le_of_succ_le hm)) θ) := by
  intro s hs
  rw [mem_extendFinset_iff, mem_heavySet_iff]
  rw [mem_heavySet_iff] at hs
  refine hs.trans ?_
  have hle : prefixMarginal p₀ hm s ≤
      prefixMarginal p₀ (Nat.le_of_succ_le hm) (prefixBits (Nat.le_succ m) s) := by
    simp only [prefixMarginal, PMF.map_apply, tsum_fintype]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : s = prefixBits hm x
    · subst hx
      have hcomp : prefixBits (Nat.le_succ m) (prefixBits hm x) =
          prefixBits (Nat.le_of_succ_le hm) x := by
        funext i; rfl
      simp [hcomp]
    · simp [hx]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

end Papers.arxiv_2411_09210
