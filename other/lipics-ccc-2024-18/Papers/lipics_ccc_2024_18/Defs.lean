module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PaperLib.Combinatorics.BooleanFunction.FourierGrowth
public import PaperLib.Combinatorics.BooleanFunction.Symmetric
public import PaperLib.Combinatorics.Krawtchouk.RealPoly

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Pseudorandomness, Symmetry, Smoothing: I"

This module defines the shared finite-hypercube probabilistic, Fourier-analytic, noise-operator,
and shifted Krawtchouk carriers used throughout the formalization of Derksen, Ivanov, Lee, and
Viola (LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`) on top of canonical `Mathlib`,
`Cslib`, and `PaperLib` types (`Fin n → Bool`, `PMF`, `Cslib.BitString.signVal`,
`Cslib.chi`, `Cslib.fourierCoeff`, `PaperLib.BooleanFunction.biasedCoinWeight`,
`BooleanFunction.IsSymmetric`, `Krawtchouk.realEval`, and `Real.binEntropy`).
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-- Coordinate sum $1^\top x = \sum_{i=1}^n x_i \in \{-n, \dots, n\}$ for $x \in \{-1, 1\}^n$
encoded via `Fin n → Bool` with `signVal false = 1` and `signVal true = -1`. -/
@[expose]
def signSum {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, signVal (x i)

/-- Hamming weight (number of `true` / `-1` coordinates) of `x : Fin n → Bool`. -/
@[expose]
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin n ↦ x i = true).card

theorem signSum_eq_sub_two_mul_hammingWeight {n : ℕ} (x : Fin n → Bool) :
    signSum x = (n : ℝ) - 2 * (hammingWeight x : ℝ) := by
  unfold signSum hammingWeight
  have hpart :
      ∑ i : Fin n, signVal (x i) =
        ∑ i ∈ univ.filter (fun i : Fin n ↦ x i = true), signVal (x i) +
        ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬(x i = true)), signVal (x i) :=
    (Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n ↦ x i = true)
      (fun i ↦ signVal (x i))).symm
  rw [hpart]
  have h1 :
      ∑ i ∈ univ.filter (fun i : Fin n ↦ x i = true), signVal (x i) =
        -((univ.filter (fun i : Fin n ↦ x i = true)).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, signVal_true])]
    simp
  have h2 :
      ∑ i ∈ univ.filter (fun i : Fin n ↦ ¬(x i = true)), signVal (x i) =
        ((univ.filter (fun i : Fin n ↦ ¬(x i = true))).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by
      have hne : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      rw [hne, signVal_false])]
    simp
  have hcard :
      (univ.filter (fun i : Fin n ↦ x i = true)).card +
      (univ.filter (fun i : Fin n ↦ ¬(x i = true))).card = n := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (p := fun i ↦ x i = true)
  rw [h1, h2]
  have hcardR :
      ((univ.filter (fun i : Fin n ↦ x i = true)).card : ℝ) +
      ((univ.filter (fun i : Fin n ↦ ¬(x i = true))).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hcard
  linarith

theorem abs_signSum_le {n : ℕ} (x : Fin n → Bool) : |signSum x| ≤ (n : ℝ) := by
  unfold signSum
  calc |∑ i : Fin n, signVal (x i)|
      ≤ ∑ i : Fin n, |signVal (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ abs_signVal (x i)
    _ = (n : ℝ) := by simp

/-- Expectation $\mathbb{E}[f(D)]$ of a real-valued function under a finite-cube distribution
`D : PMF (Fin n → Bool)`. -/
@[expose]
def expect {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, (D x).toReal * f x

/-- Event probability $\Pr[P(D)]$ under `D : PMF (Fin n → Bool)`. -/
@[expose]
def prob {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop) [DecidablePred P] : ℝ :=
  expect D (fun x ↦ if P x then 1 else 0)

theorem sum_pmf_toReal {n : ℕ} (D : PMF (Fin n → Bool)) :
    ∑ x : Fin n → Bool, (D x).toReal = 1 := by
  have hsum : ∑ x : Fin n → Bool, D x = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact D.tsum_coe
  have hne : ∀ x : Fin n → Bool, D x ≠ ⊤ := fun x ↦ D.apply_ne_top x
  have := ENNReal.toReal_sum (s := (univ : Finset (Fin n → Bool))) (f := fun x ↦ D x)
    (fun x _ ↦ hne x)
  rw [hsum, ENNReal.toReal_one] at this
  exact this.symm

/-- Definition 5: the noise distribution $N_\rho$ on $\{-1, 1\}^n$ for $\rho \in [0, 1]$,
where each bit is independently $+1$ (`false`) with probability $(1+\rho)/2$ and $-1$ (`true`)
with probability $(1-\rho)/2$. -/
noncomputable def noisePMF (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (biasedCoinWeight ρ x)) <| by
    have hnn : ∀ x : Fin n → Bool, 0 ≤ biasedCoinWeight ρ x :=
      fun x ↦ biasedCoinWeight_nonneg (abs_le.mpr ⟨by linarith [hρ.1], hρ.2⟩) x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), sum_biasedCoinWeight_eq_one,
      ENNReal.ofReal_one]

theorem noisePMF_apply_toReal (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Bool) :
    (noisePMF n ρ hρ x).toReal = biasedCoinWeight ρ x := by
  have hnn : 0 ≤ biasedCoinWeight ρ x :=
    biasedCoinWeight_nonneg (abs_le.mpr ⟨by linarith [hρ.1], hρ.2⟩) x
  simp [noisePMF, ENNReal.toReal_ofReal hnn]

/-- Uniform distribution $U$ on $\{-1, 1\}^n$. -/
noncomputable def uniformPMF (n : ℕ) : PMF (Fin n → Bool) :=
  noisePMF n 0 ⟨le_refl 0, zero_le_one⟩

theorem uniformPMF_apply_toReal (n : ℕ) (x : Fin n → Bool) :
    (uniformPMF n x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
  rw [uniformPMF, noisePMF_apply_toReal, biasedCoinWeight_zero]
  simp

theorem expect_uniformPMF {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    expect (uniformPMF n) f = 𝔼 x : Fin n → Bool, f x := by
  unfold expect
  simp only [uniformPMF_apply_toReal, Finset.expect_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum, NNRat.smul_def]
  push_cast
  rfl

/-- A distribution $D$ on $\{-1, 1\}^n$ is $(\varepsilon, k)$-biased if
$|\mathbb{E}[D^S]| \le \varepsilon$ for every $S \subseteq [n]$ with $0 < |S| \le k$. -/
@[expose]
def IsEpsKBiased {n : ℕ} (D : PMF (Fin n → Bool)) (ε : ℝ) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → S.card ≤ k → |expect D (chi ℝ S)| ≤ ε

/-- A distribution $D$ is $k$-wise uniform if it is $(0, k)$-biased, i.e., $\mathbb{E}[D^S] = 0$
for all $0 < |S| \le k$. -/
@[expose]
def IsKWiseUniform {n : ℕ} (D : PMF (Fin n → Bool)) (k : ℕ) : Prop :=
  IsEpsKBiased D 0 k

/-- A distribution $D$ is $\varepsilon$-biased if it is $(\varepsilon, n)$-biased. -/
@[expose]
def IsEpsBiased {n : ℕ} (D : PMF (Fin n → Bool)) (ε : ℝ) : Prop :=
  IsEpsKBiased D ε n

/-- A distribution $D$ on $\{-1, 1\}^n$ is symmetric if its PMF is invariant under coordinate
permutations. -/
@[expose]
def IsSymmetricDist {n : ℕ} (D : PMF (Fin n → Bool)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), D (x ∘ σ) = D x

/-- Definition 1: a test $f : \{-1, 1\}^n \to [-1, 1]$ is $\delta$-fooled by $D$ if
$|\mathbb{E}[f(U)] - \mathbb{E}[f(D)]| \le \delta$. -/
@[expose]
def Fools {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) (δ : ℝ) : Prop :=
  |expect (uniformPMF n) f - expect D f| ≤ δ

/-- Total variation (statistical) distance $\frac{1}{2} \sum_x |D_1(x) - D_2(x)|$. -/
@[expose]
noncomputable def tvDist {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal|

/-- Coordinatewise product $D_1 \cdot D_2$ on $\{-1, 1\}^n$ (bitwise XOR on `Fin n → Bool`). -/
noncomputable def xorPMF {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) : PMF (Fin n → Bool) :=
  D₁.bind fun x ↦ D₂.map fun y ↦ x + y

/-- Noise smoothing operator $T_\rho f(x) = \mathbb{E}[f(x \cdot N_\rho)]$. -/
@[expose]
noncomputable def noiseOp {n : ℕ} (ρ : ℝ) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  biasedExpect ρ (fun y ↦ f (x + y))

/-- Conditional distribution $D \mid G$ on a nonempty-mass event $G \subseteq \{-1, 1\}^n$. -/
noncomputable def condPMF {n : ℕ} (D : PMF (Fin n → Bool)) (G : Finset (Fin n → Bool))
    (hG : 0 < prob D (· ∈ G)) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x ↦ if x ∈ G then ENNReal.ofReal ((D x).toReal / prob D (· ∈ G)) else 0) <| by
    have hnn : ∀ x : Fin n → Bool, 0 ≤ if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0 := by
      intro x; split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg (le_of_lt hG)
      · exact le_refl 0
    have hite : ∀ x : Fin n → Bool,
        (if x ∈ G then ENNReal.ofReal ((D x).toReal / prob D (· ∈ G)) else 0) =
        ENNReal.ofReal (if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) := by
      intro x; split_ifs <;> simp
    simp_rw [hite]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x)]
    have hsum : ∑ x : Fin n → Bool, (if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) = 1 := by
      have hprob : prob D (· ∈ G) = ∑ x : Fin n → Bool, if x ∈ G then (D x).toReal else 0 := by
        unfold prob expect
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ G <;> simp [hx]
      have hdiv :
          ∑ x : Fin n → Bool, (if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) =
            (∑ x : Fin n → Bool, if x ∈ G then (D x).toReal else 0) / prob D (· ∈ G) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      rw [hdiv, ← hprob, div_self (ne_of_gt hG)]
    rw [hsum, ENNReal.ofReal_one]

/-- Shifted Krawtchouk polynomial $\bar{K}(k, 1^\top x) = \sum_{|S| = k} x^S$. -/
@[expose]
def krawtchoukBar (n k : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x

/-- Normalized shifted Krawtchouk polynomial
$N\bar{K}(k, 1^\top x) = \bar{K}(k, 1^\top x) / \binom{n}{k}$. -/
@[expose]
noncomputable def normKrawtchoukBar (n k : ℕ) (x : Fin n → Bool) : ℝ :=
  krawtchoukBar n k x / (n.choose k : ℝ)

/-- Base-2 binary entropy $H(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$ built directly from
`Real.binEntropy`. -/
@[expose]
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definition 19: the unnormalized density function $D_\alpha : \{-1, 1\}^n \to \mathbb{R}$,
$D_\alpha(x) = 2^{-n}(1 + \alpha^k \binom{n}{2k}^{-1/2} \sum_{|S| = 2k} x^S)$. -/
@[expose]
noncomputable def distAlphaFn (n k : ℕ) (α : ℝ) (x : Fin n → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    (1 + α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x)

theorem chi_eq_prod_signVal {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi ℝ S x = ∏ i ∈ S, signVal (x i) := by
  simp only [chi]
  exact Finset.prod_congr rfl fun i _ ↦ by cases x i <;> simp [signVal]

theorem bool_add_self (a : Bool) : a + a = false := by
  cases a <;> decide

theorem signVal_add_bool (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  cases a <;> cases b <;>
    simp only [signVal_false, signVal_true] <;>
    first
    | (change signVal false = _; simp [signVal_false])
    | (change signVal true = _; simp [signVal_true])

/-- Core bridge connecting `krawtchoukBar n k x` to canonical `Krawtchouk.realEval`. -/
theorem krawtchoukBar_eq_choose_mul_realEval {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = (n.choose k : ℝ) * Krawtchouk.realEval n k (hammingWeight x : ℝ) := by
  let W : Finset (Fin n) := univ.filter fun i ↦ x i = true
  have hW : W.card = hammingWeight x := rfl
  have hWle : W.card ≤ n := by
    calc W.card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ W
      _ = n := by simp
  rw [Krawtchouk.realEval_at_nat (by omega : hammingWeight x ≤ n)]
  by_cases hkn : k ≤ n
  · have hpos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    unfold krawtchoukBar
    have hchi : ∀ S : Finset (Fin n), chi ℝ S x = (-1 : ℝ) ^ (S ∩ W).card := by
      intro S
      rw [chi_eq_prod_signVal]
      have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun i ↦ x i = true)
        (fun i ↦ signVal (x i))).symm
      rw [hsplit]
      have hA : ∏ i ∈ S.filter (fun i ↦ x i = true), signVal (x i) = (-1 : ℝ) ^ (S ∩ W).card := by
        have hfilt : S.filter (fun i ↦ x i = true) = S ∩ W := by
          ext i; simp [W]
        rw [hfilt, Finset.prod_congr rfl (fun i hi ↦ by
          have hx : x i = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
          rw [hx, signVal_true])]
        simp
      have hB : ∏ i ∈ S.filter (fun i ↦ ¬(x i = true)), signVal (x i) = 1 := by
        rw [Finset.prod_congr rfl (fun i hi ↦ by
          have hx : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
          rw [hx, signVal_false])]
        simp
      rw [hA, hB, mul_one]
    simp_rw [hchi]
    have hmaps : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
        (S ∩ W).card ∈ Finset.range (k + 1) := by
      intro S hS
      rw [Finset.mem_range]
      have hle : (S ∩ W).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      rw [(Finset.mem_powersetCard.mp hS).2] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
    congr 1
    have hcard_eq :
        (((univ : Finset (Fin n)).powersetCard k).filter fun S ↦ (S ∩ W).card = j).card =
          W.card.choose j * (n - W.card).choose (k - j) := by
      let f : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) := fun p ↦ p.1 ∪ p.2
      have hbij :
          (((univ : Finset (Fin n)).powersetCard k).filter fun S ↦ (S ∩ W).card = j) =
            (W.powersetCard j ×ˢ (univ \ W).powersetCard (k - j)).image f := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.mem_product, Prod.exists, f]
        constructor
        · rintro ⟨hSk, hSW⟩
          refine ⟨S ∩ W, S \ W, ⟨⟨Finset.inter_subset_right, hSW⟩, ?_, ?_⟩, ?_⟩
          · intro a ha; simp [(Finset.mem_sdiff.mp ha).2]
          · have := Finset.card_inter_add_card_sdiff S W
            omega
          · ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        · rintro ⟨A, B, ⟨⟨hAW, hAj⟩, ⟨hBW, hBkj⟩⟩, rfl⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro a haA haB
            exact (Finset.mem_sdiff.mp (hBW haB)).2 (hAW haA)
          have hinter : (A ∪ B) ∩ W = A := by
            ext a
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨haA | haB, haW⟩
              · exact haA
              · exact absurd haW (Finset.mem_sdiff.mp (hBW haB)).2
            · intro haA; exact ⟨Or.inl haA, hAW haA⟩
          have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          refine ⟨?_, by rw [hinter, hAj]⟩
          rw [Finset.card_union_of_disjoint hdisj, hAj, hBkj]
          omega
      rw [hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin]
      · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
        have heq' : A₁ ∪ B₁ = A₂ ∪ B₂ := heq
        have hA₁ : (A₁ ∪ B₁) ∩ W = A₁ := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hw⟩; · exact ha
            · exact absurd hw (Finset.mem_sdiff.mp (h₁.2.1 hb)).2
          · intro ha; exact ⟨Or.inl ha, h₁.1.1 ha⟩
        have hA₂ : (A₂ ∪ B₂) ∩ W = A₂ := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hw⟩; · exact ha
            · exact absurd hw (Finset.mem_sdiff.mp (h₂.2.1 hb)).2
          · intro ha; exact ⟨Or.inl ha, h₂.1.1 ha⟩
        have hB₁ : (A₁ ∪ B₁) \ W = B₁ := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hw⟩; · exact absurd (h₁.1.1 ha) hw
            · exact hb
          · intro hb; exact ⟨Or.inr hb, (Finset.mem_sdiff.mp (h₁.2.1 hb)).2⟩
        have hB₂ : (A₂ ∪ B₂) \ W = B₂ := by
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hw⟩; · exact absurd (h₂.1.1 ha) hw
            · exact hb
          · intro hb; exact ⟨Or.inr hb, (Finset.mem_sdiff.mp (h₂.2.1 hb)).2⟩
        have hAeq : A₁ = A₂ := by rw [← hA₁, ← hA₂, heq']
        have hBeq : B₁ = B₂ := by rw [← hB₁, ← hB₂, heq']
        exact Prod.ext hAeq hBeq
    rw [hcard_eq, hW]
    push_cast
    rfl
  · push Not at hkn
    have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt hkn
    have hpow : (univ : Finset (Fin n)).powersetCard k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hcard := (Finset.mem_powersetCard.mp hS).2
      omega
    simp [krawtchoukBar, hch, hpow]

theorem expect_add {n : ℕ} (D : PMF (Fin n → Bool)) (f g : (Fin n → Bool) → ℝ) :
    expect D (fun x ↦ f x + g x) = expect D f + expect D g := by
  unfold expect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

theorem expect_sub {n : ℕ} (D : PMF (Fin n → Bool)) (f g : (Fin n → Bool) → ℝ) :
    expect D (fun x ↦ f x - g x) = expect D f - expect D g := by
  unfold expect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib (f := fun x ↦ (D x).toReal * f x) (g := fun x ↦ (D x).toReal * g x)

theorem expect_const_mul {n : ℕ} (D : PMF (Fin n → Bool)) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    expect D (fun x ↦ c * f x) = c * expect D f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem expect_const {n : ℕ} (D : PMF (Fin n → Bool)) (c : ℝ) :
    expect D (fun _ ↦ c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

theorem expect_mono {n : ℕ} (D : PMF (Fin n → Bool)) {f g : (Fin n → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : expect D f ≤ expect D g := by
  unfold expect
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem abs_expect_sub_le_two_mul_tvDist {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool))
    {f : (Fin n → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |expect D₁ f - expect D₂ f| ≤ 2 * tvDist D₁ D₂ := by
  unfold expect tvDist
  rw [← Finset.sum_sub_distrib]
  have hrew : ∑ x : Fin n → Bool, ((D₁ x).toReal * f x - (D₂ x).toReal * f x) =
      ∑ x : Fin n → Bool, ((D₁ x).toReal - (D₂ x).toReal) * f x :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hrew]
  calc |∑ x : Fin n → Bool, ((D₁ x).toReal - (D₂ x).toReal) * f x|
      ≤ ∑ x : Fin n → Bool, |((D₁ x).toReal - (D₂ x).toReal) * f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = 2 * ((1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal|) := by ring

theorem expect_xorPMF {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect (xorPMF D₁ D₂) f = expect D₁ (fun x ↦ expect D₂ (fun y ↦ f (x + y))) := by
  unfold expect xorPMF
  have hinv : ∀ x z : Fin n → Bool, x + (x + z) = z := by
    intro x z
    ext i
    change x i + (x i + z i) = z i
    cases x i <;> cases z i <;> decide
  have hval : ∀ z : Fin n → Bool,
      ((D₁.bind fun x ↦ D₂.map fun y ↦ x + y) z).toReal =
        ∑ x : Fin n → Bool, (D₁ x).toReal * (D₂ (x + z)).toReal := by
    intro z
    rw [PMF.bind_apply, tsum_fintype (L := SummationFilter.unconditional _)]
    simp_rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
    trans (∑ x : Fin n → Bool, D₁ x * D₂ (x + z)).toReal
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (D₁ x * ·) ?_
      rw [Finset.sum_eq_single (x + z)]
      · rw [hinv]; simp
      · intro y _ hy
        have hne : z ≠ x + y := fun h ↦ hy (by rw [h, hinv])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (D₁.apply_ne_top x) (D₂.apply_ne_top _))]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
  simp_rw [hval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z ↦ ?_
  change (D₁ x).toReal * (D₂ (x + z)).toReal * f z =
    (D₁ x).toReal * ((D₂ (x + z)).toReal * f (x + (x + z)))
  rw [hinv, mul_assoc]

theorem expect_xorPMF_noise {n : ℕ} (D : PMF (Fin n → Bool)) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℝ) :
    expect (xorPMF D (noisePMF n ρ hρ)) f = expect D (noiseOp ρ f) := by
  rw [expect_xorPMF]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  unfold expect noiseOp
  rw [biasedExpect_eq_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [noisePMF_apply_toReal]

theorem expect_xorPMF_chi {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) (S : Finset (Fin n)) :
    expect (xorPMF D₁ D₂) (chi ℝ S) = expect D₁ (chi ℝ S) * expect D₂ (chi ℝ S) := by
  rw [expect_xorPMF]
  have hchi : ∀ x y : Fin n → Bool, chi ℝ S (x + y) = chi ℝ S x * chi ℝ S y := by
    intro x y
    simp only [chi_eq_prod_signVal, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ signVal_add_bool (x i) (y i)
  simp_rw [hchi, expect_const_mul]
  unfold expect
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem expect_noisePMF_chi {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (S : Finset (Fin n)) :
    expect (noisePMF n ρ hρ) (chi ℝ S) = ρ ^ S.card := by
  unfold expect
  simp_rw [noisePMF_apply_toReal]
  rw [← biasedExpect_eq_sum, biasedExpect_chi]

theorem expect_eq_sum_fourierCoeff {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ S : Finset (Fin n), fourierCoeff f S * expect D (chi ℝ S) := by
  have hexp : ∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S x :=
    fun x ↦ (sum_fourierCoeff_mul_chi f x).symm
  unfold expect
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

end Papers.lipics_ccc_2024_18
