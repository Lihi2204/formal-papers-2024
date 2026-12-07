module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v2),
   https://arxiv.org/abs/2412.08129v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Structural Properties for RPA Decoding of Reed–Muller Codes

This module defines the canonical objects and establishes the deterministic structural properties
for Recursive Projection-Aggregation (RPA) decoding of binary Reed–Muller codes over the binary
symmetric channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of RPA Decoding of
Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v2`), proved under standard Lean axioms.

## Main declarations

* `rmCode`, `bscMeasure`, `measurableSet_binaryWord`, `map_bscMeasure_eq_dmcExtend`: binary
  Reed–Muller codes, product Bernoulli noise measures, measurability, and channel bridge.
* `pIter`, `eta`, `etaBar`: iterated crossover probabilities and gap parameters.
* `bitToSign`, `signVec`, `boolDist`, `boolInner`, `walshChi`: `{-1, 1}` representation,
  normalized Hamming distance/inner product, Walsh characters, and `rmCode n 1` bijection.
* `kSubspaces`, `nSubspaces`, `quotEquiv`, `subspaceProj`: $k$-dimensional subspaces, Gaussian
  binomial counts, coset projections, and closure of `rmCode` under projection.
* `mlDecode`, `aggCount`, `aggFlip`, `aggStep`, `rpaStep`, `rpaDecode`, `rpaErrorProb`,
  `rpaCodeErrorProb`: ML/RPA decoders, equivariance, and codeword error-probability invariance.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix unitInterval

namespace Papers.arxiv_2412_08129

private lemma zmodTwo_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Canonical carriers and channel parameters -/

/-- The $r$-th order binary Reed–Muller code $\mathrm{RM}(m, r)$ of length $2^m$. -/
def rmCode (m : ℕ) (r : ℤ) : TauCeti.LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  TauCeti.reedMullerCode (ZMod 2) r m
lemma rmCode_def (m : ℕ) (r : ℤ) : rmCode m r = TauCeti.reedMullerCode (ZMod 2) r m := by rfl
@[simp] theorem mem_rmCode_iff (m : ℕ) (r : ℤ) (c : (Fin m → ZMod 2) → ZMod 2) :
    c ∈ rmCode m r ↔ c ∈ TauCeti.reedMullerCode (ZMod 2) r m := Iff.rfl

/-- Noise distribution of $2^m$ independent $\mathrm{Ber}(p)$ bits indexed by $\mathbb{F}_2^m$. -/
def bscMeasure (m : ℕ) (p : unitInterval) : Measure ((Fin m → ZMod 2) → ZMod 2) :=
  Measure.pi fun _ ↦ bernoulliMeasure (1 : ZMod 2) 0 p
lemma bscMeasure_def (m : ℕ) (p : unitInterval) :
    bscMeasure m p = Measure.pi fun _ ↦ bernoulliMeasure (1 : ZMod 2) 0 p := by rfl
/-- `bscMeasure m p` is a probability measure. -/
instance instIsProbabilityMeasureBscMeasure (m : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bscMeasure m p) := by rw [bscMeasure_def]; infer_instance
lemma measurableSet_binaryWord (m : ℕ) (S : Set ((Fin m → ZMod 2) → ZMod 2)) :
    MeasurableSet S := S.toFinite.measurableSet

/-- Equivalence identifying `ZMod 2` with `Bool` (`0 ↔ false`, `1 ↔ true`). -/
def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> rfl
  right_inv b := by cases b <;> rfl
lemma zmodTwoEquivBool_apply (b : ZMod 2) : zmodTwoEquivBool b = decide (b = 1) := by rfl

private lemma bernoulli_zmodTwo_singleton (p : unitInterval) (a b : ZMod 2) :
    bernoulliMeasure (1 : ZMod 2) 0 p {a - b} =
      ENNReal.ofReal (if zmodTwoEquivBool a = zmodTwoEquivBool b then 1 - p else p) := by
  have hp : (unitInterval.toNNReal p : ENNReal) = ENNReal.ofReal (p : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hsp : (unitInterval.toNNReal (σ p) : ENNReal) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← unitInterval.coe_symm_eq]; exact ENNReal.ofReal_coe_nnreal.symm
  rw [bernoulliMeasure_def]
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
    (try rw [show (0 : ZMod 2) - 1 = 1 from rfl]) <;>
    (try rw [show (1 : ZMod 2) - 0 = 1 from rfl]) <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), zmodTwoEquivBool_apply, hp, hsp]

theorem map_bernoulliMeasure_zmodTwoEquivBool (p : unitInterval) :
    (bernoulliMeasure (1 : ZMod 2) 0 p).map zmodTwoEquivBool =
      (InformationTheory.binarySymmetricChannel (p : ℝ) p.2.1 p.2.2 false).toMeasure := by
  rw [Measure.ext_iff_singleton]; intro b
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    InformationTheory.binarySymmetricChannel_apply, show zmodTwoEquivBool ⁻¹' {b} =
      {zmodTwoEquivBool.symm b} from by ext x; simp [Equiv.eq_symm_apply]]
  simpa [zmodTwoEquivBool_apply] using bernoulli_zmodTwo_singleton p (zmodTwoEquivBool.symm b) 0

theorem map_bscMeasure_eq_dmcExtend (m : ℕ) (p : unitInterval)
    (e : Fin (2 ^ m) ≃ (Fin m → ZMod 2)) (c : (Fin m → ZMod 2) → ZMod 2) :
    (bscMeasure m p).map (fun ν i ↦ zmodTwoEquivBool ((c + ν) (e i))) =
      (InformationTheory.dmcExtend (2 ^ m)
        (InformationTheory.binarySymmetricChannel (p : ℝ) p.2.1 p.2.2)
        (fun i ↦ zmodTwoEquivBool (c (e i)))).toMeasure := by
  rw [Measure.ext_iff_singleton]; intro y
  let φ : ((Fin m → ZMod 2) → ZMod 2) ≃ (Fin (2 ^ m) → Bool) :=
    ⟨fun ν i ↦ zmodTwoEquivBool ((c + ν) (e i)), fun y x ↦ zmodTwoEquivBool.symm (y (e.symm x)) -
      c x, fun ν ↦ by ext x; simp [Pi.add_apply], fun y ↦ by ext i; simp [Pi.add_apply]⟩
  change ((bscMeasure m p).map φ) {y} = _
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    InformationTheory.dmcExtend_apply, PMF.pi_apply, show (φ ⁻¹' {y}) = {φ.symm y} from by
      ext ν; simp [Equiv.eq_symm_apply], bscMeasure_def, Measure.pi_singleton]
  refine (Fintype.prod_equiv e _ _ fun i ↦ ?_).symm
  rw [InformationTheory.binarySymmetricChannel_apply]
  simpa [φ] using (bernoulli_zmodTwo_singleton p (zmodTwoEquivBool.symm (y i)) (c (e i))).symm

/-- Iterated crossover probability $p^{(j)} = \frac{1}{2}(1 - (1 - 2p)^{2^j})$. -/
def pIter (p : ℝ) (j : ℕ) : ℝ := (1 - (1 - 2 * p) ^ (2 ^ j)) / 2
lemma pIter_def (p : ℝ) (j : ℕ) : pIter p j = (1 - (1 - 2 * p) ^ (2 ^ j)) / 2 := by rfl
/-- Gap parameter $\eta(\alpha) = \frac{1}{2}(1 - 4\alpha(1 - \alpha))$. -/
def eta (α : ℝ) : ℝ := (1 - 4 * α * (1 - α)) / 2
lemma eta_def (α : ℝ) : eta α = (1 - 4 * α * (1 - α)) / 2 := by rfl
/-- Linear gap parameter $\overline{\eta}(\alpha) = \frac{1}{2}(1 - 2\alpha)$. -/
def etaBar (α : ℝ) : ℝ := (1 - 2 * α) / 2
lemma etaBar_def (α : ℝ) : etaBar α = (1 - 2 * α) / 2 := by rfl

theorem one_sub_two_mul_pIter (p : ℝ) (j : ℕ) :
    1 - 2 * pIter p j = (1 - 2 * p) ^ (2 ^ j) := by rw [pIter_def]; ring
@[simp] theorem pIter_zero (p : ℝ) : pIter p 0 = p := by rw [pIter_def]; norm_num
@[simp] theorem pIter_one (p : ℝ) : pIter p 1 = 2 * p * (1 - p) := by rw [pIter_def]; norm_num; ring
theorem pIter_succ (p : ℝ) (j : ℕ) : pIter p (j + 1) = 2 * pIter p j * (1 - pIter p j) := by
  rw [pIter_def, pIter_def, pow_succ, pow_mul]; ring
theorem pIter_add (p : ℝ) (j k : ℕ) : pIter (pIter p j) k = pIter p (j + k) := by
  rw [pIter_def, one_sub_two_mul_pIter, ← pow_mul, ← pow_add, ← pIter_def]
theorem pIter_mem_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (j : ℕ) :
    0 < pIter p j ∧ pIter p j < 1 / 2 := by
  have h1 : 0 < 1 - 2 * p := by linarith
  have := pow_pos h1 (2 ^ j); have := pow_lt_one₀ h1.le (by linarith) (by positivity : 2 ^ j ≠ 0)
  rw [pIter_def]; constructor <;> linarith
theorem pIter_mem_unitInterval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    pIter p j ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : |(1 - 2 * p) ^ (2 ^ j)| ≤ 1 := abs_pow (1 - 2 * p) (2 ^ j) ▸
    pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rcases abs_le.mp hle with ⟨_, _⟩; rw [Set.mem_Icc, pIter_def]; constructor <;> linarith
theorem pIter_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) {j k : ℕ} (hjk : j ≤ k) :
    pIter p j ≤ pIter p k := by
  have := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - 2 * p) (by linarith)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hjk); rw [pIter_def, pIter_def]; linarith
theorem eta_eq_etaBar_sq (α : ℝ) : eta α = etaBar (2 * α * (1 - α)) := by
  rw [eta_def, etaBar_def]; ring
theorem eta_eq_sq_div_two (α : ℝ) : eta α = (1 - 2 * α) ^ 2 / 2 := by rw [eta_def]; ring
theorem eta_pIter_eq (p : ℝ) (j : ℕ) : eta (pIter p j) = (1 - 2 * p) ^ (2 ^ (j + 1)) / 2 := by
  rw [eta_eq_sq_div_two, one_sub_two_mul_pIter, ← pow_mul, mul_comm (2 ^ j) 2, ← pow_succ']
theorem etaBar_pIter_eq (p : ℝ) (j : ℕ) : etaBar (pIter p j) = (1 - 2 * p) ^ (2 ^ j) / 2 := by
  rw [etaBar_def, one_sub_two_mul_pIter]
theorem eta_le_half_sub {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) : eta α ≤ 1 / 2 - α := by
  have : (1 - 2 * α) ^ 2 ≤ 1 - 2 * α := by nlinarith
  rw [eta_eq_sq_div_two]; linarith
theorem etaBar_pIter_le_half_sub_pIter' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {m n : ℕ} (hmn : m ≤ n) : etaBar (pIter p n) ≤ 1 / 2 - pIter p m := by
  have hpow := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - 2 * p) (by linarith)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) hmn)
  rw [← one_sub_two_mul_pIter, ← one_sub_two_mul_pIter] at hpow; rw [etaBar_def]; linarith
theorem etaBar_pIter_le_half_sub_pIter {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {s k n : ℕ} (hsk : s + k ≤ n) :
    etaBar (pIter p n) ≤ 1 / 2 - (1 - (1 - 2 * pIter p s) ^ (2 ^ k - 1)) / 2 := by
  have hexp : 2 ^ s * (2 ^ k - 1) ≤ 2 ^ n := (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    ((pow_add 2 s k).symm.le.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hsk))
  have hpow := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - 2 * p) (by linarith) hexp
  rw [pow_mul, ← one_sub_two_mul_pIter, ← one_sub_two_mul_pIter] at hpow; rw [etaBar_def]; linarith

/-! ### 2. Boolean sign representation, inner product, and Walsh characters -/

/-- Map bits $b \in \mathbb{F}_2$ to signs $(-1)^b \in \{-1, 1\} \subset \mathbb{R}$. -/
def bitToSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1
lemma bitToSign_def (b : ZMod 2) : bitToSign b = if b = 0 then 1 else -1 := by rfl
@[simp] theorem bitToSign_zero : bitToSign 0 = 1 := by rfl
@[simp] theorem bitToSign_one : bitToSign 1 = -1 := by rw [bitToSign_def]; norm_num
theorem bitToSign_mem_pair (b : ZMod 2) : bitToSign b = 1 ∨ bitToSign b = -1 := by
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp
theorem bitToSign_add (a b : ZMod 2) : bitToSign (a + b) = bitToSign a * bitToSign b := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;>
    (try rw [show (1 + 1 : ZMod 2) = 0 from rfl]) <;> simp
@[simp] theorem bitToSign_sq (b : ZMod 2) : bitToSign b ^ 2 = 1 := by
  rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp
theorem bitToSign_injective : Function.Injective bitToSign := fun a b h ↦ by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp at h ⊢ <;> norm_num at h
@[simp] theorem bitToSign_inj {a b : ZMod 2} : bitToSign a = bitToSign b ↔ a = b :=
  bitToSign_injective.eq_iff

/-- Convert a binary word `f : (Fin n → ZMod 2) → ZMod 2` to its `{-1, 1}`-valued vector. -/
abbrev signVec {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ℝ := bitToSign ∘ f
theorem signVec_injective {n : ℕ} :
    Function.Injective (signVec : ((Fin n → ZMod 2) → ZMod 2) → (Fin n → ZMod 2) → ℝ) :=
  fun _ _ h ↦ funext fun x ↦ bitToSign_injective (congrFun h x)
theorem signVec_mem_pair {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    signVec f x = 1 ∨ signVec f x = -1 := bitToSign_mem_pair (f x)

/-- Normalized Boolean Hamming distance $2^{-n} \sum_x \mathbf{1}\{f(x) \ne g(x)\}$. -/
def boolDist {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x : Fin n → ZMod 2, if f x ≠ g x then 1 else 0
lemma boolDist_def {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    boolDist f g = (1 / (2 ^ n : ℝ)) * ∑ x, if f x ≠ g x then 1 else 0 := by rfl
theorem boolDist_signVec {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    boolDist (signVec f) (signVec g) = (hammingDist f g : ℝ) / (2 ^ n : ℝ) := by
  rw [boolDist_def, show hammingDist f g = (univ.filter fun x ↦ f x ≠ g x).card from rfl,
    one_div, inv_mul_eq_div]; congr 1
  simp only [Function.comp_apply, ne_eq, bitToSign_inj, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp

/-- Normalized Boolean inner product $2^{-n} \sum_x f(x) g(x)$. -/
def boolInner {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x : Fin n → ZMod 2, f x * g x
lemma boolInner_def {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    boolInner f g = (1 / (2 ^ n : ℝ)) * ∑ x : Fin n → ZMod 2, f x * g x := by rfl
theorem boolInner_smul_right {n : ℕ} (c : ℝ) (f g : (Fin n → ZMod 2) → ℝ) :
    boolInner f (fun x ↦ c * g x) = c * boolInner f g := by
  simp only [boolInner_def, show (∑ x, f x * (c * g x)) = c * ∑ x, f x * g x from by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; ring
theorem boolInner_eq_one_sub_two_mul_boolDist {n : ℕ} {f g : (Fin n → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    boolInner f g = 1 - 2 * boolDist f g := by
  rw [boolInner_def, boolDist_def, show (∑ x : Fin n → ZMod 2, f x * g x) =
      ∑ x, (1 - 2 * (if f x ≠ g x then (1 : ℝ) else 0)) from sum_congr rfl fun x _ ↦ by
      rcases hf x with hx | hx <;> rcases hg x with hy | hy <;> simp [hx, hy] <;> norm_num,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, mul_one, ← mul_sum]
  have : (2 ^ n : ℝ) ≠ 0 := by positivity
  push_cast; field_simp

/-- Walsh character $\chi_s(x) = (-1)^{x \cdot s}$ for $s, x \in \mathbb{F}_2^n$. -/
def walshChi {n : ℕ} (s x : Fin n → ZMod 2) : ℝ := bitToSign (dotProduct x s)
lemma walshChi_def {n : ℕ} (s x : Fin n → ZMod 2) :
    walshChi s x = bitToSign (dotProduct x s) := by rfl
@[simp] theorem walshChi_zero {n : ℕ} (x : Fin n → ZMod 2) :
    walshChi (0 : Fin n → ZMod 2) x = 1 := by simp [walshChi_def]

theorem card_walshChi_eq_one_and_neg_one {n : ℕ} {s : Fin n → ZMod 2} (hs : s ≠ 0) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = 1).card = 2 ^ (n - 1) ∧
    (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = -1).card = 2 ^ (n - 1) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, s i ≠ 0 := by by_contra h; push Not at h; exact hs (funext h)
  have hi1 : s i = 1 := by rcases zmodTwo_eq_zero_or_one (s i) with h | h <;> simp_all
  let τ : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ x + Pi.single i 1
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    ext j; simp [τ, add_assoc, CharTwo.add_self_eq_zero]
  have hτ_sign : ∀ x, walshChi s (τ x) = -walshChi s x := fun x ↦ by
    rw [walshChi_def, show dotProduct (τ x) s = dotProduct x s + 1 from by simp [τ, hi1],
      bitToSign_add, bitToSign_one, mul_neg_one, ← walshChi_def]
  let A := univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = 1
  let B := univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = -1
  have hbij : A.card = B.card := card_bij (fun x _ ↦ τ x)
    (fun x hx ↦ by simp_all [A, B]) (fun _ _ _ _ h ↦ by simpa [hτ_inv _] using congrArg τ h)
    (fun y hy ↦ ⟨τ y, by simp_all [A, B], hτ_inv y⟩)
  have htot : A.card + B.card = 2 ^ n := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun x hA hB ↦ by
        simp only [A, B, mem_filter] at hA hB; linarith [hA.2, hB.2]),
      show A ∪ B = univ from by ext x; simp [A, B, walshChi_def, bitToSign_mem_pair],
      card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)]
  rw [hbij, hpow] at htot; have hB : B.card = 2 ^ (n - 1) := by omega
  exact ⟨hbij.trans hB, hB⟩

theorem mem_rmCode_one_iff {n : ℕ} (c : (Fin n → ZMod 2) → ZMod 2) :
    c ∈ rmCode n 1 ↔
      ∃ a₀ : ZMod 2, ∃ s : Fin n → ZMod 2, c = fun x ↦ a₀ + dotProduct x s := by
  constructor
  · intro hc; rw [mem_rmCode_iff, TauCeti.reedMullerCode_def] at hc
    refine Submodule.span_induction ?_ ⟨0, 0, by ext; simp⟩ ?_ ?_ hc
    · rintro _ ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ZMod.card] at hi
      rcases hi with ⟨hi_lt, hi_sum⟩; norm_cast at hi_sum
      by_cases h0 : i = 0
      · subst h0; exact ⟨1, 0, by ext x; simp⟩
      · obtain ⟨k, hk⟩ : ∃ k : Fin n, i k ≠ 0 := by
          by_contra h; push Not at h; exact h0 (funext h)
        have hik : i k = 1 := by have := hi_lt k; omega
        have hi_other : ∀ j ≠ k, i j = 0 := fun j hjk ↦ by
          have := add_sum_erase (s := univ) (f := i) (mem_univ k)
          have hle : i j ≤ ∑ l ∈ univ.erase k, i l :=
            single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hjk, mem_univ _⟩)
          omega
        refine ⟨0, Pi.single k 1, ?_⟩; ext x
        rw [TauCeti.monomialFun_apply, prod_eq_single k (fun j _ hj ↦ by simp [hi_other j hj])
          (by simp)]; simp [hik, dotProduct_single]
    · rintro _ _ _ _ ⟨a₁, s₁, rfl⟩ ⟨a₂, s₂, rfl⟩
      exact ⟨a₁ + a₂, s₁ + s₂, by ext x; simp [dotProduct_add]; ring⟩
    · rintro r _ _ ⟨a, s, rfl⟩
      exact ⟨r * a, r • s, by ext x; simp [dotProduct_smul, smul_eq_mul]; ring⟩
  · rintro ⟨a₀, s, rfl⟩
    have hcs : (fun x : Fin n → ZMod 2 ↦ dotProduct x s) =
        ∑ k : Fin n, s k • TauCeti.monomialFun (ZMod 2) (Pi.single k 1) := by
      ext x; rw [Finset.sum_apply]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul,
        TauCeti.monomialFun_apply]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [prod_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]; simp [mul_comm]
    rw [show (fun x ↦ a₀ + dotProduct x s) = a₀ • TauCeti.monomialFun (ZMod 2) 0 +
      (fun x ↦ dotProduct x s) from by ext x; simp [TauCeti.monomialFun_zero], hcs]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (TauCeti.monomialFun_mem_reedMullerCode _
      (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ by simp) (by simp))) (Submodule.sum_mem _ fun
      k _ ↦ Submodule.smul_mem _ _ (TauCeti.monomialFun_mem_reedMullerCode _
        (TauCeti.mem_reducedExponents_iff.mpr fun j ↦ by by_cases h : j = k <;> simp [h])
        (by simp [Pi.single_apply])))

theorem signVec_mem_rmCode_one_iff {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    (∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ s : Fin n → ZMod 2, f = fun x ↦ sgn * walshChi s x) ↔
      ∃! c : (Fin n → ZMod 2) → ZMod 2, c ∈ rmCode n 1 ∧ signVec c = f := ⟨by
  rintro ⟨sgn, hsgn, s, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ZMod 2, bitToSign a₀ = sgn := by
    rcases hsgn with rfl | rfl <;> [exact ⟨0, bitToSign_zero⟩; exact ⟨1, bitToSign_one⟩]
  exact ⟨fun x ↦ a₀ + dotProduct x s, ⟨(mem_rmCode_one_iff _).mpr ⟨a₀, s, rfl⟩,
    by ext x; simp [bitToSign_add, ha₀, walshChi_def]⟩, fun c ⟨_, hcf⟩ ↦
    signVec_injective (by rw [hcf]; ext x; simp [bitToSign_add, ha₀, walshChi_def])⟩, by
  rintro ⟨c, ⟨hc, rfl⟩, _⟩; obtain ⟨a₀, s, rfl⟩ := (mem_rmCode_one_iff c).mp hc
  exact ⟨bitToSign a₀, bitToSign_mem_pair a₀, s, by ext x; simp [bitToSign_add, walshChi_def]⟩⟩

/-! ### 3. Subspaces, Gaussian binomial counts, and coset projections -/

/-- The type of $k$-dimensional subspaces of $\mathbb{F}_2^m$. -/
abbrev kSubspaces (m k : ℕ) :=
  {B : Submodule (ZMod 2) (Fin m → ZMod 2) // Module.finrank (ZMod 2) B = k}
/-- Gaussian binomial count $n_{k, m} = \binom{m}{k}_2$ of $k$-dimensional subspaces. -/
def nSubspaces (k m : ℕ) : ℕ := qBinom 2 m k
lemma nSubspaces_def (k m : ℕ) : nSubspaces k m = qBinom 2 m k := by rfl
theorem natCard_kSubspaces (m k : ℕ) : Nat.card (kSubspaces m k) = nSubspaces k m := by
  rw [nSubspaces_def, Submodule.natCard_finrank_eq, Nat.card_zmod, Module.finrank_fin_fun]
theorem card_kSubspaces (m k : ℕ) [Fintype (kSubspaces m k)] :
    Fintype.card (kSubspaces m k) = nSubspaces k m := by
  rw [← Nat.card_eq_fintype_card, natCard_kSubspaces]
theorem nSubspaces_one (m : ℕ) : nSubspaces 1 m = 2 ^ m - 1 := by
  simpa [nSubspaces_def] using qBinom_one_right_mul_sub_one 2 m
theorem nSubspaces_pos {k m : ℕ} (hkm : k ≤ m) : 0 < nSubspaces k m :=
  nSubspaces_def k m ▸ Nat.qBinom_pos 2 hkm
lemma kSubspaces_le {m k : ℕ} (B : kSubspaces m k) : k ≤ m :=
  B.2 ▸ (Submodule.finrank_le B.1).trans_eq (Module.finrank_fin_fun (ZMod 2))

/-- Canonical linear equivalence identifying $\mathbb{F}_2^m / B$ with $\mathbb{F}_2^{m - k}$. -/
def quotEquiv {m k : ℕ} (B : kSubspaces m k) :
    ((Fin m → ZMod 2) ⧸ B.1) ≃ₗ[ZMod 2] (Fin (m - k) → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ <| by
    have h := B.1.finrank_quotient_add_finrank; have := kSubspaces_le B
    rw [Module.finrank_fin_fun, B.2] at h; rw [Module.finrank_fin_fun]; omega

/-- Modulo-$2$ sum of `y` over the coset `q : (Fin m → ZMod 2) ⧸ B`. -/
def cosetSum {m : ℕ} (B : Submodule (ZMod 2) (Fin m → ZMod 2))
    (y : (Fin m → ZMod 2) → ZMod 2) (q : (Fin m → ZMod 2) ⧸ B) : ZMod 2 :=
  Quotient.liftOn' q (fun x ↦ ∑ᶠ b : B, y (x + b.1)) fun x₁ x₂ h ↦ by
    have hrel : x₁ - x₂ ∈ B := (Submodule.Quotient.mk_eq_zero _).mp <| by
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]; exact Quotient.sound h
    let e : B ≃ B := ⟨fun b ↦ ⟨(x₁ - x₂) + b.1, B.add_mem hrel b.2⟩,
      fun b ↦ ⟨b.1 - (x₁ - x₂), B.sub_mem b.2 hrel⟩,
      fun _ ↦ Subtype.ext (add_sub_cancel_left _ _), fun _ ↦ Subtype.ext (add_sub_cancel _ _)⟩
    have hf : (fun b : B ↦ y (x₂ + (e b).1)) = fun b : B ↦ y (x₁ + b.1) := funext fun b ↦ by
      congr 1; change x₂ + ((x₁ - x₂) + b.1) = x₁ + b.1; abel
    rw [← hf]; exact finsum_comp_equiv (f := fun b : B ↦ y (x₂ + b.1)) e
lemma cosetSum_mk_finsum {m : ℕ} (B : Submodule (ZMod 2) (Fin m → ZMod 2))
    (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    cosetSum B y (Submodule.Quotient.mk x) = ∑ᶠ b : B, y (x + b.1) := by rfl
@[simp] theorem cosetSum_mk {m : ℕ} (B : Submodule (ZMod 2) (Fin m → ZMod 2))
    [DecidablePred (· ∈ B)] (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    cosetSum B y (Submodule.Quotient.mk x) = ∑ b ∈ univ.filter (· ∈ B), y (x + b) := by
  rw [cosetSum_mk_finsum, finsum_eq_sum_of_fintype]
  exact (sum_subtype (univ.filter (· ∈ B)) (fun _ ↦ by simp) fun b ↦ y (x + b)).symm

/-- Projection `y_{/B}` of a binary word `y` onto the cosets of a $k$-dimensional subspace `B`. -/
def subspaceProj {m k : ℕ} (B : kSubspaces m k) (y : (Fin m → ZMod 2) → ZMod 2) :
    (Fin (m - k) → ZMod 2) → ZMod 2 := fun z ↦ cosetSum B.1 y ((quotEquiv B).symm z)
lemma subspaceProj_def {m k : ℕ} (B : kSubspaces m k) (y : (Fin m → ZMod 2) → ZMod 2) :
    subspaceProj B y = fun z ↦ cosetSum B.1 y ((quotEquiv B).symm z) := by rfl
@[simp] theorem subspaceProj_quotEquiv_mk {m k : ℕ} (B : kSubspaces m k)
    [DecidablePred (· ∈ B.1)] (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) =
      ∑ b ∈ univ.filter (· ∈ B.1), y (x + b) := by simp [subspaceProj_def]
@[simp] theorem subspaceProj_add {m k : ℕ} (B : kSubspaces m k)
    (y₁ y₂ : (Fin m → ZMod 2) → ZMod 2) :
    subspaceProj B (y₁ + y₂) = subspaceProj B y₁ + subspaceProj B y₂ := by
  classical
  ext z; obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective B.1 ((quotEquiv B).symm z)
  simp [subspaceProj_def, ← hx, ← sum_add_distrib]
@[simp] theorem subspaceProj_zero {m k : ℕ} (B : kSubspaces m k) : subspaceProj B 0 = 0 := by
  classical
  ext z; obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective B.1 ((quotEquiv B).symm z)
  simp [subspaceProj_def, ← hx]

private lemma mem_reedMullerCode_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {r : ℤ}
    {f : (Fin m₂ → ZMod 2) → ZMod 2} (hf : f ∈ rmCode m₂ r) :
    (fun x : Fin m₁ → ZMod 2 ↦ f (x ∘ (finCongr h).symm)) ∈ rmCode m₁ r := by
  subst h; simpa using hf

private lemma sum_append_mem_reedMullerCode {k d : ℕ} {r : ℤ}
    {f : (Fin (k + d) → ZMod 2) → ZMod 2} (hf : f ∈ rmCode (k + d) r) :
    (fun z : Fin d → ZMod 2 ↦ ∑ u : Fin k → ZMod 2, f (Fin.append u z)) ∈ rmCode d (r - k) := by
  rw [mem_rmCode_iff, TauCeti.reedMullerCode_def] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ZMod.card] at hi
    let i₁ : Fin k → ℕ := fun a ↦ i (Fin.castAdd d a)
    let i₂ : Fin d → ℕ := fun b ↦ i (Fin.natAdd k b)
    rw [show (fun z ↦ ∑ u, TauCeti.monomialFun (ZMod 2) i (Fin.append u z)) =
        (∑ u, TauCeti.monomialFun (ZMod 2) i₁ u) • TauCeti.monomialFun (ZMod 2) i₂ from by
      ext z; simp [sum_mul, TauCeti.monomialFun_apply, Fin.prod_univ_add, i₁, i₂]]
    have hps := TauCeti.sum_monomialFun_eq_prod (ZMod 2) i₁
    by_cases hall : ∀ a : Fin k, i₁ a = 1
    · rw [hps, prod_eq_one fun a _ ↦ by rw [hall a]; decide, one_smul]
      refine TauCeti.monomialFun_mem_reedMullerCode (ZMod 2)
        (TauCeti.mem_reducedExponents_iff.mpr fun b ↦ hi.1 (Fin.natAdd k b)) ?_
      have hs : (∑ j : Fin (k + d), (i j : ℤ)) = k + ∑ b : Fin d, (i₂ b : ℤ) := by
        exact_mod_cast (by rw [Fin.sum_univ_add]; simp [i₁, i₂, hall] :
          ∑ j : Fin (k + d), i j = k + ∑ b : Fin d, i₂ b)
      simpa using show (∑ b : Fin d, (i₂ b : ℤ)) ≤ r - k by
        linarith [show ∑ j, (i j : ℤ) ≤ r from hi.2]
    · push Not at hall; obtain ⟨a₀, ha₀⟩ := hall
      have ha₀0 : i₁ a₀ = 0 := by have := hi.1 (Fin.castAdd d a₀); dsimp [i₁] at ha₀ ⊢; omega
      rw [hps, prod_eq_zero (mem_univ a₀) (by rw [ha₀0]; decide), zero_smul]
      exact Submodule.zero_mem _
  · simp only [Pi.zero_apply, sum_const_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy; convert Submodule.add_mem _ hx hy using 1; ext z; simp [sum_add_distrib]
  · intro a _ _ hx; convert Submodule.smul_mem _ a hx using 1; ext z; simp [mul_sum, smul_eq_mul]

/-- Closure of Reed–Muller codes under subspace projection: if `c ∈ rmCode m r`, then
`subspaceProj B c ∈ rmCode (m - k) (r - k)`. -/
theorem subspaceProj_mem_rmCode {m k : ℕ} (r : ℤ) (B : kSubspaces m k)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    subspaceProj B c ∈ rmCode (m - k) (r - k) := by
  classical
  let d := m - k; have hkd : k + d = m := Nat.add_sub_of_le (kSubspaces_le B)
  let eB : (Fin k → ZMod 2) ≃ₗ[ZMod 2] B.1 :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, B.2])
  let s : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (Pi.basisFun (ZMod 2) (Fin d)).constr (ZMod 2) fun j ↦
      Quotient.out ((quotEquiv B).symm (Pi.single j 1))
  have hs_sec (z : Fin d → ZMod 2) : quotEquiv B (Submodule.Quotient.mk (s z)) = z := by
    have hz := LinearMap.congr_fun ((Pi.basisFun (ZMod 2) (Fin d)).ext fun j ↦ by
      simp [s, Submodule.mkQ_apply] : B.1.mkQ.comp s = (quotEquiv B).symm.toLinearMap) z
    simpa [Submodule.mkQ_apply] using congrArg (quotEquiv B) hz
  let L₁ : (Fin k → ZMod 2) × (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun ⟨u, z⟩ ↦ (eB u).1 + s z
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp only [map_add, Submodule.coe_add]; abel
      map_smul' := fun _ ⟨_, _⟩ ↦ by simp [smul_add] }
  have hL₁_bij : Function.Bijective L₁ := ⟨fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h ↦ by
    have hsub : L₁ (u₁ - u₂, z₁ - z₂) = 0 := by rw [← Prod.mk_sub_mk, map_sub, h, sub_self]
    have hz : z₁ = z₂ := sub_eq_zero.mp <| by
      simpa [L₁, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr (eB _).2,
        hs_sec] using congrArg (fun x ↦ quotEquiv B (Submodule.Quotient.mk x)) hsub
    subst hz; have hu0 : eB (u₁ - u₂) = 0 := Subtype.ext <| by simpa [L₁] using hsub
    exact Prod.ext (sub_eq_zero.mp (eB.injective (hu0.trans (map_zero eB).symm))) rfl,
    fun x ↦ let z := quotEquiv B (Submodule.Quotient.mk x); ⟨(eB.symm ⟨x - s z,
      (Submodule.Quotient.mk_eq_zero _).mp <| by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact (quotEquiv B).injective (hs_sec z).symm⟩, z), by simp [L₁]⟩⟩
  let eSplit : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2) × (Fin d → ZMod 2) :=
    { toFun := fun x ↦ (fun a ↦ x (finCongr hkd (Fin.castAdd d a)),
        fun b ↦ x (finCongr hkd (Fin.natAdd k b)))
      invFun := fun ⟨u, z⟩ j ↦ (Fin.append u z) ((finCongr hkd).symm j)
      left_inv := fun x ↦ by
        ext j; obtain ⟨q, rfl⟩ := (finCongr hkd).surjective j; cases q using Fin.addCases <;> simp
      right_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L := eSplit.trans (LinearEquiv.ofBijective L₁ hL₁_bij)
  have hmul (f g : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (h : f.comp g = LinearMap.id) :
      (LinearMap.toMatrix' g)ᵀ * (LinearMap.toMatrix' f)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id,
      Matrix.transpose_one]
  let A : GL (Fin m) (ZMod 2) := ⟨(LinearMap.toMatrix' L.toLinearMap)ᵀ,
    (LinearMap.toMatrix' L.symm.toLinearMap)ᵀ,
    hmul _ _ (LinearMap.ext fun _ ↦ by simp), hmul _ _ (LinearMap.ext fun _ ↦ by simp)⟩
  have hAct (x : Fin m → ZMod 2) : x ᵥ* A.val = L x := by
    change x ᵥ* (LinearMap.toMatrix' L.toLinearMap)ᵀ = L x
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, LinearMap.toMatrix'_mulVec]; rfl
  have hproj_eq : subspaceProj B c = fun z : Fin d → ZMod 2 ↦
      ∑ u : Fin k → ZMod 2, TauCeti.glFuncRep (ZMod 2) m A c
        (Fin.append u z ∘ (finCongr hkd).symm) := by
    ext z; have hs_mk : (quotEquiv B).symm z = Submodule.Quotient.mk (s z) :=
      (quotEquiv B).injective (by rw [LinearEquiv.apply_symm_apply, hs_sec])
    rw [subspaceProj_def]; dsimp only; rw [hs_mk, cosetSum_mk]
    refine (Finset.sum_bij (fun u _ ↦ (eB u).1)
      (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, (eB u).2⟩)
      (fun _ _ _ _ h ↦ eB.injective (Subtype.ext h))
      (fun b hb ↦ ⟨eB.symm ⟨b, (mem_filter.mp hb).2⟩, mem_univ _, by simp⟩) fun u _ ↦ ?_).symm
    have hLu : L (Fin.append u z ∘ (finCongr hkd).symm) = (eB u).1 + s z := by
      change L₁ (eSplit (eSplit.symm (u, z))) = (eB u).1 + s z
      rw [LinearEquiv.apply_symm_apply]; rfl
    simp only [TauCeti.glFuncRep_apply, hAct]; rw [hLu, add_comm]
  rw [hproj_eq]; exact sum_append_mem_reedMullerCode
    (mem_reedMullerCode_cast hkd (TauCeti.glFuncRep_mem_reedMullerCode (ZMod 2) A hc))

/-! ### 4. Coset-leader ML decoder, aggregation step, and RPA decoder -/

private lemma cosetLeaderQ_spec (n : ℕ) (q : ((Fin n → ZMod 2) → ZMod 2) ⧸ rmCode n 1) :
    ∃ c : (Fin n → ZMod 2) → ZMod 2, (rmCode n 1).mkQ c = q ∧
      ∀ e, (rmCode n 1).mkQ e = q → hammingNorm c ≤ hammingNorm e := by
  classical
  obtain ⟨e₀, he₀⟩ := (rmCode n 1).mkQ_surjective q
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (univ.filter fun e ↦ (rmCode n 1).mkQ e = q)
    hammingNorm ⟨e₀, mem_filter.mpr ⟨mem_univ _, he₀⟩⟩
  exact ⟨c, (mem_filter.mp hc).2, fun e he ↦ hmin e (mem_filter.mpr ⟨mem_univ _, he⟩)⟩

/-- Minimum-weight coset leader of `y` modulo `rmCode n 1`. -/
def cosetLeader (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ZMod 2 :=
  (cosetLeaderQ_spec n ((rmCode n 1).mkQ y)).choose
lemma cosetLeader_mkQ (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) :
    (rmCode n 1).mkQ (cosetLeader n y) = (rmCode n 1).mkQ y :=
  (cosetLeaderQ_spec n ((rmCode n 1).mkQ y)).choose_spec.1
lemma cosetLeader_min (n : ℕ) {y e : (Fin n → ZMod 2) → ZMod 2}
    (he : (rmCode n 1).mkQ e = (rmCode n 1).mkQ y) :
    hammingNorm (cosetLeader n y) ≤ hammingNorm e :=
  (cosetLeaderQ_spec n ((rmCode n 1).mkQ y)).choose_spec.2 e he

/-- Deterministic, coset-equivariant maximum-likelihood (ML) decoder for `rmCode n 1`. -/
def mlDecode (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ZMod 2 :=
  y + cosetLeader n y
lemma mlDecode_def (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) :
    mlDecode n y = y + cosetLeader n y := by rfl

theorem mlDecode_mem_rmCode (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2) :
    mlDecode n y ∈ rmCode n 1 := by
  rw [← (rmCode n 1).ker_mkQ, LinearMap.mem_ker, mlDecode_def, map_add, cosetLeader_mkQ,
    ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem mlDecode_isML (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2)
    {c : (Fin n → ZMod 2) → ZMod 2} (hc : c ∈ rmCode n 1) :
    hammingDist y (mlDecode n y) ≤ hammingDist y c := by
  have hy : -y = y := funext fun i ↦ CharTwo.neg_eq (y i)
  have hck : (rmCode n 1).mkQ c = 0 := LinearMap.mem_ker.mp ((rmCode n 1).ker_mkQ.symm ▸ hc)
  have hmk : (rmCode n 1).mkQ (-y + c) = (rmCode n 1).mkQ y := by rw [hy, map_add, hck, add_zero]
  rw [hammingDist_eq_hammingNorm, mlDecode_def,
    show -y + (y + cosetLeader n y) = cosetLeader n y from by abel, hammingDist_eq_hammingNorm]
  exact cosetLeader_min n hmk

theorem mlDecode_isML_boolInner (n : ℕ) (y : (Fin n → ZMod 2) → ZMod 2)
    {c : (Fin n → ZMod 2) → ZMod 2} (hc : c ∈ rmCode n 1) :
    boolInner (signVec y) (signVec c) ≤ boolInner (signVec y) (signVec (mlDecode n y)) := by
  rw [boolInner_eq_one_sub_two_mul_boolDist (signVec_mem_pair y) (signVec_mem_pair c),
    boolInner_eq_one_sub_two_mul_boolDist (signVec_mem_pair y) (signVec_mem_pair (mlDecode n y)),
    boolDist_signVec, boolDist_signVec]
  have hle : (hammingDist y (mlDecode n y) : ℝ) ≤ hammingDist y c :=
    Nat.cast_le.mpr (mlDecode_isML n y hc)
  linarith [div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 ^ n)]

theorem mlDecode_eq_zero_of_unique {n : ℕ} {y : (Fin n → ZMod 2) → ZMod 2}
    (hpos : 0 < boolInner (signVec y) (walshChi 0))
    (hmax : ∀ s : Fin n → ZMod 2, s ≠ 0 →
      |boolInner (signVec y) (walshChi s)| < boolInner (signVec y) (walshChi 0)) :
    mlDecode n y = 0 := by
  by_contra hne
  have hle := mlDecode_isML_boolInner n y (Submodule.zero_mem (rmCode n 1))
  have h0_eq : signVec (0 : (Fin n → ZMod 2) → ZMod 2) = walshChi 0 := by ext; simp
  obtain ⟨sgn, hsgn, s, hs_eq⟩ := (signVec_mem_rmCode_one_iff (signVec (mlDecode n y))).mpr
    ⟨mlDecode n y, ⟨mlDecode_mem_rmCode n y, rfl⟩, fun _ ⟨_, heq⟩ ↦ signVec_injective heq⟩
  have hlt : boolInner (signVec y) (signVec (mlDecode n y)) <
      boolInner (signVec y) (signVec 0) := by
    rw [h0_eq, hs_eq, boolInner_smul_right]
    by_cases hs0 : s = 0
    · subst hs0; rcases hsgn with rfl | rfl
      · exact False.elim (hne (signVec_injective (by rw [hs_eq]; ext; simp)))
      · linarith
    · rcases hsgn with rfl | rfl <;> linarith [le_abs_self (boolInner (signVec y) (walshChi s)),
        neg_le_abs (boolInner (signVec y) (walshChi s)), hmax s hs0]
  linarith

theorem mlDecode_eq_zero_of_two_mul_lt {n : ℕ} (hn : 1 ≤ n)
    {y : (Fin n → ZMod 2) → ZMod 2} (hy : 2 * hammingNorm y < 2 ^ (n - 1)) :
    mlDecode n y = 0 := by
  by_contra hne
  have := TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two hn (mlDecode_mem_rmCode n y) hne
  have := hammingDist_triangle (0 : (Fin n → ZMod 2) → ZMod 2) y (mlDecode n y)
  have := mlDecode_isML n y (Submodule.zero_mem (rmCode n 1))
  simp only [hammingDist_zero_left, hammingDist_zero_right] at *; omega

theorem mlDecode_eq_zero_of_lt_half_minDist {n : ℕ} (hn : 1 ≤ n)
    {y : (Fin n → ZMod 2) → ZMod 2} (hy : hammingNorm y < 2 ^ (n - 2)) :
    mlDecode n y = 0 := by
  refine mlDecode_eq_zero_of_two_mul_lt hn ?_
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hy0 : hammingNorm y = 0 := by simpa using hy
    simp [hy0]
  · have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega

theorem mlDecode_add_mem {n : ℕ} (y : (Fin n → ZMod 2) → ZMod 2)
    {c : (Fin n → ZMod 2) → ZMod 2} (hc : c ∈ rmCode n 1) :
    mlDecode n (y + c) = mlDecode n y + c := by
  have hck : (rmCode n 1).mkQ c = 0 := LinearMap.mem_ker.mp ((rmCode n 1).ker_mkQ.symm ▸ hc)
  have hmk : (rmCode n 1).mkQ (y + c) = (rmCode n 1).mkQ y := by rw [map_add, hck, add_zero]
  rw [mlDecode_def, show cosetLeader n (y + c) = cosetLeader n y from by
    simp only [cosetLeader, hmk], mlDecode_def]; abel

@[simp] theorem mlDecode_zero (n : ℕ) : mlDecode n 0 = 0 := by
  have hle := cosetLeader_min n (y := (0 : (Fin n → ZMod 2) → ZMod 2)) rfl
  simp only [hammingNorm_zero, Nat.le_zero, hammingNorm_eq_zero] at hle
  rw [mlDecode_def, hle, add_zero]

/-- Disagreement count $\phi(\mathbf{x})$ across $k$-dimensional subspaces in aggregation. -/
def aggCount {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) : ℕ :=
  Nat.card {B : kSubspaces m k //
    subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) ≠
      projEst B (quotEquiv B (Submodule.Quotient.mk x))}
lemma aggCount_def {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    aggCount y projEst x = Nat.card {B : kSubspaces m k //
      subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) ≠
        projEst B (quotEquiv B (Submodule.Quotient.mk x))} := by rfl
theorem aggCount_eq_card {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2)
    [Fintype (kSubspaces m k)]
    [DecidablePred fun B : kSubspaces m k ↦
      subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) ≠
        projEst B (quotEquiv B (Submodule.Quotient.mk x))] :
    aggCount y projEst x = (Finset.univ.filter fun B : kSubspaces m k ↦
      subspaceProj B y (quotEquiv B (Submodule.Quotient.mk x)) ≠
        projEst B (quotEquiv B (Submodule.Quotient.mk x))).card := by
  rw [aggCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Flip indicator vector produced by majority-vote aggregation. -/
def aggFlip {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  fun x ↦ if nSubspaces k m < 2 * aggCount y projEst x then 1 else 0
lemma aggFlip_def {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    aggFlip y projEst x = if nSubspaces k m < 2 * aggCount y projEst x then 1 else 0 := by rfl

/-- Updated word $\overline{\mathbf{Y}} = \mathbf{Y} \oplus \mathrm{Flip}$ from aggregation. -/
def aggStep {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 := y + aggFlip y projEst
lemma aggStep_def {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) :
    aggStep y projEst = y + aggFlip y projEst := by rfl
theorem aggCount_add_mem {m k : ℕ} (y c : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    aggCount (y + c) (fun B ↦ projEst B + subspaceProj B c) x = aggCount y projEst x := by
  simp only [aggCount_def, subspaceProj_add, Pi.add_apply, ne_eq, add_left_inj]
theorem aggStep_add_mem {m k : ℕ} (y c : (Fin m → ZMod 2) → ZMod 2)
    (projEst : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) :
    aggStep (y + c) (fun B ↦ projEst B + subspaceProj B c) = aggStep y projEst + c := by
  rw [aggStep_def, show aggFlip (y + c) (fun B ↦ projEst B + subspaceProj B c) =
    aggFlip y projEst from by ext x; simp [aggFlip_def, aggCount_add_mem], aggStep_def]; abel
@[simp] theorem aggStep_zero {m k : ℕ} : aggStep (0 : (Fin m → ZMod 2) → ZMod 2)
    (0 : kSubspaces m k → (Fin (m - k) → ZMod 2) → ZMod 2) = 0 := by
  rw [aggStep_def]; ext x; simp [aggFlip_def, aggCount_def]

/-- Inner iteration loop of the RPA decoder with `iter` remaining outer iterations. -/
def rpaLoop (m r k M_iter iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  match iter with
  | 0 => y
  | n + 1 =>
    let y' := aggStep y fun B ↦
      if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B y)
      else rpaLoop (m - k) (r - k) k M_iter M_iter (subspaceProj B y)
    if y' = y then y else rpaLoop m r k M_iter n y'
termination_by (r, iter)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Nat.lt_succ_self n)

/-- Recursive Projection-Aggregation (RPA) decoder for $\mathrm{RM}(m, r)$. -/
def rpaDecode (m r k M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 := rpaLoop m r k M_iter M_iter y
lemma rpaDecode_def (m r k M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaDecode m r k M_iter y = rpaLoop m r k M_iter M_iter y := by rfl

/-- Single outer RPA step: decode projected words recursively (or via `mlDecode`) and aggregate. -/
def rpaStep (m r k M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    (Fin m → ZMod 2) → ZMod 2 :=
  aggStep y fun B ↦
    if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B y)
    else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B y)
lemma rpaStep_def (m r k M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaStep m r k M_iter y = aggStep y (fun B ↦
      if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B y)
      else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B y)) := by rfl

@[simp] lemma rpaLoop_zero_iter (m r k M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaLoop m r k M_iter 0 y = y := by rw [rpaLoop]
lemma rpaLoop_succ_iter (m r k M_iter n : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaLoop m r k M_iter (n + 1) y = if rpaStep m r k M_iter y = y then y
      else rpaLoop m r k M_iter n (rpaStep m r k M_iter y) := by
  conv_lhs => rw [rpaLoop]
  simp only [rpaStep_def, rpaDecode_def]

@[simp] theorem rpaLoop_zero (m r k M_iter iter : ℕ) : rpaLoop m r k M_iter iter 0 = 0 := by
  induction r using Nat.strong_induction_on generalizing m iter with
  | ind r ihr => induction iter with
    | zero => simp
    | succ n _ =>
      rw [rpaLoop_succ_iter, rpaStep_def, show (fun B : kSubspaces m k ↦
          if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B 0)
          else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B 0)) = 0 from by
        funext B; split_ifs <;> simp only [subspaceProj_zero, rpaDecode_def, mlDecode_zero]
        · rfl
        · exact ihr (r - k) (by omega) (m - k) M_iter, aggStep_zero]; simp
@[simp] theorem rpaStep_zero (m r k M_iter : ℕ) : rpaStep m r k M_iter 0 = 0 := by
  rw [rpaStep_def, show (fun B : kSubspaces m k ↦
      if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B 0)
      else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B 0)) = 0 from by
    funext B; split_ifs <;> simp [rpaDecode_def], aggStep_zero]
@[simp] theorem rpaDecode_zero (m r k M_iter : ℕ) : rpaDecode m r k M_iter 0 = 0 :=
  rpaLoop_zero m r k M_iter M_iter

theorem rpaDecode_eq_zero_of_first_step {m r k M_iter : ℕ} (hM : 1 ≤ M_iter)
    {y : (Fin m → ZMod 2) → ZMod 2} (hstep : rpaStep m r k M_iter y = 0) :
    rpaDecode m r k M_iter y = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : M_iter ≠ 0) with ⟨n, hn⟩
  rw [hn] at hstep; rw [rpaDecode_def, hn, rpaLoop_succ_iter, hstep]
  split_ifs with h <;> [exact h.symm; exact rpaLoop_zero m r k n.succ n]

private lemma rpa_add_mem_aux : ∀ r m k M_iter : ℕ, 1 ≤ k → 1 ≤ r → k ∣ r - 1 →
    ∀ c : (Fin m → ZMod 2) → ZMod 2, c ∈ rmCode m r →
      (∀ y, rpaStep m r k M_iter (y + c) = rpaStep m r k M_iter y + c) ∧
      (∀ iter y, rpaLoop m r k M_iter iter (y + c) = rpaLoop m r k M_iter iter y + c) := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ihr =>
    intro m k M_iter hk hr hdvd c hc
    have hstep (y : (Fin m → ZMod 2) → ZMod 2) :
        rpaStep m r k M_iter (y + c) = rpaStep m r k M_iter y + c := by
      rw [rpaStep_def, rpaStep_def, show (fun B : kSubspaces m k ↦
          if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B (y + c))
          else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B (y + c))) =
          (fun B : kSubspaces m k ↦
            (if k = 0 ∨ r ≤ k + 1 then mlDecode (m - k) (subspaceProj B y)
             else rpaDecode (m - k) (r - k) k M_iter (subspaceProj B y)) +
            subspaceProj B c) from by
        funext B; have hsub := subspaceProj_mem_rmCode (r : ℤ) B hc
        split_ifs with h
        · exact (subspaceProj_add B y c).symm ▸ mlDecode_add_mem (subspaceProj B y)
            (TauCeti.reedMullerCode_mono (ZMod 2) (by omega) (m - k) hsub)
        · obtain ⟨t, ht⟩ := hdvd
          have hdvd' : k ∣ (r - k) - 1 := ⟨t - 1, by rw [Nat.mul_sub_one, ← ht]; omega⟩
          rw [subspaceProj_add, rpaDecode_def, rpaDecode_def]
          exact (ihr (r - k) (by omega) (m - k) k M_iter hk (by omega) hdvd' (subspaceProj B c)
            (by simpa [Nat.cast_sub (by omega : k ≤ r)] using hsub)).2 M_iter _,
        aggStep_add_mem]
    refine ⟨hstep, fun iter ↦ ?_⟩
    induction iter with
    | zero => intro y; simp
    | succ n ihn =>
      intro y; rw [rpaLoop_succ_iter, rpaLoop_succ_iter, hstep]
      by_cases hfix : rpaStep m r k M_iter y = y <;> simp [hfix, ihn]

theorem rpaStep_add_mem {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hdvd : k ∣ r - 1)
    (y : (Fin m → ZMod 2) → ZMod 2) {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    rpaStep m r k M_iter (y + c) = rpaStep m r k M_iter y + c :=
  (rpa_add_mem_aux r m k M_iter hk hr hdvd c hc).1 y
theorem rpaDecode_add_mem {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hdvd : k ∣ r - 1)
    (y : (Fin m → ZMod 2) → ZMod 2) {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    rpaDecode m r k M_iter (y + c) = rpaDecode m r k M_iter y + c :=
  (rpa_add_mem_aux r m k M_iter hk hr hdvd c hc).2 M_iter y

/-- Probability of RPA decoding error upon transmitting `c` over $\mathrm{BSC}(p)$. -/
def rpaErrorProb (m r k M_iter : ℕ) (p : unitInterval) (c : (Fin m → ZMod 2) → ZMod 2) : ℝ :=
  (bscMeasure m p).real {ν | rpaDecode m r k M_iter (c + ν) ≠ c}
lemma rpaErrorProb_def (m r k M_iter : ℕ) (p : unitInterval) (c : (Fin m → ZMod 2) → ZMod 2) :
    rpaErrorProb m r k M_iter p c =
      (bscMeasure m p).real {ν | rpaDecode m r k M_iter (c + ν) ≠ c} := by rfl

/-- Uniform-codeword error probability $P_{\mathrm{err}}(\mathrm{RM}(m, r))$ under RPA. -/
def rpaCodeErrorProb (m r k M_iter : ℕ) (p : unitInterval) : ℝ :=
  (∑ᶠ c : rmCode m r, rpaErrorProb m r k M_iter p c.1) / (Nat.card (rmCode m r) : ℝ)
lemma rpaCodeErrorProb_def (m r k M_iter : ℕ) (p : unitInterval) :
    rpaCodeErrorProb m r k M_iter p =
      (∑ᶠ c : rmCode m r, rpaErrorProb m r k M_iter p c.1) / (Nat.card (rmCode m r) : ℝ) := by rfl

theorem rpaErrorProb_eq_zero {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hdvd : k ∣ r - 1)
    (p : unitInterval) {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    rpaErrorProb m r k M_iter p c = rpaErrorProb m r k M_iter p 0 := by
  simp only [rpaErrorProb_def, zero_add]; congr 1
  ext ν; simp [add_comm c ν, rpaDecode_add_mem hk hr hdvd ν hc]

theorem rpaCodeErrorProb_eq_zero {m r k M_iter : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hdvd : k ∣ r - 1)
    (p : unitInterval) : rpaCodeErrorProb m r k M_iter p = rpaErrorProb m r k M_iter p 0 := by
  classical
  have hpos : (0 : ℝ) < (Nat.card (rmCode m r) : ℝ) :=
    Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨0, Submodule.zero_mem _⟩, inferInstance⟩)
  rw [rpaCodeErrorProb_def, finsum_eq_sum_of_fintype, sum_congr rfl fun c _ ↦
    rpaErrorProb_eq_zero hk hr hdvd p c.2, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]; field_simp

end Papers.arxiv_2412_08129

end
