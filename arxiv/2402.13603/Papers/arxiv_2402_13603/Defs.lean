module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Xiao Ma, "Coding Theorems for
   Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels",
   arXiv:2402.13603 (v1), https://arxiv.org/abs/2402.13603v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.OutputSymmetric
public import PaperLib.InformationTheory.Entropy.TypicalSet
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Definitions for Repetition and Superposition (RaS) and Conv-RaS Codes

Canonical carriers and definitions for the system model, binary repetition-and-superposition (RaS)
and convolutional RaS (Conv-RaS) code ensembles, circulant permutation matrix (CPM) / permutation
superposition realizations, associated parity-check codes, partial mutual information, and partial
Gallager error exponents from `arXiv:2402.13603v1`.

## Main declarations

- `bernoulliPMF`: Bernoulli distribution over `ZMod 2` with parameter `p ∈ [0, 1]`.
- `sysGeneratorMatrix`, `condFer`, `fer`, `ber`: systematic linear coding model, conditional and
  average frame-error rates, and bit-error rate.
- `lowWeightCols`, `subblockSplit`, `subblockJoin`, `rasBlock`, `fromRaSBlocks`, `IsRaSBlockMatrix`,
  `rasEnsemblePMF`, `circulantPermMatrix`, `permRepetitionSuperposition`: low-weight columns
  `\mathcal{K}`, block RaS generator ensemble, and CPM/permutation superposition realization.
- `weightProfile`, `weightProfileHammingWeight`, `parityBitProb`: sub-block weight profiles and
  parity bit Bernoulli probability `\rho(w)`.
- `rasParityCheckCode`, `parityCheckRate`: parity-check code `\mathscr{C} = \ker(G^T)`.
- `ConvRaSMatrix`, `IsTruncConvRaSMatrix`, `truncConvRaSEnsemblePMF`, `firstErrorEventProb`,
  `delayShift`, `timeInvariantConvRaSEncode`: Conv-RaS ensemble, first error event probability, and
  time-invariant delay representation.
- `partialMutualInfo₀`, `partialMutualInfo₁`, `partialGallagerE₀`, `partialErrorExponent`,
  `convPartialErrorExponent`: partial mutual information and partial Gallager error exponents.

## Source correspondence

From `arXiv:2402.13603v1`:
- Section II.B: `sysGeneratorMatrix`, `condFer`, `fer`, `ber`.
- Section II.C & Remark: `lowWeightCols`, `IsRaSBlockMatrix`, `rasEnsemblePMF`,
  `circulantPermMatrix`, `permRepetitionSuperposition`, `weightProfile`.
- Section III.A: `rasParityCheckCode`, `parityCheckRate`.
- Section III.B: `ConvRaSMatrix`, `IsTruncConvRaSMatrix`,
  `truncConvRaSEnsemblePMF`, `firstErrorEventProb`.
- Section IV.A-B (`\label{I_{0}}`, , ): `partialMutualInfo₀`,
  `partialMutualInfo₁`, `parityBitProb`, `partialGallagerE₀`, `partialErrorExponent`.
- Section IV.D & Section V: `convPartialErrorExponent`, `delayShift`, `timeInvariantConvRaSEncode`.

## Formalization Notes

None in definitions; endpoint singularities at `p = 1` and Conv-RaS proof gaps are isolated in
downstream theorem modules and `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory

namespace Papers.arxiv_2402_13603

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa [ZMod.val_zero] using h))
  · exact Or.inr (ZMod.val_injective 2 (by simpa [ZMod.val_one] using h))

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have heq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [heq, Finset.sum_pair (by decide)]

/-! ### 1. Bernoulli distribution over `ZMod 2` -/

section BernoulliPMF

/-- Bernoulli distribution over `ZMod 2` assigning probability `1 - p` to `0` and `p` to `1`. -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun x : ZMod 2 ↦ ENNReal.ofReal (if x = 0 then 1 - p else p)) (by
    rw [sum_zmod2]
    simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

/-- Definitional unfolding of `bernoulliPMF`. -/
lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 =
      PMF.ofFintype (fun x : ZMod 2 ↦ ENNReal.ofReal (if x = 0 then 1 - p else p)) (by
        rw [sum_zmod2]; simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1]) := by rfl

/-- Pointwise mass of `bernoulliPMF p hp0 hp1`. -/
@[simp, grind =] theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) :
    bernoulliPMF p hp0 hp1 x = ENNReal.ofReal (if x = 0 then 1 - p else p) := by rfl

/-- Real-valued pointwise mass of `bernoulliPMF p hp0 hp1`. -/
theorem toReal_bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ZMod 2) :
    (bernoulliPMF p hp0 hp1 x).toReal = if x = 0 then 1 - p else p := by
  rw [bernoulliPMF_apply, ENNReal.toReal_ofReal]; split_ifs <;> linarith

/-- `bernoulliPMF` at `p = 0` equals `PMF.pure 0`. -/
@[simp] theorem bernoulliPMF_zero : bernoulliPMF 0 le_rfl zero_le_one = PMF.pure 0 := by
  ext x; rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [PMF.pure_apply]

/-- `bernoulliPMF` at `p = 1` equals `PMF.pure 1`. -/
@[simp] theorem bernoulliPMF_one : bernoulliPMF 1 zero_le_one le_rfl = PMF.pure 1 := by
  ext x; rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [PMF.pure_apply]

/-- `bernoulliPMF` at `p = 1 / 2` equals `PMF.uniformFintype (ZMod 2)`. -/
theorem bernoulliPMF_half :
    bernoulliPMF (1 / 2) (by norm_num) (by norm_num) = PMF.uniformFintype (ZMod 2) := by
  ext x
  rw [bernoulliPMF_apply, PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp only [ite_true, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hhalf]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ite_false, hhalf]

end BernoulliPMF

/-! ### 2. System model, frame error rate (FER), and bit error rate (BER) -/

section SystemModel

variable {V Y : Type*} [Fintype V] [Fintype Y]

/-- Systematic linear code generator matrix `[\mathbf{I}\;\mathbf{G}]` of size
`K × (K + M)` over `ZMod 2`. -/
def sysGeneratorMatrix {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    Matrix (Fin K) (Fin K ⊕ Fin M) (ZMod 2) :=
  Matrix.fromCols (1 : Matrix (Fin K) (Fin K) (ZMod 2)) G

/-- Definitional unfolding of `sysGeneratorMatrix`. -/
lemma sysGeneratorMatrix_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    sysGeneratorMatrix G = Matrix.fromCols (1 : Matrix (Fin K) (Fin K) (ZMod 2)) G := by rfl

/-- Encoding a message `u` by `sysGeneratorMatrix G` produces `(u, u ᵥ* G)`. -/
@[simp, grind =] theorem vecMul_sysGeneratorMatrix {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (u : Fin K → ZMod 2) : u ᵥ* sysGeneratorMatrix G = Sum.elim u (u ᵥ* G) := by
  rw [sysGeneratorMatrix_def, Matrix.vecMul_fromCols, Matrix.vecMul_one]

/-- Conditional frame error rate `Pr{error | u^K}` for a fixed message `u`, parity matrix `G`,
and decoder `dec`. -/
def condFer {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) (u : Fin K → ZMod 2) : ℝ :=
  ∑ v : Fin K → V, ∑ y : Fin M → Y,
    if dec v y = u then 0 else (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal

/-- Definitional unfolding of `condFer`. -/
lemma condFer_def {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) (u : Fin K → ZMod 2) :
    condFer W₁ W₂ G dec u = ∑ v : Fin K → V, ∑ y : Fin M → Y,
      if dec v y = u then 0 else
        (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal := by rfl

/-- Average frame error rate (FER) over i.i.d. `pU` message vectors `u^K`. -/
def fer {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) : ℝ :=
  ∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal * condFer W₁ W₂ G dec u

/-- Definitional unfolding of `fer`. -/
lemma fer_def {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    fer W₁ W₂ pU G dec =
      ∑ u : Fin K → ZMod 2,
        (PMF.pi (fun _ : Fin K ↦ pU) u).toReal * condFer W₁ W₂ G dec u := by rfl

/-- Average bit error rate (BER) `E[W_H(dec(V^K, Y^M) + U^K)] / K`. -/
def ber {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) : ℝ :=
  (∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal *
    ∑ v : Fin K → V, ∑ y : Fin M → Y,
      (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal *
        (hammingNorm (dec v y + u) : ℝ)) / (K : ℝ)

/-- Definitional unfolding of `ber`. -/
lemma ber_def {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    ber W₁ W₂ pU G dec = (∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal *
      ∑ v : Fin K → V, ∑ y : Fin M → Y,
        (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal *
          (hammingNorm (dec v y + u) : ℝ)) / (K : ℝ) := by rfl

theorem condFer_nonneg {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) (u : Fin K → ZMod 2) :
    0 ≤ condFer W₁ W₂ G dec u := by
  rw [condFer_def]
  refine Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs <;> positivity

theorem condFer_le_one {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) (u : Fin K → ZMod 2) :
    condFer W₁ W₂ G dec u ≤ 1 := by
  calc condFer W₁ W₂ G dec u
      ≤ ∑ v : Fin K → V, ∑ y : Fin M → Y,
          (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal := by
        rw [condFer_def]
        refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        by_cases h : dec v y = u
        · simp only [h, ite_true]
          exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · simp only [h, ite_false, le_rfl]
    _ = (∑ v : Fin K → V, (dmcExtend K W₁ u v).toReal) *
          (∑ y : Fin M → Y, (dmcExtend M W₂ (u ᵥ* G) y).toReal) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.mul_sum]
    _ = 1 := by
        rw [(dmcExtend K W₁ u).sum_toReal_eq_one, (dmcExtend M W₂ (u ᵥ* G)).sum_toReal_eq_one,
          mul_one]

theorem fer_nonneg {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2))
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    0 ≤ fer W₁ W₂ pU G dec := by
  rw [fer_def]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (condFer_nonneg W₁ W₂ G dec u)

theorem fer_le_one {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2))
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    fer W₁ W₂ pU G dec ≤ 1 := by
  rw [fer_def]
  calc ∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal * condFer W₁ W₂ G dec u
      ≤ ∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal * 1 :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (condFer_le_one W₁ W₂ G dec u)
          ENNReal.toReal_nonneg
    _ = 1 := by
        simp_rw [mul_one]
        exact (PMF.pi (fun _ : Fin K ↦ pU)).sum_toReal_eq_one

theorem ber_nonneg {K M : ℕ} (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2))
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    0 ≤ ber W₁ W₂ pU G dec := by
  rw [ber_def]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_)
    (Nat.cast_nonneg K)
  exact Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun y _ ↦ by positivity

theorem ber_le_fer {K M : ℕ} (hK : 0 < K) (W₁ : DiscreteChannel (ZMod 2) V)
    (W₂ : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2))
    (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (dec : (Fin K → V) → (Fin M → Y) → (Fin K → ZMod 2)) :
    ber W₁ W₂ pU G dec ≤ fer W₁ W₂ pU G dec := by
  rw [ber_def, div_le_iff₀ (Nat.cast_pos.mpr hK), fer_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [condFer_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases h : dec v y = u
  · have hz : u + u = 0 := by
      ext i
      rcases zmod2_eq_zero_or_one (u i) with hi | hi
      · simp only [Pi.add_apply, Pi.zero_apply, hi]; decide
      · simp only [Pi.add_apply, Pi.zero_apply, hi]; decide
    simp [h, hz]
  · simp only [h, ↓reduceIte]
    have hnorm : hammingNorm (dec v y + u) ≤ K := by
      simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := dec v y + u))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnorm) (by positivity)

end SystemModel

/-! ### 3. Low-weight columns `\mathcal{K}_k`, RaS ensemble, and CPM superposition -/

section RaSEnsemble

/-- The finite set `\mathcal{K}_k = \{v ∈ \mathbb{F}_2^k | W_H(v) ≤ 1\}` of binary column
vectors of Hamming weight at most `1`. -/
def lowWeightCols (k : ℕ) : Finset (Fin k → ZMod 2) :=
  Finset.univ.filter fun v : Fin k → ZMod 2 ↦ hammingNorm v ≤ 1

/-- Definitional unfolding of `lowWeightCols`. -/
lemma lowWeightCols_def (k : ℕ) :
    lowWeightCols k = Finset.univ.filter fun v : Fin k → ZMod 2 ↦ hammingNorm v ≤ 1 := by rfl

/-- Membership characterization of `lowWeightCols k`. -/
@[simp, grind =] theorem mem_lowWeightCols_iff {k : ℕ} {v : Fin k → ZMod 2} :
    v ∈ lowWeightCols k ↔ hammingNorm v ≤ 1 := by simp [lowWeightCols_def]

private def optionToLowWeightCol (k : ℕ) : Option (Fin k) → Fin k → ZMod 2
  | none => 0
  | some i => Pi.single i 1

private lemma optionToLowWeightCol_mem (k : ℕ) (o : Option (Fin k)) :
    optionToLowWeightCol k o ∈ lowWeightCols k := by
  rw [mem_lowWeightCols_iff]
  cases o with
  | none => simp [optionToLowWeightCol]
  | some i =>
    have hsupp : (Function.support (Pi.single i (1 : ZMod 2))) = {i} := by
      ext j; simp [eq_comm]
    rw [optionToLowWeightCol, TauCeti.hammingNorm_eq_ncard_support, hsupp, Set.ncard_singleton]

private lemma optionToLowWeightCol_injective (k : ℕ) :
    Function.Injective (optionToLowWeightCol k) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂
  · rfl
  · rename_i i
    have h0 := congrFun h i
    simp [optionToLowWeightCol] at h0
  · rename_i i
    have h0 := congrFun h i
    simp [optionToLowWeightCol] at h0
  · rename_i i j
    have h0 := congrFun h i
    simp only [optionToLowWeightCol, Pi.single_apply, ite_true] at h0
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij] at h0

private lemma optionToLowWeightCol_surjective (k : ℕ) {v : Fin k → ZMod 2}
    (hv : v ∈ lowWeightCols k) : ∃ o : Option (Fin k), optionToLowWeightCol k o = v := by
  classical
  rw [mem_lowWeightCols_iff] at hv
  by_cases hv0 : v = 0
  · exact ⟨none, hv0.symm⟩
  · have hcard : (Finset.univ.filter fun i : Fin k ↦ v i ≠ 0).card = 1 := by
      have h1 : (Finset.univ.filter fun i : Fin k ↦ v i ≠ 0).card ≤ 1 := by
        rw [TauCeti.hammingNorm_eq_ncard_support, Set.ncard_eq_toFinset_card'] at hv
        have hfeq : (Finset.univ.filter fun i : Fin k ↦ v i ≠ 0) =
            (Function.support v).toFinset := by
          ext x; simp [Function.mem_support]
        rwa [hfeq]
      have h2 : 0 < (Finset.univ.filter fun i : Fin k ↦ v i ≠ 0).card := by
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨some i, ?_⟩
    ext j
    have hmem : j ∈ Finset.univ.filter (fun t : Fin k ↦ v t ≠ 0) ↔ j = i := by rw [hi]; simp
    by_cases hji : j = i
    · subst hji
      have hne : v j ≠ 0 := (Finset.mem_filter.mp (hmem.mpr rfl)).2
      rcases zmod2_eq_zero_or_one (v j) with h0 | h1
      · exact absurd h0 hne
      · simp [optionToLowWeightCol, h1]
    · have heq0 : v j = 0 := by
        by_contra hne
        exact hji (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      simp [optionToLowWeightCol, hji, heq0]

/-- Explicit bijection between `Option (Fin k)` and `lowWeightCols k`. -/
def lowWeightColsEquiv (k : ℕ) : Option (Fin k) ≃ lowWeightCols k :=
  Equiv.ofBijective (fun o ↦ ⟨optionToLowWeightCol k o, optionToLowWeightCol_mem k o⟩)
    ⟨fun o₁ o₂ h ↦ optionToLowWeightCol_injective k (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       obtain ⟨o, ho⟩ := optionToLowWeightCol_surjective k hv
       exact ⟨o, Subtype.ext ho⟩⟩

@[simp] theorem lowWeightColsEquiv_none (k : ℕ) :
    (lowWeightColsEquiv k none : Fin k → ZMod 2) = 0 := by rfl

@[simp] theorem lowWeightColsEquiv_some (k : ℕ) (i : Fin k) :
    (lowWeightColsEquiv k (some i) : Fin k → ZMod 2) = Pi.single i 1 := by rfl

/-- Cardinality of `\mathcal{K}_k`: `(lowWeightCols k).card = k + 1`. -/
@[simp] theorem card_lowWeightCols (k : ℕ) : (lowWeightCols k).card = k + 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (lowWeightColsEquiv k), Fintype.card_option,
    Fintype.card_fin]

instance instNonemptyLowWeightCols (k : ℕ) : Nonempty (lowWeightCols k) :=
  ⟨⟨0, by simp⟩⟩

/-- The zero vector belongs to `lowWeightCols k`. -/
theorem zero_mem_lowWeightCols (k : ℕ) : (0 : Fin k → ZMod 2) ∈ lowWeightCols k := by
  simp

/-- Extract the `i`-th length-`k` sub-block of a vector `u : Fin ((m + 1) * k) → R`. -/
def subblockSplit {R : Type*} {k m : ℕ} (u : Fin ((m + 1) * k) → R) (i : Fin (m + 1)) :
    Fin k → R := fun a ↦ u (finProdFinEquiv (i, a))

/-- Definitional unfolding of `subblockSplit`. -/
lemma subblockSplit_def {R : Type*} {k m : ℕ} (u : Fin ((m + 1) * k) → R) (i : Fin (m + 1)) :
    subblockSplit u i = fun a ↦ u (finProdFinEquiv (i, a)) := by rfl

@[simp, grind =] theorem subblockSplit_apply {R : Type*} {k m : ℕ}
    (u : Fin ((m + 1) * k) → R) (i : Fin (m + 1)) (a : Fin k) :
    subblockSplit u i a = u (finProdFinEquiv (i, a)) := by rfl

/-- Join `m + 1` sub-blocks of length `k` into a single length-`(m + 1) * k` vector. -/
def subblockJoin {R : Type*} {k m : ℕ} (f : Fin (m + 1) → Fin k → R) :
    Fin ((m + 1) * k) → R := fun idx ↦ f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

lemma subblockJoin_def {R : Type*} {k m : ℕ} (f : Fin (m + 1) → Fin k → R) :
    subblockJoin f = fun idx ↦ f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl

@[simp, grind =] theorem subblockSplit_subblockJoin {R : Type*} {k m : ℕ}
    (f : Fin (m + 1) → Fin k → R) (i : Fin (m + 1)) :
    subblockSplit (subblockJoin f) i = f i := by
  ext a
  rw [subblockSplit_apply, subblockJoin_def]
  simp only [Equiv.symm_apply_apply]

@[simp, grind =] theorem subblockJoin_subblockSplit {R : Type*} {k m : ℕ}
    (u : Fin ((m + 1) * k) → R) : subblockJoin (subblockSplit u) = u := by
  ext idx
  rw [subblockJoin_def]
  dsimp only
  rw [subblockSplit_apply]
  exact congrArg u (finProdFinEquiv.apply_symm_apply idx)

@[simp] theorem subblockSplit_zero {R : Type*} [Zero R] {k m : ℕ} (i : Fin (m + 1)) :
    subblockSplit (0 : Fin ((m + 1) * k) → R) i = 0 := by rfl

@[simp] theorem subblockSplit_add {R : Type*} [Add R] {k m : ℕ}
    (u v : Fin ((m + 1) * k) → R) (i : Fin (m + 1)) :
    subblockSplit (u + v) i = subblockSplit u i + subblockSplit v i := by rfl

/-- Extract the `(i, j)` submatrix block of size `k × r` from an `((m + 1) * k) × ((m + 1) * r)`
matrix. -/
def rasBlock {R : Type*} {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R) (i j : Fin (m + 1)) :
    Matrix (Fin k) (Fin r) R :=
  Matrix.of fun a b ↦ G (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))

/-- Definitional unfolding of `rasBlock`. -/
lemma rasBlock_def {R : Type*} {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R) (i j : Fin (m + 1)) :
    rasBlock G i j =
      Matrix.of fun a b ↦ G (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by rfl

@[simp, grind =] theorem rasBlock_apply {R : Type*} {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R) (i j : Fin (m + 1))
    (a : Fin k) (b : Fin r) :
    rasBlock G i j a b = G (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by rfl

/-- Assemble an `((m + 1) * k) × ((m + 1) * r)` block matrix from blocks `B i j`. -/
def fromRaSBlocks {R : Type*} {k r m : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin r) R) :
    Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R :=
  Matrix.of fun row col ↦
    B (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1
      (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2

lemma fromRaSBlocks_def {R : Type*} {k r m : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin r) R) :
    fromRaSBlocks B = Matrix.of fun row col ↦
      B (finProdFinEquiv.symm row).1 (finProdFinEquiv.symm col).1
        (finProdFinEquiv.symm row).2 (finProdFinEquiv.symm col).2 := by rfl

@[simp, grind =] theorem rasBlock_fromRaSBlocks {R : Type*} {k r m : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin r) R) (i j : Fin (m + 1)) :
    rasBlock (fromRaSBlocks B) i j = B i j := by
  ext a b
  rw [rasBlock_apply, fromRaSBlocks_def, Matrix.of_apply]
  simp only [Equiv.symm_apply_apply]

@[simp, grind =] theorem fromRaSBlocks_rasBlock {R : Type*} {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R) :
    fromRaSBlocks (rasBlock G) = G := by
  ext row col
  rw [fromRaSBlocks_def, Matrix.of_apply, rasBlock_apply,
    finProdFinEquiv.apply_symm_apply row, finProdFinEquiv.apply_symm_apply col]

/-- Block-matrix multiplication identity: the `j`-th output sub-block of `u ᵥ* G` equals
`∑ i, subblockSplit u i ᵥ* rasBlock G i j`. -/
theorem subblockSplit_vecMul {R : Type*} [Semiring R] {k r m : ℕ}
    (u : Fin ((m + 1) * k) → R) (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) R)
    (j : Fin (m + 1)) :
    subblockSplit (u ᵥ* G) j = ∑ i : Fin (m + 1), subblockSplit u i ᵥ* rasBlock G i j := by
  ext b
  simp only [subblockSplit_apply, Matrix.vecMul, dotProduct, Finset.sum_apply, rasBlock_apply]
  let e : Fin (m + 1) × Fin k ≃ Fin ((m + 1) * k) := finProdFinEquiv
  rw [← Fintype.sum_equiv e (fun p ↦ u (e p) * G (e p) (finProdFinEquiv (j, b)))
    (fun idx ↦ u idx * G idx (finProdFinEquiv (j, b))) (fun _ ↦ rfl), Fintype.sum_prod_type]

/-- Predicate characterizing block RaS generator matrices: every column of every `k × r` block
`rasBlock G i j` belongs to `lowWeightCols k`. -/
def IsRaSBlockMatrix (k r m : ℕ)
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)) : Prop :=
  ∀ (i j : Fin (m + 1)) (c : Fin r), (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k

lemma isRaSBlockMatrix_def (k r m : ℕ)
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)) :
    IsRaSBlockMatrix k r m G =
      ∀ (i j : Fin (m + 1)) (c : Fin r),
        (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k := by rfl

@[simp, grind =] theorem isRaSBlockMatrix_iff {k r m : ℕ}
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)} :
    IsRaSBlockMatrix k r m G ↔
      ∀ (i j : Fin (m + 1)) (c : Fin r),
        (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k := by
  rw [isRaSBlockMatrix_def]

/-- Bijection between block RaS matrices and column assignments into `lowWeightCols k`. -/
def rasMatrixEquiv (k r m : ℕ) :
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsRaSBlockMatrix k r m G} ≃
      ((Fin (m + 1) × Fin (m + 1) × Fin r) → lowWeightCols k) where
  toFun G := fun ⟨i, j, c⟩ ↦ ⟨fun a ↦ rasBlock G.1 i j a c, (isRaSBlockMatrix_iff.mp G.2) i j c⟩
  invFun f := ⟨fromRaSBlocks fun i j ↦ Matrix.of fun a c ↦ (f (i, j, c)).1 a,
    isRaSBlockMatrix_iff.mpr fun i j c ↦ by
      rw [rasBlock_fromRaSBlocks]
      exact (f (i, j, c)).2⟩
  left_inv G := by
    ext row col
    change fromRaSBlocks (fun i j ↦ Matrix.of fun a c ↦ rasBlock G.1 i j a c) row col =
      G.1 row col
    rw [fromRaSBlocks_def, Matrix.of_apply]
    simp only [Matrix.of_apply, rasBlock_apply, finProdFinEquiv.apply_symm_apply]
  right_inv f := by
    ext ⟨i, j, c⟩ a
    change fromRaSBlocks (fun i j ↦ Matrix.of fun a c ↦ (f (i, j, c)).1 a)
      (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) = (f (i, j, c)).1 a
    rw [fromRaSBlocks_def, Matrix.of_apply]
    simp

instance instFintypeRaSBlockMatrix (k r m : ℕ) :
    Fintype {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
      IsRaSBlockMatrix k r m G} :=
  Fintype.ofEquiv _ (rasMatrixEquiv k r m).symm

instance instNonemptyRaSBlockMatrix (k r m : ℕ) :
    Nonempty {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
      IsRaSBlockMatrix k r m G} :=
  ⟨⟨0, isRaSBlockMatrix_iff.mpr fun _ _ _ ↦ by
    change (fun _ : Fin k ↦ (0 : ZMod 2)) ∈ lowWeightCols k
    exact zero_mem_lowWeightCols k⟩⟩

/-- Uniform probability distribution over the block RaS matrix ensemble. -/
def rasEnsemblePMF (k r m : ℕ) :
    PMF {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsRaSBlockMatrix k r m G} :=
  PMF.uniformFintype _

lemma rasEnsemblePMF_def (k r m : ℕ) :
    rasEnsemblePMF k r m = PMF.uniformFintype _ := by rfl

@[simp] theorem rasEnsemblePMF_map_equiv (k r m : ℕ) :
    (rasEnsemblePMF k r m).map (rasMatrixEquiv k r m) = PMF.uniformFintype _ := by
  classical
  ext f
  rw [rasEnsemblePMF_def, PMF.map_apply, tsum_eq_single ((rasMatrixEquiv k r m).symm f)]
  · rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_congr (rasMatrixEquiv k r m)]
    simp
  · intro G hG
    have hne : f ≠ rasMatrixEquiv k r m G := fun h ↦ hG (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

/-- Circulant permutation matrix of size `k × k` with cyclic shift `s : ZMod k`
(Section II.A and Remark on Section II.C). -/
def circulantPermMatrix (k : ℕ) (s : ZMod k) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun a b ↦ if (b : ZMod k) = (a : ZMod k) + s then 1 else 0

lemma circulantPermMatrix_def (k : ℕ) (s : ZMod k) :
    circulantPermMatrix k s =
      Matrix.of fun (a b : Fin k) ↦ if (b : ZMod k) = (a : ZMod k) + s then 1 else 0 := by rfl

@[simp, grind =] theorem circulantPermMatrix_apply (k : ℕ) (s : ZMod k) (a b : Fin k) :
    circulantPermMatrix k s a b = if (b : ZMod k) = (a : ZMod k) + s then 1 else 0 := by rfl

/-- Every column of a circulant permutation matrix (or zero matrix) belongs to `lowWeightCols k`. -/
theorem circulantPermMatrix_col_mem_lowWeightCols (k : ℕ) [NeZero k] (s : ZMod k) (c : Fin k) :
    (fun a : Fin k ↦ circulantPermMatrix k s a c) ∈ lowWeightCols k := by
  have hsingle : (fun a : Fin k ↦ circulantPermMatrix k s a c) =
      Pi.single ⟨((c : ZMod k) - s).val, ZMod.val_lt _⟩ (1 : ZMod 2) := by
    ext a
    simp only [circulantPermMatrix, Matrix.of_apply, Pi.single_apply]
    have hval : ((c : ZMod k) = (a : ZMod k) + s) ↔
        (a = ⟨((c : ZMod k) - s).val, ZMod.val_lt _⟩) := by
      constructor
      · intro h
        have ha : (a : ZMod k) = (c : ZMod k) - s := eq_sub_of_add_eq h.symm
        ext
        change a.1 = ((c : ZMod k) - s).val
        rw [← ha, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
      · intro h
        have ha : (a : ZMod k) = (c : ZMod k) - s := by
          have h1 : a.1 = ((c : ZMod k) - s).val := congrArg Fin.val h
          rw [← ZMod.natCast_zmod_val ((a : ℕ) : ZMod k), ZMod.val_natCast,
            Nat.mod_eq_of_lt a.isLt, h1, ZMod.natCast_zmod_val]
        rw [ha]; ring
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hval.mp h₁) h₂
    · exact absurd (hval.mpr h₂) h₁
    · rfl
  rw [hsingle]
  exact (lowWeightColsEquiv k (some ⟨((c : ZMod k) - s).val, ZMod.val_lt _⟩)).2

/-- Repetition-and-superposition encoding (Figure 2, Remark L181) using `k × k` permutation
matrices `P i j`: repeating each sub-block `u i`, permuting by `P i j`, and superposing over `i`. -/
def permRepetitionSuperposition {k m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin k) (ZMod 2))
    (u : Fin ((m + 1) * k) → ZMod 2) (j : Fin (m + 1)) : Fin k → ZMod 2 :=
  ∑ i : Fin (m + 1), subblockSplit u i ᵥ* P i j

lemma permRepetitionSuperposition_def {k m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin k) (ZMod 2))
    (u : Fin ((m + 1) * k) → ZMod 2) (j : Fin (m + 1)) :
    permRepetitionSuperposition P u j = ∑ i : Fin (m + 1), subblockSplit u i ᵥ* P i j := by rfl

theorem fromRaSBlocks_isRaSBlockMatrix_of_circulant {k m : ℕ} [NeZero k]
    (optShift : Fin (m + 1) → Fin (m + 1) → Option (ZMod k)) :
    let B : Fin (m + 1) → Fin (m + 1) → Matrix (Fin k) (Fin k) (ZMod 2) :=
      fun i j ↦ match optShift i j with
        | none => 0
        | some s => circulantPermMatrix k s
    IsRaSBlockMatrix k k m (fromRaSBlocks B) ∧
      ∀ u j, subblockSplit (u ᵥ* fromRaSBlocks B) j = permRepetitionSuperposition B u j := by
  intro B
  refine ⟨isRaSBlockMatrix_iff.mpr fun i j c ↦ ?_, fun u j ↦ ?_⟩
  · rw [rasBlock_fromRaSBlocks]
    cases h : optShift i j with
    | none =>
      simp only [B, h, Matrix.zero_apply]
      exact zero_mem_lowWeightCols k
    | some s => simp only [B, h]; exact circulantPermMatrix_col_mem_lowWeightCols k s c
  · rw [subblockSplit_vecMul]; simp_rw [rasBlock_fromRaSBlocks]; rfl

end RaSEnsemble

/-! ### 4. Sub-block weight profile and parity-bit probability `\rho(w)` -/

section WeightProfile

/-- Sub-block Hamming weight profile `w_i = W_H(u^{(i)})` for `0 ≤ i ≤ m`. -/
def weightProfile {k m : ℕ} (u : Fin ((m + 1) * k) → ZMod 2) : Fin (m + 1) → ℕ :=
  fun i ↦ hammingNorm (subblockSplit u i)

lemma weightProfile_def {k m : ℕ} (u : Fin ((m + 1) * k) → ZMod 2) :
    weightProfile u = fun i ↦ hammingNorm (subblockSplit u i) := by rfl

@[simp, grind =] theorem weightProfile_apply {k m : ℕ} (u : Fin ((m + 1) * k) → ZMod 2)
    (i : Fin (m + 1)) : weightProfile u i = hammingNorm (subblockSplit u i) := by rfl

theorem weightProfile_le {k m : ℕ} (u : Fin ((m + 1) * k) → ZMod 2) (i : Fin (m + 1)) :
    weightProfile u i ≤ k := by
  simpa [weightProfile_apply, Fintype.card_fin] using
    (hammingNorm_le_card_fintype (x := subblockSplit u i))

theorem weightProfile_zero {k m : ℕ} :
    weightProfile (0 : Fin ((m + 1) * k) → ZMod 2) = 0 := by
  ext i; simp [weightProfile_apply]

/-- Number of nonzero components of a weight profile `w : Fin t → ℕ`, denoted `W_H(w)`. -/
def weightProfileHammingWeight {t : ℕ} (w : Fin t → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ w i ≠ 0).card

lemma weightProfileHammingWeight_def {t : ℕ} (w : Fin t → ℕ) :
    weightProfileHammingWeight w = (Finset.univ.filter fun i : Fin t ↦ w i ≠ 0).card := by rfl

theorem weightProfileHammingWeight_eq_zero_iff {t : ℕ} {w : Fin t → ℕ} :
    weightProfileHammingWeight w = 0 ↔ w = 0 := by
  rw [weightProfileHammingWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

theorem weightProfile_eq_zero_iff {k m : ℕ} {u : Fin ((m + 1) * k) → ZMod 2} :
    weightProfile u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [← subblockJoin_subblockSplit u]
    ext idx
    have hi := congrFun h (finProdFinEquiv.symm idx).1
    simp only [weightProfile_apply, Pi.zero_apply, hammingNorm_eq_zero] at hi
    rw [subblockJoin_def]; dsimp only; rw [hi]; rfl
  · rintro rfl; exact weightProfile_zero

/-- Parity-check bit success probability `\rho(w) = (1 - \prod_i (1 - 2 w_i / (k + 1))) / 2`
from Eq. (5) / Lemma 2. -/
def parityBitProb (k : ℕ) {t : ℕ} (w : Fin t → ℕ) : ℝ :=
  (1 - ∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1))) / 2

lemma parityBitProb_def (k : ℕ) {t : ℕ} (w : Fin t → ℕ) :
    parityBitProb k w = (1 - ∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1))) / 2 := by rfl

theorem parityBitProb_zero (k t : ℕ) : parityBitProb k (0 : Fin t → ℕ) = 0 := by
  simp [parityBitProb_def]

private lemma abs_parityBitFactor_le_one {k w : ℕ} (hw : w ≤ k) :
    |1 - 2 * (w : ℝ) / ((k : ℝ) + 1)| ≤ 1 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hwi : (w : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hw
  have hdiv : 2 * (w : ℝ) / ((k : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ hk]; linarith
  rw [abs_le]
  constructor <;> [linarith; exact sub_le_self _ (by positivity)]

theorem parityBitProb_nonneg {k t : ℕ} (w : Fin t → ℕ) (hw : ∀ i, w i ≤ k) :
    0 ≤ parityBitProb k w := by
  rw [parityBitProb_def]
  have hprod : ∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)) ≤ 1 :=
    (le_abs_self _).trans (by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
        abs_parityBitFactor_le_one (hw i))
  linarith

theorem parityBitProb_lt_one {k t : ℕ} (hk : 0 < k) (w : Fin t → ℕ) (hw : ∀ i, w i ≤ k) :
    parityBitProb k w < 1 := by
  by_cases hw0 : w = 0
  · subst hw0; rw [parityBitProb_zero]; norm_num
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, w i₀ ≠ 0 := Function.ne_iff.mp hw0
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hw_ge1 : (1 : ℝ) ≤ (w i₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi₀
    have hw_le : (w i₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (hw i₀)
    have hbound₀ : |1 - 2 * (w i₀ : ℝ) / ((k : ℝ) + 1)| ≤ ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
      rw [abs_le]
      have h1 : -(((k : ℝ) - 1) / ((k : ℝ) + 1)) = 1 - 2 * (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp; ring
      have h2 : ((k : ℝ) - 1) / ((k : ℝ) + 1) = 1 - 2 / ((k : ℝ) + 1) := by field_simp; ring
      have hlo : 1 - 2 * (k : ℝ) / ((k : ℝ) + 1) ≤ 1 - 2 * (w i₀ : ℝ) / ((k : ℝ) + 1) := by gcongr
      have hhi : 1 - 2 * (w i₀ : ℝ) / ((k : ℝ) + 1) ≤ 1 - 2 / ((k : ℝ) + 1) := by
        have : 2 / ((k : ℝ) + 1) ≤ 2 * (w i₀ : ℝ) / ((k : ℝ) + 1) := by gcongr; linarith
        linarith
      exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩
    have hk_lt : ((k : ℝ) - 1) / ((k : ℝ) + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
    have hprod_abs : |∏ i : Fin t, (1 - 2 * (w i : ℝ) / ((k : ℝ) + 1))| < 1 := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)| ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
          abs_parityBitFactor_le_one (hw i)
      calc |1 - 2 * (w i₀ : ℝ) / ((k : ℝ) + 1)| *
            ∏ i ∈ Finset.univ.erase i₀, |1 - 2 * (w i : ℝ) / ((k : ℝ) + 1)|
          ≤ (((k : ℝ) - 1) / ((k : ℝ) + 1)) * 1 :=
            mul_le_mul hbound₀ hrest (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              (div_nonneg (by linarith) hk1.le)
        _ < 1 := by linarith
    rw [parityBitProb_def]
    linarith [(abs_lt.mp hprod_abs).1]

end WeightProfile

/-! ### 5. Associated parity-check code ensemble (Corollary 4) -/

section ParityCheckCode

/-- Parity-check linear code `\mathscr{C} = \{u ∈ \mathbb{F}_2^K | u \mathbf{G} = 0\}` with
parity-check matrix `\mathbf{H} = \mathbf{G}^T` (`Matrix.checkedBy`). -/
def rasParityCheckCode {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin K) :=
  Gᵀ.checkedBy

lemma rasParityCheckCode_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    rasParityCheckCode G = Gᵀ.checkedBy := by rfl

@[simp, grind =] theorem mem_rasParityCheckCode_iff {K M : ℕ}
    {G : Matrix (Fin K) (Fin M) (ZMod 2)} {u : Fin K → ZMod 2} :
    u ∈ rasParityCheckCode G ↔ u ᵥ* G = 0 := by
  rw [rasParityCheckCode_def, Matrix.mem_checkedBy_iff, Matrix.mulVec_transpose]

/-- Dimension lower bound: `K - M ≤ Module.finrank (ZMod 2) (rasParityCheckCode G)`. -/
theorem finrank_rasParityCheckCode_ge {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    K - M ≤ Module.finrank (ZMod 2) (rasParityCheckCode G) := by
  rw [rasParityCheckCode_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  have hr : Gᵀ.rank ≤ M := Matrix.rank_le_height Gᵀ
  omega

/-- Code rate `R(\mathscr{C}) = (K - \mathrm{rank}(\mathbf{G})) / K` of `rasParityCheckCode G`. -/
def parityCheckRate {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) : ℝ :=
  (Module.finrank (ZMod 2) (rasParityCheckCode G) : ℝ) / (K : ℝ)

lemma parityCheckRate_def {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    parityCheckRate G = (Module.finrank (ZMod 2) (rasParityCheckCode G) : ℝ) / (K : ℝ) := by rfl

theorem parityCheckRate_ge {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) :
    ((K - M : ℕ) : ℝ) / (K : ℝ) ≤ parityCheckRate G :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (finrank_rasParityCheckCode_ge G))
    (Nat.cast_nonneg K)

end ParityCheckCode

/-! ### 6. Convolutional RaS (Conv-RaS) code ensemble and delay representation -/

section ConvRaSEnsemble

/-- Semi-infinite Conv-RaS generator matrix `\mathbf{G}` from Eq. (1):
banded block upper-triangular with blocks `G.block i j` of size `k × r` supported on
`i ≤ j ≤ i + m`, each column in `lowWeightCols k`. -/
@[ext]
structure ConvRaSMatrix (k r m : ℕ) where
  /-- Constituent `k × r` generator block `(i, j)`. -/
  block : ℕ → ℕ → Matrix (Fin k) (Fin r) (ZMod 2)
  /-- Upper-triangular condition: blocks with `j < i` vanish. -/
  zero_of_lt : ∀ i j, j < i → block i j = 0
  /-- Coupling-memory bandwidth condition: blocks with `i + m < j` vanish. -/
  zero_of_gt : ∀ i j, i + m < j → block i j = 0
  /-- Low-weight column condition: every column of `block i j` has Hamming weight `≤ 1`. -/
  col_mem : ∀ i j (c : Fin r), (fun a : Fin k ↦ block i j a c) ∈ lowWeightCols k

/-- Truncated `(m + 1) × (m + 1)` upper-triangular block matrix from Eq. (35). -/
def ConvRaSMatrix.trunc {k r m : ℕ} (G : ConvRaSMatrix k r m) :
    Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) :=
  fromRaSBlocks fun i j ↦ G.block i.1 j.1

lemma ConvRaSMatrix.trunc_def {k r m : ℕ} (G : ConvRaSMatrix k r m) :
    G.trunc = fromRaSBlocks fun i j ↦ G.block i.1 j.1 := by rfl

/-- Predicate characterizing truncated upper-triangular Conv-RaS matrices of block size `m + 1`. -/
def IsTruncConvRaSMatrix (k r m : ℕ)
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)) : Prop :=
  (∀ i j : Fin (m + 1), j < i → rasBlock G i j = 0) ∧
    (∀ (i j : Fin (m + 1)) (c : Fin r), i ≤ j →
      (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k)

lemma isTruncConvRaSMatrix_def (k r m : ℕ)
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)) :
    IsTruncConvRaSMatrix k r m G =
      ((∀ i j : Fin (m + 1), j < i → rasBlock G i j = 0) ∧
        (∀ (i j : Fin (m + 1)) (c : Fin r), i ≤ j →
          (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k)) := by rfl

@[simp, grind =] theorem isTruncConvRaSMatrix_iff {k r m : ℕ}
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2)} :
    IsTruncConvRaSMatrix k r m G ↔
      (∀ i j : Fin (m + 1), j < i → rasBlock G i j = 0) ∧
        (∀ (i j : Fin (m + 1)) (c : Fin r), i ≤ j →
          (fun a : Fin k ↦ rasBlock G i j a c) ∈ lowWeightCols k) := by
  rw [isTruncConvRaSMatrix_def]

theorem ConvRaSMatrix.trunc_isTruncConvRaSMatrix {k r m : ℕ} (G : ConvRaSMatrix k r m) :
    IsTruncConvRaSMatrix k r m G.trunc := by
  rw [isTruncConvRaSMatrix_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j c _ ↦ ?_⟩
  · rw [ConvRaSMatrix.trunc_def, rasBlock_fromRaSBlocks, G.zero_of_lt i.1 j.1 hij]
  · rw [ConvRaSMatrix.trunc_def, rasBlock_fromRaSBlocks]; exact G.col_mem i.1 j.1 c

/-- Extend any truncated upper-triangular matrix `G` to a semi-infinite `ConvRaSMatrix k r m`
whose truncation equals `G`. -/
def convRaSExtension {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    (hG : IsTruncConvRaSMatrix k r m G) : ConvRaSMatrix k r m where
  block i j := if hi : i ≤ m then (if hj : j ≤ m then rasBlock G ⟨i, Nat.lt_succ_of_le hi⟩
    ⟨j, Nat.lt_succ_of_le hj⟩ else 0) else 0
  zero_of_lt i j hij := by
    split_ifs with hi hj
    · exact (isTruncConvRaSMatrix_iff.mp hG).1 ⟨i, Nat.lt_succ_of_le hi⟩
        ⟨j, Nat.lt_succ_of_le hj⟩ hij
    · rfl
    · rfl
  zero_of_gt i j hij := by
    split_ifs with hi hj
    · exfalso; omega
    · rfl
    · rfl
  col_mem i j c := by
    split_ifs with hi hj
    · by_cases hij : i ≤ j
      · exact (isTruncConvRaSMatrix_iff.mp hG).2 ⟨i, Nat.lt_succ_of_le hi⟩
          ⟨j, Nat.lt_succ_of_le hj⟩ c hij
      · have hzero := (isTruncConvRaSMatrix_iff.mp hG).1 ⟨i, Nat.lt_succ_of_le hi⟩
          ⟨j, Nat.lt_succ_of_le hj⟩ (Nat.lt_of_not_ge hij)
        simp only [hzero, Matrix.zero_apply]
        exact zero_mem_lowWeightCols k
    · change (fun _ : Fin k ↦ (0 : ZMod 2)) ∈ lowWeightCols k
      exact zero_mem_lowWeightCols k
    · change (fun _ : Fin k ↦ (0 : ZMod 2)) ∈ lowWeightCols k
      exact zero_mem_lowWeightCols k

@[simp, grind =] theorem convRaSExtension_block {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    (hG : IsTruncConvRaSMatrix k r m G) (i j : ℕ) :
    (convRaSExtension G hG).block i j =
      if hi : i ≤ m then
        (if hj : j ≤ m then
          rasBlock G ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
        else 0)
      else 0 := by rfl

@[simp] theorem convRaSExtension_trunc {k r m : ℕ}
    (G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2))
    (hG : IsTruncConvRaSMatrix k r m G) :
    (convRaSExtension G hG).trunc = G := by
  have heq : fromRaSBlocks (fun (i j : Fin (m + 1)) ↦ (convRaSExtension G hG).block i.1 j.1) =
      fromRaSBlocks (rasBlock G) := by
    congr 1; ext i j a b
    simp [convRaSExtension, Nat.lt_succ_iff.mp i.isLt, Nat.lt_succ_iff.mp j.isLt]
  exact heq.trans (fromRaSBlocks_rasBlock G)

/-- Bijection between truncated Conv-RaS matrices and independent column assignments on `i ≤ j`. -/
def truncConvRaSEquiv (k r m : ℕ) :
    {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsTruncConvRaSMatrix k r m G} ≃
      ((p : {ij : Fin (m + 1) × Fin (m + 1) // ij.1 ≤ ij.2} × Fin r) → lowWeightCols k) where
  toFun G := fun ⟨⟨⟨i, j⟩, hij⟩, c⟩ ↦
    ⟨fun a ↦ rasBlock G.1 i j a c, (isTruncConvRaSMatrix_iff.mp G.2).2 i j c hij⟩
  invFun f := ⟨fromRaSBlocks fun i j ↦
    if hij : i ≤ j then Matrix.of fun a c ↦ (f (⟨(i, j), hij⟩, c)).1 a else 0, by
    rw [isTruncConvRaSMatrix_iff]
    refine ⟨fun i j hlt ↦ ?_, fun i j c hij ↦ ?_⟩
    · rw [rasBlock_fromRaSBlocks]; simp [not_le.mpr hlt]
    · rw [rasBlock_fromRaSBlocks]
      simp only [hij, ↓reduceDIte, Matrix.of_apply]
      exact (f (⟨(i, j), hij⟩, c)).2⟩
  left_inv G := by
    ext row col
    change fromRaSBlocks (fun i j ↦
      if hij : i ≤ j then Matrix.of fun a c ↦ rasBlock G.1 i j a c else 0) row col = G.1 row col
    rw [fromRaSBlocks_def, Matrix.of_apply]
    split_ifs with hij
    · simp only [Matrix.of_apply, rasBlock_apply, finProdFinEquiv.apply_symm_apply]
    · have hlt : (finProdFinEquiv.symm col).1 < (finProdFinEquiv.symm row).1 := not_le.mp hij
      have hz := (isTruncConvRaSMatrix_iff.mp G.2).1 _ _ hlt
      have h0 := congrFun (congrFun hz (finProdFinEquiv.symm row).2) (finProdFinEquiv.symm col).2
      rw [rasBlock_apply, finProdFinEquiv.apply_symm_apply,
        finProdFinEquiv.apply_symm_apply] at h0
      exact h0.symm
  right_inv f := by
    ext ⟨⟨⟨i, j⟩, hij⟩, c⟩ a
    change rasBlock (fromRaSBlocks fun i j ↦
      if hij : i ≤ j then Matrix.of fun a c ↦ (f (⟨(i, j), hij⟩, c)).1 a else 0) i j a c =
      (f (⟨(i, j), hij⟩, c)).1 a
    rw [rasBlock_fromRaSBlocks]
    simp only [hij, ↓reduceDIte, Matrix.of_apply]

instance instFintypeTruncConvRaS (k r m : ℕ) :
    Fintype {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
      IsTruncConvRaSMatrix k r m G} :=
  Fintype.ofEquiv _ (truncConvRaSEquiv k r m).symm

instance instNonemptyTruncConvRaS (k r m : ℕ) :
    Nonempty {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
      IsTruncConvRaSMatrix k r m G} :=
  ⟨⟨0, isTruncConvRaSMatrix_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by
    change (fun _ : Fin k ↦ (0 : ZMod 2)) ∈ lowWeightCols k
    exact zero_mem_lowWeightCols k⟩⟩⟩

/-- Uniform probability distribution over the truncated Conv-RaS matrix ensemble. -/
def truncConvRaSEnsemblePMF (k r m : ℕ) :
    PMF {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) //
      IsTruncConvRaSMatrix k r m G} :=
  PMF.uniformFintype _

lemma truncConvRaSEnsemblePMF_def (k r m : ℕ) :
    truncConvRaSEnsemblePMF k r m = PMF.uniformFintype _ := by rfl

@[simp] theorem truncConvRaSEnsemblePMF_map_equiv (k r m : ℕ) :
    (truncConvRaSEnsemblePMF k r m).map (truncConvRaSEquiv k r m) = PMF.uniformFintype _ := by
  classical
  ext f
  rw [truncConvRaSEnsemblePMF_def, PMF.map_apply, tsum_eq_single ((truncConvRaSEquiv k r m).symm f)]
  · rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_congr (truncConvRaSEquiv k r m)]
    simp
  · intro G hG
    have hne : f ≠ truncConvRaSEquiv k r m G := fun h ↦ hG (by rw [h, Equiv.symm_apply_apply])
    simp [hne]

/-- `j`-th parity-check output sub-block `x^{(j)} = ∑_{i ≤ j} u^{(i)} G_{i,j}` of a Conv-RaS
code `G`. -/
def convRaSEncodeSegment {k r m : ℕ} (G : ConvRaSMatrix k r m)
    (u : ℕ → Fin k → ZMod 2) (j : ℕ) : Fin r → ZMod 2 :=
  ∑ i ∈ Finset.range (j + 1), u i ᵥ* G.block i j

lemma convRaSEncodeSegment_def {k r m : ℕ} (G : ConvRaSMatrix k r m)
    (u : ℕ → Fin k → ZMod 2) (j : ℕ) :
    convRaSEncodeSegment G u j = ∑ i ∈ Finset.range (j + 1), u i ᵥ* G.block i j := by rfl

theorem convRaSEncodeSegment_eq_trunc {k r m : ℕ} (G : ConvRaSMatrix k r m)
    (u : Fin ((m + 1) * k) → ZMod 2) (u_ext : ℕ → Fin k → ZMod 2)
    (hu : ∀ i : Fin (m + 1), u_ext i.1 = subblockSplit u i) (j : Fin (m + 1)) :
    convRaSEncodeSegment G u_ext j.1 = subblockSplit (u ᵥ* G.trunc) j := by
  rw [convRaSEncodeSegment, subblockSplit_vecMul]
  have hsum : (∑ i : Fin (m + 1), subblockSplit u i ᵥ* rasBlock G.trunc i j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1),
        subblockSplit u i ᵥ* G.block i.1 j.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 1) ↦ i.1 ≤ j.1)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ i.1 ≤ j.1),
        subblockSplit u i ᵥ* rasBlock G.trunc i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : j.1 < i.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      rw [ConvRaSMatrix.trunc_def, rasBlock_fromRaSBlocks, G.zero_of_lt i.1 j.1 hlt,
        Matrix.vecMul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ConvRaSMatrix.trunc_def, rasBlock_fromRaSBlocks]
  rw [hsum]
  refine (Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_)).symm
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · have hlt : i < m + 1 :=
      Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j.isLt
    exact ⟨⟨i, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi)⟩, rfl⟩
  · rw [hu i]

/-- First error event probability `Pr{u^{(0)} ≠ \hat{u}^{(0)}}` for decoding the initial sub-block
`u^{(0)}` from the truncated parity observations `(y^{(0)}, ..., y^{(m)})` over BIOS channel `W`. -/
def firstErrorEventProb {Y : Type*} [Fintype Y] {k r m : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2)) (G : ConvRaSMatrix k r m)
    (dec₀ : (Fin ((m + 1) * r) → Y) → (Fin k → ZMod 2)) : ℝ :=
  ∑ u : Fin ((m + 1) * k) → ZMod 2, (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal *
    ∑ y : Fin ((m + 1) * r) → Y,
      if dec₀ y = subblockSplit u 0 then 0 else (dmcExtend ((m + 1) * r) W (u ᵥ* G.trunc) y).toReal

lemma firstErrorEventProb_def {Y : Type*} [Fintype Y] {k r m : ℕ}
    (W : DiscreteChannel (ZMod 2) Y) (pU : PMF (ZMod 2)) (G : ConvRaSMatrix k r m)
    (dec₀ : (Fin ((m + 1) * r) → Y) → (Fin k → ZMod 2)) :
    firstErrorEventProb W pU G dec₀ =
      ∑ u : Fin ((m + 1) * k) → ZMod 2, (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal *
        ∑ y : Fin ((m + 1) * r) → Y,
          if dec₀ y = subblockSplit u 0 then 0
          else (dmcExtend ((m + 1) * r) W (u ᵥ* G.trunc) y).toReal := by rfl

/-- Right-shift delay operator `\mathbf{D}` padding `0` on the left (Section V, Eq. (54)). -/
def delayShift {L : ℕ} (d : ℕ) (v : Fin L → ZMod 2) : Fin (L + d) → ZMod 2 :=
  fun t ↦ if h : d ≤ t.1 then v ⟨t.1 - d, by omega⟩ else 0

lemma delayShift_def {L : ℕ} (d : ℕ) (v : Fin L → ZMod 2) :
    delayShift d v = fun t ↦ if h : d ≤ t.1 then v ⟨t.1 - d, by omega⟩ else 0 := by rfl

@[simp, grind =] theorem delayShift_apply {L : ℕ} (d : ℕ) (v : Fin L → ZMod 2) (t : Fin (L + d)) :
    delayShift d v t = if h : d ≤ t.1 then v ⟨t.1 - d, by omega⟩ else 0 := by rfl

/-- Time-invariant Conv-RaS repetition-delay encoding `x = ∑_{i=0}^M u^{(i)} P D^{i(n-k)}`
from Eq. (54), where `P j` is the `j`-th `k × r` permutation/repetition matrix. -/
def timeInvariantConvRaSEncode {k r m M : ℕ}
    (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (u : Fin (M + 1) → Fin k → ZMod 2) (j : Fin (M + m + 1)) : Fin r → ZMod 2 :=
  ∑ i : Fin (M + 1), if h : i.1 ≤ j.1 ∧ j.1 - i.1 ≤ m then
    u i ᵥ* P ⟨j.1 - i.1, Nat.lt_succ_of_le h.2⟩ else 0

lemma timeInvariantConvRaSEncode_def {k r m M : ℕ}
    (P : Fin (m + 1) → Matrix (Fin k) (Fin r) (ZMod 2))
    (u : Fin (M + 1) → Fin k → ZMod 2) (j : Fin (M + m + 1)) :
    timeInvariantConvRaSEncode P u j =
      ∑ i : Fin (M + 1), if h : i.1 ≤ j.1 ∧ j.1 - i.1 ≤ m then
        u i ᵥ* P ⟨j.1 - i.1, Nat.lt_succ_of_le h.2⟩ else 0 := by rfl

end ConvRaSEnsemble

/-! ### 7. Partial mutual information and partial Gallager error exponents -/

section PartialQuantities

variable {Y : Type*} [Fintype Y]

/-- Partial mutual information `I_0(p) = ∑_{y ∈ \mathcal{Y}} P(y|0) \log_2 (P(y|0) / P(y))`
from Eq. (3), where `P(y) = (1 - p) P(y|0) + p P(y|1)`. -/
def partialMutualInfo₀ (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal /
    ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))

lemma partialMutualInfo₀_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialMutualInfo₀ W p = ∑ y : Y, (W 0 y).toReal * Real.logb 2 ((W 0 y).toReal /
      ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)) := by rfl

/-- Partial mutual information `I_1(p) = ∑_{y ∈ \mathcal{Y}} P(y|1) \log_2 (P(y|1) / P(y))`
from Eq. (4). -/
def partialMutualInfo₁ (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) : ℝ :=
  ∑ y : Y, (W 1 y).toReal * Real.logb 2 ((W 1 y).toReal /
    ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal))

lemma partialMutualInfo₁_def (W : DiscreteChannel (ZMod 2) Y) (p : ℝ) :
    partialMutualInfo₁ W p = ∑ y : Y, (W 1 y).toReal * Real.logb 2 ((W 1 y).toReal /
      ((1 - p) * (W 0 y).toReal + p * (W 1 y).toReal)) := by rfl

/-- Inner sum inside `E_0(p, \gamma)` from Eq. (11). -/
def partialGallagerBase (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) : ℝ :=
  ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
    ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) + p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ

lemma partialGallagerBase_def (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) :
    partialGallagerBase W p γ = ∑ y : Y, (W 0 y).toReal ^ (1 / (1 + γ)) *
      ((1 - p) * (W 0 y).toReal ^ (1 / (1 + γ)) +
        p * (W 1 y).toReal ^ (1 / (1 + γ))) ^ γ := by rfl

/-- Partial Gallager function `E_0(p, \gamma) = -\log_2 (\text{partialGallagerBase}\;W\;p\;\gamma)`
from Eq. (11). -/
def partialGallagerE₀ (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) : ℝ :=
  -Real.logb 2 (partialGallagerBase W p γ)

lemma partialGallagerE₀_def (W : DiscreteChannel (ZMod 2) Y) (p γ : ℝ) :
    partialGallagerE₀ W p γ = -Real.logb 2 (partialGallagerBase W p γ) := by rfl

/-- Partial error exponent `E(p, R) = \sup_{0 ≤ γ ≤ 1} (E_0(p, γ) - γ R)` from Eq. (10). -/
def partialErrorExponent (W : DiscreteChannel (ZMod 2) Y) (p R : ℝ) : ℝ :=
  sSup ((fun γ : ℝ ↦ partialGallagerE₀ W p γ - γ * R) '' Set.Icc (0 : ℝ) 1)

lemma partialErrorExponent_def (W : DiscreteChannel (ZMod 2) Y) (p R : ℝ) :
    partialErrorExponent W p R =
      sSup ((fun γ : ℝ ↦ partialGallagerE₀ W p γ - γ * R) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Conv-RaS mixed partial error exponent `E(\tau, R_3)` from Eq. (49). -/
def convPartialErrorExponent (W : DiscreteChannel (ZMod 2) Y) (ρ₁ R₃ : ℝ) (τ m : ℕ) : ℝ :=
  sSup ((fun γ : ℝ ↦ (((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ +
    (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) * (partialGallagerE₀ W (1 / 2) γ - γ * R₃)) ''
      Set.Icc (0 : ℝ) 1)

lemma convPartialErrorExponent_def (W : DiscreteChannel (ZMod 2) Y) (ρ₁ R₃ : ℝ) (τ m : ℕ) :
    convPartialErrorExponent W ρ₁ R₃ τ m =
      sSup ((fun γ : ℝ ↦ (((τ : ℝ) + 1) / ((m : ℝ) + 1)) * partialGallagerE₀ W ρ₁ γ +
        (((m : ℝ) - (τ : ℝ)) / ((m : ℝ) + 1)) * (partialGallagerE₀ W (1 / 2) γ - γ * R₃)) ''
          Set.Icc (0 : ℝ) 1) := by rfl

end PartialQuantities

end Papers.arxiv_2402_13603

end
