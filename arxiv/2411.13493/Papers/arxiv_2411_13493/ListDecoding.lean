module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsa
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2411_13493.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# List Decoding and BSC Sum Conditional Independence (Section 6.3)

Formalization of the Hamming-weight, MAP optimality, list-decoding lemma,
and BSC sum conditional independence property (`main-2.tex:1215–1375`) from `arXiv:2411.13493v1`
by Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial
Freiman-Ruzsa, Reed-Muller codes and Shannon capacity*.

All channel, entropy, and error-probability statements are built directly on the canonical
definitions of `PaperLib.Combinatorics.Additive.EntropicRuzsa` (`Additive.uniformSubgroupPMF`,
`Additive.pmfCondEnt`) and `Papers.arxiv_2411_13493.Defs` (`bernoulliZMod2`, `bscNoisePMF`,
`codeChannelJointPMF`, `codeCondEntropy`, `bitErrorProbAt`, `bitErrorProb`, and
`errProb_le_pmfEntropyBase_two`).

## Main declarations

- **Hamming weight and channel calculus**: `hammingWeightOn`, `bscHalfPMF`, `normCodeCondEnt`,
  `codeCondEntropy_eq_sum_fiber`, `codeCondEntropy_nonneg`, `codeCondEntropy_le_card`,
  `normCodeCondEnt_nonneg`, `normCodeCondEnt_le_one`, `bitErrorProbAt_eq_sum_fiber`,
  `bitErrorProbAt_eq_sum_min`, `bitErrorProbAt_nonneg`, `bitErrorProbAt_le_one`,
  `bitErrorProb_nonneg`, `bitErrorProb_le_one`, `bitErrorProbAt_zero`,
  `bitErrorProbAt_le_expected_bit_mismatch`, `sum_bitErrorProbAt_le_expected_hammingNorm`,
  `bitErrorProbAt_le_codeCondEntropy`.
- **List decoding**: `lemma_listdec` (Lemma `\label{listdec}`).
- **BSC sum conditional independence**: `bscSumJointPMF`, `condBitProb`, `condBitProbMin`,
  `bscSumJointPMF_map_snd`, `bscSumJointPMF_fiberCond_map_fst`, `bitErrorProbAt_mono_delta`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2411_13493

/-! ### 1. Hamming Weight, BSC Channel Bridges, and MAP Optimality -/

section LinearCodeBSC

/-- Restricted Hamming weight `w_S(x) = |{i ∈ S | x i ≠ 0}|` on a subset `S : Finset ι`. -/
def hammingWeightOn {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) : ℕ :=
  (S.filter fun i ↦ x i ≠ 0).card

lemma hammingWeightOn_def {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) :
    hammingWeightOn S x = (S.filter fun i ↦ x i ≠ 0).card := (rfl)

private lemma zmod2_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma zmod2_add_self : ∀ b : ZMod 2, b + b = 0 := by decide
private lemma zmod2_add_eq_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
private lemma zmod2_ne_zero_iff : ∀ b : ZMod 2, b ≠ 0 ↔ b = 1 := by decide
private lemma zmod2_vec_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_vec_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by simp [← add_assoc, zmod2_add_self]

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := Fin.sum_univ_two f

private lemma map_snd_apply_eq_sum {α β : Type*} [Fintype α] [Finite β] (P : PMF (α × β))
    (y : β) : P.map Prod.snd y = ∑ x : α, P (x, y) := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype,
    Fintype.sum_prod_type (fun p : α × β ↦ if y = p.2 then P p else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y (fun _ _ hy' ↦ by simp [Ne.symm hy'])
    (fun h ↦ (h (Finset.mem_univ y)).elim)]; simp

private lemma pmf_map_sum_toReal {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (p.map f b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have h1 : ∀ b : β, (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a) (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private lemma fiberCond_map_fst_apply {α β : Type*} [Finite α] [Finite β] (P : PMF (α × β))
    (y : β) (hy : P.map Prod.snd y ≠ 0) (x : α) :
    ((P.fiberCond Prod.snd y hy).map Prod.fst) x = P (x, y) * (P.map Prod.snd y)⁻¹ := by
  classical
  have : Fintype α := Fintype.ofFinite α; have : Fintype β := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by
        simp [PMF.fiberCond_apply, show (x, y') ∉ Prod.snd ⁻¹' {y} by simp [hy']])
      (fun h ↦ (h (Finset.mem_univ y)).elim)]; simp [PMF.fiberCond_apply]
  · intro _ _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx']
  · intro h; exact (h (Finset.mem_univ x)).elim

private lemma bind_add_apply {ι : Type*} [Finite ι] (p q : PMF (ι → ZMod 2)) (x y : ι → ZMod 2) :
    (p.bind fun x' ↦ q.map fun z ↦ (x', x' + z)) (x, y) = p x * q (x + y) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · congr 1; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x + y)]
    · simp only [zmod2_vec_add_cancel_left, ↓reduceIte]
    · intro z _ hz
      have hne : (x, y) ≠ (x, x + z) := fun h ↦ by
        have h2 : y = x + z := congrArg Prod.snd h
        exact hz (by rw [h2, zmod2_vec_add_cancel_left])
      simp only [hne, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x' _ hx'
    rw [show (q.map fun z ↦ (x', x' + z)) (x, y) = 0 by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun _ _ ↦ by
        simp only [show (x, y) ≠ (x', x' + _) from fun h ↦ hx' (congrArg Prod.fst h).symm,
          ↓reduceIte], mul_zero]
  · intro h; exact (h (Finset.mem_univ x)).elim

private lemma errProb_zmod2 (p : PMF (ZMod 2)) :
    errProb p = 1 - max (p 0).toReal (p 1).toReal := by
  rw [errProb_def]; congr 1

lemma hammingWeightOn_le_card {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) :
    hammingWeightOn S x ≤ S.card := Finset.card_filter_le S _

lemma hammingNorm_add_eq_sum {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    (hammingNorm (x + y) : ℝ) = ∑ i : ι, if x i ≠ y i then (1 : ℝ) else 0 := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hiff : x i + y i ≠ 0 ↔ x i ≠ y i := by simp [zmod2_add_eq_zero_iff]
    by_cases h : x i ≠ y i <;> simp [hiff, h]

lemma bernoulliZMod2_apply (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : ZMod 2) :
    bernoulliZMod2 δ h0 h1 b = ENNReal.ofReal (if b = 1 then δ else 1 - δ) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

lemma bernoulliZMod2_toReal (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : ZMod 2) :
    (bernoulliZMod2 δ h0 h1 b).toReal = if b = 1 then δ else 1 - δ := by
  rw [bernoulliZMod2_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

/-- Uniform distribution on `ι → ZMod 2`, definitionally `bscNoisePMF ι (1 / 2) _ _`. -/
def bscHalfPMF (ι : Type*) [Fintype ι] : PMF (ι → ZMod 2) :=
  bscNoisePMF ι (1 / 2) (by norm_num) (by norm_num)

lemma bscHalfPMF_def (ι : Type*) [Fintype ι] :
    bscHalfPMF ι = bscNoisePMF ι (1 / 2) (by norm_num) (by norm_num) := (rfl)

lemma bscHalfPMF_toReal {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    (bscHalfPMF ι u).toReal = (1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [bscHalfPMF_def, bscNoisePMF_apply, ENNReal.toReal_prod]
  simp_rw [show ∀ i : ι, (bernoulliZMod2 (1 / 2) (by norm_num) (by norm_num) (u i)).toReal = 1 / 2
    from fun i ↦ by rw [bernoulliZMod2_toReal]; split_ifs <;> norm_num,
    Finset.prod_const, Finset.card_univ]

lemma codeChannelJointPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (x y : ι → ZMod 2) :
    codeChannelJointPMF C δ h0 h1 (x, y) =
      Additive.uniformSubgroupPMF C.toAddSubgroup x * bscNoisePMF ι δ h0 h1 (x + y) := by
  rw [codeChannelJointPMF_def]
  exact bind_add_apply (Additive.uniformSubgroupPMF C.toAddSubgroup) _ x y

/-- Normalized conditional entropy `d(C, δ) = H(X | Y) / n`. -/
def normCodeCondEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  codeCondEntropy C δ h0 h1 / (Fintype.card ι : ℝ)

lemma normCodeCondEnt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    normCodeCondEnt C δ h0 h1 = codeCondEntropy C δ h0 h1 / (Fintype.card ι : ℝ) := (rfl)

lemma codeCondEntropy_eq_sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    codeCondEntropy C δ h0 h1 =
      ∑ y : ι → ZMod 2,
        if hy : (codeChannelJointPMF C δ h0 h1).map Prod.snd y ≠ 0 then
          ((codeChannelJointPMF C δ h0 h1).map Prod.snd y).toReal *
            pmfEntropyBase 2
              (((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map Prod.fst)
        else 0 := by
  rw [codeCondEntropy_def]; exact Additive.pmfCondEnt_eq_sum_fiberCond _

lemma codeCondEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ codeCondEntropy C δ h0 h1 := by
  rw [codeCondEntropy_def]; exact Additive.pmfCondEnt_nonneg _

lemma codeCondEntropy_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    codeCondEntropy C δ h0 h1 ≤ (Fintype.card ι : ℝ) := by
  rw [codeCondEntropy_def]
  refine (pmfCondEnt_le_logb_card _).trans_eq ?_
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

lemma normCodeCondEnt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ normCodeCondEnt C δ h0 h1 :=
  div_nonneg (codeCondEntropy_nonneg C δ h0 h1) (Nat.cast_nonneg _)

lemma normCodeCondEnt_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    normCodeCondEnt C δ h0 h1 ≤ 1 := by
  rw [normCodeCondEnt_def]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0c | hpos
  · simp [h0c]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (codeCondEntropy_le_card C δ h0 h1)

/-- Fiber-averaging formula for `bitErrorProbAt` directly on `codeChannelJointPMF`. -/
lemma bitErrorProbAt_eq_sum_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ι) :
    bitErrorProbAt C δ h0 h1 j =
      ∑ y : ι → ZMod 2,
        if hy : (codeChannelJointPMF C δ h0 h1).map Prod.snd y ≠ 0 then
          ((codeChannelJointPMF C δ h0 h1).map Prod.snd y).toReal *
            (1 - max ((((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
                (fun p ↦ p.1 j) 0).toReal)
              ((((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
                (fun p ↦ p.1 j) 1).toReal))
        else 0 := by
  classical
  set P := codeChannelJointPMF C δ h0 h1; set Q := P.map fun p ↦ (p.1 j, p.2)
  have hQsnd : Q.map Prod.snd = P.map Prod.snd := by simp [Q, PMF.map_comp, Function.comp_def]
  rw [bitErrorProbAt_def, condErrProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : P.map Prod.snd y ≠ 0
  · have hyQ : Q.map Prod.snd y ≠ 0 := by rwa [hQsnd]
    rw [dite_eq_left hyQ, dite_eq_left hy, hQsnd, errProb_zmod2]
    have hfib : (Q.fiberCond Prod.snd y hyQ).map Prod.fst =
        (P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) := by
      ext b; rw [fiberCond_map_fst_apply, hQsnd]
      have hQb : Q (b, y) = ∑ x : ι → ZMod 2, if b = x j then P (x, y) else 0 := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by
              simp [show (b, y) ≠ (x j, y') from fun h ↦ hy' (congrArg Prod.snd h).symm])
            (fun h ↦ (h (Finset.mem_univ y)).elim)]
        by_cases hb : b = x j <;> simp [hb]
      rw [hQb, show (P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) =
          ((P.fiberCond Prod.snd y hy).map Prod.fst).map (fun x : ι → ZMod 2 ↦ x j) by
          rw [PMF.map_comp]; rfl,
        PMF.map_apply (f := fun x : ι → ZMod 2 ↦ x j), tsum_fintype,
        Finset.sum_mul (s := (Finset.univ : Finset (ι → ZMod 2)))]
      congr 1; funext x
      by_cases hb : b = x j
      · simp only [hb, ↓reduceIte, fiberCond_map_fst_apply]
      · simp only [hb, ↓reduceIte, zero_mul]
    rw [hfib]
  · have hyQ : ¬ Q.map Prod.snd y ≠ 0 := by rwa [hQsnd]
    rw [dite_eq_right hyQ, dite_eq_right hy]

/-- Min-sum identity for `bitErrorProbAt`:
`P_{bit, j} = ∑_y min(P(X_j = 0, Y = y), P(X_j = 1, Y = y))`. -/
lemma bitErrorProbAt_eq_sum_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ι) :
    bitErrorProbAt C δ h0 h1 j =
      ∑ y : ι → ZMod 2,
        min (∑ x : ι → ZMod 2,
              if x j = 0 then (codeChannelJointPMF C δ h0 h1 (x, y)).toReal else 0)
            (∑ x : ι → ZMod 2,
              if x j = 1 then (codeChannelJointPMF C δ h0 h1 (x, y)).toReal else 0) := by
  rw [bitErrorProbAt_eq_sum_fiber]; set P := codeChannelJointPMF C δ h0 h1
  have hsplit_y : ∀ y : ι → ZMod 2,
      (∑ x : ι → ZMod 2, if x j = 0 then (P (x, y)).toReal else 0) +
      (∑ x : ι → ZMod 2, if x j = 1 then (P (x, y)).toReal else 0) =
        (P.map Prod.snd y).toReal := fun y ↦ by
    rw [← Finset.sum_add_distrib, map_snd_apply_eq_sum,
      ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rcases zmod2_eq_zero_or_one (x j) with h | h <;> simp [h]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : P.map Prod.snd y = 0
  · simp only [hy, ne_eq, not_true_eq_false, ↓reduceDIte]
    have hsum0 := hsplit_y y; rw [hy, ENNReal.toReal_zero] at hsum0
    have hnn : ∀ b : ZMod 2, 0 ≤ ∑ x : ι → ZMod 2, if x j = b then (P (x, y)).toReal else 0 :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [show (∑ x : ι → ZMod 2, if x j = 0 then (P (x, y)).toReal else 0) = 0 by
          linarith [hnn 0, hnn 1],
        show (∑ x : ι → ZMod 2, if x j = 1 then (P (x, y)).toReal else 0) = 0 by
          linarith [hnn 0, hnn 1], min_self]
  · simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte]
    have hcond_b : ∀ b : ZMod 2,
        (P.map Prod.snd y).toReal *
          (((P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) b).toReal) =
        ∑ x : ι → ZMod 2, if x j = b then (P (x, y)).toReal else 0 := fun b ↦ by
      have hmap : (P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) b =
          (∑ x : ι → ZMod 2, if x j = b then P (x, y) else 0) * (P.map Prod.snd y)⁻¹ := by
        rw [show (P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) =
            ((P.fiberCond Prod.snd y hy).map Prod.fst).map (fun x : ι → ZMod 2 ↦ x j) by
            rw [PMF.map_comp]; rfl, PMF.map_apply, tsum_fintype, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by
          by_cases hxb : x j = b <;>
            [simp only [hxb, ↓reduceIte, fiberCond_map_fst_apply];
             simp only [hxb, Ne.symm hxb, ↓reduceIte, zero_mul]]
      have htr := congrArg ENNReal.toReal (show P.map Prod.snd y *
          ((P.fiberCond Prod.snd y hy).map (fun p ↦ p.1 j) b) =
          ∑ x : ι → ZMod 2, if x j = b then P (x, y) else 0 by
        rw [hmap, mul_comm _ (P.map Prod.snd y)⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel hy ((P.map Prod.snd).apply_ne_top y), one_mul])
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact P.apply_ne_top _; exact ENNReal.zero_ne_top]] at htr
      exact htr.trans (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
    rw [mul_sub, mul_one, mul_max_of_nonneg _ _ ENNReal.toReal_nonneg, hcond_b 0, hcond_b 1,
      ← hsplit_y y]
    set u := ∑ x : ι → ZMod 2, if x j = 0 then (P (x, y)).toReal else 0
    set v := ∑ x : ι → ZMod 2, if x j = 1 then (P (x, y)).toReal else 0
    rcases le_total u v with h | h <;> simp [h]

lemma bitErrorProbAt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ι) :
    0 ≤ bitErrorProbAt C δ h0 h1 j := by
  rw [bitErrorProbAt_eq_sum_min]
  exact Finset.sum_nonneg fun _ _ ↦ le_min
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

lemma bitErrorProbAt_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ι) :
    bitErrorProbAt C δ h0 h1 j ≤ 1 := by
  rw [bitErrorProbAt_eq_sum_min]
  calc _ ≤ ∑ y : ι → ZMod 2, ∑ x : ι → ZMod 2, (codeChannelJointPMF C δ h0 h1 (x, y)).toReal :=
        Finset.sum_le_sum fun _ _ ↦ (min_le_left _ _).trans <|
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = ∑ p : (ι → ZMod 2) × (ι → ZMod 2), (codeChannelJointPMF C δ h0 h1 p).toReal :=
        (Fintype.sum_prod_type_right fun p ↦ (codeChannelJointPMF C δ h0 h1 p).toReal).symm
    _ = 1 := PMF.sum_toReal_eq_one _

lemma bitErrorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ bitErrorProb C δ h0 h1 := by
  rw [bitErrorProb_def]; obtain ⟨j⟩ := ‹Nonempty ι›
  exact (bitErrorProbAt_nonneg C δ h0 h1 j).trans
    (Finset.le_sup' (bitErrorProbAt C δ h0 h1) (Finset.mem_univ j))

lemma bitErrorProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bitErrorProb C δ h0 h1 ≤ 1 := by
  rw [bitErrorProb_def]; exact Finset.sup'_le _ _ fun j _ ↦ bitErrorProbAt_le_one C δ h0 h1 j

lemma bitErrorProbAt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (j : ι) :
    bitErrorProbAt C 0 le_rfl zero_le_one j = 0 := by
  rw [bitErrorProbAt_eq_sum_min]; refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hzero : ∀ x : ι → ZMod 2, x ≠ y →
      (codeChannelJointPMF C 0 le_rfl zero_le_one (x, y)).toReal = 0 := fun x hxy ↦ by
    rw [codeChannelJointPMF_apply, ENNReal.toReal_mul, bscNoisePMF_toReal_eq_pow_hammingNorm]
    have hpos : 0 < hammingNorm (x + y) := by
      rw [hammingNorm_pos_iff]
      intro h0
      exact hxy (funext fun i ↦ (zmod2_add_eq_zero_iff (x i) (y i)).mp (congrFun h0 i))
    rw [zero_pow hpos.ne', zero_mul, mul_zero]
  have hnn : ∀ b : ZMod 2, 0 ≤ ∑ x : ι → ZMod 2,
      if x j = b then (codeChannelJointPMF C 0 le_rfl zero_le_one (x, y)).toReal else 0 :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hkill : ∀ b : ZMod 2, y j ≠ b → (∑ x : ι → ZMod 2,
      if x j = b then (codeChannelJointPMF C 0 le_rfl zero_le_one (x, y)).toReal else 0) = 0 :=
    fun b hb ↦ Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with hx <;> [exact hzero x fun h ↦ hb (h ▸ hx); rfl]
  rcases zmod2_eq_zero_or_one (y j) with hy | hy
  · rw [hkill 1 (by rw [hy]; decide), min_eq_right (hnn 0)]
  · rw [hkill 0 (by rw [hy]; decide), min_eq_left (hnn 1)]

/-- Single-bit MAP optimality against any randomized decoder `dec`. -/
theorem bitErrorProbAt_le_expected_bit_mismatch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (dec : (ι → ZMod 2) → PMF (ι → ZMod 2)) (j : ι) :
    bitErrorProbAt C δ h0 h1 j ≤
      ∑ p : (ι → ZMod 2) × (ι → ZMod 2), (codeChannelJointPMF C δ h0 h1 p).toReal *
        ∑ xhat : ι → ZMod 2, if xhat j ≠ p.1 j then (dec p.2 xhat).toReal else 0 := by
  set P := codeChannelJointPMF C δ h0 h1
  rw [bitErrorProbAt_eq_sum_min, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  set q0 := ∑ xhat : ι → ZMod 2, if xhat j = 0 then (dec y xhat).toReal else 0
  set q1 := ∑ xhat : ι → ZMod 2, if xhat j = 1 then (dec y xhat).toReal else 0
  have hq0 : 0 ≤ q0 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hq1 : 0 ≤ q1 := Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hqsum : q0 + q1 = 1 := by
    rw [← Finset.sum_add_distrib, ← (dec y).sum_toReal_eq_one]
    exact Finset.sum_congr rfl fun xhat _ ↦ by
      rcases zmod2_eq_zero_or_one (xhat j) with h | h <;> simp [h]
  set p0 := ∑ x : ι → ZMod 2, if x j = 0 then (P (x, y)).toReal else 0
  set p1 := ∑ x : ι → ZMod 2, if x j = 1 then (P (x, y)).toReal else 0
  rw [show ∑ x : ι → ZMod 2, (P (x, y)).toReal *
      (∑ xhat : ι → ZMod 2, if xhat j ≠ x j then (dec y xhat).toReal else 0) =
      p0 * q1 + p1 * q0 by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases zmod2_eq_zero_or_one (x j) with hx | hx
    · simp only [hx, ↓reduceIte, (by decide : ¬ (0 : ZMod 2) = 1), zero_mul, add_zero]
      exact congrArg _ (Finset.sum_congr rfl fun xhat _ ↦ by simp [zmod2_ne_zero_iff (xhat j)])
    · simp only [hx, ↓reduceIte, (by decide : ¬ (1 : ZMod 2) = 0), zero_mul, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun xhat _ ↦ by
        rcases zmod2_eq_zero_or_one (xhat j) with h | h <;> simp [h])]
  calc min p0 p1 = min p0 p1 * (q1 + q0) := by rw [add_comm, hqsum, mul_one]
    _ = min p0 p1 * q1 + min p0 p1 * q0 := by ring
    _ ≤ p0 * q1 + p1 * q0 := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hq1)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hq0)

/-- MAP optimality: for any randomized decoder `dec`,
`∑ j, bitErrorProbAt C δ j ≤ E[hammingNorm (X + dec(Y))]`. -/
theorem sum_bitErrorProbAt_le_expected_hammingNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (dec : (ι → ZMod 2) → PMF (ι → ZMod 2)) :
    ∑ j : ι, bitErrorProbAt C δ h0 h1 j ≤
      ∑ p : (ι → ZMod 2) × (ι → ZMod 2), (codeChannelJointPMF C δ h0 h1 p).toReal *
        ∑ xhat : ι → ZMod 2, (dec p.2 xhat).toReal * (hammingNorm (p.1 + xhat) : ℝ) := by
  refine (Finset.sum_le_sum fun j _ ↦
    bitErrorProbAt_le_expected_bit_mismatch C δ h0 h1 dec j).trans_eq ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xhat _ ↦ ?_
  rw [hammingNorm_add_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : xhat j ≠ p.1 j <;> [simp [h, Ne.symm h]; simp [not_not.mp h]]

/-- Bit-error probability is bounded above by conditional entropy: `P_{bit, j} ≤ H(X | Y)`. -/
theorem bitErrorProbAt_le_codeCondEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (j : ι) :
    bitErrorProbAt C δ h0 h1 j ≤ codeCondEntropy C δ h0 h1 := by
  rw [bitErrorProbAt_eq_sum_fiber, codeCondEntropy_eq_sum_fiber]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hy
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set V := ((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map Prod.fst
    have hmax_le : Finset.univ.sup' Finset.univ_nonempty (fun x : ι → ZMod 2 ↦ (V x).toReal) ≤
        max ((((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
            (fun p ↦ p.1 j) 0).toReal)
          ((((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
            (fun p ↦ p.1 j) 1).toReal) := by
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      have hcoord : V x ≤ ((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
          (fun p ↦ p.1 j) (x j) := by
        have hle : V x ≤ ∑ w : ι → ZMod 2, if x j = w j then V w else 0 :=
          (show V x = if x j = x j then V x else 0 by simp).le.trans
            (Finset.single_le_sum (s := Finset.univ)
              (f := fun w : ι → ZMod 2 ↦ if x j = w j then V w else 0)
              (fun _ _ ↦ bot_le) (Finset.mem_univ x))
        refine hle.trans_eq ?_
        rw [show ((codeChannelJointPMF C δ h0 h1).fiberCond Prod.snd y hy).map
            (fun p ↦ p.1 j) = V.map (fun w : ι → ZMod 2 ↦ w j) by rw [PMF.map_comp]; rfl,
          PMF.map_apply, tsum_fintype]; convert rfl
      have htr := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hcoord
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;>
        [exact (hx ▸ htr).trans (le_max_left _ _); exact (hx ▸ htr).trans (le_max_right _ _)]
    have hent := errProb_le_pmfEntropyBase_two V; rw [errProb_def] at hent; linarith
  · exact le_rfl

end LinearCodeBSC

/-! ### 2. List Decoding Lemma -/

section ListDecodingLemma

/-- Sub-exponential list decoding over the binary symmetric channel: for any linear code `C`,
`c > 1`, and `δ ∈ [0, 1 / 2)`, there exists `L : (ι → ZMod 2) → Finset (ι → ZMod 2)` with
`L y ⊆ C`, `|L y| ≤ 2 ^ (c * H(X | Y))`, and `P(X ∈ L Y) ≥ (1 - (√c)⁻¹) ^ 2`. -/
theorem lemma_listdec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) {c δ : ℝ} (hc : 1 < c) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∃ L : (ι → ZMod 2) → Finset (ι → ZMod 2),
      (∀ y, ∀ x ∈ L y, x ∈ C) ∧
      (∀ y, ((L y).card : ℝ) ≤ (2 : ℝ) ^ (c * codeCondEntropy C δ hδ0 (by linarith))) ∧
      (1 - (Real.sqrt c)⁻¹) ^ 2 ≤
        ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
          if p.1 ∈ L p.2 then (codeChannelJointPMF C δ hδ0 (by linarith) p).toReal else 0 := by
  classical
  have hδ_le1 : δ ≤ 1 := by linarith
  set P := codeChannelJointPMF C δ hδ0 hδ_le1; set PY := P.map Prod.snd
  set H := codeCondEntropy C δ hδ0 hδ_le1; set p_thr : ℝ := (2 : ℝ) ^ (-(c * H))
  have hp_pos : 0 < p_thr := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2_pos : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  let condProb : (ι → ZMod 2) → (ι → ZMod 2) → ℝ := fun y x ↦
    if hy : PY y ≠ 0 then (((P.fiberCond Prod.snd y hy).map Prod.fst) x).toReal else 0
  let L : (ι → ZMod 2) → Finset (ι → ZMod 2) := fun y ↦
    Finset.univ.filter fun x ↦ x ∈ C ∧ p_thr ≤ condProb y x
  have hcond_joint : ∀ y x, (PY y).toReal * condProb y x = (P (x, y)).toReal := fun y x ↦ by
    by_cases hy : PY y = 0
    · have hP0 : P (x, y) = 0 := le_antisymm
        (((Finset.single_le_sum (f := fun x' ↦ P (x', y)) (fun _ _ ↦ bot_le)
          (Finset.mem_univ x)).trans_eq (map_snd_apply_eq_sum P y).symm).trans_eq hy) bot_le
      simp [condProb, hy, hP0]
    · dsimp only [condProb]; simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte]
      rw [← ENNReal.toReal_mul, fiberCond_map_fst_apply, mul_comm (P (x, y)), ← mul_assoc,
        ENNReal.mul_inv_cancel hy (PY.apply_ne_top y), one_mul]
  have hcond_supp_C : ∀ y x, 0 < condProb y x → x ∈ C := fun y x hpos ↦ by
    have hPne : P (x, y) ≠ 0 := fun h0 ↦ by
      have h1 := hcond_joint y x; rw [h0, ENNReal.toReal_zero] at h1
      have hyne : PY y ≠ 0 := fun hy0 ↦ by simp [condProb, hy0] at hpos
      nlinarith [ENNReal.toReal_pos hyne (PY.apply_ne_top y)]
    rw [show P (x, y) = Additive.uniformSubgroupPMF C.toAddSubgroup x *
        bscNoisePMF ι δ hδ0 hδ_le1 (x + y) from
      codeChannelJointPMF_apply C δ hδ0 hδ_le1 x y] at hPne
    by_contra hxC
    exact left_ne_zero_of_mul hPne (Additive.uniformSubgroupPMF_apply_of_notMem C.toAddSubgroup hxC)
  refine ⟨L, fun y x hx ↦ (Finset.mem_filter.mp hx).2.1, fun y ↦ ?_, ?_⟩
  · have hsum_le1 : ∑ x ∈ L y, condProb y x ≤ 1 := by
      by_cases hy : PY y = 0
      · simp [condProb, hy]
      · have hle := Finset.sum_le_univ_sum_of_nonneg (s := L y)
          (f := fun x ↦ (((P.fiberCond Prod.snd y hy).map Prod.fst) x).toReal)
          fun _ ↦ ENNReal.toReal_nonneg
        rw [PMF.sum_toReal_eq_one] at hle; simpa [condProb, hy] using hle
    have hcard_mul : ((L y).card : ℝ) * p_thr ≤ ∑ x ∈ L y, condProb y x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.2
    rw [← show p_thr⁻¹ = (2 : ℝ) ^ (c * H) by
      dsimp [p_thr]; rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg], ← one_div]
    exact (le_div_iff₀ hp_pos).mpr (hcard_mul.trans hsum_le1)
  · rw [show ∑ p : (ι → ZMod 2) × (ι → ZMod 2), (if p.1 ∈ L p.2 then (P p).toReal else 0) =
        ∑ y : ι → ZMod 2, (PY y).toReal * ∑ x ∈ L y, condProb y x by
      rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ (hcond_joint y x).symm]
    have hH_nn : 0 ≤ H := codeCondEntropy_nonneg C δ hδ0 hδ_le1
    have hsqc_gt1 : 1 < Real.sqrt c := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc
    have hsqc_pos : 0 < Real.sqrt c := zero_lt_one.trans hsqc_gt1
    rcases hH_nn.eq_or_lt with hH0 | hH_pos
    · have hfib_zero : ∀ y (hy : PY y ≠ 0),
          pmfEntropyBase 2 (((P.fiberCond Prod.snd y hy).map Prod.fst)) = 0 := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
          split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (pmfEntropyBase_nonneg 2 _);
            exact le_rfl]).mp
          ((codeCondEntropy_eq_sum_fiber C δ hδ0 hδ_le1).symm.trans hH0.symm)
        intro y hy; have hy0 := hall y (Finset.mem_univ y); rw [dite_eq_left hy] at hy0
        exact (mul_eq_zero.mp hy0).resolve_left (ENNReal.toReal_pos hy (PY.apply_ne_top y)).ne'
      have hcov1 : ∑ y : ι → ZMod 2, (PY y).toReal * ∑ x ∈ L y, condProb y x = 1 := by
        rw [← PY.sum_toReal_eq_one]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : PY y = 0
        · simp [hy]
        · have he0 : pmfShannonEntropyReal _ / Real.log (2 : ℕ) = 0 := hfib_zero y hy
          obtain ⟨x₀, hx₀⟩ := (InformationTheory.pmfShannonEntropyReal_eq_zero_iff _).mp
            ((div_eq_zero_iff.mp he0).resolve_right hlog2_pos.ne')
          have hx₀_prob : condProb y x₀ = 1 := by
            dsimp only [condProb]
            simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte, hx₀, PMF.pure_apply_self,
              ENNReal.toReal_one]
          have hx₀_mem : x₀ ∈ L y := Finset.mem_filter.mpr
            ⟨Finset.mem_univ x₀, hcond_supp_C y x₀ (by linarith), by
              rw [show p_thr = 1 by dsimp [p_thr]; rw [← hH0, mul_zero, neg_zero, Real.rpow_zero],
                hx₀_prob]⟩
          rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ by
              dsimp only [condProb]
              simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte, hx₀, PMF.pure_apply, hne,
                ↓reduceIte, ENNReal.toReal_zero])
            (fun h ↦ (h hx₀_mem).elim), hx₀_prob, mul_one]
      rw [hcov1]; nlinarith [inv_pos.mpr hsqc_pos, inv_le_one_of_one_le₀ hsqc_gt1.le]
    · let ξ : (ι → ZMod 2) → ℝ := fun y ↦
        if hy : PY y ≠ 0 then pmfEntropyBase 2 (((P.fiberCond Prod.snd y hy).map Prod.fst)) else 0
      have hξ_nn : ∀ y, 0 ≤ ξ y := fun y ↦ by
        dsimp only [ξ]; split_ifs <;> [exact pmfEntropyBase_nonneg 2 _; exact le_rfl]
      have hξ_exp : ∑ y : ι → ZMod 2, (PY y).toReal * ξ y = H := by
        have hfib : H = ∑ y : ι → ZMod 2, if hy : PY y ≠ 0 then
            (PY y).toReal * pmfEntropyBase 2 (((P.fiberCond Prod.snd y hy).map Prod.fst)) else 0 :=
          codeCondEntropy_eq_sum_fiber C δ hδ0 hδ_le1
        rw [hfib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [ξ]; split_ifs <;> [rfl; exact mul_zero _]
      let A : Finset (ι → ZMod 2) := Finset.univ.filter fun y ↦ ξ y < Real.sqrt c * H
      have hmarkov : 1 - (Real.sqrt c)⁻¹ ≤ ∑ y ∈ A, (PY y).toReal := by
        have hbad : Real.sqrt c * H *
            (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ξ y < Real.sqrt c * H), (PY y).toReal) ≤ H := by
          rw [Finset.mul_sum]
          calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ξ y < Real.sqrt c * H),
                (PY y).toReal * ξ y := Finset.sum_le_sum fun y hy ↦ by
                  rw [mul_comm (Real.sqrt c * H)]
                  exact mul_le_mul_of_nonneg_left (not_lt.mp (Finset.mem_filter.mp hy).2)
                    ENNReal.toReal_nonneg
            _ ≤ ∑ y : ι → ZMod 2, (PY y).toReal * ξ y :=
                Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hξ_nn y)
            _ = H := hξ_exp
        have hbad_le : ∑ y ∈ Finset.univ.filter (fun y ↦ ¬ ξ y < Real.sqrt c * H), (PY y).toReal ≤
            (Real.sqrt c)⁻¹ := ((le_div_iff₀' (mul_pos hsqc_pos hH_pos)).mpr hbad).trans_eq <| by
          have h1 : H ≠ 0 := hH_pos.ne'; have h2 : Real.sqrt c ≠ 0 := hsqc_pos.ne'; field_simp
        have hsp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun y : ι → ZMod 2 ↦ ξ y < Real.sqrt c * H) (f := fun y ↦ (PY y).toReal)
        rw [PY.sum_toReal_eq_one] at hsp; dsimp only [A]; linarith
      have hfiber_cov : ∀ y ∈ A, PY y ≠ 0 → 1 - (Real.sqrt c)⁻¹ ≤ ∑ x ∈ L y, condProb y x := by
        intro y hyA hy
        have hξ_lt : ξ y < Real.sqrt c * H := (Finset.mem_filter.mp hyA).2
        set V := ((P.fiberCond Prod.snd y hy).map Prod.fst)
        have hH_ge : (1 - ∑ x ∈ L y, condProb y x) * (c * H) ≤ ξ y := by
          have hcomp : 1 - ∑ x ∈ L y, condProb y x = ∑ x ∈ Finset.univ \ L y, (V x).toReal := by
            have h1 : (∑ x ∈ L y, (V x).toReal) + (∑ x ∈ Finset.univ \ L y, (V x).toReal) = 1 := by
              rw [← Finset.sum_union disjoint_sdiff_self_right,
                Finset.union_sdiff_of_subset (Finset.subset_univ _), V.sum_toReal_eq_one]
            have h2 : ∑ x ∈ L y, condProb y x = ∑ x ∈ L y, (V x).toReal :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [condProb, hy, V]
            linarith
          rw [hcomp, Finset.sum_mul]; dsimp only [ξ]
          simp only [hy, ne_eq, not_false_eq_true, ↓reduceDIte, pmfEntropyBase_def, Finset.sum_div]
          refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦
              div_nonneg (Real.negMulLog_nonneg ENNReal.toReal_nonneg
                (ENNReal.toReal_mono ENNReal.one_ne_top (V.coe_le_one x))) hlog2_pos.le)
          rcases (ENNReal.toReal_nonneg (a := V x)).eq_or_lt with hx0 | hx_pos
          · rw [← hx0]; simp
          · have hxC : x ∈ C := hcond_supp_C y x (by simpa [condProb, hy, V] using hx_pos)
            have hx_lt : (V x).toReal < p_thr := by
              by_contra hge; push Not at hge
              exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_univ x, hxC, by simpa [condProb, hy, V] using hge⟩)
            rw [Real.negMulLog_def, le_div_iff₀ hlog2_pos]
            have hlog_lt := Real.log_lt_log hx_pos hx_lt
            rw [show Real.log p_thr = -(c * H) * Real.log (2 : ℕ) by
              dsimp [p_thr]
              simpa [Nat.cast_ofNat] using Real.log_rpow (by norm_num : (0 : ℝ) < 2) (-(c * H))]
              at hlog_lt
            nlinarith
        have h1 := (le_div_iff₀ (mul_pos (zero_lt_one.trans hc) hH_pos)).mpr (hH_ge.trans hξ_lt.le)
        have hsimp : (Real.sqrt c * H) / (c * H) = (Real.sqrt c)⁻¹ := by
          have hc_sq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (by linarith)
          have hHne : H ≠ 0 := hH_pos.ne'; have hsqne : Real.sqrt c ≠ 0 := hsqc_pos.ne'
          field_simp; linarith
        linarith
      have hfactor_nn : 0 ≤ 1 - (Real.sqrt c)⁻¹ := by linarith [inv_le_one_of_one_le₀ hsqc_gt1.le]
      calc (1 - (Real.sqrt c)⁻¹) ^ 2 = (1 - (Real.sqrt c)⁻¹) * (1 - (Real.sqrt c)⁻¹) := sq _
        _ ≤ (∑ y ∈ A, (PY y).toReal) * (1 - (Real.sqrt c)⁻¹) :=
            mul_le_mul_of_nonneg_right hmarkov hfactor_nn
        _ = ∑ y ∈ A, (PY y).toReal * (1 - (Real.sqrt c)⁻¹) := Finset.sum_mul ..
        _ ≤ ∑ y ∈ A, (PY y).toReal * ∑ x ∈ L y, condProb y x := Finset.sum_le_sum fun y hyA ↦ by
            by_cases hy : PY y = 0
            · simp [hy]
            · exact mul_le_mul_of_nonneg_left (hfiber_cov y hyA hy) ENNReal.toReal_nonneg
        _ ≤ ∑ y : ι → ZMod 2, (PY y).toReal * ∑ x ∈ L y, condProb y x :=
            Finset.sum_le_univ_sum_of_nonneg fun y ↦
              mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ by
                dsimp only [condProb]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])

end ListDecodingLemma

/-! ### 3. BSC Sum Conditional Independence -/

section BSCSumProperty

private lemma bscCompose_eta {δ δ' : ℝ} (h12 : 1 - 2 * δ ≠ 0) :
    δ + (δ' - δ) / (1 - 2 * δ) - 2 * ((δ' - δ) / (1 - 2 * δ)) * δ = δ' := by
  rw [show δ + (δ' - δ) / (1 - 2 * δ) - 2 * ((δ' - δ) / (1 - 2 * δ)) * δ =
    δ + (δ' - δ) / (1 - 2 * δ) * (1 - 2 * δ) by ring, div_mul_cancel₀ _ h12]; ring

/-- Joint law `(X, X + Y)` of independent `X ~ BSC(γ)` and `Y ~ BSC(δ)`. -/
def bscSumJointPMF (ι : Type*) [Fintype ι] (γ δ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF ((ι → ZMod 2) × (ι → ZMod 2)) :=
  (bscNoisePMF ι γ hγ0 hγ1).bind fun x ↦ (bscNoisePMF ι δ hδ0 hδ1).map fun y ↦ (x, x + y)

lemma bscSumJointPMF_def (ι : Type*) [Fintype ι] (γ δ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bscSumJointPMF ι γ δ hγ0 hγ1 hδ0 hδ1 =
      (bscNoisePMF ι γ hγ0 hγ1).bind fun x ↦ (bscNoisePMF ι δ hδ0 hδ1).map fun y ↦ (x, x + y) :=
  (rfl)

lemma bscSumJointPMF_apply {ι : Type*} [Fintype ι] (γ δ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x z : ι → ZMod 2) :
    bscSumJointPMF ι γ δ hγ0 hγ1 hδ0 hδ1 (x, z) =
      bscNoisePMF ι γ hγ0 hγ1 x * bscNoisePMF ι δ hδ0 hδ1 (x + z) :=
  bind_add_apply (bscNoisePMF ι γ hγ0 hγ1) (bscNoisePMF ι δ hδ0 hδ1) x z

private lemma bscCompose_mem_Icc {γ δ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ δ + γ - 2 * γ * δ ∧ δ + γ - 2 * γ * δ ≤ 1 := ⟨by nlinarith, by nlinarith⟩

/-- Marginal law of the sum of independent BSC noise vectors: `X + Y ~ BSC(δ + γ - 2 γ δ)`. -/
theorem bscSumJointPMF_map_snd {ι : Type*} [Fintype ι] (γ δ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bscSumJointPMF ι γ δ hγ0 hγ1 hδ0 hδ1).map Prod.snd =
      bscNoisePMF ι (δ + γ - 2 * γ * δ)
        (by nlinarith) (by nlinarith) := by
  classical
  ext z; rw [map_snd_apply_eq_sum]
  rw [show ∑ x : ι → ZMod 2, bscSumJointPMF ι γ δ hγ0 hγ1 hδ0 hδ1 (x, z) =
      ∑ x : ι → ZMod 2, ∏ i : ι,
        (bernoulliZMod2 γ hγ0 hγ1 (x i) * bernoulliZMod2 δ hδ0 hδ1 (x i + z i)) from
      Finset.sum_congr rfl fun x _ ↦ by
        simp only [bscSumJointPMF_apply, bscNoisePMF_apply, ← Finset.prod_mul_distrib,
          Pi.add_apply],
    ← Fintype.prod_sum
      (fun i b ↦ bernoulliZMod2 γ hγ0 hγ1 b * bernoulliZMod2 δ hδ0 hδ1 (b + z i)),
    bscNoisePMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_zmod2]; have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one (z i) with hz | hz <;> rw [hz]
  · simp only [bernoulliZMod2_apply, add_zero, h01, ↓reduceIte,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ1), ← ENNReal.ofReal_mul hγ0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hγ1) (sub_nonneg.mpr hδ1))
        (mul_nonneg hγ0 hδ0)]; congr 1; ring
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [bernoulliZMod2_apply, zero_add, h11, h01, ↓reduceIte,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hγ1), ← ENNReal.ofReal_mul hγ0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hγ1) hδ0)
        (mul_nonneg hγ0 (sub_nonneg.mpr hδ1))]; congr 1; ring

/-- Coordinate conditional probability `P(X_i = 1 | (X + Y)_i = b)`. -/
def condBitProb (γ δ : ℝ) (b : ZMod 2) : ℝ :=
  if b = 1 then γ * (1 - δ) / (γ * (1 - δ) + δ * (1 - γ))
  else γ * δ / (γ * δ + (1 - γ) * (1 - δ))

lemma condBitProb_def (γ δ : ℝ) (b : ZMod 2) :
    condBitProb γ δ b =
      if b = 1 then γ * (1 - δ) / (γ * (1 - δ) + δ * (1 - γ))
      else γ * δ / (γ * δ + (1 - γ) * (1 - δ)) := (rfl)

/-- Uniform positive lower bound on `condBitProb γ δ b`. -/
def condBitProbMin (γ δ : ℝ) : ℝ :=
  min (γ * δ / (γ * δ + (1 - γ) * (1 - δ))) (γ * (1 - δ) / (γ * (1 - δ) + δ * (1 - γ)))

lemma condBitProbMin_def (γ δ : ℝ) :
    condBitProbMin γ δ =
      min (γ * δ / (γ * δ + (1 - γ) * (1 - δ)))
        (γ * (1 - δ) / (γ * (1 - δ) + δ * (1 - γ))) := (rfl)

lemma condBitProb_mem_Icc {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (b : ZMod 2) : 0 ≤ condBitProb γ δ b ∧ condBitProb γ δ b ≤ 1 := by
  rw [condBitProb_def]; split_ifs
  · exact ⟨div_nonneg (by nlinarith) (by nlinarith), (div_le_one (by nlinarith)).mpr (by nlinarith)⟩
  · exact ⟨div_nonneg (by nlinarith) (by nlinarith), (div_le_one (by nlinarith)).mpr (by nlinarith)⟩

lemma condBitProbMin_pos {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < condBitProbMin γ δ :=
  lt_min (div_pos (by positivity) (by nlinarith)) (div_pos (by nlinarith) (by nlinarith))

lemma condBitProbMin_le (γ δ : ℝ) (b : ZMod 2) : condBitProbMin γ δ ≤ condBitProb γ δ b := by
  rw [condBitProbMin_def, condBitProb_def]
  split_ifs <;> [exact min_le_right _ _; exact min_le_left _ _]

/-- Conditional coordinate independence of BSC sums: conditioned on `X + Y = z`, the coordinates
of `X` are mutually independent Bernoulli random variables with parameters
`condBitProb γ δ (z i)`. -/
theorem bscSumJointPMF_fiberCond_map_fst {ι : Type*} [Fintype ι] {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (z : ι → ZMod 2)
    (hz : (bscSumJointPMF ι γ δ hγ0.le hγ1.le hδ0.le hδ1.le).map Prod.snd z ≠ 0) :
    ((bscSumJointPMF ι γ δ hγ0.le hγ1.le hδ0.le hδ1.le).fiberCond Prod.snd z hz).map Prod.fst =
      PMF.pi fun i : ι ↦
        bernoulliZMod2 (condBitProb γ δ (z i))
          (condBitProb_mem_Icc hγ0 hγ1 hδ0 hδ1 (z i)).1
          (condBitProb_mem_Icc hγ0 hγ1 hδ0 hδ1 (z i)).2 := by
  have hcomp_lt : 0 < δ + γ - 2 * γ * δ ∧ δ + γ - 2 * γ * δ < 1 := ⟨by nlinarith, by nlinarith⟩
  ext x
  rw [fiberCond_map_fst_apply, bscSumJointPMF_apply, bscSumJointPMF_map_snd, PMF.pi_apply,
    bscNoisePMF_apply, bscNoisePMF_apply, bscNoisePMF_apply]
  have hne : ∀ i : ι, bernoulliZMod2 (δ + γ - 2 * γ * δ)
      (bscCompose_mem_Icc hγ0.le hγ1.le hδ0.le hδ1.le).1
      (bscCompose_mem_Icc hγ0.le hγ1.le hδ0.le hδ1.le).2 (z i) ≠ 0 := fun i ↦ by
    rw [bernoulliZMod2_apply]
    split_ifs <;> [exact (ENNReal.ofReal_pos.mpr hcomp_lt.1).ne';
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne']
  rw [ENNReal.prod_inv_distrib fun i _ _ _ _ ↦ Or.inl (hne i), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have htoReal : (bernoulliZMod2 γ hγ0.le hγ1.le (x i) *
      bernoulliZMod2 δ hδ0.le hδ1.le ((x + z) i) *
      (bernoulliZMod2 (δ + γ - 2 * γ * δ)
        (bscCompose_mem_Icc hγ0.le hγ1.le hδ0.le hδ1.le).1
        (bscCompose_mem_Icc hγ0.le hγ1.le hδ0.le hδ1.le).2 (z i))⁻¹).toReal =
      (bernoulliZMod2 (condBitProb γ δ (z i))
        (condBitProb_mem_Icc hγ0 hγ1 hδ0 hδ1 (z i)).1
        (condBitProb_mem_Icc hγ0 hγ1 hδ0 hδ1 (z i)).2 (x i)).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, bernoulliZMod2_toReal,
      bernoulliZMod2_toReal, bernoulliZMod2_toReal, bernoulliZMod2_toReal, Pi.add_apply]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hd0 : 1 - (δ + γ - 2 * γ * δ) = γ * δ + (1 - γ) * (1 - δ) := by ring
    have hd1 : δ + γ - 2 * γ * δ = γ * (1 - δ) + δ * (1 - γ) := by ring
    have hd0ne : γ * δ + (1 - γ) * (1 - δ) ≠ 0 := by nlinarith
    have hd1ne : γ * (1 - δ) + δ * (1 - γ) ≠ 0 := by nlinarith
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (z i) with hz' | hz' <;> rw [hx, hz'] <;>
      simp only [zero_add, add_zero, h11, h01, ↓reduceIte, condBitProb_def]
    · rw [hd0, one_sub_div hd0ne, div_eq_mul_inv]; ring
    · rw [hd1, one_sub_div hd1ne, div_eq_mul_inv]; ring
    · rw [hd0, div_eq_mul_inv]
    · rw [hd1, div_eq_mul_inv]
  exact (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (hne i))) (PMF.apply_ne_top _ _)).mp htoReal

/-- Channel-degradation monotonicity: for `0 ≤ δ ≤ δ' < 1 / 2`,
`bitErrorProbAt C δ j ≤ bitErrorProbAt C δ' j`. -/
theorem bitErrorProbAt_mono_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδδ' : δ ≤ δ') (hδ' : δ' < 1 / 2) (j : ι) :
    bitErrorProbAt C δ hδ0 (by linarith) j ≤
      bitErrorProbAt C δ' (by linarith) (by linarith) j := by
  have h12δ : 0 < 1 - 2 * δ := by linarith
  set η : ℝ := (δ' - δ) / (1 - 2 * δ)
  have hη0 : 0 ≤ η := div_nonneg (by linarith) h12δ.le
  have hη1 : η ≤ 1 := (div_le_one h12δ).mpr (by linarith)
  have hcomp : δ + η - 2 * η * δ = δ' := bscCompose_eta h12δ.ne'
  set P' := codeChannelJointPMF C δ' (by linarith) (by linarith)
  let mapBit : (ι → ZMod 2) → ZMod 2 := fun y'' ↦
    if (∑ x : ι → ZMod 2, if x j = 0 then (P' (x, y'')).toReal else 0) ≤
       (∑ x : ι → ZMod 2, if x j = 1 then (P' (x, y'')).toReal else 0) then 1 else 0
  let degDec : (ι → ZMod 2) → PMF (ι → ZMod 2) := fun y' ↦
    (bscNoisePMF ι η hη0 hη1).map fun e _ ↦ mapBit (y' + e)
  refine (bitErrorProbAt_le_expected_bit_mismatch C δ hδ0 (by linarith) degDec j).trans_eq ?_
  have hlaw : ∀ (x y'' : ι → ZMod 2),
      ∑ e : ι → ZMod 2, (bscNoisePMF ι η hη0 hη1 e).toReal *
          (codeChannelJointPMF C δ hδ0 (by linarith) (x, y'' + e)).toReal =
        (P' (x, y'')).toReal := by
    intro x y''
    have hsum_enn : ∑ e : ι → ZMod 2,
        bscNoisePMF ι η hη0 hη1 e * bscNoisePMF ι δ hδ0 (by linarith) (x + (y'' + e)) =
        bscNoisePMF ι δ' (by linarith) (by linarith) (x + y'') := by
      have hsnd := congrArg (fun p : PMF (ι → ZMod 2) ↦ p (x + y''))
        (bscSumJointPMF_map_snd (ι := ι) η δ hη0 hη1 hδ0 (by linarith))
      rw [map_snd_apply_eq_sum] at hsnd
      rw [show ∑ e : ι → ZMod 2, bscSumJointPMF ι η δ hη0 hη1 hδ0 (by linarith) (e, x + y'') =
          ∑ e : ι → ZMod 2,
            bscNoisePMF ι η hη0 hη1 e * bscNoisePMF ι δ hδ0 (by linarith) (x + (y'' + e))
        from Finset.sum_congr rfl fun e _ ↦ by
          rw [bscSumJointPMF_apply]; congr 2; ext i; simp only [Pi.add_apply]; ring] at hsnd
      exact hsnd.trans (by simp only [hcomp])
    rw [← show ∑ e : ι → ZMod 2,
          bscNoisePMF ι η hη0 hη1 e * codeChannelJointPMF C δ hδ0 (by linarith) (x, y'' + e) =
          P' (x, y'') by
        simp_rw [codeChannelJointPMF_apply, ← mul_assoc,
          mul_comm (bscNoisePMF ι η hη0 hη1 _) (Additive.uniformSubgroupPMF C.toAddSubgroup x),
          mul_assoc, ← Finset.mul_sum, hsum_enn]; exact (codeChannelJointPMF_apply ..).symm,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm
  have hdec_eval : ∀ y' (b : ZMod 2),
      (∑ xhat : ι → ZMod 2, if xhat j ≠ b then (degDec y' xhat).toReal else 0) =
        ∑ e : ι → ZMod 2,
          if mapBit (y' + e) ≠ b then (bscNoisePMF ι η hη0 hη1 e).toReal else 0 := fun y' b ↦ by
    simpa only [mul_ite, mul_one, mul_zero, degDec] using
      pmf_map_sum_toReal (bscNoisePMF ι η hη0 hη1) (fun e _ ↦ mapBit (y' + e))
        (fun xhat ↦ if xhat j ≠ b then (1 : ℝ) else 0)
  simp_rw [hdec_eval]; rw [Fintype.sum_prod_type]
  have hreidx : ∑ x : ι → ZMod 2, ∑ y' : ι → ZMod 2,
      (codeChannelJointPMF C δ hδ0 (by linarith) (x, y')).toReal *
        (∑ e : ι → ZMod 2,
          if mapBit (y' + e) ≠ x j then (bscNoisePMF ι η hη0 hη1 e).toReal else 0) =
      ∑ y'' : ι → ZMod 2, ∑ x : ι → ZMod 2,
        if mapBit y'' ≠ x j then (P' (x, y'')).toReal else 0 := by
    calc _ = ∑ x : ι → ZMod 2, ∑ e : ι → ZMod 2, ∑ y' : ι → ZMod 2,
            if mapBit (y' + e) ≠ x j then
              (bscNoisePMF ι η hη0 hη1 e).toReal *
                (codeChannelJointPMF C δ hδ0 (by linarith) (x, y')).toReal
            else 0 := Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ x : ι → ZMod 2, ∑ e : ι → ZMod 2, ∑ y'' : ι → ZMod 2,
            if mapBit y'' ≠ x j then
              (bscNoisePMF ι η hη0 hη1 e).toReal *
                (codeChannelJointPMF C δ hδ0 (by linarith) (x, y'' + e)).toReal
            else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦ by
          let eqv : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
            ⟨(· + e), (· + e), fun y ↦ by ext i; simp [add_assoc, zmod2_add_self],
              fun y ↦ by ext i; simp [add_assoc, zmod2_add_self]⟩
          rw [← eqv.sum_comp]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [eqv, add_assoc, zmod2_vec_add_self]
      _ = ∑ x : ι → ZMod 2, ∑ y'' : ι → ZMod 2,
            if mapBit y'' ≠ x j then (P' (x, y'')).toReal else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y'' _ ↦ ?_
            by_cases h : mapBit y'' = x j
            · simp [h]
            · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]; exact hlaw x y''
      _ = _ := Finset.sum_comm
  rw [hreidx, bitErrorProbAt_eq_sum_min]; refine Finset.sum_congr rfl fun y'' _ ↦ ?_
  dsimp only [mapBit]; split_ifs with hle
  · rw [min_eq_left hle]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;> simp [hx]
  · rw [min_eq_right (le_of_not_ge hle)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rcases zmod2_eq_zero_or_one (x j) with hx | hx <;> simp [hx]

end BSCSumProperty

end Papers.arxiv_2411_13493

end
