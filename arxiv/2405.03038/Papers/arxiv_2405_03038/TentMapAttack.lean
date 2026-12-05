module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Papers.arxiv_2405_03038.DynamicsDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Tent-Map Stream Cipher Attack, Interval Halving, and PRG / OWF Breaks

Formalizes Section 3.2 (`main.tex:325-390`) of *On the use of dynamical systems in cryptography*
(`arXiv:2405.03038`):

- Exact worked 4-step interval-shrinking example for `μ = 2` and `C = [0, 1, 0, 0]`
  (`tent_example_step1`–`tent_example_step4`, `main.tex:356-364`).
- General exact interval-halving theorem (`tentBranchInv`, `tentFoldInv`,
  `tentMap_two_eq_tentFoldInv`, `tentFoldInv_dist`, `tent_candidateSet_subset_two_intervals`,
  Remark 6, `main.tex:366-368`): every step halves candidate interval widths by `1/2`, and after
  `n` iterations any two matching dyadic keys `x, y ∈ I_n` satisfy `y = x ∨ y = 1 - x`
  (`tent_dyadic_unique_up_to_symmetry`), while strict uniqueness fails for `x ≠ 1/2`
  (`refute_remark6_strict_uniqueness`).
- Exact dyadic arithmetic (`main.tex:380`): `tentMap 2` maps `I_l` to `I_l`, outputs only even
  numerators (`dyadicTentStep_even`), and collapses every `x ∈ I_l` to `0` after `l + 1` steps
  (`tentMap_two_dyadic_collapse`), while the claim that preimages in `I_l` always have opposite
  numerator parity (and cardinality 2) is refuted (`refute_line380_preimage_opposite_parity`).
- Executable polynomial-time discretized tent-map generator `tentWordGenerator`, polynomial-time
  interval-shrinking inverter `tentWordInvert`, formal refutation of one-wayness
  (`not_oneWay_tentWordGenerator`), unconditional refutation of PRG security
  (`not_pseudorandomGenerator_tentWordGenerator`), and the re-run interval-attack distinguisher
  `tentAttackDistinguisher` (`advantage_tentAttackDistinguisher_ge`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Set Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Exact 4-step worked example (`main.tex:356-364`) -/

/-- Step 1 of Section 3.2 (`main.tex:358`): for `μ = 2` and `c₁ = 0`,
`A^(1) = [0, 1/4] ∪ [3/4, 1]`. -/
theorem tent_example_step1 :
    candidateSet (tentMap 2) tentEncoder [false] =
      Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 := by
  ext x
  simp only [mem_candidateSet_iff, mem_unitIcc, mem_union, mem_Icc,
    List.length_singleton, Fin.forall_fin_one, Fin.val_zero, zero_add, Function.iterate_one,
    Fin.getElem_fin, List.getElem_cons_zero, tentEncoder_eq_false_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    by_cases hx : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hx] at h
      exact Or.inl ⟨h0, by linarith⟩
    · rw [tentMap_of_half_le 2 (le_of_not_ge hx)] at h
      exact Or.inr ⟨by linarith, h1⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨⟨h0, by linarith⟩, ?_⟩
      rw [tentMap_of_le_half 2 (by linarith)]
      linarith
    · refine ⟨⟨by linarith, h1⟩, ?_⟩
      rw [tentMap_of_half_le 2 (by linarith)]
      linarith

/-- Step 2 of Section 3.2 (`main.tex:359`): for `μ = 2` and `c₁ = 0, c₂ = 1`,
the exact candidate set is `A^(2) = (1/8, 1/4] ∪ [3/4, 7/8)`. -/
theorem tent_example_step2 :
    candidateSet (tentMap 2) tentEncoder [false, true] =
      Ioc (1 / 8 : ℝ) (1 / 4) ∪ Ico (3 / 4) (7 / 8) := by
  ext x
  rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, mem_candidateSet_concat_iff,
    tent_example_step1]
  simp only [mem_union, mem_Icc, mem_Ioc, mem_Ico,
    List.length_singleton, Function.iterate_succ_apply',
    Function.iterate_zero, id_eq, tentEncoder_eq_true_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, h2⟩
    · have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      rw [hf1, tentMap_of_le_half 2 (by linarith)] at h2
      exact Or.inl ⟨by linarith, h1⟩
    · have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      rw [hf1, tentMap_of_le_half 2 (by linarith)] at h2
      exact Or.inr ⟨h0, by linarith⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨Or.inl ⟨by linarith, h1⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      rw [hf1, tentMap_of_le_half 2 (by linarith)]
      linarith
    · refine ⟨Or.inr ⟨h0, by linarith⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      rw [hf1, tentMap_of_le_half 2 (by linarith)]
      linarith

/-- Step 3 of Section 3.2 (`main.tex:361`): for `μ = 2` and `c = [0, 1, 0]`,
the exact candidate set is `A^(3) = [3/16, 1/4] ∪ [3/4, 13/16]`. -/
theorem tent_example_step3 :
    candidateSet (tentMap 2) tentEncoder [false, true, false] =
      Icc (3 / 16 : ℝ) (1 / 4) ∪ Icc (3 / 4) (13 / 16) := by
  ext x
  rw [show ([false, true, false] : List Bool) = [false, true] ++ [false] from rfl,
    mem_candidateSet_concat_iff, tent_example_step2]
  simp only [mem_union, mem_Ioc, mem_Ico, mem_Icc,
    List.length_cons, List.length_nil, Nat.reduceAdd,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, tentEncoder_eq_false_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, h3⟩
    · have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * x := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      rw [hf2, tentMap_of_half_le 2 (by linarith)] at h3
      exact Or.inl ⟨by linarith, h1⟩
    · have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * (1 - x) := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      rw [hf2, tentMap_of_half_le 2 (by linarith)] at h3
      exact Or.inr ⟨h0, by linarith⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨Or.inl ⟨by linarith, h1⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * x := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      rw [hf2, tentMap_of_half_le 2 (by linarith)]
      linarith
    · refine ⟨Or.inr ⟨h0, by linarith⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * (1 - x) := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      rw [hf2, tentMap_of_half_le 2 (by linarith)]
      linarith

/-- Step 4 of Section 3.2 (`main.tex:362`): for `μ = 2` and `c = [0, 1, 0, 0]`,
the exact candidate set is `A^(4) = [7/32, 1/4] ∪ [3/4, 25/32]`
(`7/32 = 0.21875`, `25/32 = 0.78125`). -/
theorem tent_example_step4 :
    candidateSet (tentMap 2) tentEncoder [false, true, false, false] =
      Icc (7 / 32 : ℝ) (1 / 4) ∪ Icc (3 / 4) (25 / 32) := by
  ext x
  rw [show ([false, true, false, false] : List Bool) = [false, true, false] ++ [false] from rfl,
    mem_candidateSet_concat_iff, tent_example_step3]
  simp only [mem_union, mem_Icc,
    List.length_cons, List.length_nil, Nat.reduceAdd, Function.iterate_succ_apply',
    Function.iterate_zero, id_eq, tentEncoder_eq_false_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩ | ⟨h0, h1⟩, h4⟩
    · have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * x := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      have hf3 : tentMap 2 (tentMap 2 (tentMap 2 x)) = 2 - 8 * x := by
        rw [hf2, tentMap_of_half_le 2 (by linarith)]; ring
      rw [hf3, tentMap_of_le_half 2 (by linarith)] at h4
      exact Or.inl ⟨by linarith, h1⟩
    · have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * (1 - x) := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      have hf3 : tentMap 2 (tentMap 2 (tentMap 2 x)) = 8 * x - 6 := by
        rw [hf2, tentMap_of_half_le 2 (by linarith)]; ring
      rw [hf3, tentMap_of_le_half 2 (by linarith)] at h4
      exact Or.inr ⟨h0, by linarith⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨Or.inl ⟨by linarith, h1⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * x := tentMap_of_le_half 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * x := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      have hf3 : tentMap 2 (tentMap 2 (tentMap 2 x)) = 2 - 8 * x := by
        rw [hf2, tentMap_of_half_le 2 (by linarith)]; ring
      rw [hf3, tentMap_of_le_half 2 (by linarith)]
      linarith
    · refine ⟨Or.inr ⟨h0, by linarith⟩, ?_⟩
      have hf1 : tentMap 2 x = 2 * (1 - x) := tentMap_of_half_le 2 (by linarith)
      have hf2 : tentMap 2 (tentMap 2 x) = 4 * (1 - x) := by
        rw [hf1, tentMap_of_le_half 2 (by linarith)]; ring
      have hf3 : tentMap 2 (tentMap 2 (tentMap 2 x)) = 8 * x - 6 := by
        rw [hf2, tentMap_of_half_le 2 (by linarith)]; ring
      rw [hf3, tentMap_of_le_half 2 (by linarith)]
      linarith

/-! ### General exact interval-halving theorem and Remark 6 (`main.tex:366-368`) -/

/-- Inverse branch of `tentMap 2` selected by the threshold bit `b`:
`u ↦ u / 2` for `b = false` (`[0, 1/2]`), and `u ↦ 1 - u / 2` for `b = true` (`[1/2, 1]`). -/
@[expose]
noncomputable def tentBranchInv (b : Bool) (u : ℝ) : ℝ :=
  if b then 1 - u / 2 else u / 2

/-- Iterated branch-inverse map `Φ_c = φ_{c₁} ∘ … ∘ φ_{cₜ}` corresponding to an output bit
sequence `c = [c₁, …, cₜ]`. -/
@[expose]
noncomputable def tentFoldInv (c : List Bool) (u : ℝ) : ℝ :=
  c.foldr tentBranchInv u

/-- Single-step branch recovery: `tentBranchInv (tentEncoder y) (tentMap 2 y) = y` for every
`y ∈ [0, 1]`. -/
theorem tentBranchInv_tentMap_two {y : ℝ} :
    tentBranchInv (tentEncoder y) (tentMap 2 y) = y := by
  by_cases hy : y ≤ 1 / 2
  · rw [(tentEncoder_eq_false_iff y).mpr hy, tentMap_of_le_half 2 hy]
    simp only [tentBranchInv, Bool.false_eq_true, ↓reduceIte]
    ring
  · have hy' : 1 / 2 < y := lt_of_not_ge hy
    rw [(tentEncoder_eq_true_iff y).mpr hy', tentMap_of_half_le 2 hy'.le]
    simp only [tentBranchInv, ↓reduceIte]
    ring

/-- Fundamental branch-inversion identity for the tent map: for any `x ∈ ℝ` and output prefix `c`
matching `G^1(x), …, G^t(x)`, `f₂(x) = tentFoldInv c (f₂^[t + 1] x)`. -/
theorem tentMap_two_eq_tentFoldInv {x : ℝ} {c : List Bool}
    (hc : ∀ i : Fin c.length, tentStreamBit 2 (i.1 + 1) x = c[i]) :
    tentMap 2 x = tentFoldInv c ((tentMap 2)^[c.length + 1] x) := by
  induction c generalizing x with
  | nil => simp [tentFoldInv]
  | cons b cs ih =>
    have hb : tentEncoder (tentMap 2 x) = b := by
      have h0 := hc ⟨0, by simp⟩
      simpa [tentStreamBit_eq_tentEncoder] using h0
    have hcs : ∀ i : Fin cs.length, tentStreamBit 2 (i.1 + 1) (tentMap 2 x) = cs[i] := by
      intro i
      have hi := hc ⟨i.1 + 1, by simp [i.2]⟩
      rw [← tentStreamBit_succ]
      simpa only [Fin.getElem_fin, List.getElem_cons_succ] using hi
    have hrec := ih hcs
    simp only [tentFoldInv, List.foldr_cons, List.length_cons] at hrec ⊢
    have hiter :
        (tentMap 2)^[cs.length + 1 + 1] x = (tentMap 2)^[cs.length + 1] (tentMap 2 x) := by
      rw [Function.iterate_succ_apply]
    rw [hiter, ← hrec, ← hb, tentBranchInv_tentMap_two]

/-- Exact distance halving per bit: `|tentFoldInv c u - tentFoldInv c v| = |u - v| / 2^|c|`. -/
theorem tentFoldInv_dist (c : List Bool) (u v : ℝ) :
    |tentFoldInv c u - tentFoldInv c v| = |u - v| / (2 : ℝ) ^ c.length := by
  induction c with
  | nil => simp [tentFoldInv]
  | cons b cs ih =>
    have hcons (w : ℝ) : tentFoldInv (b :: cs) w = tentBranchInv b (tentFoldInv cs w) := rfl
    rw [hcons u, hcons v, List.length_cons, pow_succ]
    cases b <;> simp only [tentBranchInv, Bool.false_eq_true, ↓reduceIte]
    · have hsub :
          tentFoldInv cs u / 2 - tentFoldInv cs v / 2 =
            (tentFoldInv cs u - tentFoldInv cs v) / 2 := by ring
      rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ih, div_div]
    · have hsub :
          (1 - tentFoldInv cs u / 2) - (1 - tentFoldInv cs v / 2) =
            -(tentFoldInv cs u - tentFoldInv cs v) / 2 := by ring
      rw [hsub, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), ih, div_div]

/-- `tentFoldInv c` maps `[0, 1]` into the closed interval between `tentFoldInv c 0` and
`tentFoldInv c 1`. -/
theorem tentFoldInv_mem_Icc (c : List Bool) {u : ℝ} (hu : u ∈ unitIcc) :
    tentFoldInv c u ∈
      Icc (min (tentFoldInv c 0) (tentFoldInv c 1))
        (max (tentFoldInv c 0) (tentFoldInv c 1)) := by
  induction c with
  | nil =>
    rw [mem_unitIcc] at hu
    simpa [tentFoldInv] using hu
  | cons b cs ih =>
    have h0 : min (tentFoldInv cs 0) (tentFoldInv cs 1) ≤ tentFoldInv cs u := ih.1
    have h1 : tentFoldInv cs u ≤ max (tentFoldInv cs 0) (tentFoldInv cs 1) := ih.2
    have hcons (v : ℝ) : tentFoldInv (b :: cs) v = tentBranchInv b (tentFoldInv cs v) := rfl
    rw [mem_Icc, hcons 0, hcons 1, hcons u]
    cases b <;> simp only [tentBranchInv, Bool.false_eq_true, ↓reduceIte]
    · constructor
      · rcases le_total (tentFoldInv cs 0) (tentFoldInv cs 1) with hle | hle
        · rw [min_eq_left hle] at h0
          rw [min_eq_left (by linarith)]
          linarith
        · rw [min_eq_right hle] at h0
          rw [min_eq_right (by linarith)]
          linarith
      · rcases le_total (tentFoldInv cs 0) (tentFoldInv cs 1) with hle | hle
        · rw [max_eq_right hle] at h1
          rw [max_eq_right (by linarith)]
          linarith
        · rw [max_eq_left hle] at h1
          rw [max_eq_left (by linarith)]
          linarith
    · constructor
      · rcases le_total (tentFoldInv cs 0) (tentFoldInv cs 1) with hle | hle
        · rw [max_eq_right hle] at h1
          rw [min_eq_right (by linarith)]
          linarith
        · rw [max_eq_left hle] at h1
          rw [min_eq_left (by linarith)]
          linarith
      · rcases le_total (tentFoldInv cs 0) (tentFoldInv cs 1) with hle | hle
        · rw [min_eq_left hle] at h0
          rw [max_eq_left (by linarith)]
          linarith
        · rw [min_eq_right hle] at h0
          rw [max_eq_right (by linarith)]
          linarith

/-- **Exact interval-halving theorem for the tent-map attack (`Remark 6, main.tex:366-368`)**:
For EVERY observed output sequence `c : List Bool`, the candidate set
`candidateSet (tentMap 2) tentEncoder c` is contained in two symmetric closed intervals
`[lo/2, hi/2] ∪ [1 - hi/2, 1 - lo/2]`, each of exact width `1 / 2^(c.length + 1)` (shrinking by
factor `1/2` at every step). -/
theorem tent_candidateSet_subset_two_intervals (c : List Bool) :
    let lo := min (tentFoldInv c 0) (tentFoldInv c 1)
    let hi := max (tentFoldInv c 0) (tentFoldInv c 1)
    hi / 2 - lo / 2 = 1 / (2 : ℝ) ^ (c.length + 1) ∧
      candidateSet (tentMap 2) tentEncoder c ⊆
        Icc (lo / 2) (hi / 2) ∪ Icc (1 - hi / 2) (1 - lo / 2) := by
  dsimp only
  set lo := min (tentFoldInv c 0) (tentFoldInv c 1)
  set hi := max (tentFoldInv c 0) (tentFoldInv c 1)
  constructor
  · have hdiff : hi - lo = |tentFoldInv c 0 - tentFoldInv c 1| := by
      rcases le_total (tentFoldInv c 0) (tentFoldInv c 1) with hle | hle
      · rw [show hi = tentFoldInv c 1 from max_eq_right hle,
          show lo = tentFoldInv c 0 from min_eq_left hle,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      · rw [show hi = tentFoldInv c 0 from max_eq_left hle,
          show lo = tentFoldInv c 1 from min_eq_right hle,
          abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdist : |tentFoldInv c 0 - tentFoldInv c 1| = 1 / (2 : ℝ) ^ c.length := by
      rw [tentFoldInv_dist]
      norm_num
    rw [show hi / 2 - lo / 2 = (hi - lo) / 2 by ring, hdiff, hdist, pow_succ, div_div]
  · intro x hx
    have hfold := tentMap_two_eq_tentFoldInv hx.2
    have hiter_mem : (tentMap 2)^[c.length + 1] x ∈ unitIcc :=
      (tentMap_mapsTo_unitIcc (by norm_num) le_rfl).iterate (c.length + 1) hx.1
    have hfx_mem : tentMap 2 x ∈ Icc lo hi :=
      hfold ▸ tentFoldInv_mem_Icc c hiter_mem
    by_cases hhalf : x ≤ 1 / 2
    · rw [tentMap_of_le_half 2 hhalf] at hfx_mem
      exact Or.inl ⟨by linarith [hfx_mem.1], by linarith [hfx_mem.2]⟩
    · rw [tentMap_of_half_le 2 (le_of_not_ge hhalf)] at hfx_mem
      exact Or.inr ⟨by linarith [hfx_mem.2], by linarith [hfx_mem.1]⟩

/-- **Dyadic key recovery up to mirror symmetry (`Remark 6, main.tex:367`)**:
If two dyadic keys `x, y ∈ I_n` agree on their first `n` tent-map output bits, then
`y = x ∨ y = 1 - x`, so `tentMap 2 y = tentMap 2 x` and their entire infinite future streams
agree (`∀ j ≥ 1, tentStreamBit 2 j y = tentStreamBit 2 j x`). -/
theorem tent_dyadic_unique_up_to_symmetry {n : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicGrid n) (hy : y ∈ dyadicGrid n)
    (hagree : ∀ i : Fin n, tentStreamBit 2 (i.1 + 1) x = tentStreamBit 2 (i.1 + 1) y) :
    (y = x ∨ y = 1 - x) ∧ tentMap 2 y = tentMap 2 x ∧
      ∀ j ≥ 1, tentStreamBit 2 j y = tentStreamBit 2 j x := by
  let c : List Bool := List.ofFn fun i : Fin n => tentStreamBit 2 (i.1 + 1) x
  have hcx : ∀ i : Fin c.length, tentStreamBit 2 (i.1 + 1) x = c[i] := by
    intro i; simp [c, Fin.getElem_fin]
  have hcy : ∀ i : Fin c.length, tentStreamBit 2 (i.1 + 1) y = c[i] := by
    intro i
    have hi : i.1 < n := by simpa [c] using i.2
    have h := hagree ⟨i.1, hi⟩
    simpa [c, Fin.getElem_fin] using h.symm
  have hfx := tentMap_two_eq_tentFoldInv hcx
  have hfy := tentMap_two_eq_tentFoldInv hcy
  have hmem_x : (tentMap 2)^[c.length + 1] x ∈ unitIcc :=
    (tentMap_mapsTo_unitIcc (by norm_num) le_rfl).iterate _ (dyadicGrid_subset_unitIcc n hx)
  have hmem_y : (tentMap 2)^[c.length + 1] y ∈ unitIcc :=
    (tentMap_mapsTo_unitIcc (by norm_num) le_rfl).iterate _ (dyadicGrid_subset_unitIcc n hy)
  have hdist_f : |tentMap 2 x - tentMap 2 y| ≤ 1 / (2 : ℝ) ^ n := by
    rw [hfx, hfy, tentFoldInv_dist]
    have hclen : c.length = n := by simp [c]
    rw [hclen]
    have habs : |(tentMap 2)^[n + 1] x - (tentMap 2)^[n + 1] y| ≤ 1 := by
      rw [hclen] at hmem_x hmem_y
      rw [abs_le]
      constructor <;> linarith [hmem_x.1, hmem_x.2, hmem_y.1, hmem_y.2]
    exact div_le_div_of_nonneg_right habs (by positivity)
  have hsymm_eq : ∀ u v : ℝ, u ∈ dyadicGrid n → v ∈ dyadicGrid n →
      u ≤ 1 / 2 → v ≤ 1 / 2 → |tentMap 2 u - tentMap 2 v| ≤ 1 / (2 : ℝ) ^ n → u = v := by
    intro u v hu hv hu_h hv_h hdf
    by_contra hne
    have hsep := inv_two_pow_le_dist_of_mem_dyadicGrid hu hv hne
    rw [tentMap_of_le_half 2 hu_h, tentMap_of_le_half 2 hv_h, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdf
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    linarith
  have hxy : y = x ∨ y = 1 - x := by
    by_cases hx_h : x ≤ 1 / 2 <;> by_cases hy_h : y ≤ 1 / 2
    · exact Or.inl (hsymm_eq x y hx hy hx_h hy_h hdist_f).symm
    · have hy'_h : 1 - y ≤ 1 / 2 := by linarith
      have hdf' : |tentMap 2 x - tentMap 2 (1 - y)| ≤ 1 / (2 : ℝ) ^ n := by
        simpa [tentMap_one_sub] using hdist_f
      have heq := hsymm_eq x (1 - y) hx (one_sub_mem_dyadicGrid hy) hx_h hy'_h hdf'
      exact Or.inr (by linarith)
    · have hx'_h : 1 - x ≤ 1 / 2 := by linarith
      have hdf' : |tentMap 2 (1 - x) - tentMap 2 y| ≤ 1 / (2 : ℝ) ^ n := by
        simpa [tentMap_one_sub] using hdist_f
      have heq := hsymm_eq (1 - x) y (one_sub_mem_dyadicGrid hx) hy hx'_h hy_h hdf'
      exact Or.inr heq.symm
    · have hx'_h : 1 - x ≤ 1 / 2 := by linarith
      have hy'_h : 1 - y ≤ 1 / 2 := by linarith
      have hdf' : |tentMap 2 (1 - x) - tentMap 2 (1 - y)| ≤ 1 / (2 : ℝ) ^ n := by
        simpa [tentMap_one_sub] using hdist_f
      have heq := hsymm_eq (1 - x) (1 - y) (one_sub_mem_dyadicGrid hx)
        (one_sub_mem_dyadicGrid hy) hx'_h hy'_h hdf'
      exact Or.inl (by linarith)
  have hf_eq : tentMap 2 y = tentMap 2 x := by
    rcases hxy with rfl | rfl
    · rfl
    · exact tentMap_one_sub 2 x
  refine ⟨hxy, hf_eq, fun j hj => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [tentStreamBit_succ, hf_eq, ← tentStreamBit_succ]

/-- **Formalization note on Remark 6 strict uniqueness (`main.tex:367`)**:
For every precision `n ≥ 2`, `1/4` and `3/4` are two distinct keys in `dyadicGrid n` whose entire
infinite tent-map output streams coincide (mirror symmetry `y ↔ 1 - y`), so a unique `y` is
determined only up to reflection `y ↔ 1 - y`. -/
theorem refute_remark6_strict_uniqueness {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 4 ∈ dyadicGrid n ∧
      (3 : ℝ) / 4 ∈ dyadicGrid n ∧
      (1 : ℝ) / 4 ≠ 3 / 4 ∧
      ∀ j ≥ 1, tentStreamBit 2 j (3 / 4) = tentStreamBit 2 j (1 / 4) := by
  have h14 : (1 : ℝ) / 4 ∈ dyadicGrid n := by
    refine ⟨2 ^ (n - 2), Nat.pow_le_pow_right (by decide) (Nat.sub_le n 2), ?_⟩
    have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add]
      ring
    symm
    rw [dyadicPoint_eq_iff, hpow]
    push_cast
    ring
  have h34 : (3 : ℝ) / 4 ∈ dyadicGrid n := by
    rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
    exact one_sub_mem_dyadicGrid h14
  refine ⟨h14, h34, by norm_num, fun j hj => ?_⟩
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
  exact tentStreamBit_one_sub 2 hj (1 / 4)

/-! ### Exact dyadic arithmetic and refutation of line 380 (`main.tex:380`) -/

/-- `tentMap 2` maps `dyadicGrid l` into itself (`main.tex:380`). -/
theorem tentMap_two_mapsTo_dyadicGrid (l : ℕ) :
    MapsTo (tentMap 2) (dyadicGrid l) (dyadicGrid l) := by
  rintro x ⟨k, hk, rfl⟩
  rw [tentMap_two_dyadicPoint hk]
  exact dyadicPoint_mem_dyadicGrid (dyadicTentStep_le hk)

/-- Every image `dyadicTentStep l k` has an even numerator (`main.tex:380`). -/
theorem dyadicTentStep_even (l k : ℕ) : Even (dyadicTentStep l k) :=
  even_iff_two_dvd.mpr (two_dvd_dyadicTentStep l k)

/-- After `j ≤ l` iterations of `dyadicTentStep l`, the state is divisible by `2^j`. -/
theorem two_pow_dvd_dyadicTentStep_iterate {l j k : ℕ} (hjl : j ≤ l) :
    2 ^ j ∣ (dyadicTentStep l)^[j] k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hdiv_j : 2 ^ j ∣ (dyadicTentStep l)^[j] k := ih (Nat.le_of_succ_le hjl)
    have hdiv_pow : 2 ^ j ∣ 2 ^ l := Nat.pow_dvd_pow 2 (Nat.le_of_succ_le hjl)
    rw [Function.iterate_succ_apply', ← two_mul_min_eq_dyadicTentStep, pow_succ, mul_comm (2 ^ j) 2]
    refine mul_dvd_mul_left 2 ?_
    by_cases hle : (dyadicTentStep l)^[j] k ≤ 2 ^ l - (dyadicTentStep l)^[j] k
    · rwa [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
      exact Nat.dvd_sub hdiv_pow hdiv_j

/-- Every dyadic state `k ≤ 2^l` collapses to `0` after `l + 1` iterations of
`dyadicTentStep l`. -/
theorem dyadicTentStep_iterate_eq_zero {l k j : ℕ} (hk : k ≤ 2 ^ l) (hj : l + 1 ≤ j) :
    (dyadicTentStep l)^[j] k = 0 := by
  have hle_l : (dyadicTentStep l)^[l] k ≤ 2 ^ l := by
    have hstep : ∀ t, (dyadicTentStep l)^[t] k ≤ 2 ^ l := by
      intro t
      induction t with
      | zero => exact hk
      | succ t iht =>
        rw [Function.iterate_succ_apply']
        exact dyadicTentStep_le iht
    exact hstep l
  have hdvd : 2 ^ l ∣ (dyadicTentStep l)^[l] k := two_pow_dvd_dyadicTentStep_iterate le_rfl
  have hstep_l1 : (dyadicTentStep l)^[l + 1] k = 0 := by
    rcases hdvd with ⟨q, hq⟩
    have hq_le : q ≤ 1 := by
      have hpos : 0 < 2 ^ l := by positivity
      nlinarith
    rw [Function.iterate_succ_apply', hq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with rfl | rfl <;> simp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Function.iterate_add_apply, hstep_l1]
  clear hj
  induction r with
  | zero => rfl
  | succ r ihr =>
    rw [Function.iterate_succ_apply, dyadicTentStep_zero, ihr]

/-- Every dyadic rational `x ∈ I_l` collapses to `0` after `l + 1` iterations of `tentMap 2`. -/
theorem tentMap_two_dyadic_collapse {l j : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid l) (hj : l + 1 ≤ j) :
    (tentMap 2)^[j] x = 0 := by
  rcases hx with ⟨k, hk, rfl⟩
  rw [tentMap_two_iterate_dyadicPoint hk, dyadicTentStep_iterate_eq_zero hk hj, dyadicPoint_zero]

/-- **Refutation of Section 3.2 line 380 preimage-parity and 2-to-1 claims (`main.tex:380`)**:
For every `l ≥ 1`:
1. Whenever `x = (2r)/2^l ∈ I_l` has preimages `r/2^l` and `(2^l - r)/2^l` in `I_l`, their
   numerators `r` and `2^l - r` always have the **same** parity (`Even r ↔ Even (2^l - r)`),
   never one even and one odd.
2. Concrete witnesses at `l = 3`:
   - `f₂⁻¹(4/8) ∩ I₃ = {2/8, 6/8}` (both numerators even),
   - `f₂⁻¹(2/8) ∩ I₃ = {1/8, 7/8}` (both numerators odd),
   - `f₂⁻¹(1/8) ∩ I₃ = ∅` (zero preimages in `I₃`),
   - `f₂⁻¹(8/8) ∩ I₃ = {4/8}` (only one preimage in `I₃`). -/
theorem refute_line380_preimage_opposite_parity :
    (∀ l ≥ 1, ∀ r ≤ 2 ^ (l - 1),
      tentMap 2 (dyadicPoint l r) = dyadicPoint l (2 * r) ∧
      tentMap 2 (dyadicPoint l (2 ^ l - r)) = dyadicPoint l (2 * r) ∧
      (Even r ↔ Even (2 ^ l - r))) ∧
    {x ∈ dyadicGrid 3 | tentMap 2 x = dyadicPoint 3 4} =
      {dyadicPoint 3 2, dyadicPoint 3 6} ∧
    {x ∈ dyadicGrid 3 | tentMap 2 x = dyadicPoint 3 2} =
      {dyadicPoint 3 1, dyadicPoint 3 7} ∧
    {x ∈ dyadicGrid 3 | tentMap 2 x = dyadicPoint 3 1} = ∅ ∧
    {x ∈ dyadicGrid 3 | tentMap 2 x = dyadicPoint 3 8} = {dyadicPoint 3 4} := by
  have hgen : ∀ l ≥ 1, ∀ r ≤ 2 ^ (l - 1),
      tentMap 2 (dyadicPoint l r) = dyadicPoint l (2 * r) ∧
      tentMap 2 (dyadicPoint l (2 ^ l - r)) = dyadicPoint l (2 * r) ∧
      (Even r ↔ Even (2 ^ l - r)) := by
    intro l hl r hr
    have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ, mul_comm]
    have hr_le : r ≤ 2 ^ l := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [tentMap_two_dyadicPoint hr_le, dyadicTentStep_of_le (by omega)]
    · rw [tentMap_two_dyadicPoint (Nat.sub_le _ _), dyadicTentStep_of_ge (by omega),
        Nat.sub_sub_self hr_le]
    · constructor
      · rintro ⟨a, ha⟩
        exact ⟨2 ^ (l - 1) - a, by omega⟩
      · rintro ⟨a, ha⟩
        exact ⟨2 ^ (l - 1) - a, by omega⟩
  have hgrid3 : ∀ m, {x ∈ dyadicGrid 3 | tentMap 2 x = dyadicPoint 3 m} =
      {x | ∃ k ≤ 8, dyadicTentStep 3 k = m ∧ x = dyadicPoint 3 k} := by
    intro m
    ext x
    simp only [mem_ofPred_eq, mem_dyadicGrid_iff]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hfx⟩
      have hk8 : k ≤ 8 := by simpa using hk
      rw [tentMap_two_dyadicPoint hk] at hfx
      exact ⟨k, hk8, dyadicPoint_injective 3 hfx, rfl⟩
    · rintro ⟨k, hk8, hstep, rfl⟩
      have hk : k ≤ 2 ^ 3 := by simpa using hk8
      refine ⟨⟨k, hk, rfl⟩, ?_⟩
      rw [tentMap_two_dyadicPoint hk, hstep]
  refine ⟨hgen, ?_, ?_, ?_, ?_⟩
  · rw [hgrid3 4]
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, hstep, rfl⟩
      have h : k = 2 ∨ k = 6 := by rw [← two_mul_min_eq_dyadicTentStep] at hstep; omega
      rcases h with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨6, by decide, by decide, rfl⟩
  · rw [hgrid3 2]
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, hstep, rfl⟩
      have h : k = 1 ∨ k = 7 := by rw [← two_mul_min_eq_dyadicTentStep] at hstep; omega
      rcases h with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, by decide, rfl⟩
      · exact ⟨7, by decide, by decide, rfl⟩
  · rw [hgrid3 1]
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k hk hstep
    rw [← two_mul_min_eq_dyadicTentStep] at hstep
    omega
  · rw [hgrid3 8]
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, hstep, rfl⟩
      have h : k = 4 := by rw [← two_mul_min_eq_dyadicTentStep] at hstep; omega
      subst h
      rfl
    · rintro rfl
      exact ⟨4, by decide, by decide, rfl⟩

/-! ### Executable discretized tent-map PRG and polynomial-time attack (`main.tex:305, 340-368`) -/

/-- One clock cycle of the integer tent-map generator with modulus `M = 2^n`: advance
`m ↦ 2 · min(m, M - m)` and append the threshold bit `decide (M < 2 * m')`. -/
private def tentClock (M : ℕ) (p : List Bool × ℕ) : List Bool × ℕ :=
  let m' := 2 * min p.2 (M - p.2)
  (p.1 ++ [decide (M < 2 * m')], m')

/-- Output list of `steps` iterations of the discretized `μ = 2` tent-map stream cipher from
dyadic numerator `k` at precision `n`. -/
def tentWordOutput (n steps k : ℕ) : List Bool :=
  ((tentClock (2 ^ n))^[steps] ([], k)).1

/-- The discretized `μ = 2` tent-map PRG family on bit strings: on a seed `seed ∈ {0, 1}^n`
representing the dyadic rational `binaryValue seed / 2^n ∈ I_n`, output the first `ℓ n` bits
`G^1(x), …, G^{ℓ n}(x)` (`main.tex:340-348`). -/
def tentWordGenerator (ℓ : ℕ → ℕ) (seed : List Bool) : List Bool :=
  tentWordOutput seed.length (ℓ seed.length) (BitString.binaryValue seed)

private theorem tentClock_iterate (n steps : ℕ) (acc : List Bool) (k : ℕ) :
    (tentClock (2 ^ n))^[steps] (acc, k) =
      (acc ++ List.ofFn fun i : Fin steps =>
          decide (2 ^ n < 2 * (dyadicTentStep n)^[i.1 + 1] k),
        (dyadicTentStep n)^[steps] k) := by
  induction steps generalizing acc k with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    simp only [tentClock, ih, Prod.mk.injEq]
    constructor
    · rw [List.append_assoc]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        cases i with
        | zero =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [zero_add, Function.iterate_one, two_mul_min_eq_dyadicTentStep]
        | succ j =>
          simp only [List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [Function.iterate_succ_apply, two_mul_min_eq_dyadicTentStep]
    · rw [Function.iterate_succ_apply]
      rfl

/-- `tentWordGenerator ℓ seed` has exact length `ℓ seed.length`. -/
@[simp]
theorem length_tentWordGenerator (ℓ : ℕ → ℕ) (seed : List Bool) :
    (tentWordGenerator ℓ seed).length = ℓ seed.length := by
  simp [tentWordGenerator, tentWordOutput, tentClock_iterate]

/-- Exact 1:1 agreement between `tentWordGenerator` and the real tent-map stream cipher
`tentStreamBit 2`: bit `i` of `tentWordGenerator ℓ seed` equals
`G^{i + 1}(binaryValue seed / 2^|seed|)`. -/
theorem getElem_tentWordGenerator (ℓ : ℕ → ℕ) (seed : List Bool) {i : ℕ}
    (hi : i < ℓ seed.length) :
    (tentWordGenerator ℓ seed)[i]'(by simpa using hi) =
      tentStreamBit 2 (i + 1) (dyadicPoint seed.length (BitString.binaryValue seed)) := by
  have hk : BitString.binaryValue seed ≤ 2 ^ seed.length :=
    (BitString.binaryValue_lt_two_pow seed).le
  have hrew : tentWordGenerator ℓ seed =
      List.ofFn fun j : Fin (ℓ seed.length) =>
        decide (2 ^ seed.length < 2 * (dyadicTentStep seed.length)^[j.1 + 1]
          (BitString.binaryValue seed)) := by
    simp [tentWordGenerator, tentWordOutput, tentClock_iterate]
  have hbit :
      (tentWordGenerator ℓ seed)[i]'(by simpa using hi) =
        decide (2 ^ seed.length < 2 * (dyadicTentStep seed.length)^[i + 1]
          (BitString.binaryValue seed)) := by
    simp [hrew]
  rw [hbit, tentStreamBit_eq_tentEncoder, tentMap_two_iterate_dyadicPoint hk]
  by_cases hlt : 2 ^ seed.length < 2 * (dyadicTentStep seed.length)^[i + 1]
      (BitString.binaryValue seed)
  · rw [decide_eq_true hlt]
    exact ((tentEncoder_eq_true_iff _).mpr (half_lt_dyadicPoint_iff.mpr hlt)).symm
  · rw [decide_eq_false hlt]
    exact ((tentEncoder_eq_false_iff _).mpr
      (dyadicPoint_le_half_iff.mpr (Nat.le_of_not_lt hlt))).symm

/-- Every output bit of `tentWordGenerator ℓ seed` at index `i ≥ seed.length` is `false`. -/
theorem getD_tentWordGenerator_eq_false (ℓ : ℕ → ℕ) (seed : List Bool) {i : ℕ}
    (hi : seed.length ≤ i) :
    (tentWordGenerator ℓ seed).getD i false = false := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < ℓ seed.length
  · have hlt' : i < (tentWordGenerator ℓ seed).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hlt', Option.getD_some, getElem_tentWordGenerator ℓ seed hlt,
      tentStreamBit_eq_tentEncoder,
      tentMap_two_dyadic_collapse
        (dyadicPoint_mem_dyadicGrid (BitString.binaryValue_lt_two_pow seed).le)
        (by omega)]
    exact (tentEncoder_eq_false_iff 0).mpr (by norm_num)
  · have hge : (tentWordGenerator ℓ seed).length ≤ i := by
      simpa using Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge, Option.getD_none]

private theorem computableInPolyTime_tentClock :
    ComputableInPolyTime (fun p : ℕ × (List Bool × ℕ) => tentClock p.1 p.2)
      (encPair encNat (encPair encBits encNat)) (encPair encBits encNat) := by
  have hp := ComputableInPolyTime.id' (encIn := encPair encNat (encPair encBits encNat))
  have hM : ComputableInPolyTime (fun p : ℕ × (List Bool × ℕ) => p.1)
      (encPair encNat (encPair encBits encNat)) encNat := hp.fst'
  have hacc : ComputableInPolyTime (fun p : ℕ × (List Bool × ℕ) => p.2.1)
      (encPair encNat (encPair encBits encNat)) encBits := hp.snd'.fst'
  have hm : ComputableInPolyTime (fun p : ℕ × (List Bool × ℕ) => p.2.2)
      (encPair encNat (encPair encBits encNat)) encNat := hp.snd'.snd'
  have hmin : ComputableInPolyTime (fun p : ℕ × (List Bool × ℕ) => min p.2.2 (p.1 - p.2.2))
      (encPair encNat (encPair encBits encNat)) encNat :=
    ComputableInPolyTime.binary_min' hm (ComputableInPolyTime.binary_sub' hM hm)
  have hm' : ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => 2 * min p.2.2 (p.1 - p.2.2))
      (encPair encNat (encPair encBits encNat)) encNat :=
    ComputableInPolyTime.binary_mul' (.const 2) hmin
  have hbit : ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) => decide (p.1 < 2 * (2 * min p.2.2 (p.1 - p.2.2))))
      (encPair encNat (encPair encBits encNat)) encBool :=
    ComputableInPolyTime.binary_lt' hM (ComputableInPolyTime.binary_mul' (.const 2) hm')
  have hnextAcc : ComputableInPolyTime
      (fun p : ℕ × (List Bool × ℕ) =>
        p.2.1 ++ [decide (p.1 < 2 * (2 * min p.2.2 (p.1 - p.2.2)))])
      (encPair encNat (encPair encBits encNat)) encBits :=
    ComputableInPolyTime.bitsAppend hacc (ComputableInPolyTime.bitsCons hbit (.const []))
  exact hnextAcc.prod hm'

/-- `tentWordGenerator ℓ` is computable in deterministic polynomial time whenever `ℓ` is
computable in polynomial time (`main.tex:274`). -/
@[program_certificate]
theorem computableInPolyTime_tentWordGenerator {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime (tentWordGenerator ℓ) encBits encBits := by
  have hpar : ComputableInPolyTime (fun seed : List Bool => 2 ^ seed.length) encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp ComputableInPolyTime.length_bits
  have hcnt : ComputableInPolyTime (fun seed : List Bool => ℓ seed.length) encBits encUnary :=
    hℓ.comp ComputableInPolyTime.length_bits
  have hinit : ComputableInPolyTime
      (fun seed : List Bool => (([] : List Bool), BitString.binaryValue seed))
      encBits (encPair encBits encNat) :=
    (ComputableInPolyTime.const []).prod ComputableInPolyTime.bitsBinaryValue
  have hgrowth_poly : PolyBounded (fun seed : List Bool => (encBits seed).length)
      (fun seed : List Bool => seed.length + 3) :=
    PolyBounded.of_forall_le 3 1 fun seed => by
      simp only [encBits_apply, pow_one]
      omega
  have hloop := ComputableInPolyTime.iterateWith_of_bounded_growth
    (α := List Bool) (β := List Bool × ℕ) (π := ℕ)
    (encIn := encBits) (encPar := encNat) (encState := encPair encBits encNat)
    (par := fun seed => 2 ^ seed.length) (count := fun seed => ℓ seed.length)
    (init := fun seed => ([], BitString.binaryValue seed)) (step := tentClock)
    hpar hcnt hinit computableInPolyTime_tentClock
    (growth := fun seed => seed.length + 3) hgrowth_poly fun seed state => by
      have hm_le : 2 * min state.2 (2 ^ seed.length - state.2) ≤ 2 ^ seed.length := by
        have h1 : 2 ^ seed.length ≥ 1 := Nat.one_le_two_pow
        omega
      have hbits_le : (2 * min state.2 (2 ^ seed.length - state.2)).bits.length ≤
          seed.length + 1 := by
        rw [Nat.size_eq_bits_len, Nat.size_le]
        calc 2 * min state.2 (2 ^ seed.length - state.2) ≤ 2 ^ seed.length := hm_le
          _ < 2 ^ (seed.length + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      simp only [tentClock, encPair_apply, encBits_apply, encNat_apply, List.length_append,
        length_frame, List.length_cons, List.length_nil, zero_add]
      omega
  exact hloop.fst'

/-- Backward interval-shrinking / Gray-code step on modulus `M = 2^n`:
given `y_{j+1}` and threshold bit `b`, recover `y_j = M - y_{j+1}/2` if `b` else `y_{j+1}/2`. -/
private def tentBackStep (M y : ℕ) (b : Bool) : ℕ :=
  if b then M - (y >>> 1) else y >>> 1

/-- Explicit polynomial-time key-recovery algorithm implementing the Section 3.2 interval-shrinking
attack (`main.tex:356-368`): given security parameter `n` and observed output bits `word`,
recover an `n`-bit seed `s'` in `{0, 1}^n` producing the exact same infinite tent-map stream. -/
def tentWordInvert (n : ℕ) (word : List Bool) : List Bool :=
  let y₀ := (word.take n).reverse.foldl (tentBackStep (2 ^ n)) 0
  (BitString.lowBits n (y₀ >>> 1)).reverse

/-- `tentWordInvert n word` always outputs an `n`-bit word. -/
@[simp]
theorem length_tentWordInvert (n : ℕ) (word : List Bool) :
    (tentWordInvert n word).length = n := by
  simp [tentWordInvert]

/-- Exact backward-fold invariant for `tentBackStep`: folding `(List.ofFn bits).reverse` from `0`
recovers the exact state `(dyadicTentStep n)^[j + 1] k` when `j = 0`, i.e. `dyadicTentStep n k`. -/
private theorem foldl_tentBackStep_eq {n k : ℕ} (hk : k ≤ 2 ^ n) :
    ∀ t, t ≤ n →
      (List.ofFn fun i : Fin t =>
          decide (2 ^ n < 2 * (dyadicTentStep n)^[n - t + i.1 + 1] k)).reverse.foldl
        (tentBackStep (2 ^ n)) 0 =
        (dyadicTentStep n)^[n - t + 1] k := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [List.ofFn_zero, List.reverse_nil, List.foldl_nil, Nat.sub_zero]
    exact (dyadicTentStep_iterate_eq_zero hk le_rfl).symm
  | succ t ih =>
    intro ht
    have hsplit :
        (List.ofFn fun i : Fin (t + 1) =>
            decide (2 ^ n < 2 * (dyadicTentStep n)^[n - (t + 1) + i.1 + 1] k)) =
          decide (2 ^ n < 2 * (dyadicTentStep n)^[n - (t + 1) + 1] k) ::
            List.ofFn fun i : Fin t =>
              decide (2 ^ n < 2 * (dyadicTentStep n)^[n - t + i.1 + 1] k) := by
      rw [List.ofFn_succ]
      congr 2
      funext i
      have hidx : n - (t + 1) + (i.1 + 1) = n - t + i.1 := by omega
      simp only [Fin.val_succ, hidx]
    rw [hsplit, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_succ_le ht)]
    set y : ℕ := (dyadicTentStep n)^[n - (t + 1) + 1] k
    have hstep_y : (dyadicTentStep n)^[n - t + 1] k = dyadicTentStep n y := by
      have hidx : n - t + 1 = (n - (t + 1) + 1) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
    have hy_le : y ≤ 2 ^ n := by
      have hall : ∀ s, (dyadicTentStep n)^[s] k ≤ 2 ^ n := by
        intro s
        induction s with
        | zero => exact hk
        | succ s ihs => rw [Function.iterate_succ_apply']; exact dyadicTentStep_le ihs
      exact hall (n - (t + 1) + 1)
    rw [hstep_y, tentBackStep, Nat.shiftRight_one]
    by_cases hgt : 2 ^ n < 2 * y
    · simp only [decide_eq_true hgt, ↓reduceIte, dyadicTentStep_of_ge hgt.le]
      omega
    · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte,
        dyadicTentStep_of_le (Nat.le_of_not_lt hgt)]
      omega

/-- On any generated output of length `ℓ n ≥ n`, `tentWordInvert` recovers the exact symmetric
seed numerator `min (binaryValue seed) (2^n - binaryValue seed)`. -/
theorem binaryValue_tentWordInvert {ℓ : ℕ → ℕ} (seed : List Bool)
    (hℓ : seed.length ≤ ℓ seed.length) :
    BitString.binaryValue (tentWordInvert seed.length (tentWordGenerator ℓ seed)) =
      min (BitString.binaryValue seed) (2 ^ seed.length - BitString.binaryValue seed) := by
  have hk_lt : BitString.binaryValue seed < 2 ^ seed.length :=
    BitString.binaryValue_lt_two_pow seed
  have htake : (tentWordGenerator ℓ seed).take seed.length =
      List.ofFn fun i : Fin seed.length =>
        decide (2 ^ seed.length < 2 *
          (dyadicTentStep seed.length)^[seed.length - seed.length + i.1 + 1]
            (BitString.binaryValue seed)) := by
    apply List.ext_getElem
    · simp [hℓ]
    · intro i hi₁ hi₂
      have hrew : tentWordGenerator ℓ seed =
          List.ofFn fun j : Fin (ℓ seed.length) =>
            decide (2 ^ seed.length < 2 * (dyadicTentStep seed.length)^[j.1 + 1]
              (BitString.binaryValue seed)) := by
        simp [tentWordGenerator, tentWordOutput, tentClock_iterate]
      simp only [hrew, List.getElem_take, List.getElem_ofFn, Nat.sub_self, zero_add]
  have hfold := foldl_tentBackStep_eq hk_lt.le seed.length le_rfl
  have hy0 : ((tentWordGenerator ℓ seed).take seed.length).reverse.foldl
      (tentBackStep (2 ^ seed.length)) 0 =
      dyadicTentStep seed.length (BitString.binaryValue seed) := by
    rw [htake, hfold, Nat.sub_self, zero_add, Function.iterate_one]
  have hval : (dyadicTentStep seed.length (BitString.binaryValue seed)) >>> 1 =
      min (BitString.binaryValue seed) (2 ^ seed.length - BitString.binaryValue seed) := by
    rw [Nat.shiftRight_one, dyadicTentStep_div_two]
  have hmin_lt :
      min (BitString.binaryValue seed) (2 ^ seed.length - BitString.binaryValue seed) <
        2 ^ seed.length := lt_of_le_of_lt (Nat.min_le_left _ _) hk_lt
  rw [tentWordInvert, hy0, hval, ← ofBits_reverse, List.reverse_reverse, ofBits_lowBits hmin_lt]

/-- Exact preimage correctness of `tentWordInvert`: for every `seed` with `|seed| ≤ ℓ |seed|`,
re-running `tentWordGenerator ℓ` on `tentWordInvert seed.length (tentWordGenerator ℓ seed)`
reproduces `tentWordGenerator ℓ seed` identically (`main.tex:305, 367`). -/
theorem tentWordGenerator_tentWordInvert {ℓ : ℕ → ℕ} (seed : List Bool)
    (hℓ : seed.length ≤ ℓ seed.length) :
    tentWordGenerator ℓ (tentWordInvert seed.length (tentWordGenerator ℓ seed)) =
      tentWordGenerator ℓ seed := by
  have hs'_len : (tentWordInvert seed.length (tentWordGenerator ℓ seed)).length = seed.length :=
    length_tentWordInvert seed.length _
  have hs'_val :
      BitString.binaryValue (tentWordInvert seed.length (tentWordGenerator ℓ seed)) =
        min (BitString.binaryValue seed) (2 ^ seed.length - BitString.binaryValue seed) :=
    binaryValue_tentWordInvert seed hℓ
  have hstep_eq :
      dyadicTentStep seed.length
        (BitString.binaryValue (tentWordInvert seed.length (tentWordGenerator ℓ seed))) =
        dyadicTentStep seed.length (BitString.binaryValue seed) := by
    rw [hs'_val, ← two_mul_min_eq_dyadicTentStep, ← two_mul_min_eq_dyadicTentStep]
    omega
  have hrew : ∀ w : List Bool, w.length = seed.length →
      tentWordGenerator ℓ w =
        List.ofFn fun j : Fin (ℓ seed.length) =>
          decide (2 ^ seed.length < 2 * (dyadicTentStep seed.length)^[j.1 + 1]
            (BitString.binaryValue w)) := by
    intro w hw
    simp [tentWordGenerator, tentWordOutput, tentClock_iterate, hw]
  rw [hrew _ hs'_len]
  refine (List.ext_getElem ?_ ?_).trans (hrew seed rfl).symm
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    rw [decide_eq_decide]
    simp only [Function.iterate_succ_apply, hstep_eq]

private theorem computableInPolyTime_tentBackStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => tentBackStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encBool) encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encPair (encPair encNat encNat) encBool)
  have hM := hp.fst'.fst'
  have hy := hp.fst'.snd'
  have hb := hp.snd'
  have hhalf : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.2 >>> 1)
      (encPair (encPair encNat encNat) encBool) encNat :=
    ComputableInPolyTime.binary_shiftRight' hy (.const 1)
  have hsub : ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool => p.1.1 - (p.1.2 >>> 1))
      (encPair (encPair encNat encNat) encBool) encNat :=
    ComputableInPolyTime.binary_sub' hM hhalf
  exact ComputableInPolyTime.ite' hb hsub hhalf

/-- `tentWordInvert` runs in uniform deterministic polynomial time. -/
@[program_certificate]
theorem computableInPolyTime_tentWordInvert :
    ComputableInPolyTime (fun p : ℕ × List Bool => tentWordInvert p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encBits)
  have hpar : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ p.1)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.binary_two_pow.comp hp.fst'
  have hlist : ComputableInPolyTime (fun p : ℕ × List Bool => (p.2.take p.1).reverse)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsReverseWithInput
      (ComputableInPolyTime.bitsTakeWithInput hp.snd' hp.fst')
  have hgrowth_poly : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length)
      (fun p : ℕ × List Bool => p.1 + 2) :=
    PolyBounded.of_forall_le 2 1 fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one]
      omega
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.take p.1).reverse.foldl (tentBackStep (2 ^ p.1)) 0)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encPair encUnary encBits) (encP := encNat) (encA := encBool)
      (encL := encBits) (encB := encNat)
      (par := fun p => 2 ^ p.1) (list := fun p => (p.2.take p.1).reverse)
      (init := fun _ => 0) (step := tentBackStep)
      hpar hlist (.const 0) computableInPolyTime_tentBackStep
      (growth := fun p => p.1 + 2) hgrowth_poly fun p state b _ => by
        cases b <;> simp only [tentBackStep, Bool.false_eq_true, ↓reduceIte, encNat_apply]
        · have hle : (state >>> 1).bits.length ≤ state.bits.length := by
            rw [Nat.bits_shiftRight, List.length_drop]
            exact Nat.sub_le _ _
          omega
        · have hsub_le : (2 ^ p.1 - (state >>> 1)).bits.length ≤ p.1 + 1 := by
            rw [Nat.size_eq_bits_len, Nat.size_le]
            calc 2 ^ p.1 - (state >>> 1) ≤ 2 ^ p.1 := Nat.sub_le _ _
              _ < 2 ^ (p.1 + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
          omega
  have hhalf : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((p.2.take p.1).reverse.foldl (tentBackStep (2 ^ p.1)) 0) >>> 1)
      (encPair encUnary encBits) encNat :=
    ComputableInPolyTime.binary_shiftRight' hfold (.const 1)
  exact ComputableInPolyTime.bitsReverseWithInput
    (ComputableInPolyTime.bitsLow hp.fst' hhalf)

/-- **The discretized tent-map generator is not a one-way function (`main.tex:305, 367`)**:
for any output-length schedule `ℓ` with `n ≤ ℓ n`, `tentWordInvert` efficiently finds an exact
preimage for every seed, refuting `Cslib.Crypto.OneWay (tentWordGenerator ℓ)`. -/
theorem not_oneWay_tentWordGenerator {ℓ : ℕ → ℕ} (hℓ : ∀ n, n ≤ ℓ n) :
    ¬ Cslib.Crypto.OneWay (tentWordGenerator ℓ) :=
  Cslib.Crypto.not_oneWay_of_inverse (tentWordGenerator ℓ) tentWordInvert
    (by
      have h := computableInPolyTime_tentWordInvert
      ppt)
    (fun seed => tentWordGenerator_tentWordInvert seed (hℓ seed.length))

/-! ### Formal PRG breaks (`¬ Cslib.Crypto.PseudorandomGenerator`) -/

/-- Uniform PPT distinguisher against `tentWordGenerator`: outputs `true` iff bit `n` (the
`(n + 1)`-st bit) is `false`. -/
@[expose]
def tentDistinguisher : Distinguisher := fun n word =>
  pure (!(word.getD n false))

/-- `tentDistinguisher` is a uniform strict PPT distinguisher. -/
@[program_certificate]
theorem isPPT_tentDistinguisher : IsPPT encBool tentDistinguisher := by
  unfold tentDistinguisher
  ppt

/-- On words of length `ℓ n > n`, `tentDistinguisher` coincides with `PRG.predictionTest` for
predicting bit `n` to be `false`. -/
private theorem eval_tentDistinguisher_ofFn {ℓ : ℕ → ℕ} {n : ℕ} (hℓ : n < ℓ n)
    (bits : BitString (ℓ n)) :
    ProbComp.eval (tentDistinguisher n (List.ofFn bits)) =
      PRG.predictionTest ⟨n, hℓ⟩ (fun _ => PMF.pure false) bits := by
  simp [tentDistinguisher, PRG.predictionTest, List.getD_eq_getElem?_getD, hℓ, PMF.pure_map]

/-- Exact distinguishing advantage `1 / 2` of `tentDistinguisher` against `tentWordGenerator ℓ`
whenever `n < ℓ n`. -/
theorem advantage_tentDistinguisher {ℓ : ℕ → ℕ} {n : ℕ} (hℓ : n < ℓ n) :
    (PRG.wordFamily (tentWordGenerator ℓ) ℓ n).advantage
      (fun bits => ProbComp.eval (tentDistinguisher n (List.ofFn bits))) = 1 / 2 := by
  have htest : (fun bits : BitString (ℓ n) =>
      ProbComp.eval (tentDistinguisher n (List.ofFn bits))) =
      fun bits => PMF.pure (!(bits ⟨n, hℓ⟩)) := by
    funext bits
    simp [tentDistinguisher, List.getD_eq_getElem?_getD, hℓ]
  rw [htest, PRG.Generator.advantage_pure_eq]
  have hreal :
      ((Finset.univ.filter fun z : BitString n =>
          (!((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z ⟨n, hℓ⟩)) = true).card : ℝ) /
        2 ^ n = 1 := by
    have hall : ∀ z : BitString n,
        (!((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z ⟨n, hℓ⟩)) = true := by
      intro z
      have hlen : (List.ofFn z).length = n := List.length_ofFn
      have hget : (tentWordGenerator ℓ (List.ofFn z)).getD n false = false :=
        getD_tentWordGenerator_eq_false ℓ (List.ofFn z) hlen.le
      have hidx : n < (tentWordGenerator ℓ (List.ofFn z)).length := by
        rw [length_tentWordGenerator, hlen]
        exact hℓ
      simp only [PRG.wordFamily, PRG.Generator.coe_mk, BitString.ofList, Bool.not_eq_true']
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hget
    rw [Finset.filter_true_of_mem (fun z _ => hall z), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast
    exact div_self (by positivity)
  have hideal :
      ((Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = true).card : ℝ) /
        2 ^ (ℓ n) = 1 / 2 := by
    have hcard :
        2 * (Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = true).card =
          2 ^ (ℓ n) := by
      let flip : BitString (ℓ n) ≃ BitString (ℓ n) :=
        { toFun := fun y i => if i = ⟨n, hℓ⟩ then !(y i) else y i
          invFun := fun y i => if i = ⟨n, hℓ⟩ then !(y i) else y i
          left_inv := fun y => by funext i; dsimp; split_ifs <;> simp
          right_inv := fun y => by funext i; dsimp; split_ifs <;> simp }
      have hbij :
          (Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = true).card =
            (Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = false).card := by
        refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simp [flip, hy]
        · intro y₁ _ y₂ _ h
          exact flip.injective h
        · intro y hy
          refine ⟨flip y, ?_, flip.left_inv y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simp [flip, hy]
      have htot :
          (Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = true).card +
            (Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = false).card =
              (Finset.univ : Finset (BitString (ℓ n))).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext y; cases h : y ⟨n, hℓ⟩ <;> simp
        · rw [Finset.disjoint_filter]
          intro y _ h1 h2
          rw [h1] at h2
          exact Bool.noConfusion h2
      rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      omega
    have hcast :
        2 * ((Finset.univ.filter fun y : BitString (ℓ n) => (!(y ⟨n, hℓ⟩)) = true).card : ℝ) =
          (2 : ℝ) ^ (ℓ n) := by exact_mod_cast hcard
    have hpos : ((2 : ℝ) ^ (ℓ n)) ≠ 0 := by positivity
    field_simp [hpos]
    linarith
  rw [hreal, hideal]
  norm_num

/-- **No discretized tent-map generator is a pseudorandom generator (`main.tex:305, 340-368`)**:
for EVERY expansion schedule `ℓ : ℕ → ℕ`, `¬ Cslib.Crypto.PseudorandomGenerator
(tentWordGenerator ℓ) ℓ`. -/
theorem not_pseudorandomGenerator_tentWordGenerator (ℓ : ℕ → ℕ) :
    ¬ Cslib.Crypto.PseudorandomGenerator (tentWordGenerator ℓ) ℓ := by
  intro h
  have htest : IsPPTBitStringTest (length := ℓ)
      (fun n bits => ProbComp.eval (tentDistinguisher n (List.ofFn bits))) :=
    ⟨tentDistinguisher, isPPT_tentDistinguisher, fun _ _ => rfl⟩
  have ht := h.secure _ htest 0
  have hadv (n : ℕ) :
      (PRG.wordFamily (tentWordGenerator ℓ) ℓ n).advantage
        (fun bits => ProbComp.eval (tentDistinguisher n (List.ofFn bits))) = 1 / 2 :=
    advantage_tentDistinguisher (h.stretch n)
  simp only [hadv, pow_zero, one_mul] at ht
  exact absurd (tendsto_nhds_unique tendsto_const_nhds ht) (by norm_num)

/-- For any polynomial-time stretching schedule `ℓ`, the output of `tentWordGenerator ℓ` is not
computationally indistinguishable from uniform. -/
theorem not_computationallyIndistinguishable_tentWordGenerator {ℓ : ℕ → ℕ}
    (hℓ_poly : ComputableInPolyTime ℓ encUnary encUnary) (hℓ_stretch : ∀ n, n < ℓ n) :
    ¬ ComputationallyIndistinguishable (generatorEnsemble (tentWordGenerator ℓ))
      (fun n => BitString.uniformList (ℓ n)) := fun h =>
  not_pseudorandomGenerator_tentWordGenerator ℓ
    (.of_indistinguishable (computableInPolyTime_tentWordGenerator hℓ_poly)
      (length_tentWordGenerator ℓ) hℓ_stretch h)

/-- Full interval-attack re-run distinguisher (`main.tex:305, 356-368`): recover a candidate seed
via `tentWordInvert n word`, re-run `tentWordGenerator ℓ`, and accept iff it matches `word`. -/
@[expose]
def tentAttackDistinguisher (ℓ : ℕ → ℕ) : Distinguisher := fun n word =>
  pure (decide (tentWordGenerator ℓ (tentWordInvert n word) = word))

/-- `tentAttackDistinguisher ℓ` is uniform strict PPT whenever `ℓ` is computable in polynomial
time. -/
@[program_certificate]
theorem isPPT_tentAttackDistinguisher {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPT encBool (tentAttackDistinguisher ℓ) := by
  have hgen := computableInPolyTime_tentWordGenerator hℓ
  have hinv := computableInPolyTime_tentWordInvert
  unfold tentAttackDistinguisher
  ppt

/-- Quantitative advantage lower bound for `tentAttackDistinguisher ℓ`: for every `n < ℓ n`, it
accepts every generated output with probability `1` and achieves distinguishing advantage at least
`1 - 2^n / 2^(ℓ n) ≥ 1 / 2`. -/
theorem advantage_tentAttackDistinguisher_ge {ℓ : ℕ → ℕ} {n : ℕ} (hℓ : n < ℓ n) :
    (1 : ℝ) - (2 : ℝ) ^ n / (2 : ℝ) ^ (ℓ n) ≤
      (PRG.wordFamily (tentWordGenerator ℓ) ℓ n).advantage
        (fun bits => ProbComp.eval (tentAttackDistinguisher ℓ n (List.ofFn bits))) := by
  have htest : (fun bits : BitString (ℓ n) =>
      ProbComp.eval (tentAttackDistinguisher ℓ n (List.ofFn bits))) =
      fun bits =>
        PMF.pure (decide (tentWordGenerator ℓ (tentWordInvert n (List.ofFn bits)) =
          List.ofFn bits)) := by
    funext bits
    simp [tentAttackDistinguisher]
  rw [htest, PRG.Generator.advantage_pure_eq]
  have hreal :
      ((Finset.univ.filter fun z : BitString n =>
          decide (tentWordGenerator ℓ
            (tentWordInvert n (List.ofFn ((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z))) =
              List.ofFn ((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z)) = true).card : ℝ) /
        2 ^ n = 1 := by
    have hall : ∀ z : BitString n,
        decide (tentWordGenerator ℓ
          (tentWordInvert n (List.ofFn ((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z))) =
            List.ofFn ((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z)) = true := by
      intro z
      have hlen : (List.ofFn z).length = n := List.length_ofFn
      have hof :
          List.ofFn ((PRG.wordFamily (tentWordGenerator ℓ) ℓ n) z) =
            tentWordGenerator ℓ (List.ofFn z) := by
        simp only [PRG.wordFamily, PRG.Generator.coe_mk]
        exact BitString.ofFn_ofList (by rw [length_tentWordGenerator, hlen])
      rw [hof, decide_eq_true_eq]
      simpa [hlen] using tentWordGenerator_tentWordInvert (List.ofFn z) (by rw [hlen]; exact hℓ.le)
    rw [Finset.filter_true_of_mem (fun z _ => hall z), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    push_cast
    exact div_self (by positivity)
  have hideal_le :
      ((Finset.univ.filter fun y : BitString (ℓ n) =>
          decide (tentWordGenerator ℓ (tentWordInvert n (List.ofFn y)) =
            List.ofFn y) = true).card : ℝ) ≤ (2 : ℝ) ^ n := by
    let F := Finset.univ.filter fun y : BitString (ℓ n) =>
      decide (tentWordGenerator ℓ (tentWordInvert n (List.ofFn y)) = List.ofFn y) = true
    have hinj : Set.InjOn (fun y : BitString (ℓ n) =>
        BitString.ofList n (tentWordInvert n (List.ofFn y))) F := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 : tentWordGenerator ℓ (tentWordInvert n (List.ofFn y₁)) = List.ofFn y₁ := by
        simpa [F] using hy₁
      have h2 : tentWordGenerator ℓ (tentWordInvert n (List.ofFn y₂)) = List.ofFn y₂ := by
        simpa [F] using hy₂
      have hinv_eq : tentWordInvert n (List.ofFn y₁) = tentWordInvert n (List.ofFn y₂) := by
        have := congrArg List.ofFn heq
        rwa [BitString.ofFn_ofList (length_tentWordInvert n _),
          BitString.ofFn_ofList (length_tentWordInvert n _)] at this
      have hlist : List.ofFn y₁ = List.ofFn y₂ := by
        rw [← h1, hinv_eq, h2]
      exact List.ofFn_injective hlist
    have hcard : F.card ≤ 2 ^ n := by
      calc F.card = (F.image fun y => BitString.ofList n (tentWordInvert n (List.ofFn y))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp [BitString]
    exact_mod_cast hcard
  rw [hreal]
  have hdiv :
      ((Finset.univ.filter fun y : BitString (ℓ n) =>
          decide (tentWordGenerator ℓ (tentWordInvert n (List.ofFn y)) =
            List.ofFn y) = true).card : ℝ) / (2 : ℝ) ^ (ℓ n) ≤
        (2 : ℝ) ^ n / (2 : ℝ) ^ (ℓ n) :=
    div_le_div_of_nonneg_right hideal_le (by positivity)
  exact le_trans (by linarith) (le_abs_self _)

end Papers.arxiv_2405_03038
