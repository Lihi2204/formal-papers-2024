module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejata Kishor Bhattacharya,
   "Aaronson-Ambainis Conjecture Is True For Random Restrictions", arXiv:2402.13952,
   https://arxiv.org/abs/2402.13952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13952.Defs
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Valued Block Sensitivity of Low-Degree Bounded Functions

Proves Theorem 4.5 (`thm:block_sensitivity`, `main.tex:237-240`, citing Beals–Buhrman–Cleve–
Mosca–de Wolf 1998) unconditionally under standard Lean axioms: any degree-`d` polynomial
`f : {-1, 1}^n → [0, 1]` has real-valued block sensitivity `bs(f) ≤ 4 d² ≤ 6 d²`.

The proof adapts the Minsky–Papert symmetrization and Markov brothers' inequality argument from
`CslibFrontier.Computability.QueryComplexity.NisanSzegedy` to real-valued `[0, 1]`-bounded
functions by splitting any pairwise disjoint block family into blocks where `f` increases and
blocks where `f` decreases, bounding each half by `2 d²`.

## Main results

* `Papers.arxiv_2402_13952.sum_abs_sub_flipOn_le_four_mul_sq`: explicit sum bound `≤ 4 d²`
  over any pairwise disjoint block family.
* `Papers.arxiv_2402_13952.blockSensitivity_le_four_mul_sq`: `blockSensitivity f ≤ 4 d²`.
* `Papers.arxiv_2402_13952.blockSensitivity_le_six_mul_sq`: Theorem 4.5 (`bs(f) ≤ 6 d²`).
* `Papers.arxiv_2402_13952.sum_abs_fourierCoeff_singleton_le_two_mul_sq`: level-1 Fourier `ℓ¹`
  norm bound `∑ i, |f̂({i})| ≤ 2 d²`.
-/

public section

namespace Papers.arxiv_2402_13952

open Finset Cslib Cslib.BitString Polynomial
open scoped BigOperators

section BlockSensitivity

variable {ι : Type*} [DecidableEq ι]

/-- Flip in `x` the blocks `B j` for those indices `j` where `y j = true`. -/
private def flipBlocks {m : ℕ} (B : Fin m → Finset ι) (x : ι → Bool) (y : BitString m) :
    ι → Bool :=
  flipOn (({j | y j = true} : Finset (Fin m)).biUnion B) x

/-- With pairwise disjoint blocks, each output bit of `flipBlocks B x y` has degree at most `1`
as a function of `y`. -/
private theorem bitVal_flipBlocks_mem_lowDegree {m : ℕ} {B : Fin m → Finset ι}
    (hB : Pairwise fun j j' ↦ Disjoint (B j) (B j')) (x : ι → Bool) (i : ι) :
    (fun y ↦ bitVal ℝ (flipBlocks B x y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  by_cases hi : ∃ j, i ∈ B j
  · obtain ⟨j, hj⟩ := hi
    have hmem (y : BitString m) :
        i ∈ ({j | y j = true} : Finset (Fin m)).biUnion B ↔ y j = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j', hj', hij'⟩ ↦ hB.eq (Finset.not_disjoint_iff.2 ⟨i, hij', hj⟩) ▸ hj',
        fun h ↦ ⟨j, h, hj⟩⟩
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun y ↦ bitVal ℝ (x i ^^ y j) := by
      funext y
      unfold flipBlocks
      by_cases hy : y j = true
      · rw [flipOn_apply_of_mem ((hmem y).2 hy), hy, Bool.xor_true]
      · rw [flipOn_apply_of_notMem (mt (hmem y).1 hy), Bool.eq_false_iff.2 hy, Bool.xor_false]
    rw [h]
    cases x i
    · simpa using bitVal_mem_lowDegree (R := ℝ) j
    · have := one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j)
      convert this using 1
      funext y
      simp [bitVal_not]
  · push Not at hi
    have h : (fun y ↦ bitVal ℝ (flipBlocks B x y i)) = fun _ ↦ bitVal ℝ (x i) := by
      funext y
      rw [flipBlocks, flipOn_apply_of_notMem (by simp [hi])]
    rw [h]
    exact const_mem_lowDegree 1 _

/-- One-sided block sensitivity bound: for any pairwise disjoint family of blocks
`B : Fin m → Finset ι`, a degree-`≤ d` function `f : (ι → Bool) → [0, 1]` satisfies
`∑ j, (f (flipOn (B j) x) - f x) ≤ 2 d²`. -/
theorem sum_sub_flipOn_le_two_mul_sq {d m : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) (hIcc : ∀ z, f z ∈ Set.Icc 0 1) (x : ι → Bool)
    {B : Fin m → Finset ι} (hB : Pairwise fun j j' ↦ Disjoint (B j) (B j')) :
    ∑ j : Fin m, (f (flipOn (B j) x) - f x) ≤ 2 * (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set g : BitString m → ℝ := fun y ↦ f (flipBlocks B x y)
  have hg : g ∈ lowDegree ℝ (Fin m) d :=
    comp_mem_lowDegree (bitVal_flipBlocks_mem_lowDegree hB x) hf
  have hgI (y : BitString m) : g y ∈ Set.Icc (0 : ℝ) 1 := hIcc (flipBlocks B x y)
  obtain ⟨q, hqdeg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage hg
  have hlayer {k : ℕ} (hk : k ≤ m) :
      ({y : BitString m | weight y = k} : Finset (BitString m)).Nonempty :=
    weightLayer_nonempty hk
  have hqI (k : ℕ) (hk : k ≤ m) : q.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hq k (by rw [Fintype.card_fin]; exact hk), layerAverage]
    exact ⟨le_expect (hlayer hk) fun y _ ↦ (hgI y).1,
      expect_le (hlayer hk) fun y _ ↦ (hgI y).2⟩
  have hq0 : q.eval 0 = f x := by
    have h0 := hq 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h0
    rw [h0, layerAverage]
    have hw0 : ({y : BitString m | weight y = 0} : Finset (BitString m)) = {fun _ ↦ false} := by
      ext y
      rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, hw⟩ ↦ funext fun j ↦ ?_, fun h ↦ ⟨mem_univ _, by subst h; simp [weight]⟩⟩
      have hmt : ∀ i ∈ (univ : Finset (Fin m)), y i ≠ true :=
        filter_eq_empty_iff.1 (card_eq_zero.1 hw)
      exact Bool.eq_false_iff.2 (hmt j (mem_univ j))
    rw [hw0, expect_singleton]
    simp [g, flipBlocks]
  have hq1 : q.eval 1 = (∑ j : Fin m, f (flipOn (B j) x)) / (m : ℝ) := by
    have h1 := hq 1 (by rw [Fintype.card_fin]; exact hm)
    rw [Nat.cast_one] at h1
    rw [h1, layerAverage, expect_eq_sum_div_card]
    set e : Fin m → BitString m := fun j k ↦ decide (k = j)
    have hset : ({y : BitString m | weight y = 1} : Finset (BitString m)) = univ.image e := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image, weight, card_eq_one]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, funext fun k ↦ ?_⟩
        have hk : y k = true ↔ k = j := by
          have := Finset.ext_iff.1 hj k
          simpa using this
        cases hyk : y k
        · have hne : k ≠ j := fun h ↦ by
            subst h
            have htrue := hk.2 rfl
            simp [hyk] at htrue
          simp [e, hne]
        · simp [e, hk.1 hyk]
      · rintro ⟨j, rfl⟩
        refine ⟨j, Finset.ext fun k ↦ ?_⟩
        simp [e]
    have hinj : Function.Injective e := fun j₁ j₂ h ↦ by
      have h1 := congrFun h j₁
      dsimp only [e] at h1
      rw [decide_eq_true rfl] at h1
      exact of_decide_eq_true h1.symm
    rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
      sum_image (fun j₁ _ j₂ _ h ↦ hinj h)]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have hfilt : ({k : Fin m | e j k = true} : Finset (Fin m)) = {j} := by
      ext k; simp [e]
    simp [g, flipBlocks, hfilt]
  set c : ℝ := q.eval 1 - q.eval 0
  have hsum : ∑ j : Fin m, (f (flipOn (B j) x) - f x) = c * (m : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [c, hq1, hq0]
    field_simp
  rw [hsum]
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg m)).trans (by positivity)
  obtain ⟨ξ, hξ, hξq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ q.eval t)
    (fun t ↦ (Polynomial.derivative q).eval t) zero_lt_one q.continuous.continuousOn
    fun t _ ↦ q.hasDerivAt t
  rw [sub_zero, div_one] at hξq
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmarkov := mul_le_sq_mul_of_le_abs_eval_derivative hqdeg hm hqI
    (ξ := ξ) (c := c) ⟨hξ.1.le, hξ.2.le.trans hm1⟩ hc.le
    (by rw [hξq]; exact le_abs_self c)
  have hc1 : c ≤ 1 := by
    have h0 := hqI 0 (Nat.zero_le m)
    have h1 := hqI 1 hm
    simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
    linarith [h0.1, h1.2]
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Sum of `|f x - f (flipOn B x)|` over a pairwise disjoint family `F` of blocks is at most
`4 d²` for any degree-`≤ d` function `f : (ι → Bool) → [0, 1]`. -/
theorem sum_abs_sub_flipOn_le_four_mul_sq {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) (hIcc : ∀ z, f z ∈ Set.Icc 0 1) (x : ι → Bool)
    {F : Finset (Finset ι)} (hF : (F : Set (Finset ι)).PairwiseDisjoint id) :
    ∑ B ∈ F, |f x - f (flipOn B x)| ≤ 4 * (d : ℝ) ^ 2 := by
  classical
  have hpos_bound (F' : Finset (Finset ι)) (hF' : (F' : Set (Finset ι)).PairwiseDisjoint id)
      (g : (ι → Bool) → ℝ) (hg : g ∈ lowDegree ℝ ι d) (hgI : ∀ z, g z ∈ Set.Icc 0 1) :
      ∑ B ∈ F', (g (flipOn B x) - g x) ≤ 2 * (d : ℝ) ^ 2 := by
    set B : Fin #F' → Finset ι := fun j ↦ (F'.equivFin.symm j : Finset ι)
    have hBinj : Function.Injective B := fun j j' h ↦
      F'.equivFin.symm.injective (Subtype.ext h)
    have hBdisj : Pairwise fun j j' ↦ Disjoint (B j) (B j') := fun j j' hne ↦
      hF' (F'.equivFin.symm j).2 (F'.equivFin.symm j').2 (hBinj.ne hne)
    have hsum : ∑ B ∈ F', (g (flipOn B x) - g x) = ∑ j : Fin #F', (g (flipOn (B j) x) - g x) := by
      rw [← sum_coe_sort F' (fun b ↦ g (flipOn b x) - g x)]
      exact Fintype.sum_equiv F'.equivFin _ _ (fun b ↦ by simp [B])
    rw [hsum]
    exact sum_sub_flipOn_le_two_mul_sq hg hgI x hBdisj
  set Fp : Finset (Finset ι) := F.filter fun B ↦ f x ≤ f (flipOn B x)
  set Fn : Finset (Finset ι) := F.filter fun B ↦ ¬ f x ≤ f (flipOn B x)
  have hFp : (Fp : Set (Finset ι)).PairwiseDisjoint id :=
    hF.subset (by exact_mod_cast filter_subset _ _)
  have hFn : (Fn : Set (Finset ι)).PairwiseDisjoint id :=
    hF.subset (by exact_mod_cast filter_subset _ _)
  have h1 : ∑ B ∈ Fp, |f x - f (flipOn B x)| ≤ 2 * (d : ℝ) ^ 2 := by
    calc ∑ B ∈ Fp, |f x - f (flipOn B x)|
        = ∑ B ∈ Fp, (f (flipOn B x) - f x) := by
          refine sum_congr rfl fun B hB ↦ ?_
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mem_filter.1 hB).2)]
      _ ≤ 2 * (d : ℝ) ^ 2 := hpos_bound Fp hFp f hf hIcc
  have h1f : (1 - f) ∈ lowDegree ℝ ι d := one_sub_mem_lowDegree hf
  have h1fI (z : ι → Bool) : (1 - f) z ∈ Set.Icc (0 : ℝ) 1 := by
    have hz := hIcc z
    exact ⟨by simp [Pi.sub_apply]; linarith [hz.2], by simp [Pi.sub_apply]; linarith [hz.1]⟩
  have h2 : ∑ B ∈ Fn, |f x - f (flipOn B x)| ≤ 2 * (d : ℝ) ^ 2 := by
    calc ∑ B ∈ Fn, |f x - f (flipOn B x)|
        = ∑ B ∈ Fn, ((1 - f) (flipOn B x) - (1 - f) x) := by
          refine sum_congr rfl fun B hB ↦ ?_
          have hlt : f (flipOn B x) < f x := not_le.1 (mem_filter.1 hB).2
          rw [abs_of_pos (sub_pos.2 hlt)]
          simp only [Pi.sub_apply, Pi.one_apply]
          ring
      _ ≤ 2 * (d : ℝ) ^ 2 := hpos_bound Fn hFn (1 - f) h1f h1fI
  rw [← sum_filter_add_sum_filter_not F (fun B ↦ f x ≤ f (flipOn B x))]
  linarith

/-- Any degree-`≤ d` function `f : (ι → Bool) → [0, 1]` satisfies `blockSensitivity f ≤ 4 d²`. -/
theorem blockSensitivity_le_four_mul_sq [Finite ι] {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) (hIcc : ∀ z, f z ∈ Set.Icc 0 1) :
    blockSensitivity f ≤ 4 * (d : ℝ) ^ 2 :=
  blockSensitivity_le_iff.2 fun x ↦ blockSensitivityAt_le_iff.2 fun _ hF ↦
    sum_abs_sub_flipOn_le_four_mul_sq hf hIcc x hF

/-- **Theorem 4.5** (`thm:block_sensitivity`, `main.tex:237-240`, Beals et al. 1998):
if `f : {-1, 1}^n → [0, 1]` has degree at most `d`, then `bs(f) ≤ 6 d²`. -/
theorem blockSensitivity_le_six_mul_sq [Finite ι] {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) (hIcc : ∀ z, f z ∈ Set.Icc 0 1) :
    blockSensitivity f ≤ 6 * (d : ℝ) ^ 2 :=
  (blockSensitivity_le_four_mul_sq hf hIcc).trans (by nlinarith [sq_nonneg (d : ℝ)])

/-- **Level-1 Fourier `ℓ¹` bound for bounded low-degree functions**:
if `f : (ι → Bool) → [0, 1]` has degree at most `d`, then `∑ i, |f̂({i})| ≤ 2 d²`. -/
theorem sum_abs_fourierCoeff_singleton_le_two_mul_sq [Fintype ι] {d : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι d) (hIcc : ∀ z, f z ∈ Set.Icc 0 1) :
    ∑ i : ι, |fourierCoeff f {i}| ≤ 2 * (d : ℝ) ^ 2 := by
  have hderiv (i : ι) : fourierCoeff f {i} = 𝔼 x, Cslib.BitString.derivative i f x := by
    have h := fourierCoeff_derivative i f ∅
    simp only [notMem_empty, ↓reduceIte, insert_empty_eq] at h
    rw [← h, fourierCoeff_empty]
  have habs_deriv (i : ι) (x : ι → Bool) :
      |Cslib.BitString.derivative i f x| = |f x - f (flipOn {i} x)| / 2 := by
    rw [Cslib.BitString.derivative, flipOn_singleton, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    congr 1
    cases hx : x i
    · rw [show Function.update x i false = x from Function.update_eq_self_iff.2 hx.symm,
        Bool.not_false]
    · rw [show Function.update x i true = x from Function.update_eq_self_iff.2 hx.symm,
        Bool.not_true, abs_sub_comm]
  have hpt (x : ι → Bool) : ∑ i : ι, |f x - f (flipOn {i} x)| ≤ 4 * (d : ℝ) ^ 2 := by
    set F : Finset (Finset ι) := univ.image fun i : ι ↦ ({i} : Finset ι)
    have hF : (F : Set (Finset ι)).PairwiseDisjoint id := by
      intro A hA B hB hAB
      simp only [F, mem_coe, mem_image, mem_univ, true_and] at hA hB
      obtain ⟨i, rfl⟩ := hA
      obtain ⟨j, rfl⟩ := hB
      have hij : i ≠ j := fun h ↦ hAB (by rw [h])
      exact Finset.disjoint_singleton.2 hij
    have hsum : ∑ i : ι, |f x - f (flipOn {i} x)| = ∑ B ∈ F, |f x - f (flipOn B x)| := by
      rw [sum_image (fun i _ j _ h ↦ singleton_injective h)]
    rw [hsum]
    exact sum_abs_sub_flipOn_le_four_mul_sq hf hIcc x hF
  have habs_exp (g : (ι → Bool) → ℝ) : |𝔼 x, g x| ≤ 𝔼 x, |g x| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div]
    have hcard : |(Fintype.card (ι → Bool) : ℝ)| = (Fintype.card (ι → Bool) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hcard]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  calc ∑ i : ι, |fourierCoeff f {i}|
      = ∑ i : ι, |𝔼 x, Cslib.BitString.derivative i f x| := by
        refine sum_congr rfl fun i _ ↦ by rw [hderiv i]
    _ ≤ ∑ i : ι, 𝔼 x, |Cslib.BitString.derivative i f x| :=
        sum_le_sum fun i _ ↦ habs_exp _
    _ = 𝔼 x, ∑ i : ι, |Cslib.BitString.derivative i f x| := (expect_sum_comm _ _ _).symm
    _ = 𝔼 x, (∑ i : ι, |f x - f (flipOn {i} x)|) / 2 := by
        refine expect_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_div]
        exact sum_congr rfl fun i _ ↦ habs_deriv i x
    _ ≤ 𝔼 _ : ι → Bool, (4 * (d : ℝ) ^ 2) / 2 :=
        expect_le_expect fun x _ ↦ div_le_div_of_nonneg_right (hpt x) zero_le_two
    _ = 2 * (d : ℝ) ^ 2 := by
        rw [expect_const univ_nonempty]
        ring

end BlockSensitivity

end Papers.arxiv_2402_13952
