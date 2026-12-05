module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.Definitions
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.BoundedPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Computability.Primrec.List

/-!
# Preliminaries for arXiv:2409.12744

Basic properties of light next-bit counts, universal machine prefix-invariance, monotonicity of
`randProb` / `condRKAt` / `condPKAt`, bounded-prefix and PPT simulation bridges for
`condRandRunFor`, Fact `f:K_small_than_rK` (`K(x | y) ≤ rK^t(x | y) + O(1)`), Lemma
`l:incompressible`, and `prop: large conditional` together with its sharp boundary witness.

## Main results

* `Papers.arxiv_2409_12744.lightCountRange_mono_delta`,
  `Papers.arxiv_2409_12744.lightCountRange_mono_interval`: monotonicity of `num^{j, j'}_{D, δ}`.
* `Papers.arxiv_2409_12744.prob_hasLightNextBit_le`,
  `Papers.arxiv_2409_12744.prob_hasLightNextBit_le_two_mul`,
  `Papers.arxiv_2409_12744.counterexample_prop_large_conditional`: `prop: large conditional`
  (`sec_codingthm.tex:36`) and its `δ = 1/2` boundary witness.
* `Papers.arxiv_2409_12744.randProb_mono_time`, `condRKAt_anti_time`, `condPKAt_anti_time`,
  `condPKAt_le_condRKAt`: monotonicity in `t` and exact `pK^t_λ ≤ rK^t_λ`.
* `Papers.arxiv_2409_12744.exists_condRandRunFor_of_boundedPrefix`,
  `Papers.arxiv_2409_12744.exists_condRandRunFor_of_ppt`: constant-overhead polynomial-time
  simulation of bounded-prefix deterministic and arbitrary PPT algorithms by `condRandRunFor`.
* `Papers.arxiv_2409_12744.exists_condKPlain_le_condRK_add`,
  `Papers.arxiv_2409_12744.exists_kPlain_le_rk_add`: Fact `f:K_small_than_rK`
  (`sec_preliminaries.tex:36`).
* `Papers.arxiv_2409_12744.incompressible_condKPlain`: Lemma `l:incompressible`
  (`sec_preliminaries.tex:29`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped BigOperators ENNReal NNReal

private theorem tsum_finset_sum_ennreal {ι α : Type*}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih]
    rw [← tsum_add]

/-! ### Monotonicity of light next-bit counts (`sec_codingthm.tex:26`) -/

/-- Monotonicity of `num^{j, j'}_{D, δ}(x)` in the threshold `δ` (`sec_codingthm.tex:29`). -/
theorem lightCountRange_mono_delta (D : PMF (List Bool)) {δ δ' : ℝ} (hδ : δ ≤ δ')
    (x : List Bool) (j j' : ℕ) :
    lightCountRange D δ x j j' ≤ lightCountRange D δ' x j j' := by
  classical
  rw [lightCountRange_eq, lightCountRange_eq]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.imp fun _ h => h.trans hδ⟩

/-- Monotonicity of `num^{j, j'}_{D, δ}(x)` in the index interval (`sec_codingthm.tex:30`). -/
theorem lightCountRange_mono_interval (D : PMF (List Bool)) (δ : ℝ) (x : List Bool)
    {j j' k k' : ℕ} (hjk : k ≤ j) (hjk' : j' ≤ k') :
    lightCountRange D δ x j j' ≤ lightCountRange D δ x k k' := by
  classical
  rw [lightCountRange_eq, lightCountRange_eq]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
  exact ⟨⟨hjk.trans hi.1.1, lt_of_lt_of_le hi.1.2 (min_le_min_right x.length hjk')⟩, hi.2⟩

/-! ### Probability of having a light next-bit (`prop: large conditional`,
  `sec_codingthm.tex:36`) -/

private theorem prefixProb_eq_sum_prefix (D : PMF (List Bool)) (n : ℕ)
    (hlen : ∀ z ∈ D.support, z.length = n) (i : ℕ) (hi : i ≤ n) :
    ∑ u : BitString i, prefixProb D (List.ofFn u) = 1 := by
  classical
  have hdisj : ∀ z ∈ D.support, ∃! u : BitString i, z.take i = List.ofFn u := by
    intro z hz
    have hlenz : (z.take i).length = i := by simp [hlen z hz, hi]
    refine ⟨BitString.ofList i (z.take i), ?_, fun u hu => ?_⟩
    · exact (BitString.ofFn_ofList hlenz).symm
    · apply List.ofFn_injective
      rw [BitString.ofFn_ofList hlenz, hu]
  have hsum : ∑ u : BitString i,
      (D.map fun z => decide (z.take (List.ofFn u).length = List.ofFn u)) true = 1 := by
    simp only [List.length_ofFn, PMF.map_apply]
    rw [tsum_finset_sum_ennreal]
    have hpt : ∀ z, ∑ u : BitString i,
        (if true = decide (z.take i = List.ofFn u) then D z else 0) = D z := by
      intro z
      by_cases hz : z ∈ D.support
      · obtain ⟨u₀, hu₀, huniq⟩ := hdisj z hz
        rw [Finset.sum_eq_single u₀]
        · simp [hu₀]
        · intro u _ hne
          have hneq : z.take i ≠ List.ofFn u := fun h => hne (huniq u h)
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ u₀) h
      · have hz0 : D z = 0 := (PMF.apply_eq_zero_iff D z).mpr hz
        simp [hz0]
    refine (tsum_congr fun z => ?_).trans D.tsum_coe
    convert hpt z
  have htoReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun u _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at htoReal
  exact htoReal

private theorem prob_lightAtIndex_le (D : PMF (List Bool)) (n : ℕ)
    (hlen : ∀ z ∈ D.support, z.length = n) (i : ℕ) (hi : i < n)
    {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ < 1 / 2) :
    (D.toOuterMeasure {z | ∃ hz : i < z.length,
      IsLightNextBit D δ (z.take i) (z[i]'hz)}).toReal ≤ δ := by
  classical
  have heq_enn : D.toOuterMeasure {z | ∃ hz : i < z.length,
        IsLightNextBit D δ (z.take i) (z[i]'hz)} =
      ∑ u : BitString i, ∑ b : Bool,
        if IsLightNextBit D δ (List.ofFn u) b then
          (D.map fun z => decide (z.take (i + 1) = List.ofFn u ++ [b])) true
        else 0 := by
    rw [PMF.toOuterMeasure_apply]
    have hpull : ∀ u : BitString i,
        ∑ b : Bool, (if IsLightNextBit D δ (List.ofFn u) b then
          (D.map fun z => decide (z.take (i + 1) = List.ofFn u ++ [b])) true
        else 0) =
        ∑' z, ∑ b : Bool,
          if IsLightNextBit D δ (List.ofFn u) b ∧ z.take (i + 1) = List.ofFn u ++ [b] then
            D z
          else 0 := by
      intro u
      have hite : ∀ b : Bool,
          (if IsLightNextBit D δ (List.ofFn u) b then
            (D.map fun z => decide (z.take (i + 1) = List.ofFn u ++ [b])) true
          else 0) =
          ∑' z, if IsLightNextBit D δ (List.ofFn u) b ∧
              z.take (i + 1) = List.ofFn u ++ [b] then D z else 0 := by
        intro b
        by_cases h1 : IsLightNextBit D δ (List.ofFn u) b
        · simp only [h1, ↓reduceIte, true_and, PMF.map_apply]
          refine tsum_congr fun z => by simp [eq_comm]
        · simp [h1]
      simp_rw [hite]
      exact tsum_finset_sum_ennreal Finset.univ _
    simp_rw [hpull]
    rw [tsum_finset_sum_ennreal]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ D.support
    · have hil : i < z.length := by rw [hlen z hz]; exact hi
      have htake_len : (z.take i).length = i := by simp [hlen z hz, hi.le]
      let u₀ : BitString i := BitString.ofList i (z.take i)
      have hu₀ : List.ofFn u₀ = z.take i := BitString.ofFn_ofList htake_len
      have hstep : z.take (i + 1) = List.ofFn u₀ ++ [z[i]'hil] := by
        rw [hu₀, List.take_succ_eq_append_getElem hil]
      rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single (z[i]'hil)]
        · by_cases hlight : IsLightNextBit D δ (z.take i) (z[i]'hil)
          · have hmem : z ∈ {z | ∃ hz : i < z.length,
                IsLightNextBit D δ (z.take i) (z[i]'hz)} := ⟨hil, hlight⟩
            rw [Set.indicator_of_mem hmem, eq_comm, ite_eq_left_iff]
            intro h
            exact absurd ⟨hu₀.symm ▸ hlight, hstep⟩ h
          · have hnot : z ∉ {z | ∃ hz : i < z.length,
                IsLightNextBit D δ (z.take i) (z[i]'hz)} := by
              rintro ⟨_, h⟩; exact hlight h
            rw [Set.indicator_of_notMem hnot, eq_comm, ite_eq_right_iff]
            intro h
            exact absurd (hu₀ ▸ h.1) hlight
        · intro b _ hne
          have hneq : z.take (i + 1) ≠ List.ofFn u₀ ++ [b] := by
            rw [hstep]
            intro heq
            exact hne (List.singleton_injective (List.append_cancel_left heq)).symm
          simp [hneq]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        have hneq : z.take (i + 1) ≠ List.ofFn u ++ [b] := by
          intro heq
          apply hne
          apply List.ofFn_injective
          rw [hu₀]
          have h1 := congrArg (List.take i) heq
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ i)] at h1
          simpa [List.take_left' (List.length_ofFn (f := u))] using h1.symm
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ u₀) h
    · have hz0 : D z = 0 := (PMF.apply_eq_zero_iff D z).mpr hz
      simp [Set.indicator_apply, hz0]
  have hle_sum : (D.toOuterMeasure {z | ∃ hz : i < z.length,
        IsLightNextBit D δ (z.take i) (z[i]'hz)}).toReal =
      ∑ u : BitString i, ∑ b : Bool,
        if IsLightNextBit D δ (List.ofFn u) b then
          prefixProb D (List.ofFn u ++ [b])
        else 0 := by
    have hfin_b : ∀ (u : BitString i) (b : Bool),
        (if IsLightNextBit D δ (List.ofFn u) b then
          (D.map fun z => decide (z.take (i + 1) = List.ofFn u ++ [b])) true
        else 0) ≠ ⊤ := fun u b => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp
    rw [heq_enn, ENNReal.toReal_sum (fun u _ => ENNReal.sum_ne_top.mpr fun b _ => hfin_b u b)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.toReal_sum (fun b _ => hfin_b u b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp [prefixProb_eq]
    · simp
  rw [hle_sum]
  calc ∑ u : BitString i, ∑ b : Bool,
        (if IsLightNextBit D δ (List.ofFn u) b then
          prefixProb D (List.ofFn u ++ [b]) else 0)
      ≤ ∑ u : BitString i, prefixProb D (List.ofFn u) * δ := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hpos : 0 < prefixProb D (List.ofFn u)
        · have hadd : prefixCondProb D [false] (List.ofFn u) +
              prefixCondProb D [true] (List.ofFn u) = 1 :=
            prefixCondProb_add_bits D (List.ofFn u) hpos
              (fun z hz => by rw [hlen z hz, List.length_ofFn]; exact hi)
          have hmul : ∀ b : Bool, prefixProb D (List.ofFn u ++ [b]) =
              prefixProb D (List.ofFn u) * prefixCondProb D [b] (List.ofFn u) := by
            intro b
            rw [prefixCondProb_eq]
            exact (mul_div_cancel₀ _ hpos.ne').symm
          rw [Fintype.sum_bool]
          by_cases hf : IsLightNextBit D δ (List.ofFn u) false
          · have ht : ¬ IsLightNextBit D δ (List.ofFn u) true := by
              rw [IsLightNextBit_iff] at hf ⊢
              linarith
            simp only [hf, ht, ↓reduceIte, zero_add, hmul false]
            exact mul_le_mul_of_nonneg_left hf hpos.le
          · by_cases ht : IsLightNextBit D δ (List.ofFn u) true
            · simp only [hf, ht, ↓reduceIte, add_zero, hmul true]
              exact mul_le_mul_of_nonneg_left ht hpos.le
            · simp only [hf, ht, ↓reduceIte, add_zero]
              exact mul_nonneg hpos.le hδ
        · have hzero : prefixProb D (List.ofFn u) = 0 :=
            le_antisymm (not_lt.mp hpos) (prefixProb_nonneg D _)
          have hzb : ∀ b : Bool, prefixProb D (List.ofFn u ++ [b]) = 0 := fun b =>
            le_antisymm ((prefixProb_append_le D (List.ofFn u) [b]).trans_eq hzero)
              (prefixProb_nonneg D _)
          simp [hzero, hzb]
    _ = (∑ u : BitString i, prefixProb D (List.ofFn u)) * δ := by rw [← Finset.sum_mul]
    _ = δ := by rw [prefixProb_eq_sum_prefix D n hlen i hi.le, one_mul]

/-- **Proposition (`prop: large conditional`, `sec_codingthm.tex:36`, sharp `δ < 1/2` form)**:
for every distribution `D` over `{0, 1}^n` and every `0 ≤ δ < 1/2`, the probability that a sample
`x ~ D` has a `δ`-light next-bit is at most `n * δ`. -/
theorem prob_hasLightNextBit_le (D : PMF (List Bool)) (n : ℕ)
    (hlen : ∀ z ∈ D.support, z.length = n) {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ < 1 / 2) :
    (D.toOuterMeasure {x | HasLightNextBit D δ x}).toReal ≤ (n : ℝ) * δ := by
  classical
  have hunion : D.toOuterMeasure {x | HasLightNextBit D δ x} ≤
      ∑ i : Fin n, D.toOuterMeasure {z | ∃ hz : i.1 < z.length,
        IsLightNextBit D δ (z.take i.1) (z[i.1]'hz)} := by
    simp only [PMF.toOuterMeasure_apply]
    rw [tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ D.support
    · by_cases hlight : HasLightNextBit D δ x
      · obtain ⟨i, hi, hli⟩ := hlight
        have hi' : i < n := hlen x hx ▸ hi
        have hmem_i : x ∈ {z : List Bool | ∃ hz : i < z.length,
            IsLightNextBit D δ (z.take i) (z[i]'hz)} := ⟨hi, hli⟩
        rw [Set.indicator_of_mem (show x ∈ {x | HasLightNextBit D δ x} from ⟨i, hi, hli⟩)]
        calc D x = Set.indicator {z | ∃ hz : i < z.length,
              IsLightNextBit D δ (z.take i) (z[i]'hz)} D x :=
            (Set.indicator_of_mem hmem_i D).symm
          _ ≤ ∑ j : Fin n, Set.indicator {z | ∃ hz : j.1 < z.length,
              IsLightNextBit D δ (z.take j.1) (z[j.1]'hz)} D x :=
            Finset.single_le_sum (f := fun j : Fin n =>
              Set.indicator {z | ∃ hz : j.1 < z.length,
                IsLightNextBit D δ (z.take j.1) (z[j.1]'hz)} D x)
              (fun _ _ => bot_le) (Finset.mem_univ ⟨i, hi'⟩)
      · rw [Set.indicator_of_notMem (show x ∉ {x | HasLightNextBit D δ x} from hlight)]
        exact bot_le
    · have hx0 : D x = 0 := (PMF.apply_eq_zero_iff D x).mpr hx
      simp only [Set.indicator, hx0, ite_self]
      exact bot_le
  have hfin : ∀ i : Fin n, D.toOuterMeasure {z | ∃ hz : i.1 < z.length,
      IsLightNextBit D δ (z.take i.1) (z[i.1]'hz)} ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [← (D.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
      exact D.toOuterMeasure.mono (Set.subset_univ _)
  calc (D.toOuterMeasure {x | HasLightNextBit D δ x}).toReal
      ≤ (∑ i : Fin n, D.toOuterMeasure {z | ∃ hz : i.1 < z.length,
          IsLightNextBit D δ (z.take i.1) (z[i.1]'hz)}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) hunion
    _ = ∑ i : Fin n, (D.toOuterMeasure {z | ∃ hz : i.1 < z.length,
          IsLightNextBit D δ (z.take i.1) (z[i.1]'hz)}).toReal :=
        ENNReal.toReal_sum (fun i _ => hfin i)
    _ ≤ ∑ _i : Fin n, δ :=
        Finset.sum_le_sum fun i _ => prob_lightAtIndex_le D n hlen i.1 i.2 hδ hhalf
    _ = (n : ℝ) * δ := by simp

/-- Unconditional factor-2 bound for all `δ ≥ 0` (including `δ ≥ 1/2`):
`Pr_{x ~ D}[HasLightNextBit D δ x] ≤ 2 * n * δ`. -/
theorem prob_hasLightNextBit_le_two_mul (D : PMF (List Bool)) (n : ℕ)
    (hlen : ∀ z ∈ D.support, z.length = n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (D.toOuterMeasure {x | HasLightNextBit D δ x}).toReal ≤ 2 * (n : ℝ) * δ := by
  by_cases hn : n = 0
  · subst hn
    have hzero : D.toOuterMeasure {x | HasLightNextBit D δ x} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : x ∈ D.support
      · have hnot : ¬ HasLightNextBit D δ x := by
          rintro ⟨i, hi, _⟩
          rw [hlen x hx] at hi
          omega
        exact Set.indicator_of_notMem hnot D
      · have hx0 : D x = 0 := (PMF.apply_eq_zero_iff D x).mpr hx
        simp [hx0]
    simp [hzero]
  · by_cases hhalf : δ < 1 / 2
    · calc (D.toOuterMeasure {x | HasLightNextBit D δ x}).toReal
          ≤ (n : ℝ) * δ := prob_hasLightNextBit_le D n hlen hδ hhalf
        _ ≤ 2 * (n : ℝ) * δ := by nlinarith
    · push Not at hhalf
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc (D.toOuterMeasure {x | HasLightNextBit D δ x}).toReal
          ≤ 1 := PMF.toOuterMeasure_toReal_le_one D _
        _ ≤ 2 * (n : ℝ) * δ := by nlinarith

/-- **Sharpness witness for `prop: large conditional` (`sec_codingthm.tex:36`)**:
at `n = 1`, `δ = 1/2`, and `D = Uniform({0, 1})`, both single-bit outcomes have conditional
probability `1/2 ≤ δ`, so `Pr_{x ~ D}[HasLightNextBit D (1/2) x] = 1 > 1 * (1/2)`. -/
theorem counterexample_prop_large_conditional :
    (1 : ℝ) * (1 / 2 : ℝ) <
      ((BitString.uniformList 1).toOuterMeasure
        {x | HasLightNextBit (BitString.uniformList 1) (1 / 2) x}).toReal := by
  have hpref : ∀ b : Bool, prefixCondProb (BitString.uniformList 1) [b] [] = 1 / 2 := by
    intro b
    rw [prefixCondProb_eq]
    rw [prefixProb_nil, div_one, List.nil_append]
    rw [prefixProb_eq]
    have heq : ((BitString.uniformList 1).map fun z =>
        decide (z.take ([b] : List Bool).length = [b])) true =
        (BitString.uniformList 1) [b] := by
      rw [PMF.map_apply, tsum_eq_single [b]]
      · simp
      · intro z hz
        by_cases hlen : z.length = 1
        · have htake : z.take 1 = z := by rw [← hlen, List.take_length]
          simp [htake, hz]
        · have hsupp : z ∉ (BitString.uniformList 1).support := fun h =>
            hlen (BitString.length_of_mem_support_uniformList h)
          have hz0 : BitString.uniformList 1 z = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
          simp [hz0]
    rw [heq]
    have hval := BitString.uniformList_map_apply id 1 [b]
    simp only [PMF.map_id, id_eq] at hval
    rw [hval]
    have hcard : (Finset.univ.filter fun r : Fin 1 → Bool => List.ofFn r = [b]).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => b, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        funext i
        fin_cases i
        have := congrArg List.head? h
        simpa using this
      · rintro rfl
        simp [List.ofFn_succ]
    rw [hcard]
    norm_num
  have hall : (BitString.uniformList 1).support ⊆
      {x | HasLightNextBit (BitString.uniformList 1) (1 / 2) x} := by
    intro x hx
    have hlen : x.length = 1 := BitString.length_of_mem_support_uniformList hx
    refine ⟨0, by omega, ?_⟩
    simp only [IsLightNextBit_iff, List.take_zero, hpref, le_refl]
  have hone : (BitString.uniformList 1).toOuterMeasure
      {x | HasLightNextBit (BitString.uniformList 1) (1 / 2) x} = 1 :=
    ((BitString.uniformList 1).toOuterMeasure_apply_eq_one_iff _).mpr hall
  rw [hone, ENNReal.toReal_one]
  norm_num

/-! ### Universal machine prefix-invariance and monotonicity of `randProb` / `rK^t` / `pK^t` -/

private theorem inputSymbol_append_of_le (x v : List ℕ) {p : ℕ} (hp : p ≤ x.length) :
    inputSymbol (x ++ v) p = inputSymbol x p := by
  unfold inputSymbol
  split_ifs with h0
  · rfl
  · have hlt : p - 1 < x.length := by omega
    rw [List.drop_append_of_le_length hlt.le, List.head?_append_of_ne_nil]
    simp [hlt]

private theorem moveInput_le_succ (p : ℕ) (a : Option ℕ) (m : SignType) :
    moveInput p a m ≤ p + 1 := by
  cases m <;> simp only [moveInput]
  · omega
  · omega
  · split_ifs <;> omega

private theorem stepOut_iterate_append_of_le (d : Desc) (x v : List ℕ) :
    ∀ k, k ≤ x.length →
      (stepOut d (x ++ v))^[k] (init d, []) = (stepOut d x)^[k] (init d, []) ∧
      ((stepOut d x)^[k] (init d, [])).1.inputPos ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [init]
  | succ k ih =>
    intro hk
    obtain ⟨heq, hpos⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    set c := (stepOut d x)^[k] (init d, [])
    have hsym : inputSymbol (x ++ v) c.1.inputPos = inputSymbol x c.1.inputPos :=
      inputSymbol_append_of_le x v (hpos.trans hk)
    have hstep : step d (x ++ v) c.1 = step d x c.1 := by
      rw [step_eq_stepWith, step_eq_stepWith, hsym]
    refine ⟨by simp only [stepOut, hstep], ?_⟩
    simp only [stepOut, step_eq_stepWith]
    cases hs : c.1.state with
    | none =>
      simp only [stepWith, hs]
      omega
    | some q =>
      simp only [stepWith, hs]
      cases hfind : d.table.find? (·.1 = ⟨q, inputSymbol x c.1.inputPos,
          c.1.workTapes.map Tape.read⟩) with
      | none =>
        simp only
        omega
      | some e =>
        simp only
        exact (moveInput_le_succ c.1.inputPos _ _).trans (by omega)

/-- A simulated multi-tape machine running for `s` steps cannot read past position `s` of its
input tape, so appending trailing symbols beyond length `s` leaves `simulate` unchanged. -/
theorem simulate_append_eq_of_le (d : Desc) (x v : List ℕ) {s : ℕ} (hs : s ≤ x.length) :
    simulate d (x ++ v) s = simulate d x s := by
  unfold simulate
  rw [(stepOut_iterate_append_of_le d x v s hs).1]

/-- Extending the random tape `r` of length at least `s` by trailing bits `u` does not change an
`s`-step run of `condRandRunFor`. -/
theorem condRandRunFor_append_coins_eq (p y r u : List Bool) {s : ℕ} (hr : s ≤ r.length) :
    condRandRunFor p y (r ++ u) s = condRandRunFor p y r s := by
  rw [condRandRunFor_eq, condRandRunFor_eq]
  unfold universalTMRunFor Desc.runFor
  have huf : unframe (frame (unframe p) ++
      encPair (encPair encBits encBits) encBits ((dropFrame p, y), r ++ u)) =
      unframe (frame (unframe p) ++
      encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)) := by
    simp
  have hdf : dropFrame (frame (unframe p) ++
      encPair (encPair encBits encBits) encBits ((dropFrame p, y), r ++ u)) =
      dropFrame (frame (unframe p) ++
      encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)) ++ u := by
    simp [encPair_apply, List.append_assoc]
  rw [huf, hdf, List.map_append]
  have hlen : s ≤ ((dropFrame (frame (unframe p) ++
      encPair (encPair encBits encBits) encBits ((dropFrame p, y), r))).map eBit).length := by
    simp [encPair_apply]
    omega
  rw [simulate_append_eq_of_le _ _ _ hlen]

/-- Randomized acceptance probability `randProb p y t x` is monotone in the step bound `t`. -/
theorem randProb_mono_time (p y x : List Bool) {s t : ℕ} (hst : s ≤ t) :
    randProb p y s x ≤ randProb p y t x := by
  rw [randProb_eq, randProb_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have hsplit : BitString.uniformList t =
      (BitString.uniformList s).bind fun r =>
        (BitString.uniformList (t - s)).map fun u => r ++ u := by
    have heq := BitString.uniformList_add s (t - s)
    rw [Nat.add_sub_of_le hst] at heq
    exact heq
  have hlhs : ((BitString.uniformList s).map fun r =>
      decide (condRandRunFor p y r s = some x)) =
      (BitString.uniformList s).bind fun r =>
        (BitString.uniformList (t - s)).map fun _u =>
          decide (condRandRunFor p y r s = some x) := by
    rw [PMF.map]
    congr 1
    funext r
    exact (PMF.map_const (BitString.uniformList (t - s)) _).symm
  rw [hlhs, hsplit, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.map_comp]
  refine tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (BitString.uniformList s).support
  · have hlen : r.length = s := BitString.length_of_mem_support_uniformList hr
    gcongr
    exact PMF.map_true_mono _ fun u _ hdec => by
      simp only [Function.comp_apply, decide_eq_true_eq] at hdec ⊢
      have happ : condRandRunFor p y (r ++ u) s = some x := by
        rw [condRandRunFor_append_coins_eq p y r u hlen.ge, hdec]
      exact condRandRunFor_mono p y (r ++ u) hst happ
  · have hr0 : BitString.uniformList s r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    simp [hr0]

/-- `condRKAt lam t x y` is antitone in the step bound `t`. -/
theorem condRKAt_anti_time (lam : ℝ) (x y : List Bool) {s t : ℕ} (hst : s ≤ t) :
    condRKAt lam t x y ≤ condRKAt lam s x y :=
  le_iInf₂ fun _p hp => condRKAt_le_length (hp.trans (randProb_mono_time _ _ _ hst))

/-- `condPKAt lam t x y` is antitone in the step bound `t`. -/
theorem condPKAt_anti_time (lam : ℝ) (x y : List Bool) {s t : ℕ} (hst : s ≤ t) :
    condPKAt lam t x y ≤ condPKAt lam s x y := by
  refine le_iInf₂ fun k hk => iInf₂_le k (hk.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_))
  have hsplit : BitString.uniformList t =
      (BitString.uniformList s).bind fun r =>
        (BitString.uniformList (t - s)).map fun u => r ++ u := by
    have heq := BitString.uniformList_add s (t - s)
    rw [Nat.add_sub_of_le hst] at heq
    exact heq
  have hlhs : ((BitString.uniformList s).map fun r =>
      decide ((condRandTM y r).etimeBoundedComplexity s x ≤ k)) =
      (BitString.uniformList s).bind fun r =>
        (BitString.uniformList (t - s)).map fun _u =>
          decide ((condRandTM y r).etimeBoundedComplexity s x ≤ k) := by
    rw [PMF.map]
    congr 1
    funext r
    exact (PMF.map_const (BitString.uniformList (t - s)) _).symm
  rw [hlhs, hsplit, PMF.map_bind]
  simp only [PMF.bind_apply, PMF.map_comp]
  refine tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (BitString.uniformList s).support
  · have hlen : r.length = s := BitString.length_of_mem_support_uniformList hr
    gcongr
    exact PMF.map_true_mono _ fun u _ hdec => by
      simp only [Function.comp_apply, decide_eq_true_eq,
        DescriptionMethod.etimeBoundedComplexity_le_natCast_iff, condRandTM_runFor] at hdec ⊢
      obtain ⟨p, hplen, hrun⟩ := hdec
      refine ⟨p, hplen, ?_⟩
      have happ : x ∈ condRandRunFor p y (r ++ u) s := by
        rw [condRandRunFor_append_coins_eq p y r u hlen.ge]
        exact hrun
      exact condRandRunFor_mono p y (r ++ u) hst happ
  · have hr0 : BitString.uniformList s r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    simp [hr0]

/-- Exact comparison $\mathsf{pK}^t_\lambda(x \mid y) \le \mathsf{rK}^t_\lambda(x \mid y)$
(`main.tex:108`). -/
theorem condPKAt_le_condRKAt (lam : ℝ) (t : ℕ) (x y : List Bool) :
    condPKAt lam t x y ≤ condRKAt lam t x y := by
  refine le_iInf₂ fun p hp => iInf₂_le p.length ?_
  refine hp.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  exact PMF.map_true_mono _ fun r _ hr => by
    simp only [decide_eq_true_eq, DescriptionMethod.etimeBoundedComplexity_le_natCast_iff,
      condRandTM_runFor] at hr ⊢
    exact ⟨p, le_rfl, hr⟩

/-! ### Bounded-prefix and PPT simulation bridges for `condRandRunFor` -/

private def condRandProgram (p y r : List Bool) : List Bool :=
  frame (unframe p) ++ encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)

private theorem computableInPolyTime_condRandProgram :
    ComputableInPolyTime
      (fun pyr : (List Bool × List Bool) × List Bool => condRandProgram pyr.1.1 pyr.1.2 pyr.2)
      (encPair (encPair encBits encBits) encBits) encBits := by
  have heq : (fun pyr : (List Bool × List Bool) × List Bool =>
        condRandProgram pyr.1.1 pyr.1.2 pyr.2) =
      fun pyr => frame (unframe pyr.1.1) ++
        (frame (frame (dropFrame pyr.1.1) ++ pyr.1.2) ++ pyr.2) := by
    funext ⟨⟨p, y⟩, r⟩
    simp [condRandProgram, encPair_apply]
  rw [heq]
  have hp : ComputableInPolyTime (fun pyr : (List Bool × List Bool) × List Bool => pyr.1.1)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.fst (encPair encBits encBits) encBits)
  have hy : ComputableInPolyTime (fun pyr : (List Bool × List Bool) × List Bool => pyr.1.2)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.fst (encPair encBits encBits) encBits)
  have hr : ComputableInPolyTime (fun pyr : (List Bool × List Bool) × List Bool => pyr.2)
      (encPair (encPair encBits encBits) encBits) encBits :=
    ComputableInPolyTime.snd (encPair encBits encBits) encBits
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.frame.comp (ComputableInPolyTime.unframe.comp hp))
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.frame.comp
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.frame.comp (ComputableInPolyTime.dropFrame.comp hp)) hy))
      hr)

/-- Evaluating `condRandRunFor` on `(((p, y), r), t)` is polynomial-time computable when `t` is
encoded in unary. -/
theorem computableInPolyTime_condRandRunFor :
    ComputableInPolyTime
      (fun pyrt : ((List Bool × List Bool) × List Bool) × ℕ =>
        condRandRunFor pyrt.1.1.1 pyrt.1.1.2 pyrt.1.2 pyrt.2)
      (encPair (encPair (encPair encBits encBits) encBits) encUnary) (encOption encBits) := by
  let eIn := encPair (encPair encBits encBits) encBits
  have h1 : ComputableInPolyTime
      (fun pyrt : ((List Bool × List Bool) × List Bool) × ℕ =>
        condRandProgram pyrt.1.1.1 pyrt.1.1.2 pyrt.1.2)
      (encPair eIn encUnary) encBits :=
    computableInPolyTime_condRandProgram.comp (ComputableInPolyTime.fst eIn encUnary)
  have h2 : ComputableInPolyTime
      (fun pyrt : ((List Bool × List Bool) × List Bool) × ℕ => pyrt.2)
      (encPair eIn encUnary) encUnary :=
    ComputableInPolyTime.snd eIn encUnary
  have hcomp := computableInPolyTime_universalTMRunFor.comp (h1.prod h2)
  convert hcomp using 1
  funext ⟨⟨⟨p, y⟩, r⟩, t⟩
  simp only [Function.comp_apply, condRandRunFor_eq, condRandProgram]

/-- **Bounded-prefix simulation bridge**: any polynomial-time function
`F : (List Bool × List Bool) × List Bool → List Bool` whose value on `((w, y), r)` depends only on
`r.take (cap (w, y) + 1)` (with `cap` unary polynomial-time) is computed by `condRandRunFor` with
a fixed header `hdr` in polynomial time in `|w| + |y|`, completely independent of `|r|`. -/
theorem exists_condRandRunFor_of_boundedPrefix
    {F : (List Bool × List Bool) × List Bool → List Bool}
    {cap : List Bool × List Bool → ℕ}
    (hcap : ComputableInPolyTime cap (encPair encBits encBits) encUnary)
    (hF : ComputableInPolyTime F (encPair (encPair encBits encBits) encBits) encBits)
    (hagree : ∀ wy (r : List Bool), F (wy, r) = F (wy, r.take (cap wy + 1))) :
    ∃ (pF : Polynomial ℕ) (hdr : List Bool),
      (∀ n, n + 1 ≤ pF.eval n) ∧ Monotone pF.eval ∧
      ∀ (w y r : List Bool) (t : ℕ),
        pF.eval (w.length + y.length) ≤ t →
        condRandRunFor (hdr ++ w) y r t = some (F ((w, y), r)) := by
  obtain ⟨k, State, hfin, tm, tF, sF, htF, _, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix hcap hF hagree
  obtain ⟨qF, hqF⟩ := htF.exists_polynomial_le
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr : List Bool := frame (eDesc (desc eS eBit tm))
  let pF : Polynomial ℕ := qF.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)
  have hpF_eval : ∀ n, pF.eval n = qF.eval (2 * n + 1) := fun n => by
    simp [pF, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  refine ⟨pF, hdr, fun n => ?_, fun a b hab => ?_, fun w y r t ht => ?_⟩
  · rw [hpF_eval]
    exact le_trans (by omega) (hqF (2 * n + 1)).1
  · dsimp only
    rw [hpF_eval, hpF_eval]
    exact qF.monotone_eval (by omega)
  · have hlen : (encPair encBits encBits (w, y)).length ≤ 2 * (w.length + y.length) + 1 := by
      simp [encPair_apply]
      omega
    have hstep : tF (encPair encBits encBits (w, y)).length ≤ t := by
      calc tF (encPair encBits encBits (w, y)).length
          ≤ qF.eval (encPair encBits encBits (w, y)).length := (hqF _).2
        _ ≤ qF.eval (2 * (w.length + y.length) + 1) := qF.monotone_eval hlen
        _ = pF.eval (w.length + y.length) := (hpF_eval _).symm
        _ ≤ t := ht
    have hcomp := htm ((w, y), r)
    have hmem : F ((w, y), r) ∈
        ((ofMultiTapeTM tm).run (encPair (encPair encBits encBits) encBits ((w, y), r))).runFor t :=
      mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp.2.1.mono hstep, hcomp.1⟩
    have hrun : condRandRunFor (hdr ++ w) y r t =
        ((ofMultiTapeTM tm).run
          (encPair (encPair encBits encBits) encBits ((w, y), r))).runFor t := by
      rw [condRandRunFor_eq]
      have hunf : unframe (hdr ++ w) = eDesc (desc eS eBit tm) := by simp [hdr]
      have hdrop : dropFrame (hdr ++ w) = w := by simp [hdr]
      rw [hunf, hdrop]
      change universalTMRunFor (hdr ++ encPair (encPair encBits encBits) encBits ((w, y), r)) t = _
      rw [universalTMRunFor_frame_eDesc_append]
      rfl
    rw [hrun]
    exact Option.mem_def.mp hmem

/-- **PPT simulation bridge for `condRandRunFor`**: every uniform strict PPT algorithm
`A : List Bool × List Bool → ProbComp (List Bool)` is realized with exact output distribution by a
fixed header `hdr` under `condRandRunFor (hdr ++ w) y · t` for all `t ≥ pA(|w| + |y|)`. -/
theorem exists_condRandRunFor_of_ppt
    {A : List Bool × List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encPair encBits encBits) encBits A) :
    ∃ (pA : Polynomial ℕ) (hdr : List Bool),
      (∀ n, n + 1 ≤ pA.eval n) ∧ Monotone pA.eval ∧
      ∀ (w y : List Bool) (t : ℕ),
        pA.eval (w.length + y.length) ≤ t →
        ∀ x : List Bool,
          randProb (hdr ++ w) y t x = ((ProbComp.eval (A (w, y))) x).toReal := by
  obtain ⟨c, d, evalA, hevalA, _, hlaw⟩ := hA.exists_total_seeded_evaluator
  let cap : List Bool × List Bool → ℕ :=
    fun wy => c * ((encPair encBits encBits wy).length + 1) ^ d
  have hcap : ComputableInPolyTime cap (encPair encBits encBits) encUnary := by
    dsimp only [cap]
    fun_prop
  let F : (List Bool × List Bool) × List Bool → List Bool :=
    fun wyr => evalA wyr.1 (wyr.2.take (cap wyr.1))
  have hF : ComputableInPolyTime F (encPair (encPair encBits encBits) encBits) encBits := by
    have hwy : ComputableInPolyTime
        (fun wyr : (List Bool × List Bool) × List Bool => wyr.1)
        (encPair (encPair encBits encBits) encBits) (encPair encBits encBits) :=
      ComputableInPolyTime.fst (encPair encBits encBits) encBits
    have hr : ComputableInPolyTime
        (fun wyr : (List Bool × List Bool) × List Bool => wyr.2)
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.snd (encPair encBits encBits) encBits
    have htake : ComputableInPolyTime
        (fun wyr : (List Bool × List Bool) × List Bool => wyr.2.take (cap wyr.1))
        (encPair (encPair encBits encBits) encBits) encBits :=
      ComputableInPolyTime.bitsTake.comp (ComputableInPolyTime.pair hr (hcap.comp hwy))
    exact hevalA.comp (ComputableInPolyTime.pair hwy htake)
  have hagree : ∀ wy (r : List Bool), F (wy, r) = F (wy, r.take (cap wy + 1)) := by
    intro wy r
    simp only [F, List.take_take, Nat.min_eq_left (Nat.le_succ (cap wy))]
  obtain ⟨pF, hdr, hpF_ge, hpF_mono, hrun⟩ :=
    exists_condRandRunFor_of_boundedPrefix hcap hF hagree
  let capPoly : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ^ d
  let pA : Polynomial ℕ := pF + capPoly
  have hpA_eval : ∀ n, pA.eval n = pF.eval n + c * (2 * n + 2) ^ d := fun n => by
    simp [pA, capPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
  refine ⟨pA, hdr, fun n => ?_, fun a b hab => ?_, fun w y t ht x => ?_⟩
  · rw [hpA_eval]; exact le_trans (hpF_ge n) (Nat.le_add_right _ _)
  · dsimp only
    rw [hpA_eval, hpA_eval]
    exact Nat.add_le_add (hpF_mono hab)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  · have htF : pF.eval (w.length + y.length) ≤ t := by
      have := hpA_eval (w.length + y.length); omega
    have hcap_le : cap (w, y) ≤ t := by
      have hlen : (encPair encBits encBits (w, y)).length + 1 ≤ 2 * (w.length + y.length) + 2 := by
        simp [encPair_apply]; omega
      calc cap (w, y) ≤ c * (2 * (w.length + y.length) + 2) ^ d :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
        _ ≤ pA.eval (w.length + y.length) := by rw [hpA_eval]; omega
        _ ≤ t := ht
    rw [randProb_eq]
    have hcongr : ((BitString.uniformList t).map fun r =>
        decide (condRandRunFor (hdr ++ w) y r t = some x)) =
        ((BitString.uniformList t).map fun r =>
          decide (evalA (w, y) (r.take (cap (w, y))) = x)) := by
      congr 1
      funext r
      rw [hrun w y r t htF]
      simp [F]
    rw [hcongr]
    have htake_dist : (BitString.uniformList t).map (fun r => r.take (cap (w, y))) =
        BitString.uniformList (cap (w, y)) :=
      BitString.uniformList_take hcap_le
    have heval_dist : (BitString.uniformList t).map (fun r => evalA (w, y) (r.take (cap (w, y)))) =
        ProbComp.eval (A (w, y)) := by
      have hcomp : (fun r : List Bool => evalA (w, y) (r.take (cap (w, y)))) =
          (evalA (w, y)) ∘ (fun r => r.take (cap (w, y))) := rfl
      rw [hcomp, ← PMF.map_comp, htake_dist, ← hlaw (w, y) (cap (w, y)) le_rfl]
    have hpred : ((BitString.uniformList t).map fun r =>
        decide (evalA (w, y) (r.take (cap (w, y))) = x)) =
        (ProbComp.eval (A (w, y))).map (fun z => decide (z = x)) := by
      rw [← heval_dist, PMF.map_comp]
      rfl
    rw [hpred]
    have hmap_eq : ((ProbComp.eval (A (w, y))).map fun z => decide (z = x)) true =
        ProbComp.eval (A (w, y)) x := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro z hz; simp [hz]
    rw [hmap_eq]

/-- Trivial length upper bound for randomized time-bounded complexity:
there exist a monotone polynomial `p` and constant `c` such that `rK^t_1(x | y) ≤ |x| + c`
whenever `p(|x| + |y|) ≤ t`. -/
theorem exists_condRKAt_le_length_add :
    ∃ (p : Polynomial ℕ) (c : ℕ),
      (∀ n, n + 1 ≤ p.eval n) ∧ Monotone p.eval ∧
      ∀ (x y : List Bool) (t : ℕ),
        p.eval (x.length + y.length) ≤ t →
        condRKAt 1 t x y ≤ (x.length + c : ℕ) := by
  have hcap : ComputableInPolyTime (fun _ : List Bool × List Bool => (0 : ℕ))
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.const 0
  have hF : ComputableInPolyTime
      (fun wyr : (List Bool × List Bool) × List Bool => wyr.1.1)
      (encPair (encPair encBits encBits) encBits) encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.fst (encPair encBits encBits) encBits)
  obtain ⟨p, hdr, hp_ge, hp_mono, hrun⟩ :=
    exists_condRandRunFor_of_boundedPrefix hcap hF (fun _ _ => rfl)
  refine ⟨p, hdr.length, hp_ge, hp_mono, fun x y t ht => ?_⟩
  have hprob : randProb (hdr ++ x) y t x = 1 := by
    rw [randProb_eq]
    have heq : (fun r => decide (condRandRunFor (hdr ++ x) y r t = some x)) =
        Function.const _ true := by
      funext r
      rw [hrun x y r t ht]
      simp
    rw [heq, PMF.map_const, PMF.pure_apply_self, ENNReal.toReal_one]
  refine (condRKAt_le_length (by linarith : (1 : ℝ) ≤ randProb (hdr ++ x) y t x)).trans ?_
  rw [List.length_append, Nat.add_comm]

/-! ### Fact `f:K_small_than_rK`: `K(x | y) ≤ rK^t(x | y) + O(1)` (`sec_preliminaries.tex:36`) -/

private def allBitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitStrings n).map (false :: ·) ++ (allBitStrings n).map (true :: ·)

private theorem nodup_allBitStrings (n : ℕ) : (allBitStrings n).Nodup := by
  induction n with
  | zero => simp [allBitStrings]
  | succ n ih =>
    rw [allBitStrings, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb heq
    rw [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases heq

private theorem mem_allBitStrings_iff {n : ℕ} {r : List Bool} :
    r ∈ allBitStrings n ↔ r.length = n := by
  induction n generalizing r with
  | zero => simp [allBitStrings]
  | succ n ih =>
    cases r with
    | nil => simp [allBitStrings]
    | cons b r => cases b <;> simp [allBitStrings, ih]

private theorem primrec_allBitStrings : Primrec allBitStrings := by
  have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.2.map (false :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
  have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.2.map (true :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : List (List Bool)) =>
      acc.map (false :: ·) ++ acc.map (true :: ·)) :=
    Primrec.to₂ (Primrec.list_append.comp hmapF hmapT)
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [allBitStrings, ih]

private theorem count_condRandRunFor_eq (p y x : List Bool) (s : ℕ) :
    ((((allBitStrings s).filterMap fun r => condRandRunFor p y r s).count x : ℕ) : ℝ) /
      ((2 : ℝ) ^ s) = randProb p y s x := by
  rw [randProb_eq]
  rw [BitString.uniformList_map_apply]
  have hcount : ((allBitStrings s).filterMap fun r => condRandRunFor p y r s).count x =
      (Finset.univ.filter fun r : Fin s → Bool =>
        decide (condRandRunFor p y (List.ofFn r) s = some x) = true).card := by
    have hnodup := nodup_allBitStrings s
    have hfilt : ((allBitStrings s).filter fun r => decide (condRandRunFor p y r s =
      some x)).length =
        ((allBitStrings s).filterMap fun r => condRandRunFor p y r s).count x := by
      clear hnodup
      induction (allBitStrings s) with
      | nil => simp
      | cons r rs ih =>
        cases hrun : condRandRunFor p y r s with
        | none => simp [hrun, ih]
        | some z =>
          by_cases hz : z = x
          · subst hz; simp [hrun, ih, Nat.add_comm]
          · simp [hrun, hz, ih]
    rw [← hfilt, ← List.toFinset_card_of_nodup (hnodup.filter _)]
    refine Finset.card_bij (fun r _ => BitString.ofList s r) ?_ ?_ ?_
    · intro r hr
      simp only [List.mem_toFinset, List.mem_filter, mem_allBitStrings_iff] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [BitString.ofFn_ofList hr.1]
      exact hr.2
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [List.mem_toFinset, List.mem_filter, mem_allBitStrings_iff] at hr₁ hr₂
      have := congrArg List.ofFn heq
      rwa [BitString.ofFn_ofList hr₁.1, BitString.ofFn_ofList hr₂.1] at this
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr
      refine ⟨List.ofFn r, ?_, ?_⟩
      · simp [List.mem_toFinset, mem_allBitStrings_iff, hr]
      · exact List.ofFn_injective (BitString.ofFn_ofList (List.length_ofFn (f := r)))
  rw [hcount, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

private theorem randProb_add_le_one (p y : List Bool) (t : ℕ) {x₁ x₂ : List Bool} (hne : x₁ ≠ x₂) :
    randProb p y t x₁ + randProb p y t x₂ ≤ 1 := by
  rw [randProb_eq, randProb_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  calc ((BitString.uniformList t).map fun r => decide (condRandRunFor p y r t = some x₁)) true +
        ((BitString.uniformList t).map fun r => decide (condRandRunFor p y r t = some x₂)) true
      = ∑' r, ((if true = decide (condRandRunFor p y r t = some x₁) then
            BitString.uniformList t r else 0) +
          (if true = decide (condRandRunFor p y r t = some x₂) then
            BitString.uniformList t r else 0)) := by
        simp only [PMF.map_apply]
        rw [← tsum_add]
        refine tsum_congr fun r => ?_
        by_cases h1 : condRandRunFor p y r t = some x₁ <;>
          by_cases h2 : condRandRunFor p y r t = some x₂ <;> simp [h1, h2]
    _ ≤ ∑' r, BitString.uniformList t r := by
        refine tsum_le_tsum fun r => ?_
        by_cases h1 : condRandRunFor p y r t = some x₁
        · simp [h1, hne]
        · by_cases h2 : condRandRunFor p y r t = some x₂
          · simp [h2, hne.symm]
          · simp [h1, h2]
    _ = 1 := (BitString.uniformList t).tsum_coe

private theorem computable_condRandRunFor :
    Computable (fun pyrs : ((List Bool × List Bool) × List Bool) × ℕ =>
      condRandRunFor pyrs.1.1.1 pyrs.1.1.2 pyrs.1.2 pyrs.2) := by
  have hfr : Computable frame := ComputableInPolyTime.frame.isComputable.computable_bits
  have hunf : Computable unframe := ComputableInPolyTime.unframe.isComputable.computable_bits
  have hdrop : Computable dropFrame := ComputableInPolyTime.dropFrame.isComputable.computable_bits
  have hprog : Computable (fun pyr : (List Bool × List Bool) × List Bool =>
      condRandProgram pyr.1.1 pyr.1.2 pyr.2) := by
    have heq : (fun pyr : (List Bool × List Bool) × List Bool =>
          condRandProgram pyr.1.1 pyr.1.2 pyr.2) =
        fun pyr => frame (unframe pyr.1.1) ++
          (frame (frame (dropFrame pyr.1.1) ++ pyr.1.2) ++ pyr.2) := by
      funext ⟨⟨p, y⟩, r⟩; simp [condRandProgram, encPair_apply]
    rw [heq]
    have hp : Computable (fun pyr : (List Bool × List Bool) × List Bool => pyr.1.1) :=
      Computable.fst.comp Computable.fst
    have hy : Computable (fun pyr : (List Bool × List Bool) × List Bool => pyr.1.2) :=
      Computable.snd.comp Computable.fst
    have hr : Computable (fun pyr : (List Bool × List Bool) × List Bool => pyr.2) :=
      Computable.snd
    exact Primrec.list_append.to_comp.comp
      (hfr.comp (hunf.comp hp))
      (Primrec.list_append.to_comp.comp
        (hfr.comp (Primrec.list_append.to_comp.comp (hfr.comp (hdrop.comp hp)) hy))
        hr)
  exact computable_universalTMRunFor.comp (hprog.comp Computable.fst) Computable.snd

private def findMajorityIn (s : ℕ) (outs : List (List Bool)) : Option ℕ :=
  (outs.find? fun x => decide (2 ^ s < 2 * outs.count x)).map Encodable.encode

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, pow_succ']

private theorem primrec_findMajorityIn :
    Primrec (fun p : ℕ × List (List Bool) => findMajorityIn p.1 p.2) := by
  have hcnt : Primrec (fun q : List (List Bool) × List Bool => q.1.count q.2) := by
    have hstep : Primrec (fun p : (List (List Bool) × List Bool) × (List Bool × ℕ) =>
        bif decide (p.2.1 = p.1.2) then p.2.2 + 1 else p.2.2) :=
      Primrec.cond
        (PrimrecPred.decide
          (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    refine (Primrec.list_foldr Primrec.fst (Primrec.const 0) hstep.to₂).of_eq fun ⟨l, x⟩ => ?_
    induction l with
    | nil => simp
    | cons z zs ih =>
      simp only [List.count_cons, List.foldr_cons, ih, beq_iff_eq]
      by_cases h : z = x <;> simp [h]
  have hlt : Primrec (fun q : (ℕ × List (List Bool)) × List Bool =>
      decide (2 ^ q.1.1 < 2 * q.1.2.count q.2)) :=
    PrimrecPred.decide (Primrec.nat_lt.comp
      (primrec_two_pow.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_mul.comp (Primrec.const 2)
        (hcnt.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  have hfind : Primrec (fun p : ℕ × List (List Bool) =>
      p.2.find? fun x => decide (2 ^ p.1 < 2 * p.2.count x)) := by
    have hstep : Primrec (fun q : (ℕ × List (List Bool)) × (List Bool × Option (List Bool)) =>
        bif decide (2 ^ q.1.1 < 2 * q.1.2.count q.2.1) then some q.2.1 else q.2.2) :=
      Primrec.cond
        (hlt.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    refine (Primrec.list_foldr Primrec.snd (Primrec.const none) hstep.to₂).of_eq fun ⟨s, l⟩ => ?_
    have hgen : ∀ l' : List (List Bool),
        l'.foldr (fun x acc =>
          bif decide (2 ^ s < 2 * l.count x) then some x else acc) none =
        l'.find? (fun x => decide (2 ^ s < 2 * l.count x)) := by
      intro l'
      induction l' with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.find?_cons, List.foldr_cons, ih]
        cases decide (2 ^ s < 2 * l.count x) <;> rfl
    exact hgen l
  exact Primrec.option_map hfind (Primrec.to₂ (Primrec.encode.comp Primrec.snd))

private def collectAllSome : List (Option (Option (List Bool))) → Option (List (List Bool))
  | [] => some []
  | none :: _ => none
  | some none :: rest => collectAllSome rest
  | some (some x) :: rest => (collectAllSome rest).map (x :: ·)

private theorem primrec_collectAllSome : Primrec collectAllSome := by
  let α := List (Option (Option (List Bool)))
  let β := Option (Option (List Bool))
  let γ := Option (List (List Bool))
  have hinner : Primrec (fun p : ((α × (β × γ)) × Option (List Bool)) × List Bool =>
      p.1.1.2.2.map (p.2 :: ·)) :=
    Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hmid := Primrec.option_casesOn
    (Primrec.snd : Primrec fun p : (α × (β × γ)) × Option (List Bool) => p.2)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hinner.to₂
  have hstep := Primrec.option_casesOn
    (Primrec.fst.comp Primrec.snd : Primrec fun p : α × (β × γ) => p.2.1)
    (Primrec.const (none : γ)) hmid.to₂
  refine (Primrec.list_foldr (Primrec.id : Primrec fun l : α => l)
    (Primrec.const (some ([] : List (List Bool)))) hstep.to₂).of_eq fun l => ?_
  dsimp only [id]
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with _ | (_ | x) <;> simp [collectAllSome, ih]

private theorem collectAllSome_map_some (l : List (Option (List Bool))) :
    collectAllSome (l.map some) = some (l.filterMap id) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;> simp [collectAllSome, ih]

private def codeMajorityStep (code : Nat.Partrec.Code) (yn : ℕ) (p : List Bool) (n : ℕ) :
    Option ℕ :=
  let s := n.unpair.1
  let fuel := n.unpair.2
  match Encodable.decode (α := List Bool) yn with
  | none => none
  | some y =>
    let results : List (Option (Option (List Bool))) :=
      (allBitStrings s).map fun r =>
        (Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), s))).bind
          (Encodable.decode (α := Option (List Bool)))
    (collectAllSome results).bind (findMajorityIn s)

private theorem primrec_codeMajorityStep (code : Nat.Partrec.Code) :
    Primrec (fun a : (ℕ × List Bool) × ℕ => codeMajorityStep code a.1.1 a.1.2 a.2) := by
  have hs : Primrec (fun a : ((ℕ × List Bool) × ℕ) × List Bool => a.1.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hfuel : Primrec (fun a : ((ℕ × List Bool) × ℕ) × List Bool => a.1.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hmap_body : Primrec (fun b : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
      (Nat.Partrec.Code.evaln b.1.1.2.unpair.2 code
        (Encodable.encode (((b.1.1.1.2, b.1.2), b.2), b.1.1.2.unpair.1))).bind
        (Encodable.decode (α := Option (List Bool)))) := by
    have henc : Primrec (fun b : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        Encodable.encode (((b.1.1.1.2, b.1.2), b.2), b.1.1.2.unpair.1)) :=
      Primrec.encode.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.pair
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)
          (hs.comp Primrec.fst))
    have hevaln : Primrec (fun b : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        Nat.Partrec.Code.evaln b.1.1.2.unpair.2 code
          (Encodable.encode (((b.1.1.1.2, b.1.2), b.2), b.1.1.2.unpair.1))) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair (hfuel.comp Primrec.fst) (Primrec.const code)) henc)
    exact Primrec.option_bind hevaln (Primrec.to₂ (Primrec.decode.comp Primrec.snd))
  have hresults : Primrec (fun a : ((ℕ × List Bool) × ℕ) × List Bool =>
      (allBitStrings a.1.2.unpair.1).map fun r =>
        (Nat.Partrec.Code.evaln a.1.2.unpair.2 code
          (Encodable.encode (((a.1.1.2, a.2), r), a.1.2.unpair.1))).bind
          (Encodable.decode (α := Option (List Bool)))) :=
    Primrec.list_map (primrec_allBitStrings.comp hs) hmap_body.to₂
  have hbody : Primrec (fun a : ((ℕ × List Bool) × ℕ) × List Bool =>
      (collectAllSome ((allBitStrings a.1.2.unpair.1).map fun r =>
        (Nat.Partrec.Code.evaln a.1.2.unpair.2 code
          (Encodable.encode (((a.1.1.2, a.2), r), a.1.2.unpair.1))).bind
          (Encodable.decode (α := Option (List Bool))))).bind (findMajorityIn a.1.2.unpair.1)) :=
    Primrec.option_bind (primrec_collectAllSome.comp hresults)
      (Primrec.to₂ (primrec_findMajorityIn.comp (Primrec.pair (hs.comp Primrec.fst) Primrec.snd)))
  refine (Primrec.option_casesOn
    (Primrec.decode.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const none)
    hbody.to₂).of_eq fun ⟨⟨yn, p⟩, n⟩ => ?_
  cases h : Encodable.decode (α := List Bool) yn <;> simp [codeMajorityStep, h]

/-- **Fact (`f:K_small_than_rK`, `sec_preliminaries.tex:36`)**:
there exists a universal constant `c` (independent of `x`, `y`, and `t`) such that
$\mathsf{K}(x \mid y) \le \mathsf{rK}^t(x \mid y) + c$. -/
theorem exists_condKPlain_le_condRK_add :
    ∃ c : ℕ, ∀ (x y : List Bool) (t : ℕ), condKPlain x y ≤ condRK t x y + c := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp computable_condRandRunFor.partrec
  have hcode_spec : ∀ (p y r : List Bool) (s : ℕ),
      code.eval (Encodable.encode (((p, y), r), s)) =
        Part.some (Encodable.encode (condRandRunFor p y r s)) := by
    intro p y r s
    have h := congrFun hcode (Encodable.encode (((p, y), r), s))
    simpa [Encodable.encodek] using h
  let f : ℕ → List Bool →. ℕ := fun yn p => Nat.rfindOpt (codeMajorityStep code yn p)
  have hf : Partrec₂ f := by
    change Partrec fun a : ℕ × List Bool => Nat.rfindOpt (codeMajorityStep code a.1 a.2)
    exact Partrec.rfindOpt (primrec_codeMajorityStep code).to_comp
  obtain ⟨c, hc⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hf
  refine ⟨c, fun x y t => ?_⟩
  by_cases htop : condRK t x y = ⊤
  · simp [htop]
  set k := (condRK t x y).toNat
  have hk : condRK t x y = (k : ℕ∞) := (ENat.natCast_toNat htop).symm
  rw [hk]
  have hlt : condRK t x y < ((k + 1 : ℕ) : ℕ∞) := by
    rw [hk]; exact_mod_cast Nat.lt_succ_self k
  simp only [condRK_eq, condRKAt_eq, iInf_lt_iff] at hlt
  obtain ⟨p, hp, hplen⟩ := hlt
  have hle_k : (p.length : ℕ∞) ≤ (k : ℕ∞) := by
    have : p.length ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hplen)
    exact_mod_cast this
  have hstep_some : ∀ n z, codeMajorityStep code (Encodable.encode y) p n = some z →
      z = Encodable.encode x := by
    intro n z hz
    simp only [codeMajorityStep, Encodable.encodek] at hz
    set s := n.unpair.1
    set fuel := n.unpair.2
    obtain ⟨outs, hcoll, hfind⟩ := Option.bind_eq_some_iff.mp hz
    have houts_eq : outs = (allBitStrings s).filterMap fun r => condRandRunFor p y r s := by
      have hall_match : ((allBitStrings s).map fun r =>
          (Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), s))).bind
            (Encodable.decode (α := Option (List Bool)))) =
          (allBitStrings s).map (fun r => some (condRandRunFor p y r s)) := by
        have hnone_not : ∀ l : List (Option (Option (List Bool))),
            ∀ outs0, collectAllSome l = some outs0 → none ∉ l := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons o l ih =>
            cases o with
            | none => intro _ h; simp [collectAllSome] at h
            | some ox =>
              cases ox with
              | none =>
                intro outs0 h hmem
                simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
                exact ih outs0 h hmem
              | some u =>
                intro outs0 h hmem
                simp only [collectAllSome, Option.map_eq_some_iff] at h
                obtain ⟨outs', h', _⟩ := h
                simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
                exact ih outs' h' hmem
        have hno := hnone_not _ outs hcoll
        refine List.map_congr_left fun r hr => ?_
        have hne : ((Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), s))).bind
            (Encodable.decode (α := Option (List Bool)))) ≠ none :=
          fun heq => hno (List.mem_map.mpr ⟨r, hr, heq⟩)
        cases hev : Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), s)) with
        | none =>
          rw [hev] at hne
          exact absurd rfl hne
        | some v =>
          have hmem_eval : v ∈ code.eval (Encodable.encode (((p, y), r), s)) :=
            Nat.Partrec.Code.evaln_sound hev
          rw [hcode_spec p y r s, Part.mem_some_iff] at hmem_eval
          subst hmem_eval
          simp [Encodable.encodek]
      have hmap_some : ((allBitStrings s).map fun r => some (condRandRunFor p y r s)) =
          ((allBitStrings s).map fun r => condRandRunFor p y r s).map some := by
        rw [List.map_map]; rfl
      rw [hall_match, hmap_some, collectAllSome_map_some] at hcoll
      simpa [List.filterMap_map] using (Option.some.inj hcoll).symm
    rw [houts_eq] at hfind
    simp only [findMajorityIn, Option.map_eq_some_iff] at hfind
    obtain ⟨x', hx', rfl⟩ := hfind
    have hcnt : 2 ^ s < 2 * ((allBitStrings s).filterMap fun r =>
        condRandRunFor p y r s).count x' := by
      have := List.find?_some hx'
      simpa using this
    have hgt_half : (1 / 2 : ℝ) < randProb p y s x' := by
      rw [← count_condRandRunFor_eq p y x' s]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos, one_mul, mul_comm]
      exact_mod_cast hcnt
    have hx_eq : x' = x := by
      by_contra hne
      let M := max s t
      have h1 : (1 / 2 : ℝ) < randProb p y M x' :=
        lt_of_lt_of_le hgt_half (randProb_mono_time p y x' (le_max_left s t))
      have h2 : (2 / 3 : ℝ) ≤ randProb p y M x :=
        hp.trans (randProb_mono_time p y x (le_max_right s t))
      have hsum := randProb_add_le_one p y M hne
      linarith
    rw [hx_eq]
  have hex_fuel : ∃ fuel : ℕ, ∀ r ∈ allBitStrings t,
      Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), t)) =
        some (Encodable.encode (condRandRunFor p y r t)) := by
    have hper : ∀ r ∈ allBitStrings t, ∃ fuel : ℕ,
        Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), t)) =
          some (Encodable.encode (condRandRunFor p y r t)) := fun r _ => by
      have hmem : Encodable.encode (condRandRunFor p y r t) ∈
          code.eval (Encodable.encode (((p, y), r), t)) := by
        rw [hcode_spec]; exact Part.mem_some _
      exact Nat.Partrec.Code.evaln_complete.mp hmem
    choose ffuel hffuel using hper
    let M := (allBitStrings t).attach.foldr (fun r acc => max (ffuel r.1 r.2) acc) 0
    refine ⟨M, fun r hr => ?_⟩
    have hle : ffuel r hr ≤ M := by
      have hmem : (⟨r, hr⟩ : {r // r ∈ allBitStrings t}) ∈ (allBitStrings t).attach :=
        List.mem_attach _ _
      change ffuel r hr ≤
        (allBitStrings t).attach.foldr (fun r acc => max (ffuel r.1 r.2) acc) 0
      generalize (allBitStrings t).attach = L at hmem ⊢
      induction L with
      | nil => cases hmem
      | cons a as ih =>
        simp only [List.mem_cons] at hmem
        dsimp only [List.foldr]
        rcases hmem with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih hmem) (le_max_right _ _)
    exact Nat.Partrec.Code.evaln_mono hle (hffuel r hr)
  obtain ⟨fuel, hfuel⟩ := hex_fuel
  have hex : ∃ n z, codeMajorityStep code (Encodable.encode y) p n = some z := by
    have hgt : 2 ^ t < 2 * ((allBitStrings t).filterMap fun r =>
        condRandRunFor p y r t).count x := by
      have heq := count_condRandRunFor_eq p y x t
      have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have h1 : (1 / 2 : ℝ) < (((allBitStrings t).filterMap fun r =>
          condRandRunFor p y r t).count x : ℝ) / (2 : ℝ) ^ t := by
        rw [heq]; linarith
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos, one_mul, mul_comm] at h1
      exact_mod_cast h1
    have hmem_outs : x ∈ (allBitStrings t).filterMap fun r => condRandRunFor p y r t := by
      rw [← List.count_pos_iff]
      have h2pos : 0 < 2 ^ t := by positivity
      omega
    have hne : ((allBitStrings t).filterMap fun r => condRandRunFor p y r t).find?
        (fun z => decide (2 ^ t < 2 * ((allBitStrings t).filterMap fun r =>
          condRandRunFor p y r t).count z)) ≠ none := by
      intro hnone
      have := List.find?_eq_none.mp hnone x hmem_outs
      simp [hgt] at this
    obtain ⟨z₀, hz₀⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨Nat.pair t fuel, Encodable.encode z₀, ?_⟩
    simp only [codeMajorityStep, Nat.unpair_pair, Encodable.encodek]
    have hmap : ((allBitStrings t).map fun r =>
        (Nat.Partrec.Code.evaln fuel code (Encodable.encode (((p, y), r), t))).bind
          (Encodable.decode (α := Option (List Bool)))) =
        ((allBitStrings t).map fun r => condRandRunFor p y r t).map some := by
      rw [List.map_map]
      refine List.map_congr_left fun r hr => ?_
      rw [hfuel r hr]
      simp [Encodable.encodek]
    have hfm : ((allBitStrings t).map fun r => condRandRunFor p y r t).filterMap id =
        (allBitStrings t).filterMap fun r => condRandRunFor p y r t := by
      rw [List.filterMap_map]; rfl
    rw [hmap, collectAllSome_map_some, hfm]
    simp only [Option.bind_some, findMajorityIn, hz₀, Option.map_some]
  have hmem : Encodable.encode x ∈ f (Encodable.encode y) p := by
    have hdom : (f (Encodable.encode y) p).Dom := Nat.rfindOpt_dom.mpr hex
    have hget := Part.get_mem hdom
    obtain ⟨n₀, hn₀⟩ := Nat.rfindOpt_spec hget
    have heq := hstep_some n₀ _ hn₀
    simpa [heq] using hget
  have hle_p : condKPlain x y ≤ (p.length : ℕ∞) + c :=
    hc (Encodable.encode y) p (Encodable.encode x) hmem
  exact hle_p.trans (add_le_add_left hle_k _)

/-- Unconditional form of `f:K_small_than_rK`: `K(x) ≤ rK^t(x) + c`. -/
theorem exists_kPlain_le_rk_add :
    ∃ c : ℕ, ∀ (x : List Bool) (t : ℕ), kPlain x ≤ rk t x + c := by
  obtain ⟨c₁, hc₁⟩ := exists_condKPlain_le_condRK_add
  have hf : Partrec fun p : List Bool =>
      (Denumerable.ofNat Nat.Partrec.Code
        ((decodeSelfDelimiting p).1.foldr Nat.bit 0)).eval
        (Nat.pair (Encodable.encode ([] : List Bool))
          (Encodable.encode (decodeSelfDelimiting p).2)) :=
    partrec₂_condUniversal_eval.comp (Computable.const (Encodable.encode ([] : List Bool)))
      Computable.id
  obtain ⟨c₂, hc₂⟩ := exists_ecomplexity_universal_le_of_partrec hf
  refine ⟨c₁ + c₂, fun x t => ?_⟩
  have hle : kPlain x ≤ condKPlain x [] + c₂ := by
    by_cases htop : condKPlain x [] = ⊤
    · simp [htop]
    set k := (condKPlain x []).toNat
    have hk : condKPlain x [] = (k : ℕ∞) := (ENat.natCast_toNat htop).symm
    rw [hk]
    have hlt : condKPlain x [] < ((k + 1 : ℕ) : ℕ∞) := by
      rw [hk]; exact_mod_cast Nat.lt_succ_self k
    simp only [condKPlain_eq, DescriptionMethod.ecomplexity, iInf_lt_iff] at hlt
    obtain ⟨p, hp, hplen⟩ := hlt
    have hle_k : (p.length : ℕ∞) ≤ (k : ℕ∞) := by
      have : p.length ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hplen)
      exact_mod_cast this
    have hmem := condUniversal_produces_iff.mp hp
    exact (hc₂ p (Encodable.encode x) hmem).trans (add_le_add_left hle_k _)
  calc kPlain x ≤ condKPlain x [] + c₂ := hle
    _ ≤ (condRK t x [] + c₁) + c₂ := add_le_add_left (hc₁ x [] t) _
    _ = rk t x + (c₁ + c₂ : ℕ) := by rw [Nat.cast_add, add_assoc]; rfl

/-! ### Lemma `l:incompressible` (`sec_preliminaries.tex:29`) -/

/-- `condKPlain x y` is always bounded by `x.length + c₀` for a universal constant `c₀`. -/
theorem exists_condKPlain_le_length_add :
    ∃ c₀ : ℕ, ∀ x y : List Bool, condKPlain x y ≤ (x.length + c₀ : ℕ) := by
  have hf_id : Partrec₂ (fun (_y : ℕ) (p : List Bool) => Part.some (Encodable.encode p)) :=
    (Primrec.encode.comp Primrec.snd).to_comp.partrec
  obtain ⟨c₀, hc₀⟩ := exists_ecomplexity_condUniversal_le_of_partrec₂ hf_id
  exact ⟨c₀, fun x y => by
    simpa [condKPlain_eq] using
      hc₀ (Encodable.encode y) x (Encodable.encode x) (Part.mem_some _)⟩

theorem condKPlain_ne_top (x y : List Bool) : condKPlain x y ≠ ⊤ := by
  obtain ⟨c₀, hc₀⟩ := exists_condKPlain_le_length_add
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hc₀ x y)

/-- **Lemma (`l:incompressible`, `sec_preliminaries.tex:29`)**:
there exists a universal constant `b` such that for every distribution `D` over
`{0, 1}^n × {0, 1}^n`, every `y` in the second marginal's support, and every `α : ℝ`,
$$\Pr_{x \sim D(\cdot \mid y)}[\mathsf{K}(x \mid y) < -\log_2 D(x \mid y) - \alpha] \le
\frac{(n + 2)^b}{2^\alpha}.$$ -/
theorem incompressible_condKPlain :
    ∃ b : ℕ, ∀ (n : ℕ) (D : PMF (List Bool × List Bool))
      (_hlen : ∀ xy ∈ D.support, xy.1.length = n ∧ xy.2.length = n)
      (y : List Bool) (_hy : 0 < ((D.map Prod.snd) y).toReal) (α : ℝ),
      ∑' x : List Bool,
        (if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
            0 < pairCondProb D x y then
          pairCondProb D x y else 0) ≤
        ((n + 2 : ℕ) : ℝ) ^ b / (2 : ℝ) ^ α := by
  obtain ⟨c₀, hc₀⟩ := exists_condKPlain_le_length_add
  refine ⟨c₀ + 3, fun n D hlen y _hy α => ?_⟩
  let S : Finset (List Bool) := (allBitStrings n).toFinset
  have htsum_eq : (∑' x : List Bool,
      if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
          0 < pairCondProb D x y then
        pairCondProb D x y else 0) =
      ∑ x ∈ S, if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
          0 < pairCondProb D x y then
        pairCondProb D x y else 0 := by
    rw [tsum_eq_sum (s := S)]
    intro x hx
    have hnot : x.length ≠ n := fun h => hx (List.mem_toFinset.mpr (mem_allBitStrings_iff.mpr h))
    have hzero : pairCondProb D x y = 0 := by
      rw [pairCondProb_eq]
      have hsupp : (x, y) ∉ D.support := fun h => hnot (hlen (x, y) h).1
      have h0 : D (x, y) = 0 := (PMF.apply_eq_zero_iff D (x, y)).mpr hsupp
      simp [h0]
    simp [hzero]
  rw [htsum_eq]
  have hK_le : ∀ x ∈ S, condKPlain x y ≤ (n + c₀ : ℕ) := fun x hx => by
    have hxlen : x.length = n := mem_allBitStrings_iff.mp (List.mem_toFinset.mp hx)
    simpa [hxlen] using hc₀ x y
  have hpart : (∑ x ∈ S,
      if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
          0 < pairCondProb D x y then
        pairCondProb D x y else 0) ≤
      ∑ k ∈ Finset.range (n + c₀ + 1),
        ∑ x ∈ S.filter (fun x => (condKPlain x y).toNat = k),
          if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
              0 < pairCondProb D x y then
            pairCondProb D x y else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (condKPlain x y).toNat)
      (t := Finset.range (n + c₀ + 1))]
    intro x hx
    rw [Finset.mem_range]
    have hle := hK_le x hx
    have hne : condKPlain x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have htoNat : (condKPlain x y).toNat ≤ n + c₀ := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
      exact hle
    omega
  refine hpart.trans ?_
  have hper_k : ∀ k ∈ Finset.range (n + c₀ + 1),
      (∑ x ∈ S.filter (fun x => (condKPlain x y).toNat = k),
        if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
            0 < pairCondProb D x y then
          pairCondProb D x y else 0) ≤
      2 / (2 : ℝ) ^ α := by
    intro k _hk
    have hcard : (S.filter (fun x => (condKPlain x y).toNat = k)).card ≤ 2 ^ (k + 1) := by
      have hsub : (S.filter (fun x => (condKPlain x y).toNat = k) : Set (List Bool)) ⊆
          {x : List Bool | (DescriptionMethod.condUniversal (Encodable.encode y)).ecomplexity
            (Encodable.encode x) ≤ k} := by
        intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        have hne : condKPlain x y ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hK_le x hx.1)
        change condKPlain x y ≤ k
        rw [← ENat.natCast_toNat hne, hx.2]
      have henc :=
        (DescriptionMethod.condUniversal (Encodable.encode y)).encard_setOf_ecomplexity_le_lt
        (Encodable.encode_injective (α := List Bool)) k
      have hcard_lt : ((S.filter (fun x => (condKPlain x y).toNat = k)).card : ENat) <
          (2 ^ (k + 1) : ℕ) := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact lt_of_le_of_lt (Set.encard_le_encard hsub) (by simpa using henc)
      exact (Nat.cast_lt.mp hcard_lt).le
    have hterm : ∀ x ∈ S.filter (fun x => (condKPlain x y).toNat = k),
        (if ((condKPlain x y).toNat : ℝ) < -Real.logb 2 (pairCondProb D x y) - α ∧
            0 < pairCondProb D x y then
          pairCondProb D x y else 0) ≤
        ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      split_ifs with hcond
      · rcases hcond with ⟨hlt, hpos⟩
        rw [hx.2] at hlt
        have hlog : Real.logb 2 (pairCondProb D x y) < -((k : ℝ) + α) := by linarith
        have hrpow : pairCondProb D x y < (2 : ℝ) ^ (-((k : ℝ) + α)) := by
          have h2 : (1 : ℝ) < 2 := by norm_num
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos]
          exact Real.rpow_lt_rpow_of_exponent_lt h2 hlog
        refine hrpow.le.trans (le_of_eq ?_)
        rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast]
      · positivity
    calc ∑ x ∈ S.filter (fun x => (condKPlain x y).toNat = k), _
        ≤ ∑ _x ∈ S.filter (fun x => (condKPlain x y).toNat = k),
            ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := Finset.sum_le_sum hterm
      _ = ((S.filter (fun x => (condKPlain x y).toNat = k)).card : ℝ) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := by simp
      _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ α)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 / (2 : ℝ) ^ α := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            have h2a : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
            push_cast
            rw [pow_succ']
            field_simp [h2k, h2a]
  calc ∑ k ∈ Finset.range (n + c₀ + 1), _
      ≤ ∑ _k ∈ Finset.range (n + c₀ + 1), (2 / (2 : ℝ) ^ α) := Finset.sum_le_sum hper_k
    _ = ((n + c₀ + 1 : ℕ) : ℝ) * (2 / (2 : ℝ) ^ α) := by simp
    _ = ((2 * (n + c₀ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ α := by push_cast; ring
    _ ≤ ((n + 2 : ℕ) : ℝ) ^ (c₀ + 3) / (2 : ℝ) ^ α := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos (by norm_num) α).le
          have hnat : 2 * (n + c₀ + 1) ≤ (n + 2) ^ (c₀ + 3) := by
            have h1 : 2 ^ (c₀ + 2) ≤ (n + 2) ^ (c₀ + 2) := Nat.pow_le_pow_left (by omega) _
            have h2 : c₀ + 2 ≤ 2 ^ (c₀ + 2) := by
              have := Nat.lt_two_pow_self (n := c₀ + 2); omega
            calc 2 * (n + c₀ + 1) ≤ (n + 2) * (c₀ + 2) := by nlinarith
              _ ≤ (n + 2) * (n + 2) ^ (c₀ + 2) := Nat.mul_le_mul_left _ (h2.trans h1)
              _ = (n + 2) ^ (c₀ + 3) := by rw [← pow_succ']
          exact_mod_cast hnat

end Papers.arxiv_2409_12744
