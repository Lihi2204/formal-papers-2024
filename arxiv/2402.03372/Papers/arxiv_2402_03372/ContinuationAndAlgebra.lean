module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Saleh, "On a Simple Continuation for
   Partial Sums", arXiv:2402.03372 (v1), https://arxiv.org/abs/2402.03372. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2402_03372.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Basic

/-!
# Base Formula, Convergence Criteria, Product Formula, and Algebraic Properties

This module formalizes Sections 2 and 3.1 of Kamal Saleh's *On a Simple Continuation for
Partial Sums* (`arXiv:2402.03372v1`):

- **Section 2.1 (Base Formula)**: telescoping partial-sum limit
  `tendsto_partialSum_sub_shift_nat`, evaluation of `contSumOne` at natural numbers
  (`hasSum_contSumOne_nat`, `contSumOne_nat_eq_sum`) and arbitrary integers
  (`contSumOne_int_eq_sum`), convergence for monotone/antitone sequences
  (`summable_sub_shift_of_antitone`, `summable_sub_shift_of_monotone`), floor/ceiling sandwich
  inequalities (`tsum_antitone_sandwich`, `contSum_antitone_sandwich`,
  `tsum_monotone_sandwich`, `contSum_monotone_sandwich`), the $x = 1$ telescoping /
  rearrangement observation (`tendsto_partialSum_telescoping_zero`, `contSum_telescoping_one`,
  `contSumOne_one`), and the alternating monotone decomposition (`alternating_sum_even_odd`,
  `summable_paired_alternating_sub_shift`, `tendsto_partialSum_alternating_sub_shift`).
- **Section 2.2 (General Formula)**: decomposition `contSum_eq_contSumOne_sub` and integer
  interval evaluation `contSum_int_interval`.
- **Section 2.3 (Product Formula)**: exponential-logarithmic bridge
  `contProd_eq_exp_contSum_log`, integer interval product `contProd_int_interval`, the
  $f(t) = (1 + 1/t)^t$ example `contProdOne_example_one_add_inv_pow`, and divergence at $L = 0$
  (`tendsto_partialProd_atTop_of_tendsto_zero`).
- **Section 3.1 (Algebraic Properties)**: unit-interval evaluation (`contSum_self`,
  `contProd_self`), left and right recurrences (`contSum_recurrence_left`,
  `contSum_recurrence_right`, `contProd_recurrence_left`, `contProd_recurrence_right`), and
  arbitrary-cutpoint Chasles splitting (`contSum_split`, `contProd_split`).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2402_03372

/-! ### Helper index-reindexation lemmas on integer intervals -/

private lemma sum_Icc_int_eq_sum_range (g : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, g k) = ∑ j ∈ Finset.range ((b - a).toNat + 1), g (a + (j : ℤ)) := by
  refine Finset.sum_nbij (fun k : ℤ ↦ (k - a).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    dsimp only at hxy
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨a + (j : ℤ), ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

private lemma prod_Icc_int_eq_prod_range (g : ℤ → ℝ) (a b : ℤ) (hab : a ≤ b) :
    (∏ k ∈ Finset.Icc a b, g k) = ∏ j ∈ Finset.range ((b - a).toNat + 1), g (a + (j : ℤ)) := by
  refine Finset.prod_nbij (fun k : ℤ ↦ (k - a).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    dsimp only at hxy
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨a + (j : ℤ), ?_, by dsimp only; omega⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

/-! ### Section 2.1: Base Formula, Monotonicity Bounds, and Alternating Decomposition -/

/-- Telescoping partial-sum identity for integer shifts: for any $N \ge n$,
$\sum_{k=0}^{N-1} (f(k+1) - f(k+n+1)) = \sum_{k=0}^{n-1} f(k+1) - \sum_{j=0}^{n-1} f(N+j+1)$. -/
private lemma partialSum_sub_shift_nat_eq (f : ℝ → ℝ) {n N : ℕ} (hN : n ≤ N) :
    (∑ k ∈ Finset.range N, (f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) =
      (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) -
        ∑ j ∈ Finset.range n, f (((N + j : ℕ) : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.sum_sub_distrib, Finset.sum_range_add (fun k ↦ f ((k : ℝ) + 1)) n m,
    Nat.add_comm n m, Finset.sum_range_add (fun k ↦ f ((k : ℝ) + (n : ℝ) + 1)) m n]
  have hmid : (∑ x ∈ Finset.range m, f (((n + x : ℕ) : ℝ) + 1)) =
      ∑ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring_nf
  have htail : (∑ x ∈ Finset.range n, f (((m + x : ℕ) : ℝ) + (n : ℝ) + 1)) =
      ∑ j ∈ Finset.range n, f (((m + n + j : ℕ) : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  rw [hmid, htail]
  ring

/-- Partial sums of the shifted difference $f(k+1) - f(k+n+1)$ converge to
$\sum_{k=0}^{n-1} f(k+1) - n L$ whenever $f(k+1) \to L$ as $k \to \infty$. -/
theorem tendsto_partialSum_sub_shift_nat {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) (n : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1)))
      atTop (𝓝 ((∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) - (n : ℝ) * L)) := by
  have htail : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range n, f (((N + j : ℕ) : ℝ) + 1))
      atTop (𝓝 ((n : ℝ) * L)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      simpa [Nat.cast_succ, add_mul] using ih.add (hf.comp (tendsto_add_atTop_nat n))
  have hlim : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) -
        ∑ j ∈ Finset.range n, f (((N + j : ℕ) : ℝ) + 1))
      atTop (𝓝 ((∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) - (n : ℝ) * L)) :=
    tendsto_const_nhds.sub htail
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (partialSum_sub_shift_nat_eq f hN).symm

/-- `HasSum` evaluation of the shifted difference series at a natural number $n$ when the series
is summable. -/
theorem hasSum_contSumOne_nat {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) {n : ℕ}
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) :
    HasSum (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))
      ((∑ k ∈ Finset.range n, f ((k : ℝ) + 1)) - (n : ℝ) * L) :=
  hsum.hasSum_iff_tendsto_nat.mpr (tendsto_partialSum_sub_shift_nat hf n)

/-- Base formula (Lemma 2.1): $\mathrm{contSumOne}(f, L, n) = \sum_{k=0}^{n-1} f(k+1)$ for
$n \in \mathbb{N}$ when $f(k+1) \to L$ and the difference series is summable. -/
theorem contSumOne_nat_eq_sum {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) {n : ℕ}
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) :
    contSumOne f L (n : ℝ) = ∑ k ∈ Finset.range n, f ((k : ℝ) + 1) := by
  rw [contSumOne_def, (hasSum_contSumOne_nat hf hsum).tsum_eq]
  ring

/-- Shifted convergence along any integer offset $c \in \mathbb{Z}$ from one-based convergence. -/
private lemma tendsto_add_int_of_tendsto_add_one {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) (c : ℤ) :
    Tendsto (fun k : ℕ ↦ f ((k : ℝ) + (c : ℝ))) atTop (𝓝 L) := by
  by_cases hc : 1 ≤ c
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hc)
    have hcomp := hf.comp (tendsto_add_atTop_nat d)
    refine hcomp.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    have hcd : (c : ℝ) = (d : ℝ) + 1 := by
      have : c = (d : ℤ) + 1 := by linarith
      exact_mod_cast this
    push_cast
    linarith
  · push Not at hc
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (by linarith : (0 : ℤ) ≤ 1 - c))
    have hshift : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + (c : ℝ))) atTop (𝓝 L) ↔
        Tendsto (fun k : ℕ ↦ f (((k + d : ℕ) : ℝ) + (c : ℝ))) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat d).symm
    rw [hshift]
    refine hf.congr fun k ↦ ?_
    congr 1
    have hcd : (d : ℝ) + (c : ℝ) = 1 := by
      have : (d : ℤ) + c = 1 := by linarith
      exact_mod_cast this
    push_cast
    linarith

/-- Integer evaluation of `contSumOne` for all $n \in \mathbb{Z}$ (positive, zero, and negative
via reflection). -/
theorem contSumOne_int_eq_sum {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L)) (n : ℤ)
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) :
    contSumOne f L (n : ℝ) =
      if 0 ≤ n then ∑ k ∈ Finset.Icc (1 : ℤ) n, f (k : ℝ)
      else -∑ k ∈ Finset.Icc (n + 1) 0, f (k : ℝ) := by
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hnat := contSumOne_nat_eq_sum hf (n := m) (by simpa using hsum)
    simp only [Int.cast_natCast] at hnat ⊢
    rw [hnat]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [sum_Icc_int_eq_sum_range (fun k : ℤ ↦ f (k : ℝ)) 1 (m : ℤ) (by omega)]
      have hlen : ((m : ℤ) - 1).toNat + 1 = m := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
  · push Not at hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn.le)
    have hnm : (n : ℝ) = -(m : ℝ) := by
      have : n = -(m : ℤ) := by linarith
      exact_mod_cast this
    have hrefl : contSumOne f L (n : ℝ) = -contSum f L (-(m : ℝ) + 1) 0 := by
      rw [contSumOne_def, contSum_def, hnm]
      have hr := contSum_reflection f L 1 (-(m : ℝ))
      rw [contSum_def, contSum_def] at hr
      convert hr using 2 <;> ring
    rw [hrefl]
    congr 1
    have hsum' : Summable
        (fun k : ℕ ↦ f ((k : ℝ) + (-(m : ℝ) + 1)) - f ((k : ℝ) + 1)) := by
      have hneg : Summable (fun k : ℕ ↦ -(f ((k : ℝ) + 1) - f ((k : ℝ) + (n : ℝ) + 1))) :=
        hsum.neg
      refine hneg.congr fun k ↦ ?_
      rw [hnm]
      ring
    have hlim : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f ((k : ℝ) + (-(m : ℝ) + 1)) - f ((k : ℝ) + 1)))
        atTop
        (𝓝 ((∑ k ∈ Finset.range m, f ((k : ℝ) + (-(m : ℝ) + 1))) - (m : ℝ) * L)) := by
      let g : ℝ → ℝ := fun t ↦ f (t - (m : ℝ))
      have hg : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + 1)) atTop (𝓝 L) := by
        have h1 : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + (1 - (m : ℤ) : ℤ))) atTop (𝓝 L) :=
          tendsto_add_int_of_tendsto_add_one hf (1 - (m : ℤ))
        refine h1.congr fun k ↦ ?_
        dsimp [g]
        push_cast
        ring_nf
      have hsub := tendsto_partialSum_sub_shift_nat hg m
      dsimp [g] at hsub
      have heq_sum : (∑ k ∈ Finset.range m, f ((k : ℝ) + 1 - (m : ℝ))) =
          ∑ k ∈ Finset.range m, f ((k : ℝ) + (-(m : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
      rw [heq_sum] at hsub
      refine hsub.congr fun N ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring_nf
    have htsum : (∑' k : ℕ, (f ((k : ℝ) + (-(m : ℝ) + 1)) - f ((k : ℝ) + 1))) =
        (∑ k ∈ Finset.range m, f ((k : ℝ) + (-(m : ℝ) + 1))) - (m : ℝ) * L :=
      (hsum'.hasSum_iff_tendsto_nat.mpr hlim).tsum_eq
    rw [contSum_def]
    have hlin : L * (0 - (-(m : ℝ) + 1) + 1) = (m : ℝ) * L := by ring
    have h0 : (∑' k : ℕ, (f ((k : ℝ) + (-(m : ℝ) + 1)) - f ((k : ℝ) + 0 + 1))) =
        (∑' k : ℕ, (f ((k : ℝ) + (-(m : ℝ) + 1)) - f ((k : ℝ) + 1))) := by
      refine tsum_congr fun k ↦ ?_
      ring_nf
    rw [hlin, h0, htsum, add_sub_cancel,
      sum_Icc_int_eq_sum_range (fun k : ℤ ↦ f (k : ℝ)) (n + 1) 0 (by linarith)]
    have hlen : (0 - (n + 1)).toNat + 1 = m := by
      have h0n : 0 - (n + 1) = (m : ℤ) - 1 := by linarith
      have hm1 : 1 ≤ m := by omega
      rw [h0n]
      omega
    rw [hlen]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    linarith

/-- Summability of shifted differences $f(k+1) - f(k+x+1)$ for an antitone function on $[a, \infty)$
converging along $k + 1$, proved by telescoping comparison with $\lceil x \rceil_+$. -/
theorem summable_sub_shift_of_antitone {f : ℝ → ℝ} {a L x : ℝ}
    (hf : AntitoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (ha1 : a ≤ 1) (hax : a ≤ x + 1) :
    Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + x + 1)) := by
  have hnat_sum :
      ∀ m : ℕ, Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (m : ℝ) + 1)) := by
    intro m
    have hnn : ∀ k : ℕ, 0 ≤ f ((k : ℝ) + 1) - f ((k : ℝ) + (m : ℝ) + 1) := by
      intro k
      have hk1 : (k : ℝ) + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkm : (k : ℝ) + (m : ℝ) + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
      exact sub_nonneg.mpr (hf hk1 hkm (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    exact ((hasSum_iff_tendsto_nat_of_nonneg hnn
      ((∑ k ∈ Finset.range m, f ((k : ℝ) + 1)) - (m : ℝ) * L)).mpr
      (tendsto_partialSum_sub_shift_nat hlim m)).summable
  by_cases hx : 0 ≤ x
  · set m : ℕ := ⌈x⌉₊
    have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hnat_sum m)
    · have hk1 : (k : ℝ) + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkx : (k : ℝ) + x + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_nonneg.mpr (hf hk1 hkx (by linarith))
    · have hkx : (k : ℝ) + x + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hkm : (k : ℝ) + (m : ℝ) + 1 ∈ Set.Ici a := by
        simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact sub_le_sub_left (hf hkx hkm (by linarith)) _
  · push Not at hx
    set m : ℕ := ⌈-x⌉₊
    have hxm : -x ≤ (m : ℝ) := Nat.le_ceil (-x)
    have hshift : Summable
        (fun k : ℕ ↦ f (((k + m : ℕ) : ℝ) + x + 1) - f (((k + m : ℕ) : ℝ) + 1)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hnat_sum m)
      · have hkx : ((k + m : ℕ) : ℝ) + x + 1 ∈ Set.Ici a := by
          simp only [Set.mem_Ici]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hk1 : ((k + m : ℕ) : ℝ) + 1 ∈ Set.Ici a := by
          simp only [Set.mem_Ici]; push_cast
          linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
        exact sub_nonneg.mpr (hf hkx hk1 (by linarith))
      · have hk1 : (k : ℝ) + 1 ∈ Set.Ici a := by
          simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hkx : ((k + m : ℕ) : ℝ) + x + 1 ∈ Set.Ici a := by
          simp only [Set.mem_Ici]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hle : f (((k + m : ℕ) : ℝ) + x + 1) ≤ f ((k : ℝ) + 1) :=
          hf hk1 hkx (by push_cast; linarith)
        have hge : f ((k : ℝ) + (m : ℝ) + 1) ≤ f (((k + m : ℕ) : ℝ) + 1) := by
          have heq : ((k + m : ℕ) : ℝ) + 1 = (k : ℝ) + (m : ℝ) + 1 := by push_cast; ring
          rw [heq]
        linarith
    have hbase : Summable (fun k : ℕ ↦ f ((k : ℝ) + x + 1) - f ((k : ℝ) + 1)) :=
      (summable_nat_add_iff m).mp hshift
    refine hbase.neg.congr fun k ↦ ?_
    ring

/-- Summability of shifted differences $f(k+1) - f(k+x+1)$ for a monotone increasing function on
$[a, \infty)$ converging along $k + 1$. -/
theorem summable_sub_shift_of_monotone {f : ℝ → ℝ} {a L x : ℝ}
    (hf : MonotoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (ha1 : a ≤ 1) (hax : a ≤ x + 1) :
    Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + x + 1)) := by
  have hneg := summable_sub_shift_of_antitone hf.neg hlim.neg ha1 hax
  refine hneg.neg.congr fun k ↦ ?_
  ring

/-- Helper: general summability of $f(k+y) - f(k+x+1)$ for antitone functions on $[a, \infty)$. -/
private lemma summable_sub_shift_general_of_antitone {f : ℝ → ℝ} {a L y x : ℝ}
    (hf : AntitoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (ha1 : a ≤ 1) (hay : a ≤ y) (hax : a ≤ x + 1) :
    Summable (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + x + 1)) := by
  have hx := summable_sub_shift_of_antitone hf hlim ha1 hax
  have hy := summable_sub_shift_of_antitone (x := y - 1) hf hlim ha1 (by linarith)
  refine (hx.sub hy).congr fun k ↦ ?_
  have harg : (k : ℝ) + (y - 1) + 1 = (k : ℝ) + y := by ring
  rw [harg]
  ring

/-- Floor–ceiling sandwich inequality for the zero-based shifted difference series of an antitone
function (`ref.tex:60`):
$\sum_{k=0}^\infty (f(k) - f(\lfloor x \rfloor + k)) \le \sum_{k=0}^\infty (f(k) - f(x + k)) \le
\sum_{k=0}^\infty (f(k) - f(\lceil x \rceil + k))$. -/
theorem tsum_antitone_sandwich {f : ℝ → ℝ} {a L x : ℝ}
    (hf : AntitoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (ha0 : a ≤ 0) (hx : a ≤ (⌊x⌋ : ℝ)) :
    (∑' k : ℕ, (f (k : ℝ) - f ((⌊x⌋ : ℝ) + (k : ℝ)))) ≤
        ∑' k : ℕ, (f (k : ℝ) - f (x + (k : ℝ))) ∧
      (∑' k : ℕ, (f (k : ℝ) - f (x + (k : ℝ)))) ≤
        ∑' k : ℕ, (f (k : ℝ) - f ((⌈x⌉ : ℝ) + (k : ℝ))) := by
  have ha1 : a ≤ 1 := by linarith
  have hfloor_le : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hceil_ge : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have hs1 : Summable (fun k : ℕ ↦ f (k : ℝ) - f ((⌊x⌋ : ℝ) + (k : ℝ))) := by
    refine (summable_sub_shift_general_of_antitone (y := 0) (x := (⌊x⌋ : ℝ) - 1)
      hf hlim ha1 (by linarith) (by linarith)).congr fun k ↦ ?_
    ring_nf
  have hs2 : Summable (fun k : ℕ ↦ f (k : ℝ) - f (x + (k : ℝ))) := by
    refine (summable_sub_shift_general_of_antitone (y := 0) (x := x - 1)
      hf hlim ha1 (by linarith) (by linarith)).congr fun k ↦ ?_
    ring_nf
  have hs3 : Summable (fun k : ℕ ↦ f (k : ℝ) - f ((⌈x⌉ : ℝ) + (k : ℝ))) := by
    refine (summable_sub_shift_general_of_antitone (y := 0) (x := (⌈x⌉ : ℝ) - 1)
      hf hlim ha1 (by linarith) (by linarith)).congr fun k ↦ ?_
    ring_nf
  refine ⟨hs1.tsum_le_tsum (fun k ↦ ?_) hs2, hs2.tsum_le_tsum (fun k ↦ ?_) hs3⟩
  · have h1 : (⌊x⌋ : ℝ) + (k : ℝ) ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : x + (k : ℝ) ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_le_sub_left (hf h1 h2 (by linarith)) _
  · have h2 : x + (k : ℝ) ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : (⌈x⌉ : ℝ) + (k : ℝ) ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_le_sub_left (hf h2 h3 (by linarith)) _

/-- Floor–ceiling sandwich inequality for `contSum` when $f$ is antitone on $[a, \infty)$ with
nonnegative asymptotic limit $0 \le L$ (`ref.tex:60`):
$\mathrm{contSum}(f, L, y, \lfloor x \rfloor) \le \mathrm{contSum}(f, L, y, x) \le
\mathrm{contSum}(f, L, y, \lceil x \rceil)$. -/
theorem contSum_antitone_sandwich {f : ℝ → ℝ} {a L y x : ℝ}
    (hf : AntitoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (hL : 0 ≤ L) (ha1 : a ≤ 1) (hy : a ≤ y) (hx : a ≤ (⌊x⌋ : ℝ) + 1) :
    contSum f L y (⌊x⌋ : ℝ) ≤ contSum f L y x ∧
      contSum f L y x ≤ contSum f L y (⌈x⌉ : ℝ) := by
  have hfloor_le : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hceil_ge : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have hs1 := summable_sub_shift_general_of_antitone (x := (⌊x⌋ : ℝ)) hf hlim ha1 hy hx
  have hs2 := summable_sub_shift_general_of_antitone (x := x) hf hlim ha1 hy (by linarith)
  have hs3 := summable_sub_shift_general_of_antitone (x := (⌈x⌉ : ℝ)) hf hlim ha1 hy (by linarith)
  rw [contSum_def, contSum_def, contSum_def]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left (by linarith) hL)
      (hs1.tsum_le_tsum (fun k ↦ ?_) hs2),
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) hL)
      (hs2.tsum_le_tsum (fun k ↦ ?_) hs3)⟩
  · have h1 : (k : ℝ) + (⌊x⌋ : ℝ) + 1 ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) + x + 1 ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_le_sub_left (hf h1 h2 (by linarith)) _
  · have h2 : (k : ℝ) + x + 1 ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : (k : ℝ) + (⌈x⌉ : ℝ) + 1 ∈ Set.Ici a := by
      simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_le_sub_left (hf h2 h3 (by linarith)) _

/-- Reversed floor–ceiling sandwich inequality for the zero-based shifted difference series of a
monotone increasing function (`ref.tex:61`). -/
theorem tsum_monotone_sandwich {f : ℝ → ℝ} {a L x : ℝ}
    (hf : MonotoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (ha0 : a ≤ 0) (hx : a ≤ (⌊x⌋ : ℝ)) :
    (∑' k : ℕ, (f (k : ℝ) - f ((⌈x⌉ : ℝ) + (k : ℝ)))) ≤
        ∑' k : ℕ, (f (k : ℝ) - f (x + (k : ℝ))) ∧
      (∑' k : ℕ, (f (k : ℝ) - f (x + (k : ℝ)))) ≤
        ∑' k : ℕ, (f (k : ℝ) - f ((⌊x⌋ : ℝ) + (k : ℝ))) := by
  obtain ⟨h1, h2⟩ := tsum_antitone_sandwich hf.neg hlim.neg ha0 hx
  have hneg_eq : ∀ u : ℝ,
      (∑' k : ℕ, (-f (k : ℝ) - -f (u + (k : ℝ)))) =
        -(∑' k : ℕ, (f (k : ℝ) - f (u + (k : ℝ)))) := by
    intro u
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    ring
  rw [hneg_eq, hneg_eq] at h1 h2
  exact ⟨neg_le_neg_iff.mp h2, neg_le_neg_iff.mp h1⟩

/-- Reversed floor–ceiling sandwich inequality for `contSum` when $f$ is monotone increasing on
$[a, \infty)$ with nonpositive asymptotic limit $L \le 0$ (`ref.tex:61`). -/
theorem contSum_monotone_sandwich {f : ℝ → ℝ} {a L y x : ℝ}
    (hf : MonotoneOn f (Set.Ici a))
    (hlim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (hL : L ≤ 0) (ha1 : a ≤ 1) (hy : a ≤ y) (hx : a ≤ (⌊x⌋ : ℝ) + 1) :
    contSum f L y (⌈x⌉ : ℝ) ≤ contSum f L y x ∧
      contSum f L y x ≤ contSum f L y (⌊x⌋ : ℝ) := by
  obtain ⟨h1, h2⟩ :=
    contSum_antitone_sandwich hf.neg hlim.neg (neg_nonneg.mpr hL) ha1 hy hx
  have hneg_eq : ∀ u : ℝ, contSum (fun t ↦ -f t) (-L) y u = -contSum f L y u := by
    intro u
    rw [contSum_def, contSum_def]
    have hts : (∑' k : ℕ, (-f ((k : ℝ) + y) - -f ((k : ℝ) + u + 1))) =
        -(∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + u + 1))) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      ring
    rw [hts]
    ring
  rw [hneg_eq, hneg_eq] at h1 h2
  exact ⟨neg_le_neg_iff.mp h2, neg_le_neg_iff.mp h1⟩

/-! ### Telescoping Observation and Alternating Monotone Decomposition (`ref.tex:63-65`) -/

/-- Partial sums of the $x = 1$ telescoping series (`ref.tex:63`):
$L + \sum_{k=0}^{N-1} (f(k) - f(k+1)) = L + f(0) - f(N) \to f(0)$ as $N \to \infty$
(without regrouping terms across parentheses, explaining why $L$ need not vanish). -/
theorem tendsto_partialSum_telescoping_zero {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f (k : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ L + ∑ k ∈ Finset.range N, (f (k : ℝ) - f ((k : ℝ) + 1)))
      atTop (𝓝 (f 0)) := by
  have hsub : Tendsto (fun N : ℕ ↦ L + (f 0 - f (N : ℝ))) atTop (𝓝 (L + (f 0 - L))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub hf)
  have hlim : L + (f 0 - L) = f 0 := by ring
  rw [hlim] at hsub
  refine hsub.congr fun N ↦ ?_
  have htel : (∑ k ∈ Finset.range N, (f (k : ℝ) - f ((k : ℝ) + 1))) = f 0 - f (N : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htel]

/-- Infinite-series $x = 1$ telescoping identity (`ref.tex:63`):
$L + \sum_{k=0}^\infty (f(k) - f(k+1)) = f(0)$ when $f(k) \to L$ and the difference series is
summable. -/
theorem contSum_telescoping_one {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f (k : ℝ)) atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ f (k : ℝ) - f ((k : ℝ) + 1))) :
    L + ∑' k : ℕ, (f (k : ℝ) - f ((k : ℝ) + 1)) = f 0 := by
  have hlim := tendsto_partialSum_telescoping_zero hf
  have hlim2 : Tendsto (fun N : ℕ ↦ L + ∑ k ∈ Finset.range N, (f (k : ℝ) - f ((k : ℝ) + 1)))
      atTop (𝓝 (L + ∑' k : ℕ, (f (k : ℝ) - f ((k : ℝ) + 1)))) :=
    tendsto_const_nhds.add hsum.tendsto_sum_tsum_nat
  exact tendsto_nhds_unique hlim2 hlim

/-- Unit evaluation $\mathrm{contSumOne}(f, L, 1) = f(1)$ when $f(k+1) \to L$ and
$f(k+1) - f(k+2)$ is summable. -/
theorem contSumOne_one {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + 2))) :
    contSumOne f L 1 = f 1 := by
  have hsum' : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (1 : ℕ) + 1)) := by
    refine hsum.congr fun k ↦ ?_
    push_cast
    ring_nf
  have h1 := contSumOne_nat_eq_sum hf hsum'
  simpa using h1

/-- Even–odd decomposition for alternating finite sums (`ref.tex:65`, with repaired one-based
lower limit $k = 1$ in the even sum):
$\sum_{k=1}^n \cos(\pi k) g(k) = \sum_{k=1}^{\lfloor n/2 \rfloor} g(2k) -
\sum_{k=1}^{\lfloor (n+1)/2 \rfloor} g(2k - 1)$. -/
theorem alternating_sum_even_odd (g : ℝ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, Real.cos (Real.pi * (k : ℝ)) * g (k : ℝ)) =
      (∑ k ∈ Finset.Icc 1 (n / 2), g ((2 * k : ℕ) : ℝ)) -
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), g ((2 * k - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem, ih]
    have hcos : Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (n + 1) := by
      rw [mul_comm]
      exact Real.cos_nat_mul_pi (n + 1)
    rw [hcos]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv1 : (m + m + 1) / 2 = m := by omega
      have hdiv2 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      have hdiv3 : (m + m) / 2 = m := by omega
      have hpow : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        have : m + m + 1 = 2 * m + 1 := by omega
        rw [this, pow_add, pow_mul]
        norm_num
      have hmem2 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hins2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdiv1, hdiv2, hdiv3, hpow, hins2, Finset.sum_insert hmem2]
      have hidx : (2 * (m + 1) - 1 : ℕ) = m + m + 1 := by omega
      rw [hidx]
      ring
    · have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hdiv2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      have hdiv3 : (2 * m + 1) / 2 = m := by omega
      have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, pow_mul]
        norm_num
      have hmem2 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hins2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdiv1, hdiv2, hdiv3, hpow]
      simp_rw [hins2, Finset.sum_insert hmem2]
      have hidx : (2 * (m + 1) : ℕ) = 2 * m + 1 + 1 := by omega
      rw [hidx]
      ring

/-- Helper: for a nonincreasing sequence $h : \mathbb{N} \to \mathbb{R}$ tending to $0$, the
consecutive alternating pairs $(-1)^m (h(2m) - h(2m+1))$ are unconditionally summable. -/
private lemma summable_paired_neg_one_pow_of_antitone {h : ℕ → ℝ}
    (hant : Antitone h) (hlim : Tendsto h atTop (𝓝 0)) :
    Summable
      (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) * h (2 * m) + (-1 : ℝ) ^ (2 * m + 1) * h (2 * m + 1)) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ h k := fun k ↦
    le_of_tendsto hlim ((eventually_ge_atTop k).mono fun _ hn ↦ hant hn)
  have hdiff_sum : Summable (fun m : ℕ ↦ h (2 * m) - h (2 * m + 1)) := by
    refine summable_of_sum_range_le (c := h 0) (fun m ↦ sub_nonneg.mpr (hant (by omega))) fun M ↦ ?_
    calc (∑ m ∈ Finset.range M, (h (2 * m) - h (2 * m + 1)))
        ≤ ∑ m ∈ Finset.range M, (h (2 * m) - h (2 * (m + 1))) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have : h (2 * (m + 1)) ≤ h (2 * m + 1) := hant (by omega)
          linarith
      _ = h 0 - h (2 * M) := by
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            ring
      _ ≤ h 0 := sub_le_self _ (hnonneg (2 * M))
  refine hdiff_sum.congr fun m ↦ ?_
  have hp1 : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hp2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, hp1]; norm_num
  rw [hp1, hp2]
  ring

/-- Helper: if consecutive pairs $a_{2m} + a_{2m+1}$ are summable and $a_k \to 0$, then the
ordinary partial sums $\sum_{k=0}^{N-1} a_k$ converge to $\sum_{m=0}^\infty (a_{2m} + a_{2m+1})$. -/
private lemma tendsto_partialSum_of_paired_summable {a : ℕ → ℝ}
    (hpair : Summable (fun m : ℕ ↦ a (2 * m) + a (2 * m + 1)))
    (hzero : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop
      (𝓝 (∑' m : ℕ, (a (2 * m) + a (2 * m + 1)))) := by
  have heven : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M), a k) atTop
      (𝓝 (∑' m : ℕ, (a (2 * m) + a (2 * m + 1)))) := by
    refine hpair.tendsto_sum_tsum_nat.congr fun M ↦ ?_
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
      rw [Finset.sum_range_succ, ih, hstep, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hodd : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (2 * M + 1), a k) atTop
      (𝓝 (∑' m : ℕ, (a (2 * m) + a (2 * m + 1)))) := by
    have h2m : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩
    have h1' : Tendsto (fun M : ℕ ↦ (∑ k ∈ Finset.range (2 * M), a k) + a (2 * M)) atTop
        (𝓝 ((∑' m : ℕ, (a (2 * m) + a (2 * m + 1))) + 0)) :=
      heven.add (hzero.comp h2m)
    rw [add_zero] at h1'
    refine h1'.congr fun M ↦ ?_
    rw [Finset.sum_range_succ]
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := heven ε hε
  obtain ⟨M₂, hM₂⟩ := hodd ε hε
  refine ⟨2 * max M₁ M₂, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have hM : M₁ ≤ M := by omega
    have h2 : M + M = 2 * M := by omega
    rw [h2]
    exact hM₁ M hM
  · have hM : M₂ ≤ M := by omega
    exact hM₂ M hM

/-- Summability of consecutive pairs $(2m, 2m+1)$ for the alternating shifted difference series
$\cos(\pi(k+1)) g(k+1) - \cos(\pi(k+x+1)) g(k+x+1)$ when $g$ is antitone on $[0, \infty)$
and $g(k) \to 0$ (`ref.tex:65`). -/
theorem summable_paired_alternating_sub_shift {g : ℝ → ℝ} {x : ℝ}
    (hg : AntitoneOn g (Set.Ici 0))
    (hlim : Tendsto (fun k : ℕ ↦ g (k : ℝ)) atTop (𝓝 0)) (hx : 0 ≤ x) :
    Summable (fun m : ℕ ↦
      (Real.cos (Real.pi * (((2 * m : ℕ) : ℝ) + 1)) * g (((2 * m : ℕ) : ℝ) + 1) -
        Real.cos (Real.pi * (((2 * m : ℕ) : ℝ) + x + 1)) * g (((2 * m : ℕ) : ℝ) + x + 1)) +
      (Real.cos (Real.pi * (((2 * m + 1 : ℕ) : ℝ) + 1)) * g (((2 * m + 1 : ℕ) : ℝ) + 1) -
        Real.cos (Real.pi * (((2 * m + 1 : ℕ) : ℝ) + x + 1)) *
          g (((2 * m + 1 : ℕ) : ℝ) + x + 1))) := by
  have hcos_eq : ∀ k : ℕ,
      Real.cos (Real.pi * ((k : ℝ) + 1)) * g ((k : ℝ) + 1) -
        Real.cos (Real.pi * ((k : ℝ) + x + 1)) * g ((k : ℝ) + x + 1) =
      -((-1 : ℝ) ^ k * g ((k : ℝ) + 1)) +
        Real.cos (Real.pi * x) * ((-1 : ℝ) ^ k * g ((k : ℝ) + x + 1)) := by
    intro k
    have hc1 : Real.cos (Real.pi * ((k : ℝ) + 1)) = -((-1 : ℝ) ^ k) := by
      have harg : Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.cos_nat_mul_pi, pow_succ]
      ring
    have hc2 : Real.cos (Real.pi * ((k : ℝ) + x + 1)) =
        -((-1 : ℝ) ^ k * Real.cos (Real.pi * x)) := by
      have harg : Real.pi * ((k : ℝ) + x + 1) =
          ((k + 1 : ℕ) : ℝ) * Real.pi - (-Real.pi * x) := by push_cast; ring
      rw [harg, Real.cos_nat_mul_pi_sub, pow_succ,
        show -Real.pi * x = -(Real.pi * x) by ring, Real.cos_neg]
      ring
    rw [hc1, hc2]
    ring
  have hant1 : Antitone (fun k : ℕ ↦ g ((k : ℝ) + 1)) := fun i j hij ↦
    hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) i])
      (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) j])
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim1 : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
    refine h1.congr fun k ↦ ?_
    push_cast; ring_nf
  have hant2 : Antitone (fun k : ℕ ↦ g ((k : ℝ) + x + 1)) := fun i j hij ↦
    hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) i])
      (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) j])
      (by have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij; linarith)
  have hlim2 : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + x + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim1
      (fun k ↦ ?_) (fun k ↦ ?_)
    · refine le_of_tendsto hlim1 ((eventually_ge_atTop (k + ⌈x⌉₊)).mono fun n hn ↦ ?_)
      have hkn : ((k + ⌈x⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hxm : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      push_cast at hkn
      exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    · exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith)
  have hs1 := (summable_paired_neg_one_pow_of_antitone hant1 hlim1).neg
  have hs2 := (summable_paired_neg_one_pow_of_antitone hant2 hlim2).const_smul
    (Real.cos (Real.pi * x))
  refine (hs1.add hs2).congr fun m ↦ ?_
  rw [hcos_eq (2 * m), hcos_eq (2 * m + 1)]
  simp only [smul_eq_mul]
  ring

/-- Convergence of the ordinary partial sums of the alternating shifted difference series
$\cos(\pi(k+1)) g(k+1) - \cos(\pi(k+x+1)) g(k+x+1)$ when $g$ is antitone on $[0, \infty)$
and $g(k) \to 0$ (`ref.tex:65`). -/
theorem tendsto_partialSum_alternating_sub_shift {g : ℝ → ℝ} {x : ℝ}
    (hg : AntitoneOn g (Set.Ici 0))
    (hlim : Tendsto (fun k : ℕ ↦ g (k : ℝ)) atTop (𝓝 0)) (hx : 0 ≤ x) :
    ∃ S : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (Real.cos (Real.pi * ((k : ℝ) + 1)) * g ((k : ℝ) + 1) -
          Real.cos (Real.pi * ((k : ℝ) + x + 1)) * g ((k : ℝ) + x + 1)))
      atTop (𝓝 S) := by
  refine ⟨_, tendsto_partialSum_of_paired_summable
    (summable_paired_alternating_sub_shift hg hlim hx) ?_⟩
  have hlim1 : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hlim
    refine h1.congr fun k ↦ ?_
    push_cast; ring_nf
  have hlim2 : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + x + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim1
      (fun k ↦ ?_) (fun k ↦ ?_)
    · refine le_of_tendsto hlim1 ((eventually_ge_atTop (k + ⌈x⌉₊)).mono fun n hn ↦ ?_)
      have hkn : ((k + ⌈x⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hxm : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      push_cast at hkn
      exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    · exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith)
  have hbnd : ∀ k : ℕ,
      ‖Real.cos (Real.pi * ((k : ℝ) + 1)) * g ((k : ℝ) + 1) -
        Real.cos (Real.pi * ((k : ℝ) + x + 1)) * g ((k : ℝ) + x + 1)‖ ≤
      g ((k : ℝ) + 1) + g ((k : ℝ) + x + 1) := by
    intro k
    have hg1 : 0 ≤ g ((k : ℝ) + 1) := by
      refine le_of_tendsto hlim1 ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    have hg2 : 0 ≤ g ((k : ℝ) + x + 1) := by
      refine le_of_tendsto hlim2 ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact hg (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Set.mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith)
    calc ‖Real.cos (Real.pi * ((k : ℝ) + 1)) * g ((k : ℝ) + 1) -
          Real.cos (Real.pi * ((k : ℝ) + x + 1)) * g ((k : ℝ) + x + 1)‖
        ≤ ‖Real.cos (Real.pi * ((k : ℝ) + 1)) * g ((k : ℝ) + 1)‖ +
            ‖Real.cos (Real.pi * ((k : ℝ) + x + 1)) * g ((k : ℝ) + x + 1)‖ := norm_sub_le _ _
      _ = |Real.cos (Real.pi * ((k : ℝ) + 1))| * g ((k : ℝ) + 1) +
            |Real.cos (Real.pi * ((k : ℝ) + x + 1))| * g ((k : ℝ) + x + 1) := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg hg1, abs_of_nonneg hg2]
      _ ≤ 1 * g ((k : ℝ) + 1) + 1 * g ((k : ℝ) + x + 1) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = g ((k : ℝ) + 1) + g ((k : ℝ) + x + 1) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim1.add hlim2) (fun _ ↦ norm_nonneg _) hbnd

/-! ### Section 2.2: General Formula (`ref.tex:67`) -/

/-- General formula (`ref.tex:67`):
$\mathrm{contSum}(f, L, y, x) = \mathrm{contSumOne}(f, L, x) - \mathrm{contSumOne}(f, L, y - 1)$
when both one-based shifted difference series are summable. -/
theorem contSum_eq_contSumOne_sub {f : ℝ → ℝ} {L y x : ℝ}
    (hx : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + x + 1)))
    (hy : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + y))) :
    contSum f L y x = contSumOne f L x - contSumOne f L (y - 1) := by
  have hy' : Summable (fun k : ℕ ↦ f ((k : ℝ) + 1) - f ((k : ℝ) + (y - 1) + 1)) := by
    refine hy.congr fun k ↦ ?_
    ring_nf
  have hsub := hx.tsum_sub hy'
  rw [contSum_def, contSumOne_def, contSumOne_def]
  have hts : (∑' k : ℕ,
      ((f ((k : ℝ) + 1) - f ((k : ℝ) + x + 1)) -
        (f ((k : ℝ) + 1) - f ((k : ℝ) + (y - 1) + 1)))) =
      ∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + x + 1)) := by
    refine tsum_congr fun k ↦ ?_
    ring_nf
  rw [hts] at hsub
  linarith

/-- Evaluation of `contSum` on an integer interval $[a, b]$ ($a \le b$):
$\mathrm{contSum}(f, L, a, b) = \sum_{k=a}^b f(k)$. -/
theorem contSum_int_interval {f : ℝ → ℝ} {L : ℝ} {a b : ℤ} (hab : a ≤ b)
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + (a : ℝ)) - f ((k : ℝ) + (b : ℝ) + 1))) :
    contSum f L (a : ℝ) (b : ℝ) = ∑ k ∈ Finset.Icc a b, f (k : ℝ) := by
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hba : (b : ℝ) = (a : ℝ) + (d : ℝ) := by
    have : b = a + (d : ℤ) := by linarith
    exact_mod_cast this
  let n : ℕ := d + 1
  let g : ℝ → ℝ := fun t ↦ f (t + (a : ℝ) - 1)
  have hg : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + 1)) atTop (𝓝 L) := by
    have ha := tendsto_add_int_of_tendsto_add_one hf a
    refine ha.congr fun k ↦ ?_
    dsimp [g]
    ring_nf
  have hsum_g : Summable (fun k : ℕ ↦ g ((k : ℝ) + 1) - g ((k : ℝ) + (n : ℝ) + 1)) := by
    refine hsum.congr fun k ↦ ?_
    dsimp [g, n]
    push_cast
    rw [hba]
    ring_nf
  have h1 := contSumOne_nat_eq_sum hg hsum_g
  have h2 : contSum f L (a : ℝ) (b : ℝ) = contSumOne g L (n : ℝ) := by
    rw [contSum_def, contSumOne_def]
    have hlin : L * ((b : ℝ) - (a : ℝ) + 1) = L * (n : ℝ) := by
      dsimp [n]; push_cast; rw [hba]; ring
    rw [hlin]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp [g, n]
    push_cast
    rw [hba]
    ring_nf
  rw [h2, h1, sum_Icc_int_eq_sum_range (fun k : ℤ ↦ f (k : ℝ)) a b hab]
  have hlen : (b - a).toNat + 1 = n := by
    dsimp [n]
    rw [hd, Int.toNat_natCast]
  rw [hlen]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [g]
  push_cast
  ring_nf

/-! ### Section 2.3: Product Formula (`ref.tex:71-79`) -/

/-- Product formula (`ref.tex:73, 79`): for $L > 0$ and strictly positive terms,
$\mathrm{contProd}(f, L, y, x) = \exp(\mathrm{contSum}(\log \circ f, \log L, y, x))$. -/
theorem contProd_eq_exp_contSum_log {f : ℝ → ℝ} {L y x : ℝ} (hL : 0 < L)
    (hf : ∀ k : ℕ, 0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + x + 1))
    (hsum : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + x + 1)))) :
    contProd f L y x = Real.exp (contSum (Real.log ∘ f) (Real.log L) y x) := by
  let u : ℕ → ℝ := fun k ↦ f ((k : ℝ) + y) / f ((k : ℝ) + x + 1)
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ div_pos (hf k).1 (hf k).2
  have hlog_u : (fun k : ℕ ↦ Real.log (u k)) =
      fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + x + 1)) := by
    ext k
    exact Real.log_div (hf k).1.ne' (hf k).2.ne'
  have hsum_u : Summable (fun k : ℕ ↦ Real.log (u k)) := by
    rw [hlog_u]
    exact hsum
  have hprod : HasProd u (Real.exp (∑' k : ℕ, Real.log (u k))) :=
    Real.hasProd_of_hasSum_log hu_pos hsum_u.hasSum
  rw [contProd_def, contSum_def, Real.rpow_def_of_pos hL, hprod.tprod_eq, ← Real.exp_add, hlog_u]
  simp only [Function.comp_apply]

/-- Evaluation of `contProd` on an integer interval $[a, b]$ ($a \le b$):
$\mathrm{contProd}(f, L, a, b) = \prod_{k=a}^b f(k)$. -/
theorem contProd_int_interval {f : ℝ → ℝ} {L : ℝ} {a b : ℤ} (hab : a ≤ b) (hL : 0 < L)
    (hf_pos : ∀ k : ℤ, a ≤ k → 0 < f (k : ℝ))
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 L))
    (hsum : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + (a : ℝ))) - Real.log (f ((k : ℝ) + (b : ℝ) + 1)))) :
    contProd f L (a : ℝ) (b : ℝ) = ∏ k ∈ Finset.Icc a b, f (k : ℝ) := by
  have hpos_pair : ∀ k : ℕ, 0 < f ((k : ℝ) + (a : ℝ)) ∧ 0 < f ((k : ℝ) + (b : ℝ) + 1) := by
    intro k
    refine ⟨?_, ?_⟩
    · have hcast : ((a + (k : ℤ) : ℤ) : ℝ) = (k : ℝ) + (a : ℝ) := by push_cast; ring
      rw [← hcast]
      exact hf_pos (a + (k : ℤ)) (by omega)
    · have hcast : ((b + 1 + (k : ℤ) : ℤ) : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      exact hf_pos (b + 1 + (k : ℤ)) (by omega)
  have hlog_lim : Tendsto (fun k : ℕ ↦ (Real.log ∘ f) ((k : ℝ) + 1)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hf
  rw [contProd_eq_exp_contSum_log hL hpos_pair hsum, contSum_int_interval hab hlog_lim hsum,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact Real.exp_log (hf_pos k hk.1)

/-- Helper: $t \mapsto (1 + 1/t)^t$ is monotone increasing on $[1, \infty)$ (by weighted AM–GM). -/
private lemma monotoneOn_one_add_inv_rpow :
    MonotoneOn (fun t : ℝ ↦ (1 + 1 / t) ^ t) (Set.Ici 1) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hr0 : 0 ≤ s / t := div_nonneg hs0.le ht0.le
  have hr1 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht0).mpr hst)
  have hw : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hr1 hr0
    zero_le_one (by positivity : (0 : ℝ) ≤ 1 + 1 / s) hw
  have hlhs : (1 : ℝ) ^ (1 - s / t) * (1 + 1 / s) ^ (s / t) = (1 + 1 / s) ^ (s / t) := by
    rw [Real.one_rpow, one_mul]
  have hrhs : (1 - s / t) * 1 + (s / t) * (1 + 1 / s) = 1 + 1 / t := by
    field_simp [hs0.ne', ht0.ne']
    ring
  rw [hlhs, hrhs] at hamgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hamgm ht0.le
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ ht0.ne'] at hpow
  exact hpow

/-- Helper: $(1 + 1 / (k + 1))^{k + 1} \to e$ as $k \to \infty$ (via $1 + u \le e^u$). -/
private lemma tendsto_one_add_inv_rpow_exp :
    Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) ^ ((k : ℝ) + 1)) atTop (𝓝 (Real.exp 1)) := by
  have hlower_lim : Tendsto (fun k : ℕ ↦ Real.exp (((k : ℝ) + 1) / ((k : ℝ) + 2)))
      atTop (𝓝 (Real.exp 1)) := by
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    have hshift : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring_nf
    have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hshift
    rw [sub_zero] at h1
    refine h1.congr fun k ↦ ?_
    have hk2 : (k : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp [hk2]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_lim tendsto_const_nhds
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk1 : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : 0 < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      field_simp [hk2.ne']
      ring
    have hexp_neg : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ Real.exp (-1 / ((k : ℝ) + 2)) := by
      have h0 := Real.add_one_le_exp (-1 / ((k : ℝ) + 2))
      linarith [show (-1 / ((k : ℝ) + 2)) + 1 = 1 - 1 / ((k : ℝ) + 2) by ring]
    have hinv : (Real.exp (-1 / ((k : ℝ) + 2)))⁻¹ ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2))⁻¹ :=
      inv_anti₀ (div_pos hk1 hk2) hexp_neg
    rw [← Real.exp_neg, neg_div, neg_neg, inv_div] at hinv
    have hfrac : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']
      ring
    rw [hfrac] at hinv
    have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hinv hk1.le
    rw [← Real.exp_mul] at hpow
    have hmul : 1 / ((k : ℝ) + 2) * ((k : ℝ) + 1) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by ring
    rwa [hmul] at hpow
  · have hk1 : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hexp_pos : 1 + 1 / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (1 / ((k : ℝ) + 1))]
    have hpow := Real.rpow_le_rpow (by positivity) hexp_pos hk1.le
    rw [← Real.exp_mul, one_div_mul_cancel hk1.ne'] at hpow
    exact hpow

/-- Example identity (`ref.tex:77`): applying the product formula to $f(t) = (1 + 1/t)^t$ with
$L = e$ and $x = n \in \mathbb{N}$ yields
$e^n = \dfrac{\prod_{k=1}^n (1 + 1/k)^k}
{\prod_{k=0}^\infty \frac{(1 + 1/(k+1))^{k+1}}{(1 + 1/(k+n+1))^{k+n+1}}}$. -/
theorem contProdOne_example_one_add_inv_pow (n : ℕ) :
    Real.exp (n : ℝ) =
      (∏ k ∈ Finset.Icc 1 n, (1 + 1 / (k : ℝ)) ^ (k : ℝ)) /
        ∏' k : ℕ,
          (((1 + 1 / ((k : ℝ) + 1)) ^ ((k : ℝ) + 1)) /
            ((1 + 1 / ((k : ℝ) + (n : ℝ) + 1)) ^ ((k : ℝ) + (n : ℝ) + 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (fun k : ℕ ↦
        (((1 + 1 / ((k : ℝ) + 1)) ^ ((k : ℝ) + 1)) /
          ((1 + 1 / ((k : ℝ) + 1)) ^ ((k : ℝ) + 1)))) = fun _ ↦ 1 := by
      ext k
      exact div_self (Real.rpow_pos_of_pos (by positivity) _).ne'
    simp only [Nat.cast_zero, add_zero, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)),
      Finset.prod_empty, Real.exp_zero, h1, tprod_one, div_one]
  · let f : ℝ → ℝ := fun t ↦ (1 + 1 / t) ^ t
    have hf_pos_of_pos : ∀ t : ℝ, 0 < t → 0 < f t := fun t ht ↦
      Real.rpow_pos_of_pos (by positivity) t
    have hf_lim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 (Real.exp 1)) :=
      tendsto_one_add_inv_rpow_exp
    have hlog_mono : MonotoneOn (Real.log ∘ f) (Set.Ici 1) := fun s hs t ht hst ↦
      Real.log_le_log (hf_pos_of_pos s (by simp only [Set.mem_Ici] at hs; linarith))
        (monotoneOn_one_add_inv_rpow hs ht hst)
    have hlog_lim : Tendsto (fun k : ℕ ↦ (Real.log ∘ f) ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 := (Real.continuousAt_log (Real.exp_pos 1).ne').tendsto.comp hf_lim
      rwa [Real.log_exp] at h1
    have hsum : Summable
        (fun k : ℕ ↦ Real.log (f ((k : ℝ) + 1)) - Real.log (f ((k : ℝ) + (n : ℝ) + 1))) :=
      summable_sub_shift_of_monotone (a := 1) hlog_mono hlog_lim le_rfl
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos_pair : ∀ k : ℕ, 0 < f ((k : ℝ) + 1) ∧ 0 < f ((k : ℝ) + (n : ℝ) + 1) := fun k ↦
      ⟨hf_pos_of_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) k]),
        hf_pos_of_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n])⟩
    have hprod_pos :
        0 < ∏' k : ℕ, (f ((k : ℝ) + 1) / f ((k : ℝ) + (n : ℝ) + 1)) := by
      have hhp : HasProd (fun k : ℕ ↦ f ((k : ℝ) + 1) / f ((k : ℝ) + (n : ℝ) + 1))
          (Real.exp (∑' k : ℕ, Real.log (f ((k : ℝ) + 1) / f ((k : ℝ) + (n : ℝ) + 1)))) :=
        Real.hasProd_of_hasSum_log (fun k ↦ div_pos (hpos_pair k).1 (hpos_pair k).2)
          (hsum.congr fun k ↦ (Real.log_div (hpos_pair k).1.ne' (hpos_pair k).2.ne').symm).hasSum
      rw [hhp.tprod_eq]
      exact Real.exp_pos _
    have hint : contProdOne f (Real.exp 1) (n : ℝ) =
        ∏ k ∈ Finset.Icc 1 n, (1 + 1 / (k : ℝ)) ^ (k : ℝ) := by
      have h1 := contProd_int_interval (a := 1) (b := (n : ℤ))
        (by exact_mod_cast hn) (Real.exp_pos 1)
        (fun k hk ↦ hf_pos_of_pos (k : ℝ) (by exact_mod_cast (show (1 : ℤ) ≤ k by linarith)))
        hf_lim (by simpa using hsum)
      have hdef : contProdOne f (Real.exp 1) (n : ℝ) = contProd f (Real.exp 1) 1 (n : ℝ) := by
        rw [contProdOne_def, contProd_def]
        simp only [sub_add_cancel]
      have hcast1 : ((1 : ℤ) : ℝ) = 1 := Int.cast_one
      have hcastn : (((n : ℤ) : ℝ)) = (n : ℝ) := Int.cast_natCast n
      rw [hcast1, hcastn] at h1
      rw [hdef, h1, prod_Icc_int_eq_prod_range (fun k : ℤ ↦ f (k : ℝ)) 1 (n : ℤ)
        (by exact_mod_cast hn)]
      have hlen : ((n : ℤ) - 1).toNat + 1 = n := by omega
      rw [hlen]
      symm
      refine Finset.prod_nbij (fun k : ℕ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨j + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcast : ((1 + ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
          have : (1 + ((k - 1 : ℕ) : ℤ) : ℤ) = (k : ℤ) := by omega
          exact_mod_cast this
        dsimp [f]
        rw [hcast]
    rw [contProdOne_def, Real.exp_one_rpow] at hint
    exact (eq_div_iff hprod_pos.ne').mpr hint

/-- Divergence of the shifted product when $L = 0$ (`ref.tex:75`): if $f(t) > 0$ for all $t > 0$
and $f(k+1) \to 0$, then for every integer $n \ge 1$ the partial products
$\prod_{k=0}^{N-1} \frac{f(k+1)}{f(k+n+1)}$ diverge to $+\infty$ as $N \to \infty$. -/
theorem tendsto_partialProd_atTop_of_tendsto_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t)
    (hf_lim : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + 1)) atTop (𝓝 0))
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (f ((k : ℝ) + 1) / f ((k : ℝ) + (n : ℝ) + 1)))
      atTop atTop := by
  let C : ℝ := ∏ k ∈ Finset.range n, f ((k : ℝ) + 1)
  have hC : 0 < C := Finset.prod_pos fun k _ ↦
    hf_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let D : ℕ → ℝ := fun N ↦ ∏ j ∈ Finset.range n, f (((N + j : ℕ) : ℝ) + 1)
  have hD_pos : ∀ N : ℕ, 0 < D N := fun N ↦ Finset.prod_pos fun j _ ↦
    hf_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) (N + j)])
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    have h_ev : ∀ᶠ N : ℕ in atTop, D N ≤ f ((N : ℝ) + 1) := by
      have hall : ∀ j ∈ Finset.range n, ∀ᶠ N : ℕ in atTop, f (((N + j : ℕ) : ℝ) + 1) ≤ 1 := by
        intro j _
        exact (hf_lim.comp (tendsto_add_atTop_nat j)).eventually (gt_mem_nhds zero_lt_one) |>.mono
          fun _ h ↦ h.le
      filter_upwards [(eventually_all_finset (Finset.range n)).mpr hall] with N hN
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
      have hn' : n = m + 1 := by omega
      dsimp [D]
      rw [hn', Finset.prod_range_succ']
      have hle : ∀ x ∈ Finset.range m, f (((N + (x + 1) : ℕ) : ℝ) + 1) ≤ 1 := fun x hx ↦
        hN (x + 1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
      have hprod_le : (∏ x ∈ Finset.range m, f (((N + (x + 1) : ℕ) : ℝ) + 1)) ≤ 1 := by
        clear hm hn' hN
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.prod_range_succ]
          have h1 : (∏ x ∈ Finset.range m, f (((N + (x + 1) : ℕ) : ℝ) + 1)) ≤ 1 :=
            ihm fun x hx ↦ hle x (Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          have h2 : f (((N + (m + 1) : ℕ) : ℝ) + 1) ≤ 1 :=
            hle m (Finset.mem_range.mpr (by omega))
          have hpos : 0 ≤ f (((N + (m + 1) : ℕ) : ℝ) + 1) :=
            (hf_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) (N + (m + 1))])).le
          nlinarith
      have h0_pos : 0 ≤ f (((N + 0 : ℕ) : ℝ) + 1) :=
        (hf_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) (N + 0)])).le
      calc (∏ x ∈ Finset.range m, f (((N + (x + 1) : ℕ) : ℝ) + 1)) * f (((N + 0 : ℕ) : ℝ) + 1)
          ≤ 1 * f (((N + 0 : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_right hprod_le h0_pos
        _ = f ((N : ℝ) + 1) := by simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_lim
      (Filter.Eventually.of_forall fun N ↦ (hD_pos N).le) h_ev
  have hD_nhdsGT : Tendsto D atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within D hD_lim
      (Filter.Eventually.of_forall hD_pos)
  have hinv : Tendsto (fun N : ℕ ↦ C * (D N)⁻¹) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hC (tendsto_inv_nhdsGT_zero.comp hD_nhdsGT)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have htel :
      (∏ k ∈ Finset.range (n + m), (f ((k : ℝ) + 1) / f ((k : ℝ) + (n : ℝ) + 1))) =
        C * (D (n + m))⁻¹ := by
    rw [Finset.prod_div_distrib, Finset.prod_range_add (fun k ↦ f ((k : ℝ) + 1)) n m,
      Nat.add_comm n m, Finset.prod_range_add (fun k ↦ f ((k : ℝ) + (n : ℝ) + 1)) m n]
    have hmid : (∏ x ∈ Finset.range m, f (((n + x : ℕ) : ℝ) + 1)) =
        ∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      push_cast; ring_nf
    have htail : (∏ j ∈ Finset.range n, f (((m + j : ℕ) : ℝ) + (n : ℝ) + 1)) = D (m + n) := by
      dsimp [D]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring_nf
    have hmid_ne : (∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1)) ≠ 0 :=
      (Finset.prod_pos fun x _ ↦
        hf_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) n])).ne'
    rw [hmid, htail, div_eq_mul_inv, mul_inv]
    calc ((∏ x ∈ Finset.range n, f ((x : ℝ) + 1)) *
            ∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1)) *
          ((∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1))⁻¹ * (D (m + n))⁻¹)
        = (C * ((∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1)) *
            (∏ x ∈ Finset.range m, f ((x : ℝ) + (n : ℝ) + 1))⁻¹)) * (D (m + n))⁻¹ := by
          dsimp [C]; ring
      _ = C * (D (m + n))⁻¹ := by rw [mul_inv_cancel₀ hmid_ne, mul_one]
  exact htel.symm

/-! ### Section 3.1: Fundamental Algebraic Properties (`ref.tex:81-83`) -/

/-- Unit-interval evaluation for `contSum`: $\mathrm{contSum}(f, L, y, y) = f(y)$ when
$f(k+y) \to L$ and $f(k+y) - f(k+y+1)$ is summable. -/
theorem contSum_self {f : ℝ → ℝ} {L y : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + y)) atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + y + 1))) :
    contSum f L y y = f y := by
  let g : ℝ → ℝ := fun t ↦ f (t + y - 1)
  have hg : Tendsto (fun k : ℕ ↦ g ((k : ℝ) + 1)) atTop (𝓝 L) := by
    refine hf.congr fun k ↦ ?_
    dsimp [g]; ring_nf
  have hsum_g : Summable (fun k : ℕ ↦ g ((k : ℝ) + 1) - g ((k : ℝ) + 2)) := by
    refine hsum.congr fun k ↦ ?_
    dsimp [g]; ring_nf
  have h1 := contSumOne_one hg hsum_g
  rw [contSumOne_def] at h1
  rw [contSum_def]
  have harg : (1 : ℝ) + y - 1 = y := by ring
  dsimp [g] at h1
  rw [harg] at h1
  have hts : (∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + y + 1))) =
      ∑' k : ℕ, (f ((k : ℝ) + 1 + y - 1) - f ((k : ℝ) + 1 + 1 + y - 1)) := by
    refine tsum_congr fun k ↦ ?_
    ring_nf
  rw [hts]
  linarith

/-- Arbitrary-cutpoint Chasles splitting for `contSum` (`ref.tex:82`):
$\mathrm{contSum}(f, L, y, x) = \mathrm{contSum}(f, L, y, c) + \mathrm{contSum}(f, L, c + 1, x)$
for any $c \in \mathbb{R}$ when both sub-series are summable. -/
theorem contSum_split {f : ℝ → ℝ} {L y c x : ℝ}
    (h1 : Summable (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + c + 1)))
    (h2 : Summable (fun k : ℕ ↦ f ((k : ℝ) + (c + 1)) - f ((k : ℝ) + x + 1))) :
    contSum f L y x = contSum f L y c + contSum f L (c + 1) x := by
  have hadd := h1.tsum_add h2
  rw [contSum_def, contSum_def, contSum_def]
  have hts : (∑' k : ℕ,
      ((f ((k : ℝ) + y) - f ((k : ℝ) + c + 1)) +
        (f ((k : ℝ) + (c + 1)) - f ((k : ℝ) + x + 1)))) =
      ∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + x + 1)) := by
    refine tsum_congr fun k ↦ ?_
    have heq : (k : ℝ) + (c + 1) = (k : ℝ) + c + 1 := by ring
    rw [heq]
    ring
  rw [hts] at hadd
  linarith

/-- Left recurrence for `contSum` (`ref.tex:82`):
$\mathrm{contSum}(f, L, y, x) = f(y) + \mathrm{contSum}(f, L, y + 1, x)$. -/
theorem contSum_recurrence_left {f : ℝ → ℝ} {L y x : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + y)) atTop (𝓝 L))
    (h1 : Summable (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + y + 1)))
    (h2 : Summable (fun k : ℕ ↦ f ((k : ℝ) + (y + 1)) - f ((k : ℝ) + x + 1))) :
    contSum f L y x = f y + contSum f L (y + 1) x := by
  rw [contSum_split (c := y) h1 h2, contSum_self hf h1]

/-- Right recurrence for `contSum` (`ref.tex:82`):
$\mathrm{contSum}(f, L, y, x) = f(x) + \mathrm{contSum}(f, L, y, x - 1)$. -/
theorem contSum_recurrence_right {f : ℝ → ℝ} {L y x : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + x)) atTop (𝓝 L))
    (h1 : Summable (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + (x - 1) + 1)))
    (h2 : Summable (fun k : ℕ ↦ f ((k : ℝ) + x) - f ((k : ℝ) + x + 1))) :
    contSum f L y x = f x + contSum f L y (x - 1) := by
  have h2' : Summable (fun k : ℕ ↦ f ((k : ℝ) + (x - 1 + 1)) - f ((k : ℝ) + x + 1)) := by
    refine h2.congr fun k ↦ ?_
    ring_nf
  rw [contSum_split (c := x - 1) h1 h2']
  have hself : contSum f L (x - 1 + 1) x = f x := by
    have hx : x - 1 + 1 = x := by ring
    rw [hx]
    exact contSum_self hf h2
  rw [hself]
  ring

/-- Unit-interval evaluation for `contProd`: $\mathrm{contProd}(f, L, y, y) = f(y)$. -/
theorem contProd_self {f : ℝ → ℝ} {L y : ℝ} (hL : 0 < L)
    (hf_pos : ∀ k : ℕ, 0 < f ((k : ℝ) + y))
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + y)) atTop (𝓝 L))
    (hsum : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + y + 1)))) :
    contProd f L y y = f y := by
  have hlog_lim :
      Tendsto (fun k : ℕ ↦ (Real.log ∘ f) ((k : ℝ) + y)) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hf
  have hpos_pair : ∀ k : ℕ, 0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + y + 1) := by
    intro k
    refine ⟨hf_pos k, ?_⟩
    convert hf_pos (k + 1) using 2
    push_cast
    ring
  rw [contProd_eq_exp_contSum_log hL hpos_pair hsum, contSum_self hlog_lim hsum]
  exact Real.exp_log (by simpa using hf_pos 0)

/-- Arbitrary-cutpoint Chasles splitting for `contProd` (`ref.tex:82`):
$\mathrm{contProd}(f, L, y, x) =
\mathrm{contProd}(f, L, y, c) \cdot \mathrm{contProd}(f, L, c + 1, x)$
for any $c \in \mathbb{R}$. -/
theorem contProd_split {f : ℝ → ℝ} {L y c x : ℝ} (hL : 0 < L)
    (hf_pos : ∀ k : ℕ,
      0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + c + 1) ∧
        0 < f ((k : ℝ) + (c + 1)) ∧ 0 < f ((k : ℝ) + x + 1))
    (h1 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + c + 1))))
    (h2 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + (c + 1))) - Real.log (f ((k : ℝ) + x + 1)))) :
    contProd f L y x = contProd f L y c * contProd f L (c + 1) x := by
  have hsum_all : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + x + 1))) := by
    refine (h1.add h2).congr fun k ↦ ?_
    have heq : (k : ℝ) + (c + 1) = (k : ℝ) + c + 1 := by ring
    rw [heq]; ring
  have hP0 := contProd_eq_exp_contSum_log hL (fun k ↦ ⟨(hf_pos k).1, (hf_pos k).2.2.2⟩) hsum_all
  have hP1 := contProd_eq_exp_contSum_log hL (fun k ↦ ⟨(hf_pos k).1, (hf_pos k).2.1⟩) h1
  have hP2 := contProd_eq_exp_contSum_log hL (fun k ↦ ⟨(hf_pos k).2.2.1, (hf_pos k).2.2.2⟩) h2
  have hsplit := contSum_split (f := Real.log ∘ f) (L := Real.log L) h1 h2
  rw [hP0, hP1, hP2, ← Real.exp_add, hsplit]

/-- Left recurrence for `contProd` (`ref.tex:82`):
$\mathrm{contProd}(f, L, y, x) = f(y) \cdot \mathrm{contProd}(f, L, y + 1, x)$. -/
theorem contProd_recurrence_left {f : ℝ → ℝ} {L y x : ℝ} (hL : 0 < L)
    (hf_pos : ∀ k : ℕ,
      0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + (y + 1)) ∧ 0 < f ((k : ℝ) + x + 1))
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + y)) atTop (𝓝 L))
    (h1 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + y + 1))))
    (h2 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + (y + 1))) - Real.log (f ((k : ℝ) + x + 1)))) :
    contProd f L y x = f y * contProd f L (y + 1) x := by
  have hf_pos' : ∀ k : ℕ,
      0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + y + 1) ∧
        0 < f ((k : ℝ) + (y + 1)) ∧ 0 < f ((k : ℝ) + x + 1) := by
    intro k
    have heq : (k : ℝ) + y + 1 = (k : ℝ) + (y + 1) := by ring
    exact ⟨(hf_pos k).1, heq ▸ (hf_pos k).2.1, (hf_pos k).2.1, (hf_pos k).2.2⟩
  rw [contProd_split (c := y) hL hf_pos' h1 h2,
    contProd_self hL (fun k ↦ (hf_pos k).1) hf h1]

/-- Right recurrence for `contProd` (`ref.tex:82`):
$\mathrm{contProd}(f, L, y, x) = f(x) \cdot \mathrm{contProd}(f, L, y, x - 1)$. -/
theorem contProd_recurrence_right {f : ℝ → ℝ} {L y x : ℝ} (hL : 0 < L)
    (hf_pos : ∀ k : ℕ,
      0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + x) ∧ 0 < f ((k : ℝ) + x + 1))
    (hf : Tendsto (fun k : ℕ ↦ f ((k : ℝ) + x)) atTop (𝓝 L))
    (h1 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + y)) - Real.log (f ((k : ℝ) + (x - 1) + 1))))
    (h2 : Summable
      (fun k : ℕ ↦ Real.log (f ((k : ℝ) + x)) - Real.log (f ((k : ℝ) + x + 1)))) :
    contProd f L y x = f x * contProd f L y (x - 1) := by
  have hf_pos' : ∀ k : ℕ,
      0 < f ((k : ℝ) + y) ∧ 0 < f ((k : ℝ) + (x - 1) + 1) ∧
        0 < f ((k : ℝ) + (x - 1 + 1)) ∧ 0 < f ((k : ℝ) + x + 1) := by
    intro k
    have heq1 : (k : ℝ) + (x - 1) + 1 = (k : ℝ) + x := by ring
    have heq2 : (k : ℝ) + (x - 1 + 1) = (k : ℝ) + x := by ring
    exact ⟨(hf_pos k).1, heq1 ▸ (hf_pos k).2.1, heq2 ▸ (hf_pos k).2.1, (hf_pos k).2.2⟩
  have h2' : Summable
      (fun k : ℕ ↦
        Real.log (f ((k : ℝ) + (x - 1 + 1))) - Real.log (f ((k : ℝ) + x + 1))) := by
    refine h2.congr fun k ↦ ?_
    ring_nf
  rw [contProd_split (c := x - 1) hL hf_pos' h1 h2']
  have hself : contProd f L (x - 1 + 1) x = f x := by
    have hx : x - 1 + 1 = x := by ring
    rw [hx]
    exact contProd_self hL (fun k ↦ (hf_pos k).2.1) hf h2
  rw [hself]
  ring

end Papers.arxiv_2402_03372
