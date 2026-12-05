module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20982.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Critical Probability for the 2-Neighbor Bootstrap Process on `Q_{n,k}`

This module establishes the asymptotic critical probability for 2-neighbor bootstrap percolation
on the generalized Hamming cube $Q_{n,k}$ ($k \ge 2$), proved under standard Lean axioms:

* `second_moment_asymptotic`: second-moment concentration lemma, showing that if $X_n \in
  \mathbb{N}$ satisfies $\mathbb{E} X_n \to \infty$
  and $\mathrm{Var}(X_n) = o((\mathbb{E} X_n)^2)$, then $\mathbb{P}(X_n = 0) \to 0$ and
  $\mathbb{P}(\frac{1}{2}\mathbb{E} X_n \le X_n \le \frac{3}{2}\mathbb{E} X_n) \to 1$.
* `Papers.arxiv_2412_20982.isNeighborPercolating_two_iff_exists_dist_le`: structural
  characterization of 2-neighbor percolating sets in $Q_{n,k}$ ($k \ge 2$, $n \ge 1$) as sets
  containing two distinct vertices at Hamming distance at most $2k$.
* `Papers.arxiv_2412_20982.lemma_critProb_two`: tight threshold
  bounds $\omega(n)^{-1} 2^{-n/2} n^{-k} \le p_c(Q_{n,k}, 2) \le \omega(n) 2^{-n/2} n^{-k}$ for
  any function $\omega(n) \to \infty$.

## Source correspondence

Corresponds to `\label{lemma15}` (`main.tex`, L319–324) and
`\label{lemma:r=2}` (L407–501) of `arXiv:2412.20982v4` ("Bootstrap percolation on a generalized
Hamming cube", Fengxing Zhu).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20982

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Topology

/-! ### Second-moment concentration lemma -/

/-- Second-moment concentration for sequences of nonnegative integer-valued random variables
with diverging expectation and subquadratic variance. -/
theorem second_moment_asymptotic {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → ℕ) (hLp : ∀ n, MemLp (fun ω ↦ (X n ω : ℝ)) 2 (μ n))
    (hmean : Tendsto (fun n ↦ ∫ ω, (X n ω : ℝ) ∂μ n) atTop atTop)
    (hvar : (fun n ↦ Var[fun ω ↦ (X n ω : ℝ); μ n]) =o[atTop]
      fun n ↦ (∫ ω, (X n ω : ℝ) ∂μ n) ^ 2) :
    Tendsto (fun n ↦ (μ n).real {ω | X n ω = 0}) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (μ n).real {ω |
        (∫ x, (X n x : ℝ) ∂μ n) / 2 ≤ (X n ω : ℝ) ∧
        (X n ω : ℝ) ≤ 3 / 2 * (∫ x, (X n x : ℝ) ∂μ n)}) atTop (nhds 1) := by
  let Z : ∀ n, Ω n → ℝ := fun n ω ↦ (X n ω : ℝ)
  let m : ℕ → ℝ := fun n ↦ ∫ ω, Z n ω ∂μ n
  have hratio : Tendsto (fun n ↦ Var[Z n; μ n] / m n ^ 2) atTop (nhds 0) :=
    hvar.tendsto_div_nhds_zero
  have hpos : ∀ᶠ n in atTop, 0 < m n := hmean.eventually (eventually_gt_atTop 0)
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio
      (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hpos] with n hn
    have hset : {ω | X n ω = 0} = {ω | Z n ω = 0} := by
      ext ω
      simp [Z]
    rw [hset]
    exact ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq
      (hLp n) (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hn
  · have hlow : Tendsto (fun n ↦ 1 - 4 * (Var[Z n; μ n] / m n ^ 2)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one)
    filter_upwards [hpos] with n hn
    let S : Set (Ω n) := {ω | m n / 2 ≤ Z n ω ∧ Z n ω ≤ 3 / 2 * m n}
    let E : Set (Ω n) := {ω | m n / 2 ≤ |Z n ω - m n|}
    have hcompl_sub : Sᶜ ⊆ E := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, S] at hω
      simp only [Set.mem_ofPred_eq, E]
      rcases hω with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs (Z n ω - m n))
      · exact le_trans (by linarith) (le_abs_self (Z n ω - m n))
    have hcheb : (μ n) E ≤ ENNReal.ofReal (Var[Z n; μ n] / (m n / 2) ^ 2) :=
      ProbabilityTheory.meas_ge_le_variance_div_sq (hLp n) (half_pos hn)
    have hE_le : (μ n).real E ≤ 4 * (Var[Z n; μ n] / m n ^ 2) := by
      rw [MeasureTheory.measureReal_def]
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at htoReal
      refine htoReal.trans_eq ?_
      field_simp
      norm_num
    have hSc_le : (μ n).real Sᶜ ≤ (μ n).real E :=
      MeasureTheory.measureReal_mono hcompl_sub (measure_ne_top (μ n) E)
    have hunion : (1 : ℝ) ≤ (μ n).real S + (μ n).real Sᶜ := by
      have h1 : (μ n).real Set.univ = 1 := probReal_univ
      rw [← Set.union_compl_self S] at h1
      exact h1 ▸ MeasureTheory.measureReal_union_le S Sᶜ
    change 1 - 4 * (Var[Z n; μ n] / m n ^ 2) ≤ (μ n).real S
    linarith

/-! ### Structural characterization of 2-neighbor percolating sets -/

private lemma exists_iso_shift_perm_intervalVec {n k : ℕ} {x y : Fin n → Bool} :
    ∃ φ : qnkGraph n k ≃g qnkGraph n k,
      φ x = zeroVec n ∧ φ y = intervalVec n 0 (hammingDist x y) := by
  let φ₁ := hypercubeShiftIso (k := k) x
  let y₁ := φ₁ y
  have hy₁_weight : boolWeight y₁ = hammingDist x y := by
    have hy₁_eq : y₁ = hypercubeShiftEquiv x y := hypercubeShiftIso_apply (k := k) x y
    rw [hy₁_eq, ← hammingDist_zeroVec, ← hypercubeShiftEquiv_self x]
    exact hammingDist_hypercubeShiftEquiv x x y
  obtain ⟨π, hπ⟩ := exists_perm_eq_intervalVec y₁
  let φ := φ₁.trans (hypercubePermIso (k := k) π)
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, φ₁]
  · ext i
    change (hypercubePermIso (k := k) π y₁) i = _
    rw [hypercubePermIso_apply, ← hy₁_weight]
    exact congrFun hπ i

private lemma isNeighborPercolating_two_of_dist_le_k {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {A₀ : Finset (Fin n → Bool)} {x y : Fin n → Bool}
    (hx : x ∈ A₀) (hy : y ∈ A₀) (hne : x ≠ y) (hdist : hammingDist x y ≤ k) :
    (qnkGraph n k).IsNeighborPercolating 2 A₀ := by
  obtain ⟨φ, hφx, hφy⟩ := exists_iso_shift_perm_intervalVec (n := n) (k := k) (x := x) (y := y)
  let B₀ : Finset (Fin n → Bool) := A₀.map φ.toEquiv.toEmbedding
  suffices hB₀ : (qnkGraph n k).IsNeighborPercolating 2 B₀ from φ.isNeighborPercolating_iff.mp hB₀
  have h0_mem : zeroVec n ∈ B₀ := hφx ▸ mem_map_of_mem _ hx
  let t : ℕ := hammingDist x y
  have ht_mem : intervalVec n 0 t ∈ B₀ := hφy ▸ mem_map_of_mem _ hy
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero (hammingDist_eq_zero.not.mpr hne)
  have ht_le_n : t ≤ n := by
    simpa [t, Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
  have ht_le_k : t ≤ k := hdist
  by_cases ht1 : t = 1
  · refine percolate_of_prefix_subcube (by omega) hk (by omega) fun v hv ↦ ?_
    cases hv0 : v ⟨0, hn⟩
    · have hv_eq : v = zeroVec n := by
        ext i
        by_cases hi0 : i.1 = 0
        · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [hi', hv0, zeroVec_apply]
        · rw [zeroVec_apply]
          exact hv i (by omega)
      exact hv_eq ▸ h0_mem
    · have hv_eq : v = intervalVec n 0 1 := by
        ext i
        by_cases hi0 : i.1 = 0
        · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
          rw [hi', hv0, intervalVec_apply]
          simp
        · rw [hv i (by omega), intervalVec_apply]
          simp [Nat.not_lt_of_le (by omega : 1 ≤ i.1)]
      exact hv_eq ▸ ht1 ▸ ht_mem
  · let B₁ : Finset (Fin n → Bool) := (qnkGraph n k).neighborBootstrapStep 2 B₀
    have h0_B₁ : zeroVec n ∈ B₁ := SimpleGraph.subset_neighborBootstrapStep 2 B₀ h0_mem
    let v₁ : Fin n → Bool := intervalVec n 0 1
    have hv₁_B₁ : v₁ ∈ B₁ := by
      refine mem_neighborBootstrapStep_qnk.mpr (Or.inr ?_)
      have h0_ne : zeroVec n ≠ v₁ := by
        intro h
        have hval := congrFun h ⟨0, hn⟩
        simp [v₁] at hval
      have ht_ne : intervalVec n 0 t ≠ v₁ := by
        intro h
        have h1_lt : 1 < n := by omega
        have hval := congrFun h ⟨1, h1_lt⟩
        simp [v₁, show 1 < t by omega] at hval
      have h0_t_ne : zeroVec n ≠ intervalVec n 0 t := by
        intro h
        have hval := congrFun h ⟨0, hn⟩
        simp [show 0 < t by omega] at hval
      have h0_dist : hammingDist (zeroVec n) v₁ ≤ k := by
        rw [hammingDist_zeroVec, boolWeight_intervalVec hn]
        omega
      have ht_dist : hammingDist (intervalVec n 0 t) v₁ ≤ k := by
        have hsub_i : (Finset.univ.filter fun i : Fin n ↦ intervalVec n 0 t i ≠ v₁ i) ⊆
            Finset.univ.filter fun i : Fin n ↦ i.1 < t := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and, ne_eq] at hi ⊢
          by_contra hnot
          have hti : t ≤ i.1 := Nat.le_of_not_lt hnot
          have h1i : 1 ≤ i.1 := by omega
          simp [v₁, Nat.not_lt_of_le hti, Nat.not_lt_of_le h1i] at hi
        have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 < t).card = t := by
          have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < t) =
              (Finset.range t).attachFin
                (fun j hj ↦ (Finset.mem_range.mp hj).trans_le ht_le_n) := by
            ext ⟨i, hi⟩
            simp
          rw [heq, Finset.card_attachFin, Finset.card_range]
        exact (Finset.card_le_card hsub_i).trans (by rw [hcard_lt]; exact ht_le_k)
      have hsub : ({zeroVec n, intervalVec n 0 t} : Finset (Fin n → Bool)) ⊆
          B₀.filter fun w ↦ w ≠ v₁ ∧ hammingDist w v₁ ≤ k := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨h0_mem, h0_ne, h0_dist⟩
        · exact mem_filter.mpr ⟨ht_mem, ht_ne, ht_dist⟩
      have hcard : ({zeroVec n, intervalVec n 0 t} : Finset (Fin n → Bool)).card = 2 :=
        Finset.card_pair h0_t_ne
      exact hcard ▸ Finset.card_le_card hsub
    have hperc₁ : (qnkGraph n k).IsNeighborPercolating 2 B₁ := by
      refine percolate_of_prefix_subcube (by omega) hk (by omega) fun v hv ↦ ?_
      cases hv0 : v ⟨0, hn⟩
      · have hv_eq : v = zeroVec n := by
          ext i
          by_cases hi0 : i.1 = 0
          · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
            rw [hi', hv0, zeroVec_apply]
          · rw [zeroVec_apply]
            exact hv i (by omega)
        exact hv_eq ▸ h0_B₁
      · have hv_eq : v = v₁ := by
          ext i
          by_cases hi0 : i.1 = 0
          · have hi' : i = ⟨0, hn⟩ := Fin.ext hi0
            rw [hi', hv0]
            simp [v₁]
          · rw [hv i (by omega)]
            simp [v₁, Nat.not_lt_of_le (by omega : 1 ≤ i.1)]
        exact hv_eq ▸ hv₁_B₁
    exact isNeighborPercolating_of_subset_neighborBootstrapSet (t := 1)
      (Finset.Subset.refl _) (by simpa [B₁] using hperc₁)

/-- Structural characterization of 2-neighbor percolating sets on $Q_{n,k}$: for $k \ge 2$ and
$n \ge 1$, an initial set $\mathcal{A}_0$ percolates if and only if it contains two distinct
vertices at Hamming distance at most $2k$. -/
theorem isNeighborPercolating_two_iff_exists_dist_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {A₀ : Finset (Fin n → Bool)} :
    (qnkGraph n k).IsNeighborPercolating 2 A₀ ↔
      ∃ x ∈ A₀, ∃ y ∈ A₀, x ≠ y ∧ hammingDist x y ≤ 2 * k := by
  constructor
  · intro hperc
    by_contra hno
    let B : Finset (Fin n → Bool) := Finset.univ \ A₀
    have hB : B.Nonempty := by
      by_contra hBempty
      rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hBempty
      have h0 : zeroVec n ∈ A₀ := hBempty (mem_univ _)
      have h1 : intervalVec n 0 1 ∈ A₀ := hBempty (mem_univ _)
      have hne : zeroVec n ≠ intervalVec n 0 1 := by
        intro h
        have hval := congrFun h ⟨0, hn⟩
        simp at hval
      have hdist : hammingDist (zeroVec n) (intervalVec n 0 1) ≤ 2 * k := by
        rw [hammingDist_zeroVec, boolWeight_intervalVec hn]
        omega
      exact hno ⟨zeroVec n, h0, intervalVec n 0 1, h1, hne, hdist⟩
    have hlt : ∀ v ∈ B, #{w ∈ Finset.univ \ B | w ≠ v ∧ hammingDist w v ≤ k} < 2 := by
      intro v _
      by_contra hge
      have hgt : 1 < #{w ∈ Finset.univ \ B | w ≠ v ∧ hammingDist w v ≤ k} := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      simp only [mem_filter, B] at hx hy
      have hxA : x ∈ A₀ := by
        by_contra hxn
        exact (mem_sdiff.mp hx.1).2 (mem_sdiff.mpr ⟨mem_univ x, hxn⟩)
      have hyA : y ∈ A₀ := by
        by_contra hyn
        exact (mem_sdiff.mp hy.1).2 (mem_sdiff.mpr ⟨mem_univ y, hyn⟩)
      have htri : hammingDist x y ≤ 2 * k := by
        have h := hammingDist_triangle x v y
        rw [hammingDist_comm v y] at h
        omega
      exact hno ⟨x, hxA, y, hyA, hxy, htri⟩
    exact not_isNeighborPercolating_qnk_of_closed_compl hB disjoint_sdiff_self_right hlt hperc
  · rintro ⟨x, hx, y, hy, hne, hdist⟩
    by_cases hle : hammingDist x y ≤ k
    · exact isNeighborPercolating_two_of_dist_le_k hn hk hx hy hne hle
    · obtain ⟨φ, hφx, hφy⟩ :=
        exists_iso_shift_perm_intervalVec (n := n) (k := k) (x := x) (y := y)
      let B₀ : Finset (Fin n → Bool) := A₀.map φ.toEquiv.toEmbedding
      suffices hB₀ : (qnkGraph n k).IsNeighborPercolating 2 B₀ from
        φ.isNeighborPercolating_iff.mp hB₀
      have h0_mem : zeroVec n ∈ B₀ := hφx ▸ mem_map_of_mem _ hx
      let t : ℕ := hammingDist x y
      have ht_mem : intervalVec n 0 t ∈ B₀ := hφy ▸ mem_map_of_mem _ hy
      have ht_le_n : t ≤ n := by
        simpa [t, Fintype.card_fin] using (hammingDist_le_card_fintype (x := x) (y := y))
      let u : Fin n → Bool := intervalVec n k t
      let B₁ : Finset (Fin n → Bool) := (qnkGraph n k).neighborBootstrapStep 2 B₀
      have h0_B₁ : zeroVec n ∈ B₁ := SimpleGraph.subset_neighborBootstrapStep 2 B₀ h0_mem
      have hu_ne_0 : u ≠ zeroVec n := by
        intro h
        have hk_lt : k < n := by omega
        have hval := congrFun h ⟨k, hk_lt⟩
        simp [u, show k < t by omega] at hval
      have hu_dist_0 : hammingDist u (zeroVec n) ≤ k := by
        rw [hammingDist_right_zeroVec, boolWeight_intervalVec ht_le_n]
        omega
      have hu_B₁ : u ∈ B₁ := by
        refine mem_neighborBootstrapStep_qnk.mpr (Or.inr ?_)
        have hu_ne_t : intervalVec n 0 t ≠ u := by
          intro h
          have hval := congrFun h ⟨0, hn⟩
          simp [u, show 0 < t by omega, show ¬ (k ≤ 0) by omega] at hval
        have h0_ne_t : zeroVec n ≠ intervalVec n 0 t := by
          intro h
          have hval := congrFun h ⟨0, hn⟩
          simp [show 0 < t by omega] at hval
        have ht_dist_u : hammingDist (intervalVec n 0 t) u ≤ k := by
          have hsub_i : (Finset.univ.filter fun i : Fin n ↦ intervalVec n 0 t i ≠ u i) ⊆
              Finset.univ.filter fun i : Fin n ↦ i.1 < k := by
            intro i hi
            simp only [mem_filter, mem_univ, true_and, ne_eq] at hi ⊢
            by_contra hnot
            have hki : k ≤ i.1 := Nat.le_of_not_lt hnot
            by_cases hit : i.1 < t
            · simp [u, hki, hit] at hi
            · simp [u, Nat.not_lt_of_le (Nat.le_of_not_lt hit)] at hi
          have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
            have hk_le_n : k ≤ n := by omega
            have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) =
                (Finset.range k).attachFin
                  (fun j hj ↦ (Finset.mem_range.mp hj).trans_le hk_le_n) := by
              ext ⟨i, hi⟩
              simp
            rw [heq, Finset.card_attachFin, Finset.card_range]
          exact (Finset.card_le_card hsub_i).trans_eq hcard_lt
        have hsub : ({zeroVec n, intervalVec n 0 t} : Finset (Fin n → Bool)) ⊆
            B₀.filter fun w ↦ w ≠ u ∧ hammingDist w u ≤ k := by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_filter.mpr
              ⟨h0_mem, hu_ne_0.symm, hu_dist_0.trans_eq' (hammingDist_comm _ _)⟩
          · exact mem_filter.mpr ⟨ht_mem, hu_ne_t, ht_dist_u⟩
        have hcard : ({zeroVec n, intervalVec n 0 t} : Finset (Fin n → Bool)).card = 2 :=
          Finset.card_pair h0_ne_t
        exact hcard ▸ Finset.card_le_card hsub
      have hperc₁ : (qnkGraph n k).IsNeighborPercolating 2 B₁ :=
        isNeighborPercolating_two_of_dist_le_k hn hk hu_B₁ h0_B₁ hu_ne_0 hu_dist_0
      exact isNeighborPercolating_of_subset_neighborBootstrapSet (t := 1)
        (Finset.Subset.refl _) (by simpa [B₁] using hperc₁)

/-! ### Counting good pairs and critical probability bounds -/

/-- Finset of unordered pairs of distinct vertices in `Fin n → Bool` at Hamming distance at
most `2 * k`. -/
noncomputable def goodPairs (n k : ℕ) : Finset (Finset (Fin n → Bool)) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).powersetCard 2).filter fun T ↦
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ hammingDist x y ≤ 2 * k

/-- Definitional expansion of `goodPairs`. -/
theorem goodPairs_def (n k : ℕ) :
    goodPairs n k =
      ((Finset.univ : Finset (Fin n → Bool)).powersetCard 2).filter fun T ↦
        ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ hammingDist x y ≤ 2 * k := by
  ext T
  classical
  simp [goodPairs]

/-- Every member of `goodPairs n k` has cardinality `2`. -/
theorem card_eq_two_of_mem_goodPairs {n k : ℕ} {T : Finset (Fin n → Bool)}
    (hT : T ∈ goodPairs n k) : T.card = 2 := by
  classical
  simp only [goodPairs, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  exact hT.1

/-- Two distinct vertices at Hamming distance at most `2 * k` form an element of
`goodPairs n k`. -/
theorem pair_mem_goodPairs {n k : ℕ} {x y : Fin n → Bool}
    (hne : x ≠ y) (hdist : hammingDist x y ≤ 2 * k) :
    ({x, y} : Finset (Fin n → Bool)) ∈ goodPairs n k := by
  classical
  simp only [goodPairs, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨Finset.card_pair hne, x, mem_insert_self _ _,
    y, mem_insert_of_mem (mem_singleton_self _), hne, hdist⟩

/-- Any vertex `x` in `T ∈ goodPairs n k` pairs with a vertex `y` in the Hamming ball of radius
`2 * k` around `x` such that `T = {x, y}`. -/
theorem exists_mem_hammingBall_of_mem_goodPairs {n k : ℕ} {T : Finset (Fin n → Bool)}
    (hT : T ∈ goodPairs n k) {x : Fin n → Bool} (hx : x ∈ T) :
    ∃ y ∈ TauCeti.hammingBall x (2 * k), T = {x, y} := by
  classical
  simp only [goodPairs, mem_filter, mem_powersetCard, subset_univ, true_and] at hT
  obtain ⟨hcard, u, hu, v, hv, huv, hdist⟩ := hT
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hdist_ab : hammingDist a b ≤ 2 * k := by
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hdist
    · rwa [hammingDist_comm]
    · exact False.elim (huv rfl)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, TauCeti.mem_hammingBall.mpr hdist_ab, rfl⟩
  · refine ⟨a, TauCeti.mem_hammingBall.mpr (by rwa [hammingDist_comm]), ?_⟩
    exact Finset.pair_comm a x

/-- Upper bound on the binary Hamming ball volume `TauCeti.hammingBallVolume 2 n m` for
`1 ≤ n`. -/
theorem hammingBallVolume_two_le {n m : ℕ} (hn : 1 ≤ n) :
    TauCeti.hammingBallVolume 2 n m ≤ (m + 1) * n ^ m := by
  rw [TauCeti.hammingBallVolume_def]
  calc
    ∑ j ∈ Finset.range (m + 1), n.choose j * (2 - 1) ^ j
        = ∑ j ∈ Finset.range (m + 1), n.choose j := by simp
    _ ≤ ∑ _j ∈ Finset.range (m + 1), n ^ m := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right hn hj_le)
    _ = (m + 1) * n ^ m := by simp [Finset.sum_const, smul_eq_mul]

/-- Upper bound on `(goodPairs n k).card` for `1 ≤ n`. -/
theorem card_goodPairs_le {n k : ℕ} (hn : 1 ≤ n) :
    (goodPairs n k).card ≤ 2 ^ n * ((2 * k + 1) * n ^ (2 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).biUnion fun x ↦
      (TauCeti.hammingBall x (2 * k)).image fun y ↦ ({x, y} : Finset (Fin n → Bool))
  have hsub : goodPairs n k ⊆ U := by
    intro T hT
    have hcard := card_eq_two_of_mem_goodPairs hT
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨y, hy, rfl⟩ := exists_mem_hammingBall_of_mem_goodPairs hT hx
    exact Finset.mem_biUnion.mpr ⟨x, mem_univ x, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  have hU_card : U.card ≤ 2 ^ n * TauCeti.hammingBallVolume 2 n (2 * k) := by
    calc
      U.card ≤ ∑ x : Fin n → Bool,
          ((TauCeti.hammingBall x (2 * k)).image fun y ↦ ({x, y} : Finset (Fin n → Bool))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ x : Fin n → Bool, (TauCeti.hammingBall x (2 * k)).card :=
        Finset.sum_le_sum fun x _ ↦ Finset.card_image_le
      _ = ∑ _x : Fin n → Bool, TauCeti.hammingBallVolume 2 n (2 * k) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin]
      _ = 2 ^ n * TauCeti.hammingBallVolume 2 n (2 * k) := by
        simp [Finset.sum_const, Fintype.card_pi, smul_eq_mul]
  exact (Finset.card_le_card hsub).trans
    (hU_card.trans (Nat.mul_le_mul_left _ (hammingBallVolume_two_le hn)))

/-- Upper bound on the number of pairs `T₂ ∈ goodPairs n k` intersecting a fixed `T₁`. -/
theorem card_goodPairs_inter_le {n k : ℕ} (hn : 1 ≤ n)
    {T₁ : Finset (Fin n → Bool)} (hT₁ : T₁ ∈ goodPairs n k) :
    ((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂).card ≤
      2 * ((2 * k + 1) * n ^ (2 * k)) := by
  classical
  let U : Finset (Finset (Fin n → Bool)) :=
    T₁.biUnion fun x ↦
      (TauCeti.hammingBall x (2 * k)).image fun y ↦ ({x, y} : Finset (Fin n → Bool))
  have hsub : (goodPairs n k).filter (fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂) ⊆ U := by
    intro T₂ hT₂
    simp only [mem_filter] at hT₂
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hT₂.2.2
    obtain ⟨y, hy, rfl⟩ := exists_mem_hammingBall_of_mem_goodPairs hT₂.1 hx₂
    exact Finset.mem_biUnion.mpr ⟨x, hx₁, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  have hU_card : U.card ≤ 2 * TauCeti.hammingBallVolume 2 n (2 * k) := by
    calc
      U.card ≤ ∑ x ∈ T₁,
          ((TauCeti.hammingBall x (2 * k)).image fun y ↦ ({x, y} : Finset (Fin n → Bool))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ x ∈ T₁, (TauCeti.hammingBall x (2 * k)).card :=
        Finset.sum_le_sum fun x _ ↦ Finset.card_image_le
      _ = ∑ _x ∈ T₁, TauCeti.hammingBallVolume 2 n (2 * k) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin]
      _ = 2 * TauCeti.hammingBallVolume 2 n (2 * k) := by
        rw [Finset.sum_const, card_eq_two_of_mem_goodPairs hT₁, smul_eq_mul]
  exact (Finset.card_le_card hsub).trans
    (hU_card.trans (Nat.mul_le_mul_left _ (hammingBallVolume_two_le hn)))

private lemma card_goodPairs_ge {n k : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n) :
    ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) / (2 * (2 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ)) ≤
      ((goodPairs n k).card : ℝ) := by
  classical
  let S : Finset ((_ : Fin n → Bool) × (Fin n → Bool)) :=
    (Finset.univ : Finset (Fin n → Bool)).sigma fun x ↦ TauCeti.hammingSphere x (2 * k)
  have hS_card : S.card = 2 ^ n * n.choose (2 * k) := by
    rw [Finset.card_sigma]
    have hcongr : (∑ x : Fin n → Bool, (TauCeti.hammingSphere x (2 * k)).card) =
        ∑ _x : Fin n → Bool, n.choose (2 * k) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, Fintype.card_bool,
        Fintype.card_fin]
      simp
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
    simp
  have hmaps : ∀ p ∈ S, ({p.1, p.2} : Finset (Fin n → Bool)) ∈ goodPairs n k := by
    intro p hp
    simp only [S, Finset.mem_sigma, mem_univ, true_and, TauCeti.mem_hammingSphere] at hp
    have hne : p.1 ≠ p.2 := fun h ↦ by
      rw [h, hammingDist_self] at hp
      omega
    exact pair_mem_goodPairs hne (le_of_eq hp)
  have hfib : ∀ T ∈ goodPairs n k,
      #{p ∈ S | ({p.1, p.2} : Finset (Fin n → Bool)) = T} ≤ 2 := by
    intro T hT
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (card_eq_two_of_mem_goodPairs hT)
    have hsub : S.filter (fun p ↦ ({p.1, p.2} : Finset (Fin n → Bool)) = {a, b}) ⊆
        ({⟨a, b⟩, ⟨b, a⟩} : Finset ((_ : Fin n → Bool) × (Fin n → Bool))) := by
      intro p hp
      rw [mem_filter] at hp
      have hp1 : p.1 ∈ ({a, b} : Finset (Fin n → Bool)) := by
        rw [← hp.2]; exact mem_insert_self _ _
      have hp2 : p.2 ∈ ({a, b} : Finset (Fin n → Bool)) := by
        rw [← hp.2]; exact mem_insert_of_mem (mem_singleton_self _)
      have hne : p.1 ≠ p.2 := by
        have hdist := hp.1
        simp only [S, Finset.mem_sigma, mem_univ, true_and, TauCeti.mem_hammingSphere] at hdist
        intro h
        rw [h, hammingDist_self] at hdist
        omega
      rcases p with ⟨x, y⟩
      simp only [mem_insert, mem_singleton, Sigma.mk.inj_iff, heq_eq_eq] at hp1 hp2 ⊢
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact False.elim (hne rfl)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hS_le : S.card ≤ 2 * (goodPairs n k).card := by
    calc
      S.card = ∑ T ∈ goodPairs n k, #{p ∈ S | ({p.1, p.2} : Finset (Fin n → Bool)) = T} :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _T ∈ goodPairs n k, 2 := Finset.sum_le_sum fun T hT ↦ hfib T hT
      _ = 2 * (goodPairs n k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hchoose_ge :
      ((n : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ (n.choose (2 * k) : ℝ) := by
    have hpow := Nat.pow_le_choose (α := ℝ) (2 * k) n
    have hsub_ge : (n : ℝ) / 2 ≤ ((n + 1 - 2 * k : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n + 1 - 2 * k) := by omega
      have hreal : (n : ℝ) ≤ 2 * ((n + 1 - 2 * k : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow_le : ((n : ℝ) / 2) ^ (2 * k) ≤ ((n + 1 - 2 * k : ℕ) : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) hsub_ge (2 * k)
    exact (div_le_div_of_nonneg_right hpow_le (by positivity)).trans hpow
  have hS_real : (2 ^ n : ℝ) * (((n : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤
      2 * ((goodPairs n k).card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ 2 * ((goodPairs n k).card : ℝ) := by exact_mod_cast hS_le
    rw [hS_card] at h1
    push_cast at h1
    exact (mul_le_mul_of_nonneg_left hchoose_ge (by positivity)).trans h1
  have hdiv : ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) /
      (2 * (2 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ)) =
      ((2 ^ n : ℝ) * (((n : ℝ) / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))) / 2 := by
    rw [div_pow]
    ring
  rw [hdiv]
  linarith

/-- Number of good vertex pairs in `goodPairs n k` whose vertices are both initially infected
under `ω`. -/
noncomputable def goodPairCount (n k : ℕ) (ω : (Fin n → Bool) → Bool) : ℕ := by
  classical
  exact ∑ T ∈ goodPairs n k, if ω ∈ subsetInfectedEvent T then 1 else 0

/-- Definitional expansion of `goodPairCount`. -/
theorem goodPairCount_def (n k : ℕ) (ω : (Fin n → Bool) → Bool) :
    goodPairCount n k ω =
      ∑ T ∈ goodPairs n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℕ) ω := by
  classical
  unfold goodPairCount
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]

/-- Real-cast expansion of `goodPairCount n k ω` as a sum of event indicators. -/
theorem goodPairCount_cast_eq {n k : ℕ} (ω : (Fin n → Bool) → Bool) :
    (goodPairCount n k ω : ℝ) =
      ∑ T ∈ goodPairs n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℝ) ω := by
  classical
  simp only [goodPairCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases h : ω ∈ subsetInfectedEvent T <;> simp [h]

/-- For `1 ≤ n` and `2 ≤ k`, `goodPairCount n k ω = 0` iff `ω` fails to 2-percolate. -/
theorem goodPairCount_eq_zero_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ω : (Fin n → Bool) → Bool) :
    goodPairCount n k ω = 0 ↔ ω ∉ percolationEvent n k 2 := by
  classical
  rw [mem_percolationEvent, isNeighborPercolating_two_iff_exists_dist_le hn hk]
  simp only [goodPairCount, Finset.sum_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false]
  constructor
  · rintro h ⟨x, hx, y, hy, hne, hdist⟩
    refine h {x, y} (pair_mem_goodPairs hne hdist) ?_
    rw [mem_subsetInfectedEvent]
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact mem_infectedSet.mp (by assumption)
  · intro hno T hT hωT
    have hcard := card_eq_two_of_mem_goodPairs hT
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨y, hy, rfl⟩ := exists_mem_hammingBall_of_mem_goodPairs hT hx
    have hne : x ≠ y := fun h ↦ by subst h; simp at hcard
    rw [mem_subsetInfectedEvent] at hωT
    have hx_inf : x ∈ infectedSet ω := mem_infectedSet.mpr (hωT x (mem_insert_self _ _))
    have hy_inf : y ∈ infectedSet ω :=
      mem_infectedSet.mpr (hωT y (mem_insert_of_mem (mem_singleton_self _)))
    exact hno ⟨x, hx_inf, y, hy_inf, hne, TauCeti.mem_hammingBall.mp hy⟩

/-- Square-integrability of `goodPairCount n k` under `bernoulliHomMeasure`. -/
theorem memLp_goodPairCount (n k : ℕ) (p : unitInterval) :
    MemLp (fun ω ↦ (goodPairCount n k ω : ℝ)) 2 (bernoulliHomMeasure (Fin n → Bool) p) := by
  simp_rw [goodPairCount_cast_eq]
  exact memLp_finsetSum (goodPairs n k) fun T _ ↦
    (memLp_const (μ := bernoulliHomMeasure (Fin n → Bool) p) (p := 2) (1 : ℝ)).indicator
      (measurableSet_configEvent _).nullMeasurableSet

/-- Expectation of `goodPairCount n k` under `bernoulliHomMeasure`. -/
theorem integral_goodPairCount (n k : ℕ) (p : unitInterval) :
    ∫ ω, (goodPairCount n k ω : ℝ) ∂bernoulliHomMeasure (Fin n → Bool) p =
      ((goodPairs n k).card : ℝ) * (p : ℝ) ^ 2 := by
  simp_rw [goodPairCount_cast_eq]
  rw [ProbabilityTheory.integral_sum_indicator_one _ (goodPairs n k)
    (fun T ↦ subsetInfectedEvent T) (fun _ _ ↦ measurableSet_configEvent _)]
  have hsum : ∑ T ∈ goodPairs n k,
      (bernoulliHomMeasure (Fin n → Bool) p).real (subsetInfectedEvent T) =
      ∑ _T ∈ goodPairs n k, (p : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_two_of_mem_goodPairs hT]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

/-- Upper bound on the variance of `goodPairCount n k` under `bernoulliHomMeasure`. -/
theorem variance_goodPairCount_le {n k : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    Var[fun ω ↦ (goodPairCount n k ω : ℝ); bernoulliHomMeasure (Fin n → Bool) p] ≤
      ((goodPairs n k).card : ℝ) * (p : ℝ) ^ 2 +
        ((goodPairs n k).card : ℝ) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
          (p : ℝ) ^ 3 := by
  classical
  let μ := bernoulliHomMeasure (Fin n → Bool) p
  have hvar := ProbabilityTheory.variance_sum_indicator_one_le (P := μ) (goodPairs n k)
    (A := fun T ↦ subsetInfectedEvent T) (fun _ _ ↦ measurableSet_configEvent _)
  have hfunc : (fun ω ↦ (goodPairCount n k ω : ℝ)) =
      fun ω ↦ ∑ T ∈ goodPairs n k,
        (subsetInfectedEvent T).indicator (1 : ((Fin n → Bool) → Bool) → ℝ) ω :=
    funext goodPairCount_cast_eq
  change Var[fun ω ↦ (goodPairCount n k ω : ℝ); μ] ≤ _
  rw [hfunc]
  refine hvar.trans ?_
  have hdiag : ∑ T ∈ goodPairs n k, μ.real (subsetInfectedEvent T) =
      ((goodPairs n k).card : ℝ) * (p : ℝ) ^ 2 := by
    have hcongr : ∑ T ∈ goodPairs n k, μ.real (subsetInfectedEvent T) =
        ∑ _T ∈ goodPairs n k, (p : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_two_of_mem_goodPairs hT]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hoff : ∑ T₁ ∈ goodPairs n k, ∑ T₂ ∈ goodPairs n k with T₂ ≠ T₁,
      (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
        μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂)) ≤
      ((goodPairs n k).card : ℝ) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p : ℝ) ^ 3 := by
    have hrow : ∀ T₁ ∈ goodPairs n k,
        ∑ T₂ ∈ goodPairs n k with T₂ ≠ T₁,
          (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂)) ≤
          2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * (p : ℝ) ^ 3 := by
      intro T₁ hT₁
      have hterm : ∀ T₂ ∈ (goodPairs n k).filter (· ≠ T₁),
          μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂) ≤
            if ¬ Disjoint T₁ T₂ then (p : ℝ) ^ 3 else 0 := by
        intro T₂ hT₂
        simp only [mem_filter] at hT₂
        have h1 : T₁.card = 2 := card_eq_two_of_mem_goodPairs hT₁
        have h2 : T₂.card = 2 := card_eq_two_of_mem_goodPairs hT₂.1
        rw [subsetInfectedEvent_inter, bernoulliHomMeasure_real_subsetInfectedEvent,
          bernoulliHomMeasure_real_subsetInfectedEvent,
          bernoulliHomMeasure_real_subsetInfectedEvent, h1, h2]
        by_cases hdisj : Disjoint T₁ T₂
        · simp [hdisj, Finset.card_union_of_disjoint hdisj, h1, h2]
          ring_nf
          exact le_rfl
        · have hinter_pos : 1 ≤ (T₁ ∩ T₂).card :=
            Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
          have hinter_le : (T₁ ∩ T₂).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq h1
          have hinter_ne : (T₁ ∩ T₂).card ≠ 2 := by
            intro heq2
            have heq1 : T₁ ∩ T₂ = T₁ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have heq2' : T₁ ∩ T₂ = T₂ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hT₂.2 (heq2'.symm.trans heq1)
          have hinter_eq : (T₁ ∩ T₂).card = 1 := by omega
          have hunion : (T₁ ∪ T₂).card = 3 := by
            have := Finset.card_union_add_card_inter T₁ T₂
            omega
          simp only [hdisj, not_false_eq_true, ↓reduceIte, hunion]
          have hp4 : 0 ≤ (p : ℝ) ^ 4 := pow_nonneg p.2.1 4
          linarith
      calc
        ∑ T₂ ∈ (goodPairs n k).filter (· ≠ T₁),
            (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
              μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂))
            ≤ ∑ T₂ ∈ (goodPairs n k).filter (· ≠ T₁),
                if ¬ Disjoint T₁ T₂ then (p : ℝ) ^ 3 else 0 :=
          Finset.sum_le_sum hterm
        _ = ((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂).card * (p : ℝ) ^ 3 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        _ ≤ (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p : ℝ) ^ 3 := by
          have hcard : (((goodPairs n k).filter fun T₂ ↦ T₂ ≠ T₁ ∧ ¬ Disjoint T₁ T₂).card : ℝ) ≤
              2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) := by
            exact_mod_cast card_goodPairs_inter_le hn hT₁
          exact mul_le_mul_of_nonneg_right hcard (pow_nonneg p.2.1 3)
    calc
      ∑ T₁ ∈ goodPairs n k, ∑ T₂ ∈ goodPairs n k with T₂ ≠ T₁,
          (μ.real (subsetInfectedEvent T₁ ∩ subsetInfectedEvent T₂) -
            μ.real (subsetInfectedEvent T₁) * μ.real (subsetInfectedEvent T₂))
          ≤ ∑ _T₁ ∈ goodPairs n k,
              (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p : ℝ) ^ 3 :=
        Finset.sum_le_sum hrow
      _ = ((goodPairs n k).card : ℝ) *
            (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [hdiag]
  convert add_le_add le_rfl hoff

/-- Union bound for 2-neighbor percolation probability in terms of `(goodPairs n k).card`. -/
theorem percolationProb_two_le_card_mul_sq {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (p : unitInterval) :
    percolationProb n k 2 p ≤ ((goodPairs n k).card : ℝ) * (p : ℝ) ^ 2 := by
  classical
  rw [percolationProb_def]
  let μ := bernoulliHomMeasure (Fin n → Bool) p
  have hsub : percolationEvent n k 2 ⊆ ⋃ T ∈ goodPairs n k, subsetInfectedEvent T := by
    intro ω hω
    have hne0 : goodPairCount n k ω ≠ 0 := by
      intro h0
      exact (goodPairCount_eq_zero_iff hn hk ω).mp h0 hω
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hnot
    have h0 : goodPairCount n k ω = 0 := by
      simp only [goodPairCount, Finset.sum_eq_zero_iff, ite_eq_right_iff, one_ne_zero, imp_false]
      exact hnot
    exact hne0 h0
  have hmono : μ.real (percolationEvent n k 2) ≤
      μ.real (⋃ T ∈ goodPairs n k, subsetInfectedEvent T) :=
    MeasureTheory.measureReal_mono hsub (measure_ne_top μ _)
  have hunion : μ.real (⋃ T ∈ goodPairs n k, subsetInfectedEvent T) ≤
      ∑ T ∈ goodPairs n k, μ.real (subsetInfectedEvent T) :=
    MeasureTheory.measureReal_biUnion_finset_le (goodPairs n k) _
  have hsum : ∑ T ∈ goodPairs n k, μ.real (subsetInfectedEvent T) =
      ((goodPairs n k).card : ℝ) * (p : ℝ) ^ 2 := by
    have hcongr : ∑ T ∈ goodPairs n k, μ.real (subsetInfectedEvent T) =
        ∑ _T ∈ goodPairs n k, (p : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [bernoulliHomMeasure_real_subsetInfectedEvent, card_eq_two_of_mem_goodPairs hT]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  exact hmono.trans (hunion.trans_eq hsum)

/-- Cancellation identity `(2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = 1`. -/
theorem rpow_neg_half_mul_two_pow {n : ℕ} :
    (2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = 1 := by
  have h1 : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [h1, ← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]
  simp

/-- Cancellation identity `(n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = 1` for `1 ≤ n`. -/
theorem rpow_neg_k_sq_mul_pow {n k : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ((n : ℝ) ^ (-(k : ℝ))) ^ 2 = (n : ℝ) ^ (-(2 * k : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(k : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    congr 1
    push_cast
    ring
  rw [h1, ← Real.rpow_natCast (n : ℝ) (2 * k), ← Real.rpow_add hn_pos]
  simp

private lemma tendsto_two_pow_half_mul_rpow_neg (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) atTop atTop := by
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr1 : r < 1 := by
    simpa [r] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hlim0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k hr0.le hr1
  have hlim_pos : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨hlim0, tendsto_principal.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) k) (pow_pos hr0 n)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ k * r ^ n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hlim_pos
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn : r ^ n = (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hrn, mul_inv, ← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_neg hn_pos.le,
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_div, neg_neg, mul_comm]

private lemma tendsto_min_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b ↦
    ((tendsto_atTop.mp hf b).and (tendsto_atTop.mp hg b)).mono fun _ h ↦ le_min h.1 h.2

/-- Asymptotic critical probability bounds for $2$-neighbor bootstrap percolation on $Q_{n,k}$:
for fixed $k \ge 2$ and any function $\omega(n) \to \infty$,
$$\omega(n)^{-1} 2^{-n/2} n^{-k} \le p_c(Q_{n,k}, 2) \le \omega(n) 2^{-n/2} n^{-k}$$
for all sufficiently large $n$. -/
theorem lemma_critProb_two {k : ℕ} (hk : 2 ≤ k) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 2 ∧
      critProb n k 2 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
  have hω_gt1 : ∀ᶠ n in atTop, 1 < ω n := hω.eventually (eventually_gt_atTop 1)
  have hω_pos : ∀ᶠ n in atTop, 0 < ω n := hω.eventually (eventually_gt_atTop 0)
  have hlower : ∀ᶠ n in atTop,
      (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) ≤ critProb n k 2 := by
    have hdiv_tend : Tendsto (fun n : ℕ ↦ ((2 * k + 1 : ℝ) / (ω n) ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ (ω n) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hω
      simpa using tendsto_const_nhds.div_atTop hsq
    have hsmall : ∀ᶠ n in atTop, (2 * k + 1 : ℝ) / (ω n) ^ 2 ≤ 1 / 2 :=
      hdiv_tend.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, hω_gt1, hsmall] with n hn hω1 hsm
    let p₁Val : ℝ := (1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))
    have hp₁_pos : 0 < p₁Val := by
      have h1 : 0 < 1 / ω n := div_pos zero_lt_one (by linarith)
      have h2 : 0 < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      have h3 : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      positivity
    have hp₁_lt1 : p₁Val < 1 := by
      have h1 : 1 / ω n < 1 := (div_lt_one (by linarith)).mpr hω1
      have h2 : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : (n : ℝ) ^ (-(k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hp3 : 0 < (n : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      calc
        p₁Val = (1 / ω n) * ((2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) := by ring
        _ ≤ (1 / ω n) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_of_le_one_left hp3.le h2).trans h3
        _ < 1 := by simpa using h1
    let p₁ : unitInterval := ⟨p₁Val, hp₁_pos.le, hp₁_lt1.le⟩
    have hprob : percolationProb n k 2 p₁ ≤ 1 / 2 := by
      have h1 := percolationProb_two_le_card_mul_sq hn hk p₁
      have hcard : ((goodPairs n k).card : ℝ) ≤
          (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) := by
        exact_mod_cast card_goodPairs_le (k := k) hn
      have hcalc : (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) * p₁Val ^ 2 =
          (2 * k + 1 : ℝ) / (ω n) ^ 2 := by
        dsimp only [p₁Val]
        calc
          (2 ^ n : ℝ) * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k)) *
              ((1 / ω n) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ 2
              = (2 * k + 1 : ℝ) / (ω n) ^ 2 *
                  ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2) *
                  ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by ring
          _ = (2 * k + 1 : ℝ) / (ω n) ^ 2 := by
            rw [rpow_neg_half_mul_two_pow, rpow_neg_k_sq_mul_pow hn, mul_one, mul_one]
      have hmul := mul_le_mul_of_nonneg_right hcard (sq_nonneg p₁Val)
      exact h1.trans (hmul.trans (hcalc ▸ hsm))
    exact le_critProb_of_percolationProb_le hp₁_pos hp₁_lt1 hprob
  have hupper : ∀ᶠ n in atTop,
      critProb n k 2 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
    let p₂Val : ℕ → ℝ := fun n ↦
      max 0 (min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
    have hp₂_mem : ∀ n, p₂Val n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans (by norm_num))⟩
    let p₂ : ℕ → unitInterval := fun n ↦ ⟨p₂Val n, hp₂_mem n⟩
    let μ : ∀ n, Measure ((Fin n → Bool) → Bool) :=
      fun n ↦ bernoulliHomMeasure (Fin n → Bool) (p₂ n)
    let X : ∀ n, ((Fin n → Bool) → Bool) → ℕ := fun n ↦ goodPairCount n k
    have hLp : ∀ n, MemLp (fun x ↦ (X n x : ℝ)) 2 (μ n) := fun n ↦ memLp_goodPairCount n k (p₂ n)
    let c_k : ℝ := (2 * (2 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ))⁻¹
    have hc_k : 0 < c_k := by positivity
    have hquad_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2)
        atTop atTop := by
      have hleft : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k))
          atTop atTop := by
        have h2n : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ)) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have hnk : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * k)) atTop atTop :=
          (tendsto_pow_atTop (by omega : 2 * k ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hprod := h2n.atTop_mul_atTop₀ hnk
        simpa only [mul_assoc] using hprod.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      have hright : Tendsto (fun n : ℕ ↦ (ω n) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hω
      refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop hleft hright)
      filter_upwards [eventually_ge_atTop 1, hω_pos] with n hn hωn
      have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
      have hp₂_eq : (p₂ n : ℝ) =
          min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :=
        max_eq_right (le_min (by norm_num) harg_nn)
      rw [hp₂_eq]
      rcases le_total (1 / 2 : ℝ)
          (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) with hmin | hmin
      · rw [min_eq_left hmin]
        refine (min_le_left _ _).trans_eq ?_
        ring
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans_eq ?_
        calc
          (ω n) ^ 2 = (ω n) ^ 2 * ((2 ^ n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2) *
              ((n : ℝ) ^ (2 * k) * ((n : ℝ) ^ (-(k : ℝ))) ^ 2) := by
            rw [rpow_neg_half_mul_two_pow, rpow_neg_k_sq_mul_pow hn, mul_one, mul_one]
          _ = (2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) *
              (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) ^ 2 := by ring
    have hmean : Tendsto (fun n ↦ ∫ x, (X n x : ℝ) ∂μ n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hquad_tend.const_mul_atTop hc_k)
      filter_upwards [eventually_ge_atTop (4 * k)] with n hn
      rw [integral_goodPairCount]
      have hcard := card_goodPairs_ge hk hn
      have hdiv_eq : ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) /
          (2 * (2 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ)) =
          c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) := by
        dsimp only [c_k]
        ring
      rw [hdiv_eq] at hcard
      calc
        c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2)
            = c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ) ^ 2 := by ring
        _ ≤ ((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hlin_tend : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ) * (p₂ n : ℝ)) atTop atTop := by
      have hleft : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (2 ^ n : ℝ)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
      have hright : Tendsto (fun n : ℕ ↦ ω n * ((2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))))
          atTop atTop := hω.atTop_mul_atTop₀ (tendsto_two_pow_half_mul_rpow_neg k)
      refine tendsto_atTop_mono' atTop ?_ (tendsto_min_atTop hleft hright)
      filter_upwards [eventually_ge_atTop 1, hω_pos] with n hn hωn
      have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
      have hp₂_eq : (p₂ n : ℝ) =
          min (1 / 2 : ℝ) (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :=
        max_eq_right (le_min (by norm_num) harg_nn)
      rw [hp₂_eq]
      rcases le_total (1 / 2 : ℝ)
          (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) with hmin | hmin
      · rw [min_eq_left hmin]
        refine (min_le_left _ _).trans_eq ?_
        ring
      · rw [min_eq_right hmin]
        refine (min_le_right _ _).trans_eq ?_
        have h2pow : (2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [← Real.rpow_natCast 2 n, ← Real.rpow_add zero_lt_two]
          congr 1
          ring
        calc
          ω n * ((2 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)))
              = ω n * (((2 ^ n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 2)) * (n : ℝ) ^ (-(k : ℝ))) := by
            rw [h2pow]
          _ = (2 ^ n : ℝ) * (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) := by ring
    have hvar : (fun n ↦ Var[fun x ↦ (X n x : ℝ); μ n]) =o[atTop]
        fun n ↦ (∫ x, (X n x : ℝ) ∂μ n) ^ 2 := by
      let C' : ℝ := 2 * (2 * k + 1 : ℝ) / c_k
      have hmean_pos : ∀ᶠ n in atTop, 0 < ∫ x, (X n x : ℝ) ∂μ n :=
        hmean.eventually (eventually_gt_atTop 0)
      have hbound_tend : Tendsto (fun n : ℕ ↦
          (∫ x, (X n x : ℝ) ∂μ n)⁻¹ + C' / ((2 ^ n : ℝ) * (p₂ n : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (∫ x, (X n x : ℝ) ∂μ n)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hmean
        have h2 : Tendsto (fun n : ℕ ↦ C' / ((2 ^ n : ℝ) * (p₂ n : ℝ))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlin_tend
        simpa using h1.add h2
      have hratio_tend : Tendsto (fun n : ℕ ↦
          Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
          (Eventually.of_forall fun n ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
        filter_upwards [eventually_ge_atTop (max 1 (4 * k)), hω_pos, hmean_pos] with
            n hn hωn hm_pos
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn4k : 4 * k ≤ n := le_trans (le_max_right _ _) hn
        have hp₂_pos : 0 < (p₂ n : ℝ) := by
          have harg : 0 < ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
            have h2 := Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) / 2)
            have h3 := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) (-(k : ℝ))
            positivity
          have hmin_pos : 0 < min (1 / 2 : ℝ)
              (ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ))) :=
            lt_min (by norm_num) harg
          exact lt_of_lt_of_le hmin_pos (le_max_right _ _)
        have hvar_le : Var[fun x ↦ (X n x : ℝ); μ n] ≤
            (∫ x, (X n x : ℝ) ∂μ n) +
              (∫ x, (X n x : ℝ) ∂μ n) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
                (p₂ n : ℝ) := by
          have hv := variance_goodPairCount_le (k := k) hn1 (p₂ n)
          have hint : ((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2 = ∫ x, (X n x : ℝ) ∂μ n :=
            (integral_goodPairCount n k (p₂ n)).symm
          calc
            Var[fun x ↦ (X n x : ℝ); μ n] ≤
                ((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2 +
                  ((goodPairs n k).card : ℝ) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
                    (p₂ n : ℝ) ^ 3 := hv
            _ = (((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2) +
                  (((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2) *
                    (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) := by ring
            _ = _ := by rw [hint]
        have hcard := card_goodPairs_ge hk hn4k
        have hdiv_eq : ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) /
            (2 * (2 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ)) =
            c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) := by
          dsimp only [c_k]
          ring
        rw [hdiv_eq] at hcard
        have hm_ge : c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2) ≤
            ∫ x, (X n x : ℝ) ∂μ n := by
          rw [integral_goodPairCount]
          calc
            c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2)
                = c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k)) * (p₂ n : ℝ) ^ 2 := by ring
            _ ≤ ((goodPairs n k).card : ℝ) * (p₂ n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        have hterm2 : (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) /
            (∫ x, (X n x : ℝ) ∂μ n) ≤ C' / ((2 ^ n : ℝ) * (p₂ n : ℝ)) := by
          have hden_pos : 0 < c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
            positivity
          calc
            (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) /
                (∫ x, (X n x : ℝ) ∂μ n)
                ≤ (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) /
                    (c_k * ((2 ^ n : ℝ) * (n : ℝ) ^ (2 * k) * (p₂ n : ℝ) ^ 2)) :=
                  div_le_div_of_nonneg_left (by positivity) hden_pos hm_ge
            _ = C' / ((2 ^ n : ℝ) * (p₂ n : ℝ)) := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              dsimp only [C']
              field_simp [hc_k.ne', hn_ne, hp₂_pos.ne']
        have hstep1 : Var[fun x ↦ (X n x : ℝ); μ n] / (∫ x, (X n x : ℝ) ∂μ n) ^ 2 ≤
            (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
              (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) /
                (∫ x, (X n x : ℝ) ∂μ n) := by
          have hsplit : ((∫ x, (X n x : ℝ) ∂μ n) +
              (∫ x, (X n x : ℝ) ∂μ n) * (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) *
                (p₂ n : ℝ)) / (∫ x, (X n x : ℝ) ∂μ n) ^ 2 =
              (∫ x, (X n x : ℝ) ∂μ n)⁻¹ +
                (2 * ((2 * k + 1 : ℝ) * (n : ℝ) ^ (2 * k))) * (p₂ n : ℝ) /
                  (∫ x, (X n x : ℝ) ∂μ n) := by
            field_simp [hm_pos.ne']
          rw [← hsplit]
          exact div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
        exact hstep1.trans (add_le_add le_rfl hterm2)
      refine Asymptotics.isLittleO_of_tendsto' ?_ hratio_tend
      filter_upwards [hmean_pos] with n hm_pos hsq0
      exact False.elim ((pow_pos hm_pos 2).ne' hsq0)
    have hsec := (second_moment_asymptotic μ X hLp hmean hvar).1
    have hperc_tend : Tendsto (fun n ↦ percolationProb n k 2 (p₂ n)) atTop (nhds 1) := by
      have hcongr : (fun n ↦ percolationProb n k 2 (p₂ n)) =ᶠ[atTop]
          fun n ↦ 1 - (μ n).real {x | X n x = 0} := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hcompl : {x | X n x = 0} = (percolationEvent n k 2)ᶜ := by
          ext ω
          exact goodPairCount_eq_zero_iff hn hk ω
        rw [percolationProb_def, hcompl,
          probReal_compl_eq_one_sub (measurableSet_percolationEvent n k 2)]
        ring
      have hlim : Tendsto (fun n ↦ 1 - (μ n).real {x | X n x = 0}) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsec
      exact hlim.congr' hcongr.symm
    have hgt_half : ∀ᶠ n in atTop, 1 / 2 < percolationProb n k 2 (p₂ n) :=
      hperc_tend.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hgt_half, hω_pos, eventually_ge_atTop 1] with n hprob hωn hn
    have hle_p₂ : critProb n k 2 ≤ (p₂ n : ℝ) :=
      critProb_le_of_lt_percolationProb (by norm_num) hprob
    have harg_nn : 0 ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by positivity
    have hp₂_le : (p₂ n : ℝ) ≤ ω n * (2 : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ (-(k : ℝ)) := by
      change p₂Val n ≤ _
      dsimp only [p₂Val]
      exact max_le harg_nn (min_le_right _ _)
    exact hle_p₂.trans hp₂_le
  exact hlower.and hupper

end Papers.arxiv_2412_20982
