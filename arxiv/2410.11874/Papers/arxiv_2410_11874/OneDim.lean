module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11874.Methodology

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analysis of 1-Dimensional Percolation Systems (§4 of `arXiv:2410.11874`)

This module proves all results of Section 4 (*1-dimensional systems*) of `arXiv:2410.11874` under
standard Lean axioms:

* **§4.1 1D cluster-size estimators and exact average cluster size**: exact continuous integral
  `∫_{ℝ} p^(3 |x|) = -2 / (3 ln p)` and range normalization `c0Hat1D` (`main.tex:1886–1894`), exact
  discrete series `∑_{x ∈ ℤ} p^(3 |x|) = (1 + p^3) / (1 - p^3)`, range normalization `c1Hat1D`, and
  high-occupancy equivalence `c1Raw1D / c0Raw1D → 1` (`main.tex:1900–1907`), exact combinatorial
  1D aggregate cluster count `N(n, k) = (n - k + 1) * binom(n - 1, k - 1) = k * binom(n, k) *
  (n - k + 1) / n` (`main.tex:2728`), exact average cluster size `c(n, k) = n / (n - k + 1)`
  including `k = 1, 2, 3, 4` (`main.tex:1918–1944`), and identification with `(n, 1)` matrix Moore
  grids (`avgClusterSize n 1 k = avgClusterSize1D n k`).
* **§4.2 1D expected iterations for termination**: characterization of 1D percolation as full
  occupancy `S = univ`, `terminalStates1D n k = if k = n then 1 else 0`, exact stopping-time CDF
  and Stirling PMF (`main.tex:1958–1985`), full coupon-collector expectation `n * H_n = Θ(n log n)`
  (`main.tex:1989–1997`), and partial expectation `I(n, k) = n * (H_n - H_{n - k})`
  (`main.tex:2001`).
* **§4.3 1D worst-case complexity**: continuous integral and discrete sum closed forms, asymptotic
  limits `T_worst(n) / n^2 → 1 / 2` and `T_worst(n) / (n H_n)^2 → 0`, and `T_worst(n) = Θ(n^2)`
  (`main.tex:2015–2128`).
* **§4.4 1D average-case complexity**:
  - Exact `c(n, k)`: continuous and discrete limits `T_avg(n) / (n H_n) → 1`,
    `T_avg(n) / n → +∞`, and `T_avg(n) = Θ(n log n)` (`main.tex:2136–2222`).
  - Probabilistic `T_iter(n, i)`: exact Stirling closed form
    `1 - (1 + 1 / n)^i / (n + 1) + (n! / n^i) * S(i, n + 1)` (simplifying to
    `1 - (1 + 1 / n)^i / (n + 1)` for `i ≤ n`), exact evaluations for `i = 0..8`
    (`main.tex:2256–2264`), counterexample to the shifted formula at `main.tex:2266`, exact sum
    and `Θ(n log n)` limit of `main.tex:2271–2306`, and exact `T_avg(n) / (n H_n) → 1` for the
    unapproximated probabilistic sum `probAvgDiscSum1D n ⌊n H_n⌋` (`main.tex:2246`).
  - Continuous estimator `ĉ_0`: all four per-iteration regime limits (`i = o(n)`, `i = n`,
    `i = n ln^α n`, `i = n H_n`) and both continuous and discrete `T_avg(n) / (n H_n) → 2 / 3`,
    `T_avg(n) / n → +∞` (`main.tex:2313–2416`).
  - Discrete estimator `ĉ_1`: exact verification of the explicit `ln + arctan` definite integral
    (`main.tex:2447–2473`), all four per-iteration regime limits (`main.tex:2539–2559`), sublinear
    equivalence `~ I(n, k)` (`main.tex:2478`), and both continuous and discrete
    `T_avg(n) / (n H_n) → 2 / 3`, `T_avg(n) / n → +∞` (`main.tex:2484–2574`).
  - Complex power-law exponent solution `n^x = n H_n ↔ ∃ c ∈ ℤ, x = (log(n H_n) + 2 π i c) / log n`
    (`main.tex:2649`).
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! ### §4.1 1D Scalar-Field Estimators and Exact Average Cluster Size (`main.tex:1886–1944`) -/

/-- **1D Continuous and Discrete Cluster-Size Estimators** (`main.tex:1886–1907`): for `0 < p < 1`
and `n ≥ 1`, `∫ x : ℝ, f(x, 0, p) = c0Raw1D p = -2 / (3 ln p)`,
`∑_{x ∈ ℤ} f(x, 0, p) = c1Raw1D p = (1 + p^3) / (1 - p^3)`, their range normalizations equal
`c0Hat1D n p` and `c1Hat1D n p`, and `lim_{p → 1⁻} c1Raw1D p / c0Raw1D p = 1`. -/
theorem estimators_1D_identities {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x : ℝ, dfsScalarField2D p x 0) = c0Raw1D p ∧
      rangeNormalize (n : ℝ) (c0Raw1D p) = c0Hat1D n p ∧
      (∑' x : ℤ, dfsScalarField2D p (x : ℝ) 0) = c1Raw1D p ∧
      rangeNormalize (n : ℝ) (c1Raw1D p) = c1Hat1D n p) ∧
    Tendsto (fun p : ℝ ↦ c1Raw1D p / c0Raw1D p) (𝓝[<] 1) (𝓝 1) := by
  have hnp : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hlog : Real.log p < 0 := Real.log_neg hp.1 hp.2
    have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp.1.le hp.2 (by norm_num)
    have h1p3 : 0 < 1 - p ^ 3 := sub_pos.mpr hp3
    have hfx : ∀ x : ℝ, dfsScalarField2D p x 0 = p ^ (3 * |x|) :=
      fun x ↦ (dfsScalarField2D_symmetries p x 0).2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [hfx]
      exact (integral_rpow_mul_abs hp.1 hp.2 (by norm_num)).2
    · have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
      have hden : 2 - 3 * (n : ℝ) * Real.log p ≠ 0 := by nlinarith
      have hln : 3 * Real.log p ≠ 0 := mul_ne_zero (by norm_num) hlog.ne
      have hd2 : -2 / (3 * Real.log p) + (n : ℝ) ≠ 0 := by
        intro h; have := congrArg (· * (3 * Real.log p)) h
        simp only [zero_mul, add_mul, div_mul_cancel₀ _ hln] at this; nlinarith
      have hlog_ne : Real.log p ≠ 0 := hlog.ne
      simp only [rangeNormalize_eq_mul_div, c0Raw1D_eq_div, c0Hat1D_eq_div]
      rw [← mul_div_assoc, div_eq_div_iff hd2 hden]
      field_simp; ring
    · have hp0 : 0 < p := hp.1
      have hpos : HasSum (fun k : ℕ ↦ p ^ (3 * (k + 1))) (p ^ 3 / (1 - p ^ 3)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hp3).mul_left (p ^ 3)
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun k ↦ by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      have hsumm : Summable (fun x : ℤ ↦ dfsScalarField2D p (x : ℝ) 0) := by
        have hnat : Summable (fun k : ℕ ↦ dfsScalarField2D p (k : ℝ) 0) := by
          rw [← summable_nat_add_iff 1]
          refine hpos.summable.congr fun k ↦ ?_
          rw [hfx, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity), ← Real.rpow_natCast]
          push_cast; rfl
        exact Summable.of_nat_of_neg (by simpa using hnat) (by
          simpa [Int.cast_neg, (dfsScalarField2D_symmetries p _ 0).1] using hnat)
      rw [tsum_int_of_even hsumm fun x ↦ by
        simpa [Int.cast_neg] using (dfsScalarField2D_symmetries p (x : ℝ) 0).1]
      rw [Int.cast_zero, (dfsScalarField2D_symmetries p 0 0).2.2.2.1]
      have htail : (∑' k : ℕ, dfsScalarField2D p (((k : ℤ) + 1 : ℤ) : ℝ) 0) =
          p ^ 3 / (1 - p ^ 3) := by
        rw [← hpos.tsum_eq]
        refine tsum_congr fun k ↦ ?_
        rw [hfx, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity),
          ← Real.rpow_natCast]
        push_cast; rfl
      rw [htail, c1Raw1D_eq_div]
      have : 1 - p ^ 3 ≠ 0 := h1p3.ne'
      field_simp; ring
    · have hp0 : 0 < p := hp.1
      simp only [rangeNormalize_eq_mul_div, c1Raw1D_eq_div, c1Hat1D_eq_div]
      have h1 : 1 - p ^ 3 ≠ 0 := h1p3.ne'
      have h2 : -(n : ℝ) * p ^ 3 + (n : ℝ) + p ^ 3 + 1 ≠ 0 := by
        have : -(n : ℝ) * p ^ 3 + (n : ℝ) + p ^ 3 + 1 = (n : ℝ) * (1 - p ^ 3) + p ^ 3 + 1 := by
          ring
        rw [this]; positivity
      have h3 : (1 + p ^ 3) / (1 - p ^ 3) + (n : ℝ) ≠ 0 := by positivity
      rw [← mul_div_assoc, div_eq_div_iff h3 h2]
      field_simp; ring
  · have hrat : Tendsto (fun p : ℝ ↦ (3 / 2) * ((1 + p ^ 3) / (p ^ 2 + p + 1)))
        (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun p : ℝ ↦ (3 / 2) * ((1 + p ^ 3) / (p ^ 2 + p + 1))) 1 :=
        continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    have hprod := hrat.mul tendsto_log_div_sub_one_nhdsLT; rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    have hp0 : 0 < p := hp.1
    have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.2.ne
    have hq : p ^ 2 + p + 1 ≠ 0 := by positivity
    have hf3 : 1 - p ^ 3 = -(p - 1) * (p ^ 2 + p + 1) := by ring
    simp only [c1Raw1D_eq_div, c0Raw1D_eq_div, hf3]
    field_simp

/-- Discrete intermediate-value property for 1D induced walks: any walk from `a` to `b` in
`(grid1DGraph n).induce S` forces every `z : Fin n` with `(a : ℕ) ≤ (z : ℕ) ≤ (b : ℕ)` to lie in
`S` and be reachable from `a`. -/
private lemma grid1D_reachable_interval {n : ℕ} {S : Finset (Fin n)}
    {a b : {x : Fin n // x ∈ S}}
    (hreach : ((grid1DGraph n).induce (S : Set (Fin n))).Reachable a b) :
    ∀ z : Fin n, (a.1 : ℕ) ≤ (z : ℕ) → (z : ℕ) ≤ (b.1 : ℕ) →
      ∃ hz : z ∈ S, ((grid1DGraph n).induce (S : Set (Fin n))).Reachable a ⟨z, hz⟩ := by
  obtain ⟨w⟩ := hreach
  induction w with
  | @nil u =>
    intro z h1 h2
    have hza : z = u.1 := Fin.ext (by omega)
    exact ⟨hza ▸ u.2, by convert SimpleGraph.Reachable.refl u⟩
  | @cons x y c hxy _ ih =>
    intro z hxz hzc
    have hstep : |(x.1 : ℤ) - (y.1 : ℤ)| = 1 := hxy
    have hxy_cases : (y.1 : ℕ) = (x.1 : ℕ) + 1 ∨ (x.1 : ℕ) = (y.1 : ℕ) + 1 := by
      rcases abs_cases ((x.1 : ℤ) - (y.1 : ℤ)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    by_cases hzx : z = x.1
    · exact ⟨hzx ▸ x.2, by convert SimpleGraph.Reachable.refl x⟩
    · have hyz : (y.1 : ℕ) ≤ (z : ℕ) := by
        have : (z : ℕ) ≠ (x.1 : ℕ) := fun h ↦ hzx (Fin.ext h)
        omega
      rcases ih z hyz hzc with ⟨hz, hyr⟩
      have hedge : ((grid1DGraph n).induce (S : Set (Fin n))).Adj x y := hxy
      exact ⟨hz, hedge.reachable.trans hyr⟩

/-- Left endpoints of maximal contiguous runs in `S ⊆ Fin n` equals `clusterCount1D n S`. -/
private lemma clusterCount1D_eq_card_runStarts (n : ℕ) (S : Finset (Fin n)) :
    clusterCount1D n S =
      (S.filter fun x : Fin n ↦ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)).card := by
  classical
  set G := (grid1DGraph n).induce (S : Set (Fin n))
  set R := S.filter fun x : Fin n ↦ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)
  rw [clusterCount1D_eq_card, ← Fintype.card_coe R]; symm
  refine Fintype.card_of_bijective (f := fun r : {x // x ∈ R} ↦
    G.connectedComponentMk ⟨r.1, (mem_filter.mp (mem_coe.mp r.2)).1⟩) ⟨?_, ?_⟩
  · intro r₁ r₂ heq
    have h1 := mem_filter.mp (mem_coe.mp r₁.2)
    have h2 := mem_filter.mp (mem_coe.mp r₂.2)
    have hreach : G.Reachable ⟨r₁.1, h1.1⟩ ⟨r₂.1, h2.1⟩ :=
      SimpleGraph.ConnectedComponent.exact heq
    rcases lt_trichotomy (r₁.1 : ℕ) (r₂.1 : ℕ) with hlt | h0 | hgt
    · let pred : Fin n := ⟨(r₂.1 : ℕ) - 1, by omega⟩
      obtain ⟨hpS, _⟩ := grid1D_reachable_interval hreach pred (by dsimp [pred]; omega)
        (by dsimp [pred]; omega)
      exact absurd (by dsimp [pred]; omega) (h2.2 pred hpS)
    · exact Subtype.ext (Fin.ext h0)
    · let pred : Fin n := ⟨(r₁.1 : ℕ) - 1, by omega⟩
      obtain ⟨hpS, _⟩ := grid1D_reachable_interval hreach.symm pred (by dsimp [pred]; omega)
        (by dsimp [pred]; omega)
      exact absurd (by dsimp [pred]; omega) (h1.2 pred hpS)
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with | h v =>
    let compSet : Finset (Fin n) := S.filter fun x ↦
      ∃ hx : x ∈ S, G.Reachable ⟨x, hx⟩ v
    have hne : compSet.Nonempty := ⟨v.1, mem_filter.mpr ⟨v.2, v.2, SimpleGraph.Reachable.refl v⟩⟩
    let m : Fin n := compSet.min' hne
    have hm_mem := mem_filter.mp (min'_mem compSet hne)
    rcases hm_mem with ⟨hmS, _, hmv⟩
    have hmR : m ∈ R := by
      refine mem_filter.mpr ⟨hmS, fun y hyS hy_eq ↦ ?_⟩
      have hadj : G.Adj ⟨y, hyS⟩ ⟨m, hmS⟩ := by
        change |(y : ℤ) - (m : ℤ)| = 1
        rw [show (y : ℤ) - (m : ℤ) = -1 by omega]; norm_num
      have hy_comp : y ∈ compSet :=
        mem_filter.mpr ⟨hyS, hyS, hadj.reachable.trans hmv⟩
      have hle : (m : ℕ) ≤ (y : ℕ) := min'_le compSet y hy_comp
      omega
    exact ⟨⟨m, mem_coe.mpr hmR⟩, SimpleGraph.ConnectedComponent.sound hmv⟩

/-- **Exact 1D Aggregate Cluster Count and Average Cluster Size** (`main.tex:1918–1944, 2728`):
for every `1 ≤ k ≤ n`, `N(n, k) = (n - k + 1) * binom(n - 1, k - 1) = k * binom(n, k) *
(n - k + 1) / n`, `c(n, k) = n / (n - k + 1) = modelCluster n k`, and the `(n, 1)` matrix Moore
graph has identical average cluster size `avgClusterSize n 1 k = avgClusterSize1D n k`. -/
theorem exact_clusterCount_and_avgClusterSize_1D {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    totalClusterCount1D n k = (n - k + 1) * (n - 1).choose (k - 1) ∧
      totalClusterCount1D n k = k * n.choose k * (n - k + 1) / n ∧
      avgClusterSize1D n k = (n : ℝ) / ((n : ℝ) - (k : ℝ) + 1) ∧
      avgClusterSize n 1 k = avgClusterSize1D n k := by
  classical
  have hn1 : 1 ≤ n := hk1.trans hkn
  -- Double-count run starts `(S, x)` across `S ∈ states1DOfCard n k` and `x ∈ Fin n`
  have hdouble : totalClusterCount1D n k =
      ∑ x : Fin n, ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
        x ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)).card := by
    simp only [totalClusterCount1D_eq_sum, clusterCount1D_eq_card_runStarts, card_eq_sum_ones]
    trans ∑ S ∈ states1DOfCard n k, ∑ x : Fin n,
      if x ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ) then 1 else 0
    · exact sum_congr rfl fun S _ ↦ by
        rw [← sum_filter]; refine sum_congr (by ext x; simp) fun _ _ ↦ rfl
    · rw [sum_comm]; exact sum_congr rfl fun x _ ↦ by simp
  have hcount_zero : ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
      (⟨0, hn1⟩ : Fin n) ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ 0).card = (n - 1).choose (k - 1) := by
    let z0 : Fin n := ⟨0, hn1⟩
    let rest : Finset (Fin n) := univ.erase z0
    have hbij : ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
        z0 ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ 0).card = (rest.powersetCard (k - 1)).card := by
      refine card_bij (fun S _ ↦ S.erase z0) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_)
        fun T hT ↦ ?_
      · rcases mem_filter.mp hS with ⟨hSc, hz, _⟩
        refine mem_powersetCard.mpr ⟨erase_subset_erase z0 (subset_univ S), ?_⟩
        rw [card_erase_of_mem hz, (mem_filter.mp hSc).2]
      · have hz1 := (mem_filter.mp h₁).2.1
        have hz2 := (mem_filter.mp h₂).2.1
        rw [← insert_erase hz1, ← insert_erase hz2, heq]
      · rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hzT : z0 ∉ T := fun h ↦ notMem_erase z0 univ (hTsub h)
        refine ⟨insert z0 T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_insert_self z0 T, fun _ _ ↦ by omega⟩, erase_insert hzT⟩
        rw [card_insert_of_notMem hzT, hTcard]; omega
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ z0), card_univ, Fintype.card_fin]
  have hcount_pos : ∀ x : Fin n, 1 ≤ (x : ℕ) →
      ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
        x ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)).card = (n - 2).choose (k - 1) := by
    intro x hx
    let px : Fin n := ⟨(x : ℕ) - 1, by omega⟩
    have hpx_ne : px ≠ x := fun h ↦ by have := congrArg Fin.val h; dsimp [px] at this; omega
    let rest : Finset (Fin n) := (univ.erase x).erase px
    have hbij : ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
        x ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)).card = (rest.powersetCard (k - 1)).card := by
      refine card_bij (fun S _ ↦ S.erase x) (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_)
        fun T hT ↦ ?_
      · rcases mem_filter.mp hS with ⟨hSc, hxS, hno⟩
        have hpxS : px ∉ S := fun h ↦ hno px h (by dsimp [px]; omega)
        refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, ?_⟩
        · rcases mem_erase.mp hu with ⟨hux, huS⟩
          exact mem_erase.mpr ⟨fun hup ↦ hpxS (hup ▸ huS), mem_erase.mpr ⟨hux, mem_univ u⟩⟩
        · rw [card_erase_of_mem hxS, (mem_filter.mp hSc).2]
      · rw [← insert_erase (mem_filter.mp h₁).2.1, ← insert_erase (mem_filter.mp h₂).2.1, heq]
      · rcases mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
        have hxT : x ∉ T := fun h ↦ (mem_erase.mp (mem_erase.mp (hTsub h)).2).1 rfl
        have hpxT : px ∉ T := fun h ↦ (mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert x T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_insert_self x T, fun y hy hyeq ↦ ?_⟩, erase_insert hxT⟩
        · rw [card_insert_of_notMem hxT, hTcard]; omega
        · have hypx : y = px := Fin.ext (by dsimp [px]; omega)
          subst hypx
          rcases mem_insert.mp hy with h | h
          · exact hpx_ne h
          · exact hpxT h
    have hpx_in : px ∈ univ.erase x := mem_erase.mpr ⟨hpx_ne, mem_univ px⟩
    rw [hbij, card_powersetCard, card_erase_of_mem hpx_in, card_erase_of_mem (mem_univ x),
      card_univ, Fintype.card_fin, show n - 1 - 1 = n - 2 by omega]
  have hN : totalClusterCount1D n k = (n - k + 1) * (n - 1).choose (k - 1) := by
    rw [hdouble, ← add_sum_erase _ _ (mem_univ (⟨0, hn1⟩ : Fin n)), hcount_zero]
    have hrest : ∑ x ∈ univ.erase (⟨0, hn1⟩ : Fin n),
        ((states1DOfCard n k).filter fun S : Finset (Fin n) ↦
          x ∈ S ∧ ∀ y ∈ S, (y : ℕ) + 1 ≠ (x : ℕ)).card =
        (n - 1) * (n - 2).choose (k - 1) := by
      calc _ = ∑ _x ∈ univ.erase (⟨0, hn1⟩ : Fin n), (n - 2).choose (k - 1) :=
            sum_congr rfl fun x hx ↦ hcount_pos x (by
              have hne : x ≠ ⟨0, hn1⟩ := (mem_erase.mp hx).1
              have : (x : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
              omega)
        _ = (n - 1) * (n - 2).choose (k - 1) := by
            simp [card_erase_of_mem (mem_univ _)]
    rw [hrest]
    -- Binomial absorption: `(n - 1) * choose(n - 2, k - 1) = (n - k) * choose(n - 1, k - 1)`
    have habs : (n - 1) * (n - 2).choose (k - 1) = (n - k) * (n - 1).choose (k - 1) := by
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · have hk_eq : k = 1 := by omega
        subst hk_eq; simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [add_tsub_cancel_right, show m + 2 - 1 = m + 1 by omega,
          show m + 2 - (j + 1) = m + 1 - j by omega]
        have h1 := _root_.Nat.add_one_mul_choose_eq m j
        have h2 := _root_.Nat.choose_succ_right_eq (m + 1) j
        linarith
    rw [habs, show (n - k + 1) * (n - 1).choose (k - 1) =
      (n - 1).choose (k - 1) + (n - k) * (n - 1).choose (k - 1) by
      obtain ⟨d, hd⟩ : ∃ d, n - k = d := ⟨n - k, rfl⟩; rw [hd]; ring]
  have hmul_n : n * (n - 1).choose (k - 1) = k * n.choose k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [add_tsub_cancel_right]
    have h1 := _root_.Nat.add_one_mul_choose_eq m j
    linarith
  have hN_div : totalClusterCount1D n k = k * n.choose k * (n - k + 1) / n := by
    calc totalClusterCount1D n k
        = (n - 1).choose (k - 1) * (n - k + 1) := by rw [hN, mul_comm]
      _ = n * ((n - 1).choose (k - 1) * (n - k + 1)) / n :=
          (_root_.Nat.mul_div_cancel_left _ hn1).symm
      _ = k * n.choose k * (n - k + 1) / n := by rw [← mul_assoc, hmul_n]
  have havg : avgClusterSize1D n k = (n : ℝ) / ((n : ℝ) - (k : ℝ) + 1) := by
    have hch_pos : 0 < (n - 1).choose (k - 1) := _root_.Nat.choose_pos (by omega)
    have hch_ne : ((n - 1).choose (k - 1) : ℝ) ≠ 0 := by positivity
    have hkr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hsub_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) + 1 := by linarith
    have hkn_cast : ((k * n.choose k : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast hmul_n.symm
    rw [avgClusterSize1D_eq_div, totalClusterSize1D_eq, hN, hkn_cast, Nat.cast_mul,
      Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
    field_simp
  -- Identify `avgClusterSize n 1 k = avgClusterSize1D n k` via `grid1DGraphIsoMoore n`
  have hiso_avg : avgClusterSize n 1 k = avgClusterSize1D n k := by
    rw [avgClusterSize_eq_div, avgClusterSize1D_eq_div, totalClusterSize_eq, totalClusterSize1D_eq,
      mul_one]
    congr 2
    rw [totalClusterCount_eq_sum, totalClusterCount1D_eq_sum]
    let e : Fin n ≃ Fin n × Fin 1 := (grid1DGraphIsoMoore n).toEquiv
    refine (sum_bij (fun S _ ↦ S.map e.toEmbedding) (fun S hS ↦ ?_)
      (fun S₁ _ S₂ _ h ↦ map_injective e.toEmbedding h)
      (fun T hT ↦ ⟨T.map e.symm.toEmbedding, ?_, ?_⟩) fun S _ ↦ ?_).symm
    · exact mem_filter.mpr ⟨mem_univ _, by rw [card_map, (mem_filter.mp hS).2]⟩
    · exact mem_filter.mpr ⟨mem_univ _, by rw [card_map, (mem_filter.mp hT).2]⟩
    · ext p; simp [e]
    · simp only [clusterCount1D_eq_card, clusterCount_eq_card]
      let gIso : (grid1DGraph n).induce (S : Set (Fin n)) ≃g
          (mooreGridGraph n 1).induce ((S.map e.toEmbedding : Finset _) : Set _) :=
        { toFun := fun u ↦ ⟨e u.1, mem_coe.mpr (mem_map.mpr ⟨u.1, u.2, rfl⟩)⟩
          invFun := fun v ↦ ⟨e.symm v.1, by
            rcases mem_map.mp v.2 with ⟨x, hx, hxe⟩
            simpa [← hxe] using hx⟩
          left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
          right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
          map_rel_iff' := (grid1DGraphIsoMoore n).map_rel_iff }
      exact Fintype.card_congr gIso.connectedComponentEquiv
  exact ⟨hN, hN_div, havg, hiso_avg⟩

/-- Explicit small-`k` 1D average cluster sizes `c(n, 1) = 1`, `c(n, 2) = n / (n - 1)`,
`c(n, 3) = n / (n - 2)`, `c(n, 4) = n / (n - 3)` (`main.tex:1922–1941`). -/
theorem avgClusterSize1D_small_k {n : ℕ} :
    (1 ≤ n → avgClusterSize1D n 1 = 1) ∧
      (2 ≤ n → avgClusterSize1D n 2 = (n : ℝ) / ((n : ℝ) - 1)) ∧
      (3 ≤ n → avgClusterSize1D n 3 = (n : ℝ) / ((n : ℝ) - 2)) ∧
      (4 ≤ n → avgClusterSize1D n 4 = (n : ℝ) / ((n : ℝ) - 3)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hne : (n : ℝ) ≠ 0 := by positivity
    simpa [div_self hne] using (exact_clusterCount_and_avgClusterSize_1D le_rfl h).2.2.1
  · rw [(exact_clusterCount_and_avgClusterSize_1D (by omega) h).2.2.1]; push_cast; ring_nf
  · rw [(exact_clusterCount_and_avgClusterSize_1D (by omega) h).2.2.1]; push_cast; ring_nf
  · rw [(exact_clusterCount_and_avgClusterSize_1D (by omega) h).2.2.1]; push_cast; ring_nf

/-! ### §4.2 1D Expected Iterations for Process Termination (`main.tex:1958–2001`) -/

/-- **Exact 1D Percolation, Terminal-State Count, CDF, PMF, and Coupon-Collector Expectation**
(`main.tex:1958–2001`): in a 1D system of length `n ≥ 1`, a state percolates iff `S = univ`,
`terminalStates1D n k = terminalStateCount n 1 k = if k = n then 1 else 0`, the exact CDF is
`Pr[I_n ≤ i] = (n! / n^i) * S(i, n)`, the exact PMF is
`Pr[I_n = i + 1] = (n! / n^i) * S(i, n - 1)`, the exact expected termination time is
`E[I_n] = n * H_n = Θ(n log n)`, and the expected iterations to occupy `k ≤ n` cells equals
`I(n, k) = n * (H_n - H_{n - k})`. -/
theorem termination_expectation_1D {n : ℕ} (hn : 1 ≤ n) :
    (∀ S : Finset (Fin n), percolates1D n S ↔ S = univ) ∧
    (∀ k : ℕ, terminalStates1D n k = (if k = n then 1 else 0) ∧
      terminalStateCount n 1 k = (if k = n then 1 else 0)) ∧
    (∀ i : ℕ, terminationCDF n 1 i =
      (n.factorial : ℝ) / (n : ℝ) ^ i * (Nat.stirlingSecond i n : ℝ) ∧
      terminationCDF n 1 (i + 1) - terminationCDF n 1 i =
        (n.factorial : ℝ) / (n : ℝ) ^ (i + 1) * (Nat.stirlingSecond i (n - 1) : ℝ)) ∧
    HasSum (fun i : ℕ ↦ 1 - terminationCDF n 1 i) (fullExpectedIters n) ∧
    HasSum (fun i : ℕ ↦ (terminationCDF n 1 (i + 1) - terminationCDF n 1 i) * ((i + 1 : ℕ) : ℝ))
      (fullExpectedIters n) ∧
    (∀ k ≤ n, HasSum (fun i : ℕ ↦ ∑ j ∈ range k, distinctOccupancyProb n i j)
      (partialExpectedIters n k)) := by
  classical
  have hperc1D : ∀ S : Finset (Fin n), percolates1D n S ↔ S = univ := by
    intro S
    refine ⟨fun ⟨u, v, hu, hv, hr⟩ ↦ eq_univ_of_forall fun z ↦ ?_, fun hS ↦ ?_⟩
    · exact (grid1D_reachable_interval hr z (by omega) (by omega)).1
    · subst hS
      have hwalk : ∀ (m : ℕ) (hm : m < n),
          ((grid1DGraph n).induce ((univ : Finset (Fin n)) : Set _)).Reachable
            ⟨⟨0, hn⟩, mem_univ _⟩ ⟨⟨m, hm⟩, mem_univ _⟩ := by
        intro m; induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ r ihr =>
          intro hr
          exact (ihr (by omega)).trans (SimpleGraph.Adj.reachable
            (by change |(r : ℤ) - ((r + 1 : ℕ) : ℤ)| = 1
                rw [show (r : ℤ) - ((r + 1 : ℕ) : ℤ) = -1 by push_cast; ring]; norm_num))
      exact ⟨⟨⟨0, hn⟩, mem_univ _⟩, ⟨⟨n - 1, by omega⟩, mem_univ _⟩, rfl, rfl,
        hwalk (n - 1) (by omega)⟩
  have hperc_mat : ∀ T : Finset (Fin n × Fin 1), percolates n 1 T ↔ T = univ := by
    intro T
    let S : Finset (Fin n) := T.image Prod.fst
    have hTS : T = S.map (grid1DGraphIsoMoore n).toEquiv.toEmbedding := by
      ext ⟨p1, p2⟩; rw [Subsingleton.elim p2 0]
      refine ⟨fun h ↦ mem_map.mpr ⟨p1, mem_image_of_mem _ h, rfl⟩, fun h ↦ ?_⟩
      rcases mem_map.mp h with ⟨a, ha, hae⟩
      rcases mem_image.mp ha with ⟨⟨q1, q2⟩, hq, rfl⟩
      have : q1 = p1 := congrArg Prod.fst hae
      subst this; rwa [Subsingleton.elim q2 0] at hq
    rw [hTS]
    constructor
    · rintro ⟨u, v, hu, hv, ⟨w⟩⟩
      have hmemS : ∀ z : {p // p ∈ S.map (grid1DGraphIsoMoore n).toEquiv.toEmbedding},
          z.1.1 ∈ S := fun z ↦ by
        rcases mem_map.mp z.2 with ⟨x, hx, hxe⟩
        have : x = z.1.1 := congrArg Prod.fst hxe
        exact this ▸ hx
      have hlift : ∀ {a b},
          ((mooreGridGraph n 1).induce _).Walk a b →
          ((grid1DGraph n).induce (S : Set _)).Reachable
            ⟨a.1.1, hmemS a⟩ ⟨b.1.1, hmemS b⟩ := by
        intro a b q; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hxy0 : (mooreGridGraph n 1).Adj (x.1.1, 0) (y.1.1, 0) := by
            have hx0 : x.1 = (x.1.1, 0) := Prod.ext rfl (Subsingleton.elim x.1.2 0)
            have hy0 : y.1 = (y.1.1, 0) := Prod.ext rfl (Subsingleton.elim y.1.2 0)
            have hraw : (mooreGridGraph n 1).Adj x.1 y.1 := hxy
            rwa [hx0, hy0] at hraw
          have hadj : ((grid1DGraph n).induce (S : Set _)).Adj
              ⟨x.1.1, hmemS x⟩ ⟨y.1.1, hmemS y⟩ :=
            (grid1DGraphIsoMoore n).map_rel_iff.mp hxy0
          exact hadj.reachable.trans ih
      have hSuniv : S = univ := (hperc1D S).mp ⟨_, _, hu, hv, hlift w⟩
      rw [hSuniv]; ext ⟨p1, p2⟩; rw [Subsingleton.elim p2 0]
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_map.mpr ⟨p1, mem_univ _, rfl⟩⟩
    · intro huniv
      have hSuniv : S = univ := eq_univ_of_forall fun i ↦ by
        have : ((i, (0 : Fin 1))
          : Fin n × Fin 1) ∈ S.map (grid1DGraphIsoMoore n).toEquiv.toEmbedding := by
          rw [huniv]; exact mem_univ _
        rcases mem_map.mp this with ⟨j, hj, hje⟩
        have hji : j = i := congrArg Prod.fst hje
        exact hji ▸ hj
      rcases (hperc1D S).mpr hSuniv with ⟨u, v, hu, hv, ⟨w⟩⟩
      set TM := S.map (grid1DGraphIsoMoore n).toEquiv.toEmbedding
      have hmT : ∀ x : {z // z ∈ S}, (x.1, (0 : Fin 1)) ∈ TM :=
        fun x ↦ mem_map.mpr ⟨x.1, x.2, rfl⟩
      have hlift : ∀ {a b : {z // z ∈ S}}, ((grid1DGraph n).induce (S : Set _)).Walk a b →
          ((mooreGridGraph n 1).induce (TM : Set _)).Reachable
            ⟨(a.1, 0), hmT a⟩ ⟨(b.1, 0), hmT b⟩ := by
        intro a b q; induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          have hadj : ((mooreGridGraph n 1).induce (TM : Set _)).Adj
              ⟨(x.1, 0), hmT x⟩ ⟨(y.1, 0), hmT y⟩ :=
            (grid1DGraphIsoMoore n).map_rel_iff.mpr hxy
          exact hadj.reachable.trans ih
      exact ⟨_, _, hu, hv, hlift w⟩
  have hterm : ∀ k : ℕ, terminalStates1D n k = (if k = n then 1 else 0) ∧
      terminalStateCount n 1 k = (if k = n then 1 else 0) := by
    intro k
    refine ⟨?_, ?_⟩
    · simp only [terminalStates1D_eq_card, states1DOfCard_eq_filter, filter_filter]
      split_ifs with hkn
      · rw [hkn]
        have : (univ.filter fun S : Finset (Fin n) ↦ S.card = n ∧ percolates1D n S) = {univ} := by
          ext S; simp only [mem_filter, mem_univ, true_and, mem_singleton, hperc1D]
          exact ⟨And.right, fun h ↦ ⟨by simp [h], h⟩⟩
        rw [this, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro S _ ⟨hc, hp⟩
        rw [(hperc1D S).mp hp, card_univ, Fintype.card_fin] at hc
        exact hkn hc.symm
    · simp only [terminalStateCount_eq_card, statesOfCard_eq_filter, filter_filter]
      split_ifs with hkn
      · rw [hkn]
        have : (univ.filter fun T : Finset (Fin n × Fin 1) ↦
            T.card = n ∧ percolates n 1 T) = {univ} := by
          ext T; simp only [mem_filter, mem_univ, true_and, mem_singleton, hperc_mat]
          exact ⟨And.right, fun h ↦ ⟨by simp [h], h⟩⟩
        rw [this, card_singleton]
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro T _ ⟨hc, hp⟩
        rw [(hperc_mat T).mp hp, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_one] at hc
        exact hkn hc.symm
  have hcdf_eq : ∀ i : ℕ, terminationCDF n 1 i = distinctOccupancyProb n i n := by
    intro i
    simp only [terminationCDF_eq_sum, mul_one, fun j ↦ (hterm j).2]
    by_cases hin : n ≤ i
    · rw [sum_eq_single n (fun j _ hjn ↦ by simp [hjn])
        (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot)]
      simp [_root_.Nat.choose_self]
    · rw [sum_eq_zero fun j hj ↦ by
        have hjn : j ≠ n := by have := mem_range.mp hj; omega
        simp [hjn], distinctOccupancyProb_eq_uniform,
        UniformOccupancy.uniformDistinctProb_eq_zero_of_iter_lt (by omega)]
  have hcdf_pmf : ∀ i : ℕ,
      terminationCDF n 1 i = (n.factorial : ℝ) / (n : ℝ) ^ i * (Nat.stirlingSecond i n : ℝ) ∧
      terminationCDF n 1 (i + 1) - terminationCDF n 1 i =
        (n.factorial : ℝ) / (n : ℝ) ^ (i + 1) * (Nat.stirlingSecond i (n - 1) : ℝ) := by
    intro i
    rw [hcdf_eq i, hcdf_eq (i + 1)]
    exact ⟨UniformOccupancy.uniformDistinctProb_self n i,
      by simpa using UniformOccupancy.uniformDistinctProb_self_sub_pred hn
           (i := i + 1) (by omega)⟩
  have htail : HasSum (fun i : ℕ ↦ 1 - terminationCDF n 1 i) (fullExpectedIters n) :=
    (UniformOccupancy.hasSum_couponCollector_tail (show 0 < n by omega)).congr_fun fun i ↦ by
      rw [hcdf_eq, distinctOccupancyProb_eq_uniform, UniformOccupancy.uniformDistinctProb_self]
  have hmono : Monotone (terminationCDF n 1) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hdiff := (hcdf_pmf m).2
      have hnn : 0 ≤ terminationCDF n 1 (m + 1) - terminationCDF n 1 m := by
        rw [hdiff]; positivity
      linarith
  have hexp : HasSum
      (fun i : ℕ ↦ (terminationCDF n 1 (i + 1) - terminationCDF n 1 i) * ((i + 1 : ℕ) : ℝ))
      (fullExpectedIters n) := by
    convert stopping_time_expectation_eq_tsum_tail hmono
      (fun i ↦ ((terminationCDF_bounds hn le_rfl).2 i).2) htail.summable using 1
    exact htail.tsum_eq.symm
  refine ⟨hperc1D, hterm, hcdf_pmf, htail, hexp, fun k hkn ↦ ?_⟩
  refine (UniformOccupancy.hasSum_partialCouponCollector_tail
    (show 0 < n by omega) hkn).congr_fun fun i ↦ ?_
  by_cases hki : k ≤ i
  · have htot := UniformOccupancy.sum_uniformDistinctProb (show 0 < n by omega) i
    have hsp : range (i + 1) = range k ∪ Icc k i := by
      ext j; simp only [mem_range, mem_union, mem_Icc]; omega
    have hdj : Disjoint (range k) (Icc k i) :=
      disjoint_left.mpr fun j h1 h2 ↦ by
        have := mem_range.mp h1; have := (mem_Icc.mp h2).1; omega
    rw [hsp, sum_union hdj] at htot
    simp only [distinctOccupancyProb_eq_uniform]; linarith
  · have he : Icc k i = ∅ := Icc_eq_empty hki
    rw [he, sum_empty, sub_zero]
    symm
    rw [← UniformOccupancy.sum_uniformDistinctProb (show 0 < n by omega) i]
    refine sum_subset (range_mono (by omega : i + 1 ≤ k)) fun j _ hji ↦ ?_
    rw [mem_range] at hji
    exact UniformOccupancy.uniformDistinctProb_eq_zero_of_iter_lt (by omega)

/-- Coupon-collector asymptotic rate `fullExpectedIters n = n H_n = Θ(n log n)`
(`main.tex:1996`). -/
theorem fullExpectedIters_isTheta_mul_log :
    fullExpectedIters =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  refine ⟨Asymptotics.IsBigO.of_bound 3 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      hlog2.le.trans (Real.log_le_log zero_lt_two hn2)
    have hh : (harmonic n : ℝ) ≤ 3 * Real.log (n : ℝ) :=
      (harmonic_le_one_add_log n).trans (by linarith)
    have hh_pos : (0 : ℝ) < (harmonic n : ℝ) :=
      lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
        (log_add_one_le_harmonic n)
    have hnn : 0 ≤ fullExpectedIters n := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
      abs_of_pos (mul_pos (by linarith) (by linarith)), fullExpectedIters_eq_coupon,
      UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    calc (n : ℝ) * (harmonic n : ℝ) ≤ (n : ℝ) * (3 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hh (by linarith)
      _ = 3 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hh : Real.log (n : ℝ) ≤ (harmonic n : ℝ) :=
      (Real.log_le_log (by linarith : (0 : ℝ) < n)
        (by exact_mod_cast (show n ≤ n + 1 by omega))).trans (log_add_one_le_harmonic n)
    have hh_pos : (0 : ℝ) < (harmonic n : ℝ) :=
      lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
        (log_add_one_le_harmonic n)
    have hnn : 0 ≤ fullExpectedIters n := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by linarith) (Real.log_pos (by linarith))),
      abs_of_nonneg hnn, one_mul, fullExpectedIters_eq_coupon,
        UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    exact mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ n)

/-! ### §4.3 1D Worst-Case Time Complexity (`main.tex:2015–2128`) -/

/-- **1D Worst-Case Continuous and Discrete Time Complexity** (`main.tex:2015–2128`): both the
integral `∫_0^{n H_n} worstCaseIterCost n t` and the discrete sum `∑_{i=0}^{⌊n H_n⌋}` satisfy
`T_worst(n) / n^2 → 1 / 2` (so `T_worst(n) = Θ(n^2)`) and `T_worst(n) / (n H_n)^2 → 0`. -/
theorem worstCase_complexity_1D :
    (∀ n ≥ 2, ∀ I : ℝ, (∫ t in (0 : ℝ)..I, worstCaseIterCost n t) = worstCaseClosedInt n I) ∧
    (∀ n ≥ 2, ∀ L : ℕ, worstCaseDiscSum n L = worstCaseClosedDisc n (L : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedInt n (fullExpectedIters n) / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedInt n (fullExpectedIters n) / (fullExpectedIters n) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ worstCaseDiscSum n ⌊fullExpectedIters n⌋₊ / (n : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) ∧
    (fun n : ℕ ↦ worstCaseDiscSum n ⌊fullExpectedIters n⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hw := worstCase_couponCollector_limits
  refine ⟨fun n hn ↦ (worstCase_closed_forms hn).1, fun n hn ↦ (worstCase_closed_forms hn).2,
    hw.1, hw.2.1, hw.2.2.2.2, Asymptotics.IsBigO.of_bound 1 ?_,
    Asymptotics.IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hw.2.2.2.2.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      eventually_ge_atTop 1] with n hlt hn
    have hnsq : 0 < (n : ℝ) ^ 2 := by positivity
    have hle : worstCaseDiscSum n ⌊fullExpectedIters n⌋₊ ≤ (n : ℝ) ^ 2 :=
      ((div_lt_one hnsq).mp hlt).le
    have hnn : 0 ≤ worstCaseDiscSum n ⌊fullExpectedIters n⌋₊ :=
      sum_nonneg fun i _ ↦ by
        simp only [worstCaseIterCost_eq_mul, expectedElements_eq_expectedDistinct,
          UniformOccupancy.expectedDistinctCount_eq_mul_one_sub]
        have hq : 0 ≤ 1 - 1 / (n : ℝ) :=
          sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n))
        have hq1 : (1 - 1 / (n : ℝ)) ^ (i : ℝ) ≤ 1 := by
          rw [Real.rpow_natCast]; exact pow_le_one₀ hq (sub_le_self 1 (by positivity))
        have hnr : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0), sub_sub_cancel]
        exact mul_nonneg (Real.rpow_nonneg hq _) (mul_nonneg hnr (by nlinarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_pos hnsq, one_mul]
    exact hle
  · filter_upwards [hw.2.2.2.2.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)),
      eventually_ge_atTop 1] with n hgt hn
    have hnsq : 0 < (n : ℝ) ^ 2 := by positivity
    have hge : (1 / 4) * (n : ℝ) ^ 2 ≤ worstCaseDiscSum n ⌊fullExpectedIters n⌋₊ :=
      ((lt_div_iff₀ hnsq).mp hgt).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnsq,
      abs_of_nonneg (le_trans (by positivity) hge)]
    linarith

/-! ### §4.4 1D Average-Case Time Complexity (`main.tex:2136–2650`) -/

/-- **1D Average-Case Complexity with Exact `c(n, k) = n / (n - k + 1)`** (`main.tex:2136–2222`):
both the continuous integral and the discrete sum converge in ratio to `1` against `n H_n`,
diverge to `+∞` when divided by `n`, and have asymptotic order `Θ(n log n)`. -/
theorem avgCase_exact_1D :
    Tendsto (fun n : ℕ ↦ avgCaseClosedInt n (fullExpectedIters n) / fullExpectedIters n)
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ avgCaseClosedInt n (fullExpectedIters n) / (n : ℝ))
      atTop atTop ∧
    Tendsto (fun n : ℕ ↦ avgCaseDiscSum n ⌊fullExpectedIters n⌋₊ / fullExpectedIters n)
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ avgCaseDiscSum n ⌊fullExpectedIters n⌋₊ / (n : ℝ))
      atTop atTop ∧
    (fun n : ℕ ↦ avgCaseDiscSum n ⌊fullExpectedIters n⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  have ha := avgCase_couponCollector_limits
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop :=
    UniformOccupancy.tendsto_harmonic_atTop
  have hhp : ∀ n : ℕ, 1 ≤ n → 0 < (harmonic n : ℝ) := fun n hn ↦
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
      (log_add_one_le_harmonic n)
  have hdiv_n : ∀ f : ℕ → ℝ, Tendsto (fun n ↦ f n / fullExpectedIters n) atTop (𝓝 1) →
      Tendsto (fun n ↦ f n / (n : ℝ)) atTop atTop := fun f hf ↦ by
    refine (hf.pos_mul_atTop one_pos hharm).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hh : (harmonic n : ℝ) ≠ 0 := (hhp n hn).ne'
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    field_simp
  have htheta_full : (fun n : ℕ ↦ avgCaseDiscSum n ⌊fullExpectedIters n⌋₊) =Θ[atTop]
      fullExpectedIters := by
    refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
    · filter_upwards [ha.2.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) < 2)), eventually_ge_atTop 1] with n hmem hn
      have hI : 0 < fullExpectedIters n := mul_pos (by positivity) (hhp n hn)
      have hle := ((div_lt_iff₀ hI).mp hmem.2).le
      have hge := ((lt_div_iff₀ hI).mp hmem.1).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hI,
        abs_of_nonneg (le_trans (by positivity) hge)]
      exact hle
    · filter_upwards [ha.2.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) < 2)), eventually_ge_atTop 1] with n hmem hn
      have hI : 0 < fullExpectedIters n := mul_pos (by positivity) (hhp n hn)
      have hge := ((lt_div_iff₀ hI).mp hmem.1).le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hI,
        abs_of_nonneg (le_trans (by positivity) hge)]
      linarith
  exact ⟨ha.1, hdiv_n _ ha.1, ha.2, hdiv_n _ ha.2,
    htheta_full.trans fullExpectedIters_isTheta_mul_log⟩

/-- **Counterexample to Literal `T_iter(n, i)` Sequence Formula** (`main.tex:2266`, see
`README.md` `## Formalization Notes`): at `n = 2, i = 0`, `T_iter(2, 0) = 2 / 3 ≠ 7 / 9 =
1 - 2 * (1 + 1 / 2)^0 / (2 + 1)^2`, and at `n = 2, i = 4`, `T_iter(2, 4) = 1 / 16 ≠ -1 / 8 =
1 - (1 + 1 / 2)^4 / (2 + 1)`. -/
theorem probIterCost1D_ne_shifted_formula :
    probIterCost1D 2 0 ≠ 1 - (2 : ℝ) * (1 + 1 / (2 : ℝ)) ^ (0 : ℕ) / ((2 : ℝ) + 1) ^ 2 ∧
      probIterCost1D 2 4 ≠ 1 - (1 + 1 / (2 : ℝ)) ^ (4 : ℕ) / ((2 : ℝ) + 1) := by
  have hs : ∀ i j, distinctOccupancyProb 2 i j =
      ((2 : ℕ).descFactorial j : ℝ) / (2 : ℝ) ^ i * (Nat.stirlingSecond i j : ℝ) := fun i j ↦ by
    simp only [distinctOccupancyProb_eq_uniform, UniformOccupancy.uniformDistinctProb_eq_div,
      Nat.cast_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [probIterCost1D_eq_sum, sum_range_one, hs, Nat.descFactorial_zero,
      _root_.Nat.stirlingSecond_zero]
    norm_num
  · have h24 : probIterCost1D 2 4 = 1 / 16 := by
      simp only [probIterCost1D_eq_sum, sum_range_succ, sum_range_zero, hs]
      have hs40 : _root_.Nat.stirlingSecond 4 0 = 0 := by decide
      have hs41 : _root_.Nat.stirlingSecond 4 1 = 1 := by decide
      have hs42 : _root_.Nat.stirlingSecond 4 2 = 7 := by decide
      have hd1 : (2 : ℕ).descFactorial 1 = 2 := rfl
      have hd2 : (2 : ℕ).descFactorial 2 = 2 := rfl
      have hd3 : (2 : ℕ).descFactorial 3 = 0 := rfl
      have hd4 : (2 : ℕ).descFactorial 4 = 0 := rfl
      rw [hs40, hs41, hs42, hd1, hd2, hd3, hd4]
      norm_num
    rw [h24]; norm_num

/-- **Exact Closed Form and Small-`i` Evaluations of Probabilistic Iteration Cost `T_iter(n, i)`**
(`main.tex:2251–2266`, sharp repair): for every `n ≥ 1` and `i : ℕ`,
`T_iter(n, i) = 1 - (1 + 1 / n)^i / (n + 1) + (n! / n^i) * S(i, n + 1)`, which simplifies to
`1 - (1 + 1 / n)^i / (n + 1)` for `0 ≤ i ≤ n` and yields all nine polynomial evaluations at
`main.tex:2256–2264`. -/
theorem probIterCost1D_exact_and_evaluations {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : ℕ, probIterCost1D n i =
      1 - (1 + 1 / (n : ℝ)) ^ i / ((n : ℝ) + 1) +
        ((n.factorial : ℝ) / (n : ℝ) ^ i) * (Nat.stirlingSecond i (n + 1) : ℝ)) ∧
    (∀ i ≤ n, probIterCost1D n i = 1 - (1 + 1 / (n : ℝ)) ^ i / ((n : ℝ) + 1)) ∧
    let x : ℝ := (n : ℝ)
    probIterCost1D n 0 = x / (x + 1) ∧
    probIterCost1D n 1 = (x - 1) / x ∧
    (2 ≤ n → probIterCost1D n 2 = ((x - 1) * x - 1) / x ^ 2) ∧
    (3 ≤ n → probIterCost1D n 3 = ((x - 2) * x * (x + 1) - 1) / x ^ 3) ∧
    (4 ≤ n → probIterCost1D n 4 = (x * (x * ((x - 1) * x - 3) - 3) - 1) / x ^ 4) ∧
    (5 ≤ n → probIterCost1D n 5 =
      (x ^ 2 + x + 1) * ((x - 3) * x * (x + 1) - 1) / x ^ 5) ∧
    (6 ≤ n → probIterCost1D n 6 =
      (x * (x * (x * (x * ((x - 1) * x - 5) - 10) - 10) - 5) - 1) / x ^ 6) ∧
    (7 ≤ n → probIterCost1D n 7 =
      (x * (x + 1) * (x * (x * (x * ((x - 2) * x - 4) - 11) - 9) - 6) - 1) / x ^ 7) ∧
    (8 ≤ n → probIterCost1D n 8 =
      (x * (x * (x * (x * (x * (x * ((x - 1) * x - 7) - 21) - 35) - 35) - 21) - 7) - 1) /
        x ^ 8) := by
  have hx : (n : ℝ) ≠ 0 := by positivity
  have hx1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hclosed : ∀ i : ℕ, probIterCost1D n i =
      1 - (1 + 1 / (n : ℝ)) ^ i / ((n : ℝ) + 1) +
        ((n.factorial : ℝ) / (n : ℝ) ^ i) * (Nat.stirlingSecond i (n + 1) : ℝ) :=
    fun i ↦ UniformOccupancy.sum_uniformDistinctProb_empty_div_succ (by omega : 0 < n) i
  have hshort : ∀ i ≤ n, probIterCost1D n i = 1 - (1 + 1 / (n : ℝ)) ^ i / ((n : ℝ) + 1) :=
    fun i hi ↦ UniformOccupancy.sum_uniformDistinctProb_empty_div_succ_of_le (by omega) hi
  refine ⟨hclosed, hshort, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hshort 0 (by omega)]; field_simp; ring
  · rw [hshort 1 hn]; field_simp
  · rw [hshort 2 h]; field_simp; ring
  · rw [hshort 3 h]; field_simp; ring
  · rw [hshort 4 h]; field_simp; ring
  · rw [hshort 5 h]; field_simp; ring
  · rw [hshort 6 h]; field_simp; ring
  · rw [hshort 7 h]; field_simp; ring
  · rw [hshort 8 h]; field_simp; ring

/-- **Probabilistic Average-Case Time Complexity (Printed Sum and Exact Unapproximated Sum)**
(`main.tex:2246, 2271–2306`): the finite geometric sum `main.tex:2271–2273` holds identically and
satisfies ratio limit `1` against `n H_n`, AND the exact unapproximated probabilistic runtime sum
`probAvgDiscSum1D n ⌊n H_n⌋` also satisfies `lim_{n → ∞} probAvgDiscSum1D n ⌊n H_n⌋ / (n H_n) = 1`
(hence `Θ(n log n)`). -/
theorem probAvgCase_complexity_1D :
    (∀ n ≥ 1, ∀ L : ℕ,
      ∑ i ∈ range (L + 1), (1 - (n : ℝ) * (1 + 1 / (n : ℝ)) ^ i / ((n : ℝ) + 1) ^ 2) =
        -((n : ℝ) ^ 2 * (1 / (n : ℝ) + 1) ^ (L + 1) * ((n : ℝ) / ((n : ℝ) + 1)) -
          (n : ℝ) ^ 2 * (L : ℝ) - 2 * (n : ℝ) ^ 2 +
          (n : ℝ) * (1 / (n : ℝ) + 1) ^ (L + 1) * ((n : ℝ) / ((n : ℝ) + 1)) -
          2 * (n : ℝ) * (L : ℝ) - 2 * (n : ℝ) - (L : ℝ) - 1) / ((n : ℝ) + 1) ^ 2) ∧
    Tendsto (fun n : ℕ ↦
      (-((n : ℝ) ^ 2 * (1 / (n : ℝ) + 1) ^ fullExpectedIters n -
        (n : ℝ) ^ 2 * fullExpectedIters n - 2 * (n : ℝ) ^ 2 +
        (n : ℝ) * (1 / (n : ℝ) + 1) ^ fullExpectedIters n -
        2 * (n : ℝ) * fullExpectedIters n - 2 * (n : ℝ) - fullExpectedIters n - 1) /
        ((n : ℝ) + 1) ^ 2) / fullExpectedIters n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ probAvgDiscSum1D n ⌊fullExpectedIters n⌋₊ / fullExpectedIters n)
      atTop (𝓝 1) := by
  have hharm : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop :=
    UniformOccupancy.tendsto_harmonic_atTop
  have hhp : ∀ n : ℕ, 1 ≤ n → 0 < (harmonic n : ℝ) := fun n hn ↦
    lt_of_lt_of_le (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega)))
      (log_add_one_le_harmonic n)
  refine ⟨fun n hn L ↦ ?_, ?_, ?_⟩
  · have hne : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hq1 : 1 + 1 / (n : ℝ) ≠ 1 := by simp [hne]
    simp_rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_div_assoc,
      ← mul_sum, ← sum_div, geom_sum_eq hq1 (L + 1), add_comm (1 / (n : ℝ)) 1]
    have hqsub : 1 + 1 / (n : ℝ) - 1 = 1 / (n : ℝ) := by ring
    rw [hqsub, pow_succ]
    push_cast; field_simp; ring
  · have hpow := UniformOccupancy.tendsto_one_add_inv_pow_couponCollectorTime_div
    have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hd : Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hi := hd.inv₀ one_ne_zero; rw [inv_one] at hi
      refine hi.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hterm1 : Tendsto (fun n : ℕ ↦
        -((1 + 1 / (n : ℝ)) ^ fullExpectedIters n / (n : ℝ)) *
          ((n : ℝ) / ((n : ℝ) + 1)) * (1 / (harmonic n : ℝ))) atTop (𝓝 0) := by
      simpa using (hpow.neg.mul h1).mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hharm)
    have hrem : Tendsto
        (fun n : ℕ ↦ (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) /
          (((n : ℝ) + 1) ^ 2 * fullExpectedIters n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hfull_atTop) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hI : 0 < fullExpectedIters n := mul_pos (by positivity) (hhp n hn)
        positivity
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hI : 0 < fullExpectedIters n := mul_pos (by positivity) (hhp n hn)
        rw [div_le_div_iff₀ (by positivity) hI]; nlinarith
    have hsum12 := (hterm1.add (tendsto_const_nhds (x := (1 : ℝ)))).add hrem
    simp only [zero_add, add_zero] at hsum12
    refine hsum12.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hh : (harmonic n : ℝ) ≠ 0 := (hhp n hn).ne'
    simp only [fullExpectedIters_eq_coupon, UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
    rw [add_comm (1 : ℝ) (1 / (n : ℝ))]
    generalize (1 / (n : ℝ) + 1) ^ ((n : ℝ) * (harmonic n : ℝ)) = P
    field_simp; ring
  · let K : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ))⌋₊
    have hlogH_div : Tendsto (fun n : ℕ ↦ Real.log (harmonic n : ℝ) / (harmonic n : ℝ))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hharm
    have hK_ratio : Tendsto (fun n : ℕ ↦ (K n : ℝ) / fullExpectedIters n) atTop (𝓝 1) := by
      have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
        Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm
      have hk_lo : Tendsto (fun n : ℕ ↦ 1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ) -
          1 / fullExpectedIters n) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlogH_div).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hfull_atTop)
      have hk_hi : Tendsto (fun n : ℕ ↦ 1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlogH_div
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hk_lo hk_hi ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hh_pos := hhp n (by omega)
        have hI : 0 < fullExpectedIters n := mul_pos (by positivity) hh_pos
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)))
        simp only [fullExpectedIters_eq_coupon,
          UniformOccupancy.couponCollectorTime_eq_mul_harmonic] at hI ⊢
        rw [show 1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ) -
            1 / ((n : ℝ) * (harmonic n : ℝ)) =
          ((n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) - 1) /
            ((n : ℝ) * (harmonic n : ℝ)) by
          have : (n : ℝ) ≠ 0 := by positivity
          have : (harmonic n : ℝ) ≠ 0 := hh_pos.ne'
          field_simp,
          div_le_div_iff_of_pos_right hI]
        dsimp only [K]; linarith
      · filter_upwards [hharm.eventually (eventually_gt_atTop 1),
          eventually_ge_atTop 2] with n hH hn
        have hsub_nn : 0 ≤ (harmonic n : ℝ) - Real.log (harmonic n : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hH)]
        have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hsub_nn)
        have hh_pos : 0 < (harmonic n : ℝ) := zero_lt_one.trans hH
        have hI : 0 < (n : ℝ) * (harmonic n : ℝ) := by positivity
        simp only [fullExpectedIters_eq_coupon,
          UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
        rw [show 1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ) =
          (n : ℝ) * ((harmonic n : ℝ) - Real.log (harmonic n : ℝ)) /
            ((n : ℝ) * (harmonic n : ℝ)) by field_simp,
          div_le_div_iff_of_pos_right hI]
        exact hle
    have hmean_K : Tendsto
        (fun n : ℕ ↦ 1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n)) atTop (𝓝 1) := by
      have hm := UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime
      have hdiv_atTop : Tendsto
          (fun n : ℕ ↦ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_
          (hm.pos_mul_atTop (Real.exp_pos (-Real.eulerMascheroniConstant)) hharm)
        filter_upwards [hharm.eventually (eventually_gt_atTop 1),
          eventually_ge_atTop 2] with n hH hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        set q : ℝ := 1 - 1 / (n : ℝ)
        have hq_pos : 0 < q := by simp only [q]; rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hq_lt1 : q < 1 := sub_lt_self 1 (by positivity)
        have hsub_nn : 0 ≤ (harmonic n : ℝ) - Real.log (harmonic n : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hH)]
        have hKle : (K n : ℝ) ≤ fullExpectedIters n - (n : ℝ) * Real.log (harmonic n : ℝ) := by
          have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hsub_nn)
          simp only [fullExpectedIters_eq_coupon,
            UniformOccupancy.couponCollectorTime_eq_mul_harmonic]; linarith
        have hqlog : Real.log q ≤ -1 / (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos hq_pos; simp only [q] at this
          linarith [show -1 / (n : ℝ) = -(1 / (n : ℝ)) by ring]
        have hboost : (harmonic n : ℝ) ≤ q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) := by
          rw [← Real.exp_log (zero_lt_one.trans hH)]
          set L : ℝ := Real.log (harmonic n : ℝ)
          rw [Real.rpow_def_of_pos hq_pos, Real.exp_le_exp]
          have hlnH : 0 < L := Real.log_pos hH
          have hm1 := mul_le_mul_of_nonneg_right hqlog
            (mul_nonneg (Nat.cast_nonneg n) hlnH.le)
          have hcancel : (-1 / (n : ℝ)) * ((n : ℝ) * L) = -L := by field_simp
          rw [hcancel] at hm1
          have hcomm : Real.log q * (-(n : ℝ) * L) = -(Real.log q * ((n : ℝ) * L)) := by ring
          rw [Real.log_exp, hcomm]; linarith
        calc (n : ℝ) * q ^ fullExpectedIters n * (harmonic n : ℝ)
            ≤ (n : ℝ) * q ^ fullExpectedIters n * q ^ (-(n : ℝ) * Real.log (harmonic n : ℝ)) :=
              mul_le_mul_of_nonneg_left hboost (mul_nonneg (Nat.cast_nonneg n)
                (Real.rpow_nonneg hq_pos.le _))
          _ = (n : ℝ) * q ^ (fullExpectedIters n - (n : ℝ) * Real.log (harmonic n : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hq_pos]
              congr 2; ring
          _ ≤ (n : ℝ) * q ^ (K n : ℝ) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hKle) (by linarith)
          _ = (n : ℝ) * q ^ K n := by rw [Real.rpow_natCast]
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop hdiv_atTop)
    have hfull_atTop : Tendsto fullExpectedIters atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop hharm
    have hlo_p : Tendsto (fun n : ℕ ↦ ((K n : ℝ) / fullExpectedIters n) *
        (1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n))) atTop (𝓝 1) := by
      simpa only [mul_one] using hK_ratio.mul hmean_K
    have hhi_p : Tendsto (fun n : ℕ ↦ 1 + 1 / fullExpectedIters n) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hfull_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_p hhi_p ?_ ?_
    · filter_upwards [hharm.eventually (eventually_gt_atTop 1),
        hmean_K.eventually (Ioi_mem_nhds zero_lt_one), eventually_ge_atTop 2] with n hH hpos_m hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hI : 0 < fullExpectedIters n := mul_pos (by linarith) (zero_lt_one.trans hH)
      have hK_le : K n ≤ ⌊fullExpectedIters n⌋₊ :=
        Nat.floor_mono (by
          simp only [fullExpectedIters_eq_coupon,
            UniformOccupancy.couponCollectorTime_eq_mul_harmonic]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.log_pos hH]) (by linarith))
      rw [mul_comm, mul_div_assoc', div_le_div_iff_of_pos_right hI, probAvgDiscSum1D_eq_sum]
      have hterm_nn : ∀ i, 0 ≤ probIterCost1D n i := fun i ↦
        sum_nonneg fun j _ ↦ by
          by_cases hjn : j ≤ n
          · have hjr : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
            exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hjr))
              (div_nonneg (by linarith) (by linarith)))
              (UniformOccupancy.uniformDistinctProb_nonneg n i j)
          · rw [distinctOccupancyProb_eq_uniform,
            UniformOccupancy.uniformDistinctProb_eq_zero_of_card_lt
              (by omega), mul_zero]
      have hcheb : ∀ i ≤ K n,
          1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n) ≤ probIterCost1D n i := by
        intro i hi
        have hq_pos : 0 < 1 - 1 / (n : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hpow_le : (1 - 1 / (n : ℝ)) ^ K n ≤ (1 - 1 / (n : ℝ)) ^ i :=
          pow_le_pow_of_le_one hq_pos.le (sub_le_self 1 (by positivity)) hi
        have hcb : 1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ i) ≤ probIterCost1D n i :=
          UniformOccupancy.one_sub_six_div_le_sum_uniformDistinctProb_empty_div_succ
            (by omega : 1 < n) i
        exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (pow_pos hq_pos _))
          (mul_le_mul_of_nonneg_left hpow_le (by linarith))) 1) hcb
      calc (1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n)) * (K n : ℝ)
          ≤ ∑ _i ∈ range (K n + 1), (1 - 6 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ K n)) := by
            simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            nlinarith
        _ ≤ ∑ i ∈ range (K n + 1), probIterCost1D n i :=
            sum_le_sum fun i hi ↦ hcheb i (_root_.Nat.lt_succ_iff.mp (mem_range.mp hi))
        _ ≤ ∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), probIterCost1D n i :=
            sum_le_sum_of_subset_of_nonneg (range_mono (_root_.Nat.succ_le_succ hK_le))
              fun i _ _ ↦ hterm_nn i
    · filter_upwards [hharm.eventually (eventually_gt_atTop 1), eventually_ge_atTop 1] with n hH hn
      have hI : 0 < fullExpectedIters n :=
        mul_pos (by positivity) (zero_lt_one.trans hH)
      have hterm_le1 : ∀ i, probIterCost1D n i ≤ 1 := fun i ↦ by
        calc probIterCost1D n i
            ≤ ∑ j ∈ range (i + 1), distinctOccupancyProb n i j := sum_le_sum fun j _ ↦ by
              by_cases hjn : j ≤ n
              · have hjr : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
                have hfac : (1 - (j : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (j : ℝ) + 1)) ≤ 1 := by
                  rw [show (1 - (j : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (j : ℝ) + 1)) =
                    ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (j : ℝ) + 1) by
                    have hne : (n : ℝ) ≠ 0 := by positivity
                    have hd : (n : ℝ) - (j : ℝ) + 1 ≠ 0 := by linarith
                    field_simp]
                  exact div_le_one_of_le₀ (by linarith) (by linarith)
                exact mul_le_of_le_one_left (UniformOccupancy.uniformDistinctProb_nonneg n i j)
                  hfac
              · rw [distinctOccupancyProb_eq_uniform,
                  UniformOccupancy.uniformDistinctProb_eq_zero_of_card_lt (by omega), mul_zero]
          _ = 1 := UniformOccupancy.sum_uniformDistinctProb (show 0 < n by omega) i
      rw [div_le_iff₀ hI, add_mul, one_mul, div_mul_cancel₀ _ hI.ne', probAvgDiscSum1D_eq_sum]
      calc ∑ i ∈ range (⌊fullExpectedIters n⌋₊ + 1), probIterCost1D n i
          ≤ ∑ _i ∈ range (⌊fullExpectedIters n⌋₊ + 1), (1 : ℝ) :=
            sum_le_sum fun i _ ↦ hterm_le1 i
        _ = (⌊fullExpectedIters n⌋₊ : ℝ) + 1 := by simp
        _ ≤ fullExpectedIters n + 1 := by linarith [Nat.floor_le hI.le]


end Papers.arxiv_2410_11874
