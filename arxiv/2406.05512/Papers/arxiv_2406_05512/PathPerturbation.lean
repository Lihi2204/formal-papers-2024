module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2406_05512.EigenvaluePerturbation
public import Papers.arxiv_2406_05512.ImplicitRootSeries
public import Papers.arxiv_2406_05512.PathSpectrum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Trigonometric Perturbation Series, Continuous Local Minima, Convexity, and Benchmark Centers

This module establishes the second-order trigonometric Rayleigh–Schrödinger expansions of the
perturbed path-graph Laplacian smallest eigenvalue for general `k`-port, `1`-port, and `2`-port
subsets, reconciles the trigonometric series with the rational algebraic second-order shift
coefficients, proves that the continuous `1`-port second-order shift on `ℝ` has a strict local
minimum at the physical center `(n + 1) / 2` when `n ≥ 3` is odd, proves the superlinearity
(convexity) of the optimal `2`-port shift over twice the `1`-port shift, and proves exact
non-monotonicity of optimal `1`-center vs `2`-center sets on the `11`-vertex benchmark graph of
`arXiv:2406.05512v1`, all under standard Lean axioms.

## Main declarations

- **Trigonometric `O(ε^3)` expansions & algebraic `β_2` identities**: `pathTrigBeta2`,
  `pathTrigBeta2_def`, `minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order`,
  `minEigenvalue_perturbedLaplacian_pathGraph_trig_card`,
  `minEigenvalue_perturbedLaplacian_pathGraph_singleton_trig`,
  `minEigenvalue_perturbedLaplacian_pathGraph_pair_trig`, `pathTrigBeta2_singleton_eq`,
  `pathTrigBeta2_singleton_opt_odd`, `pathTrigBeta2_pair_eq`, `pathTrigBeta2_pair_opt_even`.
- **Continuous `1`-port shift & strict local minimum**: `pathSingleContinuousShift`,
  `pathSingleContinuousShift_def`, `pathSingleContinuousShift_nat`,
  `deriv_pathSingleContinuousShift_center`, `deriv_deriv_pathSingleContinuousShift_center_pos`,
  `isStrictLocalMin_pathSingleContinuousShift_center`.
- **Superlinearity / convexity of `2`-port vs `1`-port shifts**:
  `pathGraph_two_ports_superlinear_quadratic`,
  `eventually_pathGraph_two_ports_gt_two_mul_one_port`.
- **Eleven-vertex benchmark non-monotonicity**: `eventually_figOneGraph_mplse_nonmonotonic`.

## Source correspondence

Corresponds to `arXiv:2406.05512` (`premain.tex`, `main.tex`, `proofs.tex`,
`appendix.tex`):
- `\label{lem:kports_path_EigenShift}` -> `pathTrigBeta2`,
  `minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order`,
  `minEigenvalue_perturbedLaplacian_pathGraph_trig_card`.
- `\label{lem:1port_path_EigenShift}` ->
  `minEigenvalue_perturbedLaplacian_pathGraph_singleton_trig`, `pathTrigBeta2_singleton_eq`,
  `pathSingleContinuousShift`, `pathSingleContinuousShift_nat`,
  `deriv_pathSingleContinuousShift_center`, `deriv_deriv_pathSingleContinuousShift_center_pos`,
  `isStrictLocalMin_pathSingleContinuousShift_center`.
- `\label{lem:2ports_path_EigenShift}` ->
  `minEigenvalue_perturbedLaplacian_pathGraph_pair_trig`, `pathTrigBeta2_pair_eq`.
- `\label{thm:1port_path_Eigenshift}` (1) -> `pathTrigBeta2_singleton_opt_odd`.
- `\label{thm:2ports_path_Eigenshift}` (1) -> `pathTrigBeta2_pair_opt_even`.
- `\label{thm:convexity}` -> `pathGraph_two_ports_superlinear_quadratic`,
  `eventually_pathGraph_two_ports_gt_two_mul_one_port`.
- `\label{fig:ChoosingInGraph}` -> `eventually_figOneGraph_mplse_nonmonotonic`.

-/

public section

open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_05512

open Asymptotics Filter Matrix Set SimpleGraph

/-! ### 1. Trigonometric `O(ε^3)` Perturbation Series and Algebraic `β_2` Identities -/

section TrigPerturbationSeries

/-- Second-order trigonometric Rayleigh–Schrödinger shift coefficient of the smallest eigenvalue
of `perturbedLaplacian (pathGraph n) ε S` for an arbitrary port subset `S : Finset (Fin n)`. -/
noncomputable def pathTrigBeta2 (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
    (∑ p ∈ S, Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ))) ^ 2 /
      (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
        ∑ i : Fin n, Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)

/-- Definitional unfolding of `pathTrigBeta2`. -/
theorem pathTrigBeta2_def (n : ℕ) (S : Finset (Fin n)) :
    pathTrigBeta2 n S =
      -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        (∑ p ∈ S, Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ))) ^ 2 /
          (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
            ∑ i : Fin n,
              Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) := by rfl

/-- Second-order trigonometric `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue` for `1 ≤ n` and any port
subset `S : Finset (Fin n)`. -/
theorem minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order
    {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue -
      (((S.card : ℝ) / (n : ℝ)) * ε + pathTrigBeta2 n S * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  let i₀ : Fin n := ⟨0, hn⟩
  have hw : ∀ k : Fin n,
      (pathGraph n).lapMatrix ℝ *ᵥ (SimpleGraph.pathLaplacianBasis n k).ofLp =
        SimpleGraph.pathLaplacianEigenvalue n k.1 •
          (SimpleGraph.pathLaplacianBasis n k).ofLp :=
    fun k ↦ SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis n k
  have hw0 : (SimpleGraph.pathLaplacianBasis n i₀).ofLp = lapConstUnitVec (Fin n) := by
    have : NeZero n := ⟨by omega⟩
    ext p
    have hi₀ : i₀ = 0 := Fin.ext rfl
    rw [hi₀]
    change SimpleGraph.pathLaplacianBasis n 0 p = lapConstUnitVec (Fin n) p
    rw [SimpleGraph.pathLaplacianBasis_zero_const, lapConstUnitVec_apply, Fintype.card_fin]
  have hlam0 : SimpleGraph.pathLaplacianEigenvalue n i₀.1 = 0 :=
    SimpleGraph.pathLaplacianEigenvalue_zero n
  have hlam_pos : ∀ j : Fin n, j ≠ i₀ → 0 < SimpleGraph.pathLaplacianEigenvalue n j.1 :=
    fun j hj ↦ by
      have hlt : i₀ < j := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
      simpa [i₀, hlam0] using pathLaplacianEigenvalue_strictMono_fin n hlt
  have hO := minEigenvalue_perturbedLaplacian_second_order_of_eigenbasis (pathGraph n)
    (SimpleGraph.pathLaplacianBasis n) hw hw0 hlam0 hlam_pos S
  have hset : Finset.univ.erase i₀ = Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      ne_eq, Fin.ext_iff, i₀]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : -(1 / (n : ℝ)) *
      (∑ j ∈ Finset.univ.erase i₀,
        (∑ p ∈ S, (SimpleGraph.pathLaplacianBasis n j).ofLp p) ^ 2 /
          SimpleGraph.pathLaplacianEigenvalue n j.1) =
      pathTrigBeta2 n S := by
    rw [hset, pathTrigBeta2_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
    set N : ℝ := ∑ i : Fin n,
      Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2
    have hN_eq : N = (n : ℝ) / 2 := by
      simpa [N, dotProduct, pathLapEigenvec_def, sq, hj0] using
        pathLapEigenvec_dotProduct_self n j
    have hnum : (∑ p ∈ S, (SimpleGraph.pathLaplacianBasis n j).ofLp p) ^ 2 =
        (∑ p ∈ S, Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ))) ^ 2 / N := by
      have hlin : ∑ p ∈ S, (SimpleGraph.pathLaplacianBasis n j).ofLp p =
          Real.sqrt (2 / (n : ℝ)) *
            ∑ p ∈ S, Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        change SimpleGraph.pathLaplacianBasis n j p = _
        rw [SimpleGraph.pathLaplacianBasis_apply]
        simp only [hj0, ↓reduceIte]
        congr 2; ring
      rw [hlin, mul_pow, Real.sq_sqrt (by positivity), hN_eq,
        show (2 : ℝ) / (n : ℝ) = ((n : ℝ) / 2)⁻¹ by field_simp [hn0], inv_mul_eq_div]
    rw [hnum, SimpleGraph.pathLaplacianEigenvalue_def, div_div]; ring
  refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [Fintype.card_fin, ← hsum_eq]; ring

/-- Second-order trigonometric `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue` when `S.card = k`. -/
theorem minEigenvalue_perturbedLaplacian_pathGraph_trig_card
    {n k : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n)} (hS : S.card = k) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue -
      (((k : ℝ) / (n : ℝ)) * ε + pathTrigBeta2 n S * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  subst hS; exact minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order hn S

/-- Single-port second-order trigonometric `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε {p}).minEigenvalue`. -/
theorem minEigenvalue_perturbedLaplacian_pathGraph_singleton_trig {n : ℕ} (p : Fin n) :
    let _ : Nonempty (Fin n) := ⟨p⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p}).minEigenvalue -
      ((1 / (n : ℝ)) * ε -
        (1 / (4 * (n : ℝ))) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
            Real.cos (Real.pi * (j.1 : ℝ) * ((p.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2 /
              (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
                ∑ i : Fin n,
                  Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)) *
          ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  have hn : 1 ≤ n := by have := p.isLt; omega
  refine (minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order hn {p}).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  simp only [Finset.card_singleton, Nat.cast_one, pathTrigBeta2_def, Finset.sum_singleton]; ring

/-- Two-port second-order trigonometric `O(ε^3)` expansion of
`(isHermitian_perturbedLaplacian (pathGraph n) ε {p₁, p₂}).minEigenvalue` for `p₁ ≠ p₂`. -/
theorem minEigenvalue_perturbedLaplacian_pathGraph_pair_trig
    {n : ℕ} {p₁ p₂ : Fin n} (hne : p₁ ≠ p₂) :
    let _ : Nonempty (Fin n) := ⟨p₁⟩
    (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁, p₂}).minEigenvalue -
      ((2 / (n : ℝ)) * ε -
        (1 / (4 * (n : ℝ))) *
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
            (Real.cos (Real.pi * (j.1 : ℝ) * ((p₁.1 : ℝ) + 1 / 2) / (n : ℝ)) +
              Real.cos (Real.pi * (j.1 : ℝ) * ((p₂.1 : ℝ) + 1 / 2) / (n : ℝ))) ^ 2 /
              (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
                ∑ i : Fin n,
                  Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)) *
          ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  intro _
  have hn : 1 ≤ n := by have := p₁.isLt; omega
  refine (minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order hn {p₁, p₂}).congr'
    (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  simp only [Finset.card_pair hne, Nat.cast_ofNat, pathTrigBeta2_def, Finset.sum_pair hne]; ring

private lemma eq_of_second_order_isBigO {f : ℝ → ℝ} {a₁ a₂ b₂ : ℝ}
    (ha : (fun ε : ℝ ↦ f ε - (a₁ * ε + a₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3))
    (hb : (fun ε : ℝ ↦ f ε - (a₁ * ε + b₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3)) :
    a₂ = b₂ := by
  by_contra hne
  have hd : 0 < |a₂ - b₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsub : (fun ε : ℝ ↦ (a₂ - b₂) * ε ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (hb.sub ha).congr' (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  obtain ⟨C, hC⟩ := hsub.bound
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hC
  set ε : ℝ := min (r / 2) (|a₂ - b₂| / (2 * (max C 0 + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hbound : ‖(a₂ - b₂) * ε ^ 2‖ ≤ C * ‖ε ^ 3‖ := hball hε_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hε_pos] at hbound
  have hC_le : C * ε ^ 3 ≤ max C 0 * ε * ε ^ 2 := by
    have : C ≤ max C 0 := le_max_left C 0
    have : 0 ≤ ε ^ 3 := by positivity
    nlinarith
  have hε_le : (max C 0 + 1) * ε ≤ |a₂ - b₂| / 2 := by
    have hle : ε ≤ |a₂ - b₂| / (2 * (max C 0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hle; linarith
  have hmul : max C 0 * ε * ε ^ 2 < (|a₂ - b₂| / 2) * ε ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have : 0 < |a₂ - b₂| * ε ^ 2 := by positivity
  linarith

/-- Exact identity between the trigonometric second-order shift `pathTrigBeta2 n {p}` and the
closed-form rational coefficient `pathSingleBeta2 n p` (`2 ≤ n`). -/
theorem pathTrigBeta2_singleton_eq {n : ℕ} (hn : 2 ≤ n) (p : Fin n) :
    pathTrigBeta2 n {p} = pathSingleBeta2 n p := by
  let _ : Nonempty (Fin n) := ⟨p⟩
  have h1 : (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p}).minEigenvalue -
      ((1 / (n : ℝ)) * ε + pathTrigBeta2 n {p} * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order
      (by omega : 1 ≤ n) {p}).congr' (Eventually.of_forall fun ε ↦ by simp) EventuallyEq.rfl
  have h2 : (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p}).minEigenvalue -
      ((1 / (n : ℝ)) * ε + pathSingleBeta2 n p * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton hn p).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [pathSingleBeta2_def]; ring)
      EventuallyEq.rfl
  exact eq_of_second_order_isBigO h1 h2

/-- At the physical center `pathSingleOptCenter n` of an odd path (`3 ≤ n`), `pathTrigBeta2`
simultaneously equals `-((n^2 - 1) / (12 n^2))` and the reduced `cos^2(π j / 2)` trigonometric
sum. -/
theorem pathTrigBeta2_singleton_opt_odd {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    let pstar : Fin n := pathSingleOptCenter n (by omega)
    pathTrigBeta2 n {pstar} = -(((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) ∧
      pathTrigBeta2 n {pstar} =
        -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          Real.cos (Real.pi * (j.1 : ℝ) / 2) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) := by
  intro pstar; rcases hn_odd with ⟨m, hm⟩
  have hp_val : pstar.1 = m := by simp only [pstar, pathSingleOptCenter_val, hm]; omega
  have hp_half : (pstar.1 : ℝ) + 1 / 2 = (n : ℝ) / 2 := by rw [hp_val, hm]; push_cast; ring
  have hp_one : (pstar.1 : ℝ) + 1 = ((n : ℝ) + 1) / 2 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by rw [pathTrigBeta2_singleton_eq (by omega) pstar, pathSingleBeta2_def, hp_one]; ring,
    ?_⟩
  rw [pathTrigBeta2_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_singleton, hp_half,
    show Real.pi * (j.1 : ℝ) * ((n : ℝ) / 2) / (n : ℝ) = Real.pi * (j.1 : ℝ) / 2 by
      field_simp [hn0]]

/-- Exact identity between the two-port trigonometric second-order shift
`pathTrigBeta2 n {p₁, p₂}` and the closed-form rational coefficient `pathDoubleBeta2 n p₁ p₂`
(`2 ≤ n`, `p₁.1 < p₂.1`). -/
theorem pathTrigBeta2_pair_eq {n : ℕ} (hn : 2 ≤ n) {p₁ p₂ : Fin n} (hp : p₁.1 < p₂.1) :
    pathTrigBeta2 n {p₁, p₂} = pathDoubleBeta2 n p₁ p₂ := by
  let _ : Nonempty (Fin n) := ⟨p₁⟩
  have hne : p₁ ≠ p₂ := fun h ↦ Nat.ne_of_lt hp (congrArg Fin.val h)
  have h1 : (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁, p₂}).minEigenvalue -
      ((2 / (n : ℝ)) * ε + pathTrigBeta2 n {p₁, p₂} * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (minEigenvalue_perturbedLaplacian_pathGraph_trig_second_order
      (by omega : 1 ≤ n) {p₁, p₂}).congr'
      (Eventually.of_forall fun ε ↦ by simp [Finset.card_pair hne]) EventuallyEq.rfl
  have h2 : (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {p₁, p₂}).minEigenvalue -
      ((2 / (n : ℝ)) * ε + pathDoubleBeta2 n p₁ p₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair hn hp).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [pathDoubleBeta2_def]; ring)
      EventuallyEq.rfl
  exact eq_of_second_order_isBigO h1 h2

/-- At the optimal half-path centers `pathDoubleOptCenterLeft` and `pathDoubleOptCenterRight` for
even `n ≥ 6` with `n / 2` odd, `pathTrigBeta2` simultaneously equals `-((n^2 - 4) / (12 n^2))` and
the reduced `(cos(π j / 4) + cos(3 π j / 4))^2` trigonometric sum. -/
theorem pathTrigBeta2_pair_opt_even {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    pathTrigBeta2 n {p₁star, p₂star} = -(((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) ∧
      pathTrigBeta2 n {p₁star, p₂star} =
        -(1 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          (Real.cos (Real.pi * (j.1 : ℝ) / 4) + Real.cos (3 * Real.pi * (j.1 : ℝ) / 4)) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) := by
  intro hn2 p₁star p₂star
  have hn_mod : ∃ k : ℕ, n = 4 * k + 2 := by
    rcases hn_even with ⟨m, hm⟩; rw [show n / 2 = m by omega] at hn_half
    rcases hn_half with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hn_mod with ⟨k, hk⟩
  have hp₁_val : p₁star.1 = k := by simp only [p₁star, pathDoubleOptCenterLeft_val, hk]; omega
  have hp₂_val : p₂star.1 = 3 * k + 1 := by
    simp only [p₂star, pathDoubleOptCenterRight_val, hk]; omega
  have hp_lt : p₁star.1 < p₂star.1 := by omega
  have hne : p₁star ≠ p₂star := fun h ↦ Nat.ne_of_lt hp_lt (congrArg Fin.val h)
  have hp₁_one : (p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 := by rw [hp₁_val, hk]; push_cast; ring
  have hp₂_one : (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 := by
    rw [hp₂_val, hk]; push_cast; ring
  have hp₁_half : (p₁star.1 : ℝ) + 1 / 2 = (n : ℝ) / 4 := by linarith
  have hp₂_half : (p₂star.1 : ℝ) + 1 / 2 = 3 * (n : ℝ) / 4 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by
    rw [pathTrigBeta2_pair_eq hn2 hp_lt, pathDoubleBeta2_def, hp₁_one, hp₂_one]; ring, ?_⟩
  rw [pathTrigBeta2_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_pair hne, hp₁_half, hp₂_half,
    show Real.pi * (j.1 : ℝ) * ((n : ℝ) / 4) / (n : ℝ) = Real.pi * (j.1 : ℝ) / 4 by
      field_simp [hn0],
    show Real.pi * (j.1 : ℝ) * (3 * (n : ℝ) / 4) / (n : ℝ) = 3 * Real.pi * (j.1 : ℝ) / 4 by
      field_simp [hn0]]

end TrigPerturbationSeries

/-! ### 2. Continuous `p ∈ ℝ` Strict Local Minimum at `(n + 1) / 2` -/

section ContinuousLocalMin

/-- Second-order trigonometric single-port eigenvalue shift extended to a continuous `1`-indexed
port coordinate `p : ℝ`. -/
noncomputable def pathSingleContinuousShift (n : ℕ) (ε p : ℝ) : ℝ :=
  ε / (n : ℝ) - (ε ^ 2 / (4 * (n : ℝ))) *
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
      Real.cos (Real.pi * (j.1 : ℝ) * (p - 1 / 2) / (n : ℝ)) ^ 2 /
        (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
          ∑ i : Fin n, Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2)

/-- Definitional unfolding of `pathSingleContinuousShift`. -/
theorem pathSingleContinuousShift_def (n : ℕ) (ε p : ℝ) :
    pathSingleContinuousShift n ε p =
      ε / (n : ℝ) - (ε ^ 2 / (4 * (n : ℝ))) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          Real.cos (Real.pi * (j.1 : ℝ) * (p - 1 / 2) / (n : ℝ)) ^ 2 /
            (Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
              ∑ i : Fin n,
                Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) := by rfl

/-- At `1`-indexed discrete integer port coordinates `p = q.1 + 1`, `pathSingleContinuousShift`
agrees with the discrete second-order expansion `(1 / n) ε + pathTrigBeta2 n {q} ε^2`. -/
theorem pathSingleContinuousShift_nat (n : ℕ) (ε : ℝ) (q : Fin n) :
    pathSingleContinuousShift n ε ((q.1 : ℝ) + 1) =
      (1 / (n : ℝ)) * ε + pathTrigBeta2 n {q} * ε ^ 2 := by
  rw [pathSingleContinuousShift_def, pathTrigBeta2_def,
    show (q.1 : ℝ) + 1 - 1 / 2 = (q.1 : ℝ) + 1 / 2 by ring]
  simp only [Finset.sum_singleton]; ring

private noncomputable def shiftDenom (n : ℕ) (j : Fin n) : ℝ :=
  Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ^ 2 *
    ∑ i : Fin n, Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2

private noncomputable def shiftFreq (n : ℕ) (j : Fin n) : ℝ := Real.pi * (j.1 : ℝ) / (n : ℝ)

private lemma hasDerivAt_cos_sq_shift (a p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (a * (x - 1 / 2)) ^ 2)
      (-a * Real.sin (2 * a * (p - 1 / 2))) p := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * (x - 1 / 2)) a p := by
    simpa using ((hasDerivAt_id p).sub_const (1 / 2 : ℝ)).const_mul a
  have hcos : HasDerivAt (fun x ↦ Real.cos (a * (x - 1 / 2)))
      (-Real.sin (a * (p - 1 / 2)) * a) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (a * (p - 1 / 2))).comp p hlin
  refine (hcos.pow 2).congr_deriv ?_
  rw [show 2 * a * (p - 1 / 2) = 2 * (a * (p - 1 / 2)) by ring, Real.sin_two_mul]; ring

private noncomputable def pathSingleContinuousShiftDeriv (n : ℕ) (ε p : ℝ) : ℝ :=
  (ε ^ 2 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
    (shiftFreq n j * Real.sin (2 * shiftFreq n j * (p - 1 / 2))) / shiftDenom n j

private lemma hasDerivAt_pathSingleContinuousShift (n : ℕ) (ε p : ℝ) :
    HasDerivAt (pathSingleContinuousShift n ε) (pathSingleContinuousShiftDeriv n ε p) p := by
  have hfun : pathSingleContinuousShift n ε = fun x : ℝ ↦
      ε / (n : ℝ) - (ε ^ 2 / (4 * (n : ℝ))) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
          Real.cos (shiftFreq n j * (x - 1 / 2)) ^ 2 / shiftDenom n j := by
    ext x; simp only [pathSingleContinuousShift_def, shiftFreq, shiftDenom]; congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show Real.pi * (j.1 : ℝ) * (x - 1 / 2) / (n : ℝ) =
        (Real.pi * (j.1 : ℝ) / (n : ℝ)) * (x - 1 / 2) by ring]
  rw [hfun]
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        Real.cos (shiftFreq n j * (x - 1 / 2)) ^ 2 / shiftDenom n j)
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        (-shiftFreq n j * Real.sin (2 * shiftFreq n j * (p - 1 / 2))) / shiftDenom n j) p := by
    have hs := HasDerivAt.sum fun j (_ : j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0)) ↦
      (hasDerivAt_cos_sq_shift (shiftFreq n j) p).div_const (shiftDenom n j)
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  refine ((hasDerivAt_const p (ε / (n : ℝ))).sub
    (hsum.const_mul (ε ^ 2 / (4 * (n : ℝ))))).congr_deriv ?_
  simp only [pathSingleContinuousShiftDeriv, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_pathSingleContinuousShiftDeriv (n : ℕ) (ε p : ℝ) :
    HasDerivAt (pathSingleContinuousShiftDeriv n ε)
      ((ε ^ 2 / (4 * (n : ℝ))) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        (2 * shiftFreq n j ^ 2 * Real.cos (2 * shiftFreq n j * (p - 1 / 2))) / shiftDenom n j)
      p := by
  have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
      HasDerivAt (fun x : ℝ ↦
          (shiftFreq n j * Real.sin (2 * shiftFreq n j * (x - 1 / 2))) / shiftDenom n j)
        ((2 * shiftFreq n j ^ 2 * Real.cos (2 * shiftFreq n j * (p - 1 / 2))) / shiftDenom n j)
        p := fun j _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * shiftFreq n j * (x - 1 / 2))
        (2 * shiftFreq n j) p := by
      simpa using ((hasDerivAt_id p).sub_const (1 / 2 : ℝ)).const_mul (2 * shiftFreq n j)
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * shiftFreq n j * (x - 1 / 2)))
        (Real.cos (2 * shiftFreq n j * (p - 1 / 2)) * (2 * shiftFreq n j)) p := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (2 * shiftFreq n j * (p - 1 / 2))).comp p hlin
    exact ((hsin.const_mul (shiftFreq n j)).div_const (shiftDenom n j)).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        (shiftFreq n j * Real.sin (2 * shiftFreq n j * (x - 1 / 2))) / shiftDenom n j)
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
        (2 * shiftFreq n j ^ 2 * Real.cos (2 * shiftFreq n j * (p - 1 / 2))) /
          shiftDenom n j) p :=
    (HasDerivAt.sum hterm).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  exact hsum.const_mul (ε ^ 2 / (4 * (n : ℝ)))

/-- Stationary-point property: `p^* = (n + 1) / 2` is a critical point of
`pathSingleContinuousShift n ε` (`1 ≤ n`). -/
theorem deriv_pathSingleContinuousShift_center {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    deriv (pathSingleContinuousShift n ε) (((n : ℝ) + 1) / 2) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(hasDerivAt_pathSingleContinuousShift n ε (((n : ℝ) + 1) / 2)).deriv,
    pathSingleContinuousShiftDeriv]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
      (shiftFreq n j * Real.sin (2 * shiftFreq n j * (((n : ℝ) + 1) / 2 - 1 / 2))) /
        shiftDenom n j = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have harg : 2 * shiftFreq n j * (((n : ℝ) + 1) / 2 - 1 / 2) = (j.1 : ℝ) * Real.pi := by
      dsimp [shiftFreq]; field_simp [hn0]; ring
    rw [harg, Real.sin_nat_mul_pi, mul_zero, zero_div]
  rw [h0, mul_zero]

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (t : ℕ → α) (r : ℕ) :
    ∑ k ∈ Finset.range (2 * r), t k = ∑ q ∈ Finset.range r, (t (2 * q) + t (2 * q + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma strictMonoOn_div_sin :
    StrictMonoOn (fun x : ℝ ↦ x / Real.sin x) (Ioo 0 (Real.pi / 2)) := by
  set h : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (x * Real.sin x) x := fun x ↦ by
    have hd := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    exact hd.congr_deriv (by dsimp only [id]; ring)
  have hh_mono : StrictMonoOn h (Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hh_deriv x).deriv]
        exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))
  have hh_pos : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < h x := fun x hx ↦ by
    simpa [h] using hh_mono ⟨le_rfl, by positivity⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun y : ℝ ↦ y / Real.sin y) (h x / Real.sin x ^ 2) x := fun x hx ↦ by
    have hsin : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
    exact ((hasDerivAt_id x).div (Real.hasDerivAt_sin x) hsin).congr_deriv (by simp [h])
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx; rw [(hg_deriv x hx).deriv]
  exact div_pos (hh_pos x hx)
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])))

/-- For odd `n ≥ 3` and `ε ≠ 0`, the second derivative of `pathSingleContinuousShift n ε` at
`p^* = (n + 1) / 2` is strictly positive. -/
theorem deriv_deriv_pathSingleContinuousShift_center_pos
    {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    0 < deriv (deriv (pathSingleContinuousShift n ε)) (((n : ℝ) + 1) / 2) := by
  have hderiv_eq : deriv (pathSingleContinuousShift n ε) = pathSingleContinuousShiftDeriv n ε :=
    funext fun p ↦ (hasDerivAt_pathSingleContinuousShift n ε p).deriv
  rw [hderiv_eq, (hasDerivAt_pathSingleContinuousShiftDeriv n ε (((n : ℝ) + 1) / 2)).deriv]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let g : ℝ → ℝ := fun x ↦ x / Real.sin x
  let term : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * g (Real.pi * (k : ℝ) / (2 * (n : ℝ))) ^ 2
  have hterm_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0),
      (2 * shiftFreq n j ^ 2 *
          Real.cos (2 * shiftFreq n j * (((n : ℝ) + 1) / 2 - 1 / 2))) / shiftDenom n j =
      (16 / (n : ℝ)) * term j.1 := fun j hj ↦ by
    have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
    have harg : 2 * shiftFreq n j * (((n : ℝ) + 1) / 2 - 1 / 2) = (j.1 : ℝ) * Real.pi := by
      dsimp [shiftFreq]; field_simp [hn0]; ring
    have hnorm : (∑ i : Fin n,
        Real.cos (Real.pi * (j.1 : ℝ) * ((i.1 : ℝ) + 1 / 2) / (n : ℝ)) ^ 2) = (n : ℝ) / 2 := by
      simpa [dotProduct, pathLapEigenvec_def, sq, hj0] using pathLapEigenvec_dotProduct_self n j
    have hx0 : 0 < Real.pi * (j.1 : ℝ) / (2 * (n : ℝ)) := by
      have : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0); positivity
    have hxpi : Real.pi * (j.1 : ℝ) / (2 * (n : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt; nlinarith [Real.pi_pos]
    have hsin0 : Real.sin (Real.pi * (j.1 : ℝ) / (2 * (n : ℝ))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
    rw [harg, Real.cos_nat_mul_pi, shiftDenom, hnorm]
    dsimp [shiftFreq, term, g]; field_simp [hn0, hsin0]; ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  rcases hn_odd with ⟨m, hm⟩
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ 0), term j.1) =
      ∑ k ∈ Finset.range (2 * m), term (k + 1) := by
    refine (Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.range (2 * m)) ↦
        (⟨k + 1, by rw [Finset.mem_range] at hk; omega⟩ : Fin n))
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by simp only [Fin.ext_iff] at h; omega)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
    exact ⟨j.1 - 1, Finset.mem_range.mpr (by have := j.isLt; omega), by ext; dsimp; omega⟩
  rw [hbij, sum_range_two_mul (fun k ↦ term (k + 1)) m]
  have hpair_pos : ∀ q ∈ Finset.range m, 0 < term (2 * q + 1) + term (2 * q + 1 + 1) := by
    intro q hq
    have hq_lt : q < m := Finset.mem_range.mp hq
    set x₁ : ℝ := Real.pi * ((2 * q + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
    set x₂ : ℝ := Real.pi * ((2 * q + 2 : ℕ) : ℝ) / (2 * (n : ℝ))
    have hx₁_Ioo : x₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by dsimp [x₁]; positivity, by
      dsimp [x₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : ((2 * q + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]⟩
    have hx₂_Ioo : x₂ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by dsimp [x₂]; positivity, by
      dsimp [x₂]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : ((2 * q + 2 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]⟩
    have hx_lt : x₁ < x₂ := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (by omega)) Real.pi_pos) (by positivity)
    have hg_pos : 0 < g x₁ := div_pos hx₁_Ioo.1
      (Real.sin_pos_of_pos_of_lt_pi hx₁_Ioo.1 (by linarith [hx₁_Ioo.2, Real.pi_pos]))
    have hg_lt : g x₁ < g x₂ := strictMonoOn_div_sin hx₁_Ioo hx₂_Ioo hx_lt
    change 0 < (-1 : ℝ) ^ (2 * q + 1) * g x₁ ^ 2 + (-1 : ℝ) ^ (2 * q + 2) * g x₂ ^ 2
    rw [Odd.neg_one_pow ⟨q, rfl⟩, Even.neg_one_pow ⟨q + 1, by ring⟩]; nlinarith
  have hsum_pos : 0 < ∑ q ∈ Finset.range m, (term (2 * q + 1) + term (2 * q + 1 + 1)) :=
    Finset.sum_pos hpair_pos (Finset.nonempty_range_iff.mpr (by omega))
  have hε_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  positivity

/-- For odd `n ≥ 3` and `ε ≠ 0`, the continuous single-port second-order shift
`pathSingleContinuousShift n ε` has a strict local minimum on punctured neighborhoods and hence a
local minimum (`IsLocalMin`) at the physical center `p^* = (n + 1) / 2`. -/
theorem isStrictLocalMin_pathSingleContinuousShift_center
    {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    (∀ᶠ p in 𝓝[≠] (((n : ℝ) + 1) / 2),
      pathSingleContinuousShift n ε (((n : ℝ) + 1) / 2) < pathSingleContinuousShift n ε p) ∧
      IsLocalMin (pathSingleContinuousShift n ε) (((n : ℝ) + 1) / 2) := by
  set pstar : ℝ := ((n : ℝ) + 1) / 2
  set f := pathSingleContinuousShift n ε
  set f' := pathSingleContinuousShiftDeriv n ε
  have hf_eq : deriv f = f' := funext fun p ↦ (hasDerivAt_pathSingleContinuousShift n ε p).deriv
  have hf'0 : f' pstar = 0 := by
    rw [← hf_eq]; exact deriv_pathSingleContinuousShift_center (by omega) ε
  set L : ℝ := deriv (deriv f) pstar
  have hL : 0 < L := deriv_deriv_pathSingleContinuousShift_center_pos hn_odd hn hε
  have hf'' : HasDerivAt f' L pstar := by
    dsimp [L]; rw [hf_eq]
    exact (hasDerivAt_pathSingleContinuousShiftDeriv n ε pstar).differentiableAt.hasDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hf'').bound (half_pos hL))
  have hsign : ∀ t ∈ Metric.ball pstar δ,
      (pstar < t → 0 < f' t) ∧ (t < pstar → f' t < 0) := fun t ht ↦ by
    have hb : ‖f' t - f' pstar - (t - pstar) • L‖ ≤ L / 2 * ‖t - pstar‖ := hball ht
    rw [hf'0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hb
      linarith [(abs_le.mp hb).1, mul_pos (half_pos hL) (sub_pos.mpr hgt)]
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hb
      linarith [(abs_le.mp hb).2, mul_pos (half_pos hL) (sub_pos.mpr hlt)]
  have hnhds : ∀ᶠ x in 𝓝 pstar, x ≠ pstar → f pstar < f x := by
    filter_upwards [Metric.ball_mem_nhds pstar hδ] with x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn f (Icc x pstar) :=
        strictAntiOn_of_deriv_neg (convex_Icc x pstar)
          (fun t _ ↦ (hasDerivAt_pathSingleContinuousShift n ε t).continuousAt.continuousWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            have ht_ball : t ∈ Metric.ball pstar δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)] at hx
              linarith [ht.1]
            rw [hf_eq]; exact (hsign t ht_ball).2 ht.2
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hmono : StrictMonoOn f (Icc pstar x) :=
        strictMonoOn_of_deriv_pos (convex_Icc pstar x)
          (fun t _ ↦ (hasDerivAt_pathSingleContinuousShift n ε t).continuousAt.continuousWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            have ht_ball : t ∈ Metric.ball pstar δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hx
              linarith [ht.2]
            rw [hf_eq]; exact (hsign t ht_ball).1 ht.1
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  exact ⟨eventually_nhdsWithin_iff.mpr hnhds,
    hnhds.mono fun x hx ↦ if h : x = pstar then by rw [h] else (hx h).le⟩

end ContinuousLocalMin

/-! ### 3. Superlinearity / Convexity of `2`-Port vs `1`-Port Optimal Shift -/

section Superlinearity

/-- Second-order superlinearity identity and strict inequality: for `1 ≤ n` and `ε ≠ 0`, the
optimal `2`-port second-order approximation exceeds twice the optimal `1`-port second-order
approximation by `((n^2 + 2) / (12 n^2)) ε^2 > 0`. -/
theorem pathGraph_two_ports_superlinear_quadratic {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ≠ 0) :
    (((2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) -
        2 * ((1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) =
      (((n : ℝ) ^ 2 + 2) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) ∧
      2 * ((1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) <
        (2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdiff : ((2 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 4) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) -
      2 * ((1 / (n : ℝ)) * ε - (((n : ℝ) ^ 2 - 1) / (12 * (n : ℝ) ^ 2)) * ε ^ 2) =
      (((n : ℝ) ^ 2 + 2) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 := by field_simp [hn0]; ring
  have hpos : 0 < (((n : ℝ) ^ 2 + 2) / (12 * (n : ℝ) ^ 2)) * ε ^ 2 := by
    have : 0 < ε ^ 2 := sq_pos_of_ne_zero hε; positivity
  exact ⟨hdiff, by linarith⟩

private lemma eventually_lt_of_second_order_lt {f g : ℝ → ℝ} {β₁ βf βg : ℝ}
    (hf : (fun ε ↦ f ε - (β₁ * ε + βf * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3))
    (hg : (fun ε ↦ g ε - (β₁ * ε + βg * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3))
    (hlt : βf < βg) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), f ε < g ε := by
  obtain ⟨Cf, hCf⟩ := hf.bound; obtain ⟨Cg, hCg⟩ := hg.bound
  set δ : ℝ := βg - βf
  have hδ : 0 < δ := sub_pos.mpr hlt
  set r : ℝ := δ / (2 * (max Cf 0 + max Cg 0 + 1))
  have hr : 0 < r := by positivity
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hCf,
    eventually_nhdsWithin_of_eventually_nhds hCg,
    eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by linarith : -r < 0) hr),
    self_mem_nhdsWithin] with ε h1 h2 hIoo hne
  simp only [Real.norm_eq_abs, abs_pow] at h1 h2
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (by positivity))
  have hprod : (max Cf 0 + max Cg 0) * |ε| < δ / 2 :=
    (mul_le_mul_of_nonneg_left (abs_lt.mpr hIoo).le (by positivity)).trans_lt
      (by calc (max Cf 0 + max Cg 0) * r < (max Cf 0 + max Cg 0 + 1) * r := by nlinarith
            _ = δ / 2 := by dsimp [r]; field_simp)
  have herr : (max Cf 0 + max Cg 0) * |ε| ^ 3 < (δ / 2) * ε ^ 2 := by
    rw [show |ε| ^ 3 = |ε| * ε ^ 2 by rw [pow_succ', sq_abs], ← mul_assoc]
    exact mul_lt_mul_of_pos_right hprod (sq_pos_of_ne_zero hne)
  linarith [abs_le.mp h1', abs_le.mp h2',
    show βg * ε ^ 2 - βf * ε ^ 2 = δ * ε ^ 2 by dsimp [δ]; ring]

private lemma two_mul_pathSingleBeta2_lt_pair {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    let j₁ : Fin n := ⟨(n - 1) / 4, by omega⟩
    let j₂ : Fin n := ⟨(3 * n - 1) / 4, by omega⟩
    j₁.1 < j₂.1 ∧ 2 * pathSingleBeta2 n j < pathDoubleBeta2 n j₁ j₂ := by
  intro j₁ j₂
  refine ⟨by dsimp [j₁, j₂]; omega, ?_⟩
  have hn_pos : (0 : ℝ) < 12 * (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  rw [pathSingleBeta2_def, pathDoubleBeta2_def]
  suffices hnum : (n : ℝ) ^ 2 - 4 +
      24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2) <
      2 * ((n : ℝ) ^ 2 - 1 + 12 * (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) by
    have hdiv := div_lt_div_of_pos_right hnum hn_pos
    rw [mul_div_assoc] at hdiv; linarith
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q := ⟨n / 4, by omega⟩
    have hq1 : 1 ≤ q := by omega
    have hj₁_r : (j₁.1 : ℝ) + 1 = (q : ℝ) := by
      rw [show j₁.1 = q - 1 by dsimp [j₁]; omega, Nat.cast_sub hq1, Nat.cast_one]; ring
    have hj₂_r : (j₂.1 : ℝ) + 1 = 3 * (q : ℝ) := by
      rw [show j₂.1 = 3 * q - 1 by dsimp [j₂]; omega, Nat.cast_sub (by omega : 1 ≤ 3 * q)]
      push_cast; ring
    have hn_r : (n : ℝ) = 4 * (q : ℝ) := by rw [hq]; push_cast; ring
    have hodd_int : (1 : ℤ) ≤ (2 * (j.1 : ℤ) + 1 - 4 * (q : ℤ)) ^ 2 := by
      have := Int.one_le_abs (show (2 * (j.1 : ℤ) + 1 - 4 * (q : ℤ)) ≠ 0 by omega)
      nlinarith [sq_abs (2 * (j.1 : ℤ) + 1 - 4 * (q : ℤ))]
    have hodd_real : (1 : ℝ) ≤ (2 * (j.1 : ℝ) + 1 - 4 * (q : ℝ)) ^ 2 := by exact_mod_cast hodd_int
    have hquarter : (1 / 4 : ℝ) ≤ (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2 := by
      rw [hn_r, show ((j.1 : ℝ) + 1) - (4 * (q : ℝ) + 1) / 2 =
        (2 * (j.1 : ℝ) + 1 - 4 * (q : ℝ)) / 2 by ring]; nlinarith
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
    rw [hj₁_r, hj₂_r, hn_r]; nlinarith
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q + 1 := ⟨n / 4, by omega⟩
    have hp : 24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2) = 3 := by
      rw [show j₁.1 = q by dsimp [j₁]; omega, show j₂.1 = 3 * q by dsimp [j₂]; omega, hq]
      push_cast; ring
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
    nlinarith [sq_nonneg (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2)]
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q + 2 := ⟨n / 4, by omega⟩
    have hp : 24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2) = 0 := by
      rw [show j₁.1 = q by dsimp [j₁]; omega, show j₂.1 = 3 * q + 1 by dsimp [j₂]; omega, hq]
      push_cast; ring
    nlinarith [sq_nonneg (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2)]
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    have hp : 24 * ((((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2) = 3 := by
      rw [show j₁.1 = q by dsimp [j₁]; omega, show j₂.1 = 3 * q + 2 by dsimp [j₂]; omega, hq]
      push_cast; ring
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [sq_nonneg (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2)]

/-- Exact non-asymptotic eigenvalue superlinearity on `pathGraph n` for every `3 ≤ n` (both odd
and even orders): for all nonzero `ε` sufficiently close to `0`, an MPLSE-optimal `2`-port set
`S₂` achieves a strictly larger smallest perturbed Laplacian eigenvalue than twice that of any
`1`-port set `S₁`. -/
theorem eventually_pathGraph_two_ports_gt_two_mul_one_port {n : ℕ} (hn : 3 ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      ∃ S₂ : Finset (Fin n), S₂.card = 2 ∧ IsMPLSEOptimal (pathGraph n) ε 2 S₂ ∧
        ∀ S₁ : Finset (Fin n), S₁.card = 1 →
          2 * (isHermitian_perturbedLaplacian (pathGraph n) ε S₁).minEigenvalue <
            (isHermitian_perturbedLaplacian (pathGraph n) ε S₂).minEigenvalue := by
  intro _
  let j₁ : Fin n := ⟨(n - 1) / 4, by omega⟩
  let j₂ : Fin n := ⟨(3 * n - 1) / 4, by omega⟩
  have hj_lt : j₁.1 < j₂.1 := (two_mul_pathSingleBeta2_lt_pair hn ⟨0, by omega⟩).1
  have hne : j₁ ≠ j₂ := fun h ↦ Nat.ne_of_lt hj_lt (congrArg Fin.val h)
  have hO_pair :
      (fun ε ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε {j₁, j₂}).minEigenvalue -
        ((2 / (n : ℝ)) * ε + pathDoubleBeta2 n j₁ j₂ * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
    (isBigO_minEigenvalue_perturbedLaplacian_pathGraph_pair (by omega) hj_lt).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; rw [pathDoubleBeta2_def]; ring)
      EventuallyEq.rfl
  have hpw : ∀ j : Fin n, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      2 * (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue <
        (isHermitian_perturbedLaplacian (pathGraph n) ε {j₁, j₂}).minEigenvalue := fun j ↦ by
    have hO_two :
        (fun ε ↦ 2 * (isHermitian_perturbedLaplacian (pathGraph n) ε {j}).minEigenvalue -
          ((2 / (n : ℝ)) * ε + (2 * pathSingleBeta2 n j) * ε ^ 2)) =O[𝓝 0]
          (fun ε ↦ ε ^ 3) :=
      ((isBigO_minEigenvalue_perturbedLaplacian_pathGraph_singleton
        (by omega : 2 ≤ n) j).const_mul_left 2).congr'
        (Eventually.of_forall fun ε ↦ by dsimp only; rw [pathSingleBeta2_def]; ring)
        EventuallyEq.rfl
    exact eventually_lt_of_second_order_lt hO_two hO_pair
      (two_mul_pathSingleBeta2_lt_pair hn j).2
  filter_upwards [eventually_all.mpr hpw] with ε hε
  let pairs : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = 2
  have hmem : ({j₁, j₂} : Finset (Fin n)) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne⟩
  obtain ⟨S₂, hS₂_mem, hS₂_max⟩ := Finset.exists_max_image pairs
    (fun S ↦ (isHermitian_perturbedLaplacian (pathGraph n) ε S).minEigenvalue) ⟨{j₁, j₂}, hmem⟩
  have hS₂_card : S₂.card = 2 := (Finset.mem_filter.mp hS₂_mem).2
  refine ⟨S₂, hS₂_card, (isMPLSEOptimal_def _ _ _ _).mpr ⟨hS₂_card, fun S' hS' ↦
    hS₂_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩, fun S₁ hS₁ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS₁
  exact (hε j).trans_le (hS₂_max {j₁, j₂} hmem)

end Superlinearity

/-! ### 4. Eleven-Vertex Benchmark Graph Non-Monotonicity -/

section BenchmarkNonMonotonicity

private def figOnePseudoInv33 : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of ![
  ![76, 46, 19, 16, -2, -5, -17, -29, -33, -34, -37],
  ![46, 49, 22, 19, 1, -2, -14, -26, -30, -31, -34],
  ![19, 22, 28, 25, 7, 4, -8, -20, -24, -25, -28],
  ![16, 19, 25, 55, 4, 1, -11, -23, -27, -28, -31],
  ![-2, 1, 7, 4, 19, 16, 4, -8, -12, -13, -16],
  ![-5, -2, 4, 1, 16, 46, 1, -11, -15, -16, -19],
  ![-17, -14, -8, -11, 4, 1, 22, 10, 6, 5, 2],
  ![-29, -26, -20, -23, -8, -11, 10, 31, 27, 26, 23],
  ![-33, -30, -24, -27, -12, -15, 6, 27, 45, 33, 30],
  ![-34, -31, -25, -28, -13, -16, 5, 26, 33, 43, 40],
  ![-37, -34, -28, -31, -16, -19, 2, 23, 30, 40, 70]]

private lemma figOnePseudoInv33_symm (i j : Fin 11) :
    figOnePseudoInv33 i j = figOnePseudoInv33 j i :=
  sub_eq_zero.mp <| (by decide : ∀ u v : Fin 11,
    figOnePseudoInv33 u v - figOnePseudoInv33 v u = 0) i j

private lemma figOnePseudoInv33_row_sum :
    ∀ i : Fin 11, (∑ k : Fin 11, figOnePseudoInv33 i k) = 0 := by decide

private lemma lapMatrix_mul_figOnePseudoInv33 :
    ∀ i j : Fin 11,
      (figOneGraph.lapMatrix ℤ * figOnePseudoInv33) i j = if i = j then 30 else -3 := by decide

private lemma figOnePseudoInv33_diag_four : figOnePseudoInv33 4 4 = 19 := by decide

private lemma figOnePseudoInv33_diag_gt :
    ∀ i : Fin 11, i ≠ 4 → 19 < figOnePseudoInv33 i i := by decide

private lemma figOnePseudoInv33_pair_opt :
    figOnePseudoInv33 2 2 + figOnePseudoInv33 7 7 + 2 * figOnePseudoInv33 2 7 = 19 := by decide

private lemma figOnePseudoInv33_pair_gt :
    ∀ i j : Fin 11, i < j → (i, j) ≠ (2, 7) →
      19 < figOnePseudoInv33 i i + figOnePseudoInv33 j j + 2 * figOnePseudoInv33 i j := by decide

private lemma isBigO_minEigenvalue_figOneGraph (S : Finset (Fin 11)) :
    (fun ε ↦ (isHermitian_perturbedLaplacian figOneGraph ε S).minEigenvalue -
      (((S.card : ℝ) / 11) * ε -
        (((∑ i ∈ S, ∑ j ∈ S, figOnePseudoInv33 i j : ℤ) : ℝ) / 363) * ε ^ 2))
      =O[𝓝 0] (fun ε ↦ ε ^ 3) := by
  obtain ⟨w, lam, hw, hw0, hlam0, hlam_pos⟩ :=
    exists_orthonormalBasis_lapMatrix_of_connected figOneGraph_connected
  let i₀ : Fin (Fintype.card (Fin 11)) := ⟨0, @Fintype.card_pos (Fin 11) _ ⟨0⟩⟩
  set M : Matrix (Fin 11) (Fin 11) ℝ := figOnePseudoInv33.map (Int.cast : ℤ → ℝ)
  have hM_symm : Mᵀ = M := by ext i j; simp [M, figOnePseudoInv33_symm j i]
  have hLM : ∀ i j : Fin 11, (figOneGraph.lapMatrix ℝ * M) i j =
      (if i = j then (33 : ℝ) else 0) - 3 := fun i j ↦ by
    have hZ := lapMatrix_mul_figOnePseudoInv33 i j
    have hcast : (figOneGraph.lapMatrix ℝ * M) i j =
        (((figOneGraph.lapMatrix ℤ * figOnePseudoInv33) i j : ℤ) : ℝ) := by
      simp only [Matrix.mul_apply, M, Matrix.map_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Int.cast_sum,
        Int.cast_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; split_ifs <;> simp
    rw [hcast, hZ]; split_ifs <;> norm_num
  have hML : ∀ i j : Fin 11, (M * figOneGraph.lapMatrix ℝ) i j =
      (if j = i then (33 : ℝ) else 0) - 3 := fun i j ↦ by
    have htr : (M * figOneGraph.lapMatrix ℝ)ᵀ = figOneGraph.lapMatrix ℝ * M := by
      rw [Matrix.transpose_mul, figOneGraph.isSymm_lapMatrix ℝ, hM_symm]
    change (M * figOneGraph.lapMatrix ℝ)ᵀ j i = _
    rw [htr, hLM]
  have hMw0 : M *ᵥ (w i₀).ofLp = 0 := by
    ext p
    have hrow : ∑ k : Fin 11, M p k = 0 := by
      simpa [M] using congrArg (Int.cast : ℤ → ℝ) (figOnePseudoInv33_row_sum p)
    rw [hw0, Matrix.mulVec, dotProduct]
    simp only [lapConstUnitVec_apply, Pi.zero_apply]
    rw [show (∑ k : Fin 11, M p k * (1 / Real.sqrt (Fintype.card (Fin 11)))) =
      (1 / Real.sqrt (Fintype.card (Fin 11))) * ∑ k : Fin 11, M p k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hrow, mul_zero]
  have hMw_ne : ∀ k, k ≠ i₀ → M *ᵥ (w k).ofLp = (33 / lam k) • (w k).ofLp := fun k hk ↦ by
    have horth : ⟪w i₀, w k⟫_ℝ = 0 := w.inner_eq_zero hk.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hw0] at horth
    have hsqrt_ne : (1 / Real.sqrt (Fintype.card (Fin 11)) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]; positivity
    have hsum0 : ∑ m : Fin 11, (w k).ofLp m = 0 := by
      have h1 : (1 / Real.sqrt (Fintype.card (Fin 11))) * ∑ m : Fin 11, (w k).ofLp m = 0 := by
        simpa [dotProduct, lapConstUnitVec_apply, Finset.mul_sum] using horth
      exact (mul_eq_zero.mp h1).resolve_left hsqrt_ne
    have hprod : (M * figOneGraph.lapMatrix ℝ) *ᵥ (w k).ofLp = (33 : ℝ) • (w k).ofLp := by
      ext p; simp only [Matrix.mulVec, dotProduct, hML p, sub_mul, Finset.sum_sub_distrib,
        Pi.smul_apply, smul_eq_mul]
      rw [show (∑ m : Fin 11, (if m = p then (33 : ℝ) else 0) * (w k).ofLp m) =
            33 * (w k).ofLp p by simp,
        show (∑ m : Fin 11, 3 * (w k).ofLp m) = 0 by rw [← Finset.mul_sum, hsum0, mul_zero],
        sub_zero]
    have hassoc : (M * figOneGraph.lapMatrix ℝ) *ᵥ (w k).ofLp = lam k • (M *ᵥ (w k).ofLp) := by
      rw [← Matrix.mulVec_mulVec, hw k, Matrix.mulVec_smul]
    rw [hprod] at hassoc
    have hlk : lam k ≠ 0 := (hlam_pos k hk).ne'
    ext p; have hp := congrFun hassoc p
    simp only [Pi.smul_apply, smul_eq_mul] at hp ⊢; field_simp [hlk]; linarith
  let oneS : Fin 11 → ℝ := fun p ↦ if p ∈ S then 1 else 0
  have hquad1 : oneS ⬝ᵥ (M *ᵥ oneS) = ((∑ i ∈ S, ∑ j ∈ S, figOnePseudoInv33 i j : ℤ) : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, oneS, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter, M, Matrix.map_apply, Int.cast_sum]
  have hquad2 : oneS ⬝ᵥ (M *ᵥ oneS) =
      33 * ∑ k ∈ Finset.univ.erase i₀, (∑ p ∈ S, (w k).ofLp p) ^ 2 / lam k := by
    let x : EuclideanSpace ℝ (Fin 11) := WithLp.toLp 2 oneS
    let y : EuclideanSpace ℝ (Fin 11) := WithLp.toLp 2 (M *ᵥ oneS)
    have hparseval : oneS ⬝ᵥ (M *ᵥ oneS) = ∑ k, (w.repr x k) * (w.repr y k) := by
      calc oneS ⬝ᵥ (M *ᵥ oneS) = ⟪x, y⟫_ℝ := by
              rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        _ = ⟪w.repr x, w.repr y⟫_ℝ := (w.repr.inner_map_map x y).symm
        _ = ∑ k, (w.repr x k) * (w.repr y k) := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hrx : ∀ k, w.repr x k = ∑ p ∈ S, (w k).ofLp p := fun k ↦ by
      rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [x, oneS, dotProduct, Finset.sum_ite_mem]
    have hry0 : w.repr y i₀ = 0 := by
      rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (M *ᵥ oneS) ⬝ᵥ (w i₀).ofLp = 0
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, hMw0,
        zero_dotProduct]
    have hry : ∀ k, k ≠ i₀ → w.repr y k = (33 / lam k) * ∑ p ∈ S, (w k).ofLp p := fun k hk ↦ by
      rw [w.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (M *ᵥ oneS) ⬝ᵥ (w k).ofLp = _
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm,
        hMw_ne k hk, smul_dotProduct, smul_eq_mul]
      congr 1; simp [oneS, dotProduct, Finset.sum_ite_mem]
    rw [hparseval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hry0, mul_zero, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hrx k, hry k (Finset.ne_of_mem_erase hk)]; ring
  have hO := minEigenvalue_perturbedLaplacian_second_order_of_eigenbasis figOneGraph w hw hw0
    hlam0 hlam_pos S
  refine hO.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hcard11 : (Fintype.card (Fin 11) : ℝ) = 11 := by simp
  have hsum_val : ∑ k ∈ Finset.univ.erase i₀, (∑ p ∈ S, (w k).ofLp p) ^ 2 / lam k =
      ((∑ i ∈ S, ∑ j ∈ S, figOnePseudoInv33 i j : ℤ) : ℝ) / 33 := by
    linarith [hquad1.symm.trans hquad2]
  rw [hcard11, hsum_val]; ring

/-- Rigorous non-monotonicity of optimal `k`-centers on `figOneGraph` (`0`-indexed vertices
`0, ..., 10` for `1`-indexed vertices `1, ..., 11`): for all nonzero `ε` sufficiently close to
`0`, `{4}` (node `5`) is the unique MPLSE-optimal `1`-center and `{2, 7}` (nodes `3` and `8`) is
the unique MPLSE-optimal `2`-center, so the optimal `1`-center is not contained in the optimal
`2`-center set. -/
theorem eventually_figOneGraph_mplse_nonmonotonic :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMPLSEOptimal figOneGraph ε 1 {4} ∧
      (∀ S : Finset (Fin 11), S.card = 1 → S ≠ {4} →
        (isHermitian_perturbedLaplacian figOneGraph ε S).minEigenvalue <
          (isHermitian_perturbedLaplacian figOneGraph ε {4}).minEigenvalue) ∧
      IsMPLSEOptimal figOneGraph ε 2 {2, 7} ∧
      (∀ S : Finset (Fin 11), S.card = 2 → S ≠ {2, 7} →
        (isHermitian_perturbedLaplacian figOneGraph ε S).minEigenvalue <
          (isHermitian_perturbedLaplacian figOneGraph ε {2, 7}).minEigenvalue) ∧
      ¬ (({4} : Finset (Fin 11)) ⊆ {2, 7}) := by
  have h1_pw : ∀ i : Fin 11, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), i ≠ 4 →
      (isHermitian_perturbedLaplacian figOneGraph ε {i}).minEigenvalue <
        (isHermitian_perturbedLaplacian figOneGraph ε {4}).minEigenvalue := fun i ↦ by
    by_cases hi : i = 4
    · exact Eventually.of_forall fun _ h ↦ absurd hi h
    · have hgt : (19 : ℝ) < (figOnePseudoInv33 i i : ℝ) := by
        exact_mod_cast figOnePseudoInv33_diag_gt i hi
      have hOi :
          (fun ε ↦ (isHermitian_perturbedLaplacian figOneGraph ε {i}).minEigenvalue -
            ((1 / 11 : ℝ) * ε + (-(figOnePseudoInv33 i i : ℝ) / 363) * ε ^ 2))
          =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
        (isBigO_minEigenvalue_figOneGraph {i}).congr'
          (Eventually.of_forall fun ε ↦ by
            simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton]; ring)
          EventuallyEq.rfl
      have hO4 :
          (fun ε ↦ (isHermitian_perturbedLaplacian figOneGraph ε {4}).minEigenvalue -
            ((1 / 11 : ℝ) * ε + (-19 / 363 : ℝ) * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
        (isBigO_minEigenvalue_figOneGraph {4}).congr'
          (Eventually.of_forall fun ε ↦ by
            simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton,
              figOnePseudoInv33_diag_four, Int.cast_ofNat]; ring) EventuallyEq.rfl
      exact (eventually_lt_of_second_order_lt hOi hO4 (by linarith)).mono fun _ h _ ↦ h
  have h2_pw : ∀ p : Fin 11 × Fin 11, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      p.1 < p.2 → p ≠ (2, 7) →
        (isHermitian_perturbedLaplacian figOneGraph ε {p.1, p.2}).minEigenvalue <
          (isHermitian_perturbedLaplacian figOneGraph ε {2, 7}).minEigenvalue := by
    rintro ⟨i, j⟩
    by_cases hij : i < j
    · by_cases hp : (i, j) = (2, 7)
      · exact Eventually.of_forall fun _ _ h ↦ absurd hp h
      · have hne_ij : i ≠ j := ne_of_lt hij
        set qij : ℤ := figOnePseudoInv33 i i + figOnePseudoInv33 j j + 2 * figOnePseudoInv33 i j
        have hsum_ij : (∑ u ∈ ({i, j} : Finset (Fin 11)),
            ∑ v ∈ ({i, j} : Finset (Fin 11)), figOnePseudoInv33 u v) = qij := by
          rw [Finset.sum_pair hne_ij, Finset.sum_pair hne_ij, Finset.sum_pair hne_ij,
            figOnePseudoInv33_symm j i]; dsimp [qij]; ring
        have hsum_27 : (∑ u ∈ ({2, 7} : Finset (Fin 11)),
            ∑ v ∈ ({2, 7} : Finset (Fin 11)), figOnePseudoInv33 u v) = 19 := by
          have h27 : (2 : Fin 11) ≠ 7 := by decide
          rw [Finset.sum_pair h27, Finset.sum_pair h27, Finset.sum_pair h27,
            figOnePseudoInv33_symm 7 2, ← figOnePseudoInv33_pair_opt]; ring
        have hgt : (19 : ℝ) < (qij : ℝ) := by exact_mod_cast figOnePseudoInv33_pair_gt i j hij hp
        have hOij :
            (fun ε ↦ (isHermitian_perturbedLaplacian figOneGraph ε {i, j}).minEigenvalue -
              ((2 / 11 : ℝ) * ε + (-(qij : ℝ) / 363) * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
          (isBigO_minEigenvalue_figOneGraph {i, j}).congr'
            (Eventually.of_forall fun ε ↦ by
              simp only [Finset.card_pair hne_ij, Nat.cast_ofNat, hsum_ij]; ring) EventuallyEq.rfl
        have hO27 :
            (fun ε ↦ (isHermitian_perturbedLaplacian figOneGraph ε {2, 7}).minEigenvalue -
              ((2 / 11 : ℝ) * ε + (-19 / 363 : ℝ) * ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 3) :=
          (isBigO_minEigenvalue_figOneGraph {2, 7}).congr'
            (Eventually.of_forall fun ε ↦ by
              have h27 : (2 : Fin 11) ≠ 7 := by decide
              simp only [Finset.card_pair h27, Nat.cast_ofNat, hsum_27, Int.cast_ofNat]; ring)
            EventuallyEq.rfl
        exact (eventually_lt_of_second_order_lt hOij hO27 (by linarith)).mono fun _ h _ _ ↦ h
    · exact Eventually.of_forall fun _ h _ ↦ absurd h hij
  filter_upwards [eventually_all.mpr h1_pw, eventually_all.mpr h2_pw] with ε h1 h2
  have h1_strict : ∀ S : Finset (Fin 11), S.card = 1 → S ≠ {4} →
      (isHermitian_perturbedLaplacian figOneGraph ε S).minEigenvalue <
        (isHermitian_perturbedLaplacian figOneGraph ε {4}).minEigenvalue := fun S hS hSne ↦ by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
    exact h1 i fun hi ↦ hSne (by subst hi; rfl)
  have h2_strict : ∀ S : Finset (Fin 11), S.card = 2 → S ≠ {2, 7} →
      (isHermitian_perturbedLaplacian figOneGraph ε S).minEigenvalue <
        (isHermitian_perturbedLaplacian figOneGraph ε {2, 7}).minEigenvalue :=
      fun S hS hSne ↦ by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact h2 (u, v) hlt fun hp ↦ hSne (by cases hp; rfl)
    · exact absurd heq huv
    · rw [Finset.pair_comm]
      exact h2 (v, u) hgt fun hp ↦ hSne (by cases hp; exact Finset.pair_comm _ _)
  refine ⟨(isMPLSEOptimal_def _ _ _ _).mpr ⟨Finset.card_singleton 4, fun S' hS' ↦ ?_⟩, h1_strict,
    (isMPLSEOptimal_def _ _ _ _).mpr ⟨by decide, fun S' hS' ↦ ?_⟩, h2_strict, by decide⟩
  · by_cases heq : S' = {4}
    · subst heq; exact le_rfl
    · exact (h1_strict S' hS' heq).le
  · by_cases heq : S' = {2, 7}
    · subst heq; exact le_rfl
    · exact (h2_strict S' hS' heq).le

end BenchmarkNonMonotonicity

end Papers.arxiv_2406_05512
