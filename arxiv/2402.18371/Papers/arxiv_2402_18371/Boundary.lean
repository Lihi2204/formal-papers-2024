module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Computability.Automata.BuchiAutomaton
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2402_18371.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Boundary Automaton, Neighbor Tiling, and Topological Boundary of the Knuth Twin Dragon

Plane tiling of $\mathbb{C}$ by Gaussian-integer translates of the Knuth Twin Dragon $\mathcal{K}$,
classification of its six neighboring tiles, the 6-state boundary Büchi automaton $\mathcal{G}'$
(Figure 1) in base $\alpha = -1 + i$ and its 4-step block-grouped base-$(-4)$ automaton
$\mathcal{G}$, co-determinism, Perron–Frobenius irreducibility and spectral radius, and the exact
topological boundary theorem $\partial \mathcal{K} = \pi_\alpha(L(\mathcal{G}')) =
\pi_{-4}(L(\mathcal{G}))$ for `arXiv:2402.18371v1`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* **Base-$\alpha$ coding and Gaussian plane tiling**: `alphaCoding`, `continuous_alphaCoding`,
  `range_alphaCoding`, `alphaCoding_cons`, `alphaCoding_eq_negFourCoding`,
  `forall_exists_isGaussianInt_mem_twinDragon_add`, `iUnion_twinDragon_add_gaussianInt`.
* **Neighbor offsets and tile classification**: `boundaryOffset`, `injective_boundaryOffset`,
  `isGaussianInt_boundaryOffset`, `boundaryOffset_ne_zero`,
  `mem_range_boundaryOffset_of_inter_nonempty`.
* **Boundary automata $\mathcal{G}'$ and $\mathcal{G}$**: `boundaryAlphaEdgeBool`,
  `boundaryAutomatonAlpha`, `boundaryAlphaPathBool`, `hasFiniteRun_boundaryAutomatonAlpha_iff`,
  `boundaryAutomatonNegFour`, `boundaryAlphaEdgeBool_eq_true_iff`,
  `twinDragon_inter_add_boundaryOffset`, `isCoDeterministic_boundaryAutomatonAlpha`,
  `isCoDeterministic_boundaryAutomatonNegFour`.
* **Perron–Frobenius irreducibility and eigenvector**: `boundaryPerronVec`,
  `boundaryPerronVec_pos`, `isIrreducible_adjacencyMatrix_boundaryAutomatonAlpha`,
  `isIrreducible_adjacencyMatrix_boundaryAutomatonNegFour`,
  `adjacencyMatrix_boundaryAutomatonNegFour_eq_pow`,
  `adjacencyMatrix_boundaryAutomatonAlpha_mulVec`, `perronRoot_boundaryAutomatonAlpha`,
  `perronRoot_boundaryAutomatonNegFour`.
* **Topological boundary $\partial \mathcal{K}$**: `dimH_iUnion_neighbors_lt_two`,
  `nonempty_interior_twinDragon`, `closure_interior_twinDragon`,
  `disjoint_interior_twinDragon_translate`, `frontier_twinDragon_eq_iUnion_neighbors`,
  `frontier_twinDragon_eq_image_alpha`, `frontier_twinDragon_eq_image_negFour`,
  `not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_g3`,
  `not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_zero_g4`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 2, Figure 1 (`\label{fig:G}`, lines 118–138), Theorem 2.5
  (`\label{t:Hd}`, lines 200–210), and Remark 2.6 (`\label{rem:MW}`, line 226); Section 3,
  proofs of Theorems 3.1–3.3 (lines 281–291, 381–392, 419–423).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_18371

open scoped Pointwise Matrix ENNReal NNReal Topology

/-! ### Section 1: Base-$\alpha$ Coding Map and Gaussian Integer Tiling of $\mathbb{C}$ -/

private lemma inv_sqrt_two_bounds : 0 ≤ (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < 1 := by
  have hsqrt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ hsqrt⟩

/-- The canonical base-$\alpha$ coding map $d \mapsto \sum_{k=0}^\infty d_k / \alpha^{k+1}$. -/
noncomputable def alphaCoding (d : ℕ → Fin 2) : ℂ := alphaSeries (fun k ↦ (d k : ℕ))

theorem alphaCoding_def (d : ℕ → Fin 2) : alphaCoding d = alphaSeries (fun k ↦ (d k : ℕ)) := rfl

/-- `alphaCoding` is continuous on $\{0, 1\}^{\mathbb{N}}$. -/
theorem continuous_alphaCoding : Continuous alphaCoding := by
  obtain ⟨hr_nn, hr_lt⟩ := inv_sqrt_two_bounds
  have hgeom : Summable (fun k : ℕ ↦ ((Real.sqrt 2)⁻¹) ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one hr_nn hr_lt).mul_right (Real.sqrt 2)⁻¹
  refine continuous_tsum (fun k ↦ ((continuous_of_discreteTopology
    (f := fun x : Fin 2 ↦ ((x : ℕ) : ℂ))).comp (continuous_apply k)).div_const _) hgeom fun k d ↦ ?_
  rw [norm_div, Complex.norm_natCast, norm_pow, norm_twinDragonBase, div_eq_mul_inv, ← inv_pow]
  exact mul_le_of_le_one_left (pow_nonneg hr_nn (k + 1))
    (by exact_mod_cast Nat.le_of_lt_succ (d k).isLt)

/-- The range of `alphaCoding` equals the Knuth Twin Dragon $\mathcal{K}$. -/
@[simp] theorem range_alphaCoding : Set.range alphaCoding = twinDragon := by
  ext z; rw [mem_twinDragon_iff_fin2, Set.mem_range]; rfl

private lemma alphaCoding_mem_twinDragon (d : ℕ → Fin 2) : alphaCoding d ∈ twinDragon := by
  rw [← range_alphaCoding]; exact ⟨d, rfl⟩

private lemma norm_alphaCoding_le_two (d : ℕ → Fin 2) : ‖alphaCoding d‖ ≤ 2 :=
  norm_le_two_of_mem_twinDragon (alphaCoding_mem_twinDragon d)

private lemma isClosed_twinDragon_add_singleton (γ : ℂ) :
    IsClosed (twinDragon + ({γ} : Set ℂ)) := by
  rw [Set.add_singleton]
  exact (isCompact_twinDragon.image (continuous_id.add continuous_const)).isClosed

private lemma gauss_coords_mem_Icc {a b B : ℤ}
    (h : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ (B : ℝ)) :
    a ∈ Finset.Icc (-B) B ∧ b ∈ Finset.Icc (-B) B := by
  have h1 : |(a : ℝ)| ≤ (B : ℝ) := by
    simpa using (Complex.abs_re_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)).trans h
  have h2 : |(b : ℝ)| ≤ (B : ℝ) := by
    simpa using (Complex.abs_im_le_norm ((a : ℂ) + (b : ℂ) * Complex.I)).trans h
  rw [abs_le] at h1 h2
  exact ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩

/-- One-step shift identity $\pi_\alpha(d_0 d_1 \cdots) = d_0 / \alpha + \pi_\alpha(d_1 \cdots) /
\alpha$. -/
theorem alphaCoding_cons (d : ℕ → Fin 2) : alphaCoding d =
    ((d 0 : ℕ) : ℂ) / twinDragonBase + alphaCoding (fun k ↦ d (k + 1)) / twinDragonBase := by
  rw [alphaCoding_def, alphaCoding_def, alphaSeries_def, alphaSeries_def,
    (summable_alphaSeries_fin2 d).tsum_eq_zero_add, pow_one]
  congr 1; rw [div_eq_mul_inv, ← tsum_mul_right]
  exact tsum_congr fun k ↦ by rw [pow_succ', ← div_eq_mul_inv, div_div, mul_comm twinDragonBase]

private lemma twinDragonBase_mul_alphaCoding (d : ℕ → Fin 2) :
    twinDragonBase * alphaCoding d = ((d 0 : ℕ) : ℂ) + alphaCoding (fun k ↦ d (k + 1)) := by
  have hα := twinDragonBase_ne_zero
  rw [alphaCoding_cons, mul_add, mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hα]

private lemma twinDragonBase_mul_alphaCoding_add (d : ℕ → Fin 2) (n : ℕ) :
    twinDragonBase * alphaCoding (fun k ↦ d (n + k)) =
      ((d n : ℕ) : ℂ) + alphaCoding (fun k ↦ d (n + 1 + k)) := by
  simpa [show (fun k ↦ d (n + (k + 1))) = (fun k ↦ d (n + 1 + k)) from
    funext fun k ↦ congr_arg d (by omega)] using twinDragonBase_mul_alphaCoding (fun k ↦ d (n + k))

private lemma alphaCoding_split (d : ℕ → Fin 2) (n : ℕ) : alphaCoding d =
    (∑ k ∈ Finset.range n, ((d k : ℕ) : ℂ) / twinDragonBase ^ (k + 1)) +
      alphaCoding (fun k ↦ d (n + k)) / twinDragonBase ^ n := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_one, alphaCoding_cons d, ih (fun k ↦ d (k + 1)),
      show (fun k ↦ d (n + k + 1)) = (fun k ↦ d (n + 1 + k)) from
        funext fun k ↦ congr_arg d (by omega), add_div, Finset.sum_div,
      show (∑ x ∈ Finset.range n, ((d (x + 1) : ℕ) : ℂ) / twinDragonBase ^ (x + 1) /
          twinDragonBase) = ∑ k ∈ Finset.range n, ((d (k + 1) : ℕ) : ℂ) /
            twinDragonBase ^ (k + 1 + 1) from
        Finset.sum_congr rfl fun k _ ↦ by rw [div_div, ← pow_succ],
      div_div, ← pow_succ]
    ring

/-- Four-step radix grouping identity relating `alphaCoding` to `negFourCoding`. -/
theorem alphaCoding_eq_negFourCoding (d : ℕ → Fin 2) : alphaCoding d =
    negFourCoding (fun k ↦ blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j))) := by
  let f : ℕ → ℂ := fun n ↦ ((d n : ℕ) : ℂ) / twinDragonBase ^ (n + 1)
  let g : ℕ → ℂ := fun k ↦
    (blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)) : ℂ) / (-4 : ℂ) ^ (k + 1)
  have hterm : ∀ k : ℕ, f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3) = g k :=
    fun k ↦ by
      dsimp only [f, g]; rw [coe_blockDigitEquiv, blockDigit_def]
      simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.isValue]
      rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
      have hα := twinDragonBase_ne_zero
      rw [← show twinDragonBase ^ (4 * k + 4) = (-4 : ℂ) ^ (k + 1) by
        rw [show 4 * k + 4 = 4 * (k + 1) by omega, pow_mul, twinDragonBase_pow_four],
        eq_div_iff (pow_ne_zero _ hα), add_mul, add_mul, add_mul]
      nth_rw 1 [show twinDragonBase ^ (4 * k + 4) =
        twinDragonBase ^ (4 * k + 1) * twinDragonBase ^ 3 by rw [← pow_add]]
      nth_rw 1 [show twinDragonBase ^ (4 * k + 4) =
        twinDragonBase ^ (4 * k + 2) * twinDragonBase ^ 2 by rw [← pow_add]]
      nth_rw 1 [show twinDragonBase ^ (4 * k + 4) =
        twinDragonBase ^ (4 * k + 3) * twinDragonBase by rw [← pow_succ]]
      field_simp [pow_ne_zero (4 * k + 1) hα, pow_ne_zero (4 * k + 2) hα,
        pow_ne_zero (4 * k + 3) hα, pow_ne_zero (4 * k + 4) hα]
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range (4 * N), f n = ∑ k ∈ Finset.range N, g k := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      linear_combination hterm N
  have h4N : Filter.Tendsto (fun N : ℕ ↦ 4 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
  rw [alphaCoding_def, alphaSeries_def, negFourCoding_def, negFourSeries_def]
  exact tendsto_nhds_unique
    (((summable_alphaSeries_fin2 d).hasSum.tendsto_sum_nat.comp h4N).congr hpartial)
    (summable_negFourSeries fun _ ↦ (blockDigitEquiv _).prop).hasSum.tendsto_sum_nat

private lemma cns_approx_step (z : ℂ) (n : ℕ) :
    ∃ w γ : ℂ, w ∈ twinDragon ∧ IsGaussianInt γ ∧ ‖z - (w + γ)‖ ≤ ((Real.sqrt 2)⁻¹) ^ n := by
  let ζ : ℂ := twinDragonBase ^ n * z
  let a : ℤ := ⌊ζ.re + 1 / 2⌋; let b : ℤ := ⌊ζ.im + 1 / 2⌋
  let β : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hhalf : ∀ x : ℝ, |x - ((⌊x + 1 / 2⌋ : ℤ) : ℝ)| ≤ 1 / 2 := fun x ↦
    abs_le.mpr ⟨by linarith [Int.floor_le (x + 1 / 2)],
      by linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩
  have hζβ_norm : ‖ζ - β‖ ≤ 1 := by
    have hre : |(ζ - β).re| ≤ 1 / 2 := by simpa [β, a] using hhalf ζ.re
    have him : |(ζ - β).im| ≤ 1 / 2 := by simpa [β, b] using hhalf ζ.im
    linarith [Complex.norm_le_abs_re_add_abs_im (ζ - β)]
  have hβ_adj : β ∈ Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) := by
    change β ∈ (Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) : Set ℂ)
    rw [adjoin_twinDragonBase_eq_gaussianInt]; exact isGaussianInt_iff.mpr ⟨a, b, rfl⟩
  obtain ⟨_, _, hex, _⟩ := isCanonicalNumberSystem_iff_range_repr.mp
    isCanonicalNumberSystem_twinDragonBase
  obtain ⟨M, c, hc01, hc0, hβ_eq⟩ := hex β hβ_adj
  let N : ℕ := max (M + 1) n; let m : ℕ := N - n
  have hpad : β = ∑ k ∈ Finset.range N, (c k : ℂ) * twinDragonBase ^ k := by
    rw [hβ_eq]; refine Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _)) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk; simp [hc0 k (by omega)]
  have hsplit : β = (∑ k ∈ Finset.range n, (c k : ℂ) * twinDragonBase ^ k) +
      twinDragonBase ^ n * (∑ j ∈ Finset.range m, (c (n + j) : ℂ) * twinDragonBase ^ j) := by
    rw [hpad, show N = n + m from (Nat.add_sub_of_le (Nat.le_max_right _ _)).symm,
      Finset.sum_range_add, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring)
  let γ : ℂ := ∑ j ∈ Finset.range m, (c (n + j) : ℂ) * twinDragonBase ^ j
  let w : ℂ := (∑ k ∈ Finset.range n, (c k : ℂ) * twinDragonBase ^ k) / twinDragonBase ^ n
  have hw_mem : w ∈ twinDragon := by
    let d : ℕ → ℕ := fun j ↦ if j < n then c (n - 1 - j) else 0
    have hd01 : ∀ j, d j ∈ ({0, 1} : Set ℕ) := fun j ↦ by
      dsimp only [d]; split_ifs; exacts [hc01 _, by simp]
    rw [mem_twinDragon_iff_tsum]; refine ⟨d, hd01, ?_⟩
    rw [alphaSeries_def, tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp [show d j = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hj]]
    dsimp only [w]
    rw [← Finset.sum_range_reflect (fun k ↦ (c k : ℂ) * twinDragonBase ^ k) n, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    rw [show d j = c (n - 1 - j) from ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      show twinDragonBase ^ n = twinDragonBase ^ (j + 1) * twinDragonBase ^ (n - 1 - j) by
        rw [← pow_add]; congr 1; omega,
      mul_div_mul_right _ _ (pow_ne_zero _ twinDragonBase_ne_zero)]
  have hαn : twinDragonBase ^ n ≠ 0 := pow_ne_zero n twinDragonBase_ne_zero
  have hdiff : z - (w + γ) = (ζ - β) / twinDragonBase ^ n := by
    rw [eq_div_iff hαn]; dsimp only [ζ, w]; rw [hsplit]; field_simp [hαn]; ring
  refine ⟨w, γ, hw_mem, IsGaussianInt.sum _ fun j _ ↦
    (IsGaussianInt.natCast _).mul (IsGaussianInt.twinDragonBase.pow j), ?_⟩
  rw [hdiff, norm_div, norm_pow, norm_twinDragonBase, div_eq_mul_inv, ← inv_pow]
  simpa using mul_le_mul_of_nonneg_right hζβ_norm (pow_nonneg inv_sqrt_two_bounds.1 n)

/-- Gaussian integer plane tiling by the Knuth Twin Dragon: every $z \in \mathbb{C}$ lies in
$\mathcal{K} + \{\gamma\}$ for some Gaussian integer $\gamma \in \mathbb{Z}[i]$. -/
theorem forall_exists_isGaussianInt_mem_twinDragon_add (z : ℂ) :
    ∃ γ : ℂ, IsGaussianInt γ ∧ z ∈ twinDragon + ({γ} : Set ℂ) := by
  choose w γ hw hγ hdist using cns_approx_step z
  obtain ⟨hr_nn, hr_lt⟩ := inv_sqrt_two_bounds
  let B : ℤ := (⌈‖z‖ + 3⌉₊ : ℤ)
  let S : Finset ℂ := (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image fun p : ℤ × ℤ ↦
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hγ_mem_S : ∀ n : ℕ, γ n ∈ S := fun n ↦ by
    rcases isGaussianInt_iff.mp (hγ n) with ⟨a, b, heq⟩
    have hnorm_γ : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ (B : ℝ) := by
      rw [← heq]
      have hB : ‖z‖ + 3 ≤ (B : ℝ) := by exact_mod_cast Nat.le_ceil (‖z‖ + 3)
      have heq_norm : ‖γ n‖ = ‖z - w n - (z - (w n + γ n))‖ := by ring_nf
      linarith [heq_norm, norm_sub_le (z - w n) (z - (w n + γ n)), norm_sub_le z (w n),
        norm_le_two_of_mem_twinDragon (hw n), (hdist n).trans (pow_le_one₀ hr_nn hr_lt.le)]
    obtain ⟨ha_mem, hb_mem⟩ := gauss_coords_mem_Icc hnorm_γ
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, heq.symm⟩
  let F : Set ℂ := ⋃ u ∈ (S : Set ℂ), twinDragon + ({u} : Set ℂ)
  have hF_closed : IsClosed F :=
    S.finite_toSet.isClosed_biUnion fun u _ ↦ isClosed_twinDragon_add_singleton u
  have htend : Filter.Tendsto (fun n : ℕ ↦ w n + γ n) Filter.atTop (nhds z) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_sub_rev z (w n + γ n) ▸ hdist n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
  have hzF : z ∈ F := hF_closed.mem_of_tendsto htend <| Filter.Eventually.of_forall fun n ↦
    Set.mem_biUnion (hγ_mem_S n) (by rw [Set.add_singleton]; exact ⟨w n, hw n, rfl⟩)
  rcases Set.mem_iUnion₂.mp hzF with ⟨u, huS, hzu⟩
  rcases Finset.mem_image.mp huS with ⟨⟨a, b⟩, _, rfl⟩
  exact ⟨_, isGaussianInt_iff.mpr ⟨a, b, rfl⟩, hzu⟩

/-- Indexed-union form of the Gaussian integer tiling of $\mathbb{C}$ by $\mathcal{K}$. -/
theorem iUnion_twinDragon_add_gaussianInt :
    (⋃ (γ : {w : ℂ // IsGaussianInt w}), twinDragon + ({(γ : ℂ)} : Set ℂ)) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ let ⟨γ, hγ, hz⟩ := forall_exists_isGaussianInt_mem_twinDragon_add z
    Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hz⟩

/-! ### Section 2: Six Neighbor Offsets and Neighbor Tile Classification -/

/-- The six nonzero Gaussian-integer neighbor offsets $g_1, \dots, g_6$ (`0 .. 5`) of
$\mathcal{K}$. -/
noncomputable def boundaryOffset : Fin 6 → ℂ :=
  ![1, -1 - Complex.I, Complex.I, -Complex.I, 1 + Complex.I, -1]

theorem boundaryOffset_def : boundaryOffset =
    ![1, -1 - Complex.I, Complex.I, -Complex.I, 1 + Complex.I, -1] := rfl

@[simp] theorem boundaryOffset_zero : boundaryOffset 0 = 1 := rfl
@[simp] theorem boundaryOffset_one : boundaryOffset 1 = -1 - Complex.I := rfl
@[simp] theorem boundaryOffset_two : boundaryOffset 2 = Complex.I := rfl
@[simp] theorem boundaryOffset_three : boundaryOffset 3 = -Complex.I := rfl
@[simp] theorem boundaryOffset_four : boundaryOffset 4 = 1 + Complex.I := rfl
@[simp] theorem boundaryOffset_five : boundaryOffset 5 = -1 := rfl

/-- The six neighbor offsets `boundaryOffset` are pairwise distinct. -/
theorem injective_boundaryOffset : Function.Injective boundaryOffset := fun i j h ↦ by
  by_cases hij : i = j
  · exact hij
  · exfalso; rw [Complex.ext_iff] at h; revert h hij
    fin_cases i <;> fin_cases j <;> norm_num [boundaryOffset_def]

/-- Every neighbor offset `boundaryOffset j` is a Gaussian integer. -/
theorem isGaussianInt_boundaryOffset (j : Fin 6) : IsGaussianInt (boundaryOffset j) := by
  fin_cases j <;> dsimp only
  exacts [isGaussianInt_iff.mpr ⟨1, 0, by simp⟩, isGaussianInt_iff.mpr ⟨-1, -1, by simp; ring⟩,
    isGaussianInt_iff.mpr ⟨0, 1, by simp⟩, isGaussianInt_iff.mpr ⟨0, -1, by simp⟩,
    isGaussianInt_iff.mpr ⟨1, 1, by simp⟩, isGaussianInt_iff.mpr ⟨-1, 0, by simp⟩]

/-- Every neighbor offset `boundaryOffset j` is nonzero. -/
theorem boundaryOffset_ne_zero (j : Fin 6) : boundaryOffset j ≠ 0 := by
  fin_cases j <;> intro h <;> simp [Complex.ext_iff] at h

private lemma im_mem_Icc_of_mem_twinDragonBase_smul {u : ℂ}
    (hu : u ∈ twinDragonBase • twinDragon) : u.im ∈ Set.Icc (-14 / 15) (11 / 15) := by
  rw [twinDragonBase_smul_twinDragon, Set.mem_union, Set.add_singleton, Set.mem_image] at hu
  rcases hu with hu | ⟨v, hv, rfl⟩
  exacts [im_mem_Icc_of_mem_twinDragon hu, by simpa using im_mem_Icc_of_mem_twinDragon hv]

/-- Classification of neighboring tiles: if $\gamma \in \mathbb{Z}[i] \setminus \{0\}$ satisfies
$\mathcal{K} \cap (\mathcal{K} + \{\gamma\}) \neq \emptyset$, then $\gamma \in \mathrm{range}\,
\mathrm{boundaryOffset}$. -/
theorem mem_range_boundaryOffset_of_inter_nonempty {γ : ℂ} (hγ : IsGaussianInt γ) (hγ0 : γ ≠ 0)
    (hne : (twinDragon ∩ (twinDragon + ({γ} : Set ℂ))).Nonempty) :
    γ ∈ Set.range boundaryOffset := by
  rcases hne with ⟨z, hz, hzγ⟩
  rw [Set.add_singleton, Set.mem_image] at hzγ; rcases hzγ with ⟨w, hw, hwz⟩
  have hγ_eq : γ = z - w := eq_sub_of_add_eq' hwz
  rcases re_mem_Icc_of_mem_twinDragon hz with ⟨hz_re₁, hz_re₂⟩
  rcases re_mem_Icc_of_mem_twinDragon hw with ⟨hw_re₁, hw_re₂⟩
  rcases im_mem_Icc_of_mem_twinDragon hz with ⟨hz_im₁, hz_im₂⟩
  rcases im_mem_Icc_of_mem_twinDragon hw with ⟨hw_im₁, hw_im₂⟩
  have hαz_im := im_mem_Icc_of_mem_twinDragonBase_smul (Set.smul_mem_smul_set hz)
  have hαw_im := im_mem_Icc_of_mem_twinDragonBase_smul (Set.smul_mem_smul_set hw)
  have hαγ_im : (twinDragonBase * γ).im ∈ Set.Icc (-5 / 3) (5 / 3) := by
    have heq : (twinDragonBase * γ).im = (twinDragonBase • z).im - (twinDragonBase • w).im := by
      change (twinDragonBase * γ).im = (twinDragonBase * z).im - (twinDragonBase * w).im
      rw [hγ_eq, mul_sub, Complex.sub_im]
    rw [heq]; exact ⟨by linarith [hαz_im.1, hαw_im.2], by linarith [hαz_im.2, hαw_im.1]⟩
  rcases isGaussianInt_iff.mp hγ with ⟨a, b, rfl⟩
  have ha_re : (a : ℝ) = z.re - w.re := by simpa using congr_arg Complex.re hγ_eq
  have hb_im : (b : ℝ) = z.im - w.im := by simpa using congr_arg Complex.im hγ_eq
  have hint_bd : ∀ c : ℤ, (-2 : ℝ) < (c : ℝ) → (c : ℝ) < 2 → -1 ≤ c ∧ c ≤ 1 := fun c h1 h2 ↦ by
    have h1z : (-2 : ℤ) < c := by exact_mod_cast h1
    have h2z : c < 2 := by exact_mod_cast h2
    omega
  obtain ⟨ha₁, ha₂⟩ := hint_bd a (by linarith) (by linarith)
  obtain ⟨hb₁, hb₂⟩ := hint_bd b (by linarith) (by linarith)
  have hαab_im : (twinDragonBase * ((a : ℂ) + (b : ℂ) * Complex.I)).im = (a : ℝ) - (b : ℝ) := by
    rw [twinDragonBase_def]; simp; ring
  rw [hαab_im] at hαγ_im; rcases hαγ_im with ⟨hα₁, hα₂⟩
  interval_cases a <;> interval_cases b
  exacts [⟨1, by simp; ring⟩, ⟨5, by simp⟩, absurd hα₁ (by norm_num), ⟨3, by simp⟩,
    absurd (by simp) hγ0, ⟨2, by simp⟩, absurd hα₂ (by norm_num), ⟨0, by simp⟩, ⟨4, by simp⟩]

/-! ### Section 3: Boundary Automaton $\mathcal{G}'$ and Base-$(-4)$ Automaton $\mathcal{G}$ -/

/-- Computable boolean transition relation encoding the 10 directed edges of the 6-state
base-$\alpha$ boundary automaton (`0 .. 5`). -/
def boundaryAlphaEdgeBool (q : Fin 6) (a : Fin 2) (q' : Fin 6) : Bool :=
  match q.1, a.1, q'.1 with
  | 1, 1, 0 | 0, 0, 2 | 2, 0, 1 | 2, 1, 1 | 2, 0, 3
  | 3, 1, 2 | 3, 0, 4 | 3, 1, 4 | 4, 0, 5 | 5, 1, 3 => true
  | _, _, _ => false

theorem boundaryAlphaEdgeBool_def (q : Fin 6) (a : Fin 2) (q' : Fin 6) :
    boundaryAlphaEdgeBool q a q' =
      match q.1, a.1, q'.1 with
      | 1, 1, 0 | 0, 0, 2 | 2, 0, 1 | 2, 1, 1 | 2, 0, 3
      | 3, 1, 2 | 3, 0, 4 | 3, 1, 4 | 4, 0, 5 | 5, 1, 3 => true
      | _, _, _ => false := rfl

/-- The 6-state boundary Büchi automaton $\mathcal{G}'$ over $\{0, 1\}$ in base $\alpha$. -/
def boundaryAutomatonAlpha : NBA (Fin 2) (Fin 6) :=
  { step := fun q a ↦ {q' | boundaryAlphaEdgeBool q a q' = true}
    start := Set.univ
    accept := Set.univ }

theorem boundaryAutomatonAlpha_def : boundaryAutomatonAlpha =
    { step := fun q a ↦ {q' | boundaryAlphaEdgeBool q a q' = true}
      start := Set.univ
      accept := Set.univ } := rfl

@[simp] theorem boundaryAutomatonAlpha_start : boundaryAutomatonAlpha.start = Set.univ := rfl
@[simp] theorem boundaryAutomatonAlpha_accept : boundaryAutomatonAlpha.accept = Set.univ := rfl

@[simp, grind =] theorem mem_boundaryAutomatonAlpha_step_iff {q q' : Fin 6} {a : Fin 2} :
    q' ∈ boundaryAutomatonAlpha.step q a ↔ boundaryAlphaEdgeBool q a q' = true := Iff.rfl

/-- Computable boolean finite-path checker for `boundaryAutomatonAlpha`. -/
def boundaryAlphaPathBool : Fin 6 → List (Fin 2) → Fin 6 → Bool
  | q, [], q' => decide (q = q')
  | q, a :: w, q' =>
    (List.finRange 6).any fun q₁ ↦ boundaryAlphaEdgeBool q a q₁ && boundaryAlphaPathBool q₁ w q'

@[simp] theorem boundaryAlphaPathBool_nil (q q' : Fin 6) :
    boundaryAlphaPathBool q [] q' = decide (q = q') := rfl

@[simp] theorem boundaryAlphaPathBool_cons (q : Fin 6) (a : Fin 2) (w : List (Fin 2)) (q' : Fin 6) :
    boundaryAlphaPathBool q (a :: w) q' = (List.finRange 6).any fun q₁ ↦
      boundaryAlphaEdgeBool q a q₁ && boundaryAlphaPathBool q₁ w q' := rfl

/-- Equivalence between `boundaryAutomatonAlpha.HasFiniteRun` and `boundaryAlphaPathBool`. -/
@[simp] theorem hasFiniteRun_boundaryAutomatonAlpha_iff (q : Fin 6) (w : List (Fin 2))
    (q' : Fin 6) :
    boundaryAutomatonAlpha.HasFiniteRun q q' w ↔ boundaryAlphaPathBool q w q' = true := by
  induction w generalizing q with
  | nil => rw [NBA.hasFiniteRun_nil, boundaryAlphaPathBool_nil, decide_eq_true_eq, eq_comm]
  | cons a w ih =>
    rw [NBA.hasFiniteRun_cons, boundaryAlphaPathBool_cons, List.any_eq_true]
    simp only [List.mem_finRange, true_and, Bool.and_eq_true, mem_boundaryAutomatonAlpha_step_iff,
      ih]

/-- The 4-step block-grouped boundary Büchi automaton $\mathcal{G}$ over $\mathcal{D}$. -/
noncomputable def boundaryAutomatonNegFour : NBA twinDragonDigits (Fin 6) :=
  boundaryAutomatonAlpha.blockAutomaton 4 blockDigitEquiv

theorem boundaryAutomatonNegFour_def :
    boundaryAutomatonNegFour = boundaryAutomatonAlpha.blockAutomaton 4 blockDigitEquiv := rfl

@[simp] theorem boundaryAutomatonNegFour_start : boundaryAutomatonNegFour.start = Set.univ := rfl
@[simp] theorem boundaryAutomatonNegFour_accept : boundaryAutomatonNegFour.accept = Set.univ := rfl

private def boundaryOffsetRe : Fin 6 → ℤ := ![1, -1, 0, 0, 1, -1]
private def boundaryOffsetIm : Fin 6 → ℤ := ![0, -1, 1, -1, 1, 0]

private lemma boundaryOffset_eq_re_im (j : Fin 6) :
    boundaryOffset j = (boundaryOffsetRe j : ℂ) + (boundaryOffsetIm j : ℂ) * Complex.I := by
  fin_cases j <;> dsimp only [boundaryOffsetRe, boundaryOffsetIm]
  exacts [by simp, by simp; ring, by simp, by simp, by simp, by simp]

private lemma step_boundaryOffset_eq_int_iff (q : Fin 6) (d e : Fin 2) (a b : ℤ) :
    twinDragonBase * boundaryOffset q - ((d : ℕ) : ℂ) + ((e : ℕ) : ℂ) =
        (a : ℂ) + (b : ℂ) * Complex.I ↔
      -boundaryOffsetRe q - boundaryOffsetIm q - (d : ℤ) + (e : ℤ) = a ∧
        boundaryOffsetRe q - boundaryOffsetIm q = b := by
  rw [boundaryOffset_eq_re_im q, twinDragonBase_def, Complex.ext_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
    Complex.I_re, Complex.intCast_re, Complex.natCast_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.neg_im, Complex.one_im, Complex.I_im, Complex.intCast_im,
    Complex.natCast_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  refine ⟨fun ⟨hre, him⟩ ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · exact_mod_cast (show (-boundaryOffsetRe q - boundaryOffsetIm q - (d : ℤ) + (e : ℤ) : ℝ) = a by
      push_cast; linarith)
  · exact_mod_cast (show (boundaryOffsetRe q - boundaryOffsetIm q : ℝ) = b by linarith)
  · have hre' : (-boundaryOffsetRe q - boundaryOffsetIm q - (d : ℤ) + (e : ℤ) : ℝ) = a := by
      exact_mod_cast hre
    have him' : (boundaryOffsetRe q - boundaryOffsetIm q : ℝ) = b := by exact_mod_cast him
    push_cast at hre' him'; exact ⟨by linarith, by linarith⟩

/-- Algebraic neighbor-offset characterization of transitions in `boundaryAutomatonAlpha`: there is
an edge $q \xrightarrow{d} q'$ if and only if $\alpha g_q - d + e = g_{q'}$ for some binary digit
$e \in \{0, 1\}$. -/
theorem boundaryAlphaEdgeBool_eq_true_iff (q : Fin 6) (d : Fin 2) (q' : Fin 6) :
    boundaryAlphaEdgeBool q d q' = true ↔
      ∃ e : Fin 2,
        twinDragonBase * boundaryOffset q - ((d : ℕ) : ℂ) + ((e : ℕ) : ℂ) = boundaryOffset q' := by
  have hdec : ∀ (q : Fin 6) (d : Fin 2) (q' : Fin 6),
      boundaryAlphaEdgeBool q d q' = true ↔
        ∃ e : Fin 2,
          -boundaryOffsetRe q - boundaryOffsetIm q - (d : ℤ) + (e : ℤ) = boundaryOffsetRe q' ∧
            boundaryOffsetRe q - boundaryOffsetIm q = boundaryOffsetIm q' := by decide
  rw [hdec q d q']; exact exists_congr fun e ↦ by
    rw [boundaryOffset_eq_re_im q', step_boundaryOffset_eq_int_iff]

private lemma step_boundaryOffset_ne_zero (q : Fin 6) (d e : Fin 2) :
    twinDragonBase * boundaryOffset q - ((d : ℕ) : ℂ) + ((e : ℕ) : ℂ) ≠ 0 := by
  have hdec : ∀ (q : Fin 6) (d e : Fin 2),
      ¬ (-boundaryOffsetRe q - boundaryOffsetIm q - (d : ℤ) + (e : ℤ) = 0 ∧
        boundaryOffsetRe q - boundaryOffsetIm q = 0) := by decide
  exact fun h0 ↦ hdec q d e ((step_boundaryOffset_eq_int_iff q d e 0 0).mp (by simpa using h0))

private lemma norm_boundaryOffset_le_two (j : Fin 6) : ‖boundaryOffset j‖ ≤ 2 := by
  fin_cases j <;> dsimp only
  exacts [by norm_num [boundaryOffset_zero],
    by change ‖(-1 - Complex.I : ℂ)‖ ≤ 2
       linarith [norm_sub_le (-1 : ℂ) Complex.I, norm_neg (1 : ℂ), norm_one (α := ℂ),
         Complex.norm_I],
    by simp [boundaryOffset_two], by simp [boundaryOffset_three],
    by change ‖(1 + Complex.I : ℂ)‖ ≤ 2
       linarith [norm_add_le (1 : ℂ) Complex.I, norm_one (α := ℂ), Complex.norm_I],
    by norm_num [boundaryOffset_five]]

/-- Exact radix-$\alpha$ automaton characterization of each of the six neighbor intersections:
$\mathcal{K} \cap (\mathcal{K} + \{g_j\})$ consists precisely of all $\pi_\alpha(d)$ over infinite
runs $(d, r)$ in `boundaryAutomatonAlpha` starting at state $r_0 = j$. -/
theorem twinDragon_inter_add_boundaryOffset (j : Fin 6) :
    twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ)) =
      {z : ℂ | ∃ (d : ℕ → Fin 2) (r : ℕ → Fin 6),
        r 0 = j ∧ boundaryAutomatonAlpha.IsInfiniteRun d r ∧ alphaCoding d = z} := by
  ext z; constructor
  · rintro ⟨hz, hzγ⟩
    rw [← range_alphaCoding] at hz; rcases hz with ⟨d, rfl⟩
    rw [Set.add_singleton, Set.mem_image, ← range_alphaCoding] at hzγ
    rcases hzγ with ⟨_, ⟨e, rfl⟩, hez⟩
    let γn : ℕ → ℂ := fun n ↦ alphaCoding (fun k ↦ d (n + k)) - alphaCoding (fun k ↦ e (n + k))
    have hrec : ∀ n, γn (n + 1) = twinDragonBase * γn n - ((d n : ℕ) : ℂ) + ((e n : ℕ) : ℂ) :=
      fun n ↦ by
        dsimp only [γn]
        linear_combination -(twinDragonBase_mul_alphaCoding_add d n) +
          twinDragonBase_mul_alphaCoding_add e n
    have hstate : ∀ n : ℕ, ∃ q : Fin 6, γn n = boundaryOffset q := fun n ↦ by
      induction n with
      | zero => refine ⟨j, ?_⟩; dsimp only [γn]; simp only [zero_add]; linear_combination -hez
      | succ n ih =>
        rcases ih with ⟨q, hq⟩
        have hstep : γn (n + 1) =
            twinDragonBase * boundaryOffset q - ((d n : ℕ) : ℂ) + ((e n : ℕ) : ℂ) := by
          rw [hrec n, hq]
        have hgauss : IsGaussianInt (γn (n + 1)) := hstep ▸
          (((IsGaussianInt.twinDragonBase.mul (isGaussianInt_boundaryOffset q)).sub
            (IsGaussianInt.natCast _)).add (IsGaussianInt.natCast _))
        have hinter : (twinDragon ∩ (twinDragon + ({γn (n + 1)} : Set ℂ))).Nonempty :=
          ⟨alphaCoding (fun k ↦ d (n + 1 + k)), alphaCoding_mem_twinDragon _, by
            rw [Set.add_singleton, Set.mem_image]
            exact ⟨alphaCoding (fun k ↦ e (n + 1 + k)), alphaCoding_mem_twinDragon _, by
              dsimp only [γn]; ring⟩⟩
        rcases mem_range_boundaryOffset_of_inter_nonempty hgauss
          (hstep ▸ step_boundaryOffset_ne_zero q (d n) (e n)) hinter with ⟨q', hq'⟩
        exact ⟨q', hq'.symm⟩
    choose r hr using hstate
    refine ⟨d, r, injective_boundaryOffset ?_,
      (boundaryAutomatonAlpha.isInfiniteRun_iff d r).mpr fun n ↦ ?_, rfl⟩
    · rw [← hr 0]; dsimp only [γn]; simp only [zero_add]; linear_combination -hez
    · rw [mem_boundaryAutomatonAlpha_step_iff, boundaryAlphaEdgeBool_eq_true_iff]
      exact ⟨e n, by rw [← hr n, ← hr (n + 1), hrec n]⟩
  · rintro ⟨d, r, rfl, hr, rfl⟩
    rw [NBA.isInfiniteRun_iff] at hr
    choose e he using fun k ↦ (boundaryAlphaEdgeBool_eq_true_iff (r k) (d k) (r (k + 1))).mp
      (mem_boundaryAutomatonAlpha_step_iff.mp (hr k))
    refine ⟨alphaCoding_mem_twinDragon d, ?_⟩
    rw [Set.add_singleton, Set.mem_image]; refine ⟨alphaCoding e, alphaCoding_mem_twinDragon e, ?_⟩
    let δ : ℕ → ℂ := fun n ↦
      alphaCoding (fun k ↦ d (n + k)) - alphaCoding (fun k ↦ e (n + k)) - boundaryOffset (r n)
    have hδ_pow : ∀ n : ℕ, δ n = twinDragonBase ^ n * δ 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : δ (n + 1) = twinDragonBase * δ n := by
          dsimp only [δ]
          linear_combination -(twinDragonBase_mul_alphaCoding_add d n) +
            twinDragonBase_mul_alphaCoding_add e n + he n
        rw [hstep, ih, pow_succ']; ring
    have hδ_bdd : ∀ n : ℕ, ‖δ n‖ ≤ 6 := fun n ↦ by
      dsimp only [δ]
      linarith [norm_alphaCoding_le_two (fun k ↦ d (n + k)),
        norm_alphaCoding_le_two (fun k ↦ e (n + k)), norm_boundaryOffset_le_two (r n),
        norm_sub_le (alphaCoding (fun k ↦ d (n + k)) - alphaCoding (fun k ↦ e (n + k)))
          (boundaryOffset (r n)),
        norm_sub_le (alphaCoding (fun k ↦ d (n + k))) (alphaCoding (fun k ↦ e (n + k)))]
    have hδ0 : δ 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖δ 0‖ := norm_pos_iff.mpr hne
      obtain ⟨m, hm⟩ := exists_nat_gt (6 / ‖δ 0‖)
      have hm_lt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
      have hpow2 : ‖δ (2 * m)‖ = (2 : ℝ) ^ m * ‖δ 0‖ := by
        rw [hδ_pow (2 * m), norm_mul, norm_pow, norm_twinDragonBase, pow_mul,
          Real.sq_sqrt (by norm_num)]
      nlinarith [hδ_bdd (2 * m), (div_lt_iff₀ hpos).mp hm]
    have hδ0_eq : alphaCoding d - alphaCoding e - boundaryOffset (r 0) = 0 := by simpa [δ] using hδ0
    linear_combination -hδ0_eq

/-- The 6-state base-$\alpha$ boundary automaton `boundaryAutomatonAlpha` is co-deterministic. -/
theorem isCoDeterministic_boundaryAutomatonAlpha : boundaryAutomatonAlpha.IsCoDeterministic := by
  rw [NBA.isCoDeterministic_def]
  have hdec : ∀ (q' : Fin 6) (a : Fin 2) (q₁ q₂ : Fin 6),
      boundaryAlphaEdgeBool q₁ a q' = true → boundaryAlphaEdgeBool q₂ a q' = true → q₁ = q₂ := by
    decide
  exact fun q' a q₁ q₂ h₁ h₂ ↦ hdec q' a q₁ q₂ (mem_boundaryAutomatonAlpha_step_iff.mp h₁)
    (mem_boundaryAutomatonAlpha_step_iff.mp h₂)

/-- The 4-step base-$(-4)$ boundary automaton `boundaryAutomatonNegFour` is co-deterministic. -/
theorem isCoDeterministic_boundaryAutomatonNegFour :
    boundaryAutomatonNegFour.IsCoDeterministic :=
  boundaryAutomatonNegFour_def ▸
    isCoDeterministic_boundaryAutomatonAlpha.blockAutomaton blockDigitEquiv.injective

/-! ### Perron–Frobenius Irreducibility and Eigenvector -/

/-- Explicit right Perron–Frobenius eigenvector $(\lambda, 1, \lambda^2, \lambda^2, 1, \lambda)$
of `boundaryAutomatonAlpha.adjacencyMatrix`. -/
noncomputable def boundaryPerronVec : Fin 6 → ℝ :=
  ![twinDragonLambda, 1, twinDragonLambda ^ 2, twinDragonLambda ^ 2, 1, twinDragonLambda]

theorem boundaryPerronVec_def : boundaryPerronVec =
    ![twinDragonLambda, 1, twinDragonLambda ^ 2, twinDragonLambda ^ 2, 1, twinDragonLambda] := rfl

/-- Every coordinate of `boundaryPerronVec` is strictly positive. -/
theorem boundaryPerronVec_pos (i : Fin 6) : 0 < boundaryPerronVec i := by
  have h := twinDragonLambda_pos; fin_cases i <;> dsimp only
  exacts [h, zero_lt_one, pow_pos h 2, pow_pos h 2, zero_lt_one, h]

private lemma one_le_boundaryPerronVec (i : Fin 6) : 1 ≤ boundaryPerronVec i := by
  have h := one_lt_twinDragonLambda.le; have h2 : 1 ≤ twinDragonLambda ^ 2 := by nlinarith
  fin_cases i <;> dsimp only
  exacts [h, le_rfl, h2, h2, le_rfl, h]

private def boundaryAlphaEdgeCount (q q' : Fin 6) : ℕ :=
  (if boundaryAlphaEdgeBool q 0 q' then 1 else 0) + (if boundaryAlphaEdgeBool q 1 q' then 1 else 0)

private lemma adjacencyMatrix_boundaryAutomatonAlpha_eq_edgeCount (q q' : Fin 6) :
    boundaryAutomatonAlpha.adjacencyMatrix q q' = (boundaryAlphaEdgeCount q q' : ℝ) := by
  rw [NBA.adjacencyMatrix_apply]
  have hset : {a : Fin 2 | q' ∈ boundaryAutomatonAlpha.step q a} =
      ((Finset.univ.filter fun a : Fin 2 ↦ boundaryAlphaEdgeBool q a q') : Set (Fin 2)) := by
    ext a; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Fin.sum_univ_two, boundaryAlphaEdgeCount]

/-- The adjacency matrix of `boundaryAutomatonNegFour` equals the fourth power of
`boundaryAutomatonAlpha.adjacencyMatrix`. -/
theorem adjacencyMatrix_boundaryAutomatonNegFour_eq_pow :
    boundaryAutomatonNegFour.adjacencyMatrix = boundaryAutomatonAlpha.adjacencyMatrix ^ 4 :=
  boundaryAutomatonNegFour_def ▸ NBA.adjacencyMatrix_blockAutomaton_eq_pow
    isCoDeterministic_boundaryAutomatonAlpha 4 blockDigitEquiv.injective

private lemma isIrreducible_of_six_cycle {A : Matrix (Fin 6) (Fin 6) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h05 : Matrix.HasAccess A 0 5) (h53 : Matrix.HasAccess A 5 3) (h34 : Matrix.HasAccess A 3 4)
    (h41 : Matrix.HasAccess A 4 1) (h12 : Matrix.HasAccess A 1 2) (h20 : Matrix.HasAccess A 2 0) :
    A.IsIrreducible := by
  have h10 := h12.trans hA h20; have h40 := h41.trans hA h10; have h30 := h34.trans hA h40
  have h50 := h53.trans hA h30; have h00 := h05.trans hA h50; have h03 := h05.trans hA h53
  have h04 := h03.trans hA h34; have h01 := h04.trans hA h41; have h02 := h01.trans hA h12
  have hto0 : ∀ i : Fin 6, Matrix.HasAccess A i 0 := fun i ↦ by
    fin_cases i <;> dsimp only; exacts [h00, h10, h20, h30, h40, h50]
  have hfrom0 : ∀ j : Fin 6, Matrix.HasAccess A 0 j := fun j ↦ by
    fin_cases j <;> dsimp only; exacts [h00, h01, h02, h03, h04, h05]
  exact (Matrix.isIrreducible_iff_forall_hasAccess hA).mpr fun i j ↦ (hto0 i).trans hA (hfrom0 j)

private lemma hasAccess_negFour_and_alpha (q q' : Fin 6) (w : Fin 4 → Fin 2)
    (hw : boundaryAlphaPathBool q (List.ofFn w) q' = true) :
    Matrix.HasAccess boundaryAutomatonNegFour.adjacencyMatrix q q' ∧
      Matrix.HasAccess boundaryAutomatonAlpha.adjacencyMatrix q q' := by
  have _ : Fintype twinDragonDigits := Finset.fintypeCoeSort twinDragonDigits
  have hpos : 0 < boundaryAutomatonNegFour.adjacencyMatrix q q' :=
    (boundaryAutomatonNegFour.adjacencyMatrix_pos_iff q q').mpr ⟨blockDigitEquiv w, by
      rw [boundaryAutomatonNegFour_def, NBA.mem_blockAutomaton_step_iff]
      exact ⟨w, rfl, (hasFiniteRun_boundaryAutomatonAlpha_iff q (List.ofFn w) q').mpr hw⟩⟩
  refine ⟨Matrix.hasAccess_of_pos hpos, ?_⟩
  rw [Matrix.hasAccess_def]; rw [adjacencyMatrix_boundaryAutomatonNegFour_eq_pow] at hpos
  exact ⟨4, by omega, hpos⟩

/-- The adjacency matrix of `boundaryAutomatonAlpha` is irreducible. -/
theorem isIrreducible_adjacencyMatrix_boundaryAutomatonAlpha :
    boundaryAutomatonAlpha.adjacencyMatrix.IsIrreducible :=
  let h := hasAccess_negFour_and_alpha
  isIrreducible_of_six_cycle (fun i j ↦ boundaryAutomatonAlpha.adjacencyMatrix_nonneg i j)
    (h 0 5 ![0, 0, 0, 0] (by decide)).2 (h 5 3 ![1, 0, 0, 1] (by decide)).2
    (h 3 4 ![0, 0, 1, 0] (by decide)).2 (h 4 1 ![0, 1, 1, 0] (by decide)).2
    (h 1 2 ![1, 0, 0, 1] (by decide)).2 (h 2 0 ![0, 1, 0, 1] (by decide)).2

/-- The adjacency matrix of `boundaryAutomatonNegFour` is irreducible. -/
theorem isIrreducible_adjacencyMatrix_boundaryAutomatonNegFour :
    boundaryAutomatonNegFour.adjacencyMatrix.IsIrreducible :=
  let h := hasAccess_negFour_and_alpha
  isIrreducible_of_six_cycle (fun i j ↦ boundaryAutomatonNegFour.adjacencyMatrix_nonneg i j)
    (h 0 5 ![0, 0, 0, 0] (by decide)).1 (h 5 3 ![1, 0, 0, 1] (by decide)).1
    (h 3 4 ![0, 0, 1, 0] (by decide)).1 (h 4 1 ![0, 1, 1, 0] (by decide)).1
    (h 1 2 ![1, 0, 0, 1] (by decide)).1 (h 2 0 ![0, 1, 0, 1] (by decide)).1

/-- Eigenvector identity $M v = \lambda v$ for `boundaryAutomatonAlpha.adjacencyMatrix`. -/
theorem adjacencyMatrix_boundaryAutomatonAlpha_mulVec :
    boundaryAutomatonAlpha.adjacencyMatrix *ᵥ boundaryPerronVec =
      twinDragonLambda • boundaryPerronVec := by
  let L := twinDragonLambda; let z := (0 : ℕ); let o := (1 : ℕ); let t := (2 : ℕ)
  have hcub : L ^ 3 = L ^ 2 + 2 := twinDragonLambda_pow_three
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul]
  simp only [adjacencyMatrix_boundaryAutomatonAlpha_eq_edgeCount]
  fin_cases i <;> dsimp only
  exacts [by change z * L + z * 1 + o * L ^ 2 + z * L ^ 2 + z * 1 + z * L = L * L
             dsimp only [z, o]; push_cast; ring,
    by change o * L + z * 1 + z * L ^ 2 + z * L ^ 2 + z * 1 + z * L = L * 1
       dsimp only [z, o]; push_cast; ring,
    by change z * L + t * 1 + z * L ^ 2 + o * L ^ 2 + z * 1 + z * L = L * L ^ 2
       dsimp only [z, o, t]; push_cast; linarith,
    by change z * L + z * 1 + o * L ^ 2 + z * L ^ 2 + t * 1 + z * L = L * L ^ 2
       dsimp only [z, o, t]; push_cast; linarith,
    by change z * L + z * 1 + z * L ^ 2 + z * L ^ 2 + z * 1 + o * L = L * 1
       dsimp only [z, o]; push_cast; ring,
    by change z * L + z * 1 + z * L ^ 2 + o * L ^ 2 + z * 1 + z * L = L * L
       dsimp only [z, o]; push_cast; ring]

private lemma adjacencyMatrix_boundaryAutomatonAlpha_pow_mulVec (m : ℕ) :
    (boundaryAutomatonAlpha.adjacencyMatrix ^ m) *ᵥ boundaryPerronVec =
      (twinDragonLambda ^ m) • boundaryPerronVec := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      adjacencyMatrix_boundaryAutomatonAlpha_mulVec, smul_smul, pow_succ, mul_comm]

/-- The Perron root of `boundaryAutomatonAlpha.adjacencyMatrix` equals $\lambda$. -/
theorem perronRoot_boundaryAutomatonAlpha :
    (spectralRadius ℂ (boundaryAutomatonAlpha.adjacencyMatrix.map Complex.ofReal)).toReal =
      twinDragonLambda := by
  rw [Matrix.spectralRadius_eq_perronRoot isIrreducible_adjacencyMatrix_boundaryAutomatonAlpha
    boundaryPerronVec_pos adjacencyMatrix_boundaryAutomatonAlpha_mulVec,
    ENNReal.toReal_ofReal twinDragonLambda_pos.le]

/-- The Perron root of `boundaryAutomatonNegFour.adjacencyMatrix` equals $\lambda^4$. -/
theorem perronRoot_boundaryAutomatonNegFour :
    (spectralRadius ℂ (boundaryAutomatonNegFour.adjacencyMatrix.map Complex.ofReal)).toReal =
      twinDragonLambda ^ 4 := by
  rw [Matrix.spectralRadius_eq_perronRoot isIrreducible_adjacencyMatrix_boundaryAutomatonNegFour
    boundaryPerronVec_pos (adjacencyMatrix_boundaryAutomatonNegFour_eq_pow ▸
      adjacencyMatrix_boundaryAutomatonAlpha_pow_mulVec 4),
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Section 4: Exact Topological Boundary of $\mathcal{K}$ and Prefix Non-Reachability -/

private lemma card_validWords_le (m : ℕ) :
    ((Finset.univ.filter fun w : Fin m → Fin 2 ↦
        ∃ q q' : Fin 6, boundaryAlphaPathBool q (List.ofFn w) q' = true).card : ℝ) ≤
      (∑ q : Fin 6, boundaryPerronVec q) * twinDragonLambda ^ m := by
  let W := Finset.univ.filter fun w : Fin m → Fin 2 ↦
    ∃ q q' : Fin 6, boundaryAlphaPathBool q (List.ofFn w) q' = true
  let Wpq : Fin 6 → Fin 6 → Finset (Fin m → Fin 2) := fun q q' ↦
    Finset.univ.filter fun w : Fin m → Fin 2 ↦ boundaryAlphaPathBool q (List.ofFn w) q' = true
  have hsub : W ⊆ Finset.univ.biUnion fun p : Fin 6 × Fin 6 ↦ Wpq p.1 p.2 := fun w hw ↦
    let ⟨q, q', hpath⟩ := (Finset.mem_filter.mp hw).2
    Finset.mem_biUnion.mpr ⟨(q, q'), Finset.mem_univ _, Finset.mem_filter.mpr ⟨by simp, hpath⟩⟩
  have hcard_le : W.card ≤ ∑ q : Fin 6, ∑ q' : Fin 6, (Wpq q q').card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans_eq (Fintype.sum_prod_type _))
  have hWpq_eq : ∀ q q' : Fin 6,
      ((Wpq q q').card : ℝ) = (boundaryAutomatonAlpha.adjacencyMatrix ^ m) q q' := fun q q' ↦ by
    have hpow := congr_fun (congr_fun (NBA.adjacencyMatrix_blockAutomaton_eq_pow
      isCoDeterministic_boundaryAutomatonAlpha m (Function.injective_id (α := Fin m → Fin 2))) q) q'
    rw [NBA.adjacencyMatrix_apply] at hpow
    have hset : {a : Fin m → Fin 2 |
        q' ∈ (boundaryAutomatonAlpha.blockAutomaton m id).step q a} =
          (Wpq q q' : Set (Fin m → Fin 2)) := by
      ext w; simp [Wpq, NBA.mem_blockAutomaton_step_iff]
    rw [← hpow, hset, Set.ncard_coe_finset]
  have hM_nn : ∀ q q' : Fin 6, 0 ≤ (boundaryAutomatonAlpha.adjacencyMatrix ^ m) q q' := fun q q' ↦
    Matrix.pow_apply_nonneg (fun a b ↦ boundaryAutomatonAlpha.adjacencyMatrix_nonneg a b) m q q'
  calc (W.card : ℝ)
    _ ≤ ∑ q : Fin 6, ∑ q' : Fin 6, ((Wpq q q').card : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ q : Fin 6, ∑ q' : Fin 6, (boundaryAutomatonAlpha.adjacencyMatrix ^ m) q q' :=
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ hWpq_eq q q'
    _ ≤ ∑ q : Fin 6, ∑ q' : Fin 6,
          (boundaryAutomatonAlpha.adjacencyMatrix ^ m) q q' * boundaryPerronVec q' :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun q' _ ↦ by
          simpa using mul_le_mul_of_nonneg_left (one_le_boundaryPerronVec q') (hM_nn q q')
    _ = ∑ q : Fin 6, ((boundaryAutomatonAlpha.adjacencyMatrix ^ m) *ᵥ boundaryPerronVec) q := rfl
    _ = ∑ q : Fin 6, twinDragonLambda ^ m * boundaryPerronVec q := Finset.sum_congr rfl fun q _ ↦
        by simpa using congr_fun (adjacencyMatrix_boundaryAutomatonAlpha_pow_mulVec m) q
    _ = (∑ q : Fin 6, boundaryPerronVec q) * twinDragonLambda ^ m := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The Hausdorff dimension of the union of the six neighbor intersections of the Knuth Twin Dragon
is strictly less than $2$. -/
theorem dimH_iUnion_neighbors_lt_two :
    dimH (⋃ j : Fin 6, twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ))) < 2 := by
  borelize ℂ
  let S : Set ℂ := ⋃ j : Fin 6, twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ))
  let s₀ : ℝ≥0 := 7 / 4
  suffices hne_top : MeasureTheory.Measure.hausdorffMeasure (s₀ : ℝ) S ≠ ⊤ by
    refine (dimH_le_of_hausdorffMeasure_ne_top hne_top).trans_lt ?_
    change ((7 / 4 : ℝ≥0) : ℝ≥0∞) < ((2 : ℝ≥0) : ℝ≥0∞); rw [ENNReal.coe_lt_coe]; norm_num
  let W : ∀ n : ℕ, Finset (Fin (8 * n) → Fin 2) := fun n ↦ Finset.univ.filter
    fun w : Fin (8 * n) → Fin 2 ↦ ∃ q q' : Fin 6, boundaryAlphaPathBool q (List.ofFn w) q' = true
  let t : ∀ n : ℕ, {w // w ∈ W n} → Set ℂ := fun n w ↦ Metric.closedBall
    (∑ k : Fin (8 * n), ((w.1 k : ℕ) : ℂ) / twinDragonBase ^ ((k : ℕ) + 1)) (2 * (16⁻¹ : ℝ) ^ n)
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (4 * (16⁻¹ : ℝ) ^ n)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (16⁻¹ : ℝ) < 1)).const_mul 4
  have hdiam_ball : ∀ (n : ℕ) (w : {w // w ∈ W n}), Metric.ediam (t n w) ≤ r n := fun n w ↦
    Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ by
      rw [Metric.mem_closedBall] at hx hy
      linarith [dist_triangle_right x y
        (∑ k : Fin (8 * n), ((w.1 k : ℕ) : ℂ) / twinDragonBase ^ ((k : ℕ) + 1))]
  have hst : ∀ᶠ n in Filter.atTop, S ⊆ ⋃ w : {w // w ∈ W n}, t n w :=
    Filter.Eventually.of_forall fun n z hz ↦ by
      rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
      rw [twinDragon_inter_add_boundaryOffset j] at hzj; rcases hzj with ⟨d, p, _, hp, rfl⟩
      refine Set.mem_iUnion.mpr ⟨⟨fun k ↦ d k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p 0,
        p (8 * n), (hasFiniteRun_boundaryAutomatonAlpha_iff _ _ _).mp
          (hp.hasFiniteRun_ofFn_zero (8 * n))⟩⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, alphaCoding_split d (8 * n),
        ← Fin.sum_univ_eq_sum_range
          (fun k : ℕ ↦ ((d k : ℕ) : ℂ) / twinDragonBase ^ (k + 1)) (8 * n),
        add_sub_cancel_left, norm_div, norm_pow, norm_twinDragonBase,
        show (Real.sqrt 2) ^ (8 * n) = (16 : ℝ) ^ n by
          rw [pow_mul, show (Real.sqrt 2) ^ 8 = ((Real.sqrt 2) ^ 2) ^ 4 by ring,
            Real.sq_sqrt (by norm_num)]; norm_num, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_right (norm_alphaCoding_le_two _) (by positivity)
  have hmeas_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (s₀ : ℝ) S r hr_tend t
    (Filter.Eventually.of_forall hdiam_ball) hst
  let C₀ : ℝ := ∑ q : Fin 6, boundaryPerronVec q
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun q _ ↦ (boundaryPerronVec_pos q).le
  have hterm_le : ∀ n : ℕ, (∑ w : {w // w ∈ W n}, Metric.ediam (t n w) ^ (s₀ : ℝ)) ≤
      ENNReal.ofReal (C₀ * (4 : ℝ) ^ (7 / 4 : ℝ) * (twinDragonLambda ^ 8 / 128) ^ n) := fun n ↦ by
    have hs₀_val : (s₀ : ℝ) = 7 / 4 := by norm_num [s₀]
    have hrpow_eq : ((4 : ℝ) * (16⁻¹ : ℝ) ^ n) ^ (7 / 4 : ℝ) =
        (4 : ℝ) ^ (7 / 4 : ℝ) * (1 / 128 : ℝ) ^ n := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; congr 1
      rw [show (16⁻¹ : ℝ) ^ n = (2⁻¹ : ℝ) ^ (4 * n) by rw [pow_mul]; norm_num,
        ← Real.rpow_natCast (2⁻¹ : ℝ) (4 * n), ← Real.rpow_mul (by positivity),
        show ((4 * n : ℕ) : ℝ) * (7 / 4 : ℝ) = ((7 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]; norm_num
    have hdiam_pow : ∀ w : {w // w ∈ W n}, Metric.ediam (t n w) ^ (s₀ : ℝ) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (7 / 4 : ℝ) * (1 / 128 : ℝ) ^ n) := fun w ↦ by
      refine (ENNReal.rpow_le_rpow (hdiam_ball n w) (by rw [hs₀_val]; norm_num)).trans_eq ?_
      dsimp only [r]
      rw [hs₀_val, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hrpow_eq]
    calc ∑ w : {w // w ∈ W n}, Metric.ediam (t n w) ^ (s₀ : ℝ)
      _ ≤ ∑ _ : {w // w ∈ W n}, ENNReal.ofReal ((4 : ℝ) ^ (7 / 4 : ℝ) * (1 / 128 : ℝ) ^ n) :=
          Finset.sum_le_sum fun w _ ↦ hdiam_pow w
      _ = ENNReal.ofReal (((W n).card : ℝ) * ((4 : ℝ) ^ (7 / 4 : ℝ) * (1 / 128 : ℝ) ^ n)) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C₀ * twinDragonLambda ^ (8 * n) *
            ((4 : ℝ) ^ (7 / 4 : ℝ) * (1 / 128 : ℝ) ^ n)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (card_validWords_le (8 * n)) (by positivity))
      _ = ENNReal.ofReal (C₀ * (4 : ℝ) ^ (7 / 4 : ℝ) * (twinDragonLambda ^ 8 / 128) ^ n) := by
          congr 1; rw [pow_mul, div_pow, div_pow, one_pow]; ring
  have hratio_lt : twinDragonLambda ^ 8 / 128 < 1 := by
    have hpow8 := pow_lt_pow_left₀ twinDragonLambda_lt_seven_fourths twinDragonLambda_pos.le
      (by omega : 8 ≠ 0)
    linarith [show (7 / 4 : ℝ) ^ 8 < 128 by norm_num]
  have hbound_tend : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (C₀ * (4 : ℝ) ^ (7 / 4 : ℝ) * (twinDragonLambda ^ 8 / 128) ^ n))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).const_mul
      (C₀ * (4 : ℝ) ^ (7 / 4 : ℝ))
  have hsum_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
    (fun _ ↦ zero_le) hterm_le
  simp [le_antisymm (hmeas_le.trans_eq hsum_tend.liminf_eq) zero_le]

private lemma interior_iUnion_neighbors_eq_empty :
    interior (⋃ j : Fin 6, twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ))) = ∅ := by
  by_contra hne
  have hdim := Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr hne)
  rw [Complex.finrank_real_complex] at hdim
  have hlt := dimH_iUnion_neighbors_lt_two; rw [hdim] at hlt; exact lt_irrefl (2 : ℝ≥0∞) hlt

/-- The Knuth Twin Dragon $\mathcal{K}$ has nonempty interior in $\mathbb{C}$. -/
theorem nonempty_interior_twinDragon : (interior twinDragon).Nonempty := by
  have hcnt : Countable {w : ℂ // IsGaussianInt w} :=
    Function.Injective.countable (f := fun w : {w : ℂ // IsGaussianInt w} ↦ (⌊w.1.re⌋, ⌊w.1.im⌋)) <|
      by rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
         rcases isGaussianInt_iff.mp hw₁ with ⟨a₁, b₁, rfl⟩
         rcases isGaussianInt_iff.mp hw₂ with ⟨a₂, b₂, rfl⟩
         simp only [Prod.mk.injEq, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re,
           mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero,
           Int.floor_intCast, Complex.add_im, Complex.mul_im, zero_add] at heq
         rcases heq with ⟨rfl, rfl⟩; rfl
  obtain ⟨γ, hne⟩ := nonempty_interior_of_iUnion_of_closed
    (fun γ : {w : ℂ // IsGaussianInt w} ↦ isClosed_twinDragon_add_singleton γ.1)
    iUnion_twinDragon_add_gaussianInt
  have himg : twinDragon + ({(γ : ℂ)} : Set ℂ) = (Homeomorph.addRight (γ : ℂ)) '' twinDragon := by
    rw [Set.add_singleton]; rfl
  rw [himg, ← (Homeomorph.addRight (γ : ℂ)).image_interior] at hne; exact hne.of_image

/-- The Knuth Twin Dragon $\mathcal{K}$ is the closure of its interior. -/
theorem closure_interior_twinDragon : closure (interior twinDragon) = twinDragon := by
  refine Set.Subset.antisymm
    ((closure_mono interior_subset).trans_eq isClosed_twinDragon.closure_eq) fun z hz ↦ ?_
  rw [← range_alphaCoding] at hz; rcases hz with ⟨d, rfl⟩
  obtain ⟨u₀, hu₀⟩ := nonempty_interior_twinDragon
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : ℕ → Fin 2, alphaCoding e₀ = u₀ := by
    rw [← Set.mem_range, range_alphaCoding]; exact interior_subset hu₀
  let c : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range n, ((d k : ℕ) : ℂ) / twinDragonBase ^ (k + 1)
  let φ : ℕ → ℂ ≃ₜ ℂ := fun n ↦
    (Homeomorph.mulRight₀ _ (inv_ne_zero (pow_ne_zero n twinDragonBase_ne_zero))).trans
      (Homeomorph.addLeft (c n))
  have hφ_apply : ∀ (n : ℕ) (w : ℂ), φ n w = c n + w / twinDragonBase ^ n := fun n w ↦ by
    simp [φ, div_eq_mul_inv]
  have hφ_sub : ∀ n : ℕ, φ n '' twinDragon ⊆ twinDragon := by
    rintro n _ ⟨w, hw, rfl⟩; rw [← range_alphaCoding] at hw ⊢; rcases hw with ⟨e, rfl⟩
    let d' : ℕ → Fin 2 := fun k ↦ if k < n then d k else e (k - n)
    refine ⟨d', ?_⟩; rw [alphaCoding_split d' n, hφ_apply]; congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk; simp [d', hk]
    · congr 2; funext k; simp [d', show ¬ (n + k < n) by omega]
  have hx_mem : ∀ n : ℕ, φ n (alphaCoding e₀) ∈ interior twinDragon := fun n ↦ by
    have hmem_img : φ n (alphaCoding e₀) ∈ φ n '' interior twinDragon := ⟨_, hu₀, rfl⟩
    rw [(φ n).image_interior] at hmem_img; exact interior_mono (hφ_sub n) hmem_img
  obtain ⟨hr_nn, hr_lt⟩ := inv_sqrt_two_bounds
  refine mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul 4))
    (Filter.Eventually.of_forall hx_mem)
  rw [hφ_apply, alphaCoding_split d n, show c n + alphaCoding e₀ / twinDragonBase ^ n -
      ((∑ k ∈ Finset.range n, ((d k : ℕ) : ℂ) / twinDragonBase ^ (k + 1)) +
        alphaCoding (fun k ↦ d (n + k)) / twinDragonBase ^ n) =
      (alphaCoding e₀ - alphaCoding (fun k ↦ d (n + k))) / twinDragonBase ^ n by dsimp [c]; ring,
    norm_div, norm_pow, norm_twinDragonBase, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (by linarith [norm_alphaCoding_le_two e₀, norm_alphaCoding_le_two (fun k ↦ d (n + k)),
      norm_sub_le (alphaCoding e₀) (alphaCoding (fun k ↦ d (n + k)))]) (by positivity)

/-- Nonzero Gaussian translates of $\mathcal{K}$ are disjoint from $\mathrm{int}(\mathcal{K})$. -/
theorem disjoint_interior_twinDragon_translate {γ : ℂ} (hγ : IsGaussianInt γ) (hγ0 : γ ≠ 0) :
    Disjoint (interior twinDragon) (twinDragon + ({γ} : Set ℂ)) :=
  Set.disjoint_left.mpr fun x hx_int hx_tr ↦ by
    obtain ⟨j₀, rfl⟩ := mem_range_boundaryOffset_of_inter_nonempty hγ hγ0
      ⟨x, interior_subset hx_int, hx_tr⟩
    let T := Homeomorph.addRight (boundaryOffset j₀)
    have htr_cl : twinDragon + ({boundaryOffset j₀} : Set ℂ) = closure (T '' interior twinDragon) :=
      by rw [Set.add_singleton, ← T.image_closure, closure_interior_twinDragon]; rfl
    rw [htr_cl, mem_closure_iff] at hx_tr
    obtain ⟨y, hy_int, hy_img⟩ := hx_tr (interior twinDragon) isOpen_interior hx_int
    have hsub : interior twinDragon ∩ T '' interior twinDragon ⊆
        ⋃ j : Fin 6, twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ)) := by
      rintro u ⟨hu1, v, hv, rfl⟩; refine Set.mem_iUnion.mpr ⟨j₀, interior_subset hu1, ?_⟩
      rw [Set.add_singleton, Set.mem_image]; exact ⟨v, interior_subset hv, rfl⟩
    have hy := interior_maximal hsub (isOpen_interior.inter (T.isOpenMap _ isOpen_interior))
      ⟨hy_int, hy_img⟩
    rw [interior_iUnion_neighbors_eq_empty] at hy; exact hy

/-- $\partial \mathcal{K}$ equals the union of the six neighbor-tile intersections. -/
theorem frontier_twinDragon_eq_iUnion_neighbors : frontier twinDragon =
    ⋃ j : Fin 6, twinDragon ∩ (twinDragon + ({boundaryOffset j} : Set ℂ)) := by
  rw [isClosed_twinDragon.frontier_eq]; ext z; constructor
  · rintro ⟨hz, hz_not_int⟩
    let F : Finset ℂ := ((Finset.Icc (-5 : ℤ) 5 ×ˢ Finset.Icc (-5 : ℤ) 5).erase (0, 0)).image
      fun p : ℤ × ℤ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    let U : Set ℂ := ⋃ γ ∈ (F : Set ℂ), twinDragon + ({γ} : Set ℂ)
    have hU_closed : IsClosed U :=
      F.finite_toSet.isClosed_biUnion fun γ _ ↦ isClosed_twinDragon_add_singleton γ
    have hzU : z ∈ U := by
      by_contra hz_not_U
      have hball_sub : Metric.ball z 1 ∩ Uᶜ ⊆ twinDragon := by
        rintro u ⟨hu_ball, hu_not_U⟩; rw [Metric.mem_ball, dist_eq_norm] at hu_ball
        obtain ⟨γ, hγ, huγ⟩ := forall_exists_isGaussianInt_mem_twinDragon_add u
        rw [Set.add_singleton, Set.mem_image] at huγ; rcases huγ with ⟨w, hw, rfl⟩
        rcases isGaussianInt_iff.mp hγ with ⟨a, b, rfl⟩
        have hnorm_γ : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ ((5 : ℤ) : ℝ) := by
          have heq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ =
              ‖(w + ((a : ℂ) + (b : ℂ) * Complex.I) - z) + z - w‖ := by ring_nf
          push_cast; linarith [heq, norm_sub_le (w + ((a : ℂ) + (b : ℂ) * Complex.I) - z + z) w,
            norm_add_le (w + ((a : ℂ) + (b : ℂ) * Complex.I) - z) z,
            norm_le_two_of_mem_twinDragon hz, norm_le_two_of_mem_twinDragon hw]
        obtain ⟨ha_mem, hb_mem⟩ := gauss_coords_mem_Icc hnorm_γ
        by_cases hab : (a, b) = (0, 0)
        · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; simpa using hw
        · exfalso; exact hu_not_U (Set.mem_biUnion (Finset.mem_image.mpr ⟨(a, b),
            Finset.mem_erase.mpr ⟨hab, Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩⟩, rfl⟩)
            (by rw [Set.add_singleton]; exact ⟨w, hw, rfl⟩))
      exact hz_not_int (interior_maximal hball_sub (Metric.isOpen_ball.inter hU_closed.isOpen_compl)
        ⟨Metric.mem_ball_self zero_lt_one, hz_not_U⟩)
    rcases Set.mem_iUnion₂.mp hzU with ⟨γ, hγF, hzγ⟩
    rcases Finset.mem_image.mp hγF with ⟨⟨a, b⟩, hab_mem, rfl⟩
    have hγ_ne0 : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      rw [Complex.ext_iff] at h0
      simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at h0
      exact (Finset.mem_erase.mp hab_mem).1 (Prod.ext (by exact_mod_cast h0.1)
        (by exact_mod_cast h0.2))
    obtain ⟨j, hj⟩ := mem_range_boundaryOffset_of_inter_nonempty
      (isGaussianInt_iff.mpr ⟨a, b, rfl⟩) hγ_ne0 ⟨z, hz, hzγ⟩
    rw [← hj] at hzγ; exact Set.mem_iUnion.mpr ⟨j, hz, hzγ⟩
  · rintro hz_union; rcases Set.mem_iUnion.mp hz_union with ⟨j, hz, hzγ⟩
    exact ⟨hz, Set.disjoint_right.mp (disjoint_interior_twinDragon_translate
      (isGaussianInt_boundaryOffset j) (boundaryOffset_ne_zero j)) hzγ⟩

/-- Exact base-$\alpha$ boundary characterization:
$\partial \mathcal{K} = \pi_\alpha(L(\mathcal{G}'))$. -/
theorem frontier_twinDragon_eq_image_alpha :
    frontier twinDragon = alphaCoding '' boundaryAutomatonAlpha.language := by
  rw [frontier_twinDragon_eq_iUnion_neighbors]; ext z
  simp only [Set.mem_iUnion, twinDragon_inter_add_boundaryOffset, Set.mem_ofPred_eq, Set.mem_image,
    NBA.mem_language_iff_of_accept_eq_univ boundaryAutomatonAlpha_accept,
    boundaryAutomatonAlpha_start, Set.mem_univ, true_and]
  exact ⟨fun ⟨_, d, r, _, hr, hcod⟩ ↦ ⟨d, ⟨r, hr⟩, hcod⟩, fun ⟨d, ⟨r, hr⟩, hcod⟩ ↦
    ⟨r 0, d, r, rfl, hr, hcod⟩⟩

/-- Exact base-$(-4)$ boundary characterization:
$\partial \mathcal{K} = \pi_{-4}(L(\mathcal{G}))$. -/
theorem frontier_twinDragon_eq_image_negFour :
    frontier twinDragon = negFourCoding '' boundaryAutomatonNegFour.language := by
  have hblk := NBA.language_blockAutomaton_of_accept_eq_univ
    (A := boundaryAutomatonAlpha) (enc := blockDigitEquiv) (by omega : 0 < 4)
    boundaryAutomatonAlpha_accept
  rw [frontier_twinDragon_eq_image_alpha, boundaryAutomatonNegFour_def]
  ext z; simp only [Set.mem_image, hblk]; constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨fun k ↦ blockDigitEquiv (fun j : Fin 4 ↦ d (4 * k + j)), ⟨d, hd, fun _ ↦ rfl⟩,
      (alphaCoding_eq_negFourCoding d).symm⟩
  · rintro ⟨b, ⟨d, hd, hb_eq⟩, rfl⟩
    exact ⟨d, hd, (alphaCoding_eq_negFourCoding d).trans (congr_arg negFourCoding
      (funext fun k ↦ (hb_eq k).symm))⟩

/-- State $2$ ($g_3$) in `boundaryAutomatonAlpha` cannot be reached from any state along `[0, 0]`.
-/
theorem not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_g3 (g₀ : Fin 6) :
    ¬ boundaryAutomatonAlpha.HasFiniteRun g₀ 2 [0, 0] := by
  have hdec : ∀ q : Fin 6, boundaryAlphaPathBool q [0, 0] 2 = false := by decide
  rw [hasFiniteRun_boundaryAutomatonAlpha_iff, hdec g₀]; exact Bool.false_ne_true

/-- State $3$ ($g_4$) in `boundaryAutomatonAlpha` cannot be reached from any state along
`[0, 0, 0]`. -/
theorem not_hasFiniteRun_boundaryAutomatonAlpha_zero_zero_zero_g4 (g₀ : Fin 6) :
    ¬ boundaryAutomatonAlpha.HasFiniteRun g₀ 3 [0, 0, 0] := by
  have hdec : ∀ q : Fin 6, boundaryAlphaPathBool q [0, 0, 0] 3 = false := by decide
  rw [hasFiniteRun_boundaryAutomatonAlpha_iff, hdec g₀]; exact Bool.false_ne_true

end Papers.arxiv_2402_18371
