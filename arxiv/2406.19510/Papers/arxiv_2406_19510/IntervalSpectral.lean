module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2406_19510.Defs
public import Papers.arxiv_2406_19510.IntervalBoundary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral Theory of the Uniform-Grid Graph Laplacian on `[-1, 1]`

Formalization of the uniform-grid graph Laplacian spectrum
and eigenfunction approximation rate on `[-1, 1]` from
Section 4.4 of Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), isolated in `namespace Papers.arxiv_2406_19510`. All results hold under
standard Lean axioms.

Interval boundary pairings and continuum eigenfunctions live in
`Papers.arxiv_2406_19510.IntervalBoundary`; Chebyshev eigenmap descriptions live in
`Papers.arxiv_2406_19510.IntervalChebyshev`.

## Main declarations

- **Uniform-grid graph Laplacian spectrum**: `uniformIntervalGraphLapOp`,
  `uniformIntervalGraphLapEigenval`, `uniformIntervalGraphLapEigenvec`,
  `graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun`,
  `uniformIntervalGraphLapEigenbasis`, `hasEigenvalue_uniformIntervalGraphLapOp_iff`,
  `eigenspace_uniformIntervalGraphLapOp_eq_span`, and self-loop contrast theorems.
- **Eigenfunction approximation rate**: `cos_le_one_sub_sq_div_two_add_pow_four_div_24`,
  `abs_neumannEigenval_sub_rescaled_graphEigenval_le`, `neumannEigenfun_graphLaplacian_rate`,
  `cor_efnsofgraphlaplacianonI`, and `erratum_cor_efnsofgraphlaplacianonI_proof_sign`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open MeasureTheory Set

/-! ### 1. Spectrum of the Uniform-Grid Graph Laplacian on `[-1, 1]` -/

section UniformGridSpectrum

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma dist_uniformIntervalGrid {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    dist (uniformIntervalGrid n i) (uniformIntervalGrid n j) =
      (2 / ((n : ℝ) - 1)) * |(i : ℝ) - (j : ℝ)| := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  rw [Real.dist_eq, uniformIntervalGrid_apply, uniformIntervalGrid_apply,
    show (-1 + 2 * (i : ℝ) / ((n : ℝ) - 1)) - (-1 + 2 * (j : ℝ) / ((n : ℝ) - 1)) =
      (2 / ((n : ℝ) - 1)) * ((i : ℝ) - (j : ℝ)) by ring,
    abs_mul, abs_of_pos (div_pos zero_lt_two hden)]

lemma uniformIntervalGrid_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (uniformIntervalGrid n) := by
  intro i j hij
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hd : dist (uniformIntervalGrid n i) (uniformIntervalGrid n j) = 0 := by rw [hij, dist_self]
  rw [dist_uniformIntervalGrid hn] at hd
  have habs := (mul_eq_zero.mp hd).resolve_left (div_pos zero_lt_two hden).ne'
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp (abs_eq_zero.mp habs)))

private lemma mem_uniformGrid_neighbor_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    j ∈ graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n i) ↔ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  rw [mem_graphNeighborFinsetLoopless_iff, dist_uniformIntervalGrid hn,
    (uniformIntervalGrid_injective hn).ne_iff,
    mul_le_iff_le_one_right (div_pos zero_lt_two hden), abs_le]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have hz1 : -1 ≤ (i.val : ℤ) - (j.val : ℤ) := by exact_mod_cast h1
    have hz2 : (i.val : ℤ) - (j.val : ℤ) ≤ 1 := by exact_mod_cast h2
    have hne' : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
    omega
  · intro hor
    refine ⟨fun h ↦ by rw [h] at hor; omega, ?_⟩
    rcases hor with h | h
    · have : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h.symm
      constructor <;> linarith
    · have : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h.symm
      constructor <;> linarith

lemma graphNeighborFinsetLoopless_uniformIntervalGrid_zero {n : ℕ} (hn : 2 ≤ n) :
    graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n ⟨0, by omega⟩) = {⟨1, by omega⟩} := by
  ext j
  rw [mem_uniformGrid_neighbor_iff hn, Finset.mem_singleton, Fin.ext_iff]
  dsimp only; omega

lemma graphNeighborFinsetLoopless_uniformIntervalGrid_last {n : ℕ} (hn : 2 ≤ n) :
    graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n ⟨n - 1, by omega⟩) = {⟨n - 2, by omega⟩} := by
  ext j
  rw [mem_uniformGrid_neighbor_iff hn, Finset.mem_singleton, Fin.ext_iff]
  dsimp only; omega

lemma graphNeighborFinsetLoopless_uniformIntervalGrid_interior {n : ℕ} (hn : 2 ≤ n)
    {j : Fin n} (hj0 : 0 < j.val) (hjn : j.val < n - 1) :
    graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n j) = {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
  ext i
  rw [mem_uniformGrid_neighbor_iff hn, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, Fin.ext_iff]
  dsimp only; omega

lemma graphLaplacianEpsLoopless_uniformIntervalGrid_zero {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) :
    graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n ⟨0, by omega⟩) =
      f (uniformIntervalGrid n ⟨1, by omega⟩) - f (uniformIntervalGrid n ⟨0, by omega⟩) := by
  rw [graphLaplacianEpsLoopless_apply, graphNeighborFinsetLoopless_uniformIntervalGrid_zero hn]
  simp

lemma graphLaplacianEpsLoopless_uniformIntervalGrid_last {n : ℕ} (hn : 2 ≤ n) (f : ℝ → ℝ) :
    graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n ⟨n - 1, by omega⟩) =
      f (uniformIntervalGrid n ⟨n - 2, by omega⟩) -
        f (uniformIntervalGrid n ⟨n - 1, by omega⟩) := by
  rw [graphLaplacianEpsLoopless_apply, graphNeighborFinsetLoopless_uniformIntervalGrid_last hn]
  simp

lemma graphLaplacianEpsLoopless_uniformIntervalGrid_interior {n : ℕ} (hn : 2 ≤ n)
    {j : Fin n} (hj0 : 0 < j.val) (hjn : j.val < n - 1) (f : ℝ → ℝ) :
    graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n j) =
      (1 / 2 : ℝ) * (f (uniformIntervalGrid n ⟨j.val - 1, by omega⟩) +
        f (uniformIntervalGrid n ⟨j.val + 1, by omega⟩) -
        2 * f (uniformIntervalGrid n j)) := by
  have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [graphLaplacianEpsLoopless_apply,
    graphNeighborFinsetLoopless_uniformIntervalGrid_interior hn hj0 hjn,
    Finset.card_pair hne, Finset.sum_pair hne]
  norm_num; ring

private lemma graphNeighborFinset_uniformIntervalGrid_eq_insert {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    graphNeighborFinset (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) (uniformIntervalGrid n j) =
      insert j (graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n j)) := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  ext i
  simp only [mem_graphNeighborFinset_iff, Finset.mem_insert, mem_graphNeighborFinsetLoopless_iff]
  refine ⟨fun hd ↦ by_cases (fun hij : i = j ↦ Or.inl hij)
    (fun hij ↦ Or.inr ⟨(uniformIntervalGrid_injective hn).ne hij, hd⟩), ?_⟩
  rintro (rfl | ⟨_, hd⟩)
  · rw [dist_self]; exact div_nonneg zero_le_two hden.le
  · exact hd

/-- Contrast with self-loop `graphLaplacianEps`: at `j = 0`, including the self-loop halves the
boundary Laplacian. -/
theorem graphLaplacianEps_uniformIntervalGrid_zero_eq_half_loopless {n : ℕ} (hn : 2 ≤ n)
    (f : ℝ → ℝ) :
    graphLaplacianEps (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n ⟨0, by omega⟩) =
      (1 / 2 : ℝ) * graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n ⟨0, by omega⟩) := by
  have hnm : (⟨0, by omega⟩ : Fin n) ∉ graphNeighborFinsetLoopless (uniformIntervalGrid n)
      (2 / ((n : ℝ) - 1)) (uniformIntervalGrid n ⟨0, by omega⟩) := by
    rw [mem_graphNeighborFinsetLoopless_iff]; exact fun h ↦ h.1 rfl
  rw [graphLaplacianEps_apply, graphNeighborFinset_uniformIntervalGrid_eq_insert hn,
    Finset.card_insert_of_notMem hnm, Finset.sum_insert hnm, sub_self, zero_add,
    graphLaplacianEpsLoopless_apply, graphNeighborFinsetLoopless_uniformIntervalGrid_zero hn]
  simp only [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
  norm_num

/-- Contrast with self-loop `graphLaplacianEps`: at interior nodes, including the self-loop scales
the Laplacian by `2 / 3`. -/
theorem graphLaplacianEps_uniformIntervalGrid_interior_eq_two_thirds_loopless {n : ℕ} (hn : 2 ≤ n)
    {j : Fin n} (hj0 : 0 < j.val) (hjn : j.val < n - 1) (f : ℝ → ℝ) :
    graphLaplacianEps (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f (uniformIntervalGrid n j) =
      (2 / 3 : ℝ) * graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n j) := by
  have hnm : j ∉ graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
      (uniformIntervalGrid n j) := by
    rw [mem_graphNeighborFinsetLoopless_iff]; exact fun h ↦ h.1 rfl
  have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [graphLaplacianEps_apply, graphNeighborFinset_uniformIntervalGrid_eq_insert hn,
    Finset.card_insert_of_notMem hnm, Finset.sum_insert hnm, sub_self, zero_add,
    graphLaplacianEpsLoopless_apply,
    graphNeighborFinsetLoopless_uniformIntervalGrid_interior hn hj0 hjn, Finset.card_pair hne]
  norm_num; ring

/-- Proposition: for `n ≥ 2`, `k : ℕ`, and `x_j ∈ S_n`,
`φ_k` is an eigenfunction of `L_{2/(n-1), n}` with eigenvalue `cos(kπ / (n - 1)) - 1`. -/
theorem graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (j : Fin n) :
    graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (neumannEigenfun k) (uniformIntervalGrid n j) =
      (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1) *
        neumannEigenfun k (uniformIntervalGrid n j) := by
  have hden : (n : ℝ) - 1 ≠ 0 := (sub_one_pos_of_two_le hn).ne'
  set θ : ℝ := (k : ℝ) * Real.pi / ((n : ℝ) - 1)
  by_cases hj0 : j.val = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0,
      graphLaplacianEpsLoopless_uniformIntervalGrid_zero hn]
    have hx0 : uniformIntervalGrid n ⟨0, by omega⟩ = -1 := by simp [uniformIntervalGrid_apply]
    have hx1 : uniformIntervalGrid n ⟨1, by omega⟩ = -1 + 2 / ((n : ℝ) - 1) := by
      simp [uniformIntervalGrid_apply]
    rw [hx0, hx1]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [neumannEigenfun_even ⟨m, rfl⟩, neumannEigenfun_even ⟨m, rfl⟩,
        show (((m + m : ℕ) : ℝ) * Real.pi * (-1 + 2 / ((n : ℝ) - 1)) / 2) =
          θ - (m : ℝ) * Real.pi by dsimp only [θ]; push_cast; field_simp [hden]; ring,
        show (((m + m : ℕ) : ℝ) * Real.pi * (-1) / 2) = -((m : ℝ) * Real.pi) by push_cast; ring,
        Real.cos_sub, Real.cos_neg, Real.sin_nat_mul_pi, mul_zero, add_zero]; ring
    · rw [neumannEigenfun_odd ⟨m, rfl⟩, neumannEigenfun_odd ⟨m, rfl⟩,
        show (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (-1 + 2 / ((n : ℝ) - 1)) / 2) =
          θ - ((Real.pi / 2) + (m : ℝ) * Real.pi) by
            dsimp only [θ]; push_cast; field_simp [hden]; ring,
        show (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (-1) / 2) =
          -((Real.pi / 2) + (m : ℝ) * Real.pi) by push_cast; ring,
        Real.sin_sub, Real.sin_neg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two,
        mul_zero, mul_zero, zero_sub]; ring
  · by_cases hjn : j.val = n - 1
    · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjn,
        graphLaplacianEpsLoopless_uniformIntervalGrid_last hn, uniformIntervalGrid_last hn]
      have hxL : uniformIntervalGrid n ⟨n - 2, by omega⟩ = 1 - 2 / ((n : ℝ) - 1) := by
        rw [uniformIntervalGrid_apply, Fin.val_mk, Nat.cast_sub hn, Nat.cast_ofNat]
        field_simp [hden]; ring
      rw [hxL]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [neumannEigenfun_even ⟨m, rfl⟩, neumannEigenfun_even ⟨m, rfl⟩,
          show (((m + m : ℕ) : ℝ) * Real.pi * (1 - 2 / ((n : ℝ) - 1)) / 2) =
            (m : ℝ) * Real.pi - θ by dsimp only [θ]; push_cast; field_simp [hden]; ring,
          show (((m + m : ℕ) : ℝ) * Real.pi * 1 / 2) = (m : ℝ) * Real.pi by push_cast; ring,
          Real.cos_sub, Real.sin_nat_mul_pi, zero_mul, add_zero]; ring
      · rw [neumannEigenfun_odd ⟨m, rfl⟩, neumannEigenfun_odd ⟨m, rfl⟩,
          show (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 - 2 / ((n : ℝ) - 1)) / 2) =
            ((Real.pi / 2) + (m : ℝ) * Real.pi) - θ by
              dsimp only [θ]; push_cast; field_simp [hden]; ring,
          show (((2 * m + 1 : ℕ) : ℝ) * Real.pi * 1 / 2) =
            (Real.pi / 2) + (m : ℝ) * Real.pi by push_cast; ring,
          Real.sin_sub, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two,
          mul_zero, zero_mul, sub_zero]; ring
    · rw [graphLaplacianEpsLoopless_uniformIntervalGrid_interior hn
        (Nat.pos_of_ne_zero hj0) (by omega)]
      have hxL : uniformIntervalGrid n ⟨j.val - 1, by omega⟩ =
          uniformIntervalGrid n j - 2 / ((n : ℝ) - 1) := by
        rw [uniformIntervalGrid_apply, uniformIntervalGrid_apply, Fin.val_mk,
          Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hden]; ring
      have hxR : uniformIntervalGrid n ⟨j.val + 1, by omega⟩ =
          uniformIntervalGrid n j + 2 / ((n : ℝ) - 1) := by
        rw [uniformIntervalGrid_apply, uniformIntervalGrid_apply, Fin.val_mk,
          Nat.cast_add, Nat.cast_one]; field_simp [hden]; ring
      rw [hxL, hxR]
      set α : ℝ := (k : ℝ) * Real.pi * uniformIntervalGrid n j / 2
      have hL : (k : ℝ) * Real.pi * (uniformIntervalGrid n j - 2 / ((n : ℝ) - 1)) / 2 =
          α - θ := by dsimp only [α, θ]; field_simp [hden]
      have hR : (k : ℝ) * Real.pi * (uniformIntervalGrid n j + 2 / ((n : ℝ) - 1)) / 2 =
          α + θ := by dsimp only [α, θ]; field_simp [hden]
      rw [neumannEigenfun_apply, neumannEigenfun_apply, neumannEigenfun_apply]
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte, hL, hR, Real.cos_sub, Real.cos_add]; ring
      · simp only [hk, ↓reduceIte, hL, hR, Real.sin_sub, Real.sin_add]; ring

/-- Contrast: for `n = 4`, `neumannEigenfun 1` is not an eigenfunction of the self-loop graph
Laplacian `graphLaplacianEps`, due to mismatched boundary (`1/2`) vs interior (`2/3`) weights. -/
theorem not_eigenfun_graphLaplacianEps_uniformIntervalGrid :
    ¬ ∃ μ : ℝ, ∀ j : Fin 4,
      graphLaplacianEps (uniformIntervalGrid 4) (2 / (((4 : ℕ) : ℝ) - 1)) (neumannEigenfun 1)
          (uniformIntervalGrid 4 j) =
        μ * neumannEigenfun 1 (uniformIntervalGrid 4 j) := by
  rintro ⟨μ, hμ⟩
  have h0 := hμ ⟨0, by omega⟩
  have h1 := hμ ⟨1, by omega⟩
  rw [graphLaplacianEps_uniformIntervalGrid_zero_eq_half_loopless (n := 4) (by omega),
    graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun (n := 4) (by omega)] at h0
  rw [graphLaplacianEps_uniformIntervalGrid_interior_eq_two_thirds_loopless (n := 4) (by omega)
    (j := ⟨1, by omega⟩) (by decide) (by decide),
    graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun (n := 4) (by omega)] at h1
  have hv0 : neumannEigenfun 1 (uniformIntervalGrid 4 ⟨0, by omega⟩) = -1 := by
    rw [neumannEigenfun_one, uniformIntervalGrid_apply]
    have harg : Real.pi * (-1 + 2 * ((⟨0, by omega⟩ : Fin 4) : ℝ) / (((4 : ℕ) : ℝ) - 1)) / 2 =
        -(Real.pi / 2) := by norm_num; ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_two]
  have hv1 : neumannEigenfun 1 (uniformIntervalGrid 4 ⟨1, by omega⟩) = -(1 / 2 : ℝ) := by
    rw [neumannEigenfun_one, uniformIntervalGrid_apply]
    have harg : Real.pi * (-1 + 2 * ((⟨1, by omega⟩ : Fin 4) : ℝ) / (((4 : ℕ) : ℝ) - 1)) / 2 =
        -(Real.pi / 6) := by norm_num; ring
    rw [harg, Real.sin_neg, Real.sin_pi_div_six]
  have hcos : Real.cos (((1 : ℕ) : ℝ) * Real.pi / (((4 : ℕ) : ℝ) - 1)) = 1 / 2 := by
    have harg : ((1 : ℕ) : ℝ) * Real.pi / (((4 : ℕ) : ℝ) - 1) = Real.pi / 3 := by norm_num
    rw [harg, Real.cos_pi_div_three]
  rw [hv0, hcos] at h0; rw [hv1, hcos] at h1; linarith

/-- Linear endomorphism of `Fin n → ℝ` induced by `graphLaplacianEpsLoopless` on `S_n` with
`ε = 2 / (n - 1)`. -/
def uniformIntervalGraphLapOp (n : ℕ) : Module.End ℝ (Fin n → ℝ) where
  toFun v i :=
    ((graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n i)).card : ℝ)⁻¹ *
      ∑ j ∈ graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (uniformIntervalGrid n i), (v j - v i)
  map_add' u v := by
    ext i; simp only [Pi.add_apply]
    have hs : ∀ s : Finset (Fin n), ∑ j ∈ s, (u j + v j - (u i + v i)) =
        (∑ j ∈ s, (u j - u i)) + ∑ j ∈ s, (v j - v i) := fun s ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs, mul_add]
  map_smul' c v := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hs : ∀ s : Finset (Fin n), ∑ j ∈ s, (c * v j - c * v i) = c * ∑ j ∈ s, (v j - v i) :=
      fun s ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring

lemma uniformIntervalGraphLapOp_def (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    uniformIntervalGraphLapOp n v i =
      ((graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
          (uniformIntervalGrid n i)).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
          (uniformIntervalGrid n i), (v j - v i) := rfl

@[simp, grind =]
lemma uniformIntervalGraphLapOp_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    uniformIntervalGraphLapOp n v i =
      ((graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
          (uniformIntervalGrid n i)).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinsetLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
          (uniformIntervalGrid n i), (v j - v i) := rfl

theorem uniformIntervalGraphLapOp_comp_grid_eq (n : ℕ) (f : ℝ → ℝ) (i : Fin n) :
    uniformIntervalGraphLapOp n (fun j ↦ f (uniformIntervalGrid n j)) i =
      graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1)) f
        (uniformIntervalGrid n i) := by
  rw [uniformIntervalGraphLapOp_apply, graphLaplacianEpsLoopless_apply]

/-- The `k`-th eigenvalue `cos(kπ / (n - 1)) - 1` of the uniform-grid graph Laplacian. -/
def uniformIntervalGraphLapEigenval (n k : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1

lemma uniformIntervalGraphLapEigenval_def (n k : ℕ) :
    uniformIntervalGraphLapEigenval n k = Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1 := rfl

@[simp, grind =]
lemma uniformIntervalGraphLapEigenval_apply (n k : ℕ) :
    uniformIntervalGraphLapEigenval n k = Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1 := rfl

/-- Restriction of `neumannEigenfun k` to the uniform grid `S_n`. -/
def uniformIntervalGraphLapEigenvec (n k : ℕ) : Fin n → ℝ :=
  fun j ↦ neumannEigenfun k (uniformIntervalGrid n j)

lemma uniformIntervalGraphLapEigenvec_def (n k : ℕ) :
    uniformIntervalGraphLapEigenvec n k =
      fun j ↦ neumannEigenfun k (uniformIntervalGrid n j) := rfl

@[simp, grind =]
lemma uniformIntervalGraphLapEigenvec_apply (n k : ℕ) (j : Fin n) :
    uniformIntervalGraphLapEigenvec n k j = neumannEigenfun k (uniformIntervalGrid n j) := rfl

theorem hasEigenvector_uniformIntervalGraphLapOp {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (uniformIntervalGraphLapOp n).HasEigenvector
      (uniformIntervalGraphLapEigenval n k) (uniformIntervalGraphLapEigenvec n k) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨funext fun j ↦ ?_, fun h0 ↦ ?_⟩
  · rw [uniformIntervalGraphLapEigenvec_def, uniformIntervalGraphLapOp_comp_grid_eq,
      graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun hn]; rfl
  · have hv := congrFun h0 ⟨0, by omega⟩
    rw [uniformIntervalGraphLapEigenvec_apply, Pi.zero_apply,
      show uniformIntervalGrid n ⟨0, by omega⟩ = -1 by simp [uniformIntervalGrid_apply]] at hv
    have habs := abs_neumannEigenfun_neg_one k
    rw [hv, abs_zero] at habs; norm_num at habs

/-- The `n` eigenvalues `cos(kπ / (n - 1)) - 1` (`0 ≤ k ≤ n - 1`) are strictly decreasing. -/
theorem strictAnti_uniformIntervalGraphLapEigenval {n : ℕ} (hn : 2 ≤ n) :
    StrictAnti (fun k : Fin n ↦ uniformIntervalGraphLapEigenval n k.val) := by
  intro j k hjk
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hmem : ∀ i : Fin n,
      (i : ℝ) * Real.pi / ((n : ℝ) - 1) ∈ Set.Icc (0 : ℝ) Real.pi := fun i ↦ by
    have hi : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have h' : (i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt i.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h'
    exact ⟨by positivity, (div_le_iff₀ hden).mpr (by nlinarith [Real.pi_pos])⟩
  have hlt : (j : ℝ) * Real.pi / ((n : ℝ) - 1) < (k : ℝ) * Real.pi / ((n : ℝ) - 1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hjk) Real.pi_pos) hden
  have hcos := Real.strictAntiOn_cos (hmem j) (hmem k) hlt
  simp only [uniformIntervalGraphLapEigenval_apply]; linarith

theorem linearIndependent_uniformIntervalGraphLapEigenvec {n : ℕ} (hn : 2 ≤ n) :
    LinearIndependent ℝ (fun k : Fin n ↦ uniformIntervalGraphLapEigenvec n k.val) :=
  (uniformIntervalGraphLapOp n).eigenvectors_linearIndependent'
    (fun k : Fin n ↦ uniformIntervalGraphLapEigenval n k.val)
    (strictAnti_uniformIntervalGraphLapEigenval hn).injective
    (fun k : Fin n ↦ uniformIntervalGraphLapEigenvec n k.val)
    (fun k ↦ hasEigenvector_uniformIntervalGraphLapOp hn k.val)

/-- Spectral eigenbasis of `Fin n → ℝ` formed by the `n` Neumann eigenfunction restrictions. -/
def uniformIntervalGraphLapEigenbasis {n : ℕ} (hn : 2 ≤ n) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun k : Fin n ↦ uniformIntervalGraphLapEigenvec n k.val)
    (linearIndependent_uniformIntervalGraphLapEigenvec hn)
    (by simp)

lemma uniformIntervalGraphLapEigenbasis_apply {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    uniformIntervalGraphLapEigenbasis hn k = uniformIntervalGraphLapEigenvec n k.val := by
  simp [uniformIntervalGraphLapEigenbasis]

private lemma uniformIntervalGraphLapOp_repr_eq {n : ℕ} (hn : 2 ≤ n) {μ : ℝ} {v : Fin n → ℝ}
    (hv : v ∈ (uniformIntervalGraphLapOp n).eigenspace μ) (i : Fin n) :
    (uniformIntervalGraphLapEigenval n i.val - μ) *
      (uniformIntervalGraphLapEigenbasis hn).repr v i = 0 := by
  let B := uniformIntervalGraphLapEigenbasis hn
  have hTv : uniformIntervalGraphLapOp n v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  have h1 : uniformIntervalGraphLapOp n v =
      ∑ k : Fin n, (uniformIntervalGraphLapEigenval n k.val * B.repr v k) • B k := by
    conv_lhs => rw [← B.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, uniformIntervalGraphLapEigenbasis_apply,
      (hasEigenvector_uniformIntervalGraphLapOp hn k.val).apply_eq_smul, smul_smul, mul_comm]
  have h2 : μ • v = ∑ k : Fin n, (μ * B.repr v k) • B k := by
    conv_lhs => rw [← B.sum_repr v]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  have hzero : ∑ k : Fin n,
      ((uniformIntervalGraphLapEigenval n k.val - μ) * B.repr v k) • B k = 0 := by
    have hsub : ∑ k : Fin n, ((uniformIntervalGraphLapEigenval n k.val - μ) * B.repr v k) • B k =
        (∑ k : Fin n, (uniformIntervalGraphLapEigenval n k.val * B.repr v k) • B k) -
          ∑ k : Fin n, (μ * B.repr v k) • B k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_mul, sub_smul]
    rw [hsub, ← h1, ← h2, hTv, sub_self]
  exact Fintype.linearIndependent_iff.mp B.linearIndependent _ hzero i

/-- Complete eigenvalue classification: eigenvalues of
`uniformIntervalGraphLapOp n` are precisely `cos(kπ / (n - 1)) - 1` for `0 ≤ k ≤ n - 1`. -/
theorem hasEigenvalue_uniformIntervalGraphLapOp_iff {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    (uniformIntervalGraphLapOp n).HasEigenvalue μ ↔
      ∃ k : Fin n, μ = uniformIntervalGraphLapEigenval n k.val := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff] at hv
    let B := uniformIntervalGraphLapEigenbasis hn
    have hex : ∃ k : Fin n, B.repr v k ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv.2; rw [← B.sum_repr v]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, (sub_eq_zero.mp ((mul_eq_zero.mp
      (uniformIntervalGraphLapOp_repr_eq hn hv.1 k)).resolve_right hk)).symm⟩
  · rintro ⟨k, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_uniformIntervalGraphLapOp hn k.val)

/-- Complete eigenspace classification: each eigenvalue
`cos(kπ / (n - 1)) - 1` (`0 ≤ k ≤ n - 1`) is simple, spanned by `neumannEigenfun k` on `S_n`. -/
theorem eigenspace_uniformIntervalGraphLapOp_eq_span {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    (uniformIntervalGraphLapOp n).eigenspace (uniformIntervalGraphLapEigenval n k.val) =
      Submodule.span ℝ {uniformIntervalGraphLapEigenvec n k.val} := by
  let B := uniformIntervalGraphLapEigenbasis hn
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · have hrepr : ∀ i : Fin n, i ≠ k → B.repr v i = 0 := fun i hik ↦
      (mul_eq_zero.mp (uniformIntervalGraphLapOp_repr_eq hn hv i)).resolve_left
        (sub_ne_zero.mpr ((strictAnti_uniformIntervalGraphLapEigenval hn).injective.ne hik))
    have hvEq : v = B.repr v k • uniformIntervalGraphLapEigenvec n k.val := by
      conv_lhs => rw [← B.sum_repr v]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hrepr i hik])
        (fun h ↦ (h (Finset.mem_univ k)).elim), uniformIntervalGraphLapEigenbasis_apply]
    rw [hvEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (Module.End.hasEigenvector_iff.mp
      (hasEigenvector_uniformIntervalGraphLapOp hn k.val)).1

end UniformGridSpectrum

/-! ### 4. Eigenfunction Approximation Rate on the Uniform Grid -/

section EigenfunctionApproximationRate

/-- Quartic upper Taylor bound `cos θ ≤ 1 - θ^2 / 2 + θ^4 / 24` valid for all `θ : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_24 (θ : ℝ) :
    Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 θ with h | h
    · exact hnn θ h
    · simpa [Real.cos_neg, neg_sq, show (-θ) ^ 4 = θ ^ 4 by ring] using
        hnn (-θ) (neg_nonneg.mpr h)
  intro t ht
  let g : ℝ → ℝ := fun x ↦ x ^ 4 / 24 - (Real.cos x - (1 - x ^ 2 / 2))
  have hg_d : ∀ x : ℝ, HasDerivAt g (x ^ 3 / 6 + Real.sin x - x) x := fun x ↦ by
    have h := ((hasDerivAt_pow 4 x).div_const 24).sub
      ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub
        ((hasDerivAt_pow 2 x).div_const 2)))
    convert h using 1; norm_num; ring
  have hg_m : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x ↦ (hg_d x).continuousAt).continuousOn
      (fun x _ ↦ (hg_d x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hx
        rw [(hg_d x).deriv]; linarith [Real.sin_ge_sub_cube hx.le]
  have hge : g 0 ≤ g t := hg_m (le_refl (0 : ℝ)) ht ht
  simp only [g, zero_pow (by norm_num : 4 ≠ 0), zero_div, Real.cos_zero,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero, sub_self] at hge
  linarith

/-- Quantitative eigenvalue comparison between `(1/2) d²/dx²` and `(1/4)(n - 1)² L_{2/(n-1), n}`
with explicit universal constant `π^4 / 96`. -/
theorem abs_neumannEigenval_sub_rescaled_graphEigenval_le {n k k₀ : ℕ}
    (hn : 2 ≤ n) (hk : k ≤ k₀) :
    |-(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 -
        (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
          (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1)| ≤
      (Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  set θ : ℝ := (k : ℝ) * Real.pi / ((n : ℝ) - 1)
  have hlow : 0 ≤ Real.cos θ - (1 - θ ^ 2 / 2) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hhigh : Real.cos θ - (1 - θ ^ 2 / 2) ≤ θ ^ 4 / 24 := by
    linarith [cos_le_one_sub_sq_div_two_add_pow_four_div_24 θ]
  have hid : -(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 -
      (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 * (Real.cos θ - 1) =
      -((1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 * (Real.cos θ - (1 - θ ^ 2 / 2))) := by
    dsimp only [θ]; field_simp [hden.ne']; ring
  rw [hid, abs_neg, abs_of_nonneg (by positivity)]
  have hk_le : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk
  calc (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 * (Real.cos θ - (1 - θ ^ 2 / 2))
      ≤ (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 * (θ ^ 4 / 24) := by gcongr
    _ = (Real.pi ^ 4 / 96) * (k : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
        dsimp only [θ]; rw [zpow_neg, zpow_two, div_pow]; field_simp [hden.ne']; ring
    _ ≤ (Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
        have : 0 ≤ ((n : ℝ) - 1) ^ (-2 : ℤ) := by positivity
        have : 0 ≤ Real.pi ^ 4 / 96 := by positivity
        gcongr

/-- Explicit-constant pointwise version of Corollary for
`neumannEigenfun k`. -/
theorem neumannEigenfun_graphLaplacian_rate {n k k₀ : ℕ} (hn : 2 ≤ n) (hk : k ≤ k₀) (j : Fin n) :
    |(1 / 2 : ℝ) * deriv (deriv (neumannEigenfun k)) (uniformIntervalGrid n j) -
        (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
          graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
            (neumannEigenfun k) (uniformIntervalGrid n j)| ≤
      (Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
  rw [half_deriv_deriv_neumannEigenfun,
    graphLaplacianEpsLoopless_uniformIntervalGrid_neumannEigenfun hn]
  have hf : -(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 *
        neumannEigenfun k (uniformIntervalGrid n j) -
      (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
        ((Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1) *
          neumannEigenfun k (uniformIntervalGrid n j)) =
      (-(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 -
        (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
          (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1)) *
        neumannEigenfun k (uniformIntervalGrid n j) := by ring
  rw [hf, abs_mul]
  calc _ ≤ |-(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 -
          (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
            (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1)| * 1 := by
        gcongr; exact abs_neumannEigenfun_le_one k _
    _ ≤ (Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
        rw [mul_one]; exact abs_neumannEigenval_sub_rescaled_graphEigenval_le hn hk

/-- Corollary: for any Neumann eigenfunction
`f = c • φ_k` with `k ≤ k₀` (in particular any of the first `k₀` non-zero eigenvalues), there is
`C > 0` (independent of `n`, `k`, `k₀`, `j`) with
`|(1/2) f''(x_j) - (1/4)(n - 1)^2 L_{2/(n-1), n} f(x_j)| ≤ C k₀^4 (n - 1)^{-2}`. -/
theorem cor_efnsofgraphlaplacianonI (c : ℝ) :
    ∃ C > 0, ∀ {n k k₀ : ℕ}, 2 ≤ n → k ≤ k₀ → ∀ j : Fin n,
      let f : ℝ → ℝ := fun x ↦ c * neumannEigenfun k x
      |(1 / 2 : ℝ) * deriv (deriv f) (uniformIntervalGrid n j) -
          (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
            graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
              f (uniformIntervalGrid n j)| ≤
        C * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by
  refine ⟨(|c| + 1) * (Real.pi ^ 4 / 96), by positivity, fun {n k k₀} hn hk j ↦ ?_⟩
  dsimp only
  have hd1 : deriv (fun x ↦ c * neumannEigenfun k x) = fun x ↦ c * deriv (neumannEigenfun k) x :=
    funext fun x ↦ (((hasDerivAt_neumannEigenfun k x).const_mul c).deriv).trans
      (by rw [(hasDerivAt_neumannEigenfun k x).deriv])
  have hd2 : deriv (deriv (fun x ↦ c * neumannEigenfun k x)) (uniformIntervalGrid n j) =
      c * deriv (deriv (neumannEigenfun k)) (uniformIntervalGrid n j) := by
    rw [hd1]
    exact (((hasDerivAt_deriv_neumannEigenfun k _).const_mul c).deriv).trans
      (by rw [(hasDerivAt_deriv_neumannEigenfun k _).deriv])
  have hL : graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
      (fun x ↦ c * neumannEigenfun k x) (uniformIntervalGrid n j) =
      c * graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
        (neumannEigenfun k) (uniformIntervalGrid n j) := by
    rw [graphLaplacianEpsLoopless_apply, graphLaplacianEpsLoopless_apply]
    have hs : ∀ s : Finset (Fin n), ∑ i ∈ s, (c * neumannEigenfun k (uniformIntervalGrid n i) -
        c * neumannEigenfun k (uniformIntervalGrid n j)) =
        c * ∑ i ∈ s, (neumannEigenfun k (uniformIntervalGrid n i) -
          neumannEigenfun k (uniformIntervalGrid n j)) := fun s ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  rw [hd2, hL]
  have hp : (1 / 2 : ℝ) * (c * deriv (deriv (neumannEigenfun k)) (uniformIntervalGrid n j)) -
      (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
        (c * graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
          (neumannEigenfun k) (uniformIntervalGrid n j)) =
      c * ((1 / 2 : ℝ) * deriv (deriv (neumannEigenfun k)) (uniformIntervalGrid n j) -
        (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
          graphLaplacianEpsLoopless (uniformIntervalGrid n) (2 / ((n : ℝ) - 1))
            (neumannEigenfun k) (uniformIntervalGrid n j)) := by ring
  rw [hp, abs_mul]
  have hrate := neumannEigenfun_graphLaplacian_rate hn hk j
  have hden : (0 : ℝ) < (n : ℝ) - 1 := sub_one_pos_of_two_le hn
  have hnn : 0 ≤ (Real.pi ^ 4 / 96) * ((k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ)) := by positivity
  calc |c| * _ ≤ |c| * ((Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ)) := by gcongr
    _ ≤ (|c| + 1) * (Real.pi ^ 4 / 96) * (k₀ : ℝ) ^ 4 * ((n : ℝ) - 1) ^ (-2 : ℤ) := by nlinarith

/-- Erratum witness for the proof display of Corollary `\label{cor:efnsofgraphlaplacianonI}`:
using `+(1/2)(kπ/2)^2` instead of `-(1/2)(kπ/2)^2` yields a strictly positive lower bound
independent of `n`, so it cannot decay as `O((n - 1)^{-2})`. -/
theorem erratum_cor_efnsofgraphlaplacianonI_proof_sign {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    0 < (1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 ∧
      (1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 ≤
        |(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 -
          (1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
            (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1)| := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcos : Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) ≤ 1 := Real.cos_le_one _
  have hnn : 0 ≤ -(1 / 4 : ℝ) * ((n : ℝ) - 1) ^ 2 *
      (Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) - 1) := by
    have : 0 ≤ 1 - Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) - 1)) := by linarith
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  exact ⟨by positivity, (show (1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 ≤ _ by linarith).trans
    (le_abs_self _)⟩

end EigenfunctionApproximationRate

end Papers.arxiv_2406_19510

end
