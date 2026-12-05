module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20591.PatchWaveletBasis

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Haar-Like Wavelet Eigenbasis and Corollary 3.8 Spectral Decomposition

This module formalizes Corollary 3.8 of Patrick Erik Bradley, *Local ultrametric approximation of
graph distance based Laplacian diffusion* (`arXiv:2412.20591v1`), under standard Lean axioms:

- The measure-weighted Parisi Laplacian `weightedParisiOp` on a finite ultrametric space
  `(V, δ, μ)` and exact finite Haar-like wavelet eigenvalue identities
  (`haarLikeWavelet_eigenvalue_eq`, `haarLikeWavelet_eigenvalue_eq_of_equity`).
- The finite ultrametric disc hierarchy (`IsUltraDisc`, `ultraClosedBall`, `finiteUltraDiscs`,
  `ultraDiscDiam`, `ultraDiscChildren`) and Gavish–Nadler–Coifman Haar-like wavelet basis
  (`haarLikeConstFun`, `haarLikeWaveletFun`, `haarLikeBasisFun`), satisfying the rooted disc-tree
  dimension formula `∑ D, (|Child(D)| - 1) = |V| - 1`, weighted orthonormality, Parseval expansion
  on `V → ℝ` and `V → ℂ`, and exact eigenfunction equations for `weightedParisiOp δ μ α`.
- The subdominant locally ultrametric operator `subdominantExtensionOp` (`L_ε` on `L^2(Z, ν)`),
  the complete `HilbertBasis` of eigenfunctions of `L_ε` in `MeasureTheory.Lp ℂ 2 ν`
  (`corollary38_subdominant_spectrum_hilbertBasis`), and a concrete 2-cluster `ℤ_[2]`
  non-vacuity witness (`corollary38_nonvacuity`).

## Main declarations

- `Papers.arxiv_2412_20591.weightedParisiOp`,
  `Papers.arxiv_2412_20591.haarLikeWavelet_eigenvalue_eq`,
  `Papers.arxiv_2412_20591.haarLikeWavelet_eigenvalue_eq_of_equity`:
  measure-weighted Parisi Laplacian and exact Haar-like wavelet eigenvalue formulas.
- `Papers.arxiv_2412_20591.IsUltraDisc`, `Papers.arxiv_2412_20591.ultraClosedBall`,
  `Papers.arxiv_2412_20591.finiteUltraDiscs`, `Papers.arxiv_2412_20591.ultraDiscDiam`,
  `Papers.arxiv_2412_20591.ultraDiscChildren`,
  `Papers.arxiv_2412_20591.sum_ultraDiscChildren_sub_one_eq_card_sub_one`:
  finite ultrametric disc tree and rooted-tree wavelet dimension identity.
- `Papers.arxiv_2412_20591.HaarLikeIndex`, `Papers.arxiv_2412_20591.haarLikeConstFun`,
  `Papers.arxiv_2412_20591.haarLikeWaveletFun`, `Papers.arxiv_2412_20591.haarLikeBasisFun`,
  `Papers.arxiv_2412_20591.haarLikeEigenvalue`,
  `Papers.arxiv_2412_20591.haarLikeBasis_orthonormal`,
  `Papers.arxiv_2412_20591.haarLikeBasis_expand`,
  `Papers.arxiv_2412_20591.weightedParisiOp_haarLikeConst`,
  `Papers.arxiv_2412_20591.weightedParisiOp_haarLikeWavelet`,
  `Papers.arxiv_2412_20591.weightedParisiOp_haarLikeWavelet_of_equity`:
  Gavish–Nadler–Coifman Haar-like orthonormal eigenbasis on finite ultrametric spaces.
- `Papers.arxiv_2412_20591.subdominantExtensionOp`,
  `Papers.arxiv_2412_20591.corollary38_subdominant_spectrum_hilbertBasis`,
  `Papers.arxiv_2412_20591.corollary38_nonvacuity`:
  full Corollary 3.8 `HilbertBasis` of `MeasureTheory.Lp ℂ 2 ν` for `L_ε` and non-vacuity witness.

## Source correspondence

Corresponds to `locUltraGraphs.tex`, Subsection 3.2, Corollary 3.8
(lines 1024–1079).
-/

public section

namespace Papers.arxiv_2412_20591

open scoped InnerProductSpace PaperLib.MeasureTheory.IsEquityMeasure PaperLib.PadicInt
open MeasureTheory PaperLib PaperLib.MeasureTheory

/-! ### Measure-weighted Parisi Laplacian and exact Haar-like eigenvalue identity -/

section WeightedParisiOp

/-- Measure-weighted Parisi Laplacian operator on a finite space `V`:
`(weightedParisiOp δ μ α f) v = ∑ u, δ(v, u)^{-α} μ(u) (f(v) - f(u))`. -/
@[expose] noncomputable def weightedParisiOp {V : Type*} [Fintype V]
    (δ : V → V → ℝ) (μ : V → ℝ) (α : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  ∑ u : V, distPowerKernel δ α v u * μ u * (f v - f u)

lemma weightedParisiOp_def {V : Type*} [Fintype V]
    (δ : V → V → ℝ) (μ : V → ℝ) (α : ℝ) (f : V → ℝ) (v : V) :
    weightedParisiOp δ μ α f v = ∑ u : V, distPowerKernel δ α v u * μ u * (f v - f u) := by rfl

/-- **Corollary 3.8 (exact finite Haar-like wavelet eigenvalue)**: if `ψ : V → ℝ` is supported on
a finite ultrametric disc `B = I.biUnion child` partitioned into pairwise disjoint sub-discs
`child S` on which `ψ` takes constant values `c S` with `∑ w ∈ B, μ w * ψ w = 0`, inter-child
distance `δ(x, y) = ρ`, and outer distance `δ(x, w) = δB w` for `x ∈ B, w ∉ B`, then `ψ` is an
eigenfunction of `weightedParisiOp δ μ α` with exact eigenvalue
`(∑ w ∈ Finset.univ \ B, (δB w) ^ (-α) * μ w) + (∑ w ∈ B, μ w) * ρ ^ (-α)`. -/
theorem haarLikeWavelet_eigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V]
    (δ : V → V → ℝ) (μ : V → ℝ) (α : ℝ)
    {child : Finset V → Finset V} {I : Finset (Finset V)}
    (hdisj : (I : Set (Finset V)).PairwiseDisjoint child)
    {B : Finset V} (hB_eq : B = I.biUnion child)
    {c : Finset V → ℝ} {ψ : V → ℝ}
    (hψ_in : ∀ S ∈ I, ∀ v ∈ child S, ψ v = c S) (hψ_out : ∀ v ∉ B, ψ v = 0)
    (hmean : ∑ w ∈ B, μ w * ψ w = 0) {ρ : ℝ}
    (hin_dist : ∀ S₁ ∈ I, ∀ S₂ ∈ I, S₁ ≠ S₂ → ∀ x ∈ child S₁, ∀ y ∈ child S₂, δ x y = ρ)
    {δB : V → ℝ}
    (hout_dist : ∀ w ∈ Finset.univ \ B, ∀ x ∈ B, δ x w = δB w)
    (hout_symm : ∀ w ∈ Finset.univ \ B, ∀ x ∈ B, δ w x = δB w) :
    let αB : ℝ := (∑ w ∈ Finset.univ \ B, (δB w) ^ (-α) * μ w) + (∑ w ∈ B, μ w) * ρ ^ (-α)
    ∀ v : V, weightedParisiOp δ μ α ψ v = αB * ψ v := by
  intro αB v
  rw [weightedParisiOp_def, ← Finset.sum_sdiff (Finset.subset_univ B)]
  by_cases hv : v ∈ B
  · obtain ⟨S₀, hS₀_mem, hv_S₀⟩ := Finset.mem_biUnion.mp (hB_eq ▸ hv)
    have hψv : ψ v = c S₀ := hψ_in S₀ hS₀_mem v hv_S₀
    have hout_sum : ∑ w ∈ Finset.univ \ B, distPowerKernel δ α v w * μ w * (ψ v - ψ w) =
        (∑ w ∈ Finset.univ \ B, (δB w) ^ (-α) * μ w) * ψ v := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw_not : w ∉ B := (Finset.mem_sdiff.mp hw).2
      have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hv)
      rw [distPowerKernel_of_ne δ α hvw, hout_dist w hw v hv, hψ_out w hw_not, sub_zero]
    have hin_sum : ∑ w ∈ B, distPowerKernel δ α v w * μ w * (ψ v - ψ w) =
        (∑ w ∈ B, μ w) * ρ ^ (-α) * ψ v := by
      have hB_sum : ∀ f : V → ℝ, ∑ w ∈ B, f w = ∑ S ∈ I, ∑ w ∈ child S, f w := fun f ↦ by
        rw [hB_eq, Finset.sum_biUnion hdisj]
      rw [hB_sum]
      have hchild : ∀ S ∈ I,
          ∑ w ∈ child S, distPowerKernel δ α v w * μ w * (ψ v - ψ w) =
            ρ ^ (-α) * ∑ w ∈ child S, μ w * (ψ v - ψ w) := fun S hS ↦ by
        by_cases hSS₀ : S = S₀
        · subst hSS₀
          rw [Finset.sum_eq_zero fun w hw ↦ by rw [hψv, hψ_in S hS w hw, sub_self, mul_zero],
            Finset.sum_eq_zero fun w hw ↦ by rw [hψv, hψ_in S hS w hw, sub_self, mul_zero],
            mul_zero]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hvw : v ≠ w := fun h ↦
            Finset.disjoint_left.mp (hdisj hS₀_mem hS (Ne.symm hSS₀)) hv_S₀ (h ▸ hw)
          rw [distPowerKernel_of_ne δ α hvw, hin_dist S₀ hS₀_mem S hS (Ne.symm hSS₀) v hv_S₀ w hw]
          ring
      rw [Finset.sum_congr rfl hchild, ← Finset.mul_sum, ← hB_sum]
      have hexpand : ∑ w ∈ B, μ w * (ψ v - ψ w) = (∑ w ∈ B, μ w) * ψ v := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, sub_zero]
      rw [hexpand]; ring
    rw [hout_sum, hin_sum]; dsimp [αB]; ring
  · have hψv : ψ v = 0 := hψ_out v hv
    have hv_sdiff : v ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hout_sum : ∑ w ∈ Finset.univ \ B, distPowerKernel δ α v w * μ w * (ψ v - ψ w) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        rw [hψv, hψ_out w (Finset.mem_sdiff.mp hw).2, sub_self, mul_zero]
    have hin_sum : ∑ w ∈ B, distPowerKernel δ α v w * μ w * (ψ v - ψ w) = 0 := by
      have hterm : ∀ w ∈ B,
          distPowerKernel δ α v w * μ w * (ψ v - ψ w) = -((δB v) ^ (-α)) * (μ w * ψ w) :=
        fun w hw ↦ by
          have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
          rw [distPowerKernel_of_ne δ α hvw, hout_symm v hv_sdiff w hw, hψv, zero_sub]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hmean, mul_zero]
    rw [hout_sum, hin_sum, hψv, mul_zero, add_zero]

/-- Under the equity-measure condition `∑ w ∈ B, μ w = ρ` (`0 < ρ`), the inner eigenvalue term
`(∑ w ∈ B, μ w) * ρ ^ (-α)` in Corollary 3.8 simplifies to `(∑ w ∈ B, μ w) ^ (1 - α)`. -/
theorem haarLikeWavelet_eigenvalue_eq_of_equity {V : Type*} [Fintype V] [DecidableEq V]
    (δB : V → ℝ) (μ : V → ℝ) (α : ℝ)
    {B : Finset V} {ρ : ℝ} (hρ : 0 < ρ) (hequity : ∑ w ∈ B, μ w = ρ) :
    (∑ w ∈ Finset.univ \ B, (δB w) ^ (-α) * μ w) + (∑ w ∈ B, μ w) * ρ ^ (-α) =
      (∑ w ∈ Finset.univ \ B, (δB w) ^ (-α) * μ w) + (∑ w ∈ B, μ w) ^ (1 - α) := by
  rw [hequity]; congr 1
  rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]

end WeightedParisiOp

/-! ### Finite ultrametric disc hierarchy and tree-counting identity -/

section FiniteUltraDiscs

variable {V : Type*}

/-- A nonempty finite subset `B` of `(V, δ)` is an *ultrametric disc* if every intra-disc distance
is strictly smaller than every distance from `B` to its complement. -/
def IsUltraDisc (δ : V → V → ℝ) (B : Finset V) : Prop :=
  B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∉ B, δ x y < δ x z

/-- Explicit equational unfolding of `IsUltraDisc`. -/
theorem isUltraDisc_def (δ : V → V → ℝ) (B : Finset V) :
    IsUltraDisc δ B = (B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∉ B, δ x y < δ x z) := by rfl

/-- Characterization of `IsUltraDisc`. -/
@[simp, grind =]
theorem isUltraDisc_iff (δ : V → V → ℝ) (B : Finset V) :
    IsUltraDisc δ B ↔ B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∉ B, δ x y < δ x z := by rfl

/-- Closed ultrametric ball `{y : V | δ x y ≤ r}` in a finite space. -/
noncomputable def ultraClosedBall [Fintype V] (δ : V → V → ℝ) (x : V) (r : ℝ) : Finset V := by
  classical exact Finset.univ.filter fun y ↦ δ x y ≤ r

/-- Membership characterization for `ultraClosedBall`. -/
@[simp]
theorem mem_ultraClosedBall [Fintype V] (δ : V → V → ℝ) (x : V) (r : ℝ) (y : V) :
    y ∈ ultraClosedBall δ x r ↔ δ x y ≤ r := by
  classical simp [ultraClosedBall]

/-- On a finite ultrametric space, `IsUltraDisc δ B` holds if and only if `B` is a nonempty
closed ball `ultraClosedBall δ x r` with `r ≥ 0`. -/
theorem isUltraDisc_iff_exists_ultraClosedBall [Fintype V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) (B : Finset V) :
    IsUltraDisc δ B ↔ ∃ x ∈ B, ∃ r ≥ 0, B = ultraClosedBall δ x r := by
  refine ⟨fun ⟨⟨x₀, hx₀⟩, hlt⟩ ↦ ⟨x₀, hx₀, B.sup' ⟨x₀, hx₀⟩ (fun y ↦ δ x₀ y),
      le_trans (hδ.isFiniteMetricOn.nonneg x₀ x₀) (Finset.le_sup' (fun y ↦ δ x₀ y) hx₀), ?_⟩, ?_⟩
  · ext y; simp only [mem_ultraClosedBall]
    refine ⟨fun hy ↦ Finset.le_sup' (fun z ↦ δ x₀ z) hy, fun hle ↦ by_contra fun hy ↦ ?_⟩
    have hsup : B.sup' ⟨x₀, hx₀⟩ (fun z ↦ δ x₀ z) < δ x₀ y :=
      (Finset.sup'_lt_iff ⟨x₀, hx₀⟩).mpr fun z hz ↦ hlt x₀ hx₀ z hz y hy
    linarith
  · rintro ⟨x₀, hx₀, r, -, rfl⟩
    refine ⟨⟨x₀, hx₀⟩, fun x hx y hy z hz ↦ ?_⟩
    rw [mem_ultraClosedBall] at hx hy hz; push Not at hz
    have hxy : δ x y ≤ r :=
      (hδ.triangle_max x x₀ y).trans (max_le (by rw [hδ.isFiniteMetricOn.symm]; exact hx) hy)
    rcases le_max_iff.mp (hδ.triangle_max x₀ x z) with h1 | h2 <;> linarith

/-- On an ultrametric space, `Finset.univ` is a disc whenever `V` is nonempty. -/
theorem isUltraDisc_univ [Fintype V] [Nonempty V] (δ : V → V → ℝ) :
    IsUltraDisc δ (Finset.univ : Finset V) :=
  ⟨Finset.univ_nonempty, fun _ _ _ _ z hz ↦ absurd (Finset.mem_univ z) hz⟩

/-- Distances from points inside an ultrametric disc `B` to an external point `w ∉ B` are
independent of the chosen point in `B`. -/
theorem IsUltraDisc.dist_out_eq {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {B : Finset V}
    (hB : IsUltraDisc δ B) {x y w : V} (hx : x ∈ B) (hy : y ∈ B) (hw : w ∉ B) :
    δ x w = δ y w := by
  refine le_antisymm ?_ ?_
  · rcases le_max_iff.mp (hδ.triangle_max x y w) with h | h
    · exact absurd h (not_le_of_gt (hB.2 x hx y hy w hw))
    · exact h
  · rcases le_max_iff.mp (hδ.triangle_max y x w) with h | h
    · exact absurd h (not_le_of_gt (hB.2 y hy x hx w hw))
    · exact h

/-- Any two ultrametric discs are either disjoint or nested. -/
theorem IsUltraDisc.disjoint_or_subset_or_subset {δ : V → V → ℝ} {B₁ B₂ : Finset V}
    (hB₁ : IsUltraDisc δ B₁) (hB₂ : IsUltraDisc δ B₂) :
    Disjoint B₁ B₂ ∨ B₁ ⊆ B₂ ∨ B₂ ⊆ B₁ := by
  by_cases hdisj : Disjoint B₁ B₂
  · exact Or.inl hdisj
  · right; by_contra h; push Not at h
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hdisj
    obtain ⟨y, hy₁, hy₂⟩ := Finset.not_subset.mp h.1
    obtain ⟨z, hz₂, hz₁⟩ := Finset.not_subset.mp h.2
    linarith [hB₁.2 x hx₁ y hy₁ z hz₁, hB₂.2 x hx₂ z hz₂ y hy₂]

/-- Finset of all non-singleton ultrametric discs in a finite space `(V, δ)`. -/
noncomputable def finiteUltraDiscs [Fintype V] (δ : V → V → ℝ) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun B : Finset V ↦ 2 ≤ B.card ∧ IsUltraDisc δ B

/-- Membership characterization for `finiteUltraDiscs`. -/
@[simp]
theorem mem_finiteUltraDiscs [Fintype V] (δ : V → V → ℝ) (B : Finset V) :
    B ∈ finiteUltraDiscs δ ↔ 2 ≤ B.card ∧ IsUltraDisc δ B := by
  classical simp [finiteUltraDiscs]

/-- Diameter of a finite subset `B` with respect to `δ`. -/
noncomputable def ultraDiscDiam (δ : V → V → ℝ) (B : Finset V) : ℝ :=
  if h : B.Nonempty then (B ×ˢ B).sup' (h.product h) fun p ↦ δ p.1 p.2 else 0

/-- Every pair of elements in `B` has distance at most `ultraDiscDiam δ B`. -/
theorem dist_le_ultraDiscDiam {δ : V → V → ℝ} {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) : δ x y ≤ ultraDiscDiam δ B := by
  have hne : B.Nonempty := ⟨x, hx⟩
  simp only [ultraDiscDiam, hne, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : V × V ↦ δ p.1 p.2) (Finset.mk_mem_product hx hy)

/-- Every non-singleton subset of an ultrametric space has strictly positive diameter. -/
theorem ultraDiscDiam_pos {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {B : Finset V}
    (hcard : 2 ≤ B.card) : 0 < ultraDiscDiam δ B := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  exact lt_of_lt_of_le (hδ.isFiniteMetricOn.pos_of_ne hxy) (dist_le_ultraDiscDiam hx hy)

/-- Immediate child sub-discs of a finite ultrametric disc `B`, obtained as the open balls
`{y ∈ B | δ x y < ultraDiscDiam δ B}`. -/
noncomputable def ultraDiscChildren (δ : V → V → ℝ) (B : Finset V) : Finset (Finset V) := by
  classical exact B.image fun x ↦ B.filter fun y ↦ δ x y < ultraDiscDiam δ B

private lemma mem_ultraDiscChildren_iff {δ : V → V → ℝ} {B S : Finset V} :
    S ∈ ultraDiscChildren δ B ↔
      ∃ x ∈ B, (by classical exact B.filter fun y ↦ δ x y < ultraDiscDiam δ B) = S := by
  classical simp [ultraDiscChildren]

private lemma ultraDiscChild_eq_of_mem {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {B : Finset V}
    {x y : V} (hxy : δ x y < ultraDiscDiam δ B) :
    (by classical exact B.filter fun z ↦ δ y z < ultraDiscDiam δ B) =
      (by classical exact B.filter fun z ↦ δ x z < ultraDiscDiam δ B) := by
  classical
  ext z; simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun hyz ↦
      lt_of_le_of_lt (hδ.triangle_max x y z) (max_lt hxy hyz), fun hxz ↦ ?_⟩
  have hyx : δ y x < ultraDiscDiam δ B := by rw [hδ.isFiniteMetricOn.symm]; exact hxy
  exact lt_of_le_of_lt (hδ.triangle_max y x z) (max_lt hyx hxz)

/-- Every child of a non-singleton disc is nonempty. -/
theorem nonempty_of_mem_ultraDiscChildren {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {B S : Finset V}
    (hcard : 2 ≤ B.card) (hS : S ∈ ultraDiscChildren δ B) : S.Nonempty := by
  classical
  obtain ⟨x, hx, rfl⟩ := mem_ultraDiscChildren_iff.mp hS
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, by
    rw [hδ.isFiniteMetricOn.self]; exact ultraDiscDiam_pos hδ hcard⟩⟩

/-- Distinct children of a disc `B` are pairwise disjoint. -/
theorem pairwiseDisjoint_ultraDiscChildren {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B : Finset V} : (ultraDiscChildren δ B : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro S₁ hS₁ S₂ hS₂ hne
  obtain ⟨x₁, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS₁
  obtain ⟨x₂, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS₂
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [id_eq, Finset.mem_filter] at hz₁ hz₂
  exact hne ((ultraDiscChild_eq_of_mem hδ hz₁.2).symm.trans (ultraDiscChild_eq_of_mem hδ hz₂.2))

/-- A non-singleton disc `B` is the disjoint union of its immediate children. -/
theorem biUnion_ultraDiscChildren [DecidableEq V] {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B : Finset V} (hcard : 2 ≤ B.card) : (ultraDiscChildren δ B).biUnion id = B := by
  classical
  ext x; simp only [Finset.mem_biUnion, id_eq, mem_ultraDiscChildren_iff]
  refine ⟨by rintro ⟨_, ⟨_, -, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1, fun hx ↦
    ⟨B.filter fun y ↦ δ x y < ultraDiscDiam δ B, ⟨x, hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, by
        rw [hδ.isFiniteMetricOn.self]; exact ultraDiscDiam_pos hδ hcard⟩⟩⟩

/-- Points in distinct children of `B` lie at exact distance `ultraDiscDiam δ B`. -/
theorem dist_eq_ultraDiscDiam_of_mem_children_ne {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B S₁ S₂ : Finset V} (hS₁ : S₁ ∈ ultraDiscChildren δ B) (hS₂ : S₂ ∈ ultraDiscChildren δ B)
    (hne : S₁ ≠ S₂) {x y : V} (hx : x ∈ S₁) (hy : y ∈ S₂) :
    δ x y = ultraDiscDiam δ B := by
  classical
  obtain ⟨_, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS₁
  obtain ⟨_, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS₂
  refine le_antisymm (dist_le_ultraDiscDiam (Finset.mem_filter.mp hx).1
    (Finset.mem_filter.mp hy).1) (le_of_not_gt fun hlt ↦ hne ?_)
  rw [← ultraDiscChild_eq_of_mem hδ (Finset.mem_filter.mp hx).2,
    ← ultraDiscChild_eq_of_mem hδ (Finset.mem_filter.mp hy).2, ← ultraDiscChild_eq_of_mem hδ hlt]

/-- Every child of a non-singleton disc `B` is a strict subset of `B`. -/
theorem ssubset_of_mem_ultraDiscChildren {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B S : Finset V} (hcard : 2 ≤ B.card) (hS : S ∈ ultraDiscChildren δ B) : S ⊂ B := by
  classical
  obtain ⟨x, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ B, fun heq ↦ ?_⟩
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (hne.product hne) (fun p : V × V ↦ δ p.1 p.2)
  have hdiam : ultraDiscDiam δ B = δ p.1 p.2 := by
    simp only [ultraDiscDiam, hne, ↓reduceDIte, hpeq]
  have hp1' : p.1 ∈ B.filter fun y ↦ δ x y < ultraDiscDiam δ B :=
    heq.symm ▸ (Finset.mem_product.mp hp).1
  have hp2' : p.2 ∈ B.filter fun y ↦ δ x y < ultraDiscDiam δ B :=
    heq.symm ▸ (Finset.mem_product.mp hp).2
  have h1' : δ p.1 x < ultraDiscDiam δ B := by
    rw [hδ.isFiniteMetricOn.symm]; exact (Finset.mem_filter.mp hp1').2
  have hlt := lt_of_le_of_lt (hδ.triangle_max p.1 x p.2) (max_lt h1' (Finset.mem_filter.mp hp2').2)
  linarith

/-- Every non-singleton ultrametric disc has at least `2` immediate children. -/
theorem two_le_card_ultraDiscChildren {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B : Finset V} (hcard : 2 ≤ B.card) : 2 ≤ (ultraDiscChildren δ B).card := by
  classical
  have hneC : (ultraDiscChildren δ B).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < B.card)).image _
  by_contra hlt
  have hpos : 0 < (ultraDiscChildren δ B).card := Finset.card_pos.mpr hneC
  have hle : (ultraDiscChildren δ B).card ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  obtain ⟨S, hS_eq⟩ := Finset.card_eq_one.mp (le_antisymm hle hpos)
  have hss := ssubset_of_mem_ultraDiscChildren hδ hcard (hS_eq ▸ Finset.mem_singleton_self S)
  have hbi := biUnion_ultraDiscChildren hδ hcard
  rw [hS_eq, Finset.singleton_biUnion, id_eq] at hbi
  exact hss.ne hbi

/-- Every immediate child of an ultrametric disc is itself an ultrametric disc. -/
theorem isUltraDisc_of_mem_ultraDiscChildren {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B S : Finset V} (hcard : 2 ≤ B.card) (hB : IsUltraDisc δ B)
    (hS : S ∈ ultraDiscChildren δ B) : IsUltraDisc δ S := by
  classical
  refine ⟨nonempty_of_mem_ultraDiscChildren hδ hcard hS, fun x hx y hy z hz ↦ ?_⟩
  obtain ⟨_, -, rfl⟩ := mem_ultraDiscChildren_iff.mp hS
  have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
  have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
  have hSeq := ultraDiscChild_eq_of_mem hδ (Finset.mem_filter.mp hx).2
  by_cases hzB : z ∈ B
  · have hy' : y ∈ B.filter fun w ↦ δ x w < ultraDiscDiam δ B := hSeq ▸ hy
    have hxz : ¬ δ x z < ultraDiscDiam δ B := fun h ↦ hz (hSeq ▸ Finset.mem_filter.mpr ⟨hzB, h⟩)
    linarith [(Finset.mem_filter.mp hy').2]
  · exact hB.2 x hxB y hyB z hzB

/-- Every strict sub-disc `D ⊂ B` is contained in a unique immediate child of `B`. -/
theorem existsUnique_child_superset_of_ssubset {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {B D : Finset V} (hD : IsUltraDisc δ D) (hss : D ⊂ B) :
    ∃! S ∈ ultraDiscChildren δ B, D ⊆ S := by
  classical
  obtain ⟨x, hxD⟩ := hD.1
  have hxB : x ∈ B := hss.subset hxD
  let S₀ : Finset V := B.filter fun y ↦ δ x y < ultraDiscDiam δ B
  have hS₀_mem : S₀ ∈ ultraDiscChildren δ B := mem_ultraDiscChildren_iff.mpr ⟨x, hxB, rfl⟩
  have hD_sub : D ⊆ S₀ := fun y hyD ↦ Finset.mem_filter.mpr ⟨hss.subset hyD, by
    obtain ⟨z, hzB, hzD⟩ := Finset.exists_of_ssubset hss
    exact lt_of_lt_of_le (hD.2 x hxD y hyD z hzD) (dist_le_ultraDiscDiam hxB hzB)⟩
  refine ⟨S₀, ⟨hS₀_mem, hD_sub⟩, fun S ⟨hS_mem, hDS⟩ ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (pairwiseDisjoint_ultraDiscChildren hδ hS_mem hS₀_mem hne)
      (hDS hxD) (hD_sub hxD)⟩

private lemma sum_ultraDiscChildren_sub_one_eq_card_sub_one_aux [Fintype V] [DecidableEq V]
    {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) :
    ∀ n : ℕ, ∀ B : Finset V, B.card = n → IsUltraDisc δ B →
      ∑ D ∈ (finiteUltraDiscs δ).filter (· ⊆ B), ((ultraDiscChildren δ D).card - 1) =
        B.card - 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hcard hB
    by_cases h2 : 2 ≤ B.card
    · have hB_mem : B ∈ (finiteUltraDiscs δ).filter (· ⊆ B) :=
        Finset.mem_filter.mpr ⟨(mem_finiteUltraDiscs δ B).mpr ⟨h2, hB⟩, Finset.Subset.rfl⟩
      rw [← Finset.add_sum_erase _ _ hB_mem]
      have herase : ((finiteUltraDiscs δ).filter (· ⊆ B)).erase B =
          (ultraDiscChildren δ B).biUnion fun S ↦ (finiteUltraDiscs δ).filter (· ⊆ S) := by
        ext D; simp only [Finset.mem_erase, Finset.mem_filter, mem_finiteUltraDiscs,
          Finset.mem_biUnion]
        refine ⟨fun ⟨hne, ⟨hD2, hD⟩, hDB⟩ ↦ ?_, fun ⟨S, hS_mem, ⟨hD2, hD⟩, hDS⟩ ↦ ?_⟩
        · obtain ⟨S, ⟨hS_mem, hDS⟩, -⟩ := existsUnique_child_superset_of_ssubset hδ hD
            (Finset.ssubset_iff_subset_ne.mpr ⟨hDB, hne⟩)
          exact ⟨S, hS_mem, ⟨hD2, hD⟩, hDS⟩
        · have hDss : D ⊂ B := lt_of_le_of_lt hDS (ssubset_of_mem_ultraDiscChildren hδ h2 hS_mem)
          exact ⟨hDss.ne, ⟨hD2, hD⟩, hDss.subset⟩
      have hdisj : (ultraDiscChildren δ B : Set (Finset V)).PairwiseDisjoint
          fun S ↦ (finiteUltraDiscs δ).filter (· ⊆ S) := fun S₁ hS₁ S₂ hS₂ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro D hD₁ hD₂
        simp only [Finset.mem_filter, mem_finiteUltraDiscs] at hD₁ hD₂
        obtain ⟨x, hx⟩ := hD₁.1.2.1
        exact Finset.disjoint_left.mp (pairwiseDisjoint_ultraDiscChildren hδ hS₁ hS₂ hne)
          (hD₁.2 hx) (hD₂.2 hx)
      rw [herase, Finset.sum_biUnion hdisj]
      have hsum_ih : ∑ S ∈ ultraDiscChildren δ B,
          ∑ D ∈ (finiteUltraDiscs δ).filter (· ⊆ S), ((ultraDiscChildren δ D).card - 1) =
          ∑ S ∈ ultraDiscChildren δ B, (S.card - 1) :=
        Finset.sum_congr rfl fun S hS ↦
          ih S.card (hcard ▸ Finset.card_lt_card (ssubset_of_mem_ultraDiscChildren hδ h2 hS)) S rfl
            (isUltraDisc_of_mem_ultraDiscChildren hδ h2 hB hS)
      rw [hsum_ih]
      have hcard_sum : ∑ S ∈ ultraDiscChildren δ B, S.card = B.card := by
        simpa only [id_eq] using
          (Finset.card_biUnion (pairwiseDisjoint_ultraDiscChildren hδ)).symm.trans
            (congrArg Finset.card (biUnion_ultraDiscChildren hδ h2))
      have hsub_sum :
          (∑ S ∈ ultraDiscChildren δ B, (S.card - 1)) + (ultraDiscChildren δ B).card = B.card := by
        calc (∑ S ∈ ultraDiscChildren δ B, (S.card - 1)) + (ultraDiscChildren δ B).card
            = ∑ S ∈ ultraDiscChildren δ B, ((S.card - 1) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ S ∈ ultraDiscChildren δ B, S.card := Finset.sum_congr rfl fun S hS ↦
              Nat.sub_add_cancel (nonempty_of_mem_ultraDiscChildren hδ h2 hS).card_pos
          _ = B.card := hcard_sum
      have hC2 := two_le_card_ultraDiscChildren hδ h2
      omega
    · have hemp : (finiteUltraDiscs δ).filter (· ⊆ B) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun D hD ↦ by
          simp only [Finset.mem_filter, mem_finiteUltraDiscs] at hD
          have := Finset.card_le_card hD.2; omega
      have hB1 : 1 ≤ B.card := hB.1.card_pos
      rw [hemp, Finset.sum_empty]; omega

/-- **Rooted ultrametric disc-tree wavelet dimension formula** (`locUltraGraphs.tex`, lines
1051–1056): for every nonempty ultrametric disc `B`,
`∑_{D ⊆ B} (|Child(D)| - 1) = |B| - 1`. -/
theorem sum_ultraDiscChildren_sub_one_eq_card_sub_one [Fintype V] [DecidableEq V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {B : Finset V} (hB : IsUltraDisc δ B) :
    ∑ D ∈ (finiteUltraDiscs δ).filter (· ⊆ B), ((ultraDiscChildren δ D).card - 1) =
      B.card - 1 :=
  sum_ultraDiscChildren_sub_one_eq_card_sub_one_aux hδ B.card B rfl hB

/-- Global finite ultrametric disc-tree wavelet count:
`∑_{D ∈ finiteUltraDiscs δ} (|Child(D)| - 1) = |V| - 1`. -/
theorem sum_finiteUltraDiscs_children_sub_one [Fintype V] [Nonempty V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) :
    ∑ D ∈ finiteUltraDiscs δ, ((ultraDiscChildren δ D).card - 1) = Fintype.card V - 1 := by
  classical
  simpa only [Finset.subset_univ, Finset.filter_true, Finset.card_univ] using
    sum_ultraDiscChildren_sub_one_eq_card_sub_one hδ (isUltraDisc_univ δ)

end FiniteUltraDiscs

/-! ### Gavish–Nadler–Coifman Haar-like orthonormal eigenbasis -/

section HaarLikeBasis

variable {V : Type*}

/-- Canonical enumeration of the immediate children of a finite ultrametric disc `B`. -/
noncomputable def ultraDiscChildEnum (δ : V → V → ℝ) (B : Finset V) :
    Fin (ultraDiscChildren δ B).card ≃ {S : Finset V // S ∈ ultraDiscChildren δ B} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (ultraDiscChildren δ B))).symm

/-- Index type for the Gavish–Nadler–Coifman Haar-like orthonormal basis on `(V, δ)`:
`none` indexes the normalized constant function, and `some ⟨D, j⟩` indexes the `j`-th Haar-like
wavelet supported on the non-singleton disc `D`. -/
abbrev HaarLikeIndex [Fintype V] (δ : V → V → ℝ) : Type _ :=
  Option (Σ D : {B : Finset V // B ∈ finiteUltraDiscs δ},
    Fin ((ultraDiscChildren δ D.1).card - 1))

/-- Cardinality of `HaarLikeIndex δ` equals `Fintype.card V`. -/
theorem card_haarLikeIndex [Fintype V] [Nonempty V] {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) :
    Fintype.card (HaarLikeIndex δ) = Fintype.card V := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ D : {B : Finset V // B ∈ finiteUltraDiscs δ},
      ((ultraDiscChildren δ D.1).card - 1)) =
      ∑ D ∈ finiteUltraDiscs δ, ((ultraDiscChildren δ D).card - 1) :=
    Finset.sum_attach (finiteUltraDiscs δ) fun D ↦ (ultraDiscChildren δ D).card - 1
  rw [hsum, sum_finiteUltraDiscs_children_sub_one hδ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- Normalized constant basis function `1 / √(∑ v, μ v)` on `(V, μ)`. -/
noncomputable def haarLikeConstFun [Fintype V] (μ : V → ℝ) : V → ℝ :=
  fun _ ↦ (Real.sqrt (∑ v : V, μ v))⁻¹

/-- Explicit equational unfolding of `haarLikeConstFun`. -/
theorem haarLikeConstFun_def [Fintype V] (μ : V → ℝ) :
    haarLikeConstFun μ = fun _ ↦ (Real.sqrt (∑ v : V, μ v))⁻¹ := by rfl

/-- Evaluation of `haarLikeConstFun`. -/
@[simp]
theorem haarLikeConstFun_apply [Fintype V] (μ : V → ℝ) (v : V) :
    haarLikeConstFun μ v = (Real.sqrt (∑ u : V, μ u))⁻¹ := by rfl

private noncomputable def childLeftMass (δ : V → V → ℝ) (μ : V → ℝ) (B : Finset V) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (ultraDiscChildren δ B).card ↦ i.1 < k),
    ∑ v ∈ (ultraDiscChildEnum δ B i).1, μ v

private noncomputable def childRightMass (δ : V → V → ℝ) (μ : V → ℝ) (B : Finset V)
    (k : ℕ) (hk : k < (ultraDiscChildren δ B).card) : ℝ :=
  ∑ v ∈ (ultraDiscChildEnum δ B ⟨k, hk⟩).1, μ v

/-- Gavish–Nadler–Coifman Haar-like wavelet supported on a non-singleton ultrametric disc `D`
with index `j : Fin (|Child(D)| - 1)`. Takes a positive constant on the first `j + 1` children,
a negative constant on child `j + 1`, and `0` elsewhere. -/
noncomputable def haarLikeWaveletFun [Fintype V] (δ : V → V → ℝ) (μ : V → ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) (v : V) : ℝ := by
  classical
  have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  let S := childLeftMass δ μ D.1 (j.1 + 1)
  let T := childRightMass δ μ D.1 (j.1 + 1) hk
  exact
    if ∃ i : Fin (ultraDiscChildren δ D.1).card,
        i.1 < j.1 + 1 ∧ v ∈ (ultraDiscChildEnum δ D.1 i).1 then
      Real.sqrt (T / (S * (S + T)))
    else if v ∈ (ultraDiscChildEnum δ D.1 ⟨j.1 + 1, hk⟩).1 then
      -Real.sqrt (S / (T * (S + T)))
    else 0

/-- Complete finite Haar-like orthonormal basis family on `(V, δ, μ)`: `none` is the normalized
constant function and `some ⟨D, j⟩` is `haarLikeWaveletFun δ μ D j`. -/
noncomputable def haarLikeBasisFun [Fintype V] (δ : V → V → ℝ) (μ : V → ℝ) :
    HaarLikeIndex δ → V → ℝ
  | none => haarLikeConstFun μ
  | some ⟨D, j⟩ => haarLikeWaveletFun δ μ D j

/-- Evaluation of `haarLikeBasisFun` at `none`. -/
@[simp]
theorem haarLikeBasisFun_none [Fintype V] (δ : V → V → ℝ) (μ : V → ℝ) :
    haarLikeBasisFun δ μ none = haarLikeConstFun μ := by rfl

/-- Evaluation of `haarLikeBasisFun` at `some ⟨D, j⟩`. -/
@[simp]
theorem haarLikeBasisFun_some [Fintype V] (δ : V → V → ℝ) (μ : V → ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) :
    haarLikeBasisFun δ μ (some ⟨D, j⟩) = haarLikeWaveletFun δ μ D j := by rfl

/-- Exact eigenvalue of `weightedParisiOp δ μ α` on the Haar-like wavelets supported on disc `D`:
`(∑ w ∈ univ \ D, δ(x₀, w)^{-α} μ(w)) + (∑ w ∈ D, μ(w)) * diam(D)^{-α}`. -/
noncomputable def haarLikeEigenvalue [Fintype V] [DecidableEq V]
    (δ : V → V → ℝ) (μ : V → ℝ) (α : ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ}) : ℝ :=
  let hne : D.1.Nonempty := (mem_finiteUltraDiscs δ D.1 |>.mp D.2).2.1
  let x₀ : V := Classical.choose hne
  (∑ w ∈ Finset.univ \ D.1, (δ x₀ w) ^ (-α) * μ w) +
    (∑ w ∈ D.1, μ w) * (ultraDiscDiam δ D.1) ^ (-α)

/-- The outer-distance sum in `haarLikeEigenvalue` is independent of the representative `x₀ ∈ D`. -/
theorem haarLikeEigenvalue_eq_of_mem [Fintype V] [DecidableEq V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) (μ : V → ℝ) (α : ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ}) {x₀ : V} (hx₀ : x₀ ∈ D.1) :
    haarLikeEigenvalue δ μ α D =
      (∑ w ∈ Finset.univ \ D.1, (δ x₀ w) ^ (-α) * μ w) +
        (∑ w ∈ D.1, μ w) * (ultraDiscDiam δ D.1) ^ (-α) := by
  have hD : IsUltraDisc δ D.1 := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.2
  dsimp only [haarLikeEigenvalue]; congr 1
  exact Finset.sum_congr rfl fun w hw ↦ by
    rw [hD.dist_out_eq hδ (Classical.choose_spec hD.1) hx₀ (Finset.mem_sdiff.mp hw).2]

private lemma childLeftMass_pos {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {μ : V → ℝ}
    (hμ : ∀ v, 0 < μ v) {B : Finset V} (hcard : 2 ≤ B.card)
    {k : ℕ} (hk0 : 0 < k) (hk : k < (ultraDiscChildren δ B).card) :
    0 < childLeftMass δ μ B k :=
  Finset.sum_pos
    (fun i _ ↦ Finset.sum_pos (fun v _ ↦ hμ v)
      (nonempty_of_mem_ultraDiscChildren hδ hcard (ultraDiscChildEnum δ B i).2))
    ⟨⟨0, by omega⟩, by simp [hk0]⟩

private lemma childRightMass_pos {δ : V → V → ℝ} (hδ : IsUltrametricOn δ) {μ : V → ℝ}
    (hμ : ∀ v, 0 < μ v) {B : Finset V} (hcard : 2 ≤ B.card)
    {k : ℕ} (hk : k < (ultraDiscChildren δ B).card) :
    0 < childRightMass δ μ B k hk :=
  Finset.sum_pos (fun v _ ↦ hμ v)
    (nonempty_of_mem_ultraDiscChildren hδ hcard (ultraDiscChildEnum δ B ⟨k, hk⟩).2)

private lemma haarLikeWaveletFun_of_mem_child [Fintype V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) (μ : V → ℝ) (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1))
    (i : Fin (ultraDiscChildren δ D.1).card) {v : V}
    (hv : v ∈ (ultraDiscChildEnum δ D.1 i).1) :
    let hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
    let S := childLeftMass δ μ D.1 (j.1 + 1)
    let T := childRightMass δ μ D.1 (j.1 + 1) hk
    haarLikeWaveletFun δ μ D j v =
      if i.1 < j.1 + 1 then Real.sqrt (T / (S * (S + T)))
      else if i.1 = j.1 + 1 then -Real.sqrt (S / (T * (S + T)))
      else 0 := by
  classical
  have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  have huniq : ∀ i' : Fin (ultraDiscChildren δ D.1).card,
      v ∈ (ultraDiscChildEnum δ D.1 i').1 → i' = i := fun i' hv' ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (pairwiseDisjoint_ultraDiscChildren hδ
      (ultraDiscChildEnum δ D.1 i').2 (ultraDiscChildEnum δ D.1 i).2
      (fun heq ↦ hne ((ultraDiscChildEnum δ D.1).injective (Subtype.ext heq)))) hv' hv
  dsimp only [haarLikeWaveletFun]
  by_cases hlt : i.1 < j.1 + 1
  · have hex : ∃ i' : Fin (ultraDiscChildren δ D.1).card,
        i'.1 < j.1 + 1 ∧ v ∈ (ultraDiscChildEnum δ D.1 i').1 := ⟨i, hlt, hv⟩
    simp only [hex, hlt, ↓reduceIte]
  · have hnotex : ¬ ∃ i' : Fin (ultraDiscChildren δ D.1).card,
        i'.1 < j.1 + 1 ∧ v ∈ (ultraDiscChildEnum δ D.1 i').1 := fun ⟨i', hi', hv'⟩ ↦
      hlt (huniq i' hv' ▸ hi')
    simp only [hnotex, hlt, ↓reduceIte]
    by_cases heq : i.1 = j.1 + 1
    · have hi_eq : i = ⟨j.1 + 1, hk⟩ := Fin.ext heq
      have hmem : v ∈ (ultraDiscChildEnum δ D.1 ⟨j.1 + 1, hk⟩).1 := hi_eq ▸ hv
      simp only [hmem, heq, ↓reduceIte]
    · have hnotmem : v ∉ (ultraDiscChildEnum δ D.1 ⟨j.1 + 1, hk⟩).1 := fun hv' ↦
        heq (congrArg Fin.val (huniq ⟨j.1 + 1, hk⟩ hv')).symm
      simp only [hnotmem, heq, ↓reduceIte]

/-- Every Haar-like wavelet vanishes outside its supporting disc `D`. -/
theorem haarLikeWaveletFun_eq_zero_of_notMem [Fintype V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) (μ : V → ℝ) (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) {v : V} (hv : v ∉ D.1) :
    haarLikeWaveletFun δ μ D j v = 0 := by
  classical
  have hcard : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hnot_child : ∀ i : Fin (ultraDiscChildren δ D.1).card,
      v ∉ (ultraDiscChildEnum δ D.1 i).1 := fun i hvi ↦
    hv (biUnion_ultraDiscChildren hδ hcard ▸ Finset.mem_biUnion.mpr
      ⟨(ultraDiscChildEnum δ D.1 i).1, (ultraDiscChildEnum δ D.1 i).2, hvi⟩)
  dsimp only [haarLikeWaveletFun]
  simp only [hnot_child, and_false, exists_false, ↓reduceIte]

private lemma sum_over_disc_eq_sum_children {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {B : Finset V} (hcard : 2 ≤ B.card) (f : V → ℝ) :
    ∑ v ∈ B, f v =
      ∑ i : Fin (ultraDiscChildren δ B).card, ∑ v ∈ (ultraDiscChildEnum δ B i).1, f v := by
  classical
  conv_lhs => rw [← biUnion_ultraDiscChildren hδ hcard]
  rw [Finset.sum_biUnion (pairwiseDisjoint_ultraDiscChildren hδ)]
  simp_rw [id_eq]
  rw [← Finset.sum_attach (ultraDiscChildren δ B) (fun S ↦ ∑ v ∈ S, f v)]
  exact (Fintype.sum_equiv (ultraDiscChildEnum δ B) _ _ fun _ ↦ rfl).symm

private lemma sum_haarLikeWaveletFun_comp [Fintype V] {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    (μ : V → ℝ) (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) :
    let hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
    let S := childLeftMass δ μ D.1 (j.1 + 1)
    let T := childRightMass δ μ D.1 (j.1 + 1) hk
    ∑ v ∈ D.1, μ v * φ (haarLikeWaveletFun δ μ D j v) =
      S * φ (Real.sqrt (T / (S * (S + T)))) + T * φ (-Real.sqrt (S / (T * (S + T)))) := by
  classical
  have hcard : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  set S := childLeftMass δ μ D.1 (j.1 + 1)
  set T := childRightMass δ μ D.1 (j.1 + 1) hk
  rw [sum_over_disc_eq_sum_children hδ hcard]
  have hinner : ∀ i : Fin (ultraDiscChildren δ D.1).card,
      ∑ v ∈ (ultraDiscChildEnum δ D.1 i).1, μ v * φ (haarLikeWaveletFun δ μ D j v) =
        (∑ v ∈ (ultraDiscChildEnum δ D.1 i).1, μ v) *
          (if i.1 < j.1 + 1 then φ (Real.sqrt (T / (S * (S + T))))
           else if i.1 = j.1 + 1 then φ (-Real.sqrt (S / (T * (S + T))))
           else 0) := fun i ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [haarLikeWaveletFun_of_mem_child hδ μ D j i hv]
    split_ifs <;> simp [hφ0, S, T]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (ultraDiscChildren δ D.1).card ↦ i.1 < j.1 + 1)]
  congr 1
  · have hl : S * φ (Real.sqrt (T / (S * (S + T)))) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (ultraDiscChildren δ D.1).card ↦ i.1 < j.1 + 1),
          ∑ v ∈ (ultraDiscChildEnum δ D.1 i).1, μ v) * φ (Real.sqrt (T / (S * (S + T)))) := rfl
    rw [hl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte]
  · rw [Finset.sum_eq_single (⟨j.1 + 1, hk⟩ : Fin (ultraDiscChildren δ D.1).card)]
    · simp [T, childRightMass]
    · intro i hi hne
      have hnotlt : ¬ i.1 < j.1 + 1 := (Finset.mem_filter.mp hi).2
      have hne_val : i.1 ≠ j.1 + 1 := fun h ↦ hne (Fin.ext h)
      simp only [hnotlt, hne_val, ↓reduceIte, mul_zero]
    · intro hnot
      have hmem : (⟨j.1 + 1, hk⟩ : Fin (ultraDiscChildren δ D.1).card) ∈
          Finset.univ.filter (fun i : Fin (ultraDiscChildren δ D.1).card ↦ ¬ i.1 < j.1 + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl _⟩
      exact absurd hmem hnot

/-- Every Haar-like wavelet has weighted mean `0` over its supporting disc `D`. -/
theorem sum_haarLikeWaveletFun_disc [Fintype V] {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) :
    ∑ v ∈ D.1, μ v * haarLikeWaveletFun δ μ D j v = 0 := by
  have hcard : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  set S := childLeftMass δ μ D.1 (j.1 + 1)
  set T := childRightMass δ μ D.1 (j.1 + 1) hk
  have hS : 0 < S := childLeftMass_pos hδ hμ hcard (Nat.succ_pos j.1) hk
  have hT : 0 < T := childRightMass_pos hδ hμ hcard hk
  have hcomp := sum_haarLikeWaveletFun_comp hδ μ D j id rfl
  simp only [id_eq] at hcomp
  rw [hcomp]
  have h1 : S * Real.sqrt (T / (S * (S + T))) = Real.sqrt (S * T / (S + T)) := by
    have hm : S ^ 2 * (T / (S * (S + T))) = S * T / (S + T) := by field_simp
    calc
      S * Real.sqrt (T / (S * (S + T)))
        = Real.sqrt (S ^ 2) * Real.sqrt (T / (S * (S + T))) := by rw [Real.sqrt_sq hS.le]
      _ = Real.sqrt (S ^ 2 * (T / (S * (S + T)))) := (Real.sqrt_mul (sq_nonneg S) _).symm
      _ = Real.sqrt (S * T / (S + T)) := by rw [hm]
  have h2 : T * Real.sqrt (S / (T * (S + T))) = Real.sqrt (S * T / (S + T)) := by
    have hm : T ^ 2 * (S / (T * (S + T))) = S * T / (S + T) := by field_simp
    calc
      T * Real.sqrt (S / (T * (S + T)))
        = Real.sqrt (T ^ 2) * Real.sqrt (S / (T * (S + T))) := by rw [Real.sqrt_sq hT.le]
      _ = Real.sqrt (T ^ 2 * (S / (T * (S + T)))) := (Real.sqrt_mul (sq_nonneg T) _).symm
      _ = Real.sqrt (S * T / (S + T)) := by rw [hm]
  change S * Real.sqrt (T / (S * (S + T))) + T * (-Real.sqrt (S / (T * (S + T)))) = 0
  linarith

/-- Every Haar-like wavelet has unit weighted `ℓ²(μ)` norm. -/
theorem sum_haarLikeWaveletFun_sq [Fintype V] {δ : V → V → ℝ} (hδ : IsUltrametricOn δ)
    {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) :
    ∑ v : V, μ v * (haarLikeWaveletFun δ μ D j v) ^ 2 = 1 := by
  have hcard : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  set S := childLeftMass δ μ D.1 (j.1 + 1)
  set T := childRightMass δ μ D.1 (j.1 + 1) hk
  have hS : 0 < S := childLeftMass_pos hδ hμ hcard (Nat.succ_pos j.1) hk
  have hT : 0 < T := childRightMass_pos hδ hμ hcard hk
  have hrest : ∑ v : V, μ v * (haarLikeWaveletFun δ μ D j v) ^ 2 =
      ∑ v ∈ D.1, μ v * (haarLikeWaveletFun δ μ D j v) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ D.1)]
    intro v _ hv; rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D j hv]; ring
  have hcomp := sum_haarLikeWaveletFun_comp hδ μ D j (fun x ↦ x ^ 2) (by ring)
  dsimp only at hcomp
  rw [hrest, hcomp]
  change S * (Real.sqrt (T / (S * (S + T)))) ^ 2 + T * (-Real.sqrt (S / (T * (S + T)))) ^ 2 = 1
  rw [Real.sq_sqrt (by positivity), neg_sq, Real.sq_sqrt (by positivity)]
  field_simp; ring

private lemma haarLikeWaveletFun_orth_of_lt_same_disc [Fintype V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    {j₁ j₂ : Fin ((ultraDiscChildren δ D.1).card - 1)} (hlt : j₁.1 < j₂.1) :
    ∑ v : V, μ v * haarLikeWaveletFun δ μ D j₁ v * haarLikeWaveletFun δ μ D j₂ v = 0 := by
  classical
  have hcard : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hk₂ : j₂.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
  let c₂ := Real.sqrt (childRightMass δ μ D.1 (j₂.1 + 1) hk₂ /
    (childLeftMass δ μ D.1 (j₂.1 + 1) *
      (childLeftMass δ μ D.1 (j₂.1 + 1) + childRightMass δ μ D.1 (j₂.1 + 1) hk₂)))
  have hprod : ∀ v : V,
      μ v * haarLikeWaveletFun δ μ D j₁ v * haarLikeWaveletFun δ μ D j₂ v =
        c₂ * (μ v * haarLikeWaveletFun δ μ D j₁ v) := fun v ↦ by
    by_cases hv : v ∈ D.1
    · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp ((biUnion_ultraDiscChildren hδ hcard).symm ▸ hv)
      have hvS' : v ∈ S := hvS
      let i := (ultraDiscChildEnum δ D.1).symm ⟨S, hS⟩
      have hvi : v ∈ (ultraDiscChildEnum δ D.1 i).1 := by
        simpa only [i, Equiv.apply_symm_apply] using hvS'
      rw [haarLikeWaveletFun_of_mem_child hδ μ D j₁ i hvi,
        haarLikeWaveletFun_of_mem_child hδ μ D j₂ i hvi]
      by_cases hi : i.1 ≤ j₁.1 + 1
      · have hi2 : i.1 < j₂.1 + 1 := by omega
        simp only [hi2, ↓reduceIte]; dsimp only [c₂]; ring
      · have h1 : ¬ i.1 < j₁.1 + 1 := by omega
        have h2 : i.1 ≠ j₁.1 + 1 := by omega
        simp only [h1, h2, ↓reduceIte]; ring
    · rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D j₁ hv]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.subset_univ D.1)
    (fun v _ hv ↦ by rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D j₁ hv, mul_zero]),
    sum_haarLikeWaveletFun_disc hδ hμ D j₁, mul_zero]

private lemma haarLikeWaveletFun_orth_of_ssubset [Fintype V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v)
    {D₁ D₂ : {B : Finset V // B ∈ finiteUltraDiscs δ}} (hss : D₁.1 ⊂ D₂.1)
    (j₁ : Fin ((ultraDiscChildren δ D₁.1).card - 1))
    (j₂ : Fin ((ultraDiscChildren δ D₂.1).card - 1)) :
    ∑ v : V, μ v * haarLikeWaveletFun δ μ D₁ j₁ v * haarLikeWaveletFun δ μ D₂ j₂ v = 0 := by
  obtain ⟨S, ⟨hS_mem, hD₁S⟩, -⟩ := existsUnique_child_superset_of_ssubset hδ
    ((mem_finiteUltraDiscs δ D₁.1).mp D₁.2).2 hss
  let i := (ultraDiscChildEnum δ D₂.1).symm ⟨S, hS_mem⟩
  have hiS : (ultraDiscChildEnum δ D₂.1 i).1 = S := by simp only [i, Equiv.apply_symm_apply]
  have ⟨c, hc⟩ : ∃ c : ℝ, ∀ v ∈ S, haarLikeWaveletFun δ μ D₂ j₂ v = c :=
    ⟨_, fun v hv ↦ haarLikeWaveletFun_of_mem_child hδ μ D₂ j₂ i (hiS.symm ▸ hv)⟩
  have hrest : ∑ v : V, μ v * haarLikeWaveletFun δ μ D₁ j₁ v * haarLikeWaveletFun δ μ D₂ j₂ v =
      ∑ v ∈ D₁.1, c * (μ v * haarLikeWaveletFun δ μ D₁ j₁ v) := by
    rw [← Finset.sum_subset (Finset.subset_univ D₁.1)]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hc v (hD₁S hv)]; ring
    · intro v _ hv; rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D₁ j₁ hv]; ring
  rw [hrest, ← Finset.mul_sum, sum_haarLikeWaveletFun_disc hδ hμ D₁ j₁, mul_zero]

private lemma sum_weighted_comm [Fintype V] (μ f g : V → ℝ) :
    ∑ v : V, μ v * f v * g v = ∑ v : V, μ v * g v * f v :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Weighted orthonormality** of the finite Haar-like basis `haarLikeBasisFun δ μ` with respect
to the vertex measure `μ`. -/
theorem haarLikeBasis_orthonormal [Fintype V] [Nonempty V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v)
    (idx₁ idx₂ : HaarLikeIndex δ) :
    ∑ v : V, μ v * haarLikeBasisFun δ μ idx₁ v * haarLikeBasisFun δ μ idx₂ v =
      by classical exact if idx₁ = idx₂ then 1 else 0 := by
  classical
  have htot : 0 < ∑ v : V, μ v := Finset.sum_pos (fun v _ ↦ hμ v) Finset.univ_nonempty
  have hconst_wav : ∀ (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
      (j : Fin ((ultraDiscChildren δ D.1).card - 1)),
      ∑ v : V, μ v * haarLikeConstFun μ v * haarLikeWaveletFun δ μ D j v = 0 := fun D j ↦ by
    have hfac : ∀ v : V, μ v * haarLikeConstFun μ v * haarLikeWaveletFun δ μ D j v =
        (Real.sqrt (∑ u, μ u))⁻¹ * (μ v * haarLikeWaveletFun δ μ D j v) := fun v ↦ by
      rw [haarLikeConstFun_apply]; ring
    have hrest : ∑ v : V, μ v * haarLikeWaveletFun δ μ D j v =
        ∑ v ∈ D.1, μ v * haarLikeWaveletFun δ μ D j v := by
      rw [← Finset.sum_subset (Finset.subset_univ D.1)]
      intro v _ hv; rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D j hv, mul_zero]
    simp_rw [hfac, ← Finset.mul_sum]
    rw [hrest, sum_haarLikeWaveletFun_disc hδ hμ D j, mul_zero]
  rcases idx₁ with _ | ⟨D₁, j₁⟩ <;> rcases idx₂ with _ | ⟨D₂, j₂⟩
  · simp only [haarLikeBasisFun_none, haarLikeConstFun_apply, ↓reduceIte]
    have hfac : ∀ v : V, μ v * (Real.sqrt (∑ u, μ u))⁻¹ * (Real.sqrt (∑ u, μ u))⁻¹ =
        μ v * (∑ u, μ u)⁻¹ := fun v ↦ by rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt htot.le]
    simp_rw [hfac, ← Finset.sum_mul, mul_inv_cancel₀ htot.ne']
  · simp only [haarLikeBasisFun_none, haarLikeBasisFun_some, reduceCtorEq, ↓reduceIte]
    exact hconst_wav D₂ j₂
  · simp only [haarLikeBasisFun_none, haarLikeBasisFun_some, reduceCtorEq, ↓reduceIte]
    rw [sum_weighted_comm]; exact hconst_wav D₁ j₁
  · simp only [haarLikeBasisFun_some]
    by_cases hD : D₁ = D₂
    · subst hD
      by_cases hj : j₁ = j₂
      · subst hj; simp only [↓reduceIte]
        have hsq : ∀ v : V, μ v * haarLikeWaveletFun δ μ D₁ j₁ v *
            haarLikeWaveletFun δ μ D₁ j₁ v = μ v * (haarLikeWaveletFun δ μ D₁ j₁ v) ^ 2 :=
          fun _ ↦ by ring
        simp_rw [hsq]; exact sum_haarLikeWaveletFun_sq hδ hμ D₁ j₁
      · have hne : (some (⟨D₁, j₁⟩ : Σ D : {B : Finset V // B ∈ finiteUltraDiscs δ},
            Fin ((ultraDiscChildren δ D.1).card - 1))) ≠ some ⟨D₁, j₂⟩ := fun h ↦
          hj (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)
        simp only [hne, ↓reduceIte]
        rcases lt_or_gt_of_ne (fun h ↦ hj (Fin.ext h)) with hlt | hgt
        · exact haarLikeWaveletFun_orth_of_lt_same_disc hδ hμ D₁ hlt
        · rw [sum_weighted_comm]; exact haarLikeWaveletFun_orth_of_lt_same_disc hδ hμ D₁ hgt
    · have hne : (some (⟨D₁, j₁⟩ : Σ D : {B : Finset V // B ∈ finiteUltraDiscs δ},
          Fin ((ultraDiscChildren δ D.1).card - 1))) ≠ some ⟨D₂, j₂⟩ := fun h ↦
        hD (Sigma.mk.inj (Option.some.inj h)).1
      simp only [hne, ↓reduceIte]
      have hne_val : D₁.1 ≠ D₂.1 := fun h ↦ hD (Subtype.ext h)
      rcases ((mem_finiteUltraDiscs δ D₁.1).mp D₁.2).2.disjoint_or_subset_or_subset
          ((mem_finiteUltraDiscs δ D₂.1).mp D₂.2).2 with hdisj | hsub₁ | hsub₂
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v ∈ D₁.1
        · rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D₂ j₂
            (Finset.disjoint_left.mp hdisj hv), mul_zero]
        · rw [haarLikeWaveletFun_eq_zero_of_notMem hδ μ D₁ j₁ hv, mul_zero, zero_mul]
      · exact haarLikeWaveletFun_orth_of_ssubset hδ hμ
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub₁, hne_val⟩) j₁ j₂
      · rw [sum_weighted_comm]
        exact haarLikeWaveletFun_orth_of_ssubset hδ hμ
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub₂, hne_val.symm⟩) j₂ j₁

private lemma sum_haarLikeBasis_weighted_inner [Fintype V] [Nonempty V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v)
    (s : Finset (HaarLikeIndex δ)) (c : HaarLikeIndex δ → ℝ)
    {j : HaarLikeIndex δ} (hj : j ∈ s) :
    ∑ u : V, μ u * haarLikeBasisFun δ μ j u *
        (∑ i ∈ s, c i • haarLikeBasisFun δ μ i) u = c j := by
  classical
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ s, ∑ u : V, μ u * haarLikeBasisFun δ μ j u *
      (c i * haarLikeBasisFun δ μ i u) = c i * (if j = i then 1 else 0) := fun i _ ↦ by
    have hre : ∀ u : V, μ u * haarLikeBasisFun δ μ j u * (c i * haarLikeBasisFun δ μ i u) =
        c i * (μ u * haarLikeBasisFun δ μ j u * haarLikeBasisFun δ μ i u) := fun _ ↦ by ring
    simp_rw [hre, ← Finset.mul_sum]
    rw [haarLikeBasis_orthonormal hδ hμ j i]
  rw [Finset.sum_congr rfl hterm]; simp [hj]

/-- **Completeness / Parseval expansion** of `haarLikeBasisFun δ μ` on `V → ℝ`: every real-valued
function on `(V, δ, μ)` expands uniquely in the Haar-like orthonormal basis. -/
theorem haarLikeBasis_expand [Fintype V] [Nonempty V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (f : V → ℝ) (v : V) :
    f v = ∑ idx : HaarLikeIndex δ,
      (∑ u : V, μ u * haarLikeBasisFun δ μ idx u * f u) * haarLikeBasisFun δ μ idx v := by
  have hli : LinearIndependent ℝ (haarLikeBasisFun δ μ) :=
    linearIndependent_iff'.mpr fun s g hg j hj ↦ by
      have h0 := sum_haarLikeBasis_weighted_inner hδ hμ s g hj
      simp only [hg, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
      exact h0.symm
  have hcard : Fintype.card (HaarLikeIndex δ) = Module.finrank ℝ (V → ℝ) := by
    rw [card_haarLikeIndex hδ, Module.finrank_pi]
  let b : Module.Basis (HaarLikeIndex δ) ℝ (V → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hexp : f = ∑ idx : HaarLikeIndex δ, b.repr f idx • haarLikeBasisFun δ μ idx := by
    conv_lhs => rw [← b.sum_repr f]
    exact Finset.sum_congr rfl fun idx _ ↦ by
      rw [congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) idx]
  have hcoeff : ∀ j : HaarLikeIndex δ,
      b.repr f j = ∑ u : V, μ u * haarLikeBasisFun δ μ j u * f u := fun j ↦ by
    conv_rhs => rw [hexp]
    exact (sum_haarLikeBasis_weighted_inner hδ hμ Finset.univ (b.repr f) (Finset.mem_univ j)).symm
  have hv := congrFun hexp v
  rw [Finset.sum_apply] at hv
  simpa only [Pi.smul_apply, smul_eq_mul, hcoeff] using hv

/-- Complex Parseval expansion of `haarLikeBasisFun δ μ` on `V → ℂ`. -/
theorem haarLikeBasis_expand_complex [Fintype V] [Nonempty V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (g : V → ℂ) (v : V) :
    g v = ∑ idx : HaarLikeIndex δ,
      (∑ u : V, (μ u : ℂ) * (haarLikeBasisFun δ μ idx u : ℂ) * g u) *
        (haarLikeBasisFun δ μ idx v : ℂ) := by
  apply Complex.ext
  · rw [haarLikeBasis_expand hδ hμ (fun u ↦ (g u).re) v, Complex.re_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by simp [Complex.mul_re]
  · rw [haarLikeBasis_expand hδ hμ (fun u ↦ (g u).im) v, Complex.im_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.im_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by simp [Complex.mul_im]

/-- The normalized constant function `haarLikeConstFun μ` lies in the kernel of
`weightedParisiOp δ μ α` (eigenvalue `0`). -/
theorem weightedParisiOp_haarLikeConst [Fintype V] (δ : V → V → ℝ) (μ : V → ℝ) (α : ℝ) (v : V) :
    weightedParisiOp δ μ α (haarLikeConstFun μ) v = 0 := by
  rw [weightedParisiOp_def]
  exact Finset.sum_eq_zero fun u _ ↦ by simp [haarLikeConstFun_apply]

/-- **Corollary 3.8 (finite Haar-like wavelet eigenfunction equation)**: every constructed
Haar-like wavelet `haarLikeWaveletFun δ μ D j` is an eigenfunction of `weightedParisiOp δ μ α`
with exact eigenvalue `haarLikeEigenvalue δ μ α D`. -/
theorem weightedParisiOp_haarLikeWavelet [Fintype V] [DecidableEq V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (α : ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1)) (v : V) :
    weightedParisiOp δ μ α (haarLikeWaveletFun δ μ D j) v =
      haarLikeEigenvalue δ μ α D * haarLikeWaveletFun δ μ D j v := by
  classical
  have hD_card : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  have hD : IsUltraDisc δ D.1 := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.2
  have hx₀ : Classical.choose hD.1 ∈ D.1 := Classical.choose_spec hD.1
  let c : Finset V → ℝ := fun S ↦
    if hS : S ∈ ultraDiscChildren δ D.1 then
      let i := (ultraDiscChildEnum δ D.1).symm ⟨S, hS⟩
      have hk : j.1 + 1 < (ultraDiscChildren δ D.1).card := by omega
      let Sl := childLeftMass δ μ D.1 (j.1 + 1)
      let Tr := childRightMass δ μ D.1 (j.1 + 1) hk
      if i.1 < j.1 + 1 then Real.sqrt (Tr / (Sl * (Sl + Tr)))
      else if i.1 = j.1 + 1 then -Real.sqrt (Sl / (Tr * (Sl + Tr)))
      else 0
    else 0
  have hψ_in : ∀ S ∈ ultraDiscChildren δ D.1, ∀ u ∈ id S,
      haarLikeWaveletFun δ μ D j u = c S := fun S hS u hu ↦ by
    have hu' : u ∈ S := hu
    have hiu : u ∈ (ultraDiscChildEnum δ D.1 ((ultraDiscChildEnum δ D.1).symm ⟨S, hS⟩)).1 := by
      simpa only [Equiv.apply_symm_apply] using hu'
    simp only [c, hS, ↓reduceDIte]
    exact haarLikeWaveletFun_of_mem_child hδ μ D j _ hiu
  exact haarLikeWavelet_eigenvalue_eq δ μ α
    (pairwiseDisjoint_ultraDiscChildren hδ) (biUnion_ultraDiscChildren hδ hD_card).symm hψ_in
    (fun u hu ↦ haarLikeWaveletFun_eq_zero_of_notMem hδ μ D j hu)
    (sum_haarLikeWaveletFun_disc hδ hμ D j)
    (fun S₁ hS₁ S₂ hS₂ hne x hx y hy ↦
      dist_eq_ultraDiscDiam_of_mem_children_ne hδ hS₁ hS₂ hne hx hy)
    (fun w hw x hx ↦ hD.dist_out_eq hδ hx hx₀ (Finset.mem_sdiff.mp hw).2)
    (fun w hw x hx ↦ by
      rw [hδ.isFiniteMetricOn.symm]
      exact hD.dist_out_eq hδ hx hx₀ (Finset.mem_sdiff.mp hw).2) v

/-- Under the disc equity condition `∑ w ∈ D.1, μ w = ultraDiscDiam δ D.1`, the eigenvalue
`haarLikeEigenvalue δ μ α D` simplifies to the exact Corollary 3.8 expression
`(∑ w ∈ univ \ D.1, (δ x₀ w) ^ (-α) * μ w) + (∑ w ∈ D.1, μ w) ^ (1 - α)`. -/
theorem weightedParisiOp_haarLikeWavelet_of_equity [Fintype V] [DecidableEq V] {δ : V → V → ℝ}
    (hδ : IsUltrametricOn δ) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (α : ℝ)
    (D : {B : Finset V // B ∈ finiteUltraDiscs δ})
    (j : Fin ((ultraDiscChildren δ D.1).card - 1))
    (hequity : ∑ w ∈ D.1, μ w = ultraDiscDiam δ D.1) {x₀ : V} (hx₀ : x₀ ∈ D.1) (v : V) :
    weightedParisiOp δ μ α (haarLikeWaveletFun δ μ D j) v =
      ((∑ w ∈ Finset.univ \ D.1, (δ x₀ w) ^ (-α) * μ w) + (∑ w ∈ D.1, μ w) ^ (1 - α)) *
        haarLikeWaveletFun δ μ D j v := by
  have hD_card : 2 ≤ D.1.card := (mem_finiteUltraDiscs δ D.1).mp D.2 |>.1
  rw [weightedParisiOp_haarLikeWavelet hδ hμ α D j v, haarLikeEigenvalue_eq_of_mem hδ μ α D hx₀,
    haarLikeWavelet_eigenvalue_eq_of_equity (fun w ↦ δ x₀ w) μ α
      (ultraDiscDiam_pos hδ hD_card) hequity]

end HaarLikeBasis

/-! ### Corollary 3.8 on `L^2(Z, ν)` for the subdominant operator `L_ε` -/

section SubdominantExtensionSpectrum

variable {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ} {ε : ℝ}
variable {Z : VrCluster G w ε → Type*}

/-- The simplified locally ultrametric operator `L_ε` of Corollary 3.8 (`locUltraGraphs.tex`,
lines 978, 1029), obtained from `locallyUltrametricOp` by replacing the quotient metric
`quotientDist G w ε` with its subdominant ultrametric
`subdominantUltrametric (quotientDist G w ε)`. -/
noncomputable def subdominantExtensionOp [DecidableEq (VrCluster G w ε)]
    [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (α : ℝ) (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (f : (Σ C : VrCluster G w ε, Z C) → ℂ) (p : Σ C : VrCluster G w ε, Z C) : ℂ :=
  locallyUltrametricOp (subdominantUltrametric (quotientDist G w ε)) α
    (clusterExtensionMeasure m μ) f p

/-- Explicit equational unfolding of `subdominantExtensionOp`. -/
theorem subdominantExtensionOp_def [DecidableEq (VrCluster G w ε)]
    [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (α : ℝ) (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    (f : (Σ C : VrCluster G w ε, Z C) → ℂ) (p : Σ C : VrCluster G w ε, Z C) :
    subdominantExtensionOp α m μ f p =
      locallyUltrametricOp (subdominantUltrametric (quotientDist G w ε)) α
        (clusterExtensionMeasure m μ) f p := by rfl

private lemma locallyUltrametricOp_clusterConst_ofReal [Fintype (VrCluster G w ε)]
    [DecidableEq (VrCluster G w ε)] [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)]
    (dClust : VrCluster G w ε → VrCluster G w ε → ℝ) (α : ℝ)
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C)) [∀ C, IsProbabilityMeasure (μ C)]
    (hm : ∀ C, 0 ≤ m C) (g : VrCluster G w ε → ℝ) (C : VrCluster G w ε) (x : Z C) :
    locallyUltrametricOp dClust α (clusterExtensionMeasure m μ) (fun q ↦ (g q.1 : ℂ)) ⟨C, x⟩ =
      (weightedParisiOp dClust m α g C : ℂ) := by
  rw [locallyUltrametricOp_clusterConst_eq dClust α m μ hm (g := fun C' ↦ (g C' : ℂ))
    (fun _ _ ↦ rfl) C x, weightedParisiOp_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ C)]
  simp only [sub_self, mul_zero, zero_add, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun C' hC' ↦ ?_
  rw [distPowerKernel_of_ne dClust α (Finset.ne_of_mem_erase hC').symm]; push_cast; ring

/-- **Corollary 3.8** (`locUltraGraphs.tex`, lines 1028–1079): on `MeasureTheory.Lp ℂ 2 ν` for the
disjoint-union equity extension `(Z, ν)` over the Vietoris–Rips clusters of a finite connected
positively weighted graph `(G, w)`, there is a complete `HilbertBasis` of eigenfunctions of the
subdominant operator `L_ε = subdominantExtensionOp α m μ`, consisting of:
1. the constant function (`Sum.inl none`, eigenvalue `0`);
2. the lifted finite Haar-like wavelets on the non-singleton ultrametric discs of
   `(VrCluster G w ε, δ_ε)` (`Sum.inl (some ⟨D, j⟩)`), with exact eigenvalue
   `haarLikeEigenvalue δ_ε m α D` (simplifying to `+ (∑ C ∈ D.1, m C) ^ (1 - α)` whenever
   `∑ C ∈ D.1, m C = ultraDiscDiam δ_ε D.1`);
3. the intra-cluster scaled Michon/Kozyrev ultrametric wavelets (`Sum.inr ⟨C, v, j⟩`), with exact
   eigenvalue `(∫ y in Bᶜ, (d_{L_ε} ⟨C, x₀⟩ y) ^ (-α) ∂ν) + (ν.real B) ^ (1 - α)`. -/
theorem corollary38_subdominant_spectrum_hilbertBasis
    [Finite V] (hconn : G.Connected) (hw : G.IsPosEdgeWeight w) (α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
    [∀ C, Nonempty (Z C)] [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)]
    [∀ C, MeasurableSpace (Z C)] [∀ C, BorelSpace (Z C)]
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, Measure (Z C))
    [∀ C, IsEquityMeasure (μ C)] (hm : ∀ C, 0 < m C)
    (hcompat : ∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)),
      v.diam = m C * (μ C).real v.disc) :
    let δ_ε := subdominantUltrametric (quotientDist G w ε)
    let ν := clusterExtensionMeasure m μ
    ∃ b : HilbertBasis
        (HaarLikeIndex δ_ε ⊕
          Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1))
        ℂ (Lp ℂ 2 ν),
      ((b (Sum.inl none) : (Σ C, Z C) → ℂ) =ᵐ[ν] (fun q ↦ (haarLikeConstFun m q.1 : ℂ)) ∧
        ∀ p, subdominantExtensionOp α m μ (fun q ↦ (haarLikeConstFun m q.1 : ℂ)) p = 0) ∧
      (∀ (D : {B : Finset (VrCluster G w ε) // B ∈ finiteUltraDiscs δ_ε})
          (j : Fin ((ultraDiscChildren δ_ε D.1).card - 1)),
        let f : (Σ C, Z C) → ℂ := fun q ↦ (haarLikeWaveletFun δ_ε m D j q.1 : ℂ)
        ((b (Sum.inl (some ⟨D, j⟩)) : (Σ C, Z C) → ℂ) =ᵐ[ν] f) ∧
        (∀ p, subdominantExtensionOp α m μ f p = (haarLikeEigenvalue δ_ε m α D : ℂ) * f p) ∧
        (∑ C ∈ D.1, m C = ultraDiscDiam δ_ε D.1 →
          ∀ x₀ ∈ D.1, ∀ p, subdominantExtensionOp α m μ f p =
            (((∑ C ∈ Finset.univ \ D.1, (δ_ε x₀ C) ^ (-α) * m C) +
              (∑ C ∈ D.1, m C) ^ (1 - α) : ℝ) : ℂ) * f p)) ∧
      (∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)) (j : Fin (v.branching - 1)),
        let B : Set (Σ C', Z C') := Sigma.mk C '' v.disc
        let x₀ : Z C := Classical.choose v.disc_nonempty
        ((b (Sum.inr ⟨C, v, j⟩) : (Σ C', Z C') → ℂ) =ᵐ[ν] patchWaveletFun m μ C v j) ∧
        (∀ p, subdominantExtensionOp α m μ (patchWaveletFun m μ C v j) p =
          (((∫ y in Bᶜ, (locallyUltrametricExtensionDist δ_ε ⟨C, x₀⟩ y) ^ (-α) ∂ν) +
            (ν.real B) ^ (1 - α) : ℝ) : ℂ) * patchWaveletFun m μ C v j p)) := by
  dsimp only
  set δ_ε := subdominantUltrametric (quotientDist G w ε)
  set ν := clusterExtensionMeasure m μ
  have : Nonempty (VrCluster G w ε) := ⟨vrClusterMk G w ε hconn.nonempty.some⟩
  have hδ : IsUltrametricOn δ_ε :=
    isUltrametricOn_subdominantUltrametric (isFiniteMetricOn_quotientDist hconn hw ε)
  let e : HaarLikeIndex δ_ε → Lp ℂ 2 ν := fun idx ↦
    patchClusterEmbed m μ (fun C ↦ (haarLikeBasisFun δ_ε m idx C : ℂ))
  have he_orth : Orthonormal ℂ e := by
    classical
    rw [orthonormal_iff_ite]; intro idx₁ idx₂
    rw [inner_patchClusterEmbed_eq m μ (fun C ↦ (hm C).le)]
    have hsum : ∑ C : VrCluster G w ε,
        (m C : ℂ) * star (haarLikeBasisFun δ_ε m idx₁ C : ℂ) *
          (haarLikeBasisFun δ_ε m idx₂ C : ℂ) =
        ((∑ C : VrCluster G w ε,
          m C * haarLikeBasisFun δ_ε m idx₁ C * haarLikeBasisFun δ_ε m idx₂ C : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum]
    rw [hsum, haarLikeBasis_orthonormal hδ hm idx₁ idx₂]; split_ifs <;> simp
  have he_span : Submodule.span ℂ (Set.range e) = patchClusterSubspace m μ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
      rw [SetLike.mem_coe, mem_patchClusterSubspace_iff]
      exact ⟨fun C ↦ (haarLikeBasisFun δ_ε m idx C : ℂ), rfl⟩
    · intro x hx; rw [mem_patchClusterSubspace_iff] at hx; obtain ⟨g, rfl⟩ := hx
      have hdecomp : g = ∑ idx : HaarLikeIndex δ_ε,
          (∑ C : VrCluster G w ε,
            (m C : ℂ) * (haarLikeBasisFun δ_ε m idx C : ℂ) * g C) •
          (fun C : VrCluster G w ε ↦ (haarLikeBasisFun δ_ε m idx C : ℂ)) := by
        ext C; rw [Finset.sum_apply]
        simpa only [Pi.smul_apply, smul_eq_mul] using haarLikeBasis_expand_complex hδ hm g C
      rw [hdecomp, map_sum]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  refine ⟨hilbertBasis_of_patchCluster_orthonormal m μ hm e he_orth he_span, ?_, ?_, ?_⟩
  · refine ⟨?_, fun ⟨C, x⟩ ↦ ?_⟩
    · rw [hilbertBasis_of_patchCluster_orthonormal_inl]; exact coeFn_patchClusterEmbed m μ _
    · rw [subdominantExtensionOp_def,
        locallyUltrametricOp_clusterConst_ofReal δ_ε α m μ (fun C ↦ (hm C).le),
        weightedParisiOp_haarLikeConst, Complex.ofReal_zero]
  · intro D j
    refine ⟨?_, fun ⟨C, x⟩ ↦ ?_, fun heq x₀ hx₀ ⟨C, x⟩ ↦ ?_⟩
    · rw [hilbertBasis_of_patchCluster_orthonormal_inl]; exact coeFn_patchClusterEmbed m μ _
    · rw [subdominantExtensionOp_def,
        locallyUltrametricOp_clusterConst_ofReal δ_ε α m μ (fun C ↦ (hm C).le),
        weightedParisiOp_haarLikeWavelet hδ hm α D j C, Complex.ofReal_mul]
    · rw [subdominantExtensionOp_def,
        locallyUltrametricOp_clusterConst_ofReal δ_ε α m μ (fun C ↦ (hm C).le),
        weightedParisiOp_haarLikeWavelet_of_equity hδ hm α D j heq hx₀ C, Complex.ofReal_mul]
  · intro C v j
    refine ⟨?_, fun p ↦ ?_⟩
    · rw [hilbertBasis_of_patchCluster_orthonormal_inr]; exact coeFn_patchWaveletLp m μ C v j
    · exact locallyUltrametricOp_patchWavelet_eq_of_equity δ_ε α m μ hm C v (hcompat C v) j p

/-! ### Concrete non-vacuity witness for Corollary 3.8 -/

private lemma padicInt_equity_diam_eq_measure (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] (μ₀ : Measure ℤ_[p]) [IsEquityMeasure μ₀]
    (v : MichonVertex ℤ_[p]) : v.diam = μ₀.real v.disc := by
  have hmain : ∀ (k : ℕ) (a : ZMod (p ^ k)),
      μ₀.real (PadicInt.michonVertexEquiv p ⟨k, a⟩).disc = (p : ℝ)⁻¹ ^ k := by
    intro k
    induction k with
    | zero =>
      intro a
      have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      have hdisc : (PadicInt.michonVertexEquiv p ⟨0, a⟩).disc = Set.univ := by
        rw [PadicInt.michonVertexEquiv_disc]
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact @Subsingleton.elim _ hsub _ _
      rw [hdisc, probReal_univ, pow_zero]
    | succ k ih =>
      intro a
      have hchild : PadicInt.michonVertexEquiv p ⟨k + 1, a⟩ ∈
          (PadicInt.michonVertexEquiv p ⟨k, ZMod.cast a⟩).children :=
        PadicInt.mem_children_michonVertexEquiv_iff.mpr ⟨a, rfl, rfl⟩
      rw [IsEquityMeasure.measure_child _ hchild, PadicInt.michonVertexEquiv_branching,
        ih (ZMod.cast a), pow_succ']
  obtain ⟨⟨k, a⟩, rfl⟩ := (PadicInt.michonVertexEquiv p).surjective v
  rw [PadicInt.michonVertexEquiv_diam, hmain k a]

/-- **Non-vacuity witness for Corollary 3.8**: the 2-vertex complete graph `⊤` on `Fin 2` with
edge weight `w u v = if u = v then 0 else 2`, threshold `ε = 0`, 2-adic integer patches
`Z := fun _ ↦ ℤ_[2]`, unit cluster weights `m := fun _ ↦ 1`, and an equity measure `μ₀` on
`ℤ_[2]` simultaneously satisfies every hypothesis of
`corollary38_subdominant_spectrum_hilbertBasis`, has two distinct clusters (`Fintype.card = 2`),
and satisfies both intra-cluster and finite cluster-disc equity compatibility. -/
theorem corollary38_nonvacuity (α : ℝ) :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 2
    ∃ (_ : G.Connected) (_ : G.IsPosEdgeWeight w)
      (_ : Fintype (VrCluster G w 0)) (_ : DecidableEq (VrCluster G w 0))
      (_ : MeasurableSpace ℤ_[2]) (_ : BorelSpace ℤ_[2])
      (μ₀ : Measure ℤ_[2]) (_ : IsEquityMeasure μ₀),
      Fintype.card (VrCluster G w 0) = 2 ∧
      (∀ (_ : VrCluster G w 0) (v : MichonVertex ℤ_[2]), v.diam = (1 : ℝ) * μ₀.real v.disc) ∧
      (∀ D : {B : Finset (VrCluster G w 0) //
          B ∈ finiteUltraDiscs (subdominantUltrametric (quotientDist G w 0))},
        ∑ _C ∈ D.1, (1 : ℝ) =
          ultraDiscDiam (subdominantUltrametric (quotientDist G w 0)) D.1) ∧
      Nonempty (HilbertBasis
        (HaarLikeIndex (subdominantUltrametric (quotientDist G w 0)) ⊕
          Σ (_ : VrCluster G w 0) (v : MichonVertex ℤ_[2]), Fin (v.branching - 1))
        ℂ (Lp ℂ 2 (clusterExtensionMeasure (Z := fun _ : VrCluster G w 0 ↦ ℤ_[2])
          (fun _ ↦ 1) (fun _ ↦ μ₀)))) := by
  classical
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 2
  have hconn : G.Connected := SimpleGraph.connected_top
  have hw : G.IsPosEdgeWeight w :=
    ⟨fun u v h ↦ by simp [w, (SimpleGraph.top_adj u v).mp h],
     fun u v ↦ by by_cases huv : u = v <;> simp [w, huv, eq_comm]⟩
  let _ : Fintype (VrCluster G w 0) := Fintype.ofFinite (VrCluster G w 0)
  let _ : DecidableEq (VrCluster G w 0) := Classical.decEq _
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
  obtain ⟨μ₀, hμ₀⟩ := MeasureTheory.exists_isEquityMeasure ℤ_[2]
  have hd := isFiniteMetricOn_weightedDist hconn hw
  have hvr_bot : vietorisRipsGraph (G.weightedDist w) 0 = ⊥ := by
    ext u v; simp only [vietorisRipsGraph_adj_of_symm hd.symm, SimpleGraph.bot_adj, iff_false,
      not_and, not_le]
    exact fun huv ↦ hd.pos_of_ne huv
  let eqv : Fin 2 ≃ VrCluster G w 0 := Equiv.ofBijective (vrClusterMk G w 0)
    ⟨fun u v h ↦ by rw [vrClusterMk_eq_iff, hvr_bot, SimpleGraph.reachable_bot] at h; exact h,
     SimpleGraph.ConnectedComponent.ind fun u ↦ ⟨u, rfl⟩⟩
  have hcard : Fintype.card (VrCluster G w 0) = 2 := by
    rw [← Fintype.card_congr eqv, Fintype.card_fin]
  have hcompat : ∀ (C : VrCluster G w 0) (v : MichonVertex ℤ_[2]),
      v.diam = (1 : ℝ) * μ₀.real v.disc := fun _ v ↦ by
    rw [one_mul]; exact padicInt_equity_diam_eq_measure 2 μ₀ v
  have hsupp_eq : ∀ u : Fin 2, (eqv u).supp = {u} := fun u ↦ by
    ext v; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    change vrClusterMk G w 0 v = eqv u ↔ v = u
    rw [show vrClusterMk G w 0 v = eqv v from rfl, eqv.injective.eq_iff]
  have hq_adj : ∀ {C₁ C₂ : VrCluster G w 0}, C₁ ≠ C₂ → (quotientGraph G w 0).Adj C₁ C₂ := by
    intro C₁ C₂ hne; obtain ⟨u₁, rfl⟩ := eqv.surjective C₁; obtain ⟨u₂, rfl⟩ := eqv.surjective C₂
    rw [quotientGraph_adj]
    exact ⟨hne, u₁, by simp [hsupp_eq], u₂, by simp [hsupp_eq],
      (SimpleGraph.top_adj u₁ u₂).mpr fun h ↦ hne (congrArg eqv h)⟩
  have hq_wt : ∀ {C₁ C₂ : VrCluster G w 0}, C₁ ≠ C₂ → quotientEdgeWeight G w 0 C₁ C₂ = 2 := by
    intro C₁ C₂ hne; obtain ⟨u₁, rfl⟩ := eqv.surjective C₁; obtain ⟨u₂, rfl⟩ := eqv.surjective C₂
    have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg eqv h)
    simp only [quotientEdgeWeight_def, hq_adj hne, ↓reduceIte, hsupp_eq, Set.mem_singleton_iff,
      exists_eq_left]
    rw [show {r : ℝ | G.Adj u₁ u₂ ∧ w u₁ u₂ = r} = {2} by
      ext r; simp [G, w, hu, eq_comm], csInf_singleton]
  have hq_dist_ne : ∀ {C₁ C₂ : VrCluster G w 0}, C₁ ≠ C₂ → quotientDist G w 0 C₁ C₂ = 2 := by
    intro C₁ C₂ hne
    have hqw := isPosEdgeWeight_quotientEdgeWeight hw 0
    refine le_antisymm ?_ ?_
    · rw [quotientDist_def, ← hq_wt hne]
      exact SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ (hqw.1 _ _ h).le) (hq_adj hne)
    · rw [quotientDist_def, SimpleGraph.weightedDist_def]
      refine le_csInf ⟨_, SimpleGraph.Walk.cons (hq_adj hne) .nil, rfl⟩ ?_
      rintro _ ⟨p, rfl⟩
      cases p with
      | nil => exact absurd rfl hne
      | @cons a b c hadj q =>
        have hqnn := SimpleGraph.Walk.weight_nonneg (fun _ _ h ↦ (hqw.1 _ _ h).le) q
        rw [SimpleGraph.Walk.weight_cons, hq_wt hadj.ne]; linarith
  have hdist_two : ∀ C₁ C₂ : VrCluster G w 0, C₁ ≠ C₂ →
      subdominantUltrametric (quotientDist G w 0) C₁ C₂ = 2 := by
    have hdQ := isFiniteMetricOn_quotientDist hconn hw 0
    have hQ_ultra : IsUltrametricOn (quotientDist G w 0) :=
      isUltrametricOn_of_triangle_max hdQ.self (fun _ _ h ↦ hdQ.pos_of_ne h) hdQ.symm
        fun C₁ C₂ C₃ ↦ by
          by_cases h13 : C₁ = C₃
          · subst h13; rw [hdQ.self]; exact le_max_of_le_left (hdQ.nonneg _ _)
          · by_cases h12 : C₁ = C₂
            · subst h12; exact le_max_right _ _
            · rw [hq_dist_ne h13, hq_dist_ne h12]; exact le_max_left _ _
    intro C₁ C₂ hne
    rw [(subdominantUltrametric_eq_self_iff_isUltrametricOn hdQ).mpr hQ_ultra, hq_dist_ne hne]
  have hdisc_eq : ∀ D : {B : Finset (VrCluster G w 0) //
      B ∈ finiteUltraDiscs (subdominantUltrametric (quotientDist G w 0))},
      ∑ _C ∈ D.1, (1 : ℝ) =
        ultraDiscDiam (subdominantUltrametric (quotientDist G w 0)) D.1 := fun D ↦ by
    have hD2 : 2 ≤ D.1.card := (mem_finiteUltraDiscs _ D.1).mp D.2 |>.1
    have hD_univ : D.1 = Finset.univ := Finset.eq_univ_of_card D.1 (by
      have := Finset.card_le_univ D.1; omega)
    have hsum : ∑ _C ∈ D.1, (1 : ℝ) = 2 := by
      rw [hD_univ, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]; norm_num
    have hne : D.1.Nonempty := Finset.card_pos.mp (by omega)
    rw [hsum]; simp only [ultraDiscDiam, hne, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · obtain ⟨C₁, hC₁, C₂, hC₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < D.1.card)
      rw [← hdist_two C₁ C₂ hne12]
      exact Finset.le_sup' (f := fun p : VrCluster G w 0 × VrCluster G w 0 ↦
        subdominantUltrametric (quotientDist G w 0) p.1 p.2)
        (Finset.mk_mem_product hC₁ hC₂)
    · refine (Finset.sup'_le_iff (H := hne.product hne)
        (f := fun p : VrCluster G w 0 × VrCluster G w 0 ↦
          subdominantUltrametric (quotientDist G w 0) p.1 p.2)).mpr fun ⟨C₁, C₂⟩ _ ↦ ?_
      by_cases h12 : C₁ = C₂
      · subst h12; rw [subdominantUltrametric_self]; norm_num
      · rw [hdist_two C₁ C₂ h12]
  obtain ⟨b, -⟩ := corollary38_subdominant_spectrum_hilbertBasis hconn hw α
    (Z := fun _ : VrCluster G w 0 ↦ ℤ_[2]) (fun _ ↦ 1) (fun _ ↦ μ₀)
    (fun _ ↦ zero_lt_one) hcompat
  exact ⟨hconn, hw, inferInstance, inferInstance, inferInstance, inferInstance, μ₀, hμ₀,
    hcard, hcompat, hdisc_eq, ⟨b⟩⟩

end SubdominantExtensionSpectrum

end Papers.arxiv_2412_20591
