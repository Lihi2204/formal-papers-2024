module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis, Matthias
   Wellershoff, "Stability of sorting based embeddings", arXiv:2410.05446,
   https://arxiv.org/abs/2410.05446. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05446.Setup
public import Papers.arxiv_2410_05446.Combinatorics

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Local Lower Lipschitz Vanishing, Base Case, and Span Obstruction

This module formalizes the local lower Lipschitz characterization, the base case, and the
span-obstruction lemma for sorting-based embeddings from Section 4 of Balan, Tsoukanis, and
Wellershoff, *Stability of sorting based embeddings* (`arXiv:2410.05446`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2410_05446.LocalLowerLipVanishesOn`,
  `Papers.arxiv_2410_05446.LocalLowerLipVanishesAt`:
  vanishing of the local lower Lipschitz constant along sequences restricted to a subset `S ⊆ V`
  or in the ambient space `V`.
* `Papers.arxiv_2410_05446.satisfiesBiLipschitz_iff_exists_lower_bound`:
  characterization of `SatisfiesBiLipschitz G (sortEmbedding e α Φ)` solely via a global orbital
  lower Lipschitz constant, using `norm_sortEmbedding_sub_le`.
* `Papers.arxiv_2410_05446.sortEmbedding_eq_of_tendsto_ratio_zero`:
  limit equality criterion showing that bounded converging sequences with embedding-to-orbital
  distance ratio tending to `0` agree under `sortEmbedding` in the limit.
* `Papers.arxiv_2410_05446.exists_pos_mul_lt_hyperplaneDist`:
  existence of a positive scale `δ > 0` keeping `t * m < hyperplaneDist x` for all `t ∈ (0, δ)`.
* `Papers.arxiv_2410_05446.exists_localLowerLipVanishesAt_of_not_lower_lipschitz`:
  base case showing that an orbit-separating sorting embedding that fails `SatisfiesBiLipschitz`
  has vanishing local lower Lipschitz constant at some unit vector `z₁`.
* `Papers.arxiv_2410_05446.exists_not_orbitRel_sortEmbedding_eq_at_sum`,
  `Papers.arxiv_2410_05446.not_separatesOrbits_of_localLowerLipVanishesOn_span`:
  span obstruction showing that under the nested hyperplane-distance separation hypothesis,
  vanishing of the local lower Lipschitz constant on `span (range f)` at `∑ j, f j` yields a
  point outside the orbit of `∑ j, f j` with the same embedding value, preventing orbit separation.

## Source correspondence

Read against `main.tex` (`arXiv:2410.05446`):

* `\label{lem:base_case:sec:D}`: `exists_localLowerLipVanishesAt_of_not_lower_lipschitz`.
* `\label{lem:proofofmaintheorem}`: `exists_not_orbitRel_sortEmbedding_eq_at_sum`,
  `not_separatesOrbits_of_localLowerLipVanishesOn_span`.

## Formalization Notes

None for the statements formalized in this module; the span obstruction uses the stability lemma
`sortingPerms_linearCombo_eq` from `Papers.arxiv_2410_05446.Combinatorics`.
-/

@[expose] public section

open scoped InnerProductSpace NNReal Topology
open Filter Finset Function PaperLib

namespace Papers.arxiv_2410_05446

/-! ### Local Lower Lipschitz Vanishing and Lower-Bound Equivalence -/

section LocalLowerLip

variable {G V : Type*} {M N D : ℕ}

/-- The local lower Lipschitz constant of `sortEmbedding e α Φ` vanishes on `S ⊆ V` at `z : V` if
there exist sequences `v w : ℕ → V` in `S` with `¬ orbitRel G V (v i) (w i)` converging to `z`
whose embedding-to-orbital-distance ratios converge to `0`. -/
def LocalLowerLipVanishesOn [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (S : Set V) (z : V) : Prop :=
  ∃ v w : ℕ → V, (∀ i, v i ∈ S ∧ w i ∈ S) ∧
    (∀ i, ¬ MulAction.orbitRel G V (v i) (w i)) ∧
    Tendsto v atTop (𝓝 z) ∧ Tendsto w atTop (𝓝 z) ∧
    Tendsto (fun i ↦
      ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
          (Quotient.mk (MulAction.orbitRel G V) (w i))) atTop (𝓝 0)

/-- Definitional unfolding of `LocalLowerLipVanishesOn`. -/
theorem localLowerLipVanishesOn_def [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (S : Set V) (z : V) :
    LocalLowerLipVanishesOn e α Φ S z =
      (∃ v w : ℕ → V, (∀ i, v i ∈ S ∧ w i ∈ S) ∧
        (∀ i, ¬ MulAction.orbitRel G V (v i) (w i)) ∧
        Tendsto v atTop (𝓝 z) ∧ Tendsto w atTop (𝓝 z) ∧
        Tendsto (fun i ↦
          ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
              (Quotient.mk (MulAction.orbitRel G V) (w i))) atTop (𝓝 0)) := rfl

/-- Existential characterization of `LocalLowerLipVanishesOn`. -/
theorem localLowerLipVanishesOn_iff [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (S : Set V) (z : V) :
    LocalLowerLipVanishesOn e α Φ S z ↔
      ∃ v w : ℕ → V, (∀ i, v i ∈ S ∧ w i ∈ S) ∧
        (∀ i, ¬ MulAction.orbitRel G V (v i) (w i)) ∧
        Tendsto v atTop (𝓝 z) ∧ Tendsto w atTop (𝓝 z) ∧
        Tendsto (fun i ↦
          ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
              (Quotient.mk (MulAction.orbitRel G V) (w i))) atTop (𝓝 0) := Iff.rfl

/-- The local lower Lipschitz constant of `sortEmbedding e α Φ` vanishes at `z : V` if it
vanishes on `Set.univ` at `z`. -/
def LocalLowerLipVanishesAt [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (z : V) : Prop :=
  LocalLowerLipVanishesOn e α Φ Set.univ z

/-- Definitional unfolding of `LocalLowerLipVanishesAt`. -/
theorem localLowerLipVanishesAt_def [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (z : V) :
    LocalLowerLipVanishesAt e α Φ z = LocalLowerLipVanishesOn e α Φ Set.univ z := rfl

/-- Existential characterization of `LocalLowerLipVanishesAt` without universal-set membership. -/
theorem localLowerLipVanishesAt_iff [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (z : V) :
    LocalLowerLipVanishesAt e α Φ z ↔
      ∃ v w : ℕ → V, (∀ i, ¬ MulAction.orbitRel G V (v i) (w i)) ∧
        Tendsto v atTop (𝓝 z) ∧ Tendsto w atTop (𝓝 z) ∧
        Tendsto (fun i ↦
          ‖sortEmbedding e α Φ (v i) - sortEmbedding e α Φ (w i)‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v i))
              (Quotient.mk (MulAction.orbitRel G V) (w i))) atTop (𝓝 0) := by
  rw [localLowerLipVanishesAt_def, localLowerLipVanishesOn_iff]
  exact ⟨fun ⟨v, w, _, h⟩ ↦ ⟨v, w, h⟩,
    fun ⟨v, w, h⟩ ↦ ⟨v, w, fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩, h⟩⟩

/-- Since `sortEmbedding e α Φ` is globally Lipschitz with respect to `MulAction.orbitDist`,
`SatisfiesBiLipschitz G (sortEmbedding e α Φ)` holds if and only if a positive lower Lipschitz
constant exists. -/
theorem satisfiesBiLipschitz_iff_exists_lower_bound [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) :
    SatisfiesBiLipschitz G (sortEmbedding e α Φ) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v w : V,
        c * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w) ≤
          ‖sortEmbedding e α Φ v - sortEmbedding e α Φ w‖ := by
  constructor
  · rintro ⟨c, _, hc, _, hbound⟩
    exact ⟨c, hc, fun v w ↦ (hbound v w).1⟩
  · rintro ⟨c, hc, hlow⟩
    refine ⟨c, max c (frobeniusOpNorm α * ‖collectionCoorbits e Φ‖), hc, le_max_left _ _,
      fun v w ↦ ⟨hlow v w, ?_⟩⟩
    exact (norm_sortEmbedding_sub_le e α Φ v w).trans <|
      mul_le_mul_of_nonneg_right (le_max_right _ _) (MulAction.orbitDist_nonneg _ _)

end LocalLowerLip

/-! ### Helper Lemmas -/

section Helpers

private lemma orbitDist_smul_nonneg {G V : Type*} [Group G] [Finite G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    {r : ℝ} (hr : 0 ≤ r) (v w : V) :
    MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (r • v))
        (Quotient.mk (MulAction.orbitRel G V) (r • w)) =
      r * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
        (Quotient.mk (MulAction.orbitRel G V) w) := by
  apply le_antisymm
  · obtain ⟨g, hg⟩ := exists_norm_sub_smul_eq_orbitDist (G := G) v w
    calc
      MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (r • v))
          (Quotient.mk (MulAction.orbitRel G V) (r • w))
        ≤ ‖r • v - g • (r • w)‖ := orbitDist_le_norm_sub_smul g (r • v) (r • w)
      _ = ‖r • (v - g • w)‖ := by rw [← smul_comm r g w, smul_sub]
      _ = r * ‖v - g • w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      _ = r * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
            (Quotient.mk (MulAction.orbitRel G V) w) := by rw [hg]
  · obtain ⟨g, hg⟩ := exists_norm_sub_smul_eq_orbitDist (G := G) (r • v) (r • w)
    calc
      r * MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) v)
          (Quotient.mk (MulAction.orbitRel G V) w)
        ≤ r * ‖v - g • w‖ := mul_le_mul_of_nonneg_left (orbitDist_le_norm_sub_smul g v w) hr
      _ = ‖r • (v - g • w)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      _ = ‖r • v - g • (r • w)‖ := by rw [smul_sub, smul_comm r g w]
      _ = MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (r • v))
            (Quotient.mk (MulAction.orbitRel G V) (r • w)) := hg

private lemma orbitRel_smul_right_iff {G V : Type*} [Group G] [MulAction G V]
    (g : G) (v w : V) :
    MulAction.orbitRel G V v (g • w) ↔ MulAction.orbitRel G V v w := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, by rw [mul_smul, hh]⟩,
    fun ⟨h, hh⟩ ↦ ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul, hh]⟩⟩

private lemma orbitRel_smul_pos_iff {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DistribMulAction G V] [SMulCommClass ℝ G V]
    {r : ℝ} (hr : r ≠ 0) (v w : V) :
    MulAction.orbitRel G V (r • v) (r • w) ↔ MulAction.orbitRel G V v w := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [← smul_comm r g w] at hg
    exact ⟨g, smul_right_injective V hr hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [← smul_comm r g w, hg]⟩

private lemma norm_eq_of_tendsto_const_norm {V : Type*} [NormedAddCommGroup V]
    {s : ℕ → V} {z : V} {R : ℝ} (hs : Tendsto s atTop (𝓝 z)) (hnorm : ∀ n, ‖s n‖ = R) :
    ‖z‖ = R := by
  have hlim : Tendsto (fun n ↦ ‖s n‖) atTop (𝓝 ‖z‖) :=
    continuous_norm.continuousAt.tendsto.comp hs
  rw [show (fun n ↦ ‖s n‖) = fun _ ↦ R from funext hnorm] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- If bounded sequences `v, w : ℕ → V` with `¬ orbitRel G V (v n) (w n)` converge to
`v_lim, w_lim` and `‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖ / orbitDist (v n)
(w n) → 0`, then `sortEmbedding e α Φ v_lim = sortEmbedding e α Φ w_lim`. -/
theorem sortEmbedding_eq_of_tendsto_ratio_zero {G V : Type*} {M N D : ℕ}
    [Group G] [Finite G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DistribMulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {v w : ℕ → V} {v_lim w_lim : V} {C : ℝ}
    (hrel : ∀ n, ¬ MulAction.orbitRel G V (v n) (w n))
    (hdist : ∀ n, MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
      (Quotient.mk (MulAction.orbitRel G V) (w n)) ≤ C)
    (hv : Tendsto v atTop (𝓝 v_lim)) (hw : Tendsto w atTop (𝓝 w_lim))
    (hrat : Tendsto (fun n ↦ ‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖ /
      MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
        (Quotient.mk (MulAction.orbitRel G V) (w n))) atTop (𝓝 0)) :
    sortEmbedding e α Φ v_lim = sortEmbedding e α Φ w_lim := by
  have hdiff_lim : Tendsto (fun n ↦
      ‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖) atTop (𝓝 0) := by
    have hle : ∀ n, ‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖ ≤
        (‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖ /
          MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
            (Quotient.mk (MulAction.orbitRel G V) (w n))) * C := by
      intro n
      have hd_pos : 0 < MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
          (Quotient.mk (MulAction.orbitRel G V) (w n)) :=
        lt_of_le_of_ne (MulAction.orbitDist_nonneg _ _)
          (fun h0 ↦ hrel n (orbitDist_eq_zero_iff.mp h0.symm))
      calc
        ‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖
          = (‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖ /
              MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
                (Quotient.mk (MulAction.orbitRel G V) (w n))) *
              MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v n))
                (Quotient.mk (MulAction.orbitRel G V) (w n)) :=
            (div_mul_cancel₀ _ hd_pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdist n)
            (div_nonneg (norm_nonneg _) (MulAction.orbitDist_nonneg _ _))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
      (by simpa only [zero_mul] using hrat.mul_const C)
  have hγ_lim : Tendsto (fun n ↦ ‖sortEmbedding e α Φ (v n) - sortEmbedding e α Φ (w n)‖)
      atTop (𝓝 ‖sortEmbedding e α Φ v_lim - sortEmbedding e α Φ w_lim‖) :=
    ((continuous_sortEmbedding e α Φ).tendsto v_lim |>.comp hv).sub
      ((continuous_sortEmbedding e α Φ).tendsto w_lim |>.comp hw) |>.norm
  rw [← sub_eq_zero, ← norm_eq_zero]
  exact tendsto_nhds_unique hγ_lim hdiff_lim

private lemma coorbit_ofLp_sum {G V : Type*} {M p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (φ : V) (s : Finset (Fin p)) (f : Fin p → V) :
    (coorbit e φ (∑ j ∈ s, f j)).ofLp = ∑ j ∈ s, (coorbit e φ (f j)).ofLp := by
  rw [map_sum]; ext k; simp [Finset.sum_apply]

private lemma span_orthogonal_repr {V : Type*} {p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin p → V} (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    {z : V} (hz : z ∈ Submodule.span ℝ (Set.range f)) :
    z = ∑ j : Fin p, (⟪z, f j⟫_ℝ / ‖f j‖ ^ 2) • f j := by
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz with ⟨a, rfl⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ⟪∑ i : Fin p, a i • f i, f j⟫_ℝ = a j * ‖f j‖ ^ 2 := by
    rw [sum_inner, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [real_inner_smul_left, hf_ortho hij, mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hinner, mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hf_ne j)))]

private lemma norm_sq_sum_orthogonal {V : Type*} {p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin p → V} (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (a : Fin p → ℝ) :
    ‖∑ j : Fin p, a j • f j‖ ^ 2 = ∑ j : Fin p, a j ^ 2 * ‖f j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, hf_ortho hji.symm, mul_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ i) h),
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- For any `m ≥ 0` and vector `x : Fin M → ℝ`, there exists `δ > 0` such that
`t * m < hyperplaneDist x` for all `t ∈ (0, δ)`. -/
theorem exists_pos_mul_lt_hyperplaneDist {M : ℕ} (m : ℝ) (hm : 0 ≤ m) (x : Fin M → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      ((t * m : ℝ) : WithTop ℝ) < hyperplaneDist x := by
  cases hd : hyperplaneDist x with
  | top => exact ⟨1, zero_lt_one, fun _ _ ↦ WithTop.coe_lt_top _⟩
  | coe d =>
    have hd_pos : 0 < d := WithTop.coe_lt_coe.1 (hd ▸ hyperplaneDist_pos x)
    by_cases hm0 : m = 0
    · exact ⟨1, zero_lt_one, fun t _ ↦ by rw [hm0, mul_zero, WithTop.coe_lt_coe]; exact hd_pos⟩
    · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
      exact ⟨d / m, div_pos hd_pos hm_pos, fun t ht ↦ by
        rw [WithTop.coe_lt_coe]; exact (lt_div_iff₀ hm_pos).mp ht.2⟩

private lemma exists_pos_le_fin {N : ℕ} (a : Fin N → ℝ) (ha : ∀ ℓ, 0 < a ℓ) (b : ℝ) (hb : 0 < b) :
    ∃ R : ℝ, 0 < R ∧ (∀ ℓ : Fin N, R ≤ a ℓ) ∧ R ≤ b := by
  by_cases hN : N = 0
  · subst hN; exact ⟨b, hb, fun ℓ ↦ Fin.elim0 ℓ, le_rfl⟩
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    exact ⟨min b (Finset.univ.inf' Finset.univ_nonempty a),
      lt_min hb ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ℓ _ ↦ ha ℓ),
      fun ℓ ↦ (min_le_right _ _).trans (Finset.inf'_le a (Finset.mem_univ ℓ)),
      min_le_left _ _⟩

end Helpers

/-! ### Base Case -/

section BaseCase

variable {G V : Type*} {M N D : ℕ}

/-- **Base case**: if `sortEmbedding e α Φ` separates orbits and fails `SatisfiesBiLipschitz`,
then there exists a unit vector `z₁ : V` at which the local lower Lipschitz constant vanishes. -/
theorem exists_localLowerLipVanishesAt_of_not_lower_lipschitz
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass ℝ G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V)
    (hsep : SeparatesOrbits G (sortEmbedding e α Φ))
    (hnot : ¬ SatisfiesBiLipschitz G (sortEmbedding e α Φ)) :
    ∃ z₁ : V, ‖z₁‖ = 1 ∧ LocalLowerLipVanishesAt e α Φ z₁ := by
  classical
  have : Finite G := Finite.of_equiv (Fin M) e
  rw [satisfiesBiLipschitz_iff_exists_lower_bound] at hnot
  push Not at hnot
  have hseq : ∀ i : ℕ, ∃ p : V × V,
      ‖sortEmbedding e α Φ p.1 - sortEmbedding e α Φ p.2‖ <
        ((i : ℝ) + 1)⁻¹ *
          MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) p.1)
            (Quotient.mk (MulAction.orbitRel G V) p.2) := by
    intro i
    obtain ⟨v, w, hvw⟩ := hnot ((i : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
    exact ⟨(v, w), hvw⟩
  choose vw hvw using hseq
  let v₀ : ℕ → V := fun i ↦ (vw i).1
  let w₀ : ℕ → V := fun i ↦ (vw i).2
  have hrel₀ : ∀ i, ¬ MulAction.orbitRel G V (v₀ i) (w₀ i) := by
    intro i hrel
    have hd0 : MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₀ i))
        (Quotient.mk (MulAction.orbitRel G V) (w₀ i)) = 0 := orbitDist_eq_zero_iff.mpr hrel
    have hlt := hvw i
    rw [show (vw i).1 = v₀ i from rfl, show (vw i).2 = w₀ i from rfl, hd0, mul_zero] at hlt
    exact (norm_nonneg _).not_gt hlt
  let v₁ : ℕ → V := fun i ↦ if ‖v₀ i‖ ≤ ‖w₀ i‖ then v₀ i else w₀ i
  let w₁ : ℕ → V := fun i ↦ if ‖v₀ i‖ ≤ ‖w₀ i‖ then w₀ i else v₀ i
  have hv₁_le : ∀ i, ‖v₁ i‖ ≤ ‖w₁ i‖ := fun i ↦ by
    dsimp only [v₁, w₁]; split_ifs with h <;> [exact h; exact le_of_not_ge h]
  have hrel₁ : ∀ i, ¬ MulAction.orbitRel G V (v₁ i) (w₁ i) := fun i hrel ↦ by
    dsimp only [v₁, w₁] at hrel; split_ifs at hrel
    · exact hrel₀ i hrel
    · exact hrel₀ i ((MulAction.orbitRel G V).symm hrel)
  have hw₁_pos : ∀ i, 0 < ‖w₁ i‖ := fun i ↦ lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have hw0 : w₁ i = 0 := norm_eq_zero.mp h0.symm
    have hv0 : v₁ i = 0 := norm_eq_zero.mp (le_antisymm ((hv₁_le i).trans h0.symm.le)
      (norm_nonneg _))
    exact hrel₁ i (by rw [hv0, hw0])
  have hrat₁ : ∀ i,
      ‖sortEmbedding e α Φ (v₁ i) - sortEmbedding e α Φ (w₁ i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₁ i))
          (Quotient.mk (MulAction.orbitRel G V) (w₁ i)) < ((i : ℝ) + 1)⁻¹ := by
    intro i
    have hd_pos : 0 < MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₁ i))
        (Quotient.mk (MulAction.orbitRel G V) (w₁ i)) :=
      lt_of_le_of_ne (MulAction.orbitDist_nonneg _ _)
        (fun h0 ↦ hrel₁ i (orbitDist_eq_zero_iff.mp h0.symm))
    rw [div_lt_iff₀ hd_pos]
    dsimp only [v₁, w₁]; split_ifs
    · exact hvw i
    · rw [norm_sub_rev, MulAction.orbitDist_comm]; exact hvw i
  let r : ℕ → ℝ := fun i ↦ ‖w₁ i‖⁻¹
  have hr_pos : ∀ i, 0 < r i := fun i ↦ inv_pos.mpr (hw₁_pos i)
  let v₂ : ℕ → V := fun i ↦ r i • v₁ i
  let w₂ : ℕ → V := fun i ↦ r i • w₁ i
  have hw₂_norm : ∀ i, ‖w₂ i‖ = 1 := fun i ↦ by
    simp only [w₂, r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw₁_pos i))]
    exact inv_mul_cancel₀ (hw₁_pos i).ne'
  have hv₂_norm : ∀ i, ‖v₂ i‖ ≤ 1 := fun i ↦ by
    dsimp only [v₂]
    calc ‖r i • v₁ i‖ = r i * ‖v₁ i‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos i)]
      _ ≤ r i * ‖w₁ i‖ := mul_le_mul_of_nonneg_left (hv₁_le i) (hr_pos i).le
      _ = 1 := inv_mul_cancel₀ (hw₁_pos i).ne'
  have hrel₂ : ∀ i, ¬ MulAction.orbitRel G V (v₂ i) (w₂ i) := fun i ↦ by
    dsimp only [v₂, w₂]; rw [orbitRel_smul_pos_iff (hr_pos i).ne']; exact hrel₁ i
  have hrat₂ : ∀ i,
      ‖sortEmbedding e α Φ (v₂ i) - sortEmbedding e α Φ (w₂ i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₂ i))
          (Quotient.mk (MulAction.orbitRel G V) (w₂ i)) < ((i : ℝ) + 1)⁻¹ := by
    intro i
    dsimp only [v₂, w₂]
    rw [sortEmbedding_smul_nonneg e α Φ (hr_pos i).le,
      sortEmbedding_smul_nonneg e α Φ (hr_pos i).le, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr_pos i), orbitDist_smul_nonneg (hr_pos i).le,
      mul_div_mul_left _ _ (hr_pos i).ne']
    exact hrat₁ i
  obtain ⟨v_lim, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq
    (fun i ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hv₂_norm i)
  obtain ⟨w_lim, _, φ₂, hφ₂_mono, hφ₂_lim⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq
    (fun i ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using (hw₂_norm (φ₁ i)).le)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  let v₃ : ℕ → V := v₂ ∘ φ
  let w₃ : ℕ → V := w₂ ∘ φ
  have hv₃_lim : Tendsto v₃ atTop (𝓝 v_lim) := hφ₁_lim.comp hφ₂_mono.tendsto_atTop
  have hw_lim_norm : ‖w_lim‖ = 1 :=
    norm_eq_of_tendsto_const_norm hφ₂_lim (fun n ↦ hw₂_norm (φ n))
  have hrat₃_lim : Tendsto (fun i ↦
      ‖sortEmbedding e α Φ (v₃ i) - sortEmbedding e α Φ (w₃ i)‖ /
        MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₃ i))
          (Quotient.mk (MulAction.orbitRel G V) (w₃ i))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ div_nonneg (norm_nonneg _) (MulAction.orbitDist_nonneg _ _))
      (fun i ↦ (hrat₂ (φ i)).le)
      (by
        simpa only [φ, Function.comp_def, one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (hφ₁_mono.comp hφ₂_mono).tendsto_atTop)
  have hdist₃ : ∀ i, MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₃ i))
      (Quotient.mk (MulAction.orbitRel G V) (w₃ i)) ≤ 2 := fun i ↦ by
    calc MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v₃ i))
          (Quotient.mk (MulAction.orbitRel G V) (w₃ i))
        ≤ ‖v₃ i - w₃ i‖ := orbitDist_le_norm_sub _ _
      _ ≤ ‖v₃ i‖ + ‖w₃ i‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hv₂_norm (φ i)) (hw₂_norm (φ i)).le
      _ = 2 := by norm_num
  have hγ_eq : sortEmbedding e α Φ v_lim = sortEmbedding e α Φ w_lim :=
    sortEmbedding_eq_of_tendsto_ratio_zero e α Φ (fun i ↦ hrel₂ (φ i)) hdist₃
      hv₃_lim hφ₂_lim hrat₃_lim
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (hsep v_lim w_lim hγ_eq)
  refine ⟨v_lim, ?_, ?_⟩
  · rw [← hg, norm_smul_of_isIsometricSMul, hw_lim_norm]
  · rw [localLowerLipVanishesAt_iff]
    refine ⟨v₃, fun i ↦ g • w₃ i, fun i ↦ ?_, hv₃_lim, ?_, ?_⟩
    · rw [orbitRel_smul_right_iff]; exact hrel₂ (φ i)
    · simpa only [hg, w₃, φ, Function.comp_def] using
        (isometry_smul V g).continuous.tendsto w_lim |>.comp hφ₂_lim
    · simpa only [sortEmbedding_smul, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)]
        using hrat₃_lim

end BaseCase

/-! ### Span Obstruction Lemma -/

section SpanLemma

variable {G V : Type*} {M N D : ℕ}

private noncomputable def signedPermCoorbits {G V : Type*} {M N D : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) (σ : Fin N → Equiv.Perm (Fin M)) :
    V →ₗ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun v := α (Matrix.of fun k ℓ ↦ permAct (σ ℓ) (coorbit e (Φ ℓ) v).ofLp k)
  map_add' u v := by
    rw [← map_add]; congr 1; ext k ℓ; simp [permAct_apply, coorbit_apply]
  map_smul' r v := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext k ℓ; simp [permAct_apply, coorbit_apply]

private lemma sortEmbedding_eq_signedPermCoorbits {G V : Type*} {M N D : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {σ : Fin N → Equiv.Perm (Fin M)} {v : V}
    (hσ : ∀ ℓ : Fin N, σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) v).ofLp) :
    sortEmbedding e α Φ v = signedPermCoorbits e α Φ σ v := by
  rw [sortEmbedding_def]
  change α (sortedCoorbits e Φ v) =
    α (Matrix.of fun k ℓ ↦ permAct (σ ℓ) (coorbit e (Φ ℓ) v).ofLp k)
  congr 1
  ext k ℓ
  rw [sortedCoorbits_apply, Matrix.of_apply, ← mem_sortingPerms_iff.mp (hσ ℓ)]

/-- **Span obstruction (non-injectivity at the base point)**: under the nested
hyperplane-distance separation hypothesis, if the local lower Lipschitz constant of
`sortEmbedding e α Φ` restricted to `span (range f)` vanishes at `∑ j, f j`, then there exists
`w : V` outside the `G`-orbit of `∑ j, f j` with the same `sortEmbedding` image. -/
theorem exists_not_orbitRel_sortEmbedding_eq_at_sum
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {p : ℕ} (hp : p ≤ Module.finrank ℝ V) (f : Fin p → V)
    (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (h_nest : ∀ (ℓ : Fin N) ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (coorbit e (Φ ℓ) (f k)).ofLp : ℝ) : WithTop ℝ) <
        hyperplaneDist (∑ j ∈ Finset.Iio k, (coorbit e (Φ ℓ) (f j)).ofLp))
    (hvan : LocalLowerLipVanishesOn e α Φ (Submodule.span ℝ (Set.range f) : Set V)
      (∑ j, f j)) :
    ∃ w : V, ¬ MulAction.orbitRel G V (∑ j, f j) w ∧
      sortEmbedding e α Φ (∑ j, f j) = sortEmbedding e α Φ w := by
  classical
  have : Finite G := Finite.of_equiv (Fin M) e
  set f_sum : V := ∑ j : Fin p, f j
  obtain ⟨v, w, hmem, hrel, hv_lim, hw_lim, hrat_lim⟩ :=
    (localLowerLipVanishesOn_iff e α Φ _ _).mp hvan
  let c : ℕ → Fin p → ℝ := fun i j ↦ ⟪v i, f j⟫_ℝ / ‖f j‖ ^ 2
  let d : ℕ → Fin p → ℝ := fun i j ↦ ⟪w i, f j⟫_ℝ / ‖f j‖ ^ 2
  have hv_repr : ∀ i, v i = ∑ j : Fin p, c i j • f j := fun i ↦
    span_orthogonal_repr hf_ne hf_ortho (hmem i).1
  have hw_repr : ∀ i, w i = ∑ j : Fin p, d i j • f j := fun i ↦
    span_orthogonal_repr hf_ne hf_ortho (hmem i).2
  have hsort_ev : ∀ᶠ i in atTop, ∀ ℓ : Fin N,
      sortingPerms (coorbit e (Φ ℓ) (v i)).ofLp =
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp ∧
      sortingPerms (coorbit e (Φ ℓ) (w i)).ofLp =
        sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp := by
    rw [eventually_all]
    intro ℓ
    let x : Fin p → Fin M → ℝ := fun j ↦ (coorbit e (Φ ℓ) (f j)).ofLp
    have hx_sum : ∑ j : Fin p, x j = (coorbit e (Φ ℓ) f_sum).ofLp :=
      (coorbit_ofLp_sum e (Φ ℓ) Finset.univ f).symm
    have hcoeff_bound : ∀ (a : ℕ → Fin p → ℝ) (z : ℕ → V),
        (∀ i, z i = ∑ j : Fin p, a i j • f j) → Tendsto z atTop (𝓝 f_sum) →
        ∀ᶠ i in atTop,
          ((minMaxDiff (∑ j : Fin p, (a i j - 1) • x j) : ℝ) : WithTop ℝ) ≤
            ((1 / 2 : ℝ) : WithTop ℝ) * hyperplaneDist (∑ j : Fin p, x j) := by
      intro a z hz_repr hz_lim
      have h_le : ∀ i, minMaxDiff (∑ j : Fin p, (a i j - 1) • x j) ≤
          √2 * ‖coorbit e (Φ ℓ)‖ * √(Module.finrank ℝ V) * ‖z i - f_sum‖ := by
        intro i
        have hvec_eq : WithLp.toLp 2 (∑ j : Fin p, (a i j - 1) • x j) =
            ∑ j : Fin p, (a i j - 1) • coorbit e (Φ ℓ) (f j) := by
          ext k; simp [x, Finset.sum_apply]
        have hcs : ∑ j : Fin p, |a i j - 1| * ‖f j‖ ≤
            √(Module.finrank ℝ V) * ‖z i - f_sum‖ := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p)))
            (f := fun j ↦ |a i j - 1| * ‖f j‖)
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          have h2 : ∑ j : Fin p, (|a i j - 1| * ‖f j‖) ^ 2 = ‖z i - f_sum‖ ^ 2 := by
            have hdiff : z i - f_sum = ∑ j : Fin p, (a i j - 1) • f j := by
              rw [hz_repr i]
              dsimp only [f_sum]
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, one_smul]
            rw [hdiff, norm_sq_sum_orthogonal hf_ortho]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]
          have hsq : (∑ j : Fin p, |a i j - 1| * ‖f j‖) ^ 2 ≤
              (√(Module.finrank ℝ V) * ‖z i - f_sum‖) ^ 2 := calc
            (∑ j : Fin p, |a i j - 1| * ‖f j‖) ^ 2
              ≤ (p : ℝ) * ∑ j : Fin p, (|a i j - 1| * ‖f j‖) ^ 2 := h1
            _ = (p : ℝ) * ‖z i - f_sum‖ ^ 2 := by rw [h2]
            _ ≤ (Module.finrank ℝ V : ℝ) * ‖z i - f_sum‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (sq_nonneg _)
            _ = (√(Module.finrank ℝ V) * ‖z i - f_sum‖) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
            (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq
        calc minMaxDiff (∑ j : Fin p, (a i j - 1) • x j)
            ≤ √2 * ‖WithLp.toLp 2 (∑ j : Fin p, (a i j - 1) • x j)‖ :=
              minMaxDiff_le_sqrt_two_mul_norm _
          _ = √2 * ‖∑ j : Fin p, (a i j - 1) • coorbit e (Φ ℓ) (f j)‖ := by rw [hvec_eq]
          _ ≤ √2 * ∑ j : Fin p, ‖(a i j - 1) • coorbit e (Φ ℓ) (f j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg 2)
          _ ≤ √2 * ∑ j : Fin p, |a i j - 1| * (‖coorbit e (Φ ℓ)‖ * ‖f j‖) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                (Real.sqrt_nonneg 2)
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
          _ = √2 * ‖coorbit e (Φ ℓ)‖ * ∑ j : Fin p, |a i j - 1| * ‖f j‖ := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ √2 * ‖coorbit e (Φ ℓ)‖ * (√(Module.finrank ℝ V) * ‖z i - f_sum‖) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))
          _ = √2 * ‖coorbit e (Φ ℓ)‖ * √(Module.finrank ℝ V) * ‖z i - f_sum‖ := by ring
      have h_tendsto : Tendsto (fun i ↦ minMaxDiff (∑ j : Fin p, (a i j - 1) • x j))
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ minMaxDiff_nonneg _) h_le
          (by simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hz_lim))
      cases hd : hyperplaneDist (∑ j : Fin p, x j) with
      | top =>
        rw [WithTop.mul_top (WithTop.coe_ne_zero.2 (by norm_num))]
        exact Eventually.of_forall fun _ ↦ le_top
      | coe r =>
        have hr_pos : 0 < r := WithTop.coe_lt_coe.1 (hd ▸ hyperplaneDist_pos _)
        have h_ev := (tendsto_order.1 h_tendsto).2 ((1 / 2 : ℝ) * r) (by positivity)
        exact h_ev.mono fun i hi ↦ by rw [← WithTop.coe_mul, WithTop.coe_le_coe]; exact hi.le
    refine ((hcoeff_bound c v hv_repr hv_lim).and (hcoeff_bound d w hw_repr hw_lim)).mono
      fun i ⟨hc, hd⟩ ↦ ?_
    have hv_eq : ∑ j : Fin p, c i j • x j = (coorbit e (Φ ℓ) (v i)).ofLp := by
      rw [hv_repr i, coorbit_ofLp_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ext k; simp [x]
    have hw_eq : ∑ j : Fin p, d i j • x j = (coorbit e (Φ ℓ) (w i)).ofLp := by
      rw [hw_repr i, coorbit_ofLp_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ext k; simp [x]
    have hv_perm := sortingPerms_linearCombo_eq ⟨by norm_num, by norm_num⟩ (h_nest ℓ) hc
    have hw_perm := sortingPerms_linearCombo_eq ⟨by norm_num, by norm_num⟩ (h_nest ℓ) hd
    rw [hx_sum, hv_eq] at hv_perm; rw [hx_sum, hw_eq] at hw_perm
    exact ⟨hv_perm.symm, hw_perm.symm⟩
  obtain ⟨I, hI⟩ := eventually_atTop.mp hsort_ev
  have hv_ne_w : ∀ i, v i ≠ w i := fun i hvw ↦ hrel i (by rw [hvw])
  let useq : ℕ → V := fun i ↦ ‖v i - w i‖⁻¹ • (v i - w i)
  have huseq_norm : ∀ i, ‖useq i‖ = 1 := fun i ↦ by
    have hpos : 0 < ‖v i - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_w i))
    simp only [useq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨u, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : V) 1).tendsto_subseq
    (fun i ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using (huseq_norm i).le)
  have hu_norm : ‖u‖ = 1 := norm_eq_of_tendsto_const_norm hφ_lim (fun n ↦ huseq_norm (φ n))
  have hTu_zero : ∀ σ : Fin N → Equiv.Perm (Fin M),
      (∀ ℓ : Fin N, σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp) →
      signedPermCoorbits e α Φ σ u = 0 := by
    intro σ hσ
    let T := (signedPermCoorbits e α Φ σ).toContinuousLinearMap
    have hT_lim : Tendsto (fun n ↦ ‖T (useq (φ n))‖) atTop (𝓝 ‖T u‖) :=
      continuous_norm.continuousAt.tendsto.comp (T.continuous.tendsto u |>.comp hφ_lim)
    have h_ev_le : ∀ᶠ n in atTop,
        ‖T (useq (φ n))‖ ≤
          ‖sortEmbedding e α Φ (v (φ n)) - sortEmbedding e α Φ (w (φ n))‖ /
            MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v (φ n)))
              (Quotient.mk (MulAction.orbitRel G V) (w (φ n))) := by
      refine eventually_atTop.mpr ⟨I, fun n hn ↦ ?_⟩
      have hφI : I ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hv_mem : ∀ ℓ, σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) (v (φ n))).ofLp := fun ℓ ↦
        (hI (φ n) hφI ℓ).1.symm ▸ hσ ℓ
      have hw_mem : ∀ ℓ, σ ℓ ∈ sortingPerms (coorbit e (Φ ℓ) (w (φ n))).ofLp := fun ℓ ↦
        (hI (φ n) hφI ℓ).2.symm ▸ hσ ℓ
      have hT_sub : T (v (φ n) - w (φ n)) =
          sortEmbedding e α Φ (v (φ n)) - sortEmbedding e α Φ (w (φ n)) := by
        change (signedPermCoorbits e α Φ σ) (v (φ n) - w (φ n)) = _
        rw [map_sub, sortEmbedding_eq_signedPermCoorbits e α Φ hv_mem,
          sortEmbedding_eq_signedPermCoorbits e α Φ hw_mem]
      have hnorm_pos : 0 < ‖v (φ n) - w (φ n)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hv_ne_w (φ n)))
      have hd_pos : 0 < MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) (v (φ n)))
          (Quotient.mk (MulAction.orbitRel G V) (w (φ n))) :=
        lt_of_le_of_ne (MulAction.orbitDist_nonneg _ _)
          (fun h0 ↦ hrel (φ n) (orbitDist_eq_zero_iff.mp h0.symm))
      rw [show T (useq (φ n)) = ‖v (φ n) - w (φ n)‖⁻¹ • T (v (φ n) - w (φ n)) from
        map_smul T _ _, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_eq_div, hT_sub]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd_pos (orbitDist_le_norm_sub _ _)
    have hT0 : ‖T u‖ ≤ 0 := le_of_tendsto_of_tendsto hT_lim
      (hrat_lim.comp hφ_mono.tendsto_atTop) h_ev_le
    exact norm_eq_zero.mp (le_antisymm hT0 (norm_nonneg _))
  have hδ : ∀ ℓ : Fin N, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      ((minMaxDiff (coorbit e (Φ ℓ) (t • u)).ofLp : ℝ) : WithTop ℝ) <
        hyperplaneDist (coorbit e (Φ ℓ) f_sum).ofLp := fun ℓ ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_mul_lt_hyperplaneDist
      (minMaxDiff (coorbit e (Φ ℓ) u).ofLp) (minMaxDiff_nonneg _) (coorbit e (Φ ℓ) f_sum).ofLp
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hsm : (coorbit e (Φ ℓ) (t • u)).ofLp = t • (coorbit e (Φ ℓ) u).ofLp := by ext k; simp
    rw [hsm, minMaxDiff_smul, abs_of_pos ht.1]; exact hδ t ht
  choose δ hδ_pos hδ_lt using hδ
  obtain ⟨ε₀, hε₀_pos, hε₀_le, _⟩ := exists_pos_le_fin δ hδ_pos 1 zero_lt_one
  obtain ⟨ε', hε'_mem, hε'_not⟩ :
      ∃ ε' ∈ Set.Ioo (0 : ℝ) ε₀, ¬ MulAction.orbitRel G V f_sum (f_sum + ε' • u) := by
    by_contra h_all
    push Not at h_all
    let seq : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo (0 : ℝ) ε₀ := fun n ↦
      ⟨div_pos hε₀_pos (by positivity),
        div_lt_self hε₀_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
      have hinv : ((m : ℝ) + 2)⁻¹ = ((n : ℝ) + 2)⁻¹ :=
        mul_left_cancel₀ hε₀_pos.ne' (by simpa only [seq, div_eq_mul_inv] using hmn)
      have hcast : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_inj.mp hinv
      exact Nat.cast_injective (R := ℝ) (by linarith)
    have hg_ex : ∀ n : ℕ, ∃ g : G, g • f_sum = f_sum + seq n • u := fun n ↦
      MulAction.orbitRel_apply.mp ((MulAction.orbitRel G V).symm (h_all (seq n) (hseq_mem n)))
    choose g hg using hg_ex
    obtain ⟨m, n, hmn, hgm⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hsub : seq m • u = seq n • u := by
      have h1 := hg m; have h2 := hg n; rw [hgm] at h1; exact add_left_cancel (h1.symm.trans h2)
    have h0 : (seq m - seq n) • u = 0 := by rw [sub_smul, hsub, sub_self]
    rcases smul_eq_zero.mp h0 with h | hu0
    · exact hmn (hseq_inj (sub_eq_zero.mp h))
    · exact absurd (hu0 ▸ norm_zero : (‖u‖ : ℝ) = 0) (hu_norm ▸ one_ne_zero)
  choose σ' hσ' using fun ℓ : Fin N ↦ sortingPerms_nonempty (coorbit e (Φ ℓ) (f_sum + ε' • u)).ofLp
  have hσ'_sub : ∀ ℓ : Fin N, σ' ℓ ∈ sortingPerms (coorbit e (Φ ℓ) f_sum).ofLp := fun ℓ ↦ by
    have hlt := hδ_lt ℓ ε' ⟨hε'_mem.1, hε'_mem.2.trans_le (hε₀_le ℓ)⟩
    have hadd : (coorbit e (Φ ℓ) (f_sum + ε' • u)).ofLp =
        (coorbit e (Φ ℓ) f_sum).ofLp + (coorbit e (Φ ℓ) (ε' • u)).ofLp := by ext k; simp
    have hσ'_ℓ := hσ' ℓ; rw [hadd] at hσ'_ℓ; exact sortingPerms_add_subset hlt hσ'_ℓ
  have hemb_eq : sortEmbedding e α Φ (f_sum + ε' • u) = sortEmbedding e α Φ f_sum := by
    rw [sortEmbedding_eq_signedPermCoorbits e α Φ hσ',
      sortEmbedding_eq_signedPermCoorbits e α Φ hσ'_sub,
      map_add, map_smul, hTu_zero σ' hσ'_sub, smul_zero, add_zero]
  exact ⟨f_sum + ε' • u, hε'_not, hemb_eq.symm⟩

/-- **Span obstruction**: under the nested hyperplane-distance separation hypothesis, if the local
lower Lipschitz constant of `sortEmbedding e α Φ` restricted to `span (range f)` vanishes at
`∑ j, f j`, then `sortEmbedding e α Φ` fails to separate orbits. -/
theorem not_separatesOrbits_of_localLowerLipVanishesOn_span
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [IsIsometricSMul G V]
    (e : Fin M ≃ G) (α : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
    (Φ : Fin N → V) {p : ℕ} (hp : p ≤ Module.finrank ℝ V) (f : Fin p → V)
    (hf_ne : ∀ j, f j ≠ 0)
    (hf_ortho : ∀ ⦃i j : Fin p⦄, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    (h_nest : ∀ (ℓ : Fin N) ⦃k : Fin p⦄, 0 < k.val →
      ((minMaxDiff (coorbit e (Φ ℓ) (f k)).ofLp : ℝ) : WithTop ℝ) <
        hyperplaneDist (∑ j ∈ Finset.Iio k, (coorbit e (Φ ℓ) (f j)).ofLp))
    (hvan : LocalLowerLipVanishesOn e α Φ (Submodule.span ℝ (Set.range f) : Set V)
      (∑ j, f j)) :
    ¬ SeparatesOrbits G (sortEmbedding e α Φ) := by
  obtain ⟨w, hnot, heq⟩ :=
    exists_not_orbitRel_sortEmbedding_eq_at_sum e α Φ hp f hf_ne hf_ortho h_nest hvan
  exact fun hsep ↦ hnot (hsep _ w heq)

end SpanLemma

end Papers.arxiv_2410_05446
