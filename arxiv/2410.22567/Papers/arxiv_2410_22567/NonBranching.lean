module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.GeodesicPath
public import TauCeti.Topology.MetricSpace.Nonbranching

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Geodesic Cones and Locally-Uniformly Non-Branching Metric Spaces

This module formalizes the geometric definitions and normed-space characterization from Section 3
of Shucheng Li, Mattia Magnabosco, and Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

- Geodesic cones `C_{γ, k} = ⋃_{t ∈ [0, 1]} closedBall (γ t) (t * k)` (`geodesicCone`,
  Definition `def:cone`).
- Locally-uniformly non-branching metric spaces in both the existential form of Definition
  `def:LocalUniformNonBranch` (`IsLocallyUniformlyNonBranchingExists`) and the universal-geodesic
  form (`IsLocallyUniformlyNonBranching`), together with their equivalence on non-branching
  geodesic spaces (`isLocallyUniformlyNonBranching_iff_nonbranching_and_exists`) and the exact
  Dini-derivative finite-time distance estimate
  (`IsLocallyUniformlyNonBranching.dist_geodesic_sub_ge`).
- Proposition `thm: C1ConvexNorm -> LocUnifNonBranch`: every strictly convex real normed space
  whose norm is `C¹` away from `0` (in particular, every `C¹` strictly convex norm on `ℝⁿ`, and
  Euclidean space `EuclideanSpace ℝ (Fin n)`) is locally-uniformly non-branching
  (`isLocallyUniformlyNonBranching_of_contDiffOn_strictConvex`).

## Main declarations

- `Papers.arxiv_2410_22567.geodesicCone`
- `Papers.arxiv_2410_22567.IsLocallyUniformlyNonBranchingExists`
- `Papers.arxiv_2410_22567.IsLocallyUniformlyNonBranching`
- `Papers.arxiv_2410_22567.sub_ge_neg_mul_of_liminf_ge`
- `Papers.arxiv_2410_22567.IsLocallyUniformlyNonBranching.isNonbranchingGeodesics`
- `Papers.arxiv_2410_22567.isLocallyUniformlyNonBranching_iff_nonbranching_and_exists`
- `Papers.arxiv_2410_22567.IsLocallyUniformlyNonBranching.dist_geodesic_sub_ge`
- `Papers.arxiv_2410_22567.isLocallyUniformlyNonBranching_of_contDiffOn_strictConvex`
- `Papers.arxiv_2410_22567.isLocallyUniformlyNonBranching_euclideanSpace`

## Source correspondence

- `main.tex` (`arXiv:2410.22567`):
  - Section 3 (Definition 3.1, `def:cone`, lines 607–612): `geodesicCone`.
  - Section 3 (Definition 3.5, `def:LocalUniformNonBranch`, lines 698–703):
    `IsLocallyUniformlyNonBranchingExists`, `IsLocallyUniformlyNonBranching`,
    `isLocallyUniformlyNonBranching_iff_nonbranching_and_exists`,
    `IsLocallyUniformlyNonBranching.dist_geodesic_sub_ge`.
  - Section 3 (Proposition 3.7, `thm: C1ConvexNorm -> LocUnifNonBranch`, lines 713–740):
    `isLocallyUniformlyNonBranching_of_contDiffOn_strictConvex`,
    `isLocallyUniformlyNonBranching_euclideanSpace`.

## Formalization Notes

See `README.md#formalization-notes` for the relation between existential and universal
geodesic quantification in Definition `def:LocalUniformNonBranch`.
-/

public section

noncomputable section

open Filter Metric Set TauCeti
open scoped Topology unitInterval

namespace Papers.arxiv_2410_22567

/-! ### 1. Geodesic Cones (`def:cone`) -/

section GeodesicCone

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition `def:cone`**: The geodesic cone of size `k > 0` around a curve `γ : C(I, X)`,
defined as `C_{γ, k} = ⋃_{t ∈ [0, 1]} closedBall (γ t) (t * k)`. -/
@[expose]
def geodesicCone (γ : C(I, X)) (k : ℝ) : Set X :=
  ⋃ t : I, closedBall (γ t) ((t : ℝ) * k)

/-- Definitional unfolding of `geodesicCone`. -/
theorem geodesicCone_def (γ : C(I, X)) (k : ℝ) :
    geodesicCone γ k = ⋃ t : I, closedBall (γ t) ((t : ℝ) * k) := rfl

/-- Membership characterization of `geodesicCone`. -/
@[simp]
theorem mem_geodesicCone_iff {γ : C(I, X)} {k : ℝ} {x : X} :
    x ∈ geodesicCone γ k ↔ ∃ t : I, dist x (γ t) ≤ (t : ℝ) * k := by
  simp [geodesicCone, mem_iUnion, mem_closedBall]

/-- Every closed ball `closedBall (γ t) (t * k)` for `t ∈ I` lies inside `geodesicCone γ k`. -/
theorem closedBall_subset_geodesicCone (γ : C(I, X)) (k : ℝ) (t : I) :
    closedBall (γ t) ((t : ℝ) * k) ⊆ geodesicCone γ k :=
  subset_iUnion (fun s : I ↦ closedBall (γ s) ((s : ℝ) * k)) t

/-- Every open ball `ball (γ t) (t * k)` for `t ∈ I` lies inside `geodesicCone γ k`. -/
theorem ball_subset_geodesicCone (γ : C(I, X)) (k : ℝ) (t : I) :
    ball (γ t) ((t : ℝ) * k) ⊆ geodesicCone γ k :=
  ball_subset_closedBall.trans (closedBall_subset_geodesicCone γ k t)

/-- The starting point `γ 0` always belongs to `geodesicCone γ k` (at `t = 0`). -/
theorem start_mem_geodesicCone (γ : C(I, X)) (k : ℝ) : γ 0 ∈ geodesicCone γ k :=
  mem_geodesicCone_iff.mpr ⟨0, by simp⟩

end GeodesicCone

/-! ### 2. Dini Derivative Monotonicity Lemma -/

section DiniLemma

/-- **Dini right-derivative monotonicity**: if `f : ℝ → ℝ` is continuous on `[a, b]` (`a ≤ b`)
and satisfies `(-M : EReal) ≤ liminf_{h → 0⁺} ((f (s + h) - f s) / h : EReal)` for every
`s ∈ Ioo a b`, then `f b - f a ≥ -M * (b - a)`. -/
theorem sub_ge_neg_mul_of_liminf_ge {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hdini : ∀ s ∈ Ioo a b,
      ((-M : ℝ) : EReal) ≤
        liminf (fun h : ℝ ↦ (((f (s + h) - f s) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ))) :
    -M * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  -- First prove the bound on `[a', b]` for every `a' ∈ Ioo a b`, then take `a' → a⁺`.
  suffices hsub : ∀ a' ∈ Ioo a b, -M * (b - a') ≤ f b - f a' by
    have h_tend_lhs : Tendsto (fun a' : ℝ ↦ -M * (b - a')) (𝓝[>] a) (𝓝 (-M * (b - a))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)).mono_left nhdsWithin_le_nhds
    have h_tend_rhs : Tendsto (fun a' : ℝ ↦ f b - f a') (𝓝[>] a) (𝓝 (f b - f a)) := by
      have hf_a : Tendsto f (𝓝[Icc a b] a) (𝓝 (f a)) := hcont a ⟨le_rfl, hab⟩
      have hle_filt : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
        rw [nhdsWithin_le_iff]
        exact mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt,
          fun x ⟨hx1, hx2⟩ ↦ ⟨(mem_Ioi.mp hx2).le, (mem_Iio.mp hx1).le⟩⟩
      exact tendsto_const_nhds.sub (hf_a.mono_left hle_filt)
    refine le_of_tendsto_of_tendsto h_tend_lhs h_tend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with a' ha' using hsub a' ha'
  intro a' ⟨ha_lt, ha'_lt⟩
  -- For any `η > 0`, show `g(s) := f(s) + (M + η) * s` satisfies `g(a') ≤ g(b)`.
  suffices hη : ∀ η > (0 : ℝ), -(M + η) * (b - a') ≤ f b - f a' by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < (-M * (b - a') - (f b - f a')) / (b - a') :=
      div_pos (sub_pos.mpr hneg) (sub_pos.mpr ha'_lt)
    let η := ((-M * (b - a') - (f b - f a')) / (b - a')) / 2
    have hη_pos : 0 < η := half_pos hpos
    have h1 := hη η hη_pos
    have h2 : η * (b - a') = (-M * (b - a') - (f b - f a')) / 2 := by
      dsimp only [η]
      field_simp [(sub_pos.mpr ha'_lt).ne']
    linarith
  intro η hη
  let g : ℝ → ℝ := fun s ↦ f s + (M + η) * s
  have hg_cont : ContinuousOn g (Icc a' b) :=
    (hcont.mono (Icc_subset_Icc_left ha_lt.le)).add
      (continuous_const.mul continuous_id).continuousOn
  suffices hgb : g a' ≤ g b by
    dsimp only [g] at hgb; linarith
  by_contra hlt_g
  push Not at hlt_g
  let S : Set ℝ := {s ∈ Icc a' b | g a' ≤ g s}
  have hS_ne : S.Nonempty := ⟨a', ⟨le_rfl, ha'_lt.le⟩, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun s hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hS_closed : IsClosed S :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hs₀_mem_S : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_mem_Icc : s₀ ∈ Icc a' b := hs₀_mem_S.1
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hs₀_mem_Icc.2 fun heq ↦
    not_lt_of_ge hs₀_mem_S.2 (heq ▸ hlt_g)
  have hs₀_in_Ioo : s₀ ∈ Ioo a b := ⟨lt_of_lt_of_le ha_lt hs₀_mem_Icc.1, hs₀_lt_b⟩
  -- For every `h ∈ (0, b - s₀)`, `s₀ + h ∉ S`, so `g(s₀ + h) < g(a') ≤ g(s₀)`,
  -- hence `(f(s₀ + h) - f(s₀)) / h < -(M + η)`.
  have h_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (((f (s₀ + h) - f s₀) / h : ℝ) : EReal) ≤ ((-(M + η) : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs₀_lt_b)] with h ⟨hh0, hhb⟩
    have hmem_Icc : s₀ + h ∈ Icc a' b := ⟨by linarith [hs₀_mem_Icc.1], by linarith⟩
    have hnotS : s₀ + h ∉ S := fun hmem ↦
      not_lt_of_ge (le_csSup hS_bdd hmem) (by linarith)
    have hglt : g (s₀ + h) < g a' := by
      by_contra hge; push Not at hge; exact hnotS ⟨hmem_Icc, hge⟩
    have hgdiff : g (s₀ + h) < g s₀ := lt_of_lt_of_le hglt hs₀_mem_S.2
    have hfdiff : (f (s₀ + h) - f s₀) / h ≤ -(M + η) := by
      rw [div_le_iff₀ hh0]
      dsimp only [g] at hgdiff
      linarith
    exact EReal.coe_le_coe_iff.mpr hfdiff
  have hlim_le :
      liminf (fun h : ℝ ↦ (((f (s₀ + h) - f s₀) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
        ((-(M + η) : ℝ) : EReal) :=
    liminf_le_of_frequently_le' h_ev.frequently
  have hcontra := (hdini s₀ hs₀_in_Ioo).trans hlim_le
  rw [EReal.coe_le_coe_iff] at hcontra
  linarith

end DiniLemma

/-! ### 3. Locally-Uniformly Non-Branching Spaces (`def:LocalUniformNonBranch`) -/

section NonBranchingDefs

variable (X : Type*) [MetricSpace X]

/-- **Definition `def:LocalUniformNonBranch` (literal existential form)**: for every triple
`x, y, z ∈ X` with `y ≠ z` and `dist x y = dist x z`, there exist `r > 0` and `ρ > 0` such that
for all `x' ∈ ball x r`, `y' ∈ ball y r`, `z' ∈ ball z r`, there exists a constant-speed geodesic
`γ ∈ geodesicPaths X` from `x'` to `y'` satisfying
`liminf_{t → 0⁺} (dist (γ t) z' - dist x' z') / t ≥ -(1 - ρ) * dist x' y'`. -/
@[expose]
def IsLocallyUniformlyNonBranchingExists : Prop :=
  ∀ x y z : X, y ≠ z → dist x y = dist x z →
    ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x' ∈ ball x r, ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
        ∃ γ ∈ geodesicPaths X, γ 0 = x' ∧ γ 1 = y' ∧
          ((-(1 - ρ) * dist x' y' : ℝ) : EReal) ≤
            liminf (fun t : ℝ ↦
              (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
              (𝓝[>] (0 : ℝ))

/-- **Definition `def:LocalUniformNonBranch` (universal-geodesic form)**: for every triple
`x, y, z ∈ X` with `y ≠ z` and `dist x y = dist x z`, there exist `r > 0` and `ρ > 0` such that
for all `x' ∈ ball x r`, `y' ∈ ball y r`, `z' ∈ ball z r` and every constant-speed geodesic
`γ ∈ geodesicPaths X` from `x'` to `y'`,
`liminf_{t → 0⁺} (dist (γ t) z' - dist x' z') / t ≥ -(1 - ρ) * dist x' y'`.
On any geodesic space, this is equivalent to `(geodesicPaths X).IsNonbranchingGeodesics ∧
IsLocallyUniformlyNonBranchingExists X`. -/
@[expose]
def IsLocallyUniformlyNonBranching : Prop :=
  ∀ x y z : X, y ≠ z → dist x y = dist x z →
    ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x' ∈ ball x r, ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
        ∀ γ ∈ geodesicPaths X, γ 0 = x' → γ 1 = y' →
          ((-(1 - ρ) * dist x' y' : ℝ) : EReal) ≤
            liminf (fun t : ℝ ↦
              (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
              (𝓝[>] (0 : ℝ))

variable {X}

/-- Definitional unfolding of `IsLocallyUniformlyNonBranchingExists`. -/
theorem isLocallyUniformlyNonBranchingExists_def :
    IsLocallyUniformlyNonBranchingExists X =
      (∀ x y z : X, y ≠ z → dist x y = dist x z →
        ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
          ∀ x' ∈ ball x r, ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
            ∃ γ ∈ geodesicPaths X, γ 0 = x' ∧ γ 1 = y' ∧
              ((-(1 - ρ) * dist x' y' : ℝ) : EReal) ≤
                liminf (fun t : ℝ ↦
                  (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
                  (𝓝[>] (0 : ℝ))) := rfl

/-- Definitional unfolding of `IsLocallyUniformlyNonBranching`. -/
theorem isLocallyUniformlyNonBranching_def :
    IsLocallyUniformlyNonBranching X =
      (∀ x y z : X, y ≠ z → dist x y = dist x z →
        ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
          ∀ x' ∈ ball x r, ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
            ∀ γ ∈ geodesicPaths X, γ 0 = x' → γ 1 = y' →
              ((-(1 - ρ) * dist x' y' : ℝ) : EReal) ≤
                liminf (fun t : ℝ ↦
                  (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
                  (𝓝[>] (0 : ℝ))) := rfl

/-- Sub-geodesic restriction of a constant-speed geodesic `γ : C(I, X)` to an interval `[a, b]`
with `0 ≤ a < b ≤ 1`, reparametrized to `[0, 1]`. -/
private def subGeodesic (γ : C(I, X)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    C(I, X) :=
  ⟨fun u ↦ γ ⟨a + (u : ℝ) * (b - a),
      ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩⟩,
    γ.continuous.comp (Continuous.subtype_mk
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) _)⟩

private lemma subGeodesic_apply (γ : C(I, X)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (u : I) :
    subGeodesic γ ha hab hb u =
      γ ⟨a + (u : ℝ) * (b - a), ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩⟩ := rfl

private lemma subGeodesic_mem_geodesicPaths {γ : C(I, X)} (hγ : γ ∈ geodesicPaths X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    subGeodesic γ ha hab hb ∈ geodesicPaths X := by
  rw [mem_geodesicPaths_iff] at hγ ⊢
  intro u v
  simp only [subGeodesic_apply]
  have hL := hγ ⟨a + (u : ℝ) * (b - a), ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩⟩
    ⟨a + (v : ℝ) * (b - a), ⟨by nlinarith [v.2.1], by nlinarith [v.2.2]⟩⟩
  have hR := hγ ⟨a + ((0 : I) : ℝ) * (b - a),
      ⟨by simp; linarith, by simp; linarith⟩⟩
    ⟨a + ((1 : I) : ℝ) * (b - a),
      ⟨by simp; linarith, by simp; linarith⟩⟩
  rw [hL, hR]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : |(a + (u : ℝ) * (b - a)) - (a + (v : ℝ) * (b - a))| = |(u : ℝ) - v| * (b - a) := by
    rw [show a + (u : ℝ) * (b - a) - (a + (v : ℝ) * (b - a)) = ((u : ℝ) - v) * (b - a) by ring,
      abs_mul, abs_of_nonneg hba]
  have h2 : |(a + ((0 : I) : ℝ) * (b - a)) - (a + ((1 : I) : ℝ) * (b - a))| = b - a := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero, Set.Icc.coe_one, one_mul, add_sub_cancel]
    rw [abs_sub_comm, abs_of_nonneg hba]
  rw [h1, h2]
  ring

/-- Gluing a prefix of `γ` on `[0, s]` with any geodesic `η` from `γ s` to `γ 1` yields a
constant-speed geodesic from `γ 0` to `γ 1`. -/
private lemma glue_geodesic_mem_geodesicPaths {γ η : C(I, X)} (hγ : γ ∈ geodesicPaths X)
    (hη : η ∈ geodesicPaths X) {s : I} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (hη0 : η 0 = γ s) (hη1 : η 1 = γ 1) :
    ∃ γ' : C(I, X), γ' ∈ geodesicPaths X ∧
      (∀ u : I, u ≤ s → γ' u = γ u) ∧
      (∀ w : I, γ' ⟨(s : ℝ) + (w : ℝ) * (1 - (s : ℝ)),
        ⟨by nlinarith [w.2.1, hs0, hs1], by nlinarith [w.2.2, hs0, hs1]⟩⟩ = η w) := by
  have hγ' := mem_geodesicPaths_iff.mp hγ
  have hη' := mem_geodesicPaths_iff.mp hη
  have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
  let f : I → X := fun u ↦
    if hu : (u : ℝ) ≤ (s : ℝ) then γ u
    else η ⟨((u : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
      ⟨div_nonneg (sub_nonneg.mpr (le_of_not_ge hu)) h1s.le,
       (div_le_one h1s).mpr (by linarith [u.2.2])⟩⟩
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hlt : (u : ℝ) < (s : ℝ)
    · have hev : f =ᶠ[𝓝 u] γ := by
        filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt] with v hv
        simp only [f, dite_eq_left_of_eq_true (eq_true hv.le)]
      exact (γ.continuous.continuousAt).congr hev.symm
    · by_cases hgt : (s : ℝ) < (u : ℝ)
      · let φ : I → I := fun v ↦
          ⟨min 1 (max 0 (((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)))),
            ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
        have hφ_cont : Continuous φ := Continuous.subtype_mk
          (continuous_const.min (continuous_const.max
            ((continuous_subtype_val.sub continuous_const).div_const _))) _
        have hev : f =ᶠ[𝓝 u] (η ∘ φ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt]
            with v hv
          have hnot : ¬ (v : ℝ) ≤ (s : ℝ) := not_le.mpr hv
          simp only [f, dite_eq_right_of_eq_false (eq_false hnot), Function.comp_apply, φ]
          congr 1; apply Subtype.ext
          change ((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)) =
            min 1 (max 0 (((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ))))
          have h0 : 0 ≤ ((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)) :=
            div_nonneg (sub_nonneg.mpr hv.le) h1s.le
          have h1 : ((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)) ≤ 1 :=
            (div_le_one h1s).mpr (by linarith [v.2.2])
          rw [max_eq_right h0, min_eq_right h1]
        exact ((η.continuous.comp hφ_cont).continuousAt).congr hev.symm
      · have hus : u = s := Subtype.ext (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt))
        rw [hus]
        have hf_s : f s = γ s := by simp [f]
        rw [ContinuousAt, hf_s, Metric.tendsto_nhds]
        intro ε hε
        have hγ_nhds := Metric.tendsto_nhds.mp (γ.continuous.continuousAt (x := s)) ε hε
        have hη_nhds := Metric.tendsto_nhds.mp (η.continuous.continuousAt (x := (0 : I))) ε hε
        rw [hη0] at hη_nhds
        obtain ⟨δ, hδ, hδ_η⟩ := Metric.mem_nhds_iff.mp hη_nhds
        have h_small : ∀ᶠ v : I in 𝓝 s, |(v : ℝ) - (s : ℝ)| < δ * (1 - (s : ℝ)) := by
          have hc : Continuous (fun v : I ↦ |(v : ℝ) - (s : ℝ)|) :=
            (continuous_subtype_val.sub continuous_const).abs
          have h0 : |(s : ℝ) - (s : ℝ)| < δ * (1 - (s : ℝ)) := by
            simpa using mul_pos hδ h1s
          exact (isOpen_lt hc continuous_const).mem_nhds h0
        filter_upwards [hγ_nhds, h_small] with v hvγ hvδ
        by_cases hvs : (v : ℝ) ≤ (s : ℝ)
        · simp only [f, dite_eq_left_of_eq_true (eq_true hvs)]; exact hvγ
        · simp only [f, dite_eq_right_of_eq_false (eq_false hvs)]
          apply hδ_η
          rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr (le_of_not_ge hvs)) h1s.le)]
          rw [div_lt_iff₀ h1s]
          have hpos : 0 ≤ (v : ℝ) - (s : ℝ) := sub_nonneg.mpr (le_of_not_ge hvs)
          simpa [abs_of_nonneg hpos] using hvδ
  let γ' : C(I, X) := ⟨f, hf_cont⟩
  have hγ'_le : ∀ u : I, u ≤ s → γ' u = γ u := fun u hu ↦ by
    change f u = γ u; simp [f, hu]
  have hγ'_ge : ∀ w : I, γ' ⟨(s : ℝ) + (w : ℝ) * (1 - (s : ℝ)),
      ⟨by nlinarith [w.2.1, hs0, hs1], by nlinarith [w.2.2, hs0, hs1]⟩⟩ = η w := fun w ↦ by
    change f _ = η w
    by_cases hw0 : (w : ℝ) = 0
    · have hw : w = 0 := Subtype.ext hw0
      subst hw
      have harg : (⟨(s : ℝ) + ((0 : I) : ℝ) * (1 - (s : ℝ)),
          ⟨by simp; linarith, by simp; linarith⟩⟩ : I) = s := by
        apply Subtype.ext; simp
      rw [harg]
      simp [f, hη0]
    · have hwpos : 0 < (w : ℝ) := lt_of_le_of_ne w.2.1 (Ne.symm hw0)
      have hnot : ¬ ((s : ℝ) + (w : ℝ) * (1 - (s : ℝ))) ≤ (s : ℝ) := by nlinarith
      simp only [f, dite_eq_right_of_eq_false (eq_false hnot)]
      congr 1; apply Subtype.ext
      field_simp [h1s.ne']
      ring
  have hγ'_0 : γ' 0 = γ 0 := hγ'_le 0 s.2.1
  have hγ'_1 : γ' 1 = γ 1 := by
    have h1 := hγ'_ge 1
    have harg : (⟨(s : ℝ) + ((1 : I) : ℝ) * (1 - (s : ℝ)),
        ⟨by simp, by simp⟩⟩ : I) = 1 := by
      apply Subtype.ext; simp
    rw [harg, hη1] at h1
    exact h1
  have hd_η : dist (η 0) (η 1) = (1 - (s : ℝ)) * dist (γ 0) (γ 1) := by
    rw [hη0, hη1, hγ' s 1]
    have : |(s : ℝ) - (1 : ℝ)| = 1 - (s : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg h1s.le]
    simpa [Set.Icc.coe_one] using congrArg (· * dist (γ 0) (γ 1)) this
  have hdist_le : ∀ u v : I, u ≤ v → dist (γ' u) (γ' v) ≤ ((v : ℝ) - u) * dist (γ 0) (γ 1) := by
    intro u v huv
    have huv' : (u : ℝ) ≤ (v : ℝ) := huv
    by_cases hvs : v ≤ s
    · rw [hγ'_le u (huv.trans hvs), hγ'_le v hvs, hγ' u v,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv')]
    · by_cases hus : u ≤ s
      · have hus' : (u : ℝ) ≤ (s : ℝ) := hus
        have hvs' : (s : ℝ) < (v : ℝ) := not_le.mp hvs
        let w : I := ⟨((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr hvs'.le) h1s.le,
           (div_le_one h1s).mpr (by linarith [v.2.2])⟩⟩
        have hv_eq : γ' v = η w := by
          have harg : (⟨(s : ℝ) + (w : ℝ) * (1 - (s : ℝ)),
              ⟨by nlinarith [w.2.1, hs0, hs1], by nlinarith [w.2.2, hs0, hs1]⟩⟩ : I) = v := by
            apply Subtype.ext; dsimp only [w]; field_simp [h1s.ne']; ring
          rw [← harg]; exact hγ'_ge w
        calc dist (γ' u) (γ' v)
            ≤ dist (γ' u) (γ' s) + dist (γ' s) (γ' v) := dist_triangle _ _ _
          _ = dist (γ u) (γ s) + dist (η 0) (η w) := by
              rw [hγ'_le u hus, hγ'_le s le_rfl, ← hη0, hv_eq]
          _ = ((s : ℝ) - u) * dist (γ 0) (γ 1) +
                ((v : ℝ) - s) * dist (γ 0) (γ 1) := by
              rw [hγ' u s, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hus'), hη' 0 w, hd_η]
              simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg w.2.1]
              dsimp only [w]
              field_simp [h1s.ne']
          _ = ((v : ℝ) - u) * dist (γ 0) (γ 1) := by ring
      · have hus' : (s : ℝ) < (u : ℝ) := not_le.mp hus
        have hvs' : (s : ℝ) < (v : ℝ) := lt_of_lt_of_le hus' huv'
        let wu : I := ⟨((u : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr hus'.le) h1s.le,
           (div_le_one h1s).mpr (by linarith [u.2.2])⟩⟩
        let wv : I := ⟨((v : ℝ) - (s : ℝ)) / (1 - (s : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr hvs'.le) h1s.le,
           (div_le_one h1s).mpr (by linarith [v.2.2])⟩⟩
        have hu_eq : γ' u = η wu := by
          have harg : (⟨(s : ℝ) + (wu : ℝ) * (1 - (s : ℝ)),
              ⟨by nlinarith [wu.2.1, hs0, hs1], by nlinarith [wu.2.2, hs0, hs1]⟩⟩ : I) = u := by
            apply Subtype.ext; dsimp only [wu]; field_simp [h1s.ne']; ring
          rw [← harg]; exact hγ'_ge wu
        have hv_eq : γ' v = η wv := by
          have harg : (⟨(s : ℝ) + (wv : ℝ) * (1 - (s : ℝ)),
              ⟨by nlinarith [wv.2.1, hs0, hs1], by nlinarith [wv.2.2, hs0, hs1]⟩⟩ : I) = v := by
            apply Subtype.ext; dsimp only [wv]; field_simp [h1s.ne']; ring
          rw [← harg]; exact hγ'_ge wv
        rw [hu_eq, hv_eq, hη' wu wv, hd_η]
        have hsub_eq : |(wu : ℝ) - (wv : ℝ)| * (1 - (s : ℝ)) = (v : ℝ) - u := by
          dsimp only [wu, wv]
          rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (by linarith) h1s.le),
            div_mul_cancel₀ _ h1s.ne']
          ring
        linarith [show |(wu : ℝ) - wv| * ((1 - (s : ℝ)) * dist (γ 0) (γ 1)) =
          ((v : ℝ) - u) * dist (γ 0) (γ 1) by rw [← mul_assoc, hsub_eq]]
  refine ⟨γ', mem_geodesicPaths_iff.mpr fun u v ↦ ?_, hγ'_le, hγ'_ge⟩
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, abs_sub_comm]
    exact this v u (le_of_not_ge huv)
  have huv' : (u : ℝ) ≤ (v : ℝ) := huv
  rw [hγ'_0, hγ'_1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv')]
  refine le_antisymm (hdist_le u v huv) ?_
  have htri : dist (γ' 0) (γ' 1) ≤ dist (γ' 0) (γ' u) + dist (γ' u) (γ' v) + dist (γ' v) (γ' 1) :=
    (dist_triangle (γ' 0) (γ' v) (γ' 1)).trans (add_le_add_left (dist_triangle _ _ _) _)
  have h0u := hdist_le 0 u u.2.1
  have hv1 := hdist_le v 1 v.2.2
  rw [hγ'_0, hγ'_1] at htri
  rw [hγ'_0] at h0u
  rw [hγ'_1] at hv1
  simp only [Set.Icc.coe_zero, sub_zero, Set.Icc.coe_one] at h0u hv1
  linarith

/-- **Universal locally-uniform non-branching implies geometric non-branching**:
if a metric space satisfies `IsLocallyUniformlyNonBranching X`, then `geodesicPaths X` is a
non-branching family of geodesics (`Set.IsNonbranchingGeodesics`). -/
theorem IsLocallyUniformlyNonBranching.isNonbranchingGeodesics
    (hX : IsLocallyUniformlyNonBranching X) : (geodesicPaths X).IsNonbranchingGeodesics := by
  rw [Set.isNonbranchingGeodesics_iff]
  refine ⟨Subset.rfl, fun γ₁ hγ₁ γ₂ hγ₂ ⟨s, hs0, hagree⟩ ↦ ?_⟩
  have hγ₁' := mem_geodesicPaths_iff.mp hγ₁
  have hγ₂' := mem_geodesicPaths_iff.mp hγ₂
  -- First, `dist (γ₁ 0) (γ₁ 1) = dist (γ₂ 0) (γ₂ 1)` since they agree on `[0, s]` with `s > 0`.
  have hlen : dist (γ₁ 0) (γ₁ 1) = dist (γ₂ 0) (γ₂ 1) := by
    have h0 : γ₁ 0 = γ₂ 0 := hagree 0 s.2.1
    have hs : γ₁ s = γ₂ s := hagree s le_rfl
    have h1 := hγ₁' 0 s
    have h2 := hγ₂' 0 s
    have hdist_eq : dist (γ₁ 0) (γ₁ s) = dist (γ₂ 0) (γ₂ s) := by rw [h0, hs]
    have heq : |(0 : ℝ) - (s : ℝ)| * dist (γ₁ 0) (γ₁ 1) =
        |(0 : ℝ) - (s : ℝ)| * dist (γ₂ 0) (γ₂ 1) := by
      have h12 := h1.symm.trans (hdist_eq.trans h2)
      simpa only [Set.Icc.coe_zero] using h12
    have hne : |(0 : ℝ) - (s : ℝ)| ≠ 0 := by
      rw [zero_sub, abs_neg, abs_of_pos hs0]; exact hs0.ne'
    exact mul_left_cancel₀ hne heq
  by_contra hne
  -- Let `t₀ = sSup {t ∈ [0, 1] | ∀ u ≤ t, γ₁ u = γ₂ u}`.
  let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) 1, ∀ u : I, (u : ℝ) ≤ t → γ₁ u = γ₂ u}
  have hs_mem : (s : ℝ) ∈ S := ⟨s.2, fun u hu ↦ hagree u hu⟩
  have hS_ne : S.Nonempty := ⟨s, hs_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ⟨ht, _⟩ ↦ ht.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge_s : (s : ℝ) ≤ t₀ := le_csSup hS_bdd hs_mem
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le hs0 ht₀_ge_s
  have ht₀_le_one : t₀ ≤ 1 := csSup_le hS_ne fun t ⟨ht, _⟩ ↦ ht.2
  have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀_pos.le, ht₀_le_one⟩
  have hagree_t₀ : ∀ u : I, (u : ℝ) ≤ t₀ → γ₁ u = γ₂ u := by
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | heq
    · obtain ⟨t, ⟨_, ht_ag⟩, hut⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
      exact ht_ag u hut.le
    · -- Continuity at `t₀`: `γ₁` and `γ₂` agree on `[0, t₀)`.
      have hseq_mem : ∀ n : ℕ, t₀ - t₀ / (n + 2 : ℝ) ∈ Icc (0 : ℝ) 1 := fun n ↦ by
        have hpos_d : (0 : ℝ) < t₀ / (n + 2 : ℝ) := div_pos ht₀_pos (by positivity)
        have hle_t₀ : t₀ / (n + 2 : ℝ) ≤ t₀ :=
          div_le_self ht₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨by linarith, by linarith⟩
      have hseq : ∀ n : ℕ, γ₁ ⟨t₀ - t₀ / (n + 2 : ℝ), hseq_mem n⟩ =
          γ₂ ⟨t₀ - t₀ / (n + 2 : ℝ), hseq_mem n⟩ := fun n ↦ by
        have hlt' : t₀ - t₀ / (n + 2 : ℝ) < t₀ := by
          have : 0 < t₀ / (n + 2 : ℝ) := div_pos ht₀_pos (by positivity)
          linarith
        obtain ⟨t, ⟨_, ht_ag⟩, hut⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt'
        exact ht_ag _ hut.le
      have htend : Tendsto (fun n : ℕ ↦ (⟨t₀ - t₀ / (n + 2 : ℝ), hseq_mem n⟩ : I)) atTop
          (𝓝 (⟨t₀, ht₀_mem⟩ : I)) := by
        rw [tendsto_subtype_rng]
        have h0 : Tendsto (fun n : ℕ ↦ t₀ / (n + 2 : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.sub h0
      have hu_eq : u = ⟨t₀, ht₀_mem⟩ := Subtype.ext heq
      rw [hu_eq]
      exact tendsto_nhds_unique (γ₁.continuous.continuousAt.tendsto.comp htend)
        ((γ₂.continuous.continuousAt.tendsto.comp htend).congr fun n ↦ (hseq n).symm)
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_le_one fun heq ↦ hne <| by
    ext u; exact hagree_t₀ u (heq ▸ u.2.2)
  -- Since `t₀ < 1` is the supremum, there exists `t₁ ∈ (t₀, 1]` with `γ₁ t₁ ≠ γ₂ t₁`.
  have hex_diff : ∃ t₁ : I, t₀ < (t₁ : ℝ) ∧ γ₁ t₁ ≠ γ₂ t₁ := by
    by_contra hall
    push Not at hall
    have hall' : ∀ u : I, γ₁ u = γ₂ u := fun u ↦ by
      by_cases h : (u : ℝ) ≤ t₀
      · exact hagree_t₀ u h
      · exact hall u (not_le.mp h)
    exact hne (DFunLike.ext _ _ hall')
  obtain ⟨t₁, ht₀_lt_t₁, hne_t₁⟩ := hex_diff
  let x : X := γ₁ ⟨t₀, ht₀_mem⟩
  let y : X := γ₁ t₁
  let z : X := γ₂ t₁
  have hxy_eq_xz : dist x y = dist x z := by
    have hx2 : γ₁ ⟨t₀, ht₀_mem⟩ = γ₂ ⟨t₀, ht₀_mem⟩ := hagree_t₀ ⟨t₀, ht₀_mem⟩ le_rfl
    dsimp only [x, y, z]
    rw [hγ₁', hx2, hγ₂', hlen]
  obtain ⟨r, hr, ρ, hρ, hnb⟩ := hX x y z hne_t₁ hxy_eq_xz
  -- Pick `t₋ ∈ [0, t₀)` close enough to `t₀` so that `γ₁ t₋ ∈ ball x r`.
  have hcont_t₀ := Metric.tendsto_nhds.mp (γ₁.continuous.continuousAt (x := ⟨t₀, ht₀_mem⟩)) r hr
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hcont_t₀
  let tminus : ℝ := max 0 (t₀ - δ / 2)
  have htm_lt_t₀ : tminus < t₀ := max_lt ht₀_pos (by linarith)
  have htm_mem : tminus ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, htm_lt_t₀.le.trans ht₀_le_one⟩
  have htm_ball : γ₁ ⟨tminus, htm_mem⟩ ∈ ball x r := by
    apply hδ_ball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr htm_lt_t₀)]
    have : t₀ - δ / 2 ≤ tminus := le_max_right _ _
    linarith
  have htm_lt_t₁ : tminus < (t₁ : ℝ) := htm_lt_t₀.trans ht₀_lt_t₁
  let γ : C(I, X) := subGeodesic γ₁ htm_mem.1 htm_lt_t₁.le t₁.2.2
  have hγ_geo : γ ∈ geodesicPaths X := subGeodesic_mem_geodesicPaths hγ₁ _ _ _
  have hγ_0 : γ 0 = γ₁ ⟨tminus, htm_mem⟩ := by
    simp [γ, subGeodesic_apply]
  have hγ_1 : γ 1 = y := by
    simp only [γ, subGeodesic_apply, Set.Icc.coe_one, one_mul, add_sub_cancel]; rfl
  have hbound := hnb (γ₁ ⟨tminus, htm_mem⟩) htm_ball y (mem_ball_self hr) z (mem_ball_self hr)
    γ hγ_geo hγ_0 hγ_1
  -- For all `u ∈ (0, (t₀ - tminus) / (t₁ - tminus))`, `γ u = γ₂ (tminus + u*(t₁ - tminus))`,
  -- so `dist (γ u) z - dist (γ 0) z = -u * dist (γ 0) y`.
  have hpos_len : 0 < dist (γ₁ ⟨tminus, htm_mem⟩) y := by
    rw [hγ₁']
    have hLpos : 0 < dist (γ₁ 0) (γ₁ 1) := by
      by_contra h0
      have h0' : dist (γ₁ 0) (γ₁ 1) = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
      have hxy0 : dist x y = 0 := by rw [hγ₁', h0', mul_zero]
      have hxz0 : dist x z = 0 := hxy_eq_xz ▸ hxy0
      exact hne_t₁ ((dist_eq_zero.mp hxy0).symm.trans (dist_eq_zero.mp hxz0))
    exact mul_pos
      (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr htm_lt_t₁)]; exact sub_pos.mpr htm_lt_t₁) hLpos
  have hratio_pos : 0 < (t₀ - tminus) / ((t₁ : ℝ) - tminus) :=
    div_pos (sub_pos.mpr htm_lt_t₀) (sub_pos.mpr htm_lt_t₁)
  have h_ev : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      (((dist (IccExtend zero_le_one γ u) z - dist (γ₁ ⟨tminus, htm_mem⟩) z) / u : ℝ) : EReal) =
        ((-dist (γ₁ ⟨tminus, htm_mem⟩) y : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hratio_pos zero_lt_one)] with u ⟨hu0, hu_lt⟩
    have hu1 : u ≤ 1 := (lt_of_lt_of_le hu_lt (min_le_right _ _)).le
    have hu_rat : u < (t₀ - tminus) / ((t₁ : ℝ) - tminus) := lt_of_lt_of_le hu_lt (min_le_left _ _)
    have htu_le_t₀ : tminus + u * ((t₁ : ℝ) - tminus) ≤ t₀ := by
      have := (lt_div_iff₀ (sub_pos.mpr htm_lt_t₁)).mp hu_rat
      linarith
    have htu_mem : tminus + u * ((t₁ : ℝ) - tminus) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [htm_mem.1, htm_lt_t₁.le], htu_le_t₀.trans ht₀_le_one⟩
    rw [IccExtend_of_mem zero_le_one γ ⟨hu0.le, hu1⟩]
    have hγu_eq : γ ⟨u, ⟨hu0.le, hu1⟩⟩ = γ₂ ⟨tminus + u * ((t₁ : ℝ) - tminus), htu_mem⟩ := by
      simp only [γ, subGeodesic_apply]
      exact hagree_t₀ _ htu_le_t₀
    have hγ0_eq : γ₁ ⟨tminus, htm_mem⟩ = γ₂ ⟨tminus, htm_mem⟩ :=
      hagree_t₀ _ htm_lt_t₀.le
    rw [hγu_eq, hγ0_eq]
    have h1 : dist (γ₂ ⟨tminus + u * ((t₁ : ℝ) - tminus), htu_mem⟩) z =
        ((1 - u) * ((t₁ : ℝ) - tminus)) * dist (γ₁ 0) (γ₁ 1) := by
      dsimp only [z]
      rw [hγ₂', ← hlen]
      have hsub : (tminus + u * ((t₁ : ℝ) - tminus)) - (t₁ : ℝ) =
          -((1 - u) * ((t₁ : ℝ) - tminus)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr htm_lt_t₁.le))]
    have h2 : dist (γ₂ ⟨tminus, htm_mem⟩) z = ((t₁ : ℝ) - tminus) * dist (γ₁ 0) (γ₁ 1) := by
      dsimp only [z]
      rw [hγ₂', ← hlen, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htm_lt_t₁.le)]
    have h3 : dist (γ₂ ⟨tminus, htm_mem⟩) y = ((t₁ : ℝ) - tminus) * dist (γ₁ 0) (γ₁ 1) := by
      rw [← hγ0_eq]; dsimp only [y]
      rw [hγ₁', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htm_lt_t₁.le)]
    rw [h1, h2, h3]
    congr 1
    field_simp [hu0.ne']
    ring
  have hlim_eq : liminf (fun t : ℝ ↦
      (((dist (IccExtend zero_le_one γ t) z - dist (γ₁ ⟨tminus, htm_mem⟩) z) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) = ((-dist (γ₁ ⟨tminus, htm_mem⟩) y : ℝ) : EReal) :=
    (liminf_congr h_ev).trans (liminf_const _)
  rw [hlim_eq, EReal.coe_le_coe_iff] at hbound
  nlinarith

/-- Helper: scaling a `liminf` on `EReal` along `h ↦ h / c` with `c > 0`. -/
private lemma liminf_const_mul_div_ge {g : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hL : (L : EReal) ≤ liminf (fun u : ℝ ↦ (g u : EReal)) (𝓝[>] (0 : ℝ))) :
    ((c⁻¹ * L : ℝ) : EReal) ≤
      liminf (fun h : ℝ ↦ ((c⁻¹ : ℝ) : EReal) * (g (h / c) : EReal)) (𝓝[>] (0 : ℝ)) := by
  have h_scale_tend : Tendsto (fun h : ℝ ↦ h / c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : ContinuousAt (fun h : ℝ ↦ h / c) 0 := (continuous_id.div_const c).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh using div_pos hh hc
  have h_le_comp :
      liminf (fun u : ℝ ↦ (g u : EReal)) (𝓝[>] (0 : ℝ)) ≤
        liminf (fun h : ℝ ↦ (g (h / c) : EReal)) (𝓝[>] (0 : ℝ)) :=
    h_scale_tend.liminf_le_liminf_comp
  rw [le_liminf_iff]
  intro b hb
  cases b with
  | top => exact (not_lt_of_ge le_top hb).elim
  | bot =>
    refine Eventually.of_forall fun h ↦ ?_
    rw [← EReal.coe_mul]
    exact EReal.bot_lt_coe _
  | coe r =>
    rw [EReal.coe_lt_coe_iff] at hb
    have hcr_lt_L : c * r < L := by
      have := mul_lt_mul_of_pos_left hb hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
    have hlt_lim : ((c * r : ℝ) : EReal) <
        liminf (fun h : ℝ ↦ (g (h / c) : EReal)) (𝓝[>] (0 : ℝ)) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hcr_lt_L) (hL.trans h_le_comp)
    filter_upwards [eventually_lt_of_lt_liminf hlt_lim] with h hh
    rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
    rw [EReal.coe_lt_coe_iff] at hh
    have := mul_lt_mul_of_pos_left hh (inv_pos.mpr hc)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this

/-- **Finite-time Dini distance lower bound**: under `IsLocallyUniformlyNonBranching X` (or
equivalently on a non-branching geodesic space under `IsLocallyUniformlyNonBranchingExists X`),
for `(r, ρ)` given at `(x, y, z)`, any `x' ∈ ball x r`, `y' ∈ ball y r`, `z' ∈ ball z r`,
any geodesic `γ ∈ geodesicPaths X` from `x'` to `y'`, and any `t : I` such that
`γ s ∈ ball x r` for all `s ≤ t`, we have the exact uniform lower bound
`dist (γ t) z' - dist x' z' ≥ -(1 - ρ) * dist x' y' * (t : ℝ)`. -/
theorem IsLocallyUniformlyNonBranching.dist_geodesic_sub_ge
    (hX : IsLocallyUniformlyNonBranching X) {x y z : X} (hyz : y ≠ z) (heq : dist x y = dist x z) :
    ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x' ∈ ball x r, ∀ y' ∈ ball y r, ∀ z' ∈ ball z r,
        ∀ γ ∈ geodesicPaths X, γ 0 = x' → γ 1 = y' →
          ∀ t : I, (∀ s : I, s ≤ t → γ s ∈ ball x r) →
            -(1 - ρ) * dist x' y' * (t : ℝ) ≤ dist (γ t) z' - dist x' z' := by
  obtain ⟨r, hr, ρ, hρ, hnb⟩ := hX x y z hyz heq
  refine ⟨r, hr, ρ, hρ, fun x' hx' y' hy' z' hz' γ hγ hγ0 hγ1 t ht_ball ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ dist (IccExtend zero_le_one γ s) z'
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (t : ℝ)) :=
    (Continuous.dist γ.continuous.Icc_extend' continuous_const).continuousOn
  have hdini : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
      ((-((1 - ρ) * dist x' y') : ℝ) : EReal) ≤
        liminf (fun h : ℝ ↦ (((f (s + h) - f s) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
    intro s ⟨hs0, hst⟩
    have hs1 : s < 1 := lt_of_lt_of_le hst t.2.2
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
    have hγs_ball : γ ⟨s, hs_mem⟩ ∈ ball x r := ht_ball ⟨s, hs_mem⟩ hst.le
    let γs : C(I, X) := subGeodesic γ hs0.le hs1.le le_rfl
    have hγs_geo : γs ∈ geodesicPaths X := subGeodesic_mem_geodesicPaths hγ _ _ _
    have hγs0 : γs 0 = γ ⟨s, hs_mem⟩ := by simp [γs, subGeodesic_apply]
    have hγs1 : γs 1 = y' := by
      simp only [γs, subGeodesic_apply, Set.Icc.coe_one, one_mul, add_sub_cancel]
      exact hγ1
    have hlim_u := hnb (γ ⟨s, hs_mem⟩) hγs_ball y' hy' z' hz' γs hγs_geo hγs0 hγs1
    have hdist_s : dist (γ ⟨s, hs_mem⟩) y' = (1 - s) * dist x' y' := by
      rw [← hγ1, mem_geodesicPaths_iff.mp hγ, hγ0, hγ1]
      have : |s - (1 : ℝ)| = 1 - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      simpa only [Set.Icc.coe_one] using congrArg (· * dist x' y') this
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    have h_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
        (((f (s + h) - f s) / h : ℝ) : EReal) =
          (((1 - s)⁻¹ : ℝ) : EReal) *
            (((dist (IccExtend zero_le_one γs (h / (1 - s))) z' -
              dist (γ ⟨s, hs_mem⟩) z') / (h / (1 - s)) : ℝ) : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT h1s] with h ⟨hh0, hh1s⟩
      have hsh_mem : s + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hu_mem : h / (1 - s) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hh0.le h1s.le, (div_le_one h1s).mpr hh1s.le⟩
      have hγs_eq : IccExtend zero_le_one γs (h / (1 - s)) = IccExtend zero_le_one γ (s + h) := by
        rw [IccExtend_of_mem zero_le_one γs hu_mem, IccExtend_of_mem zero_le_one γ hsh_mem]
        simp only [γs, subGeodesic_apply]
        congr 1; apply Subtype.ext
        field_simp [h1s.ne']
      rw [hγs_eq, ← EReal.coe_mul]
      congr 1
      dsimp only [f]
      rw [IccExtend_of_mem zero_le_one γ hs_mem]
      field_simp [h1s.ne', hh0.ne']
    rw [liminf_congr h_ev]
    have hscaled := liminf_const_mul_div_ge h1s hlim_u
    have halg : (1 - s)⁻¹ * (-(1 - ρ) * dist (γ ⟨s, hs_mem⟩) y') = -((1 - ρ) * dist x' y') := by
      rw [hdist_s]; field_simp [h1s.ne']
    rwa [halg] at hscaled
  have hres := sub_ge_neg_mul_of_liminf_ge (M := (1 - ρ) * dist x' y') t.2.1 hf_cont hdini
  dsimp only [f] at hres
  rw [IccExtend_of_mem zero_le_one γ t.2,
    IccExtend_of_mem zero_le_one γ (left_mem_Icc.mpr zero_le_one)] at hres
  have ht_eq : (⟨(t : ℝ), t.2⟩ : I) = t := rfl
  have h0_eq : (⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ : I) = 0 := rfl
  rw [ht_eq, h0_eq, hγ0] at hres
  have : -((1 - ρ) * dist x' y') * ((t : ℝ) - 0) = -(1 - ρ) * dist x' y' * (t : ℝ) := by ring
  linarith

/-- **Equivalence on geodesic spaces**: on a geodesic metric space `X`, the universal-geodesic
form `IsLocallyUniformlyNonBranching X` is equivalent to geometric non-branching
`(geodesicPaths X).IsNonbranchingGeodesics` together with the existential form
`IsLocallyUniformlyNonBranchingExists X`. -/
theorem isLocallyUniformlyNonBranching_iff_nonbranching_and_exists [IsGeodesicSpace X] :
    IsLocallyUniformlyNonBranching X ↔
      (geodesicPaths X).IsNonbranchingGeodesics ∧ IsLocallyUniformlyNonBranchingExists X := by
  constructor
  · intro hX
    refine ⟨hX.isNonbranchingGeodesics, fun x y z hyz heq ↦ ?_⟩
    obtain ⟨r, hr, ρ, hρ, hnb⟩ := hX x y z hyz heq
    refine ⟨r, hr, ρ, hρ, fun x' hx' y' hy' z' hz' ↦ ?_⟩
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths x' y'
    exact ⟨γ, hγ, hγ0, hγ1, hnb x' hx' y' hy' z' hz' γ hγ hγ0 hγ1⟩
  · rintro ⟨hnonbr, hex⟩ x y z hyz heq
    obtain ⟨r, hr, ρ, hρ, hnb⟩ := hex x y z hyz heq
    refine ⟨r, hr, ρ, hρ, fun x' hx' y' hy' z' hz' γ hγ hγ0 hγ1 ↦ ?_⟩
    -- Pick `t₀ ∈ (0, 1]` such that `γ s ∈ ball x r` for all `s ∈ [0, t₀]`.
    have hball_nhds : γ ⁻¹' ball x r ∈ 𝓝 (0 : I) :=
      (isOpen_ball.preimage γ.continuous).mem_nhds (by simpa [mem_preimage, hγ0] using hx')
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
    let t₀ : I := ⟨min (δ / 2) 1, ⟨le_min (half_pos hδ).le zero_le_one, min_le_right _ _⟩⟩
    have ht₀_pos : 0 < (t₀ : ℝ) := lt_min (half_pos hδ) zero_lt_one
    have ht₀_ball : ∀ s : I, s ≤ t₀ → γ s ∈ ball x r := fun s hs ↦ by
      apply hδ_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (le_trans hs (min_le_left _ _)) (half_lt_self hδ)
    -- Apply Dini monotonicity on `[0, t]` for every `t ∈ (0, t₀]`:
    -- for every `s ∈ (0, t)`, `s > 0`, so by non-branching the tail `γ_s` is the UNIQUE geodesic
    -- from `γ s` to `y'`, hence agrees with the geodesic provided by `hex`.
    have h_dini_t : ∀ t : I, t ≤ t₀ →
        -(1 - ρ) * dist x' y' * (t : ℝ) ≤ dist (γ t) z' - dist x' z' := by
      intro t ht
      let f : ℝ → ℝ := fun s ↦ dist (IccExtend zero_le_one γ s) z'
      have hf_cont : ContinuousOn f (Icc (0 : ℝ) (t : ℝ)) :=
        (Continuous.dist γ.continuous.Icc_extend' continuous_const).continuousOn
      have hdini : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
          ((-((1 - ρ) * dist x' y') : ℝ) : EReal) ≤
            liminf (fun h : ℝ ↦ (((f (s + h) - f s) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
        intro s ⟨hs0, hst⟩
        have hs1 : s < 1 := lt_of_lt_of_le hst t.2.2
        have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1.le⟩
        have hγs_ball : γ ⟨s, hs_mem⟩ ∈ ball x r := ht₀_ball ⟨s, hs_mem⟩ (hst.le.trans ht)
        obtain ⟨η, hη_geo, hη0, hη1, hη_lim⟩ :=
          hnb (γ ⟨s, hs_mem⟩) hγs_ball y' hy' z' hz'
        obtain ⟨γ', hγ'_geo, hγ'_pre, hγ'_post⟩ :=
          glue_geodesic_mem_geodesicPaths hγ hη_geo hs0 hs1 hη0 (hη1.trans hγ1.symm)
        have hγ'_eq : γ' = γ := hnonbr.eq_of_eqOn_Iic hγ'_geo hγ hs0 hγ'_pre
        have hη_eq : η = subGeodesic γ hs0.le hs1.le le_rfl := by
          ext w
          rw [← hγ'_post w, hγ'_eq]
          rfl
        rw [hη_eq] at hη_lim
        let γs : C(I, X) := subGeodesic γ hs0.le hs1.le le_rfl
        have hdist_s : dist (γ ⟨s, hs_mem⟩) y' = (1 - s) * dist x' y' := by
          rw [← hγ1, mem_geodesicPaths_iff.mp hγ, hγ0, hγ1]
          have : |s - (1 : ℝ)| = 1 - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          simpa only [Set.Icc.coe_one] using congrArg (· * dist x' y') this
        have h1s : 0 < 1 - s := sub_pos.mpr hs1
        have h_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
            (((f (s + h) - f s) / h : ℝ) : EReal) =
              (((1 - s)⁻¹ : ℝ) : EReal) *
                (((dist (IccExtend zero_le_one γs (h / (1 - s))) z' -
                  dist (γ ⟨s, hs_mem⟩) z') / (h / (1 - s)) : ℝ) : EReal) := by
          filter_upwards [Ioo_mem_nhdsGT h1s] with h ⟨hh0, hh1s⟩
          have hsh_mem : s + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hu_mem : h / (1 - s) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg hh0.le h1s.le, (div_le_one h1s).mpr hh1s.le⟩
          have hγs_eq : IccExtend zero_le_one γs (h / (1 - s)) =
              IccExtend zero_le_one γ (s + h) := by
            rw [IccExtend_of_mem zero_le_one γs hu_mem, IccExtend_of_mem zero_le_one γ hsh_mem]
            simp only [γs, subGeodesic_apply]
            congr 1; apply Subtype.ext; field_simp [h1s.ne']
          rw [hγs_eq, ← EReal.coe_mul]
          congr 1; dsimp only [f]
          rw [IccExtend_of_mem zero_le_one γ hs_mem]
          field_simp [h1s.ne', hh0.ne']
        rw [liminf_congr h_ev]
        have hscaled := liminf_const_mul_div_ge h1s hη_lim
        have halg : (1 - s)⁻¹ * (-(1 - ρ) * dist (γ ⟨s, hs_mem⟩) y') = -((1 - ρ) * dist x' y') := by
          rw [hdist_s]; field_simp [h1s.ne']
        rwa [halg] at hscaled
      have hres := sub_ge_neg_mul_of_liminf_ge (M := (1 - ρ) * dist x' y') t.2.1 hf_cont hdini
      dsimp only [f] at hres
      rw [IccExtend_of_mem zero_le_one γ t.2,
        IccExtend_of_mem zero_le_one γ (left_mem_Icc.mpr zero_le_one)] at hres
      have ht_eq : (⟨(t : ℝ), t.2⟩ : I) = t := rfl
      have h0_eq : (⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ : I) = 0 := rfl
      rw [ht_eq, h0_eq, hγ0] at hres
      have : -((1 - ρ) * dist x' y') * ((t : ℝ) - 0) = -(1 - ρ) * dist x' y' * (t : ℝ) := by ring
      linarith
    -- Dividing by `t > 0` for `t ∈ (0, t₀]` gives the `liminf` lower bound.
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ⟨ht0, htt₀⟩
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, htt₀.le.trans t₀.2.2⟩
    rw [IccExtend_of_mem zero_le_one γ ht_mem, EReal.coe_le_coe_iff, le_div_iff₀ ht0]
    exact h_dini_t ⟨t, ht_mem⟩ htt₀.le

end NonBranchingDefs

/-! ### 4. `C¹` Strictly Convex Norms are Locally-Uniformly Non-Branching
(`thm: C1ConvexNorm -> LocUnifNonBranch`) -/

section StrictlyConvexNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- **Proposition `thm: C1ConvexNorm -> LocUnifNonBranch`**: every strictly convex real normed
space whose norm `x ↦ ‖x‖` is `C¹` away from `0` is locally-uniformly non-branching (in both
the universal and existential senses). This specializes immediately to `ℝⁿ` with any `C¹`
strictly convex norm and to `EuclideanSpace ℝ (Fin n)`. -/
theorem isLocallyUniformlyNonBranching_of_contDiffOn_strictConvex
    (hC1 : ContDiffOn ℝ 1 (fun v : E ↦ ‖v‖) ({0}ᶜ : Set E)) :
    IsLocallyUniformlyNonBranching E := by
  intro x y z hyz heq
  have hxy_ne : x - y ≠ 0 := by
    intro h0
    have hxy0 : dist x y = 0 := by rw [dist_eq_norm, h0, norm_zero]
    have hxz0 : dist x z = 0 := heq ▸ hxy0
    exact hyz ((dist_eq_zero.mp hxy0).symm.trans (dist_eq_zero.mp hxz0))
  have hxz_ne : x - z ≠ 0 := by
    intro h0
    have hxz0 : dist x z = 0 := by rw [dist_eq_norm, h0, norm_zero]
    have hxy0 : dist x y = 0 := heq.trans hxz0
    exact hyz ((dist_eq_zero.mp hxy0).symm.trans (dist_eq_zero.mp hxz0))
  have hnorm_eq : ‖x - y‖ = ‖x - z‖ := by simpa only [dist_eq_norm] using heq
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
  set g : E → ℝ := fun v ↦ ‖v‖
  have hopen : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hdiff_at : ∀ u : E, u ≠ 0 → HasFDerivAt g (fderiv ℝ g u) u := fun u hu ↦
    (hC1.differentiableOn one_ne_zero u hu |>.differentiableAt (hopen.mem_nhds hu)).hasFDerivAt
  set L : E →L[ℝ] ℝ := fderiv ℝ g (x - z)
  have hL : HasFDerivAt g L (x - z) := hdiff_at (x - z) hxz_ne
  -- Step 1: `L v ≤ ‖v‖` for all `v : E`.
  have hL_le : ∀ v : E, L v ≤ ‖v‖ := by
    intro v
    have hline : HasDerivAt (fun t : ℝ ↦ ‖(x - z) + t • v‖) (L v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x - z) + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add (x - z)
      have hL0 : HasFDerivAt g L ((x - z) + (0 : ℝ) • v) := by simpa using hL
      exact hL0.comp_hasDerivAt 0 h1
    have htend : Tendsto (fun t : ℝ ↦ (‖(x - z) + t • v‖ - ‖x - z‖) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (L v)) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ (mem_Ioi.mp ht).ne'
      have h' := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left (nhdsWithin_mono 0 hsub)
      simpa [smul_eq_mul, div_eq_inv_mul] using h'
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htri : ‖(x - z) + t • v‖ - ‖x - z‖ ≤ t * ‖v‖ := by
      have := norm_add_le (x - z) (t • v)
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at this
      linarith
    exact (div_le_iff₀ ht).mpr (by linarith)
  -- Step 2: `L (x - z) = ‖x - z‖` by positive homogeneity.
  have hL_self : L (x - z) = ‖x - z‖ := by
    have hline : HasDerivAt (fun t : ℝ ↦ ‖(x - z) + t • (x - z)‖) (L (x - z)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x - z) + t • (x - z)) (x - z) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x - z) |>.const_add (x - z)
      have hL0 : HasFDerivAt g L ((x - z) + (0 : ℝ) • (x - z)) := by simpa using hL
      exact hL0.comp_hasDerivAt 0 h1
    have hline2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * ‖x - z‖) ‖x - z‖ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖x - z‖
    have hev : (fun t : ℝ ↦ ‖(x - z) + t • (x - z)‖) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ (1 + t) * ‖x - z‖) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      rw [show (x - z) + t • (x - z) = (1 + t) • (x - z) by rw [add_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.mp ht])]
    exact hline.unique (hline2.congr_of_eventuallyEq hev)
  -- Step 3: Strictly `L (x - y) < ‖x - y‖` by strict convexity (`y ≠ z`).
  have hL_lt : L (x - y) < ‖x - y‖ := by
    refine lt_of_le_of_ne (hL_le (x - y)) fun heq_L ↦ ?_
    have hsum_L : L ((x - y) + (x - z)) = ‖x - y‖ + ‖x - z‖ := by
      rw [map_add, heq_L, hL_self]
    have hnorm_sum : ‖(x - y) + (x - z)‖ = ‖x - y‖ + ‖x - z‖ :=
      le_antisymm (norm_add_le _ _) (hsum_L ▸ hL_le _)
    have heq_vec : x - y = x - z := eq_of_norm_eq_of_norm_add_eq hnorm_eq hnorm_sum
    exact hyz (sub_right_injective heq_vec)
  -- Equivalently, `-(1 - ρ) * ‖y - x‖ < L (y - x)` for some `ρ > 0`.
  have hLyx : -‖y - x‖ < L (y - x) := by
    have : L (y - x) = -L (x - y) := by rw [← map_neg, neg_sub]
    rw [this, norm_sub_rev]
    linarith
  let ρ : ℝ := (1 + L (y - x) / ‖y - x‖) / 2
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have hpos' : 0 < ‖y - x‖ := by rwa [norm_sub_rev]
    have h1 : -1 < L (y - x) / ‖y - x‖ := (lt_div_iff₀ hpos').mpr (by linarith)
    linarith
  -- Step 4: Continuity of `(x', y', z') ↦ fderiv ℝ g (x' - z') (y' - x') + (1 - ρ) * ‖y' - x'‖`
  -- near `(x, y, z)`.
  have hcont_fderiv : ContinuousOn (fderiv ℝ g) ({0}ᶜ : Set E) :=
    hC1.continuousOn_fderiv_of_isOpen hopen le_rfl
  let Φ : E × E × E → ℝ := fun p ↦ fderiv ℝ g (p.1 - p.2.2) (p.2.1 - p.1) + (1 - ρ) * ‖p.2.1 - p.1‖
  have hΦ_pos : 0 < Φ (x, y, z) := by
    dsimp only [Φ, ρ]
    have hpos' : 0 < ‖y - x‖ := by rwa [norm_sub_rev]
    have halg : (1 - (1 + L (y - x) / ‖y - x‖) / 2) * ‖y - x‖ = (‖y - x‖ - L (y - x)) / 2 := by
      field_simp [hpos'.ne']; ring
    rw [halg]
    linarith
  have hΦ_cont : ContinuousAt Φ (x, y, z) := by
    have hsub_cont : Continuous (fun p : E × E × E ↦ p.1 - p.2.2) :=
      continuous_fst.sub (continuous_snd.comp continuous_snd)
    have h1 : ContinuousAt (fun p : E × E × E ↦ fderiv ℝ g (p.1 - p.2.2)) (x, y, z) :=
      ContinuousAt.comp (g := fderiv ℝ g) (f := fun p : E × E × E ↦ p.1 - p.2.2)
        (hcont_fderiv.continuousAt (hopen.mem_nhds hxz_ne)) hsub_cont.continuousAt
    have h2 : ContinuousAt (fun p : E × E × E ↦ p.2.1 - p.1) (x, y, z) :=
      ((continuous_fst.comp continuous_snd).sub continuous_fst).continuousAt
    have h3 : ContinuousAt (fun p : E × E × E ↦ fderiv ℝ g (p.1 - p.2.2) (p.2.1 - p.1)) (x, y, z) :=
      ContinuousAt.clm_apply h1 h2
    exact h3.add (continuousAt_const.mul h2.norm)
  have hne_cont : ContinuousAt (fun p : E × E × E ↦ p.1 - p.2.2) (x, y, z) :=
    (continuous_fst.sub (continuous_snd.comp continuous_snd)).continuousAt
  have hnhds : {p : E × E × E | p.1 - p.2.2 ≠ 0 ∧ 0 < Φ p} ∈ 𝓝 (x, y, z) :=
    Filter.inter_mem (hne_cont.preimage_mem_nhds (hopen.mem_nhds hxz_ne))
      (hΦ_cont.preimage_mem_nhds (Ioi_mem_nhds hΦ_pos))
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨r, hr, hr_sub⟩ := hnhds
  refine ⟨r, hr, ρ, hρ_pos, fun x' hx' y' hy' z' hz' γ hγ hγ0 hγ1 ↦ ?_⟩
  -- Since `E` is strictly convex, `γ = segmentPath (x', y')`.
  have hγ_seg : γ = segmentPath (x', y') := by
    rw [← hγ0, ← hγ1]; exact eq_segmentPath_of_mem_geodesicPaths hγ
  have hmem_p : (x', y', z') ∈ ball (x, y, z) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt (mem_ball.mp hx') (max_lt (mem_ball.mp hy') (mem_ball.mp hz'))
  obtain ⟨hxz'_ne, hΦ'_pos⟩ := hr_sub hmem_p
  have hL' : HasFDerivAt g (fderiv ℝ g (x' - z')) (x' - z') := hdiff_at (x' - z') hxz'_ne
  have hline : HasDerivAt (fun t : ℝ ↦ ‖(x' - z') + t • (y' - x')‖)
      (fderiv ℝ g (x' - z') (y' - x')) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x' - z') + t • (y' - x')) (y' - x') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y' - x')).const_add (x' - z')
    have hL'0 : HasFDerivAt g (fderiv ℝ g (x' - z')) ((x' - z') + (0 : ℝ) • (y' - x')) := by
      simpa using hL'
    exact hL'0.comp_hasDerivAt 0 h1
  have hslope_tend : Tendsto
      (fun t : ℝ ↦ (‖(x' - z') + t • (y' - x')‖ - ‖x' - z'‖) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ g (x' - z') (y' - x'))) := by
    have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun t ht ↦ (mem_Ioi.mp ht).ne'
    have h' := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left (nhdsWithin_mono 0 hsub)
    simpa [smul_eq_mul, div_eq_inv_mul] using h'
  have hev_slope :
      (fun t : ℝ ↦ (dist (IccExtend zero_le_one γ t) z' - dist x' z') / t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ (‖(x' - z') + t • (y' - x')‖ - ‖x' - z'‖) / t) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    rw [IccExtend_of_mem zero_le_one γ ⟨ht0.le, ht1.le⟩, hγ_seg, segmentPath_apply,
      AffineMap.lineMap_apply_module, dist_eq_norm, dist_eq_norm]
    congr 3
    rw [sub_smul, one_smul, smul_sub]
    abel
  have htend_dist : Tendsto
      (fun t : ℝ ↦ (((dist (IccExtend zero_le_one γ t) z' - dist x' z') / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ g (x' - z') (y' - x') : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp (hslope_tend.congr' hev_slope.symm))
  rw [htend_dist.liminf_eq, EReal.coe_le_coe_iff]
  dsimp only [Φ] at hΦ'_pos
  rw [dist_eq_norm, norm_sub_rev]
  linarith

/-- **Euclidean space `EuclideanSpace ℝ (Fin n)` is locally-uniformly non-branching** (special
case of Proposition `thm: C1ConvexNorm -> LocUnifNonBranch`). -/
theorem isLocallyUniformlyNonBranching_euclideanSpace (n : ℕ) :
    IsLocallyUniformlyNonBranching (EuclideanSpace ℝ (Fin n)) := by
  refine isLocallyUniformlyNonBranching_of_contDiffOn_strictConvex ?_
  intro v hv
  exact (contDiffAt_norm ℝ (mem_compl_singleton_iff.mp hv)).contDiffWithinAt

end StrictlyConvexNorm

end Papers.arxiv_2410_22567
