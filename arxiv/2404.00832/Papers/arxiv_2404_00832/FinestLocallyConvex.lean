module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v3), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Tactic.Linarith

/-!
# The Finest Locally Convex Topology and Relative Interiors

This module formalizes Section 3 (`\label{sec:fintest-loc-conv-topo}`, lines 346–422) of
Stephan Weis, *A note on faces of convex sets* (`arXiv:2404.00832v3`), proved unconditionally
under standard Lean axioms on top of `TauCeti.finestLocallyConvexTopology` and Mathlib's
`intrinsicInterior`.

## Main declarations

- `Papers.«arxiv-2404.00832».continuous_lineMap_finestLocallyConvex`: continuity of affine lines
  `t ↦ x + t • v` into `(V, TauCeti.finestLocallyConvexTopology V)`.
- `Papers.«arxiv-2404.00832».isOpen_finestLocallyConvex_iff_isAlgebraicallyOpen`: a convex set
  `C ⊆ V` is open for `TauCeti.finestLocallyConvexTopology V` iff `IsAlgebraicallyOpen C`.
- `Papers.«arxiv-2404.00832».interior_finestLocallyConvex_eq_algebraicInterior`: for convex
  `K ⊆ V`, the topological interior for `TauCeti.finestLocallyConvexTopology V` equals
  `algebraicInterior K`.
- `Papers.«arxiv-2404.00832».affineFinestLocallyConvexTopology` and
  `Papers.«arxiv-2404.00832».affineFinestLocallyConvexTopology_eq_induced_vsub`: the intrinsic
  finest locally convex topology $\mathfrak{T}_\omega(A)$ on a nonempty affine subspace `A` and
  its independence of the basepoint `x₀ : A`.
- `Papers.«arxiv-2404.00832».affineFinestLocallyConvexTopology_eq_induced` (Proposition
  `\label{pro:char-ri-omega}`): $\mathfrak{T}_\omega(A)$ agrees with the subspace topology
  induced on `A` by `TauCeti.finestLocallyConvexTopology V`.
- `Papers.«arxiv-2404.00832».exists_complementary_subspace` (Remark `\label{rem:choice}`):
  existence of complementary linear subspaces in a real vector space.
- `Papers.«arxiv-2404.00832».intrinsicInterior_finestLocallyConvex_eq_rai` (Corollary
  `\label{cor:ri=rai}`): for convex `K ⊆ V` endowed with `TauCeti.finestLocallyConvexTopology V`,
  `intrinsicInterior ℝ K = rai K`.
- `Papers.«arxiv-2404.00832».nonempty_rai_of_finiteDimensional`: any nonempty convex set `K` whose
  affine hull has finite-dimensional direction has nonempty relative algebraic interior `rai K`.

## Source correspondence

- `2024-09-29-JOCA-2620.tex`, Section 3
  (`\label{sec:fintest-loc-conv-topo}`, lines 346–422).
-/

public section

open Set AffineSubspace TopologicalSpace Filter
open scoped Pointwise Convex Topology

namespace Papers.arxiv_2404_00832

section FinestLocallyConvex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every affine line `t ↦ x + t • v` is continuous from `ℝ` into `V` endowed with its finest
locally convex topology `TauCeti.finestLocallyConvexTopology V`. -/
theorem continuous_lineMap_finestLocallyConvex (x v : V) :
    @Continuous ℝ V inferInstance (TauCeti.finestLocallyConvexTopology V)
      (fun t : ℝ ↦ x + t • v) := by
  let : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma algebraicInterior_mono {S T : Set V} (hST : S ⊆ T) :
    algebraicInterior S ⊆ algebraicInterior T := by
  intro x hx
  refine ⟨hST hx.1, fun v ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := hx.2 v
  exact ⟨ε, hε, fun t ht ↦ hST (hball t ht)⟩

private lemma convex_algebraicInterior {K : Set V} (hK : Convex ℝ K) :
    Convex ℝ (algebraicInterior K) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, fun v ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := hx.2 v
  obtain ⟨ε₂, hε₂, hball₂⟩ := hy.2 v
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦ ?_⟩
  have ht₁ : |t| < ε₁ := lt_of_lt_of_le ht (min_le_left ε₁ ε₂)
  have ht₂ : |t| < ε₂ := lt_of_lt_of_le ht (min_le_right ε₁ ε₂)
  have hcomb : (a • x + b • y) + t • v = a • (x + t • v) + b • (y + t • v) := by
    calc
      (a • x + b • y) + t • v = (a • x + b • y) + (a + b) • (t • v) := by rw [hab, one_smul]
      _ = (a • x + b • y) + (a • (t • v) + b • (t • v)) := by rw [add_smul]
      _ = a • (x + t • v) + b • (y + t • v) := by rw [smul_add, smul_add]; abel
  rw [hcomb]
  exact hK (hball₁ t ht₁) (hball₂ t ht₂) ha hb hab

private lemma isAlgebraicallyOpen_algebraicInterior {K : Set V} (hK : Convex ℝ K) :
    IsAlgebraicallyOpen (algebraicInterior K) := by
  rw [isAlgebraicallyOpen_iff]
  intro x hx
  refine ⟨hx, fun v ↦ ?_⟩
  obtain ⟨ε, hε, hballv⟩ := hx.2 v
  refine ⟨ε / 2, half_pos hε, fun t ht ↦ ?_⟩
  refine ⟨hballv t (lt_trans ht (half_lt_self hε)), fun w ↦ ?_⟩
  obtain ⟨η, hη, hballw⟩ := hx.2 w
  refine ⟨η / 2, half_pos hη, fun r hr ↦ ?_⟩
  have h2t : |2 * t| < ε := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith
  have h2r : |2 * r| < η := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith
  have h1 : (1 / 2 : ℝ) • (2 * t) • v = t • v := by
    rw [smul_smul]
    congr 1
    ring
  have h2 : (1 / 2 : ℝ) • (2 * r) • w = r • w := by
    rw [smul_smul]
    congr 1
    ring
  have hmid : (x + t • v) + r • w =
      (1 / 2 : ℝ) • (x + (2 * t) • v) + (1 / 2 : ℝ) • (x + (2 * r) • w) := by
    calc
      (x + t • v) + r • w
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (2 * t) • v +
            (1 / 2 : ℝ) • (2 * r) • w := by rw [h1, h2]; norm_num
      _ = (1 / 2 : ℝ) • (x + (2 * t) • v) + (1 / 2 : ℝ) • (x + (2 * r) • w) := by
            rw [add_smul, smul_add, smul_add]; abel
  rw [hmid]
  exact hK (hballv (2 * t) h2t) (hballw (2 * r) h2r) (by norm_num) (by norm_num) (by norm_num)

private lemma convex_symmDiffAt {C : Set V} (hC : Convex ℝ C) (x₀ : V) :
    Convex ℝ {y : V | x₀ + y ∈ C ∧ x₀ - y ∈ C} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h1 : x₀ + (a • y₁ + b • y₂) = a • (x₀ + y₁) + b • (x₀ + y₂) := by
      calc
        x₀ + (a • y₁ + b • y₂) = (a + b) • x₀ + (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = a • (x₀ + y₁) + b • (x₀ + y₂) := by rw [add_smul, smul_add, smul_add]; abel
    rw [h1]
    exact hC hy₁.1 hy₂.1 ha hb hab
  · have h2 : x₀ - (a • y₁ + b • y₂) = a • (x₀ - y₁) + b • (x₀ - y₂) := by
      calc
        x₀ - (a • y₁ + b • y₂) = (a + b) • x₀ - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = a • (x₀ - y₁) + b • (x₀ - y₂) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [h2]
    exact hC hy₁.2 hy₂.2 ha hb hab

private lemma balanced_symmDiffAt {C : Set V} (hC : Convex ℝ C) {x₀ : V} (hx₀ : x₀ ∈ C) :
    Balanced ℝ {y : V | x₀ + y ∈ C ∧ x₀ - y ∈ C} := by
  intro a ha
  rw [Real.norm_eq_abs, abs_le] at ha
  rintro _ ⟨y, hy, rfl⟩
  rcases le_or_gt 0 a with ha0 | ha0
  · refine ⟨?_, ?_⟩
    · have h1 : (1 - a) • x₀ + a • (x₀ + y) = x₀ + a • y := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [← h1]
      exact hC hx₀ hy.1 (sub_nonneg.mpr ha.2) ha0 (sub_add_cancel 1 a)
    · have h2 : (1 - a) • x₀ + a • (x₀ - y) = x₀ - a • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← h2]
      exact hC hx₀ hy.2 (sub_nonneg.mpr ha.2) ha0 (sub_add_cancel 1 a)
  · refine ⟨?_, ?_⟩
    · have h1 : (1 - (-a)) • x₀ + (-a) • (x₀ - y) = x₀ + a • y := by
        rw [sub_smul, one_smul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add,
          add_assoc, add_neg_cancel_left]
      rw [← h1]
      exact hC hx₀ hy.2 (by linarith) (by linarith) (sub_add_cancel 1 (-a))
    · have h2 : (1 - (-a)) • x₀ + (-a) • (x₀ + y) = x₀ - a • y := by
        rw [sub_smul, one_smul, smul_add, neg_smul, neg_smul, sub_neg_eq_add,
          add_assoc, add_neg_cancel_left, sub_eq_add_neg]
      rw [← h2]
      exact hC hx₀ hy.1 (by linarith) (by linarith) (sub_add_cancel 1 (-a))

private lemma absorbent_symmDiffAt {C : Set V} {x₀ : V} (hx₀ : x₀ ∈ algebraicInterior C) :
    Absorbent ℝ {y : V | x₀ + y ∈ C ∧ x₀ - y ∈ C} := by
  rw [absorbent_iff_eventually_nhdsNE_zero]
  intro v
  obtain ⟨ε, hε, hball⟩ := hx₀.2 v
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with a ha
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
  refine ⟨hball a ha, ?_⟩
  rw [sub_eq_add_neg, ← neg_smul]
  exact hball (-a) (by simpa using ha)

private lemma finestLocallyConvex_le_seminorm_topology (p : Seminorm ℝ V) :
    TauCeti.finestLocallyConvexTopology V ≤
      (SeminormFamily.moduleFilterBasis (fun _ : Unit ↦ p)).topology := by
  let fam : SeminormFamily ℝ V Unit := fun _ ↦ p
  let : TopologicalSpace V := (SeminormFamily.moduleFilterBasis fam).topology
  have hwp : WithSeminorms fam := ⟨rfl⟩
  have : IsTopologicalAddGroup V := hwp.isTopologicalAddGroup
  have : ContinuousSMul ℝ V := hwp.continuousSMul
  have : LocallyConvexSpace ℝ V := hwp.toLocallyConvexSpace
  exact TauCeti.FinestLocallyConvexTopology.le _

private lemma ball_zero_mem_nhds_seminorm_topology (p : Seminorm ℝ V) :
    p.ball 0 1 ∈ @nhds V
      (SeminormFamily.moduleFilterBasis (fun _ : Unit ↦ p)).topology 0 := by
  let fam : SeminormFamily ℝ V Unit := fun _ ↦ p
  let : TopologicalSpace V := (SeminormFamily.moduleFilterBasis fam).topology
  have hwp : WithSeminorms fam := ⟨rfl⟩
  exact (hwp.mem_nhds_iff 0 _).mpr ⟨{()}, 1, zero_lt_one, by simp [fam]⟩

/-- A convex subset `C` of `V` is open in `TauCeti.finestLocallyConvexTopology V` if and only if
`C` is algebraically open. -/
theorem isOpen_finestLocallyConvex_iff_isAlgebraicallyOpen {C : Set V} (hC : Convex ℝ C) :
    @IsOpen V (TauCeti.finestLocallyConvexTopology V) C ↔ IsAlgebraicallyOpen C := by
  constructor
  · intro hopen
    rw [isAlgebraicallyOpen_iff]
    intro x hx
    refine ⟨hx, fun v ↦ ?_⟩
    have hcont := continuous_lineMap_finestLocallyConvex x v
    have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ x + t • v) ⁻¹' C := by simpa using hx
    have hpre_open : IsOpen ((fun t : ℝ ↦ x + t • v) ⁻¹' C) :=
      @Continuous.isOpen_preimage ℝ V inferInstance (TauCeti.finestLocallyConvexTopology V) _
        hcont C hopen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0
    refine ⟨ε, hε, fun t ht ↦ hball ?_⟩
    simpa [Real.dist_eq] using ht
  · intro halg
    rw [isAlgebraicallyOpen_iff] at halg
    let : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
    rw [@isOpen_iff_mem_nhds V (TauCeti.finestLocallyConvexTopology V)]
    intro x₀ hx₀
    let U : Set V := {y : V | x₀ + y ∈ C ∧ x₀ - y ∈ C}
    have hU0 : (0 : V) ∈ U := ⟨by simpa using hx₀, by simpa using hx₀⟩
    have hU_conv : Convex ℝ U := convex_symmDiffAt hC x₀
    have hU_bal : Balanced ℝ U := balanced_symmDiffAt hC hx₀
    have hU_abs : Absorbent ℝ U := absorbent_symmDiffAt (halg hx₀)
    let p : Seminorm ℝ V := gaugeSeminorm hU_bal hU_conv hU_abs
    have hball_finest : p.ball 0 1 ∈ @nhds V (TauCeti.finestLocallyConvexTopology V) 0 :=
      (nhds_mono (finestLocallyConvex_le_seminorm_topology p))
        (ball_zero_mem_nhds_seminorm_topology p)
    have hball_sub : (fun y : V ↦ x₀ + y) '' p.ball 0 1 ⊆ C := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Seminorm.mem_ball_zero] at hy
      exact (setOfPred_gauge_lt_one_subset_self hU_conv hU0 hU_abs hy).1
    have hmap : (fun y : V ↦ x₀ + y) '' p.ball 0 1 ∈
        @nhds V (TauCeti.finestLocallyConvexTopology V) x₀ := by
      have h := (@Homeomorph.addLeft V (TauCeti.finestLocallyConvexTopology V) _ _ x₀).isOpenMap
      have h' := h.image_mem_nhds hball_finest
      change (fun y : V ↦ x₀ + y) '' p.ball 0 1 ∈
        @nhds V (TauCeti.finestLocallyConvexTopology V) (x₀ + 0) at h'
      rwa [add_zero] at h'
    exact mem_of_superset hmap hball_sub

/-- For any convex set `K ⊆ V`, the topological interior of `K` with respect to
`TauCeti.finestLocallyConvexTopology V` coincides with `algebraicInterior K`. -/
theorem interior_finestLocallyConvex_eq_algebraicInterior {K : Set V} (hK : Convex ℝ K) :
    @interior V (TauCeti.finestLocallyConvexTopology V) K = algebraicInterior K := by
  let : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  apply Subset.antisymm
  · have hopen_alg : IsAlgebraicallyOpen (interior K) :=
      (isOpen_finestLocallyConvex_iff_isAlgebraicallyOpen hK.interior).mp isOpen_interior
    exact hopen_alg.subset.trans (algebraicInterior_mono interior_subset)
  · have hopen : IsOpen (algebraicInterior K) :=
      (isOpen_finestLocallyConvex_iff_isAlgebraicallyOpen (convex_algebraicInterior hK)).mpr
        (isAlgebraicallyOpen_algebraicInterior hK)
    exact interior_maximal (algebraicInterior_subset K) hopen

/-- The intrinsic finest locally convex topology $\mathfrak{T}_\omega(A)$ on a nonempty affine
subspace `A : AffineSubspace ℝ V`, induced from `TauCeti.finestLocallyConvexTopology A.direction`
via the affine isomorphism `p ↦ p -ᵥ Classical.arbitrary A : A ≃ᵃ[ℝ] A.direction`. -/
@[expose, instance_reducible]
noncomputable def affineFinestLocallyConvexTopology (A : AffineSubspace ℝ V) [Nonempty A] :
    TopologicalSpace A :=
  TopologicalSpace.induced (fun p : A ↦ p -ᵥ Classical.arbitrary A)
    (TauCeti.finestLocallyConvexTopology A.direction)

/-- Definitional unfolding of `affineFinestLocallyConvexTopology`. -/
theorem affineFinestLocallyConvexTopology_def (A : AffineSubspace ℝ V) [Nonempty A] :
    affineFinestLocallyConvexTopology A =
      TopologicalSpace.induced (fun p : A ↦ p -ᵥ Classical.arbitrary A)
        (TauCeti.finestLocallyConvexTopology A.direction) := rfl

/-- `affineFinestLocallyConvexTopology A` is independent of the chosen basepoint `x₀ : A`. -/
theorem affineFinestLocallyConvexTopology_eq_induced_vsub (A : AffineSubspace ℝ V)
    [Nonempty A] (x₀ : A) :
    affineFinestLocallyConvexTopology A =
      TopologicalSpace.induced (fun p : A ↦ p -ᵥ x₀)
        (TauCeti.finestLocallyConvexTopology A.direction) := by
  let : TopologicalSpace A.direction := TauCeti.finestLocallyConvexTopology A.direction
  let c : A.direction := Classical.arbitrary A -ᵥ x₀
  have hcomp : (fun p : A ↦ p -ᵥ x₀) = (Homeomorph.addRight c) ∘
      (fun p : A ↦ p -ᵥ Classical.arbitrary A) := by
    ext p
    simp [c, vsub_add_vsub_cancel]
  rw [affineFinestLocallyConvexTopology_def, hcomp, ← induced_compose,
    (Homeomorph.addRight c).induced_eq]

/-- Basepoint-independence of `affineFinestLocallyConvexTopology A` phrased for `x₀ ∈ A`. -/
theorem affineFinestLocallyConvexTopology_eq_induced_vsub_of_mem {A : AffineSubspace ℝ V}
    [Nonempty A] {x₀ : V} (hx₀ : x₀ ∈ A) :
    affineFinestLocallyConvexTopology A =
      TopologicalSpace.induced (fun p : A ↦ p -ᵥ (⟨x₀, hx₀⟩ : A))
        (TauCeti.finestLocallyConvexTopology A.direction) :=
  affineFinestLocallyConvexTopology_eq_induced_vsub A ⟨x₀, hx₀⟩

/-- Proposition `\label{pro:char-ri-omega}`: for every nonempty affine subspace `A` of `V`,
the intrinsic finest locally convex topology `affineFinestLocallyConvexTopology A` coincides with
the subspace topology induced on `A` by `TauCeti.finestLocallyConvexTopology V`. -/
theorem affineFinestLocallyConvexTopology_eq_induced (A : AffineSubspace ℝ V) [Nonempty A] :
    affineFinestLocallyConvexTopology A =
      @instTopologicalSpaceSubtype V (· ∈ A) (TauCeti.finestLocallyConvexTopology V) := by
  let x₀ : A := Classical.arbitrary A
  let tV : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  let tD : TopologicalSpace A.direction := TauCeti.finestLocallyConvexTopology A.direction
  apply le_antisymm
  · change affineFinestLocallyConvexTopology A ≤ TopologicalSpace.induced (Subtype.val : A → V) tV
    rw [← continuous_iff_le_induced]
    have hval : (Subtype.val : A → V) =
        (fun v : A.direction ↦ (x₀ : V) + (A.direction.subtype v)) ∘
          (fun p : A ↦ p -ᵥ x₀) := by
      ext p
      change (p : V) = (x₀ : V) + ((p : V) - (x₀ : V))
      exact (add_sub_cancel (x₀ : V) (p : V)).symm
    rw [hval]
    have h1 : @Continuous A A.direction (affineFinestLocallyConvexTopology A) tD
        (fun p : A ↦ p -ᵥ x₀) := by
      rw [affineFinestLocallyConvexTopology_eq_induced_vsub A x₀]
      exact continuous_induced_dom
    have h2 : @Continuous A.direction V tD tV
        (fun v : A.direction ↦ (x₀ : V) + (A.direction.subtype v)) :=
      (@continuous_const A.direction V tD tV (x₀ : V)).add
        (TauCeti.FinestLocallyConvexTopology.continuous A.direction.subtype)
    exact @Continuous.comp A A.direction V (affineFinestLocallyConvexTopology A) tD tV _ _ h2 h1
  · obtain ⟨B, hAB⟩ := Submodule.exists_isCompl A.direction
    let e := Submodule.prodEquivOfIsCompl A.direction B hAB
    let π : V →ₗ[ℝ] A.direction := (LinearMap.fst ℝ A.direction B).comp e.symm.toLinearMap
    have hπ_cont : @Continuous V A.direction tV tD π :=
      TauCeti.FinestLocallyConvexTopology.continuous π
    let ψ : V → A.direction := fun y ↦ π (y - (x₀ : V))
    have hψ_cont : @Continuous V A.direction tV tD ψ :=
      hπ_cont.comp ((@continuous_id V tV).sub (@continuous_const V V tV tV (x₀ : V)))
    have hψ_comp : ψ ∘ (Subtype.val : A → V) = fun p : A ↦ p -ᵥ x₀ := by
      ext p
      have hp : (p : V) - (x₀ : V) = ((p -ᵥ x₀ : A.direction) : V) := rfl
      have he : e (p -ᵥ x₀, (0 : B)) = ((p -ᵥ x₀ : A.direction) : V) := by
        change ((p -ᵥ x₀ : A.direction) : V) + ((0 : B) : V) = _
        simp
      simp only [Function.comp_apply, ψ, hp, ← he, π, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.fst_apply]
    rw [affineFinestLocallyConvexTopology_eq_induced_vsub A x₀, ← hψ_comp, ← induced_compose]
    exact induced_mono (continuous_iff_le_induced.mp hψ_cont)

end FinestLocallyConvex

/-- Remark `\label{rem:choice}`: every linear subspace `S` of a real vector space `V` admits a
complementary linear subspace `S'`. -/
theorem exists_complementary_subspace (V : Type*) [AddCommGroup V] [Module ℝ V]
    (S : Submodule ℝ V) : ∃ S' : Submodule ℝ V, IsCompl S S' :=
  Submodule.exists_isCompl S

section FinestLocallyConvex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Corollary `\label{cor:ri=rai}`: for any convex subset `K` of a real vector space `V` endowed
with `TauCeti.finestLocallyConvexTopology V`, the topological relative interior
`intrinsicInterior ℝ K` coincides with the relative algebraic interior `rai K`. -/
theorem intrinsicInterior_finestLocallyConvex_eq_rai {K : Set V} (hK : Convex ℝ K) :
    @intrinsicInterior ℝ V V _ _ _ (TauCeti.finestLocallyConvexTopology V) _ K = rai K := by
  let tV : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [@intrinsicInterior_empty ℝ V V _ _ _ tV _]
  · let A : AffineSubspace ℝ V := affineSpan ℝ K
    have : Nonempty A := (hKne.mono (subset_affineSpan ℝ K)).to_subtype
    let x₀ : A := Classical.arbitrary A
    let φ : A ≃ᵃ[ℝ] A.direction := (AffineEquiv.vaddConst ℝ x₀).symm
    let K₀ : Set A.direction := φ '' ((↑) ⁻¹' K : Set A)
    have hK₀_eq : K₀ = (A.subtype.comp φ.symm.toAffineMap) ⁻¹' K := by
      ext v
      refine ⟨?_, fun hv ↦ ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩
      rintro ⟨p, hpK, rfl⟩
      simpa using hpK
    have hK₀_conv : Convex ℝ K₀ := by
      rw [hK₀_eq]
      exact hK.affine_preimage (A.subtype.comp φ.symm.toAffineMap)
    have hφ_apply : ∀ p : A, φ p = p -ᵥ x₀ := fun _ ↦ rfl
    let tA : TopologicalSpace A := @instTopologicalSpaceSubtype V (· ∈ A) tV
    let tD : TopologicalSpace A.direction := TauCeti.finestLocallyConvexTopology A.direction
    have htopA : tA = TopologicalSpace.induced φ tD := by
      dsimp only [tA]
      rw [← affineFinestLocallyConvexTopology_eq_induced A,
        affineFinestLocallyConvexTopology_eq_induced_vsub A x₀]
      rfl
    let hφ_homeo : @Homeomorph A A.direction tA tD :=
      { toEquiv := φ.toEquiv
        continuous_toFun := by
          rw [htopA]
          exact continuous_induced_dom
        continuous_invFun := by
          rw [htopA, continuous_induced_rng]
          have hid : (φ ∘ φ.invFun : A.direction → A.direction) = id := funext φ.apply_symm_apply
          rw [hid]
          exact @continuous_id A.direction tD }
    have hintK₀ : @interior A.direction tD K₀ = algebraicInterior K₀ :=
      interior_finestLocallyConvex_eq_algebraicInterior hK₀_conv
    have hintA : @interior A tA ((↑) ⁻¹' K : Set A) = φ ⁻¹' algebraicInterior K₀ := by
      have hpre : φ ⁻¹' K₀ = ((↑) ⁻¹' K : Set A) :=
        φ.toEquiv.preimage_image ((↑) ⁻¹' K : Set A)
      rw [← hpre]
      change @interior A tA (hφ_homeo ⁻¹' K₀) = hφ_homeo ⁻¹' algebraicInterior K₀
      rw [← hφ_homeo.preimage_interior, hintK₀]
    ext x
    rw [@mem_intrinsicInterior ℝ V V _ _ _ tV _, mem_rai, hintA]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpK : (p : V) ∈ K := by
        change p ∈ ((↑) ⁻¹' K : Set A)
        rw [← φ.toEquiv.preimage_image ((↑) ⁻¹' K : Set A)]
        exact hp.1
      refine ⟨hpK, fun v hv ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := hp.2 ⟨v, hv⟩
      refine ⟨ε, hε, fun t ht ↦ ?_⟩
      have hmem : φ p + t • (⟨v, hv⟩ : A.direction) ∈ K₀ := hball t ht
      have hshift : φ p + t • (⟨v, hv⟩ : A.direction) =
          φ ((t • (⟨v, hv⟩ : A.direction)) +ᵥ p) := by
        simp [hφ_apply, vadd_vsub_assoc, add_comm]
      rw [hshift] at hmem
      obtain ⟨q, hqK, hqeq⟩ := hmem
      have hq : q = (t • (⟨v, hv⟩ : A.direction)) +ᵥ p := φ.injective hqeq
      have hval : ((t • (⟨v, hv⟩ : A.direction) +ᵥ p : A) : V) = (p : V) + t • v := by
        simp [add_comm]
      rw [← hval, ← hq]
      exact hqK
    · rintro ⟨hxK, hdir⟩
      let p : A := ⟨x, subset_affineSpan ℝ K hxK⟩
      refine ⟨p, ?_, rfl⟩
      refine ⟨⟨p, hxK, rfl⟩, fun w ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := hdir (w : V) w.2
      refine ⟨ε, hε, fun t ht ↦ ?_⟩
      have hpt : (p : V) + t • (w : V) ∈ K := hball t ht
      have hval : ((t • w +ᵥ p : A) : V) = (p : V) + t • (w : V) := by
        simp [add_comm]
      refine ⟨t • w +ᵥ p, by simpa [hval] using hpt, ?_⟩
      simp [hφ_apply, vadd_vsub_assoc, add_comm]

/-- Any nonempty convex subset `K` of a real vector space `V` whose affine hull has
finite-dimensional direction has nonempty relative algebraic interior `rai K`. -/
theorem nonempty_rai_of_finiteDimensional {K : Set V} (hK : Convex ℝ K) (hKne : K.Nonempty)
    [FiniteDimensional ℝ (affineSpan ℝ K).direction] :
    (rai K).Nonempty := by
  rw [← intrinsicInterior_finestLocallyConvex_eq_rai hK]
  let tV : TopologicalSpace V := TauCeti.finestLocallyConvexTopology V
  let A : AffineSubspace ℝ V := affineSpan ℝ K
  obtain ⟨x₀, hx₀⟩ := hKne
  have : Nonempty K := ⟨⟨x₀, hx₀⟩⟩
  have : Nonempty A := ⟨⟨x₀, subset_affineSpan ℝ K hx₀⟩⟩
  let p₀ : A := ⟨x₀, subset_affineSpan ℝ K hx₀⟩
  let φ : A ≃ᵃ[ℝ] A.direction := (AffineEquiv.vaddConst ℝ p₀).symm
  let K₀ : Set A.direction := φ '' ((↑) ⁻¹' K : Set A)
  have hK₀_eq : K₀ = (A.subtype.comp φ.symm.toAffineMap) ⁻¹' K := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨φ.symm v, hv, φ.apply_symm_apply v⟩⟩
    rintro ⟨p, hpK, rfl⟩
    simpa using hpK
  have hK₀_conv : Convex ℝ K₀ := by
    rw [hK₀_eq]
    exact hK.affine_preimage (A.subtype.comp φ.symm.toAffineMap)
  have hK₀_ne : K₀.Nonempty := ⟨φ p₀, p₀, hx₀, rfl⟩
  let b := Module.Free.chooseBasis ℝ A.direction
  let E₁ := Module.Free.ChooseBasisIndex ℝ A.direction → ℝ
  let K₁ : Set E₁ := b.equivFun '' K₀
  have hK₁_conv : Convex ℝ K₁ := hK₀_conv.linear_image b.equivFun.toLinearMap
  have hK₁_ne : K₁.Nonempty := hK₀_ne.image _
  obtain ⟨y₁, hy₁⟩ := hK₁_ne.intrinsicInterior hK₁_conv
  have hspanK₀ : affineSpan ℝ K₀ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hpre_top : affineSpan ℝ ((↑) ⁻¹' K : Set A) = ⊤ := affineSpan_coe_preimage_eq_top K
    have hv_mem : φ.symm v ∈ affineSpan ℝ ((↑) ⁻¹' K : Set A) := by rw [hpre_top]; trivial
    change v ∈ affineSpan ℝ ((φ : A →ᵃ[ℝ] A.direction) '' ((↑) ⁻¹' K : Set A))
    rw [← AffineSubspace.map_span (φ : A →ᵃ[ℝ] A.direction)]
    exact ⟨φ.symm v, hv_mem, φ.apply_symm_apply v⟩
  have hspanK₁ : affineSpan ℝ K₁ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_mem : b.equivFun.symm z ∈ affineSpan ℝ K₀ := by rw [hspanK₀]; trivial
    change z ∈ affineSpan ℝ ((b.equivFun.toAffineEquiv : A.direction →ᵃ[ℝ] E₁) '' K₀)
    rw [← AffineSubspace.map_span (b.equivFun.toAffineEquiv : A.direction →ᵃ[ℝ] E₁)]
    exact ⟨b.equivFun.symm z, hz_mem, b.equivFun.apply_symm_apply z⟩
  have hy₁_int : y₁ ∈ interior K₁ := by
    rw [mem_intrinsicInterior] at hy₁
    obtain ⟨z, hz, rfl⟩ := hy₁
    have hopen_sub : IsOpen ((affineSpan ℝ K₁ : AffineSubspace ℝ E₁) : Set E₁) := by
      rw [hspanK₁]
      exact isOpen_univ
    exact interior_maximal
      ((image_mono interior_subset).trans (image_preimage_subset _ _))
      (hopen_sub.isOpenEmbedding_subtypeVal.isOpenMap
        (interior ((↑) ⁻¹' K₁ : Set (affineSpan ℝ K₁))) isOpen_interior) ⟨z, hz, rfl⟩
  let tD : TopologicalSpace A.direction := TauCeti.finestLocallyConvexTopology A.direction
  let w₀ : A.direction := b.equivFun.symm y₁
  have hw₀_nhds : K₀ ∈ @nhds A.direction tD w₀ := by
    have hcont : @Continuous A.direction E₁ tD inferInstance
        (b.equivFun : A.direction →ₗ[ℝ] E₁) :=
      TauCeti.FinestLocallyConvexTopology.continuous (b.equivFun : A.direction →ₗ[ℝ] E₁)
    have hpre : b.equivFun ⁻¹' K₁ = K₀ := b.equivFun.toEquiv.preimage_image K₀
    rw [← hpre]
    refine hcont.continuousAt.preimage_mem_nhds ?_
    have hw₀_eq : (b.equivFun : A.direction →ₗ[ℝ] E₁) w₀ = y₁ := b.equivFun.apply_symm_apply y₁
    rw [hw₀_eq]
    exact mem_interior_iff_mem_nhds.mp hy₁_int
  have hw₀_int : w₀ ∈ @interior A.direction tD K₀ :=
    (@mem_interior_iff_mem_nhds A.direction tD w₀ K₀).mpr hw₀_nhds
  let tA : TopologicalSpace A := @instTopologicalSpaceSubtype V (· ∈ A) tV
  let p : A := φ.symm w₀
  have hp_int : p ∈ @interior A tA ((↑) ⁻¹' K : Set A) := by
    have htopA : tA = TopologicalSpace.induced φ tD := by
      dsimp only [tA]
      rw [← affineFinestLocallyConvexTopology_eq_induced A,
        affineFinestLocallyConvexTopology_eq_induced_vsub A p₀]
      rfl
    let hφ_homeo : @Homeomorph A A.direction tA tD :=
      { toEquiv := φ.toEquiv
        continuous_toFun := by
          rw [htopA]
          exact continuous_induced_dom
        continuous_invFun := by
          rw [htopA, continuous_induced_rng]
          have hid : (φ ∘ φ.invFun : A.direction → A.direction) = id := funext φ.apply_symm_apply
          rw [hid]
          exact @continuous_id A.direction tD }
    have hpre : φ ⁻¹' K₀ = ((↑) ⁻¹' K : Set A) := φ.toEquiv.preimage_image ((↑) ⁻¹' K : Set A)
    rw [← hpre]
    change p ∈ @interior A tA (hφ_homeo ⁻¹' K₀)
    rw [← hφ_homeo.preimage_interior, mem_preimage]
    have hp_eq : hφ_homeo p = w₀ := φ.apply_symm_apply w₀
    rw [hp_eq]
    exact hw₀_int
  exact ⟨(p : V), p, hp_int, rfl⟩

end FinestLocallyConvex

end Papers.arxiv_2404_00832
