module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. N. Mikhailov, "Gromov-Hausdorff
   distances between normed spaces", arXiv:2407.01388, https://arxiv.org/abs/2407.01388v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_01388/README.md.
-/

public import Papers.arxiv_2407_01388.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Completion

import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Finite-Dimensional Normed Spaces at Finite Gromov–Hausdorff Distance

This module formalizes Section 3 ("Finite-dimensional case") of I. N. Mikhailov,
*"Gromov--Hausdorff distances between normed spaces"* (`arXiv:2407.01388`), in Lean with standard
axioms.

## Main declarations

- Map distortion API:
  `Papers.arxiv_2407_01388.mapDistortion`, `Papers.arxiv_2407_01388.mapDistortion_def`,
  `Papers.arxiv_2407_01388.mapDistortion_nonneg`,
  `Papers.arxiv_2407_01388.ofReal_mapDistortion`,
  `Papers.arxiv_2407_01388.abs_dist_sub_le_mapDistortion`,
  `Papers.arxiv_2407_01388.ghEDist_range_le_half_mapEDistortion`.
- Isometric embeddability from vanishing distortion and finite-dimensional GH rigidity:
  `Papers.arxiv_2407_01388.compactSpace_completion_and_isometry_of_tendsto_mapEDistortion`,
  `Papers.arxiv_2407_01388.compactSpace_completion_and_isometry_of_tendsto_mapDistortion`,
  `Papers.arxiv_2407_01388.ghEDist_eq_zero_of_lt_top`,
  `Papers.arxiv_2407_01388.ghDist_eq_zero_of_ghEDist_lt_top`,
  `Papers.arxiv_2407_01388.nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional`.
- Nets of non-isometric spaces and the $\mathbb{Z}^2$ lattice example:
  `Papers.arxiv_2407_01388.ghEDist_cover_eq_top_of_not_isometric_finiteDimensional`,
  `Papers.arxiv_2407_01388.not_nonempty_isometryEquiv_euclideanTwo_piFinTwo`,
  `Papers.arxiv_2407_01388.intLatticeEuclideanTwo`,
  `Papers.arxiv_2407_01388.intLatticeSupTwo`,
  `Papers.arxiv_2407_01388.ghEDist_intLatticeEuclideanTwo_intLatticeSupTwo`,
  `Papers.arxiv_2407_01388.exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero`.

## Source correspondence

In `main.tex` (Introduction line 101 and Section 3, lines 184–220):
- Map distortion (line 101): `mapDistortion`, `mapDistortion_def`, `mapDistortion_nonneg`,
  `ofReal_mapDistortion`, `abs_dist_sub_le_mapDistortion`,
  `ghEDist_range_le_half_mapEDistortion`.
- Theorem `\label{theorem: base-lemma}` (lines 191–198):
  `compactSpace_completion_and_isometry_of_tendsto_mapEDistortion`,
  `compactSpace_completion_and_isometry_of_tendsto_mapDistortion`.
- Lemma `\label{lemma: lessthaninf}` (lines 200–206):
  `ghEDist_eq_zero_of_lt_top`, `ghDist_eq_zero_of_ghEDist_lt_top`.
- Theorem `\label{theorem: base-iso}` (lines 208–217):
  `nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional`.
- Example 1 (line 219): `ghEDist_cover_eq_top_of_not_isometric_finiteDimensional`,
  `not_nonempty_isometryEquiv_euclideanTwo_piFinTwo`, `intLatticeEuclideanTwo`,
  `intLatticeSupTwo`, `ghEDist_intLatticeEuclideanTwo_intLatticeSupTwo`,
  `exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero`.

## Formalization Notes

In `main.tex` (`arXiv:2407.01388`, line 219), the opening sentence
of Example 1 asserts $\mathrm{d}_{\mathrm{GH}}(\sigma_1, \sigma_2) = \infty$ for nets in
arbitrary non-isometric normed spaces $X$ and $Y$, omitting the finite-dimensionality hypothesis
established in Theorem `\label{theorem: base-iso}`. When $X$ and $Y$ are allowed to be
infinite-dimensional, the conclusion need not hold
(`exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero` constructs $\ell^2(\mathbb{N})$ and its
dense subspace of finitely supported sequences, which are non-isometric yet lie at
Gromov–Hausdorff distance $0$); under the finite-dimensionality hypothesis, the statement holds
(`ghEDist_cover_eq_top_of_not_isometric_finiteDimensional`).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_01388

/-! ### Map Distortion API -/

section MapDistortion

/-- Real-valued distortion $\mathrm{dis}(f) = (\mathrm{edis}(f)).\mathrm{toReal}$ of a map
$f : X \to Y$ between pseudometric spaces (taking value `0` when `Metric.mapEDistortion f = ⊤`). -/
noncomputable def mapDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : ℝ :=
  (Metric.mapEDistortion f).toReal

/-- Equational unfolding of `mapDistortion`. -/
theorem mapDistortion_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : mapDistortion f = (Metric.mapEDistortion f).toReal :=
  rfl

/-- `mapDistortion` is always nonnegative. -/
theorem mapDistortion_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : 0 ≤ mapDistortion f :=
  ENNReal.toReal_nonneg

/-- When `Metric.mapEDistortion f ≠ ⊤`, `ENNReal.ofReal (mapDistortion f)` recovers
`Metric.mapEDistortion f`. -/
theorem ofReal_mapDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Metric.mapEDistortion f ≠ ⊤) :
    ENNReal.ofReal (mapDistortion f) = Metric.mapEDistortion f :=
  ENNReal.ofReal_toReal hf

/-- When `Metric.mapEDistortion f ≠ ⊤`, the distance distortion between any two points under `f`
is at most `mapDistortion f`. -/
theorem abs_dist_sub_le_mapDistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Metric.mapEDistortion f ≠ ⊤) (x x' : X) :
    |dist x x' - dist (f x) (f x')| ≤ mapDistortion f := by
  rw [mapDistortion_def]
  have hed : ENNReal.ofReal |dist x x' - dist (f x) (f x')| ≤ Metric.mapEDistortion f := by
    simpa only [edist_dist, Real.dist_eq] using Metric.edist_dist_le_mapEDistortion f x x'
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hf hed

/-- The extended Gromov–Hausdorff distance between `X` and `Set.range f` is at most half of
`Metric.mapEDistortion f`. -/
theorem ghEDist_range_le_half_mapEDistortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (f : X → Y) :
    ghEDist X (Set.range f) ≤ Metric.mapEDistortion f / 2 := by
  let R : Set (X × Set.range f) := {p | (p.2 : Y) = f p.1}
  have hR : Metric.IsCorrespondence R :=
    ⟨fun x ↦ ⟨⟨f x, x, rfl⟩, rfl⟩, fun ⟨_, x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  refine (ghEDist_le_half_edistortion hR).trans ?_
  gcongr
  rw [Metric.edistortion_le_iff]
  rintro ⟨x₁, ⟨y₁, hy₁⟩⟩ (h₁ : y₁ = f x₁) ⟨x₂, ⟨y₂, hy₂⟩⟩ (h₂ : y₂ = f x₂)
  subst h₁ h₂
  simpa only [Subtype.dist_eq] using Metric.edist_dist_le_mapEDistortion f x₁ x₂

end MapDistortion

/-! ### Isometric Embeddability from Vanishing Distortion -/

section BaseLemma

/-- If a bounded metric space `X` admits maps `f n : X → V` into a finite-dimensional real normed
space `V` whose extended distortions are bounded by a positive sequence `ε n → 0`, then the
completion of `X` is compact and both `X` and its completion embed isometrically into `V`. -/
theorem compactSpace_completion_and_isometry_of_tendsto_mapEDistortion
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace X] [BoundedSpace X]
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0))
    {f : ℕ → X → V}
    (hf : ∀ n, Metric.mapEDistortion (f n) ≤ ENNReal.ofReal (ε n)) :
    CompactSpace (UniformSpace.Completion X) ∧
      (∃ g : X → V, Isometry g) ∧
      (∃ g' : UniformSpace.Completion X → V, Isometry g') := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h_empty : IsEmpty (UniformSpace.Completion X) := ⟨fun y ↦ by
      have hr : Set.range ((↑) : X → UniformSpace.Completion X) = ∅ :=
        Set.range_eq_empty ((↑) : X → UniformSpace.Completion X)
      have huniv : (Set.univ : Set (UniformSpace.Completion X)) = ∅ := by
        rw [← UniformSpace.Completion.denseRange_coe.closure_range, hr, closure_empty]
      simpa [huniv] using Set.mem_univ y⟩
    refine ⟨⟨IsCompact.of_isClosed_subset isCompact_empty isClosed_univ fun y _ ↦
        (h_empty.false y).elim⟩,
      ⟨IsEmpty.elim hX, Isometry.of_dist_eq fun x ↦ (hX.false x).elim⟩,
      ⟨IsEmpty.elim h_empty, Isometry.of_dist_eq fun y ↦ (h_empty.false y).elim⟩⟩
  · obtain ⟨x₀⟩ := hX
    let g : ℕ → X → V := fun n x ↦ f n x - f n x₀
    have hg0 : ∀ n, g n x₀ = 0 := fun n ↦ sub_self (f n x₀)
    have hg_edis : ∀ n, Metric.mapEDistortion (g n) ≤ ENNReal.ofReal (ε n) := fun n ↦ by
      have heq : Metric.mapEDistortion (g n) = Metric.mapEDistortion (f n) := by
        simp only [Metric.mapEDistortion_def, g, dist_sub_right]
      exact heq.symm ▸ hf n
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim 1 zero_lt_one
    let S : Finset ℕ := Finset.range (N + 1)
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    let C : ℝ := S.sup' hS ε + 1
    have hC_pos : 0 < C := by
      have h0 : ε 0 ≤ S.sup' hS ε :=
        Finset.le_sup' ε (Finset.mem_range.mpr (Nat.zero_lt_succ N))
      linarith [hε_pos 0]
    have hε_le_C : ∀ n, ε n ≤ C := fun n ↦ by
      by_cases hn : n < N + 1
      · have := Finset.le_sup' ε (Finset.mem_range.mpr hn)
        linarith
      · have hlt := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hlt
        have h0 : ε 0 ≤ S.sup' hS ε :=
          Finset.le_sup' ε (Finset.mem_range.mpr (Nat.zero_lt_succ N))
        linarith [hε_pos 0]
    let R : ℝ := Metric.diam (Set.univ : Set X) + C
    have hR_pos : 0 < R := add_pos_of_nonneg_of_pos Metric.diam_nonneg hC_pos
    let B : Set V := Metric.closedBall (0 : V) R
    have hg_mem : ∀ n x, g n x ∈ B := fun n x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_zero_right (g n x), ← hg0 n]
      have hed : ENNReal.ofReal |dist x x₀ - dist (g n x) (g n x₀)| ≤ ENNReal.ofReal (ε n) := by
        simpa only [edist_dist, Real.dist_eq] using
          (Metric.edist_dist_le_mapEDistortion (g n) x x₀).trans (hg_edis n)
      have habs : |dist x x₀ - dist (g n x) (g n x₀)| ≤ ε n :=
        (ENNReal.ofReal_le_ofReal_iff (hε_pos n).le).mp hed
      have hdiam : dist x x₀ ≤ Metric.diam (Set.univ : Set X) :=
        Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ trivial trivial
      linarith [(abs_le.mp habs).1, hε_le_C n]
    have hcl_sub : ∀ n, closure (Set.range (g n)) ⊆ B := fun n ↦
      Metric.isClosed_closedBall.closure_subset_iff.mpr <| by
        rintro _ ⟨x, rfl⟩
        exact hg_mem n x
    have hB_comp : CompactSpace B :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) R)
    let Xn : ℕ → Hyperspace B := fun n ↦
      { carrier := Subtype.val ⁻¹' closure (Set.range (g n))
        nonempty' := ⟨⟨0, Metric.mem_closedBall_self hR_pos.le⟩, subset_closure ⟨x₀, hg0 n⟩⟩
        isClosed' := isClosed_closure.preimage continuous_subtype_val
        isBounded' := isCompact_univ.isBounded.subset (Set.subset_univ _) }
    obtain ⟨A, -, φ, hφ, hlim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (Hyperspace B))).isSeqCompact
        (x := Xn) (fun _ ↦ Set.mem_univ _)
    have h_gh_Xn_cl : ∀ k, ghEDist ↥(Xn k) (closure (Set.range (g k))) = 0 := fun k ↦ by
      refine le_antisymm ?_ bot_le
      let ι₁ : ↥(Xn k) → V := fun y ↦ y.1.1
      let ι₂ : ↥(closure (Set.range (g k))) → V := Subtype.val
      have hι₁ : Isometry ι₁ := isometry_subtype_coe.comp isometry_subtype_coe
      have hι₂ : Isometry ι₂ := isometry_subtype_coe
      have hr₁ : Set.range ι₁ = closure (Set.range (g k)) := by
        ext v
        constructor
        · rintro ⟨⟨⟨u, hu⟩, hmem⟩, rfl⟩
          exact hmem
        · intro hv
          exact ⟨⟨⟨v, hcl_sub k hv⟩, hv⟩, rfl⟩
      have hr₂ : Set.range ι₂ = closure (Set.range (g k)) := Subtype.range_coe
      have hle := ghEDist_le_hausdorffEDist_of_isometry hι₁ hι₂
      simpa only [hr₁, hr₂, Metric.hausdorffEDist_self] using hle
    have h_gh_X_A : ghEDist X ↥A = 0 := by
      refine le_antisymm ?_ bot_le
      have hbound : ∀ k, ghEDist X ↥A ≤
          ENNReal.ofReal (ε (φ k) / 2) + edist (Xn (φ k)) A := fun k ↦ by
        have h1 : ghEDist X (Set.range (g (φ k))) ≤ ENNReal.ofReal (ε (φ k) / 2) := by
          refine (ghEDist_range_le_half_mapEDistortion (g (φ k))).trans ?_
          rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          exact ENNReal.div_le_div_right (hg_edis (φ k)) 2
        have h2 : ghEDist (Set.range (g (φ k))) (closure (Set.range (g (φ k)))) = 0 :=
          ghEDist_closure_eq_zero _
        have h3 : ghEDist (closure (Set.range (g (φ k)))) ↥(Xn (φ k)) = 0 := by
          rw [ghEDist_comm]
          exact h_gh_Xn_cl (φ k)
        have h4 : ghEDist ↥(Xn (φ k)) ↥A ≤ edist (Xn (φ k)) A := by
          let j₁ : ↥(Xn (φ k)) → B := Subtype.val
          let j₂ : ↥A → B := Subtype.val
          have hj₁ : Isometry j₁ := isometry_subtype_coe
          have hj₂ : Isometry j₂ := isometry_subtype_coe
          have hle := ghEDist_le_hausdorffEDist_of_isometry hj₁ hj₂
          have hr₁ : Set.range j₁ = (Xn (φ k) : Set B) := by
            ext b
            simp [j₁]
          have hr₂ : Set.range j₂ = (A : Set B) := by
            ext b
            simp [j₂]
          rwa [hr₁, hr₂, ← Hyperspace.edist_eq] at hle
        calc
          ghEDist X ↥A
            ≤ ghEDist X ↥(Xn (φ k)) + ghEDist ↥(Xn (φ k)) ↥A :=
              ghEDist_triangle _ _ _
          _ ≤ (ghEDist X (Set.range (g (φ k))) +
                (ghEDist (Set.range (g (φ k))) (closure (Set.range (g (φ k)))) +
                  ghEDist (closure (Set.range (g (φ k)))) ↥(Xn (φ k)))) +
                ghEDist ↥(Xn (φ k)) ↥A := by
              gcongr
              exact (ghEDist_triangle _ _ _).trans
                (add_le_add_right (ghEDist_triangle _ _ _) _)
          _ ≤ ENNReal.ofReal (ε (φ k) / 2) + edist (Xn (φ k)) A := by
              rw [h2, h3, add_zero, add_zero]
              exact add_le_add h1 h4
      have ht₁ : Filter.Tendsto (fun k ↦ ENNReal.ofReal (ε (φ k) / 2)) Filter.atTop (nhds 0) := by
        have hdiv : Filter.Tendsto (fun k ↦ ε (φ k) / 2) Filter.atTop (nhds (0 / 2)) :=
          (hε_lim.comp hφ.tendsto_atTop).div_const 2
        rw [zero_div] at hdiv
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
      have ht₂ : Filter.Tendsto (fun k ↦ edist (Xn (φ k)) A) Filter.atTop (nhds 0) :=
        tendsto_iff_edist_tendsto_0.mp hlim
      have htsum : Filter.Tendsto
          (fun k ↦ ENNReal.ofReal (ε (φ k) / 2) + edist (Xn (φ k)) A) Filter.atTop (nhds 0) := by
        simpa only [add_zero] using ht₁.add ht₂
      exact ge_of_tendsto htsum (Filter.Eventually.of_forall hbound)
    have h_gh_X_comp : ghEDist (UniformSpace.Completion X) X = 0 := by
      rw [ghEDist_comm]
      refine le_antisymm ?_ bot_le
      have hle := ghEDist_le_hausdorffEDist_of_isometry
        (UniformSpace.Completion.coe_isometry (α := X))
        (isometry_id : Isometry (id : UniformSpace.Completion X → UniformSpace.Completion X))
      rwa [Set.range_id, ← UniformSpace.Completion.denseRange_coe.closure_range,
        Metric.hausdorffEDist_self_closure] at hle
    have h_gh_A_comp : ghEDist ↥A (UniformSpace.Completion X) = 0 := by
      rw [ghEDist_comm]
      refine le_antisymm ?_ bot_le
      calc
        ghEDist (UniformSpace.Completion X) ↥A
          ≤ ghEDist (UniformSpace.Completion X) X + ghEDist X ↥A :=
            ghEDist_triangle (UniformSpace.Completion X) X ↥A
        _ = 0 := by rw [h_gh_X_comp, h_gh_X_A, add_zero]
    have hA_comp : CompactSpace ↥A :=
      isCompact_iff_compactSpace.mp A.isClosed.isCompact
    obtain ⟨e⟩ := nonempty_isometryEquiv_of_ghEDist_eq_zero h_gh_A_comp
    have hcomp_X : CompactSpace (UniformSpace.Completion X) := e.toHomeomorph.compactSpace
    let g' : UniformSpace.Completion X → V := fun z ↦ ((e.symm z : B) : V)
    have hg' : Isometry g' :=
      isometry_subtype_coe.comp (isometry_subtype_coe.comp e.symm.isometry)
    exact ⟨hcomp_X, ⟨g' ∘ ((↑) : X → UniformSpace.Completion X),
      hg'.comp UniformSpace.Completion.coe_isometry⟩, ⟨g', hg'⟩⟩

/-- Companion real-distortion formulation: if `Metric.mapEDistortion (f n) ≠ ⊤` and
`mapDistortion (f n) ≤ ε n` for a positive sequence `ε n → 0`, then `UniformSpace.Completion X`
is compact and both `X` and `UniformSpace.Completion X` embed isometrically into `V`. -/
theorem compactSpace_completion_and_isometry_of_tendsto_mapDistortion
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace X] [BoundedSpace X]
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0))
    {f : ℕ → X → V}
    (hf : ∀ n, Metric.mapEDistortion (f n) ≠ ⊤ ∧ mapDistortion (f n) ≤ ε n) :
    CompactSpace (UniformSpace.Completion X) ∧
      (∃ g : X → V, Isometry g) ∧
      (∃ g' : UniformSpace.Completion X → V, Isometry g') :=
  compactSpace_completion_and_isometry_of_tendsto_mapEDistortion hε_pos hε_lim fun n ↦ by
    rw [← ofReal_mapDistortion (hf n).1]
    exact ENNReal.ofReal_le_ofReal (hf n).2

end BaseLemma

/-! ### Scaling Collapse and Finite-Dimensional Rigidity -/

section FiniteDimensionalRigidity

private noncomputable def scaledTwoIsometryEquiv (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Metric.ScaledMetric 2 E ≃ᵢ E where
  toFun x := (2 : ℝ) • x.val
  invFun v := ⟨(2⁻¹ : ℝ) • v⟩
  left_inv x := by ext; simp [smul_smul]
  right_inv v := by simp [smul_smul]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Metric.ScaledMetric.dist_eq, NNReal.coe_ofNat, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num), dist_eq_norm]

/-- Any two real normed spaces at finite extended Gromov–Hausdorff distance lie at distance
zero. -/
theorem ghEDist_eq_zero_of_lt_top {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : ghEDist X Y < ⊤) : ghEDist X Y = 0 := by
  have heq : ghEDist X Y = 2 * ghEDist X Y := by
    calc
      ghEDist X Y = ghEDist (Metric.ScaledMetric 2 X) (Metric.ScaledMetric 2 Y) := by
        rw [ghEDist_isometryEquiv_left (scaledTwoIsometryEquiv X).symm,
          ghEDist_isometryEquiv_right (scaledTwoIsometryEquiv Y).symm]
      _ = ((2 : ℝ≥0) : ℝ≥0∞) * ghEDist X Y := by
        simpa only [ghEDist_def] using Metric.correspondenceEGHDist_scaledMetric (X := X) (Y := Y) 2
      _ = 2 * ghEDist X Y := by simp
  lift ghEDist X Y to ℝ≥0 using h.ne with d
  have hd : d = 2 * d := by exact_mod_cast heq
  have hd_real : (d : ℝ) = 2 * (d : ℝ) := congrArg NNReal.toReal hd
  have hd0 : (d : ℝ) = 0 := by linarith
  exact_mod_cast hd0

/-- Real-valued companion: any two real normed spaces with `ghEDist X Y < ⊤` have `ghDist X Y = 0`.
-/
theorem ghDist_eq_zero_of_ghEDist_lt_top {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : ghEDist X Y < ⊤) : ghDist X Y = 0 := by
  rw [ghDist_def, ghEDist_eq_zero_of_lt_top h, ENNReal.toReal_zero]

private lemma exists_isometry_closedUnitBall_of_ghEDist_eq_zero
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (h0 : ghEDist V W = 0) :
    ∃ f : Metric.closedBall (0 : V) 1 → Metric.closedBall (0 : W) 1, Isometry f := by
  classical
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_exists : ∀ n : ℕ, ∃ fₙ : Metric.closedBall (0 : V) 1 → W,
      Metric.mapEDistortion fₙ ≤ ENNReal.ofReal (ε n) := fun n ↦ by
    have hc : ghEDist V W < ENNReal.ofReal (ε n / 2) := by
      rw [h0]
      exact ENNReal.ofReal_pos.mpr (half_pos (hε_pos n))
    obtain ⟨R, hR, hRlt⟩ := exists_isCorrespondence_edistortion_lt hc
    have h2 : 2 * ENNReal.ofReal (ε n / 2) = ENNReal.ofReal (ε n) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      ring_nf
    rw [h2] at hRlt
    let φ : V → W := fun v ↦ (hR.1 v).choose
    have hφ : ∀ v : V, (v, φ v) ∈ R := fun v ↦ (hR.1 v).choose_spec
    refine ⟨fun x ↦ φ x.1, Metric.mapEDistortion_le_iff.mpr fun x x' ↦ ?_⟩
    exact (Metric.edist_dist_le_edistortion (hφ x.1) (hφ x'.1)).trans hRlt.le
  let f : ℕ → Metric.closedBall (0 : V) 1 → W := fun n ↦ (hf_exists n).choose
  have hf : ∀ n, Metric.mapEDistortion (f n) ≤ ENNReal.ofReal (ε n) :=
    fun n ↦ (hf_exists n).choose_spec
  have hB₁_comp : CompactSpace (Metric.closedBall (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) 1)
  have hB₁_bdd : BoundedSpace (Metric.closedBall (0 : V) 1) := ⟨isCompact_univ.isBounded⟩
  obtain ⟨_, ⟨g, hg⟩, _⟩ :=
    compactSpace_completion_and_isometry_of_tendsto_mapEDistortion hε_pos hε_lim hf
  let z₀ : Metric.closedBall (0 : V) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hmem : ∀ x : Metric.closedBall (0 : V) 1,
      g x - g z₀ ∈ Metric.closedBall (0 : W) 1 := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, hg.dist_eq x z₀,
      Subtype.dist_eq, show (z₀ : V) = 0 from rfl]
    exact Metric.mem_closedBall.mp x.2
  refine ⟨fun x ↦ ⟨g x - g z₀, hmem x⟩, Isometry.of_dist_eq fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, dist_sub_right, hg.dist_eq]

/-- Any two finite-dimensional real normed spaces at finite extended Gromov–Hausdorff distance
are isometric. -/
theorem nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (h : ghEDist V W < ⊤) : Nonempty (V ≃ᵢ W) := by
  have h0 : ghEDist V W = 0 := ghEDist_eq_zero_of_lt_top h
  obtain ⟨f₁, hf₁⟩ := exists_isometry_closedUnitBall_of_ghEDist_eq_zero h0
  obtain ⟨f₂, hf₂⟩ := exists_isometry_closedUnitBall_of_ghEDist_eq_zero (ghEDist_comm V W ▸ h0)
  have hB₂_comp : CompactSpace (Metric.closedBall (0 : W) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : W) 1)
  have hcomp_surj : Function.Surjective (f₁ ∘ f₂) :=
    surjective_of_isometry_compact (hf₁.comp hf₂)
  have hf₁_surj : Function.Surjective f₁ := fun y ↦
    let ⟨y', hy'⟩ := hcomp_surj y
    ⟨f₂ y', hy'⟩
  let eB : Metric.closedBall (0 : V) 1 ≃ᵢ Metric.closedBall (0 : W) 1 :=
    { toEquiv := Equiv.ofBijective f₁ ⟨hf₁.injective, hf₁_surj⟩
      isometry_toFun := hf₁ }
  exact nonempty_isometryEquiv_iff_closedUnitBall.mpr ⟨eB⟩

end FiniteDimensionalRigidity

/-! ### Nets of Non-Isometric Spaces and the $\mathbb{Z}^2$ Lattice Example -/

section LatticeExampleAndCounterexample

/-- Any $\varepsilon_1$-cover and $\varepsilon_2$-cover of two non-isometric finite-dimensional
real normed spaces lie at infinite extended Gromov–Hausdorff distance. -/
theorem ghEDist_cover_eq_top_of_not_isometric_finiteDimensional
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hne : ¬ Nonempty (V ≃ᵢ W))
    {ε₁ ε₂ : ℝ≥0} {σ₁ : Set V} {σ₂ : Set W}
    (hσ₁ : Metric.IsCover ε₁ Set.univ σ₁) (hσ₂ : Metric.IsCover ε₂ Set.univ σ₂) :
    ghEDist σ₁ σ₂ = ⊤ := by
  by_contra hnt
  have hlt : ghEDist σ₁ σ₂ < ⊤ := lt_top_iff_ne_top.mpr hnt
  have h1 : ghEDist V σ₁ ≤ (ε₁ : ℝ≥0∞) := by
    rw [ghEDist_comm, ghEDist_def]
    exact hσ₁.correspondenceEGHDist_subtype_le
  have h2 : ghEDist σ₂ W ≤ (ε₂ : ℝ≥0∞) := by
    rw [ghEDist_def]
    exact hσ₂.correspondenceEGHDist_subtype_le
  have hVW_lt : ghEDist V W < ⊤ := by
    have htri : ghEDist V W ≤ (ε₁ : ℝ≥0∞) + (ghEDist σ₁ σ₂ + (ε₂ : ℝ≥0∞)) := by
      calc
        ghEDist V W ≤ ghEDist V σ₁ + ghEDist σ₁ W := ghEDist_triangle V σ₁ W
        _ ≤ ghEDist V σ₁ + (ghEDist σ₁ σ₂ + ghEDist σ₂ W) := by
            gcongr
            exact ghEDist_triangle σ₁ σ₂ W
        _ ≤ (ε₁ : ℝ≥0∞) + (ghEDist σ₁ σ₂ + (ε₂ : ℝ≥0∞)) := by gcongr
    exact htri.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.coe_lt_top, ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.coe_lt_top⟩⟩)
  exact hne (nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional hVW_lt)

/-- The Euclidean plane $(\mathbb{R}^2, \|\cdot\|_2)$ and the sup-norm plane
$(\mathbb{R}^2, \|\cdot\|_\infty)$ are not isometric. -/
theorem not_nonempty_isometryEquiv_euclideanTwo_piFinTwo :
    ¬ Nonempty (EuclideanSpace ℝ (Fin 2) ≃ᵢ (Fin 2 → ℝ)) := by
  rintro ⟨e⟩
  let q : Fin 4 → (Fin 2 → ℝ) := ![ ![0, 0], ![1, 0], ![0, 1], ![1, 1] ]
  have hq_dist : ∀ i j : Fin 4, i ≠ j → dist (q i) (q j) = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (rw [dist_pi_eq_iff zero_lt_one]
         norm_num [q, Real.dist_eq, Fin.exists_fin_two, Fin.forall_fin_two])
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ e.symm (q i) - e.symm (q 0)
  have hp_dist : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) = 1 := fun i j hij ↦ by
    dsimp only [p]
    rw [dist_sub_right, e.symm.dist_eq]
    exact hq_dist i j hij
  have hp_norm : ∀ i : Fin 3, ‖p i.succ‖ = 1 := fun i ↦ by
    have h0 : p 0 = 0 := sub_self _
    rw [← dist_zero_right, ← h0]
    exact hp_dist i.succ 0 (Fin.succ_ne_zero i)
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ p i.succ
  have hv_inner : ∀ i j : Fin 3, ⟪v i, v j⟫ = if i = j then (1 : ℝ) else 1 / 2 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, hp_norm i, one_pow]
    · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      have hsq : ‖v i - v j‖ ^ 2 = 1 := by
        rw [← dist_eq_norm, show v i = p i.succ from rfl, show v j = p j.succ from rfl,
          hp_dist i.succ j.succ hne, one_pow]
      rw [norm_sub_sq_real, show ‖v i‖ = 1 from hp_norm i,
        show ‖v j‖ = 1 from hp_norm j] at hsq
      linarith
  have hv_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hinner : ⟪∑ i : Fin 3, c i • v i, ∑ j : Fin 3, c j • v j⟫ = 0 := by
      have h0 := congrArg (fun x ↦ ⟪x, ∑ j : Fin 3, c j • v j⟫) hc
      simpa only [inner_zero_left] using h0
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at hinner
    simp only [Fin.sum_univ_three, hv_inner] at hinner
    norm_num at hinner
    have hsq : (c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2 + (c 0 + c 1 + c 2) ^ 2 = 0 := by linarith
    have hc0 : c 0 = 0 := by
      nlinarith [sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 0 + c 1 + c 2)]
    have hc1 : c 1 = 0 := by
      nlinarith [sq_nonneg (c 0), sq_nonneg (c 2), sq_nonneg (c 0 + c 1 + c 2)]
    have hc2 : c 2 = 0 := by
      nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 0 + c 1 + c 2)]
    intro i
    fin_cases i <;> assumption
  have hcard : Fintype.card (Fin 3) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    hv_indep.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-- The integer lattice $\mathbb{Z}^2$ embedded in $(\mathbb{R}^2, \|\cdot\|_2)$. -/
def intLatticeEuclideanTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun p : ℤ × ℤ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![↑p.1, ↑p.2]

/-- Equational unfolding of `intLatticeEuclideanTwo`. -/
theorem intLatticeEuclideanTwo_def :
    intLatticeEuclideanTwo =
      Set.range fun p : ℤ × ℤ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![↑p.1, ↑p.2] :=
  rfl

/-- Membership characterization for `intLatticeEuclideanTwo`. -/
@[simp, grind =]
theorem mem_intLatticeEuclideanTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ intLatticeEuclideanTwo ↔
      ∃ p : ℤ × ℤ, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![↑p.1, ↑p.2] = x :=
  Iff.rfl

/-- The integer lattice $\mathbb{Z}^2$ embedded in $(\mathbb{R}^2, \|\cdot\|_\infty)$. -/
def intLatticeSupTwo : Set (Fin 2 → ℝ) :=
  Set.range fun p : ℤ × ℤ ↦ ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Equational unfolding of `intLatticeSupTwo`. -/
theorem intLatticeSupTwo_def :
    intLatticeSupTwo = Set.range fun p : ℤ × ℤ ↦ ![(p.1 : ℝ), (p.2 : ℝ)] :=
  rfl

/-- Membership characterization for `intLatticeSupTwo`. -/
@[simp, grind =]
theorem mem_intLatticeSupTwo_iff {x : Fin 2 → ℝ} :
    x ∈ intLatticeSupTwo ↔ ∃ p : ℤ × ℤ, ![(p.1 : ℝ), (p.2 : ℝ)] = x :=
  Iff.rfl

private lemma exists_int_abs_sub_le_half (r : ℝ) : ∃ k : ℤ, |r - (k : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊r + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (r + 1 / 2)]
  · linarith [Int.lt_floor_add_one (r + 1 / 2)]

/-- `intLatticeEuclideanTwo` is a $1$-cover of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCover_one_intLatticeEuclideanTwo :
    Metric.IsCover 1 Set.univ intLatticeEuclideanTwo := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro x _
  obtain ⟨k₀, hk₀⟩ := exists_int_abs_sub_le_half (x 0)
  obtain ⟨k₁, hk₁⟩ := exists_int_abs_sub_le_half (x 1)
  let s : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(k₀ : ℝ), (k₁ : ℝ)]
  refine Set.mem_iUnion₂.mpr ⟨s, ⟨(k₀, k₁), rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, NNReal.coe_one, dist_eq_norm]
  have hsq : ‖x - s‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : x 0 - s 0 = x 0 - (k₀ : ℝ) := rfl
    have h1 : x 1 - s 1 = x 1 - (k₁ : ℝ) := rfl
    change (x 0 - s 0) ^ 2 + (x 1 - s 1) ^ 2 ≤ 1
    rw [h0, h1, ← sq_abs (x 0 - (k₀ : ℝ)), ← sq_abs (x 1 - (k₁ : ℝ))]
    nlinarith [abs_nonneg (x 0 - (k₀ : ℝ)), abs_nonneg (x 1 - (k₁ : ℝ))]
  nlinarith [norm_nonneg (x - s)]

/-- `intLatticeSupTwo` is a $1$-cover of `Fin 2 → ℝ`. -/
theorem isCover_one_intLatticeSupTwo :
    Metric.IsCover 1 Set.univ intLatticeSupTwo := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  intro x _
  obtain ⟨k₀, hk₀⟩ := exists_int_abs_sub_le_half (x 0)
  obtain ⟨k₁, hk₁⟩ := exists_int_abs_sub_le_half (x 1)
  let s : Fin 2 → ℝ := ![(k₀ : ℝ), (k₁ : ℝ)]
  refine Set.mem_iUnion₂.mpr ⟨s, ⟨(k₀, k₁), rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, NNReal.coe_one, dist_pi_le_iff zero_le_one]
  intro i
  fin_cases i
  · simpa [s, Real.dist_eq] using hk₀.trans (by norm_num)
  · simpa [s, Real.dist_eq] using hk₁.trans (by norm_num)

/-- The integer lattice $\mathbb{Z}^2$ with the Euclidean metric and with the $\max$-metric
lie at infinite extended Gromov–Hausdorff distance. -/
theorem ghEDist_intLatticeEuclideanTwo_intLatticeSupTwo :
    ghEDist intLatticeEuclideanTwo intLatticeSupTwo = ⊤ :=
  ghEDist_cover_eq_top_of_not_isometric_finiteDimensional
    not_nonempty_isometryEquiv_euclideanTwo_piFinTwo
    isCover_one_intLatticeEuclideanTwo
    isCover_one_intLatticeSupTwo

/-- Counterexample showing that Example 1 fails in infinite dimensions: there exist
infinite-dimensional non-isometric real normed spaces `X` and `Y` and $1$-covers
`σ₁ ⊆ X`, `σ₂ ⊆ Y` with `ghEDist σ₁ σ₂ = 0`. -/
theorem exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
      (σ₁ : Set X) (σ₂ : Set Y),
      ¬ FiniteDimensional ℝ X ∧ ¬ FiniteDimensional ℝ Y ∧
      ¬ Nonempty (X ≃ᵢ Y) ∧
      Metric.IsCover 1 Set.univ σ₁ ∧ Metric.IsCover 1 Set.univ σ₂ ∧
      ghEDist σ₁ σ₂ = 0 := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let Y := lp (fun _ : ℕ ↦ ℝ) 2
  let S : Submodule ℝ Y :=
    Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))
  let X := ↥S
  have hS_closure : closure (S : Set Y) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    have hsum : HasSum (fun n : ℕ ↦ lp.single 2 n (y n)) y :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) y
    refine mem_closure_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
    change ∑ n ∈ Finset.range N, lp.single 2 n (y n) ∈ (S : Set Y)
    refine Submodule.sum_mem S fun n _ ↦ ?_
    have hsmul : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (y n) =
        (y n) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem S _ (Submodule.subset_span ⟨n, rfl⟩)
  have hS_fin_supp : ∀ u ∈ S, ∃ N : ℕ, ∀ n ≥ N, u n = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k + 1, fun n hn ↦ lp.single_apply_ne 2 k 1 (by omega)⟩
    | zero => exact ⟨0, fun _ _ ↦ rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨Nx, hNx⟩ := hx
      obtain ⟨Ny, hNy⟩ := hy
      exact ⟨max Nx Ny, fun n hn ↦ by
        simp [hNx n ((le_max_left _ _).trans hn), hNy n ((le_max_right _ _).trans hn)]⟩
    | smul c x _ hx =>
      obtain ⟨Nx, hNx⟩ := hx
      exact ⟨Nx, fun n hn ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hNx n hn, mul_zero]⟩
  let z_fun : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ n
  have hz_memlp : Memℓp z_fun 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    have hsum : Summable (fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr fun n ↦ ?_
    simp only [z_fun, ENNReal.toReal_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (2⁻¹ : ℝ) ^ n), Real.rpow_two]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  let z : Y := ⟨z_fun, hz_memlp⟩
  have hz_not_mem : z ∉ S := by
    intro hz
    obtain ⟨N, hN⟩ := hS_fin_supp z hz
    have h0 : z N = 0 := hN N le_rfl
    have hpos : 0 < z N := by
      change 0 < (2⁻¹ : ℝ) ^ N
      positivity
    linarith
  have hX_not_complete : ¬ CompleteSpace X := by
    intro hcomp
    have h_isComplete : IsComplete (S : Set Y) := by
      have h_ui : IsUniformInducing (Subtype.val : X → Y) :=
        (isometry_subtype_coe : Isometry (Subtype.val : ↥S → Y)).isUniformInducing
      have h_range : Set.range (Subtype.val : X → Y) = (S : Set Y) := by
        ext y
        simp
      rw [← h_range]
      exact (completeSpace_iff_isComplete_range h_ui).mp hcomp
    have hS_univ : (S : Set Y) = Set.univ := by
      rw [← h_isComplete.isClosed.closure_eq, hS_closure]
    exact hz_not_mem (by rw [← SetLike.mem_coe, hS_univ]; exact Set.mem_univ z)
  have hX_inf : ¬ FiniteDimensional ℝ X := fun _ ↦
    hX_not_complete (FiniteDimensional.completeSpace ℝ X)
  have hY_inf : ¬ FiniteDimensional ℝ Y := fun _ ↦
    hX_not_complete (FiniteDimensional.completeSpace ℝ X)
  have h_not_iso : ¬ Nonempty (X ≃ᵢ Y) := by
    rintro ⟨e⟩
    have h_ui : IsUniformInducing e := e.isometry.isUniformInducing
    have hcomp : CompleteSpace X := by
      rw [completeSpace_iff_isComplete_range h_ui, e.surjective.range_eq]
      exact isComplete_univ
    exact hX_not_complete hcomp
  have hgh_XY : ghEDist X Y = 0 := by
    refine le_antisymm ?_ bot_le
    let ι : X → Y := Subtype.val
    have hι : Isometry ι := isometry_subtype_coe
    have h_range : Set.range ι = (S : Set Y) := by
      ext y
      simp [ι, X]
    have hle := ghEDist_le_hausdorffEDist_of_isometry hι (isometry_id : Isometry (id : Y → Y))
    rwa [h_range, Set.range_id, ← hS_closure, Metric.hausdorffEDist_self_closure] at hle
  have hgh_univ : ghEDist (Set.univ : Set X) (Set.univ : Set Y) = 0 := by
    let eX : (Set.univ : Set X) ≃ᵢ X :=
      { toEquiv := Equiv.Set.univ X
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    let eY : (Set.univ : Set Y) ≃ᵢ Y :=
      { toEquiv := Equiv.Set.univ Y
        isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
    rw [ghEDist_isometryEquiv_left eX, ghEDist_isometryEquiv_right eY]
    exact hgh_XY
  exact ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    Set.univ, Set.univ, hX_inf, hY_inf, h_not_iso,
    Metric.IsCover.refl 1 Set.univ, Metric.IsCover.refl 1 Set.univ, hgh_univ⟩

end LatticeExampleAndCounterexample

end Papers.arxiv_2407_01388
