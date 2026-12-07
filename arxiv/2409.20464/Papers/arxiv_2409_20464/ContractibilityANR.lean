module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Gavrilovich, "Finite combinatorics
   implicit in the basic definitions of topology", arXiv:2409.20464,
   https://arxiv.org/abs/2409.20464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20464.Defs
public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import Papers.arxiv_2409_20464.NormalityFibrations
import Papers.arxiv_2409_20464.TietzeContractibility
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.GDelta.Basic
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.Topology.MetricSpace.Polish.GDelta

/-!
# Contractibility via Finite Spaces and Separable Metrizable ANRs

This module formalizes Section 3.4 (Theorem `coro:contrCW`) of arXiv:2409.20464 together with its
topological prerequisites:

1. Closed embedding of every separable completely metrizable space into `ℕ → ℝ`.
2. Separable-metrizable ANR/AR/AE predicates (`IsAbsoluteNeighborhoodRetractForSeparableMetrizable`,
   `IsAbsoluteRetractForSeparableMetrizable`, `IsAbsoluteExtensorForSeparableMetrizable`) and their
   equivalence with the metrizable counterparts on separable metrizable spaces.
3. Every homotopically trivial metrizable ANR is contractible (van Mill, Theorem 4.2.20), proved
   via nerve homotopy domination and Whitehead's theorem.
4. Theorem `coro:contrCW`: for a separable completely metrizable space `X`,
   `(X ⟶ {•}) ∈ {M → Λ, Λ → •}^{lr}` iff `X` is a retract of `ℕ → ℝ`, and when `X` is an ANR for
   separable metrizable spaces, six-way equivalence with contractibility, homotopic triviality,
   being an AR, and being an AE for separable metrizable spaces.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_20464

open CategoryTheory Topology TopologicalSpace Set
open scoped Topology

universe u

/-! ### 1. Closed embedding of separable completely metrizable spaces into `ℕ → ℝ` -/

private def hilbertCubeToPi (q : HilbertCube) : ℕ → ℝ :=
  fun n ↦ (q n : ℝ)

private lemma isClosedEmbedding_hilbertCubeToPi :
    Topology.IsClosedEmbedding hilbertCubeToPi := by
  have hind : Topology.IsInducing hilbertCubeToPi :=
    Topology.IsInducing.piMap fun (_ : ℕ) ↦
      Topology.IsInducing.subtypeVal (t := Set.Icc (0 : ℝ) 1)
  have hinj : Function.Injective hilbertCubeToPi := fun q₁ q₂ h ↦ by
    funext n
    exact Subtype.ext (congrFun h n)
  have hrange : Set.range hilbertCubeToPi = Set.pi Set.univ (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) := by
    ext v
    simp only [Set.mem_range, Set.mem_univ_pi]
    constructor
    · rintro ⟨q, rfl⟩ n
      exact (q n).2
    · intro hv
      exact ⟨fun n ↦ ⟨v n, hv n⟩, rfl⟩
  have hcl : IsClosed (Set.range hilbertCubeToPi) := by
    rw [hrange]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  exact ⟨⟨hind, hinj⟩, hcl⟩

private def prodPiNatRealHomeo : ((ℕ → ℝ) × (ℕ → ℝ)) ≃ₜ (ℕ → ℝ) where
  toFun p k := if k % 2 = 0 then p.1 (k / 2) else p.2 (k / 2)
  invFun v := (fun k ↦ v (2 * k), fun k ↦ v (2 * k + 1))
  left_inv p := by
    ext k
    · change (if (2 * k) % 2 = 0 then p.1 ((2 * k) / 2) else p.2 ((2 * k) / 2)) = p.1 k
      simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
    · change (if (2 * k + 1) % 2 = 0 then p.1 ((2 * k + 1) / 2) else p.2 ((2 * k + 1) / 2)) = p.2 k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [hdiv]
  right_inv v := by
    funext k
    dsimp only
    split_ifs with h
    · congr 1; omega
    · congr 1; omega
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    split_ifs
    · exact (continuous_apply (k / 2)).comp continuous_fst
    · exact (continuous_apply (k / 2)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun k ↦ continuous_apply (2 * k)).prodMk
      (continuous_pi fun k ↦ continuous_apply (2 * k + 1))

private lemma isCompletelyMetrizableSpace_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsCompletelyMetrizableSpace X] (e : X ≃ₜ Y) :
    IsCompletelyMetrizableSpace Y :=
  e.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- Every separable completely metrizable space embeds as a closed subspace of `ℕ → ℝ`. -/
theorem exists_isClosedEmbedding_pi_nat_real (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [IsCompletelyMetrizableSpace X] :
    ∃ e : X → (ℕ → ℝ), Topology.IsClosedEmbedding e := by
  classical
  obtain ⟨j, hj⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube X
  have _ : IsCompletelyMetrizableSpace (Set.range j) :=
    isCompletelyMetrizableSpace_of_homeomorph hj.toHomeomorph
  have _ : PolishSpace HilbertCube := TopologicalSpace.polishSpace_hilbertCube
  have hgdelta : IsGδ (Set.range j) :=
    TauCeti.isGδ_iff_isCompletelyMetrizableSpace.mpr inferInstance
  obtain ⟨U, hU_open, hU_eq⟩ := isGδ_iff_eq_iInter_nat.mp hgdelta
  let _ : MetricSpace HilbertCube := TopologicalSpace.metrizableSpaceMetric HilbertCube
  let f : ℕ → HilbertCube → ℝ := fun n y ↦
    if (U n)ᶜ.Nonempty then (Metric.infDist y (U n)ᶜ)⁻¹ else 0
  have hf_contOn : ∀ n, ContinuousOn (f n) (U n) := by
    intro n
    dsimp only [f]
    split_ifs with hne
    · refine ContinuousOn.inv₀ (Metric.continuous_infDist_pt (U n)ᶜ).continuousOn fun y hy ↦ ?_
      intro hzero
      have hmem : y ∈ (U n)ᶜ :=
        ((hU_open n).isClosed_compl.mem_iff_infDist_zero hne).mpr hzero
      exact hmem hy
    · exact continuousOn_const
  have hj_mem : ∀ (n : ℕ) (x : X), j x ∈ U n := fun n x ↦ by
    have hx : j x ∈ ⋂ k, U k := hU_eq ▸ Set.mem_range_self x
    exact Set.mem_iInter.mp hx n
  let g : X → HilbertCube × (ℕ → ℝ) := fun x ↦ (j x, fun n ↦ f n (j x))
  have hg_cont : Continuous g := by
    refine hj.continuous.prodMk (continuous_pi fun n ↦ ?_)
    exact (hf_contOn n).comp_continuous hj.continuous (hj_mem n)
  have hg_emb : Topology.IsEmbedding g :=
    Topology.IsEmbedding.of_comp hg_cont continuous_fst hj
  have hg_closed : IsClosed (Set.range g) := by
    rw [← closure_subset_iff_isClosed]
    rintro ⟨y, v⟩ hyv
    have hy_mem : y ∈ Set.range j := by
      rw [hU_eq, Set.mem_iInter]
      intro n
      by_contra hyn
      have hne : (U n)ᶜ.Nonempty := ⟨y, hyn⟩
      have hdist0 : Metric.infDist y (U n)ᶜ = 0 := Metric.infDist_zero_of_mem hyn
      have hε : 0 < (|v n| + 1)⁻¹ := inv_pos.mpr (by linarith [abs_nonneg (v n)])
      let O₁ : Set HilbertCube := {y' | Metric.infDist y' (U n)ᶜ < (|v n| + 1)⁻¹}
      let O₂ : Set (ℕ → ℝ) := {w | |w n - v n| < 1}
      have hO₁ : IsOpen O₁ := isOpen_lt (Metric.continuous_infDist_pt (U n)ᶜ) continuous_const
      have hO₂ : IsOpen O₂ :=
        isOpen_lt ((continuous_apply n).sub continuous_const).abs continuous_const
      have hyO₁ : y ∈ O₁ := by simp [O₁, hdist0, hε]
      have hvO₂ : v ∈ O₂ := by simp [O₂]
      have hnhds : O₁ ×ˢ O₂ ∈ 𝓝 (y, v) := (hO₁.prod hO₂).mem_nhds ⟨hyO₁, hvO₂⟩
      obtain ⟨_, ⟨hxO₁, hxO₂⟩, x, rfl⟩ := mem_closure_iff_nhds.mp hyv (O₁ ×ˢ O₂) hnhds
      have hpos : 0 < Metric.infDist (j x) (U n)ᶜ := by
        refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun hzero ↦ ?_)
        have hmem : j x ∈ (U n)ᶜ :=
          ((hU_open n).isClosed_compl.mem_iff_infDist_zero hne).mpr hzero
        exact hmem (hj_mem n x)
      have hlt_inv : |v n| + 1 < (Metric.infDist (j x) (U n)ᶜ)⁻¹ := by
        have h1 : Metric.infDist (j x) (U n)ᶜ < (|v n| + 1)⁻¹ := hxO₁
        exact (lt_inv_comm₀ hpos (by linarith [abs_nonneg (v n)])).mp h1
      have hfx : f n (j x) = (Metric.infDist (j x) (U n)ᶜ)⁻¹ := by simp [f, hne]
      have habs : |f n (j x) - v n| < 1 := hxO₂
      have hle : f n (j x) < v n + 1 := (abs_sub_lt_iff.mp habs).1 |> fun h ↦ by linarith
      have hvle : v n ≤ |v n| := le_abs_self (v n)
      linarith
    obtain ⟨x₀, rfl⟩ := hy_mem
    refine ⟨x₀, Prod.ext rfl ?_⟩
    funext n
    by_contra hne_val
    have hcontAt : ContinuousAt (fun p : HilbertCube × (ℕ → ℝ) ↦ p.2 n - f n p.1) (j x₀, v) := by
      have hfn : ContinuousAt (f n) (j x₀) :=
        (hf_contOn n).continuousAt ((hU_open n).mem_nhds (hj_mem n x₀))
      have hfst : ContinuousAt (fun p : HilbertCube × (ℕ → ℝ) ↦ f n p.1) (j x₀, v) :=
        ContinuousAt.comp (g := f n) (f := Prod.fst) hfn continuous_fst.continuousAt
      exact ((continuous_apply n).comp continuous_snd).continuousAt.sub hfst
    have hneq : v n - f n (j x₀) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne_val)
    have hnhds : {p : HilbertCube × (ℕ → ℝ) | p.2 n - f n p.1 ≠ 0} ∈ 𝓝 (j x₀, v) :=
      hcontAt.preimage_mem_nhds (isOpen_ne.mem_nhds hneq)
    obtain ⟨_, hp, x, rfl⟩ := mem_closure_iff_nhds.mp hyv _ hnhds
    exact hp (sub_self (f n (j x)))
  have hg_closedEmb : Topology.IsClosedEmbedding g := ⟨hg_emb, hg_closed⟩
  have hprod_closedEmb :
      Topology.IsClosedEmbedding (Prod.map hilbertCubeToPi (id : (ℕ → ℝ) → (ℕ → ℝ))) :=
    isClosedEmbedding_hilbertCubeToPi.prodMap Topology.IsClosedEmbedding.id
  exact ⟨prodPiNatRealHomeo ∘ Prod.map hilbertCubeToPi id ∘ g,
    prodPiNatRealHomeo.isClosedEmbedding.comp (hprod_closedEmb.comp hg_closedEmb)⟩

/-! ### 2. Separable-metrizable ANR/AR/AE predicates and equivalences -/

/-- Absolute neighborhood retract for separable metrizable spaces (`ANR` in van Mill's sense). -/
def IsAbsoluteNeighborhoodRetractForSeparableMetrizable (Y : Type u) [TopologicalSpace Y] : Prop :=
  SeparableSpace Y ∧ MetrizableSpace Y ∧
    ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
      Topology.IsClosedEmbedding e →
        ∃ (U : Set Z) (_ : IsOpen U) (he : Set.range e ⊆ U) (r : C(U, Y)),
          ∀ y : Y, r ⟨e y, he ⟨y, rfl⟩⟩ = y

/-- Definitional characterization of `IsAbsoluteNeighborhoodRetractForSeparableMetrizable`. -/
lemma isAbsoluteNeighborhoodRetractForSeparableMetrizable_iff (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteNeighborhoodRetractForSeparableMetrizable Y ↔
      SeparableSpace Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
          Topology.IsClosedEmbedding e →
            ∃ (U : Set Z) (_ : IsOpen U) (he : Set.range e ⊆ U) (r : C(U, Y)),
              ∀ y : Y, r ⟨e y, he ⟨y, rfl⟩⟩ = y :=
  Iff.rfl

/-- Absolute retract for separable metrizable spaces (`AR` in van Mill's sense). -/
def IsAbsoluteRetractForSeparableMetrizable (Y : Type u) [TopologicalSpace Y] : Prop :=
  SeparableSpace Y ∧ MetrizableSpace Y ∧
    ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
      Topology.IsClosedEmbedding e → ∃ r : C(Z, Y), ∀ y : Y, r (e y) = y

/-- Definitional characterization of `IsAbsoluteRetractForSeparableMetrizable`. -/
lemma isAbsoluteRetractForSeparableMetrizable_iff (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteRetractForSeparableMetrizable Y ↔
      SeparableSpace Y ∧ MetrizableSpace Y ∧
        ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃e : Y → Z⦄,
          Topology.IsClosedEmbedding e → ∃ r : C(Z, Y), ∀ y : Y, r (e y) = y :=
  Iff.rfl

/-- Absolute extensor for separable metrizable spaces (`AE` in van Mill's sense). -/
def IsAbsoluteExtensorForSeparableMetrizable (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃A : Set Z⦄,
    IsClosed A → ∀ f : C(A, Y), ∃ F : C(Z, Y), F.restrict A = f

/-- Definitional characterization of `IsAbsoluteExtensorForSeparableMetrizable`. -/
@[simp]
lemma isAbsoluteExtensorForSeparableMetrizable_iff (Y : Type u) [TopologicalSpace Y] :
    IsAbsoluteExtensorForSeparableMetrizable Y ↔
      ∀ ⦃Z : Type u⦄ [TopologicalSpace Z] [SeparableSpace Z] [MetrizableSpace Z] ⦃A : Set Z⦄,
        IsClosed A → ∀ f : C(A, Y), ∃ F : C(Z, Y), F.restrict A = f :=
  Iff.rfl

private lemma separableSpace_boundedLipschitzFree {Y : Type u} [MetricSpace Y] [SeparableSpace Y] :
    SeparableSpace (BoundedLipschitzFree Y) := by
  classical
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense Y
  have _ : Countable S := hS_count.to_subtype
  let embed : List (↥S × ℚ) → BoundedLipschitzFree Y := fun l ↦
    (l.map fun p ↦ (p.2 : ℝ) • boundedLipschitzEmbedding p.1.1).sum
  have hcount_range : (Set.range embed).Countable := Set.countable_range embed
  refine ⟨⟨Set.range embed, hcount_range, ?_⟩⟩
  rw [Metric.dense_iff]
  intro μ ε hε
  set s : Finset Y := μ.toFinsupp.support
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have happrox : ∀ y : Y, ∃ (z : ↥S) (q : ℚ),
        dist y z.1 < ε / (2 * (s.card : ℝ) * (|μ.toFinsupp y| + 1)) ∧
        |μ.toFinsupp y - (q : ℝ)| < ε / (2 * (s.card : ℝ)) := by
      intro y
      have hδ₁ : 0 < ε / (2 * (s.card : ℝ) * (|μ.toFinsupp y| + 1)) := by positivity
      have hδ₂ : 0 < ε / (2 * (s.card : ℝ)) := by positivity
      obtain ⟨z, hz_ball, hzS⟩ := Metric.dense_iff.mp hS_dense y _ hδ₁
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (μ.toFinsupp y) _ hδ₂
      refine ⟨⟨z, hzS⟩, q, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_comm] using hz_ball
      · simpa [Real.dist_eq, abs_sub_comm] using hq
    choose z q hz hq using happrox
    let qList : List (↥S × ℚ) := s.toList.map fun y ↦ (z y, q y)
    have hembed_sum :
        embed qList = ∑ y ∈ s, (q y : ℝ) • boundedLipschitzEmbedding (z y).1 := by
      dsimp only [embed, qList]
      rw [List.map_map]
      change (s.toList.map fun y ↦ (q y : ℝ) • boundedLipschitzEmbedding (z y).1).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hμ_eq : μ = ∑ y ∈ s, μ.toFinsupp y • boundedLipschitzEmbedding y := by
      apply BoundedLipschitzFree.ext
      have hsum : ∀ t : Finset Y,
          (∑ y ∈ t, μ.toFinsupp y • boundedLipschitzEmbedding y).toFinsupp =
            ∑ y ∈ t, Finsupp.single y (μ.toFinsupp y) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, BoundedLipschitzFree.toFinsupp_add, ih,
            BoundedLipschitzFree.toFinsupp_smul, toFinsupp_boundedLipschitzEmbedding,
            Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsum s]
      exact (Finsupp.sum_single μ.toFinsupp).symm
    refine ⟨embed qList, ?_, Set.mem_range_self qList⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hμ_eq, hembed_sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ y ∈ s, (μ.toFinsupp y • boundedLipschitzEmbedding y -
          (q y : ℝ) • boundedLipschitzEmbedding (z y).1)‖
        ≤ ∑ y ∈ s, ‖μ.toFinsupp y • boundedLipschitzEmbedding y -
            (q y : ℝ) • boundedLipschitzEmbedding (z y).1‖ := norm_sum_le _ _
      _ < ∑ _y ∈ s, (ε / (s.card : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty hs fun y _ ↦ ?_
        have hdecomp :
            μ.toFinsupp y • boundedLipschitzEmbedding y -
              (q y : ℝ) • boundedLipschitzEmbedding (z y).1 =
            μ.toFinsupp y • (boundedLipschitzEmbedding y - boundedLipschitzEmbedding (z y).1) +
              (μ.toFinsupp y - (q y : ℝ)) • boundedLipschitzEmbedding (z y).1 := by
          rw [smul_sub, sub_smul]; abel
        rw [hdecomp]
        have h1 : ‖μ.toFinsupp y •
            (boundedLipschitzEmbedding y - boundedLipschitzEmbedding (z y).1)‖ ≤
            |μ.toFinsupp y| * dist y (z y).1 := by
          rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_boundedLipschitzEmbedding]
          exact mul_le_mul_of_nonneg_left (min_le_right 2 _) (abs_nonneg _)
        have h1_lt : |μ.toFinsupp y| * dist y (z y).1 < ε / (2 * (s.card : ℝ)) := by
          have hle1 : |μ.toFinsupp y| * dist y (z y).1 ≤
              (|μ.toFinsupp y| + 1) * dist y (z y).1 :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          have hpos1 : 0 < |μ.toFinsupp y| + 1 := by linarith [abs_nonneg (μ.toFinsupp y)]
          have hlt1 : (|μ.toFinsupp y| + 1) * dist y (z y).1 <
              (|μ.toFinsupp y| + 1) * (ε / (2 * (s.card : ℝ) * (|μ.toFinsupp y| + 1))) :=
            mul_lt_mul_of_pos_left (hz y) hpos1
          have hsimp : (|μ.toFinsupp y| + 1) * (ε / (2 * (s.card : ℝ) * (|μ.toFinsupp y| + 1))) =
              ε / (2 * (s.card : ℝ)) := by
            field_simp [ne_of_gt hpos1, ne_of_gt hcard]
          linarith
        have h2 : ‖(μ.toFinsupp y - (q y : ℝ)) • boundedLipschitzEmbedding (z y).1‖ <
            ε / (2 * (s.card : ℝ)) := by
          rw [norm_smul, Real.norm_eq_abs, norm_boundedLipschitzEmbedding, mul_one]
          exact hq y
        calc
          ‖μ.toFinsupp y • (boundedLipschitzEmbedding y - boundedLipschitzEmbedding (z y).1) +
              (μ.toFinsupp y - (q y : ℝ)) • boundedLipschitzEmbedding (z y).1‖
            ≤ ‖μ.toFinsupp y • (boundedLipschitzEmbedding y - boundedLipschitzEmbedding (z y).1)‖ +
              ‖(μ.toFinsupp y - (q y : ℝ)) • boundedLipschitzEmbedding (z y).1‖ := norm_add_le _ _
          _ < ε / (2 * (s.card : ℝ)) + ε / (2 * (s.card : ℝ)) := by linarith
          _ = ε / (s.card : ℝ) := by ring
      _ = ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp [ne_of_gt hcard]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hμ0 : μ = 0 := BoundedLipschitzFree.ext (Finsupp.support_eq_empty.mp hs)
    refine ⟨embed [], ?_, Set.mem_range_self []⟩
    have h0 : embed [] = 0 := rfl
    rw [hμ0, h0]
    exact Metric.mem_ball_self hε

/-- On separable metrizable spaces, `ANR` for separable metrizable spaces coincides with `ANR` for
all metrizable spaces. -/
theorem isAbsoluteNeighborhoodRetractForSeparableMetrizable_iff_forMetrizable
    (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] :
    IsAbsoluteNeighborhoodRetractForSeparableMetrizable Y ↔
      IsAbsoluteNeighborhoodRetractForMetrizable Y := by
  constructor
  · intro hY
    let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    have _ : SeparableSpace (BoundedLipschitzFree Y) := separableSpace_boundedLipschitzFree
    obtain ⟨N, hN, hrange, r, hr⟩ := hY.2.2 (isClosedEmbedding_boundedLipschitzEmbedding (Y := Y))
    exact (isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_cMap_retract Y).mpr
      ⟨BoundedLipschitzFree Y, inferInstance, inferInstance, N, hN,
        boundedLipschitzEmbedding, isClosedEmbedding_boundedLipschitzEmbedding, hrange, r, hr⟩
  · intro hY
    exact ⟨inferInstance, inferInstance, fun _ _ _ _ _ he ↦ hY.2 he⟩

/-- On separable metrizable spaces, `AR` for separable metrizable spaces coincides with `AR` for
all metrizable spaces. -/
theorem isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable
    (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] :
    IsAbsoluteRetractForSeparableMetrizable Y ↔ IsAbsoluteRetractForMetrizable Y := by
  constructor
  · intro hY
    let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    have _ : SeparableSpace (BoundedLipschitzFree Y) := separableSpace_boundedLipschitzFree
    obtain ⟨r, hr⟩ := hY.2.2 (isClosedEmbedding_boundedLipschitzEmbedding (Y := Y))
    have hret : IsRetract Y (BoundedLipschitzFree Y) :=
      ⟨⟨boundedLipschitzEmbedding, isClosedEmbedding_boundedLipschitzEmbedding.continuous⟩,
        r, ContinuousMap.ext hr⟩
    exact (isAbsoluteRetractForMetrizable_of_normedSpace (BoundedLipschitzFree Y)).of_retract hret
  · intro hY
    exact ⟨inferInstance, inferInstance, fun Z _ _ _ e he ↦ hY.2 Z e he⟩

/-- On separable metrizable spaces, `AE` for separable metrizable spaces coincides with `AE` for
all metrizable spaces. -/
theorem isAbsoluteExtensorForSeparableMetrizable_iff_forMetrizable
    (Y : Type u) [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] :
    IsAbsoluteExtensorForSeparableMetrizable Y ↔ IsAbsoluteExtensorForMetrizable Y := by
  constructor
  · intro hY
    have hAR_sep : IsAbsoluteRetractForSeparableMetrizable Y := by
      refine ⟨inferInstance, inferInstance, fun _ _ _ _ e he ↦ ?_⟩
      let eh : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
      obtain ⟨r, hr⟩ := hY he.isClosed_range (eh.symm : C(Set.range e, Y))
      exact ⟨r, fun y ↦ (congrArg (fun g : C(Set.range e, Y) ↦ g (eh y)) hr).trans
        (eh.symm_apply_apply y)⟩
    have hAR : IsAbsoluteRetractForMetrizable Y :=
      (isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable Y).mp hAR_sep
    exact ((isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable Y).mp hAR).2
  · intro hY Z _ _ _ A hA f
    exact hY Z A hA f

/-! ### 3. Homotopically trivial metrizable ANRs are contractible (van Mill, Thm 4.2.20) -/

/-- A topological space is homotopically trivial (weakly contractible) if it is nonempty,
path-connected, and all its higher homotopy groups `π_{n+1}(X, x)` are trivial. -/
def IsHomotopicallyTrivial (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ PathConnectedSpace X ∧ ∀ (x : X) (n : ℕ), Subsingleton (π_ (n + 1) X x)

/-- Definitional characterization of `IsHomotopicallyTrivial`. -/
lemma isHomotopicallyTrivial_iff (X : Type u) [TopologicalSpace X] :
    IsHomotopicallyTrivial X ↔
      Nonempty X ∧ PathConnectedSpace X ∧ ∀ (x : X) (n : ℕ), Subsingleton (π_ (n + 1) X x) :=
  Iff.rfl

private lemma subsingleton_homotopyGroup_punit (n : ℕ) :
    Subsingleton (π_ n PUnit.{u + 1} PUnit.unit) := by
  constructor
  intro a b
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      have hab : a = b := by ext x
      rw [hab]

/-- Every contractible space is homotopically trivial. -/
theorem IsHomotopicallyTrivial.of_contractibleSpace (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : IsHomotopicallyTrivial X := by
  refine ⟨inferInstance, inferInstance, fun x n ↦ ?_⟩
  let f : C(X, PUnit.{u + 1}) := ContinuousMap.const X PUnit.unit
  have hf : f.IsWeakHomotopyEquivalence :=
    ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f
  have hbij := (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective x).mp hf (n + 1)
  have _ : Subsingleton (π_ (n + 1) PUnit.{u + 1} PUnit.unit) :=
    subsingleton_homotopyGroup_punit.{u} (n + 1)
  exact hbij.1.subsingleton

/-- For a homotopically trivial space `X` and any `x₀ : X`, the constant map `PUnit → X` at `x₀`
is a weak homotopy equivalence. -/
theorem IsHomotopicallyTrivial.isWeakHomotopyEquivalence_const {X : Type u} [TopologicalSpace X]
    (h : IsHomotopicallyTrivial X) (x₀ : X) :
    (ContinuousMap.const PUnit.{u + 1} x₀).IsWeakHomotopyEquivalence := by
  have _ : PathConnectedSpace X := h.2.1
  refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective
    (PUnit.unit : PUnit.{u + 1})).mpr fun n ↦ ?_
  have _ : Subsingleton (π_ n PUnit.{u + 1} PUnit.unit) :=
    subsingleton_homotopyGroup_punit.{u} n
  have _ : Subsingleton (π_ n X ((ContinuousMap.const PUnit.{u + 1} x₀) PUnit.unit)) := by
    cases n with
    | zero => exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    | succ m => exact h.2.2 x₀ m
  exact Function.bijective_of_subsingleton' _

/-- Every open subset of a real normed space is homotopy dominated by the geometric realization of
an abstract simplicial complex (hence by a space of CW type). -/
private lemma exists_cwType_homotopy_domination_of_isOpen_normedSpace
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : TauCeti.CWType K)
      (φ : C(↥U, K)) (ψ : C(K, ↥U)), (ψ.comp φ).Homotopic (ContinuousMap.id ↥U) := by
  classical
  have hrad_ex : ∀ u : ↥U, ∃ r : ℝ, 0 < r ∧ Metric.ball u.1 (2 * r) ⊆ U := by
    intro u
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u.1 u.2
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rwa [mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0)]
  choose rad hrad_pos hrad_sub using hrad_ex
  let V : ↥U → Set ↥U := fun i ↦ (Subtype.val : ↥U → E) ⁻¹' Metric.ball i.1 (rad i)
  have hV_open : ∀ i : ↥U, IsOpen (V i) :=
    fun i ↦ Metric.isOpen_ball.preimage continuous_subtype_val
  have hV_self : ∀ i : ↥U, i ∈ V i := fun i ↦ Metric.mem_ball_self (hrad_pos i)
  have hV_cov : (Set.univ : Set ↥U) ⊆ ⋃ i : ↥U, V i :=
    fun u _ ↦ Set.mem_iUnion.mpr ⟨u, hV_self u⟩
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV_open hV_cov
  let N : AbstractSimplicialComplex ↥U :=
    { faces := {s : Finset ↥U | s.Nonempty ∧ (⋂ i ∈ s, V i).Nonempty}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
        obtain ⟨w, hw⟩ := hs.2
        refine ⟨w, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hw i (hts hi)⟩
      singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, ⟨v, by simp [hV_self v]⟩⟩ }
  let _ : LinearOrder ↥U := linearOrderOfSTO WellOrderingRel
  let _ : CWComplex (Set.univ : Set N.Realization) :=
    AbstractSimplicialComplex.realizationCWComplex N
  have _ : TauCeti.CWType N.Realization := TauCeti.CWType.of_cwComplex_univ N.Realization
  -- Construct `φ : C(↥U, N.Realization)` from the partition of unity `ρ`.
  let φFinsupp : ↥U → (↥U →₀ ℝ) := fun u ↦
    Finsupp.onFinset (ρ.finsupport u) (fun i ↦ ρ i u) fun i hi ↦
      (ρ.mem_finsupport u).mpr hi
  have hφ_apply : ∀ u i, φFinsupp u i = ρ i u := fun _ _ ↦ rfl
  have hφ_supp : ∀ u, (φFinsupp u).support = ρ.finsupport u := by
    intro u
    ext i
    simp [Finsupp.mem_support_iff, hφ_apply, ρ.mem_finsupport]
  have hφ_sum : ∀ u, (φFinsupp u).sum (fun _ r ↦ r) = 1 := by
    intro u
    rw [Finsupp.sum, hφ_supp u]
    exact ρ.sum_finsupport (Set.mem_univ u)
  have hφ_supp_ne : ∀ u, (ρ.finsupport u).Nonempty := by
    intro u
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ u)
    exact ⟨i, (ρ.mem_finsupport u).mpr (ne_of_gt hi)⟩
  have hφ_face : ∀ u, ρ.finsupport u ∈ N := fun u ↦ by
    refine ⟨hφ_supp_ne u, ⟨u, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩⟩
    exact hρ_sub i (subset_tsupport (ρ i) ((ρ.mem_finsupport u).mp hi))
  have hmem_simplex : ∀ (u : ↥U) (S : Finset ↥U) (inst : DecidableEq (↥U →₀ ℝ)),
      ρ.finsupport u ⊆ S →
      φFinsupp u ∈ convexHull ℝ
        ((@Finset.image _ _ inst (fun v : ↥U ↦ Finsupp.single v (1 : ℝ)) S :
          Finset (↥U →₀ ℝ)) : Set (↥U →₀ ℝ)) := by
    intro u S inst hS
    have hset : ((@Finset.image _ _ inst (fun v : ↥U ↦ Finsupp.single v (1 : ℝ)) S :
        Finset (↥U →₀ ℝ)) : Set (↥U →₀ ℝ)) =
        (fun v : ↥U ↦ Finsupp.single v (1 : ℝ)) '' (S : Set ↥U) := by
      ext x; simp
    rw [hset, AbstractSimplicialComplex.mem_standardSimplex_iff]
    exact ⟨fun i ↦ ρ.nonneg i u, hφ_sum u, by rw [hφ_supp u]; exact hS⟩
  have hφ_mem :
      ∀ u, φFinsupp u ∈ (AbstractSimplicialComplex.standardGeometricComplex N).space := by
    intro u
    rw [AbstractSimplicialComplex.mem_realization_iff]
    exact ⟨ρ.finsupport u, hφ_face u, hmem_simplex u (ρ.finsupport u) _ (Finset.Subset.refl _)⟩
  let φFun : ↥U → N.Realization := fun u ↦ ⟨φFinsupp u, hφ_mem u⟩
  have hφ_cont : Continuous φFun := by
    rw [continuous_iff_continuousAt]
    intro u₀
    set F : Finset ↥U := ρ.fintsupport u₀
    have hF_face : F ∈ N := by
      refine ⟨(hφ_supp_ne u₀).mono (ρ.finsupport_subset_fintsupport u₀),
        ⟨u₀, Set.mem_iInter₂.mpr fun i hi ↦ hρ_sub i ((ρ.mem_fintsupport_iff u₀ i).mp hi)⟩⟩
    let σ : TauCeti.SetLike.Face N := ⟨F, hF_face⟩
    obtain ⟨W, hW_sub, hW_open, hu₀W⟩ :=
      mem_nhds_iff.mp (ρ.eventually_finsupport_subset (x₀ := u₀))
    let φLocal : ↥W → AbstractSimplicialComplex.StandardSimplex σ.1 := fun w ↦
      ⟨φFinsupp w.1, hmem_simplex w.1 σ.1 _ (hW_sub w.2)⟩
    have hφLocal_cont : Continuous φLocal := by
      rw [continuous_induced_rng, continuous_pi_iff]
      intro i
      exact (ρ i).continuous.comp continuous_subtype_val
    have hcontOn : ContinuousOn φFun W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : W.domRestrict φFun = AbstractSimplicialComplex.faceInclusion N σ ∘ φLocal := by
        funext w
        apply Subtype.ext
        exact (AbstractSimplicialComplex.faceInclusion_val N σ (φLocal w)).symm
      rw [heq]
      exact (AbstractSimplicialComplex.continuous_faceInclusion N σ).comp hφLocal_cont
    exact hcontOn.continuousAt (hW_open.mem_nhds hu₀W)
  let φ : C(↥U, N.Realization) := ⟨φFun, hφ_cont⟩
  -- Key convexity lemma: for any `s ∈ N` and convex weights on `s`, the combination lies in a ball
  -- `Metric.ball i₀.1 (2 * rad i₀) ⊆ U`, and any point `w ∈ ⋂ i ∈ s, V i` also lies in that ball.
  have hball_of_face : ∀ {s : Finset ↥U} (hs : s ∈ N) {w : ↥U} (hw : w ∈ ⋂ i ∈ s, V i),
      ∃ i₀ ∈ s, w.1 ∈ Metric.ball i₀.1 (2 * rad i₀) ∧
        ∀ i ∈ s, i.1 ∈ Metric.ball i₀.1 (2 * rad i₀) := by
    intro s hs w hw
    obtain ⟨i₀, hi₀s, hi₀_max⟩ := s.exists_max_image rad hs.1
    refine ⟨i₀, hi₀s, ?_, fun i his ↦ ?_⟩
    · have hwi₀ : dist w.1 i₀.1 < rad i₀ := Set.mem_iInter₂.mp hw i₀ hi₀s
      have hpos : 0 < rad i₀ := hrad_pos i₀
      rw [Metric.mem_ball]
      linarith
    · have hwi : dist w.1 i.1 < rad i := Set.mem_iInter₂.mp hw i his
      have hwi₀ : dist w.1 i₀.1 < rad i₀ := Set.mem_iInter₂.mp hw i₀ hi₀s
      have hle : rad i ≤ rad i₀ := hi₀_max i his
      rw [Metric.mem_ball]
      calc
        dist i.1 i₀.1 ≤ dist i.1 w.1 + dist w.1 i₀.1 := dist_triangle _ _ _
        _ = dist w.1 i.1 + dist w.1 i₀.1 := by rw [dist_comm i.1 w.1]
        _ < rad i + rad i₀ := add_lt_add hwi hwi₀
        _ ≤ 2 * rad i₀ := by linarith
  -- Construct `ψ : C(N.Realization, ↥U)`.
  let ψE : N.Realization → E := fun x ↦ x.1.sum fun i r ↦ r • i.1
  have hψE_mem : ∀ x : N.Realization, ψE x ∈ U := by
    intro x
    have hs : x.1.support ∈ N := AbstractSimplicialComplex.support_mem N x
    obtain ⟨w, hw⟩ := hs.2
    obtain ⟨i₀, _, _, hball⟩ := hball_of_face hs hw
    have hmem_ball : ψE x ∈ Metric.ball i₀.1 (2 * rad i₀) := by
      dsimp only [ψE]
      rw [Finsupp.sum]
      exact (convex_ball i₀.1 (2 * rad i₀)).sum_mem
        (fun i _ ↦ AbstractSimplicialComplex.Realization.nonneg N x i)
        (AbstractSimplicialComplex.Realization.sum_eq_one N x)
        (fun i hi ↦ hball i hi)
    exact hrad_sub i₀ hmem_ball
  have hψE_cont : Continuous ψE := by
    rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
    intro σ
    have heq : ψE ∘ AbstractSimplicialComplex.faceInclusion N σ =
        fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ ∑ i ∈ σ.1, (y.1 i) • i.1 := by
      funext y
      dsimp only [Function.comp_apply, ψE]
      rw [AbstractSimplicialComplex.faceInclusion_val]
      exact Finsupp.sum_of_support_subset y.1
        (AbstractSimplicialComplex.StandardSimplex.support_subset y) _ (fun _ _ ↦ zero_smul _ _)
    rw [heq]
    have hsum_cont : ∀ s : Finset ↥U,
        Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
          ∑ i ∈ s, (y.1 i) • i.1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a t ha ih =>
        have hcoord : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ y.1 a) :=
          (continuous_apply a).comp continuous_induced_dom
        have hterm : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
            (y.1 a) • a.1 + ∑ i ∈ t, (y.1 i) • i.1) :=
          (hcoord.smul (continuous_const (y := a.1))).add ih
        simpa [Finset.sum_insert ha] using hterm
    exact hsum_cont σ.1
  let ψ : C(N.Realization, ↥U) := ⟨fun x ↦ ⟨ψE x, hψE_mem x⟩, hψE_cont.subtype_mk hψE_mem⟩
  -- Straight-line homotopy between `id` and `ψ ∘ φ` inside `U`.
  have hH_mem : ∀ (p : unitInterval × ↥U),
      (1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • (ψ (φ p.2)).1 ∈ U := by
    rintro ⟨t, u⟩
    have hs : ρ.finsupport u ∈ N := hφ_face u
    have hu_inter : u ∈ ⋂ i ∈ ρ.finsupport u, V i :=
      Set.mem_iInter₂.mpr fun i hi ↦ hρ_sub i (subset_tsupport (ρ i) ((ρ.mem_finsupport u).mp hi))
    obtain ⟨i₀, _, hu_ball, hball⟩ := hball_of_face hs hu_inter
    have hψ_ball : (ψ (φ u)).1 ∈ Metric.ball i₀.1 (2 * rad i₀) := by
      change (φFinsupp u).sum (fun i r ↦ r • i.1) ∈ Metric.ball i₀.1 (2 * rad i₀)
      rw [Finsupp.sum, hφ_supp u]
      exact (convex_ball i₀.1 (2 * rad i₀)).sum_mem
        (fun i _ ↦ ρ.nonneg i u)
        (ρ.sum_finsupport (Set.mem_univ u))
        (fun i hi ↦ hball i hi)
    have hcomb : (1 - (t : ℝ)) • u.1 + (t : ℝ) • (ψ (φ u)).1 ∈ Metric.ball i₀.1 (2 * rad i₀) :=
      (convex_ball i₀.1 (2 * rad i₀)) hu_ball hψ_ball
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    exact hrad_sub i₀ hcomb
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (ψ.comp φ) :=
    { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • (ψ (φ p.2)).1, hH_mem p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ hH_mem
        have ht : Continuous (fun p : unitInterval × ↥U ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hu : Continuous (fun p : unitInterval × ↥U ↦ p.2.1) :=
          continuous_subtype_val.comp continuous_snd
        have hψφ : Continuous (fun p : unitInterval × ↥U ↦ (ψ (φ p.2)).1) :=
          continuous_subtype_val.comp ((ψ.comp φ).continuous.comp continuous_snd)
        exact ((continuous_const.sub ht).smul hu).add (ht.smul hψφ)
      map_zero_left := fun u ↦ by
        apply Subtype.ext
        change (1 - (0 : ℝ)) • u.1 + (0 : ℝ) • (ψ (φ u)).1 = u.1
        simp
      map_one_left := fun u ↦ by
        apply Subtype.ext
        change (1 - (1 : ℝ)) • u.1 + (1 : ℝ) • (ψ (φ u)).1 = (ψ (φ u)).1
        simp }
  exact ⟨N.Realization, inferInstance, inferInstance, φ, ψ, ContinuousMap.Homotopic.symm ⟨H⟩⟩

/-- Every homotopically trivial metrizable absolute neighborhood retract is contractible. -/
theorem contractibleSpace_of_anr_of_isHomotopicallyTrivial {X : Type u} [TopologicalSpace X]
    (hANR : IsAbsoluteNeighborhoodRetractForMetrizable X) (hht : IsHomotopicallyTrivial X) :
    ContractibleSpace X := by
  have _ : Nonempty X := hht.1
  obtain ⟨E, _, _, U, ι, r, hU, hι, hrange, hr_cont, hr⟩ :=
    (isAbsoluteNeighborhoodRetractForMetrizable_iff_exists_normedSpace_retract X).mp hANR
  obtain ⟨K, _, _, φ, ψ, hψφ⟩ := exists_cwType_homotopy_domination_of_isOpen_normedSpace hU
  let iU : C(X, ↥U) := ⟨fun x ↦ ⟨ι x, hrange ⟨x, rfl⟩⟩, hι.continuous.subtype_mk _⟩
  let rU : C(↥U, X) := ⟨fun u ↦ r u.1, continuousOn_iff_continuous_domRestrict.mp hr_cont⟩
  have hrUiU : rU.comp iU = ContinuousMap.id X := ContinuousMap.ext hr
  let iX : C(X, K) := φ.comp iU
  let rX : C(K, X) := rU.comp ψ
  have hdom : (rX.comp iX).Homotopic (ContinuousMap.id X) := by
    have h1 : (rX.comp iX) = rU.comp ((ψ.comp φ).comp iU) := rfl
    rw [h1]
    have h2 : (rU.comp ((ψ.comp φ).comp iU)).Homotopic (rU.comp ((ContinuousMap.id ↥U).comp iU)) :=
      (ContinuousMap.Homotopic.refl rU).comp (hψφ.comp (ContinuousMap.Homotopic.refl iU))
    simpa [ContinuousMap.id_comp, hrUiU] using h2
  obtain ⟨x₀⟩ := hht.1
  let c : C(PUnit.{u + 1}, X) := ContinuousMap.const PUnit.{u + 1} x₀
  have hc : c.IsWeakHomotopyEquivalence := hht.isWeakHomotopyEquivalence_const x₀
  obtain ⟨g', hg'⟩ := hc.exists_comp_homotopic rX
  have hnull : (ContinuousMap.id X).Homotopic (ContinuousMap.const X x₀) := by
    have hcg : (c.comp g').comp iX = ContinuousMap.const X x₀ := ContinuousMap.ext fun _ ↦ rfl
    have h3 : ((c.comp g').comp iX).Homotopic (rX.comp iX) :=
      hg'.comp (ContinuousMap.Homotopic.refl iX)
    rw [hcg] at h3
    exact hdom.symm.trans h3.symm
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x₀, hnull⟩

/-! ### 4. Theorem `coro:contrCW`: contractibility via finite spaces -/

/-- The countable product `ℕ → ℝ` (lifted to `Type u`) lies in `{M → Λ, Λ → •}^{lr}`. -/
theorem pi_nat_real_mem_rlp_llp_contractibleGenProp :
    contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of (ULift.{u} (ℕ → ℝ)))) := by
  intro A B f hf
  rw [hasLiftingProperty_toPt_iff]
  intro t
  have hreal : HasLiftingProperty f (toPt (TopCat.of (ULift.{u} ℝ))) :=
    real_mem_rlp_llp_contractibleGenProp.{u} f hf
  rw [hasLiftingProperty_toPt_iff] at hreal
  have hcoord : ∀ n : ℕ, ∃ h : B ⟶ TopCat.of (ULift.{u} ℝ),
      ∀ a, h (f a) = ULift.up ((t a).down n) := by
    intro n
    let tn : A ⟶ TopCat.of (ULift.{u} ℝ) :=
      TopCat.ofHom ⟨fun a ↦ ULift.up ((t a).down n),
        continuous_uliftUp.comp ((continuous_apply n).comp
          (continuous_uliftDown.comp t.hom.continuous))⟩
    exact hreal tn
  choose h hh using hcoord
  refine ⟨TopCat.ofHom ⟨fun x ↦ ULift.up (fun n ↦ (h n x).down),
      continuous_uliftUp.comp (continuous_pi fun n ↦
        continuous_uliftDown.comp (h n).hom.continuous)⟩, fun a ↦ ?_⟩
  apply ULift.ext
  funext n
  exact congrArg ULift.down (hh n a)

/-- For a separable completely metrizable space `X`, `(X ⟶ {•}) ∈ {M → Λ, Λ → •}^{lr}` if and only
if `X` is a retract of `ℕ → ℝ`. -/
theorem coro_contrCW_retract (X : Type u) [TopologicalSpace X] [SeparableSpace X]
    [IsCompletelyMetrizableSpace X] :
    contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of X)) ↔
      TopologicalSpace.IsRetract X (ℕ → ℝ) := by
  constructor
  · intro hrlp
    obtain ⟨e, he⟩ := exists_isClosedEmbedding_pi_nat_real X
    let eLift : TopCat.of X ⟶ TopCat.of (ULift.{u} (ℕ → ℝ)) :=
      TopCat.ofHom ⟨fun x ↦ ULift.up (e x), continuous_uliftUp.comp he.continuous⟩
    have heLift : Topology.IsClosedEmbedding eLift :=
      Homeomorph.ulift.symm.isClosedEmbedding.comp he
    have _ : MetrizableSpace (ULift.{u} (ℕ → ℝ)) :=
      Homeomorph.ulift.isEmbedding.metrizableSpace
    have hllp : contractibleGenProp.{u}.llp eLift := by
      rw [llp_contractibleGenProp_iff]
      exact ⟨(hasLiftingProperty_m5ToLambda3_iff_isClosedEmbedding_of_metrizable eLift).mp heLift,
        hasLiftingProperty_lambda3ToPt_of_isClosedEmbedding heLift⟩
    obtain ⟨rLift, hrLift⟩ := (hasLiftingProperty_toPt_iff eLift).mp (hrlp eLift hllp) (𝟙 _)
    refine ⟨⟨e, he.continuous⟩,
      ⟨fun v ↦ rLift (ULift.up v), rLift.hom.continuous.comp continuous_uliftUp⟩,
      ContinuousMap.ext fun x ↦ hrLift x⟩
  · intro hret
    obtain ⟨i, r, hri⟩ := hret
    intro A B f hf
    let iLift : TopCat.of X ⟶ TopCat.of (ULift.{u} (ℕ → ℝ)) :=
      TopCat.ofHom ⟨fun x ↦ ULift.up (i x), continuous_uliftUp.comp i.continuous⟩
    let rLift : TopCat.of (ULift.{u} (ℕ → ℝ)) ⟶ TopCat.of X :=
      TopCat.ofHom ⟨fun v ↦ r v.down, r.continuous.comp continuous_uliftDown⟩
    exact hasLiftingProperty_of_retract_right iLift rLift (𝟙 ptTop.{u}) (𝟙 ptTop.{u})
      (fun x ↦ congrArg (fun g : C(X, X) ↦ g x) hri) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (pi_nat_real_mem_rlp_llp_contractibleGenProp.{u} f hf)

/-- For a separable completely metrizable space `X` that is an absolute neighborhood retract for
separable metrizable spaces, six-way equivalence of the lifting property, being a retract of
`ℕ → ℝ`, contractibility, homotopic triviality, being an absolute retract, and being an absolute
extensor for separable metrizable spaces. -/
theorem coro_contrCW_tfae (X : Type u) [TopologicalSpace X] [SeparableSpace X]
    [IsCompletelyMetrizableSpace X]
    (hANR : IsAbsoluteNeighborhoodRetractForSeparableMetrizable X) :
    List.TFAE [
      contractibleGenProp.{u}.llp.rlp (toPt (TopCat.of X)),
      TopologicalSpace.IsRetract X (ℕ → ℝ),
      ContractibleSpace X,
      IsHomotopicallyTrivial X,
      IsAbsoluteRetractForSeparableMetrizable X,
      IsAbsoluteExtensorForSeparableMetrizable X
    ] := by
  have hANR_met : IsAbsoluteNeighborhoodRetractForMetrizable X :=
    (isAbsoluteNeighborhoodRetractForSeparableMetrizable_iff_forMetrizable X).mp hANR
  tfae_have 1 ↔ 2 := coro_contrCW_retract X
  tfae_have 2 → 5 := fun hret ↦
    (isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable X).mpr
      (isAbsoluteRetractForMetrizable_pi_nat_real.of_retract hret)
  tfae_have 5 → 6 := fun hAR ↦
    (isAbsoluteExtensorForSeparableMetrizable_iff_forMetrizable X).mpr
      ((isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable X).mp
        ((isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable X).mp hAR)).2
  tfae_have 6 → 5 := fun hAE ↦
    (isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable X).mpr
      ((isAbsoluteRetractForMetrizable_iff_isAbsoluteExtensorForMetrizable X).mpr
        ⟨inferInstance, (isAbsoluteExtensorForSeparableMetrizable_iff_forMetrizable X).mp hAE⟩)
  tfae_have 5 → 2 := fun hAR ↦ by
    obtain ⟨e, he⟩ := exists_isClosedEmbedding_pi_nat_real X
    let eLift : X → ULift.{u} (ℕ → ℝ) := fun x ↦ ULift.up (e x)
    have heLift : Topology.IsClosedEmbedding eLift :=
      Homeomorph.ulift.symm.isClosedEmbedding.comp he
    have _ : SeparableSpace (ULift.{u} (ℕ → ℝ)) :=
      Homeomorph.ulift.symm.surjective.denseRange.separableSpace Homeomorph.ulift.symm.continuous
    have _ : MetrizableSpace (ULift.{u} (ℕ → ℝ)) :=
      Homeomorph.ulift.isEmbedding.metrizableSpace
    obtain ⟨r, hr⟩ := hAR.2.2 heLift
    exact ⟨⟨e, he.continuous⟩,
      ⟨fun v ↦ r (ULift.up v), r.continuous.comp continuous_uliftUp⟩,
      ContinuousMap.ext hr⟩
  tfae_have 5 → 3 := fun hAR ↦
    ((isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable X).mp hAR).contractibleSpace
  tfae_have 3 → 4 := fun hC ↦ @IsHomotopicallyTrivial.of_contractibleSpace X _ hC
  tfae_have 4 → 3 := fun hht ↦ contractibleSpace_of_anr_of_isHomotopicallyTrivial hANR_met hht
  tfae_have 3 → 5 := fun hC ↦
    (isAbsoluteRetractForSeparableMetrizable_iff_forMetrizable X).mpr
      ((isAbsoluteRetractForMetrizable_iff_contractibleSpace_and_anr X).mpr ⟨hC, hANR_met⟩)
  tfae_finish

/-- Concrete non-degenerate witness for `IsAbsoluteNeighborhoodRetractForSeparableMetrizable`:
the unit interval `unitInterval`. -/
theorem isAbsoluteNeighborhoodRetractForSeparableMetrizable_unitInterval :
    IsAbsoluteNeighborhoodRetractForSeparableMetrizable unitInterval :=
  (isAbsoluteNeighborhoodRetractForSeparableMetrizable_iff_forMetrizable unitInterval).mpr
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_Icc (0 : ℝ) 1))

end Papers.arxiv_2409_20464
