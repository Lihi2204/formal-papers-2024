module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Topology.Covering.Basic
public import Papers.arxiv_2406_18396.Basic

import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Convex.PathConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Proper

/-!
# Lifting of Holomorphic Retracts under Proper Holomorphic Maps

This module formalizes Proposition 3.1 and Remark 3.2 of Section 3 (*"Lifting of retracts"*) of
Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and the tetrablock"*
(`arXiv:2406.18396v1`), under standard Lean axioms:

1. **Topological and simple-connectivity properties of holomorphic retracts**:
   Every holomorphic retract $M \subseteq G$ of an open set $G$ in a complex normed space is
   locally path-connected in the subspace topology, and if $G$ is simply connected (for instance,
   nonempty and star-convex) then every holomorphic retract $M \subseteq G$ is simply connected.
2. **Unbranched covering structure away from the branch locus $\pi(\mathcal{J}(\pi))$**:
   For a proper holomorphic map $\pi : D \to G$ of finite multiplicity $k$ on a finite-dimensional
   complex normed space, $\pi$ restricts to a local biholomorphism at every non-critical point
   $z \in D \setminus \mathcal{J}(\pi)$ and to an unbranched $k$-sheeted covering map over the
   regular value locus $G \setminus \pi(\mathcal{J}(\pi))$.
3. **Lifting of simply connected holomorphic retracts**:
   Any simply connected holomorphic retract $M \subseteq G$ disjoint from $\pi(\mathcal{J}(\pi))$
   with retraction $R : G \to M$ lifts through each of the $k$ points $z_j \in D \cap \pi^{-1}\{w\}$
   over $w \in M$ via a holomorphic section $i_j$ to a holomorphic retract
   $N_j = i_j(M) \subseteq D$ with retraction $R_j = i_j \circ R \circ \pi$, satisfying
   $\pi(N_j) = M$ and `Complex.IsBiholomorphicOn π N_j M`.

## Main declarations

* `Papers.arxiv_2406_18396.IsHolomorphicRetract.locallyPathConnectedSpace`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isSimplyConnected`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract.isSimplyConnected_of_starConvex`.
* `Papers.arxiv_2406_18396.exists_partialBiholomorphism_of_notMem_criticalSet`,
  `Papers.arxiv_2406_18396.IsProperHolomorphicMultiplicity.isCoveringMapOn_subtype`,
  `Papers.arxiv_2406_18396.IsProperHolomorphicMultiplicity.isCoveringMap_regular`.
* `Papers.arxiv_2406_18396.exists_holomorphicRetraction_lift_of_mem_fiber`,
  `Papers.arxiv_2406_18396.lifting_holomorphic_retracts`,
  `Papers.arxiv_2406_18396.exists_fin_lifted_holomorphic_retracts`.

## Source correspondence

* `main.tex` (Section 3, lines 611–641):
  - Proposition 3.1 (`\label{proposition:lifting-retracts}`, lines 615–626):
    `exists_holomorphicRetraction_lift_of_mem_fiber`, `lifting_holomorphic_retracts`,
    `exists_fin_lifted_holomorphic_retracts`.
  - Remark 3.2 (lines 639–641): `IsHolomorphicRetract.isSimplyConnected`,
    `IsHolomorphicRetract.isSimplyConnected_of_starConvex`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2406_18396

/-! ### 1. Topological Properties of Holomorphic Retracts and Simple Connectivity -/

section RetractTopology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The image $M = R(G)$ of a holomorphic retraction $R$ on $G$ is contained in $G$. -/
theorem IsHolomorphicRetraction.image_subset {G : Set F} {R : F → F}
    (hR : IsHolomorphicRetraction G R) : R '' G ⊆ G :=
  hR.2.1.image_subset

/-- A holomorphic retraction $R$ on $G$ fixes every point of its image $R(G)$ pointwise. -/
theorem IsHolomorphicRetraction.apply_eq_self_of_mem_image {G : Set F} {R : F → F}
    (hR : IsHolomorphicRetraction G R) {w : F} (hw : w ∈ R '' G) : R w = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact hR.2.2 z hz

/-- Every holomorphic retract $M$ of an open subset $G \subseteq F$ is locally path-connected in
the subspace topology, as a continuous retract (hence topological quotient) of the open subset
$G$. -/
theorem IsHolomorphicRetract.locallyPathConnectedSpace {G M : Set F} (hG : IsOpen G)
    (hM : IsHolomorphicRetract G M) : LocallyPathConnectedSpace M := by
  obtain ⟨R, hR, hRM⟩ := hM
  have hMG : M ⊆ G := hRM ▸ hR.image_subset
  let r : G → M := fun z ↦ ⟨R z.1, hRM ▸ mem_image_of_mem R z.2⟩
  let ι : M → G := fun w ↦ ⟨w.1, hMG w.2⟩
  have hr : Continuous r :=
    (hR.1.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hright : ∀ w : M, r (ι w) = w := fun w ↦
    Subtype.ext (hR.apply_eq_self_of_mem_image (hRM.symm ▸ w.2))
  have hquot : IsQuotientMap r := by
    rw [isQuotientMap_iff]
    refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ ?_⟩, fun w ↦ ⟨ι w, hright w⟩⟩
    rw [isOpen_coinduced]
    refine ⟨fun hs ↦ hs.preimage hr, fun hs ↦ ?_⟩
    convert hs.preimage hι using 1
    ext w
    simp only [mem_preimage, hright w]
  have : LocallyPathConnectedSpace G := hG.locallyPathConnectedSpace
  exact hquot.locallyPathConnectedSpace

/-- If $G \subseteq F$ is simply connected, then any holomorphic retract $M \subseteq G$ is simply
connected. -/
theorem IsHolomorphicRetract.isSimplyConnected {G M : Set F}
    (hG : IsSimplyConnected G) (hM : IsHolomorphicRetract G M) : IsSimplyConnected M := by
  obtain ⟨R, hR, hRM⟩ := hM
  have hMG : M ⊆ G := hRM ▸ hR.image_subset
  let r : C(G, M) :=
    ⟨fun z ↦ ⟨R z.1, hRM ▸ mem_image_of_mem R z.2⟩,
      (hR.1.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩
  let ι : C(M, G) := ⟨fun w ↦ ⟨w.1, hMG w.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hri : ∀ w : M, r (ι w) = w := fun w ↦
    Subtype.ext (hR.apply_eq_self_of_mem_image (hRM.symm ▸ w.2))
  have : SimplyConnectedSpace G := hG
  have hMpc : PathConnectedSpace M :=
    isPathConnected_iff_pathConnectedSpace.mp
      (hRM ▸ hG.isPathConnected.image' hR.1.continuousOn)
  rw [IsSimplyConnected, simply_connected_iff_loops_nullhomotopic]
  refine ⟨hMpc, fun x γ ↦ ?_⟩
  obtain ⟨H⟩ : Path.Homotopic (γ.map ι.continuous) (Path.refl (ι x)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  refine ⟨{
    toContinuousMap := r.comp H.toContinuousMap
    map_zero_left := fun t ↦ by change r (H (0, t)) = γ t; rw [H.apply_zero]; exact hri (γ t)
    map_one_left := fun t ↦ by change r (H (1, t)) = x; rw [H.apply_one]; exact hri x
    prop' := fun s t ht ↦ by change r (H.curry s t) = γ t; rw [H.prop s t ht]; exact hri (γ t)
  }⟩

/-- Every holomorphic retract $M$ of a nonempty star-convex set $G \subseteq F$ is simply
connected. -/
theorem IsHolomorphicRetract.isSimplyConnected_of_starConvex {G M : Set F} {z₀ : F}
    (hstar : StarConvex ℝ z₀ G) (hne : G.Nonempty) (hM : IsHolomorphicRetract G M) :
    IsSimplyConnected M :=
  hM.isSimplyConnected (hstar.isSimplyConnected hne)

end RetractTopology

/-! ### 2. Unbranched Covering Property Away from the Critical Locus -/

section UnbranchedCovering

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For a proper holomorphic map $\pi : D \to G$ of multiplicity $k$, the regular value locus
$G \setminus \pi(\mathcal{J}(\pi))$ is open in $F$. -/
theorem IsProperHolomorphicMultiplicity.isOpen_diff_criticalLocus {k : ℕ} {D : Set E} {G : Set F}
    {π : E → F} (hπ : IsProperHolomorphicMultiplicity k D G π) :
    IsOpen (G \ criticalLocus D π) := by
  have heq : G \ criticalLocus D π =
      Subtype.val '' ((Subtype.val ⁻¹' criticalLocus D π : Set G)ᶜ) := by
    ext w
    exact ⟨fun ⟨hwG, hwcrit⟩ ↦ ⟨⟨w, hwG⟩, hwcrit, rfl⟩,
      fun ⟨⟨_, huG⟩, hucrit, h⟩ ↦ h ▸ ⟨huG, hucrit⟩⟩
  rw [heq]
  exact hπ.2.2.2.1.isOpenMap_subtype_val _ hπ.2.2.2.2.2.2.2.2.2.1.isOpen_compl

/-- For a proper holomorphic map $\pi : D \to G$ of multiplicity $k$, the regular domain
$D \cap \pi^{-1}(G \setminus \pi(\mathcal{J}(\pi)))$ is open in $E$. -/
theorem IsProperHolomorphicMultiplicity.isOpen_regularPreimage {k : ℕ} {D : Set E} {G : Set F}
    {π : E → F} (hπ : IsProperHolomorphicMultiplicity k D G π) :
    IsOpen (D ∩ π ⁻¹' (G \ criticalLocus D π)) :=
  hπ.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage hπ.2.1 hπ.isOpen_diff_criticalLocus

/-- Every point of $D$ mapping outside $\pi(\mathcal{J}(\pi))$ lies in $D \setminus
\mathcal{J}(\pi)$. -/
theorem notMem_criticalSet_of_notMem_criticalLocus {D : Set E} {π : E → F} {z : E}
    (hz : π z ∉ criticalLocus D π) : z ∉ criticalSet D π := fun hcrit ↦
  hz ⟨z, hcrit, rfl⟩

/-- **Holomorphic inverse function theorem away from $\mathcal{J}(\pi)$**: if $E$ is
finite-dimensional over $\mathbb{C}$, $D \subseteq E$ is open, $\pi$ is complex differentiable on
$D$, and $z \in D \setminus \mathcal{J}(\pi)$, then $\pi$ restricts to a bundled
`Complex.PartialBiholomorphism E F` on an open neighborhood of $z$ contained in any prescribed open
subset $U \subseteq D$ containing $z$. -/
theorem exists_partialBiholomorphism_of_notMem_criticalSet [FiniteDimensional ℂ E]
    {D U : Set E} {π : E → F} (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hπ : DifferentiableOn ℂ π D) {z : E} (hzU : z ∈ U) (hzcrit : z ∉ criticalSet D π) :
    ∃ e : Complex.PartialBiholomorphism E F, (e : E → F) = π ∧ z ∈ e.source ∧ e.source ⊆ U := by
  have hzD : z ∈ D := hUD hzU
  have hinv : (fderiv ℂ π z).IsInvertible := by by_contra h; exact hzcrit ⟨hzD, h⟩
  obtain ⟨L, hL⟩ := hinv
  have : FiniteDimensional ℂ F := L.toLinearEquiv.finiteDimensional
  obtain ⟨Θ, hΘcoe, hzΘ, hΘsub, hΘan, hΘsymm⟩ :=
    ((hπ.analyticOnNhd_of_finiteDimensional hD) z hzD).exists_openPartialHomeomorph hL.symm
      (hU.mem_nhds hzU)
  have hΘdiff : DifferentiableOn ℂ Θ.toFun Θ.source := by
    change DifferentiableOn ℂ Θ Θ.source; rw [hΘcoe]; exact hΘan.differentiableOn
  let e : Complex.PartialBiholomorphism E F := ⟨Θ, hΘdiff, hΘsymm.differentiableOn⟩
  refine ⟨e, ?_, hzΘ, hΘsub⟩
  rw [← Complex.PartialBiholomorphism.coe_toOpenPartialHomeomorph]
  exact hΘcoe

/-- Away from $\mathcal{J}(\pi)$, a holomorphic map on an open subset $D$ of a finite-dimensional
complex normed space is a local homeomorphism (`IsLocalHomeomorphOn`). -/
theorem isLocalHomeomorphOn_diff_criticalSet [FiniteDimensional ℂ E] {D : Set E} {π : E → F}
    (hD : IsOpen D) (hπ : DifferentiableOn ℂ π D) :
    IsLocalHomeomorphOn π (D \ criticalSet D π) := by
  intro z hz
  obtain ⟨e, hecoe, hze, -⟩ :=
    exists_partialBiholomorphism_of_notMem_criticalSet hD hD Subset.rfl hπ hz.1 hz.2
  refine ⟨e.toOpenPartialHomeomorph, hze, ?_⟩
  rw [Complex.PartialBiholomorphism.coe_toOpenPartialHomeomorph]
  exact hecoe.symm

private lemma finiteDimensional_codomain_of_isProperHolomorphicMultiplicity
    [FiniteDimensional ℂ E] {k : ℕ} {D : Set E} {G : Set F} {π : E → F}
    (hπ : IsProperHolomorphicMultiplicity k D G π) : FiniteDimensional ℂ F := by
  obtain ⟨w₀, hw₀G, hw₀crit⟩ := hπ.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨z₀, hz₀D, rfl⟩ := hπ.2.2.2.2.2.2.1 hw₀G
  have hinv : (fderiv ℂ π z₀).IsInvertible := by
    by_contra h
    exact hw₀crit ⟨z₀, ⟨hz₀D, h⟩, rfl⟩
  obtain ⟨L, _⟩ := hinv
  exact L.toLinearEquiv.finiteDimensional

/-- For a proper holomorphic map $\pi : D \to G$ of multiplicity $k$ on a finite-dimensional
complex normed space $E$, the restriction $z \mapsto \pi(z)$ on $\↥D$ is a local homeomorphism
above the regular value locus $G \setminus \pi(\mathcal{J}(\pi))$. -/
theorem IsProperHolomorphicMultiplicity.isLocalHomeomorphOn_subtype [FiniteDimensional ℂ E]
    {k : ℕ} {D : Set E} {G : Set F} {π : E → F}
    (hπ : IsProperHolomorphicMultiplicity k D G π) :
    IsLocalHomeomorphOn (fun z : D ↦ π z.1)
      ((fun z : D ↦ π z.1) ⁻¹' (G \ criticalLocus D π)) := by
  have hlocD : IsLocalHomeomorphOn (Subtype.val : D → E)
      ((fun z : D ↦ π z.1) ⁻¹' (G \ criticalLocus D π)) :=
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp
      hπ.2.1.isOpenEmbedding_subtypeVal.isLocalHomeomorph).mono (subset_univ _)
  have hlocπ : IsLocalHomeomorphOn π (D \ criticalSet D π) :=
    isLocalHomeomorphOn_diff_criticalSet hπ.2.1 hπ.2.2.2.2.2.1
  exact hlocπ.comp hlocD fun z hz ↦ ⟨z.2, notMem_criticalSet_of_notMem_criticalLocus hz.2⟩

/-- **Unbranched covering over $G \setminus \pi(\mathcal{J}(\pi))$**: if $\pi : D \to G$ is a
proper holomorphic map of multiplicity $k$ on a finite-dimensional complex normed space $E$, then
`fun z : D ↦ π z.1` is a covering map over $G \setminus \pi(\mathcal{J}(\pi))$. -/
theorem IsProperHolomorphicMultiplicity.isCoveringMapOn_subtype [FiniteDimensional ℂ E]
    {k : ℕ} {D : Set E} {G : Set F} {π : E → F}
    (hπ : IsProperHolomorphicMultiplicity k D G π) :
    IsCoveringMapOn (fun z : D ↦ π z.1) (G \ criticalLocus D π) := by
  have : FiniteDimensional ℂ F :=
    finiteDimensional_codomain_of_isProperHolomorphicMultiplicity hπ
  refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage
    hπ.isOpen_diff_criticalLocus hπ.isLocalHomeomorphOn_subtype fun K hKsub hKcomp ↦ ?_
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' ((fun z : D ↦ π z.1) ⁻¹' K) = D ∩ π ⁻¹' K := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_left, mem_inter_iff, and_comm]
  rw [himg]
  exact hπ.2.2.2.2.2.2.2.2.1 K (hKsub.trans sdiff_subset) hKcomp

/-- **Unbranched covering map between regular open domains**: the restriction of $\pi$ from
$D_0 = D \cap \pi^{-1}(G \setminus \pi(\mathcal{J}(\pi)))$ onto
$G_0 = G \setminus \pi(\mathcal{J}(\pi))$ is an unbranched covering map (`IsCoveringMap`). -/
theorem IsProperHolomorphicMultiplicity.isCoveringMap_regular [FiniteDimensional ℂ E]
    {k : ℕ} {D : Set E} {G : Set F} {π : E → F}
    (hπ : IsProperHolomorphicMultiplicity k D G π) :
    IsCoveringMap (fun z : ↥(D ∩ π ⁻¹' (G \ criticalLocus D π)) ↦
      (⟨π z.1, z.2.2⟩ : ↥(G \ criticalLocus D π))) := by
  let e : ↥(D ∩ π ⁻¹' (G \ criticalLocus D π)) ≃ₜ
      ↥((fun z : D ↦ π z.1) ⁻¹' (G \ criticalLocus D π)) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z ↦ ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  exact hπ.isCoveringMapOn_subtype.isCoveringMap_restrictPreimage.comp_homeomorph e

end UnbranchedCovering

/-! ### 3. Lifting Simply Connected Holomorphic Retracts -/

section LiftingRetracts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every point $w \in M$ of a subset $M \subseteq G$ disjoint from $\pi(\mathcal{J}(\pi))$ is a
regular value whose fiber $D \cap \pi^{-1}\{w\}$ is finite of exact cardinality $k$. -/
theorem IsProperHolomorphicMultiplicity.ncard_fiber_eq_of_disjoint {k : ℕ} {D : Set E} {G : Set F}
    {π : E → F} (hπ : IsProperHolomorphicMultiplicity k D G π) {M : Set F} (hMG : M ⊆ G)
    (hdisj : Disjoint M (criticalLocus D π)) {w : F} (hw : w ∈ M) :
    (D ∩ π ⁻¹' {w}).ncard = k ∧ (D ∩ π ⁻¹' {w}).Finite := by
  have hwreg : w ∈ G \ criticalLocus D π := ⟨hMG hw, disjoint_left.mp hdisj hw⟩
  have hcard : (D ∩ π ⁻¹' {w}).ncard = k := hπ.2.2.2.2.2.2.2.2.2.2.2 w hwreg
  have hfin : (D ∩ π ⁻¹' {w}).Finite :=
    (hπ.2.2.2.2.2.2.2.2.1 {w} (singleton_subset_iff.mpr (hMG hw)) isCompact_singleton).finite <| by
      have hloc := isLocalHomeomorphOn_diff_criticalSet hπ.2.1 hπ.2.2.2.2.2.1
      have hsub : D ∩ π ⁻¹' {w} ⊆ D \ criticalSet D π := fun z hz ↦ by
        have hzw : π z = w := mem_singleton_iff.mp hz.2
        exact ⟨hz.1, notMem_criticalSet_of_notMem_criticalLocus (hzw ▸ hwreg.2)⟩
      exact (hloc.mono hsub).isDiscrete_of_image
        (subsingleton_singleton.anti (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)).isDiscrete
  exact ⟨hcard, hfin⟩

/-- **Single-branch holomorphic retract lifting**: let $\pi : D \to G$ be a proper holomorphic map
of multiplicity $k$, let $M = R(G) \subseteq G$ be a simply connected holomorphic retract with
retraction $R$ such that $M \cap \pi(\mathcal{J}(\pi)) = \emptyset$, and let $w \in M$ and
$z_0 \in D$ satisfy $\pi(z_0) = w$. Then there exists a map $i : F \to E$ holomorphic on $G$ such
that $i(w) = z_0$, $\pi(i(y)) = y$ for all $y \in M$, $N := i '' M \subseteq D \setminus
\mathcal{J}(\pi)$, $R_{\mathrm{lift}} := i \circ R \circ \pi$ is a holomorphic retraction on $D$
with image $N$, $\pi(N) = M$, and $\pi|_N : N \to M$ is biholomorphic with inverse $i|_M$. -/
theorem exists_holomorphicRetraction_lift_of_mem_fiber {k : ℕ} {D : Set E} {G M : Set F}
    {π : E → F} {R : F → F} (hπ : IsProperHolomorphicMultiplicity k D G π)
    (hR : IsHolomorphicRetraction G R) (hRM : R '' G = M)
    (hMsc : IsSimplyConnected M) (hdisj : Disjoint M (criticalLocus D π))
    {w : F} (hwM : w ∈ M) {z₀ : E} (hz₀D : z₀ ∈ D) (hπz₀ : π z₀ = w) :
    ∃ i : F → E,
      DifferentiableOn ℂ i G ∧
      MapsTo i M (D \ criticalSet D π) ∧
      i w = z₀ ∧
      (∀ y ∈ M, π (i y) = y) ∧
      IsHolomorphicRetraction D (i ∘ R ∘ π) ∧
      (i ∘ R ∘ π) '' D = i '' M ∧
      π '' (i '' M) = M ∧
      Complex.IsBiholomorphicOn π (i '' M) M ∧
      Complex.IsBiholomorphicOn i M (i '' M) := by
  have hG : IsOpen G := hπ.2.2.2.1
  have hD : IsOpen D := hπ.2.1
  have hMG : M ⊆ G := hRM ▸ hR.image_subset
  have hMretract : IsHolomorphicRetract G M := ⟨R, hR, hRM⟩
  have : SimplyConnectedSpace M := hMsc
  have : LocallyPathConnectedSpace M := hMretract.locallyPathConnectedSpace hG
  have hMreg : ∀ a : M, a.1 ∈ G \ criticalLocus D π := fun a ↦
    ⟨hMG a.2, disjoint_left.mp hdisj a.2⟩
  obtain ⟨F₀, ⟨hF₀w, hF₀proj⟩, -⟩ :=
    hπ.isCoveringMapOn_subtype.existsUnique_continuousMap_lifts
      ⟨Subtype.val, continuous_subtype_val⟩
      (a₀ := ⟨w, hwM⟩) (e₀ := ⟨z₀, hz₀D⟩) hπz₀ hMreg
  have hF₀_apply : ∀ a : M, π (F₀ a).1 = a.1 := fun a ↦ congr_fun hF₀proj a
  classical
  let i : F → E := fun y ↦
    if hy : y ∈ G then (F₀ ⟨R y, hRM ▸ mem_image_of_mem R hy⟩).1 else z₀
  have hi_of_mem_G : ∀ {y : F} (hy : y ∈ G),
      i y = (F₀ ⟨R y, hRM ▸ mem_image_of_mem R hy⟩).1 := fun hy ↦ dite_eq_left hy
  have hi_of_mem_M : ∀ {y : F} (hy : y ∈ M), i y = (F₀ ⟨y, hy⟩).1 := by
    intro y hy
    rw [hi_of_mem_G (hMG hy)]
    have hRy : (⟨R y, hRM ▸ mem_image_of_mem R (hMG hy)⟩ : M) = ⟨y, hy⟩ :=
      Subtype.ext (hR.apply_eq_self_of_mem_image (hRM.symm ▸ hy))
    rw [hRy]
  have hiw : i w = z₀ := by
    rw [hi_of_mem_M hwM, hF₀w]
  have hπi : ∀ y ∈ M, π (i y) = y := by
    intro y hy
    rw [hi_of_mem_M hy]
    exact hF₀_apply ⟨y, hy⟩
  have hi_maps : MapsTo i M (D \ criticalSet D π) := by
    intro y hy
    have hiD : i y ∈ D := by
      rw [hi_of_mem_M hy]
      exact (F₀ ⟨y, hy⟩).2
    refine ⟨hiD, notMem_criticalSet_of_notMem_criticalLocus ?_⟩
    rw [hπi y hy]
    exact disjoint_left.mp hdisj hy
  have hi_diff : DifferentiableOn ℂ i G := by
    intro y₀ hy₀G
    refine DifferentiableAt.differentiableWithinAt ?_
    let m₀ : M := ⟨R y₀, hRM ▸ mem_image_of_mem R hy₀G⟩
    let x₀ : E := (F₀ m₀).1
    have hx₀D : x₀ ∈ D := (F₀ m₀).2
    have hπx₀ : π x₀ = m₀.1 := hF₀_apply m₀
    have hx₀crit : x₀ ∉ criticalSet D π :=
      notMem_criticalSet_of_notMem_criticalLocus
        (hπx₀.symm ▸ disjoint_left.mp hdisj m₀.2)
    obtain ⟨e, hecoe, hx₀src, -⟩ :=
      exists_partialBiholomorphism_of_notMem_criticalSet hD hD Subset.rfl hπ.2.2.2.2.2.1
        hx₀D hx₀crit
    have hm₀tgt : m₀.1 ∈ e.target := by
      rw [← hπx₀, ← hecoe]
      exact e.map_source hx₀src
    have hF₀_cont : Continuous (fun a : M ↦ (F₀ a).1) :=
      continuous_subtype_val.comp F₀.continuous
    have hevM : {a : M | (F₀ a).1 ∈ e.source} ∈ 𝓝 m₀ :=
      hF₀_cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx₀src)
    rw [nhds_induced, mem_comap] at hevM
    obtain ⟨W, hW_nhds, hW_sub⟩ := hevM
    have hR_contAt : ContinuousAt R y₀ :=
      (hR.1.differentiableAt (hG.mem_nhds hy₀G)).continuousAt
    have hevG : ∀ᶠ y in 𝓝 y₀, y ∈ G ∧ R y ∈ W :=
      Filter.inter_mem (hG.mem_nhds hy₀G) (hR_contAt.preimage_mem_nhds hW_nhds)
    have hev_eq : i =ᶠ[𝓝 y₀] e.symm ∘ R := by
      filter_upwards [hevG] with y ⟨hyG, hRyW⟩
      let a : M := ⟨R y, hRM ▸ mem_image_of_mem R hyG⟩
      have ha_src : (F₀ a).1 ∈ e.source := hW_sub hRyW
      have he_apply : e (F₀ a).1 = R y := by rw [hecoe]; exact hF₀_apply a
      calc i y = (F₀ a).1 := hi_of_mem_G hyG
        _ = e.symm (e (F₀ a).1) := (e.left_inv ha_src).symm
        _ = (e.symm ∘ R) y := by simp only [Function.comp_apply, he_apply]
    exact ((e.differentiableAt_symm hm₀tgt).comp y₀
      (hR.1.differentiableAt (hG.mem_nhds hy₀G))).congr_of_eventuallyEq hev_eq
  let N : Set E := i '' M
  have hND : N ⊆ D := fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ (hi_maps hy).1
  have hπN : π '' N = M := by
    ext y
    constructor
    · rintro ⟨_, ⟨u, huM, rfl⟩, rfl⟩
      rwa [hπi u huM]
    · exact fun hyM ↦ ⟨i y, mem_image_of_mem i hyM, hπi y hyM⟩
  have hleft_πi : LeftInvOn π i M := fun y hy ↦ hπi y hy
  have hright_πi : RightInvOn π i N := by
    rintro _ ⟨y, hyM, rfl⟩
    exact congr_arg i (hπi y hyM)
  have hbihol_π : Complex.IsBiholomorphicOn π N M :=
    Complex.IsBiholomorphicOn.of_inv (hπ.2.2.2.2.2.1.mono hND) (hi_diff.mono hMG)
      (by rintro x hx; rw [← hπN]; exact mem_image_of_mem π hx) (mapsTo_image i M)
      hright_πi hleft_πi
  have hbihol_i : Complex.IsBiholomorphicOn i M N :=
    Complex.IsBiholomorphicOn.of_inv (hi_diff.mono hMG) (hπ.2.2.2.2.2.1.mono hND)
      (mapsTo_image i M) (by rintro x hx; rw [← hπN]; exact mem_image_of_mem π hx)
      hleft_πi hright_πi
  let R_lift : E → E := i ∘ R ∘ π
  have hR_lift_maps_N : MapsTo R_lift D N := fun z hzD ↦
    mem_image_of_mem i (hRM ▸ mem_image_of_mem R (hπ.2.2.2.2.2.2.2.1 hzD))
  have hR_lift_fix : ∀ x ∈ N, R_lift x = x := by
    rintro x ⟨y, hyM, rfl⟩
    change i (R (π (i y))) = i y
    rw [hπi y hyM, hR.apply_eq_self_of_mem_image (hRM.symm ▸ hyM)]
  have hR_lift_diff : DifferentiableOn ℂ R_lift D :=
    hi_diff.comp (hR.1.comp hπ.2.2.2.2.2.1 hπ.2.2.2.2.2.2.2.1)
      (hR.2.1.comp hπ.2.2.2.2.2.2.2.1)
  have hR_lift_retract : IsHolomorphicRetraction D R_lift :=
    ⟨hR_lift_diff, hR_lift_maps_N.mono_right hND,
      fun z hzD ↦ hR_lift_fix (R_lift z) (hR_lift_maps_N hzD)⟩
  have hR_lift_img : R_lift '' D = N :=
    Subset.antisymm hR_lift_maps_N.image_subset fun x hxN ↦ ⟨x, hND hxN, hR_lift_fix x hxN⟩
  exact ⟨i, hi_diff, hi_maps, hiw, hπi, hR_lift_retract, hR_lift_img, hπN, hbihol_π, hbihol_i⟩

/-- **Lifting of simply connected holomorphic retracts**: if $\pi : D \to G$ is a proper
holomorphic map of multiplicity $k$ and $M \subseteq G$ is a simply connected holomorphic retract
omitting the branch locus $\pi(\mathcal{J}(\pi))$, then for any $w \in M$ and any fiber point
$z_j \in D \cap \pi^{-1}\{w\}$, there exists a holomorphic retract $N_j \subseteq D$ containing
$z_j$ such that $\pi(N_j) = M$ and $\pi|_{N_j} : N_j \to M$ is biholomorphic. -/
theorem lifting_holomorphic_retracts {k : ℕ} {D : Set E} {G M : Set F} {π : E → F}
    (hπ : IsProperHolomorphicMultiplicity k D G π)
    (hM : IsHolomorphicRetract G M) (hMsc : IsSimplyConnected M)
    (hdisj : Disjoint M (criticalLocus D π))
    {w : F} (hwM : w ∈ M) {z : E} (hzD : z ∈ D) (hπz : π z = w) :
    ∃ N : Set E,
      z ∈ N ∧ N ⊆ D ∧ Disjoint N (criticalSet D π) ∧
      IsHolomorphicRetract D N ∧ π '' N = M ∧ Complex.IsBiholomorphicOn π N M := by
  obtain ⟨R, hR, hRM⟩ := hM
  obtain ⟨i, -, hi_maps, hiw, -, hR_lift, hR_img, hπN, hbihol, -⟩ :=
    exists_holomorphicRetraction_lift_of_mem_fiber hπ hR hRM hMsc hdisj hwM hzD hπz
  refine ⟨i '' M, ⟨w, hwM, hiw⟩, fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ (hi_maps hy).1,
    disjoint_left.mpr fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ (hi_maps hy).2,
    ⟨i ∘ R ∘ π, hR_lift, hR_img⟩, hπN, hbihol⟩

/-- **Full $k$-sheeted decomposition of lifted holomorphic retracts**: under the hypotheses of
`lifting_holomorphic_retracts` with retraction $R : G \to M$, the fiber $D \cap \pi^{-1}\{w\}$
admits a bijection $z : \mathrm{Fin}\,k \to E$, and there exist $k$ holomorphic sections
$i : \mathrm{Fin}\,k \to F \to E$ on $G$ and $k$ pairwise disjoint holomorphic retracts
$N_j = i_j(M) \subseteq D$ with retractions $R_j = i_j \circ R \circ \pi$ partitioning
$D \cap \pi^{-1}(M)$ such that $z_j \in N_j$, $\pi(N_j) = M$, and $\pi|_{N_j} : N_j \to M$ is
biholomorphic for every $j \in \mathrm{Fin}\,k$. -/
theorem exists_fin_lifted_holomorphic_retracts {k : ℕ} {D : Set E} {G M : Set F} {π : E → F}
    {R : F → F} (hπ : IsProperHolomorphicMultiplicity k D G π)
    (hR : IsHolomorphicRetraction G R) (hRM : R '' G = M)
    (hMsc : IsSimplyConnected M) (hdisj : Disjoint M (criticalLocus D π))
    {w : F} (hwM : w ∈ M) :
    ∃ (z : Fin k → E) (i : Fin k → F → E) (N : Fin k → Set E),
      BijOn z univ (D ∩ π ⁻¹' {w}) ∧
      Pairwise (Disjoint on N) ∧
      (⋃ j : Fin k, N j) = D ∩ π ⁻¹' M ∧
      ∀ j : Fin k,
        N j = i j '' M ∧
        DifferentiableOn ℂ (i j) G ∧
        (∀ y ∈ M, π (i j y) = y) ∧
        i j w = z j ∧
        z j ∈ N j ∧
        N j ⊆ D ∧
        Disjoint (N j) (criticalSet D π) ∧
        IsHolomorphicRetraction D (i j ∘ R ∘ π) ∧
        (i j ∘ R ∘ π) '' D = N j ∧
        IsHolomorphicRetract D (N j) ∧
        π '' (N j) = M ∧
        Complex.IsBiholomorphicOn π (N j) M := by
  have hMG : M ⊆ G := hRM ▸ hR.image_subset
  obtain ⟨hcard, hfin⟩ := hπ.ncard_fiber_eq_of_disjoint hMG hdisj hwM
  have : Fintype ↥(D ∩ π ⁻¹' {w}) := hfin.fintype
  have hcard' : Fintype.card ↥(D ∩ π ⁻¹' {w}) = k :=
    Nat.cast_injective (R := ℕ∞) (by rw [Set.coe_fintypeCard, ← hfin.cast_ncard_eq, hcard])
  let eqv : Fin k ≃ ↥(D ∩ π ⁻¹' {w}) := (Fintype.equivFinOfCardEq hcard').symm
  let z : Fin k → E := fun j ↦ (eqv j).1
  have hz_mem : ∀ j : Fin k, z j ∈ D ∧ π (z j) = w := fun j ↦ (eqv j).2
  have hz_bij : BijOn z univ (D ∩ π ⁻¹' {w}) :=
    ⟨fun j _ ↦ (eqv j).2, fun _ _ _ _ h ↦ eqv.injective (Subtype.ext h),
      fun x hx ↦ ⟨eqv.symm ⟨x, hx⟩, mem_univ _, by simp [z]⟩⟩
  choose i hi_diff hi_maps hiw hπi hR_lift hR_img hπN hbihol _ using fun j : Fin k ↦
    exists_holomorphicRetraction_lift_of_mem_fiber hπ hR hRM hMsc hdisj hwM
      (hz_mem j).1 (hz_mem j).2
  let N : Fin k → Set E := fun j ↦ i j '' M
  have hMretract : IsHolomorphicRetract G M := ⟨R, hR, hRM⟩
  have : SimplyConnectedSpace M := hMsc
  have : LocallyPathConnectedSpace M := hMretract.locallyPathConnectedSpace hπ.2.2.2.1
  have hMreg : ∀ a : M, a.1 ∈ G \ criticalLocus D π := fun a ↦
    ⟨hMG a.2, disjoint_left.mp hdisj a.2⟩
  let liftMap (j : Fin k) : C(M, D) :=
    ⟨fun a ↦ ⟨i j a.1, (hi_maps j a.2).1⟩,
      ((hi_diff j).continuousOn.comp_continuous continuous_subtype_val
        fun a ↦ hMG a.2).subtype_mk _⟩
  have hpair : Pairwise (Disjoint on N) := fun j₁ j₂ hjne ↦ disjoint_left.mpr fun x
      ⟨y₁, hy₁M, hxy₁⟩ ⟨y₂, hy₂M, hxy₂⟩ ↦ by
    have hy_eq : y₁ = y₂ := by
      rw [← hπi j₁ y₁ hy₁M, hxy₁, ← hxy₂, hπi j₂ y₂ hy₂M]
    subst hy_eq
    obtain ⟨_, _, huniq⟩ := hπ.isCoveringMapOn_subtype.existsUnique_continuousMap_lifts
      ⟨Subtype.val, continuous_subtype_val⟩
      (a₀ := ⟨y₁, hy₁M⟩) (e₀ := ⟨i j₁ y₁, (hi_maps j₁ hy₁M).1⟩) (hπi j₁ y₁ hy₁M) hMreg
    have hL₁ := huniq (liftMap j₁) ⟨rfl, funext fun a ↦ hπi j₁ a.1 a.2⟩
    have hL₂ := huniq (liftMap j₂)
      ⟨Subtype.ext (hxy₂.trans hxy₁.symm), funext fun a ↦ hπi j₂ a.1 a.2⟩
    have hzw : z j₁ = z j₂ := by
      rw [← hiw j₁, ← hiw j₂]
      exact congr_arg Subtype.val (DFunLike.congr_fun (hL₁.trans hL₂.symm) ⟨w, hwM⟩)
    exact hjne (eqv.injective (Subtype.ext hzw))
  have hiUnion : (⋃ j : Fin k, N j) = D ∩ π ⁻¹' M := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨j, y, hyM, hxy⟩ ↦ ⟨hxy ▸ (hi_maps j hyM).1, hxy ▸ (hπi j y hyM).symm ▸ hyM⟩, ?_⟩
    rintro ⟨hxD, hπxM⟩
    obtain ⟨Fₓ, ⟨hFₓ_base, hFₓ_proj⟩, -⟩ :=
      hπ.isCoveringMapOn_subtype.existsUnique_continuousMap_lifts
        ⟨Subtype.val, continuous_subtype_val⟩
        (a₀ := ⟨π x, hπxM⟩) (e₀ := ⟨x, hxD⟩) rfl hMreg
    obtain ⟨j, -, hj_eq⟩ := hz_bij.surjOn ⟨(Fₓ ⟨w, hwM⟩).2, congr_fun hFₓ_proj ⟨w, hwM⟩⟩
    obtain ⟨_, _, huniq_w⟩ := hπ.isCoveringMapOn_subtype.existsUnique_continuousMap_lifts
      ⟨Subtype.val, continuous_subtype_val⟩
      (a₀ := ⟨w, hwM⟩) (e₀ := ⟨z j, (hz_mem j).1⟩) (hz_mem j).2 hMreg
    have h1 := huniq_w Fₓ ⟨Subtype.ext hj_eq.symm, hFₓ_proj⟩
    have h2 := huniq_w (liftMap j) ⟨Subtype.ext (hiw j), funext fun a ↦ hπi j a.1 a.2⟩
    have hx_eq : i j (π x) = x := by
      have hval := congr_arg Subtype.val (DFunLike.congr_fun (h2.trans h1.symm) ⟨π x, hπxM⟩)
      exact hval.trans (congr_arg Subtype.val hFₓ_base)
    exact ⟨j, π x, hπxM, hx_eq⟩
  refine ⟨z, i, N, hz_bij, hpair, hiUnion, fun j ↦ ⟨rfl, hi_diff j, hπi j, hiw j,
    ⟨w, hwM, hiw j⟩, fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ (hi_maps j hy).1,
    disjoint_left.mpr fun x ⟨y, hy, hxy⟩ ↦ hxy ▸ (hi_maps j hy).2,
    hR_lift j, hR_img j, ⟨i j ∘ R ∘ π, hR_lift j, hR_img j⟩, hπN j, hbihol j⟩⟩

end LiftingRetracts

end Papers.arxiv_2406_18396
