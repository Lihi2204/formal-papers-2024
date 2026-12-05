module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.JiaExample
public import Papers.arxiv_2404_18614.SpaceClasses

import Mathlib.Topology.Category.TopCat.ULift

/-!
# Projectivity of Coherent Sober Spaces and Non-Projectivity Without Sobriety

This module formalizes Section 4 of Jean Goubault-Larrecq,
*A Few Projective Classes of (Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`),
characterizing the compact saturated subsets of directed projective limits of sober spaces as
projective limits of stagewise compact saturated subsets, establishing that coherent sober spaces
and compact coherent sober spaces form projective classes, and proving via Jia's counterexample
that neither coherent spaces nor compact coherent spaces form an $\omega$-projective class.

## Main declarations

* **Saturated subspaces and directed open decompositions**:
  - `Papers.arxiv_2404_18614.sober_of_stableUnderGeneralization`: every saturated subspace of a
    sober space is sober (`QuasiSober` and `T0Space`).
  - `Papers.arxiv_2404_18614.directedInverseLimit_open_decomposition`: stagewise largest open
    subsets `maxOpenBelow U i`, monotonicity and upward-directedness of their projection preimages,
    and directed union exhaustion of open subsets of a directed inverse limit.
* **Compact saturated subsets of sober projective limits**:
  - `Papers.arxiv_2404_18614.subspaceBond` and
    `Papers.arxiv_2404_18614.directedInverseLimitSubspaceHomeomorph`: stagewise-restricted
    bonding maps and canonical homeomorphism between `{x | ∀ i, x.1 i ∈ Q i}` and the concrete
    directed inverse limit of `(Q i)_{i ∈ I}`.
  - `Papers.arxiv_2404_18614.isCompactSaturated_directedInverseLimit_subspace`: every stagewise
    compact-saturated bonding-invariant family defines a compact saturated subset of the directed
    inverse limit of sober spaces.
  - `Papers.arxiv_2404_18614.nhdsKer_bond_image_nhdsKer_image_proj_eq`,
    `Papers.arxiv_2404_18614.nhdsKer_proj_image_subspace_eq`,
    `Papers.arxiv_2404_18614.eq_directedInverseLimit_subspace_of_isCompactSaturated`,
    `Papers.arxiv_2404_18614.isCompactSaturatedHomeomorphDirectedInverseLimit`, and
    `Papers.arxiv_2404_18614.exists_compactSaturated_system_eq_of_isCompactSaturated`:
    representation of every compact saturated subset $K$ of a sober projective limit via stagewise
    saturations $Q_i = \mathrm{nhdsKer}(\pi_i[K])$, with
    $\mathrm{nhdsKer}(p_{i \le j}[Q_j]) = Q_i$ and $\mathrm{nhdsKer}(\pi_i[Q_{\lim}]) = Q_i$.
* **Projectivity of coherent sober and compact coherent sober spaces**:
  - `Papers.arxiv_2404_18614.isCoherentSpace_directedInverseLimit_of_sober` and
    `Papers.arxiv_2404_18614.isCoherentSpace_of_isLimit_of_coherent_sober`: coherence of concrete
    and categorical directed projective limits of coherent sober spaces.
  - `Papers.arxiv_2404_18614.isProjectiveClass_coherentSoberClass`,
    `Papers.arxiv_2404_18614.compactCoherentSoberClass_eq_inf`, and
    `Papers.arxiv_2404_18614.isProjectiveClass_compactCoherentSoberClass`: coherent sober spaces
    and compact coherent sober spaces form projective classes in `TopCat.{u}`.
* **Failure of $\omega$-projectivity without sobriety**:
  - `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_coherentClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_coherentClass`,
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactCoherentClass`, and
    `Papers.arxiv_2404_18614.not_isProjectiveClass_compactCoherentClass`: refutations in arbitrary
    universes via universe-lifted Jia diagrams.

## Source correspondence

* `projlim.tex` (`arXiv:2404.18614v2`), Section 4:
  - `\label{rem:sat:sober}`: `Papers.arxiv_2404_18614.sober_of_stableUnderGeneralization`.
  - `\label{rem:prohorov:top}`: `Papers.arxiv_2404_18614.directedInverseLimit_open_decomposition`.
  - `\label{lemma:limproj:compact}`: `Papers.arxiv_2404_18614.subspaceBond`,
    `Papers.arxiv_2404_18614.directedInverseLimitSubspaceHomeomorph`,
    `Papers.arxiv_2404_18614.isCompactSaturated_directedInverseLimit_subspace`,
    `Papers.arxiv_2404_18614.nhdsKer_bond_image_nhdsKer_image_proj_eq`,
    `Papers.arxiv_2404_18614.nhdsKer_proj_image_subspace_eq`,
    `Papers.arxiv_2404_18614.eq_directedInverseLimit_subspace_of_isCompactSaturated`,
    `Papers.arxiv_2404_18614.isCompactSaturatedHomeomorphDirectedInverseLimit`,
    `Papers.arxiv_2404_18614.exists_compactSaturated_system_eq_of_isCompactSaturated`.
  - `\label{thm:projective:coh}`:
    `Papers.arxiv_2404_18614.isCoherentSpace_directedInverseLimit_of_sober`,
    `Papers.arxiv_2404_18614.isCoherentSpace_of_isLimit_of_coherent_sober`,
    `Papers.arxiv_2404_18614.isProjectiveClass_coherentSoberClass`,
    `Papers.arxiv_2404_18614.compactCoherentSoberClass_eq_inf`,
    `Papers.arxiv_2404_18614.isProjectiveClass_compactCoherentSoberClass`.
  - `\label{corl:coh:proj}`: `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_coherentClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_coherentClass`.
  - `\label{corl:coh:proj:compact}`:
    `Papers.arxiv_2404_18614.not_isOmegaProjectiveClass_compactCoherentClass`,
    `Papers.arxiv_2404_18614.not_isProjectiveClass_compactCoherentClass`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

universe u v w

/-! ### 1. Saturated Subspaces and Directed Open Decompositions -/

section Remarks

/-- Every saturated (`StableUnderGeneralization`) subset `S` of a sober (`QuasiSober` and
`T0Space`) space `X` is sober (`QuasiSober ↥S ∧ T0Space ↥S`) in the subspace topology. -/
theorem sober_of_stableUnderGeneralization {X : Type*} [TopologicalSpace X]
    [QuasiSober X] [T0Space X] {S : Set X} (hS : StableUnderGeneralization S) :
    QuasiSober S ∧ T0Space S :=
  ⟨quasiSober_of_stableUnderGeneralization hS, inferInstance⟩

/-- Directed open-union decomposition on a continuous directed inverse limit: for every open subset
`U` of `Topology.DirectedInverseLimit X p`, the stagewise open sets `U_i = maxOpenBelow U i` are
the largest open subsets of `X i` with `proj i ⁻¹' U_i ⊆ U`, satisfy
`proj i ⁻¹' U_i ⊆ proj j ⁻¹' U_j` for `i ≤ j`, form an upward-directed family of open subsets, and
exhaust `U`. -/
theorem directedInverseLimit_open_decomposition
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {U : Set (Topology.DirectedInverseLimit X p)} (hU : IsOpen U) :
    (∀ i : I, IsOpen (Topology.DirectedInverseLimit.maxOpenBelow U i)) ∧
      (∀ i : I, Topology.DirectedInverseLimit.proj i ⁻¹'
        Topology.DirectedInverseLimit.maxOpenBelow U i ⊆ U) ∧
      (∀ (i : I) (V : Set (X i)), IsOpen V →
        Topology.DirectedInverseLimit.proj i ⁻¹' V ⊆ U →
        V ⊆ Topology.DirectedInverseLimit.maxOpenBelow U i) ∧
      (∀ ⦃i j : I⦄, i ≤ j →
        Topology.DirectedInverseLimit.proj (P := X) (f := p) i ⁻¹'
          Topology.DirectedInverseLimit.maxOpenBelow U i ⊆
        Topology.DirectedInverseLimit.proj (P := X) (f := p) j ⁻¹'
          Topology.DirectedInverseLimit.maxOpenBelow U j) ∧
      Directed (· ⊆ ·) (fun i : I ↦
        Topology.DirectedInverseLimit.proj (P := X) (f := p) i ⁻¹'
          Topology.DirectedInverseLimit.maxOpenBelow U i) ∧
      U = ⋃ i : I, Topology.DirectedInverseLimit.proj i ⁻¹'
        Topology.DirectedInverseLimit.maxOpenBelow U i :=
  ⟨Topology.DirectedInverseLimit.isOpen_maxOpenBelow U,
    Topology.DirectedInverseLimit.preimage_maxOpenBelow_subset U,
    fun _ _ hV hVU ↦ Topology.DirectedInverseLimit.subset_maxOpenBelow_of_isOpen hV hVU,
    Topology.DirectedInverseLimit.preimage_maxOpenBelow_mono hp_cont U,
    Topology.DirectedInverseLimit.directed_preimage_maxOpenBelow hp_cont U,
    (Topology.DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq hp_cont hU).symm⟩

end Remarks

/-! ### 2. Compact Saturated Subsets of Sober Projective Limits -/

section CompactSaturatedProjectiveLimits

section SubspaceHomeomorph

variable {I : Type v} [Preorder I] {X : I → Type w}
  {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i} {Q : ∀ i : I, Set (X i)}

/-- Restriction of the bonding map `p h : X j → X i` (`i ≤ j`) to stagewise subsets `Q j → Q i`
satisfying `p h '' Q j ⊆ Q i`. -/
def subspaceBond (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    ⦃i j : I⦄ (h : i ≤ j) (y : Q j) : Q i :=
  ⟨p h y.1, hQ_maps h (mem_image_of_mem (p h) y.2)⟩

/-- Definitional unfolding of `subspaceBond`. -/
lemma subspaceBond_def (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    {i j : I} (h : i ≤ j) (y : Q j) :
    subspaceBond hQ_maps h y = ⟨p h y.1, hQ_maps h (mem_image_of_mem (p h) y.2)⟩ := rfl

@[simp, grind =]
lemma val_subspaceBond (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    {i j : I} (h : i ≤ j) (y : Q j) :
    (subspaceBond hQ_maps h y).1 = p h y.1 := rfl

/-- Identity law for `subspaceBond`. -/
lemma subspaceBond_id (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x) (i : I) (y : Q i) :
    subspaceBond hQ_maps le_rfl y = y :=
  Subtype.ext (hp_id i y.1)

/-- Composition law for `subspaceBond`. -/
lemma subspaceBond_comp (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : Q k) :
    subspaceBond hQ_maps (hij.trans hjk) y =
      subspaceBond hQ_maps hij (subspaceBond hQ_maps hjk y) :=
  Subtype.ext (hp_comp hij hjk y.1)

/-- Continuity of `subspaceBond`. -/
lemma continuous_subspaceBond [∀ i, TopologicalSpace (X i)]
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {i j : I} (h : i ≤ j) :
    Continuous (subspaceBond hQ_maps h) :=
  ((hp_cont h).comp continuous_subtype_val).subtype_mk _

/-- Canonical homeomorphism between the stagewise-restricted subset
`{x : Topology.DirectedInverseLimit X p | ∀ i, x.1 i ∈ Q i}` (equipped with the subspace topology)
and the concrete directed inverse limit of `(Q i)_{i ∈ I}` along `subspaceBond hQ_maps`. -/
def directedInverseLimitSubspaceHomeomorph [∀ i, TopologicalSpace (X i)]
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i) :
    ({x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i} :
        Set (Topology.DirectedInverseLimit X p)) ≃ₜ
      Topology.DirectedInverseLimit (fun i : I ↦ Q i) (subspaceBond hQ_maps) where
  toFun z := Topology.DirectedInverseLimit.lift
    (fun i (w : {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i}) ↦
      (⟨Topology.DirectedInverseLimit.proj i w.1, w.2 i⟩ : Q i))
    (fun ⦃_ _⦄ h w ↦ Subtype.ext (w.1.bond h)) z
  invFun y :=
    ⟨Topology.DirectedInverseLimit.lift
        (fun i (u : Topology.DirectedInverseLimit (fun i : I ↦ Q i) (subspaceBond hQ_maps)) ↦
          (Topology.DirectedInverseLimit.proj i u).1)
        (fun ⦃_ _⦄ h u ↦ congrArg Subtype.val (u.bond h)) y,
      fun i ↦ (Topology.DirectedInverseLimit.proj i y).2⟩
  left_inv _ := Subtype.ext (Topology.DirectedInverseLimit.ext fun _ ↦ rfl)
  right_inv _ := Topology.DirectedInverseLimit.ext fun _ ↦ Subtype.ext rfl
  continuous_toFun :=
    Topology.DirectedInverseLimit.continuous_lift _ _ fun i ↦
      ((Topology.DirectedInverseLimit.continuous_proj i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (Topology.DirectedInverseLimit.continuous_lift _ _ fun i ↦
      continuous_subtype_val.comp (Topology.DirectedInverseLimit.continuous_proj i)).subtype_mk _

/-- Definitional coordinate formula for `directedInverseLimitSubspaceHomeomorph`. -/
lemma directedInverseLimitSubspaceHomeomorph_def [∀ i, TopologicalSpace (X i)]
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (z : {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i}) (i : I) :
    ((directedInverseLimitSubspaceHomeomorph hQ_maps z).1 i).1 = z.1.1 i := rfl

@[simp, grind =]
lemma directedInverseLimitSubspaceHomeomorph_apply [∀ i, TopologicalSpace (X i)]
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (z : {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i}) (i : I) :
    ((directedInverseLimitSubspaceHomeomorph hQ_maps z).1 i).1 = z.1.1 i := rfl

@[simp, grind =]
lemma directedInverseLimitSubspaceHomeomorph_symm_apply [∀ i, TopologicalSpace (X i)]
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i)
    (y : Topology.DirectedInverseLimit (fun i : I ↦ Q i) (subspaceBond hQ_maps)) (i : I) :
    ((directedInverseLimitSubspaceHomeomorph hQ_maps).symm y).1.1 i = (y.1 i).1 := rfl

/-- For any compact subset $K$ of `Topology.DirectedInverseLimit X p`, every stagewise saturated
projection image $Q_i = \mathrm{nhdsKer}(\pi_i[K])$ is compact saturated in $X_i$. -/
theorem isCompactSaturated_nhdsKer_image_proj [∀ i, TopologicalSpace (X i)]
    {K : Set (Topology.DirectedInverseLimit X p)} (hK : IsCompact K) (i : I) :
    IsCompactSaturated (nhdsKer (Topology.DirectedInverseLimit.proj i '' K)) :=
  (hK.image (Topology.DirectedInverseLimit.continuous_proj i)).isCompactSaturated_nhdsKer

/-- Saturation compatibility $\mathrm{nhdsKer}(p_{i \le j}[Q_j]) = Q_i$ for the stagewise
saturations $Q_k = \mathrm{nhdsKer}(\pi_k[K])$ of any subset $K$ of
`Topology.DirectedInverseLimit X p` under continuous bonding maps. -/
theorem nhdsKer_bond_image_nhdsKer_image_proj_eq [∀ i, TopologicalSpace (X i)]
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    (K : Set (Topology.DirectedInverseLimit X p)) {i j : I} (h : i ≤ j) :
    nhdsKer (p h '' nhdsKer (Topology.DirectedInverseLimit.proj j '' K)) =
      nhdsKer (Topology.DirectedInverseLimit.proj i '' K) := by
  refine Subset.antisymm ?_ ?_
  · refine subset_nhdsKer_iff.mpr fun U hU hKU ↦ ?_
    rw [hU.nhdsKer_subset, image_subset_iff]
    refine nhdsKer_minimal ?_ (hU.preimage (hp_cont h))
    rintro _ ⟨z, hzK, rfl⟩
    change p h (z.1 j) ∈ U
    rw [z.bond h]
    exact hKU (mem_image_of_mem (Topology.DirectedInverseLimit.proj i) hzK)
  · refine nhdsKer_mono ?_
    rintro _ ⟨z, hzK, rfl⟩
    change z.1 i ∈ p h '' nhdsKer (Topology.DirectedInverseLimit.proj j '' K)
    rw [← z.bond h]
    exact mem_image_of_mem (p h)
      (subset_nhdsKer (mem_image_of_mem (Topology.DirectedInverseLimit.proj j) hzK))

/-- Stagewise bonding invariance $p_{i \le j}[Q_j] \subseteq Q_i$ for
$Q_k = \mathrm{nhdsKer}(\pi_k[K])$. -/
theorem bond_image_nhdsKer_image_proj_subset [∀ i, TopologicalSpace (X i)]
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    (K : Set (Topology.DirectedInverseLimit X p)) {i j : I} (h : i ≤ j) :
    p h '' nhdsKer (Topology.DirectedInverseLimit.proj j '' K) ⊆
      nhdsKer (Topology.DirectedInverseLimit.proj i '' K) :=
  subset_nhdsKer.trans (nhdsKer_bond_image_nhdsKer_image_proj_eq hp_cont K h).subset

end SubspaceHomeomorph

section SoberProjectiveLimits

variable {I : Type v} [Preorder I] [IsDirectedOrder I]
  {X : I → Type w} [∀ i, TopologicalSpace (X i)]
  [∀ i, QuasiSober (X i)] [∀ i, T0Space (X i)]
  {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}

/-- If $(X_i, p_{i \le j})$ is a continuous functorial projective system of sober spaces over a
nonempty directed preorder $I$ and $(Q_i)_{i \in I}$ is a family of compact saturated subsets
$Q_i \subseteq X_i$ satisfying $p_{i \le j}[Q_j] \subseteq Q_i$, then the restricted thread subset
$\{x \in \varprojlim_{i \in I} X_i \mid \forall i,\, x_i \in Q_i\}$ is compact saturated in
`Topology.DirectedInverseLimit X p`. -/
theorem isCompactSaturated_directedInverseLimit_subspace [Nonempty I]
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {Q : ∀ i : I, Set (X i)}
    (hQ : ∀ i : I, IsCompactSaturated (Q i))
    (hQ_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' Q j ⊆ Q i) :
    IsCompactSaturated {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i} := by
  have : ∀ i : I, CompactSpace (Q i) := fun i ↦
    isCompact_iff_compactSpace.mp (hQ i).isCompact
  have : ∀ i : I, QuasiSober (Q i) := fun i ↦
    quasiSober_of_stableUnderGeneralization (hQ i).stableUnderGeneralization
  have hcomp_lim : CompactSpace
      (Topology.DirectedInverseLimit (fun i : I ↦ Q i) (subspaceBond hQ_maps)) :=
    Topology.compactSpace_directedInverseLimit_of_sober
      (subspaceBond_id hQ_maps hp_id)
      (fun _ _ _ hij hjk y ↦ subspaceBond_comp hQ_maps hp_comp hij hjk y)
      (fun _ _ h ↦ continuous_subspaceBond hQ_maps hp_cont h)
  have hcomp_sub : CompactSpace
      ({x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i} :
        Set (Topology.DirectedInverseLimit X p)) :=
    (directedInverseLimitSubspaceHomeomorph hQ_maps).symm.compactSpace
  rw [isCompactSaturated_iff]
  refine ⟨isCompact_iff_compactSpace.mpr hcomp_sub, fun x y hyx hx i ↦ ?_⟩
  exact (hQ i).stableUnderGeneralization
    (hyx.map (Topology.DirectedInverseLimit.continuous_proj i)) (hx i)

/-- For any compact subset $K$ of `Topology.DirectedInverseLimit X p` in a continuous functorial
projective system of sober spaces, setting $Q_k = \mathrm{nhdsKer}(\pi_k[K])$ and
$Q_{\lim} = \{x \mid \forall k,\, x_k \in Q_k\}$ yields
$\mathrm{nhdsKer}(\pi_i[Q_{\lim}]) = Q_i$ for every $i \in I$, via Steenrod open-neighborhood
descent on $(Q_k)_{k \in I}$. -/
theorem nhdsKer_proj_image_subspace_eq
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {K : Set (Topology.DirectedInverseLimit X p)} (hK : IsCompact K) (i : I) :
    nhdsKer
      (Topology.DirectedInverseLimit.proj i ''
        {x : Topology.DirectedInverseLimit X p |
          ∀ k : I, x.1 k ∈ nhdsKer (Topology.DirectedInverseLimit.proj k '' K)}) =
      nhdsKer (Topology.DirectedInverseLimit.proj i '' K) := by
  let Q : ∀ k : I, Set (X k) := fun k ↦ nhdsKer (Topology.DirectedInverseLimit.proj k '' K)
  have hQ_cs : ∀ k : I, IsCompactSaturated (Q k) := isCompactSaturated_nhdsKer_image_proj hK
  have hQ_maps : ∀ ⦃i₁ i₂ : I⦄ (h : i₁ ≤ i₂), p h '' Q i₂ ⊆ Q i₁ :=
    fun _ _ h ↦ bond_image_nhdsKer_image_proj_subset hp_cont K h
  let Q_lim : Set (Topology.DirectedInverseLimit X p) := {x | ∀ k : I, x.1 k ∈ Q k}
  refine Subset.antisymm ?_ ?_
  · refine nhdsKer_minimal_of_stableUnderGeneralization ?_ (stableUnderGeneralization_nhdsKer _)
    rintro _ ⟨x, hx, rfl⟩
    exact hx i
  · refine subset_nhdsKer_iff.mpr fun U hU hQU ↦ ?_
    have : ∀ k : I, CompactSpace (Q k) := fun k ↦
      isCompact_iff_compactSpace.mp (hQ_cs k).isCompact
    have : ∀ k : I, QuasiSober (Q k) := fun k ↦
      quasiSober_of_stableUnderGeneralization (hQ_cs k).stableUnderGeneralization
    let V : Set (Q i) := Subtype.val ⁻¹' U
    have hV_open : IsOpen V := hU.preimage continuous_subtype_val
    have hV_proj :
        nhdsKer
          (Topology.DirectedInverseLimit.proj
            (P := fun k : I ↦ Q k) (f := subspaceBond hQ_maps) i '' univ) ⊆ V := by
      rw [hV_open.nhdsKer_subset]
      rintro _ ⟨y, _, rfl⟩
      let x : Topology.DirectedInverseLimit X p :=
        ((directedInverseLimitSubspaceHomeomorph hQ_maps).symm y).1
      have hxQ : x ∈ Q_lim :=
        ((directedInverseLimitSubspaceHomeomorph hQ_maps).symm y).2
      change x.1 i ∈ U
      exact hQU (mem_image_of_mem (Topology.DirectedInverseLimit.proj i) hxQ)
    obtain ⟨j, hij, hjV⟩ := steenrod_open_neighborhood_descent
      (subspaceBond_id hQ_maps hp_id)
      (fun _ _ _ h₁₂ h₂₃ y ↦ subspaceBond_comp hQ_maps hp_comp h₁₂ h₂₃ y)
      (fun _ _ h ↦ continuous_subspaceBond hQ_maps hp_cont h)
      i hV_open hV_proj
    have hp_sub : p hij '' Q j ⊆ U := by
      rintro _ ⟨z, hzQ, rfl⟩
      exact hjV (subset_nhdsKer (mem_image_of_mem _ (mem_univ (⟨z, hzQ⟩ : Q j))))
    rw [← nhdsKer_bond_image_nhdsKer_image_proj_eq hp_cont K hij]
    exact hU.nhdsKer_subset.mpr hp_sub

/-- Every compact saturated subset $K$ of `Topology.DirectedInverseLimit X p` in a continuous
functorial projective system of sober spaces coincides with the stagewise-restricted limit
$\{x \mid \forall i,\, x_i \in \mathrm{nhdsKer}(\pi_i[K])\}$. -/
theorem eq_directedInverseLimit_subspace_of_isCompactSaturated [Nonempty I]
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {K : Set (Topology.DirectedInverseLimit X p)} (hK : IsCompactSaturated K) :
    K = {x : Topology.DirectedInverseLimit X p |
      ∀ i : I, x.1 i ∈ nhdsKer (Topology.DirectedInverseLimit.proj i '' K)} := by
  let Q : ∀ i : I, Set (X i) := fun i ↦ nhdsKer (Topology.DirectedInverseLimit.proj i '' K)
  let Q_lim : Set (Topology.DirectedInverseLimit X p) := {x | ∀ i : I, x.1 i ∈ Q i}
  refine Subset.antisymm (fun x hxK i ↦ subset_nhdsKer (mem_image_of_mem _ hxK)) ?_
  conv_rhs => rw [← hK.stableUnderGeneralization.nhdsKer_eq]
  refine subset_nhdsKer_iff.mpr fun U hU hKU ↦ ?_
  have hcov : K ⊆ ⋃ i : I,
      Topology.DirectedInverseLimit.proj i ⁻¹'
        Topology.DirectedInverseLimit.maxOpenBelow U i := by
    rwa [Topology.DirectedInverseLimit.iUnion_preimage_maxOpenBelow_eq hp_cont hU]
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover
    (fun i : I ↦ Topology.DirectedInverseLimit.proj i ⁻¹'
      Topology.DirectedInverseLimit.maxOpenBelow U i)
    (fun i ↦ (Topology.DirectedInverseLimit.isOpen_maxOpenBelow U i).preimage
      (Topology.DirectedInverseLimit.continuous_proj i))
    hcov
  obtain ⟨i₀, hi₀⟩ := s.exists_le
  have hK_i₀ : K ⊆ Topology.DirectedInverseLimit.proj i₀ ⁻¹'
      Topology.DirectedInverseLimit.maxOpenBelow U i₀ := by
    intro z hzK
    obtain ⟨m, hms, hzm⟩ := mem_iUnion₂.mp (hs hzK)
    exact Topology.DirectedInverseLimit.preimage_maxOpenBelow_mono hp_cont U (hi₀ m hms) hzm
  have hQi₀ : Q i₀ ⊆ Topology.DirectedInverseLimit.maxOpenBelow U i₀ :=
    nhdsKer_minimal (image_subset_iff.mpr hK_i₀)
      (Topology.DirectedInverseLimit.isOpen_maxOpenBelow U i₀)
  intro y hyQ
  have hy_in : Topology.DirectedInverseLimit.proj i₀ y ∈
      Topology.DirectedInverseLimit.maxOpenBelow U i₀ := by
    have hmem : Topology.DirectedInverseLimit.proj i₀ y ∈
        nhdsKer (Topology.DirectedInverseLimit.proj i₀ '' Q_lim) :=
      subset_nhdsKer (mem_image_of_mem (Topology.DirectedInverseLimit.proj i₀) hyQ)
    rw [nhdsKer_proj_image_subspace_eq hp_id hp_comp hp_cont hK.isCompact i₀] at hmem
    exact hQi₀ hmem
  exact Topology.DirectedInverseLimit.preimage_maxOpenBelow_subset U i₀ hy_in

/-- Canonical homeomorphism between any compact saturated subset $K$ of
`Topology.DirectedInverseLimit X p` (in a continuous functorial projective system of sober spaces)
and the concrete directed inverse limit of its stagewise saturations
$Q_i = \mathrm{nhdsKer}(\pi_i[K])$. -/
def isCompactSaturatedHomeomorphDirectedInverseLimit [Nonempty I]
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {K : Set (Topology.DirectedInverseLimit X p)} (hK : IsCompactSaturated K) :
    K ≃ₜ Topology.DirectedInverseLimit
      (fun i : I ↦ nhdsKer (Topology.DirectedInverseLimit.proj i '' K))
      (subspaceBond fun _ _ h ↦ bond_image_nhdsKer_image_proj_subset hp_cont K h) :=
  (Homeomorph.setCongr
    (eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hK)).trans
    (directedInverseLimitSubspaceHomeomorph _)

/-- Combined representation theorem for compact saturated subsets of sober projective limits: for
every compact saturated subset $K$ of `Topology.DirectedInverseLimit X p`, the stagewise family
$Q_i = \mathrm{nhdsKer}(\pi_i[K])$ consists of compact saturated subsets satisfying
$\mathrm{nhdsKer}(p_{i \le j}[Q_j]) = Q_i$, $\mathrm{nhdsKer}(\pi_i[Q_{\lim}]) = Q_i$, and
$K = \{x \mid \forall i,\, x_i \in Q_i\}$. -/
theorem exists_compactSaturated_system_eq_of_isCompactSaturated [Nonempty I]
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h))
    {K : Set (Topology.DirectedInverseLimit X p)} (hK : IsCompactSaturated K) :
    let Q : ∀ i : I, Set (X i) := fun i ↦ nhdsKer (Topology.DirectedInverseLimit.proj i '' K)
    (∀ i : I, IsCompactSaturated (Q i)) ∧
      (∀ ⦃i j : I⦄ (h : i ≤ j), nhdsKer (p h '' Q j) = Q i) ∧
      (∀ i : I, nhdsKer (Topology.DirectedInverseLimit.proj i ''
        {x : Topology.DirectedInverseLimit X p | ∀ k : I, x.1 k ∈ Q k}) = Q i) ∧
      K = {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q i} :=
  ⟨isCompactSaturated_nhdsKer_image_proj hK.isCompact,
    fun _ _ h ↦ nhdsKer_bond_image_nhdsKer_image_proj_eq hp_cont K h,
    nhdsKer_proj_image_subspace_eq hp_id hp_comp hp_cont hK.isCompact,
    eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hK⟩

end SoberProjectiveLimits

end CompactSaturatedProjectiveLimits

/-! ### 3. Projectivity of Coherent Sober Spaces -/

section CoherentProjectiveClass

/-- Every continuous functorial directed inverse limit of coherent sober spaces over a nonempty
directed preorder is coherent (and sober). -/
theorem isCoherentSpace_directedInverseLimit_of_sober
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {X : I → Type w} [∀ i, TopologicalSpace (X i)]
    [∀ i, QuasiSober (X i)] [∀ i, T0Space (X i)] [∀ i, IsCoherentSpace (X i)]
    {p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i}
    (hp_id : ∀ (i : I) (x : X i), p le_rfl x = x)
    (hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x))
    (hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h)) :
    IsCoherentSpace (Topology.DirectedInverseLimit X p) where
  isCompactSaturated_inter K₁ K₂ hK₁ hK₂ := by
    let Q₁ : ∀ i : I, Set (X i) := fun i ↦ nhdsKer (Topology.DirectedInverseLimit.proj i '' K₁)
    let Q₂ : ∀ i : I, Set (X i) := fun i ↦ nhdsKer (Topology.DirectedInverseLimit.proj i '' K₂)
    have hQ₁₂_cs : ∀ i : I, IsCompactSaturated (Q₁ i ∩ Q₂ i) := fun i ↦
      (isCompactSaturated_nhdsKer_image_proj hK₁.isCompact i).inter
        (isCompactSaturated_nhdsKer_image_proj hK₂.isCompact i)
    have hQ₁₂_maps : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' (Q₁ j ∩ Q₂ j) ⊆ Q₁ i ∩ Q₂ i := by
      rintro i j h _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨bond_image_nhdsKer_image_proj_subset hp_cont K₁ h (mem_image_of_mem (p h) hz₁),
        bond_image_nhdsKer_image_proj_subset hp_cont K₂ h (mem_image_of_mem (p h) hz₂)⟩
    have hinter_eq :
        K₁ ∩ K₂ = {x : Topology.DirectedInverseLimit X p | ∀ i : I, x.1 i ∈ Q₁ i ∩ Q₂ i} := by
      conv_lhs =>
        rw [eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hK₁,
          eq_directedInverseLimit_subspace_of_isCompactSaturated hp_id hp_comp hp_cont hK₂]
      ext x
      exact forall_and.symm
    rw [hinter_eq]
    exact isCompactSaturated_directedInverseLimit_subspace
      hp_id hp_comp hp_cont hQ₁₂_cs hQ₁₂_maps

/-- Categorical limit-cone version of coherence preservation: the vertex `c.pt` of any limit cone
`c` over a directed projective diagram `F : Iᵒᵖ ⥤ TopCat.{u}` of coherent sober spaces is
coherent. -/
theorem isCoherentSpace_of_isLimit_of_coherent_sober
    {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {F : Iᵒᵖ ⥤ TopCat.{u}}
    [∀ i : Iᵒᵖ, QuasiSober (F.obj i)]
    [∀ i : Iᵒᵖ, T0Space (F.obj i)]
    [∀ i : Iᵒᵖ, TopologicalSpace.IsCoherentSpace (F.obj i)]
    {c : Cone F} (hc : IsLimit c) :
    TopologicalSpace.IsCoherentSpace c.pt := by
  let X : I → Type u := fun i ↦ F.obj (op i)
  let p : ∀ ⦃i j : I⦄, i ≤ j → X j → X i := fun ⦃_ _⦄ h ↦ F.map (homOfLE h).op
  have hp_id : ∀ (i : I) (x : X i), p le_rfl x = x := fun i x ↦ by
    change F.map (𝟙 (op i)) x = x; rw [F.map_id]; rfl
  have hp_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : X k),
      p (hij.trans hjk) x = p hij (p hjk x) := fun _ _ _ hij hjk x ↦ by
    change F.map ((homOfLE hjk).op ≫ (homOfLE hij).op) x =
      F.map (homOfLE hij).op (F.map (homOfLE hjk).op x)
    rw [F.map_comp]; rfl
  have hp_cont : ∀ ⦃i j : I⦄ (h : i ≤ j), Continuous (p h) := fun _ _ h ↦
    (F.map (homOfLE h).op).hom.continuous
  have : TopologicalSpace.IsCoherentSpace (Topology.DirectedInverseLimit X p) :=
    isCoherentSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont
  exact IsCoherentSpace.homeomorph (TopCat.homeomorphDirectedInverseLimitOfIsLimit hc).symm

/-- Coherent sober spaces form a projective class in `TopCat.{u}`. -/
theorem isProjectiveClass_coherentSoberClass : IsProjectiveClass coherentSoberClass.{u} := by
  refine (isProjectiveClass_iff_directedInverseLimit coherentSoberClass.{u}).mpr ?_
  intro I _ _ _ X _ p hp_id hp_comp hp_cont hX
  have : ∀ i : I, IsCoherentSpace (X i) := fun i ↦ ((coherentSoberClass_apply _).mp (hX i)).1
  have : ∀ i : I, QuasiSober (X i) := fun i ↦ ((coherentSoberClass_apply _).mp (hX i)).2.1
  have : ∀ i : I, T0Space (X i) := fun i ↦ ((coherentSoberClass_apply _).mp (hX i)).2.2
  exact (coherentSoberClass_apply _).mpr
    ⟨isCoherentSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont,
      Topology.quasiSober_directedInverseLimit hp_cont, inferInstance⟩

/-- Decomposition `compactCoherentSoberClass = compactSoberClass ⊓ coherentSoberClass`. -/
theorem compactCoherentSoberClass_eq_inf :
    compactCoherentSoberClass.{u} = compactSoberClass.{u} ⊓ coherentSoberClass.{u} := by
  ext X
  change compactCoherentSoberClass X ↔ compactSoberClass X ∧ coherentSoberClass X
  rw [compactCoherentSoberClass_apply, compactSoberClass_apply, coherentSoberClass_apply]
  tauto

/-- Compact coherent sober spaces form a projective class in `TopCat.{u}`. -/
theorem isProjectiveClass_compactCoherentSoberClass :
    IsProjectiveClass compactCoherentSoberClass.{u} := by
  refine (isProjectiveClass_iff_directedInverseLimit compactCoherentSoberClass.{u}).mpr ?_
  intro I _ _ _ X _ p hp_id hp_comp hp_cont hX
  have : ∀ i : I, CompactSpace (X i) :=
    fun i ↦ ((compactCoherentSoberClass_apply _).mp (hX i)).1
  have : ∀ i : I, IsCoherentSpace (X i) :=
    fun i ↦ ((compactCoherentSoberClass_apply _).mp (hX i)).2.1
  have : ∀ i : I, QuasiSober (X i) :=
    fun i ↦ ((compactCoherentSoberClass_apply _).mp (hX i)).2.2.1
  have : ∀ i : I, T0Space (X i) :=
    fun i ↦ ((compactCoherentSoberClass_apply _).mp (hX i)).2.2.2
  exact (compactCoherentSoberClass_apply _).mpr
    ⟨Topology.compactSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont,
      isCoherentSpace_directedInverseLimit_of_sober hp_id hp_comp hp_cont,
      Topology.quasiSober_directedInverseLimit hp_cont, inferInstance⟩

end CoherentProjectiveClass

/-! ### 4. Failure of $\omega$-Projectivity Without Sobriety -/

section NonProjectivity

/-- The class of coherent spaces in `TopCat.{u}` is not $\omega$-projective, witnessed by the
universe-lifted sequential Jia diagram `jiaMaxDiagram ⋙ TopCat.uliftFunctor.{u, 0}`. -/
theorem not_isOmegaProjectiveClass_coherentClass :
    ¬ IsOmegaProjectiveClass coherentClass.{u} := by
  refine not_isOmegaProjectiveClass_of_small_index (I := ℕ)
    (HasCountableCofinal.of_countable ℕ)
    (hc := isLimitOfPreserves TopCat.uliftFunctor.{u, 0} isLimitJiaMaxCone)
    (fun n ↦ ?_) ?_
  · rw [coherentClass_apply]
    have : IsCoherentSpace (jiaMaxDiagram.obj (op n)) :=
      inferInstanceAs (IsCoherentSpace (JiaMaxStage n))
    exact IsCoherentSpace.homeomorph (jiaMaxDiagram.obj (op n)).uliftFunctorObjHomeo
  · rw [coherentClass_apply]
    intro hcoh
    have h_down : IsCoherentSpace jiaMaxCone.pt :=
      (isCoherentSpace_congr jiaMaxCone.pt.uliftFunctorObjHomeo).mpr hcoh
    exact not_isCoherentSpace_jiaMaxSpace h_down

/-- The class of coherent spaces in `TopCat.{u}` is not projective. -/
theorem not_isProjectiveClass_coherentClass : ¬ IsProjectiveClass coherentClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_coherentClass h.isOmegaProjectiveClass

/-- The class of compact coherent spaces in `TopCat.{u}` is not $\omega$-projective, witnessed by
the lifted sequential Jia diagram
`(jiaMaxDiagram ⋙ TopCat.liftFunctor) ⋙ TopCat.uliftFunctor.{u, 0}`. -/
theorem not_isOmegaProjectiveClass_compactCoherentClass :
    ¬ IsOmegaProjectiveClass compactCoherentClass.{u} := by
  refine not_isOmegaProjectiveClass_of_small_index (I := ℕ)
    (HasCountableCofinal.of_countable ℕ)
    (hc := isLimitOfPreserves TopCat.uliftFunctor.{u, 0} isLimitLiftJiaMaxCone)
    (fun n ↦ ?_) ?_
  · rw [compactCoherentClass_apply]
    let Xn : TopCat.{0} := (jiaMaxDiagram ⋙ TopCat.liftFunctor).obj (op n)
    have hcomp : CompactSpace Xn := inferInstanceAs (CompactSpace (TopLift (JiaMaxStage n)))
    have hcoh : IsCoherentSpace Xn := inferInstanceAs (IsCoherentSpace (TopLift (JiaMaxStage n)))
    exact ⟨Xn.uliftFunctorObjHomeo.compactSpace,
      IsCoherentSpace.homeomorph Xn.uliftFunctorObjHomeo⟩
  · rw [compactCoherentClass_apply]
    rintro ⟨_, hcoh⟩
    let Xlim : TopCat.{0} := (TopCat.liftFunctor.mapCone jiaMaxCone).pt
    have h_down : IsCoherentSpace Xlim :=
      (isCoherentSpace_congr Xlim.uliftFunctorObjHomeo).mpr hcoh
    exact not_isCoherentSpace_topLift_jiaMaxSpace h_down

/-- The class of compact coherent spaces in `TopCat.{u}` is not projective. -/
theorem not_isProjectiveClass_compactCoherentClass :
    ¬ IsProjectiveClass compactCoherentClass.{u} :=
  fun h ↦ not_isOmegaProjectiveClass_compactCoherentClass h.isOmegaProjectiveClass

end NonProjectivity

end Papers.arxiv_2404_18614
