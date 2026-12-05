module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Samanta, S. Jana, S. Kar, "Quotient of
   Topological Ternary Semigroup", arXiv:2408.09747, https://arxiv.org/abs/2408.09747v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09747.Algebra
public import Papers.arxiv_2408_09747.TopologyPrereqs

/-!
# Quotient Topological Ternary Semigroups

This module formalizes Definition 2.16 and the quotient topological ternary semigroup theorems of
Section 3 (lines 206–296) of S. Samanta, S. Jana, and S. Kar, *Quotient of Topological Ternary
Semigroup* (`arXiv:2408.09747`), under standard Lean axioms. The weak-topology and Rees-quotient
results in Section 3 (lines 297–331) live in `Papers/arxiv_2408_09747/ReesQuotient.lean`.

## Main declarations

* `TopologicalTernarySemigroup`, `TopologicalTernarySemigroup.continuous_tmul₃`: topological
  ternary semigroups (Definition 2.16).
* `continuous_quotient_tmul_of_isQuotientMap`,
  `quotient_t2Space_of_isClosedRel_of_isQuotientMap_prod3`: general quotient criteria when
  $\pi_\rho \times \pi_\rho \times \pi_\rho$ is a quotient map.
* `compactQuotientTopologicalTernarySemigroup`,
  `compactReesQuotientTopologicalTernarySemigroup`: compact quotient theorems.
* `kwSpaceQuotientTopologicalTernarySemigroup`,
  `locallyCompactSigmaCompactQuotientTopologicalTernarySemigroup`,
  `locallyCompactSigmaCompactReesQuotientTopologicalTernarySemigroup`: Hausdorff $k_w$-space and
  locally compact $\sigma$-compact quotient corollaries.
* `isQuotientMap_prod3_of_locallyCompact_sigmaCompact`,
  `locallyCompactSigmaCompactQuotientTopologicalTernarySemigroupDirect`: direct compact-tower
  proof that $\pi_\rho \times \pi_\rho \times \pi_\rho$ is a quotient map on locally compact
  $\sigma$-compact spaces.

## Source correspondence

* `main.tex` Definition 2.16, Theorems `\ref{A: theo}`,
  `\ref{T: th3}`, `\ref{ch6:t:locally comp}`, `\ref{ch6:t:locally comp1}`, and their Rees
  corollaries.

## Formalization Notes

See `README.md#formalization-notes` for `main.tex` line 286 and lines 305–324.
-/

@[expose] public section

namespace Papers.arxiv_2408_09747

open Filter Set Topology

/-! ### 1. Topological ternary semigroups (Definition 2.16) -/

/-- A topological ternary semigroup is a nonempty ternary semigroup equipped with a Hausdorff
topology making the ternary multiplication $S \times S \times S \to S$ continuous. -/
class TopologicalTernarySemigroup (S : Type*) [TopologicalSpace S]
    extends TernarySemigroup S where
  /-- Nonemptiness of the underlying carrier `S`. -/
  nonempty : Nonempty S
  /-- Hausdorff separation on `S`. -/
  t2Space : T2Space S
  /-- Continuity of uncurried ternary multiplication `S × S × S → S`. -/
  continuous_tmul : Continuous (tmulUncurry S)

/-- Every topological ternary semigroup is nonempty. -/
instance (priority := 100) TopologicalTernarySemigroup.instNonempty
    {S : Type*} [TopologicalSpace S] [h : TopologicalTernarySemigroup S] : Nonempty S :=
  h.nonempty

/-- Every topological ternary semigroup is Hausdorff. -/
instance (priority := 100) TopologicalTernarySemigroup.instT2Space
    {S : Type*} [TopologicalSpace S] [h : TopologicalTernarySemigroup S] : T2Space S :=
  h.t2Space

/-- Continuity of ternary multiplication in the triple-product form `(a, b, c) ↦ abc`. -/
theorem TopologicalTernarySemigroup.continuous_tmul₃ {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] :
    Continuous (fun p : S × S × S ↦ tmul p.1 p.2.1 p.2.2) :=
  TopologicalTernarySemigroup.continuous_tmul

/-! ### 2. General quotient criterion -/

section GeneralQuotient

/-- If `π_ρ × π_ρ × π_ρ` is a topological quotient map, then the induced ternary multiplication
on `Quotient ρ` is continuous. -/
theorem continuous_quotient_tmul_of_isQuotientMap {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] {ρ : Setoid S} (hρ : IsTernaryCongruence ρ)
    (hq : Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)))) :
    @Continuous _ _ _ inferInstance
      (@tmulUncurry (Quotient ρ) (quotientTernarySemigroup ρ hρ)) := by
  let _ := quotientTernarySemigroup ρ hρ
  rw [hq.continuous_iff, ← quotient_tmul_comm ρ hρ]
  exact continuous_quotient_mk'.comp TopologicalTernarySemigroup.continuous_tmul

private lemma isQuotientMap_prodMap_left_of_locallyCompact {X₀ X Y : Type*}
    [TopologicalSpace X₀] [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    {f : X₀ → X} (hf : Topology.IsQuotientMap f) :
    Topology.IsQuotientMap (Prod.map f (id : Y → Y)) := by
  refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩,
    hf.surjective.prodMap Function.surjective_id⟩
  · let g : X × Y → Prop := fun q ↦ q ∈ U
    have hg_comp : Continuous (fun p : X₀ × Y ↦ g (f p.1, p.2)) :=
      continuous_Prop.mpr hU
    exact continuous_Prop.mp (hf.continuous_lift_prod_left hg_comp)
  · exact hU.preimage (hf.continuous.prodMap continuous_id)

private lemma isQuotientMap_prodMap_right_of_locallyCompact {X₀ X Y : Type*}
    [TopologicalSpace X₀] [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace Y]
    {f : X₀ → X} (hf : Topology.IsQuotientMap f) :
    Topology.IsQuotientMap (Prod.map (id : Y → Y) f) := by
  refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun U ↦ ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩,
    Function.surjective_id.prodMap hf.surjective⟩
  · let g : Y × X → Prop := fun q ↦ q ∈ U
    have hg_comp : Continuous (fun p : Y × X₀ ↦ g (p.1, f p.2)) :=
      continuous_Prop.mpr hU
    exact continuous_Prop.mp (hf.continuous_lift_prod_right hg_comp)
  · exact hU.preimage (continuous_id.prodMap hf.continuous)

/-- Dugundji's Hausdorff quotient criterion: if `S` and `Quotient ρ` are locally compact and `ρ`
is a closed equivalence relation, then `Quotient ρ` is Hausdorff. -/
theorem quotient_t2Space_of_isClosedRel_of_locallyCompactSpace {S : Type*} [TopologicalSpace S]
    [LocallyCompactSpace S] {ρ : Setoid S} (hρ_closed : IsClosedRel ρ)
    [LocallyCompactSpace (Quotient ρ)] :
    T2Space (Quotient ρ) := by
  have hq1 : Topology.IsQuotientMap (Prod.map (Quotient.mk ρ) (id : S → S)) :=
    isQuotientMap_prodMap_left_of_locallyCompact isQuotientMap_quotient_mk'
  have hq2 : Topology.IsQuotientMap
      (Prod.map (id : Quotient ρ → Quotient ρ) (Quotient.mk ρ)) :=
    isQuotientMap_prodMap_right_of_locallyCompact isQuotientMap_quotient_mk'
  have hq : Topology.IsQuotientMap (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)) := by
    have hcomp : Prod.map (Quotient.mk ρ) (Quotient.mk ρ) =
        Prod.map (id : Quotient ρ → Quotient ρ) (Quotient.mk ρ) ∘
          Prod.map (Quotient.mk ρ) (id : S → S) := by
      ext ⟨x, y⟩ <;> rfl
    rw [hcomp]
    exact hq2.comp hq1
  rw [t2_iff_isClosed_diagonal, ← hq.isClosed_preimage, preimage_diagonal_quotientMk]
  exact hρ_closed

/-- If `S` is a topological ternary semigroup, `ρ` is a closed congruence such that
`π_ρ × π_ρ × π_ρ` is a quotient map, and both `S` and `S / ρ` are locally compact, then `S / ρ`
is a topological ternary semigroup under the induced ternary multiplication. -/
@[instance_reducible]
def quotientTopologicalTernarySemigroupOfIsQuotientMap {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] [LocallyCompactSpace S] {ρ : Setoid S}
    (hρ : IsTernaryCongruence ρ) (hρ_closed : IsClosedRel ρ)
    [LocallyCompactSpace (Quotient ρ)]
    (hq : Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)))) :
    TopologicalTernarySemigroup (Quotient ρ) where
  toTernarySemigroup := quotientTernarySemigroup ρ hρ
  nonempty := ⟨Quotient.mk ρ (Classical.arbitrary S)⟩
  t2Space := quotient_t2Space_of_isClosedRel_of_locallyCompactSpace hρ_closed
  continuous_tmul := continuous_quotient_tmul_of_isQuotientMap hρ hq

/-- If `S` is nonempty, `ρ` is a closed equivalence relation, and `π_ρ × π_ρ × π_ρ` is a quotient
map, then `Quotient ρ` is already Hausdorff without requiring local compactness. -/
theorem quotient_t2Space_of_isClosedRel_of_isQuotientMap_prod3 {S : Type*} [TopologicalSpace S]
    [Nonempty S] {ρ : Setoid S} (hρ_closed : IsClosedRel ρ)
    (hq : Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ)))) :
    T2Space (Quotient ρ) := by
  let π := Quotient.mk ρ
  let π₂ : S × S → Quotient ρ × Quotient ρ := Prod.map π π
  have hq2 : Topology.IsQuotientMap π₂ := by
    refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun Q ↦
      ⟨fun hQ ↦ ?_, fun hQ ↦ hQ.preimage (continuous_quotient_mk'.prodMap continuous_quotient_mk')⟩,
      Quotient.mk_surjective.prodMap Quotient.mk_surjective⟩
    obtain ⟨x₀⟩ := ‹Nonempty S›
    have hpre : IsOpen ((Prod.map π π₂) ⁻¹' (Set.univ ×ˢ Q)) := by
      have heq : (Prod.map π π₂) ⁻¹' (Set.univ ×ˢ Q) = Set.univ ×ˢ (π₂ ⁻¹' Q) := by
        ext ⟨x, p⟩
        simp [π₂]
      rw [heq]
      exact isOpen_univ.prod hQ
    have hopen3 : IsOpen (Set.univ ×ˢ Q : Set (Quotient ρ × Quotient ρ × Quotient ρ)) :=
      hq.isOpen_preimage.mp hpre
    have heqQ : Q = (fun p : Quotient ρ × Quotient ρ ↦ (π x₀, p)) ⁻¹' (Set.univ ×ˢ Q) := by
      ext p
      simp
    rw [heqQ]
    exact hopen3.preimage (continuous_const.prodMk continuous_id)
  rw [t2_iff_isClosed_diagonal, ← hq2.isClosed_preimage, preimage_diagonal_quotientMk]
  exact hρ_closed

end GeneralQuotient

/-! ### 3. Compact and $k_w$ quotients -/

section CompactAndKwQuotients

/-- In a Hausdorff space `S`, the Rees relation `(I ×ˢ I) ∪ Δ(S)` of a closed subset `I` is a
closed equivalence relation. -/
theorem isClosedRel_reesSetoid {S : Type*} [TopologicalSpace S] [T2Space S] {I : Set S}
    (hI : IsClosed I) :
    IsClosedRel (reesSetoid I) := by
  change IsClosed {p : S × S | (reesSetoid I).r p.1 p.2}
  have heq : {p : S × S | (reesSetoid I).r p.1 p.2} = (I ×ˢ I) ∪ Set.diagonal S := by
    ext ⟨a, b⟩
    simp [reesSetoid_apply]
  rw [heq]
  exact (hI.prod hI).union isClosed_diagonal

/-- Quotient of a compact topological ternary semigroup by a closed congruence is a topological
ternary semigroup. -/
@[instance_reducible]
def compactQuotientTopologicalTernarySemigroup {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] [CompactSpace S] {ρ : Setoid S}
    (hρ : IsTernaryCongruence ρ) (hρ_closed : IsClosedRel ρ) :
    TopologicalTernarySemigroup (Quotient ρ) := by
  have ht2 : T2Space (Quotient ρ) := t2Space_quotient_of_compact hρ_closed
  have hprop : IsProperMap (Quotient.mk ρ) := continuous_quotient_mk'.isProperMap
  have hprop3 : IsProperMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ))) :=
    hprop.prodMap (hprop.prodMap hprop)
  have hsurj3 : Function.Surjective
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ))) :=
    Quotient.mk_surjective.prodMap (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  have hq3 : Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ))) :=
    hprop3.isClosedMap.isQuotientMap hprop3.continuous hsurj3
  have : LocallyCompactSpace S := inferInstance
  have : LocallyCompactSpace (Quotient ρ) := inferInstance
  exact quotientTopologicalTernarySemigroupOfIsQuotientMap hρ hρ_closed hq3

/-- Rees quotient of a compact topological ternary semigroup modulo a closed ternary ideal is a
topological ternary semigroup. -/
@[instance_reducible]
def compactReesQuotientTopologicalTernarySemigroup {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] [CompactSpace S] {I : Set S}
    (hI : IsTernaryIdeal I) (hI_closed : IsClosed I) :
    TopologicalTernarySemigroup (ReesQuotient S I) :=
  compactQuotientTopologicalTernarySemigroup
    (isTernaryCongruence_reesSetoid hI) (isClosedRel_reesSetoid hI_closed)

/-- Quotient of a $k_w$-space topological ternary semigroup by a closed congruence is a
topological ternary semigroup. -/
@[instance_reducible]
def kwSpaceQuotientTopologicalTernarySemigroup {S : Type*} [TopologicalSpace S]
    [TopologicalTernarySemigroup S] (hKw : IsKwSpace S) {ρ : Setoid S}
    (hρ : IsTernaryCongruence ρ) (hρ_closed : IsClosedRel ρ) :
    TopologicalTernarySemigroup (Quotient ρ) where
  toTernarySemigroup := quotientTernarySemigroup ρ hρ
  nonempty := ⟨Quotient.mk ρ (Classical.arbitrary S)⟩
  t2Space := t2Space_quotient_of_isKwSpace hKw hρ_closed
  continuous_tmul := continuous_quotient_tmul_of_isQuotientMap hρ
    (isQuotientMap_prod3_of_isKwSpace hKw hρ_closed)

/-- Quotient of a locally compact $\sigma$-compact topological ternary semigroup by a closed
congruence is a topological ternary semigroup (via $k_w$-spaces). -/
@[instance_reducible]
def locallyCompactSigmaCompactQuotientTopologicalTernarySemigroup {S : Type*}
    [TopologicalSpace S] [TopologicalTernarySemigroup S] [LocallyCompactSpace S]
    [SigmaCompactSpace S] {ρ : Setoid S} (hρ : IsTernaryCongruence ρ)
    (hρ_closed : IsClosedRel ρ) :
    TopologicalTernarySemigroup (Quotient ρ) :=
  kwSpaceQuotientTopologicalTernarySemigroup
    IsKwSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace hρ hρ_closed

/-- Rees quotient of a locally compact $\sigma$-compact topological ternary semigroup modulo a
closed ternary ideal is a topological ternary semigroup. -/
@[instance_reducible]
def locallyCompactSigmaCompactReesQuotientTopologicalTernarySemigroup {S : Type*}
    [TopologicalSpace S] [TopologicalTernarySemigroup S] [LocallyCompactSpace S]
    [SigmaCompactSpace S] {I : Set S} (hI : IsTernaryIdeal I) (hI_closed : IsClosed I) :
    TopologicalTernarySemigroup (ReesQuotient S I) :=
  locallyCompactSigmaCompactQuotientTopologicalTernarySemigroup
    (isTernaryCongruence_reesSetoid hI) (isClosedRel_reesSetoid hI_closed)

end CompactAndKwQuotients

/-! ### 4. Direct proof for locally compact $\sigma$-compact spaces -/

section DirectLocallyCompactSigmaCompact

private lemma isOpen_and_isSaturated_of_exhaustion_tower {X : Type*} [TopologicalSpace X]
    {ρ : Setoid X} {K F U : ℕ → Set X}
    (hKmono : Monotone K) (hKint : ∀ n, K n ⊆ interior (K (n + 1)))
    (hKu : ⋃ n, K n = Set.univ) (hFK : ∀ n, F n ⊆ K n)
    (hstep : ∀ n, (Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F n)) ∩ K (n + 1) ⊆ U (n + 1))
    (hUF : ∀ n, U (n + 1) ⊆ F (n + 1))
    (hUo : ∀ n, IsOpen ((↑) ⁻¹' U (n + 1) : Set (K (n + 1)))) :
    IsOpen (⋃ n, F n) ∧ ρ.IsSaturated (⋃ n, F n) := by
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦
    hUF n (hstep n ⟨⟨x, hx, rfl⟩, hKmono (Nat.le_succ n) (hFK n hx)⟩)
  have hsatEq : ⋃ n, F n = ⋃ n, Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F n) := by
    refine Set.Subset.antisymm (Set.iUnion_mono fun n x hx ↦ ⟨x, hx, rfl⟩)
      (Set.iUnion_subset fun n x hx ↦ ?_)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hKu ▸ Set.mem_univ x)
    let r : ℕ := max n m
    have hxsat : x ∈ Quotient.mk ρ ⁻¹' (Quotient.mk ρ '' F r) := by
      obtain ⟨y, hy, hyx⟩ := hx
      exact ⟨y, hFmono (le_max_left n m) hy, hyx⟩
    have hxK : x ∈ K (r + 1) :=
      hKmono (Nat.le_succ_of_le (le_max_right n m)) hm
    exact Set.mem_iUnion.mpr ⟨r + 1, hUF r (hstep r ⟨hxsat, hxK⟩)⟩
  refine ⟨isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_, ?_⟩
  · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨Z, hZo, hZU⟩ := isOpen_induced_iff.mp (hUo n)
    have hxint : x ∈ interior (K (n + 1)) := hKint n (hFK n hxn)
    have hxK1 : x ∈ K (n + 1) := interior_subset hxint
    have hxU : x ∈ U (n + 1) := hstep n ⟨⟨x, hxn, rfl⟩, hxK1⟩
    have hxZ : x ∈ Z := by
      have : (⟨x, hxK1⟩ : K (n + 1)) ∈ (↑) ⁻¹' Z := by
        rw [hZU]
        exact hxU
      exact this
    refine ⟨Z ∩ interior (K (n + 1)), fun y ⟨hyZ, hyint⟩ ↦ ?_, hZo.inter isOpen_interior,
      ⟨hxZ, hxint⟩⟩
    have hyK1 : y ∈ K (n + 1) := interior_subset hyint
    have hyU : (⟨y, hyK1⟩ : K (n + 1)) ∈ (↑) ⁻¹' U (n + 1) := by
      rw [← hZU]
      exact hyZ
    exact Set.mem_iUnion.mpr ⟨n + 1, hUF n hyU⟩
  · rw [hsatEq]
    exact ρ.isSaturated_iUnion fun n ↦ ρ.isSaturated_preimage_quotientMk _

/-- Direct tower construction on a locally compact $\sigma$-compact Hausdorff space `X` with
closed equivalence relation `ρ`: every point `(π_ρ a, π_ρ b, π_ρ c)` in a set `Q` whose preimage
`O = π₃⁻¹(Q)` is open admits open saturated neighborhoods `U, V, W` with `π_ρ(U) × π_ρ(V) × π_ρ(W)
⊆ Q`, so `π_ρ × π_ρ × π_ρ` is a topological quotient map. -/
theorem isQuotientMap_prod3_of_locallyCompact_sigmaCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] {ρ : Setoid X}
    (hρ_closed : IsClosedRel ρ) :
    Topology.IsQuotientMap
      (Prod.map (Quotient.mk ρ) (Prod.map (Quotient.mk ρ) (Quotient.mk ρ))) := by
  let π := Quotient.mk ρ
  let π₃ : X × X × X → Quotient ρ × Quotient ρ × Quotient ρ := Prod.map π (Prod.map π π)
  have hπ₃_cont : Continuous π₃ :=
    continuous_quotient_mk'.prodMap (continuous_quotient_mk'.prodMap continuous_quotient_mk')
  have hπ₃_surj : Function.Surjective π₃ :=
    Quotient.mk_surjective.prodMap (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  refine ⟨Topology.IsCoinducing.of_isOpen_preimage_iff_isOpen fun Q ↦
    ⟨fun hO ↦ isOpen_iff_forall_mem_open.mpr fun q hqQ ↦ ?_, fun hQ ↦ hQ.preimage hπ₃_cont⟩,
    hπ₃_surj⟩
  rcases q with ⟨q₁, q₂, q₃⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective q₁
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective q₂
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective q₃
  let O : Set (X × X × X) := π₃ ⁻¹' Q
  have hO_sat : ∀ {F G H : Set X}, F ×ˢ G ×ˢ H ⊆ O →
      (π ⁻¹' (π '' F)) ×ˢ (π ⁻¹' (π '' G)) ×ˢ (π ⁻¹' (π '' H)) ⊆ O := by
    rintro F G H hFGH ⟨x', y', z'⟩ ⟨⟨x, hx, hxx'⟩, ⟨y, hy, hyy'⟩, ⟨z, hz, hzz'⟩⟩
    have heq : π₃ (x', y', z') = π₃ (x, y, z) :=
      Prod.ext hxx'.symm (Prod.ext hyy'.symm hzz'.symm)
    change π₃ (x', y', z') ∈ Q
    rw [heq]
    exact hFGH ⟨hx, hy, hz⟩
  obtain ⟨K₀, hK₀c, hK₀u, hK₀int⟩ := exists_compact_exhaustion (X := X)
  have hK₀mono : Monotone K₀ :=
    monotone_nat_of_le_succ fun n ↦ (hK₀int n).trans interior_subset
  obtain ⟨n₁, ha₁⟩ := Set.mem_iUnion.mp (hK₀u ▸ Set.mem_univ a)
  obtain ⟨n₂, hb₂⟩ := Set.mem_iUnion.mp (hK₀u ▸ Set.mem_univ b)
  obtain ⟨n₃, hc₃⟩ := Set.mem_iUnion.mp (hK₀u ▸ Set.mem_univ c)
  let n₀ : ℕ := max n₁ (max n₂ n₃)
  let K : ℕ → Set X := fun n ↦ K₀ (n + n₀)
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ hK₀c (n + n₀)
  have hKint : ∀ n, K n ⊆ interior (K (n + 1)) := fun n ↦ by
    simpa [K, Nat.add_right_comm] using hK₀int (n + n₀)
  have hKmono : Monotone K := fun _ _ hmn ↦ hK₀mono (Nat.add_le_add_right hmn n₀)
  have hKu : ⋃ n, K n = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hK₀u ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨m, hK₀mono (Nat.le_add_right m n₀) hm⟩
  have haK0 : a ∈ K 0 := by simpa [K, n₀] using hK₀mono (le_max_left n₁ (max n₂ n₃)) ha₁
  have hbK0 : b ∈ K 0 := by
    simpa [K, n₀] using hK₀mono ((le_max_left n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hb₂
  have hcK0 : c ∈ K 0 := by
    simpa [K, n₀] using hK₀mono ((le_max_right n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hc₃
  let Stage (n : ℕ) :=
    { p : Set X × Set X × Set X //
      p.1 ⊆ K n ∧ p.2.1 ⊆ K n ∧ p.2.2 ⊆ K n ∧
        IsClosed p.1 ∧ IsClosed p.2.1 ∧ IsClosed p.2.2 ∧
        p.1 ×ˢ p.2.1 ×ˢ p.2.2 ⊆ O }
  let s₀ : Stage 0 :=
    ⟨(π ⁻¹' (π '' {a}) ∩ K 0, π ⁻¹' (π '' {b}) ∩ K 0, π ⁻¹' (π '' {c}) ∩ K 0),
      Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right,
      (isClosed_saturation_of_isCompact hρ_closed isCompact_singleton).inter (hKc 0).isClosed,
      (isClosed_saturation_of_isCompact hρ_closed isCompact_singleton).inter (hKc 0).isClosed,
      (isClosed_saturation_of_isCompact hρ_closed isCompact_singleton).inter (hKc 0).isClosed,
      (Set.prod_mono Set.inter_subset_left
        (Set.prod_mono Set.inter_subset_left Set.inter_subset_left)).trans (hO_sat (by
          rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
          rw [Set.mem_singleton_iff] at hx hy hz
          subst hx hy hz
          exact hqQ))⟩
  have hex : ∀ (n : ℕ) (s : Stage n),
      ∃ q : Stage (n + 1) × Set X × Set X × Set X,
        IsOpen ((↑) ⁻¹' q.2.1 : Set (K (n + 1))) ∧
        IsOpen ((↑) ⁻¹' q.2.2.1 : Set (K (n + 1))) ∧
        IsOpen ((↑) ⁻¹' q.2.2.2 : Set (K (n + 1))) ∧
        (π ⁻¹' (π '' s.1.1)) ∩ K (n + 1) ⊆ q.2.1 ∧ q.2.1 ⊆ q.1.1.1 ∧
        (π ⁻¹' (π '' s.1.2.1)) ∩ K (n + 1) ⊆ q.2.2.1 ∧ q.2.2.1 ⊆ q.1.1.2.1 ∧
        (π ⁻¹' (π '' s.1.2.2)) ∩ K (n + 1) ⊆ q.2.2.2 ∧ q.2.2.2 ⊆ q.1.1.2.2 := by
    rintro n ⟨⟨F, G, H⟩, hFK, hGK, hHK, hFc, hGc, hHc, hFGH⟩
    have hFcomp : IsCompact F := (hKc n).of_isClosed_subset hFc hFK
    have hGcomp : IsCompact G := (hKc n).of_isClosed_subset hGc hGK
    have hHcomp : IsCompact H := (hKc n).of_isClosed_subset hHc hHK
    let satF : Set X := π ⁻¹' (π '' F)
    let satG : Set X := π ⁻¹' (π '' G)
    let satH : Set X := π ⁻¹' (π '' H)
    have hsatFc : IsClosed satF := isClosed_saturation_of_isCompact hρ_closed hFcomp
    have hsatGc : IsClosed satG := isClosed_saturation_of_isCompact hρ_closed hGcomp
    have hsatHc : IsClosed satH := isClosed_saturation_of_isCompact hρ_closed hHcomp
    have hsatO : satF ×ˢ satG ×ˢ satH ⊆ O := hO_sat hFGH
    have : CompactSpace (K (n + 1)) := isCompact_iff_compactSpace.mp (hKc (n + 1))
    let ρn : Setoid (K (n + 1)) := ρ.comap Subtype.val
    have hρn : IsClosedRel ρn := hρ_closed.comap continuous_subtype_val
    let A' : Set (K (n + 1)) := (↑) ⁻¹' satF
    let B' : Set (K (n + 1)) := (↑) ⁻¹' satG
    let C' : Set (K (n + 1)) := (↑) ⁻¹' satH
    have hA'c : IsClosed A' := hsatFc.preimage continuous_subtype_val
    have hB'c : IsClosed B' := hsatGc.preimage continuous_subtype_val
    have hC'c : IsClosed C' := hsatHc.preimage continuous_subtype_val
    have hA's : ρn.IsSaturated A' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' F) hxy hx
    have hB's : ρn.IsSaturated B' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' G) hxy hx
    have hC's : ρn.IsSaturated C' := fun _ _ hxy hx ↦
      ρ.isSaturated_preimage_quotientMk (π '' H) hxy hx
    let ι₃ : K (n + 1) × K (n + 1) × K (n + 1) → X × X × X :=
      Prod.map Subtype.val (Prod.map Subtype.val Subtype.val)
    have hι₃ : Continuous ι₃ :=
      continuous_subtype_val.prodMap (continuous_subtype_val.prodMap continuous_subtype_val)
    have himgO : ι₃ '' (A' ×ˢ B' ×ˢ C') ⊆ O := by
      rintro _ ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩
      exact hsatO ⟨hx, hy, hz⟩
    obtain ⟨P, Q', R, hPo, hQ'o, hRo, hA'P, hB'Q', hC'R, hPQ'RO⟩ :=
      exists_open_prod3_subset hA'c.isCompact hB'c.isCompact hC'c.isCompact hι₃ hO himgO
    obtain ⟨O₁, C₁, hO₁o, hC₁c, _, _, hA'O₁, hO₁C₁, hC₁P⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hA'c hA's hPo hA'P
    obtain ⟨O₂, C₂, hO₂o, hC₂c, _, _, hB'O₂, hO₂C₂, hC₂Q'⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hB'c hB's hQ'o hB'Q'
    obtain ⟨O₃, C₃, hO₃o, hC₃c, _, _, hC'O₃, hO₃C₃, hC₃R⟩ :=
      exists_isOpen_isClosed_saturated_between_of_compact hρn hC'c hC's hRo hC'R
    have hEmb : IsClosedEmbedding ((↑) : K (n + 1) → X) :=
      (hKc (n + 1)).isClosed.isClosedEmbedding_subtypeVal
    refine ⟨⟨⟨((↑) '' C₁, (↑) '' C₂, (↑) '' C₃),
      Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _, Subtype.coe_image_subset _ _,
      hEmb.isClosed_iff_image_isClosed.mp hC₁c, hEmb.isClosed_iff_image_isClosed.mp hC₂c,
      hEmb.isClosed_iff_image_isClosed.mp hC₃c, ?_⟩,
      (↑) '' O₁, (↑) '' O₂, (↑) '' O₃⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x', y', z'⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩
      exact hPQ'RO ⟨(x, y, z), ⟨hC₁P hx, hC₂Q' hy, hC₃R hz⟩, rfl⟩
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rwa [Set.preimage_image_eq _ Subtype.coe_injective]
    · rintro z ⟨hzF, hzK⟩
      exact ⟨⟨z, hzK⟩, hA'O₁ hzF, rfl⟩
    · exact Set.image_mono hO₁C₁
    · rintro z ⟨hzG, hzK⟩
      exact ⟨⟨z, hzK⟩, hB'O₂ hzG, rfl⟩
    · exact Set.image_mono hO₂C₂
    · rintro z ⟨hzH, hzK⟩
      exact ⟨⟨z, hzK⟩, hC'O₃ hzH, rfl⟩
    · exact Set.image_mono hO₃C₃
  let step (n : ℕ) (s : Stage n) : Stage (n + 1) × Set X × Set X × Set X :=
    Classical.choose (hex n s)
  have hstep (n : ℕ) (s : Stage n) := Classical.choose_spec (hex n s)
  let seq : ∀ n : ℕ, Stage n := Nat.rec s₀ (fun n s ↦ (step n s).1)
  let F : ℕ → Set X := fun n ↦ (seq n).1.1
  let G : ℕ → Set X := fun n ↦ (seq n).1.2.1
  let H : ℕ → Set X := fun n ↦ (seq n).1.2.2
  let U_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step k (seq k)).2.1)
  let V_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step k (seq k)).2.2.1)
  let W_step : ℕ → Set X := fun n ↦ Nat.casesOn n ∅ (fun k ↦ (step k (seq k)).2.2.2)
  have hU_tower : IsOpen (⋃ n, F n) ∧ ρ.IsSaturated (⋃ n, F n) :=
    isOpen_and_isSaturated_of_exhaustion_tower (U := U_step) hKmono hKint hKu
      (fun n ↦ (seq n).2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.1)
      (fun n ↦ (hstep n (seq n)).1)
  have hV_tower : IsOpen (⋃ n, G n) ∧ ρ.IsSaturated (⋃ n, G n) :=
    isOpen_and_isSaturated_of_exhaustion_tower (U := V_step) hKmono hKint hKu
      (fun n ↦ (seq n).2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.1)
  have hW_tower : IsOpen (⋃ n, H n) ∧ ρ.IsSaturated (⋃ n, H n) :=
    isOpen_and_isSaturated_of_exhaustion_tower (U := W_step) hKmono hKint hKu
      (fun n ↦ (seq n).2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.2.2.2.1)
      (fun n ↦ (hstep n (seq n)).2.2.2.2.2.2.2.2)
      (fun n ↦ (hstep n (seq n)).2.2.1)
  have hFmono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦
    (hstep n (seq n)).2.2.2.2.1
      ((hstep n (seq n)).2.2.2.1 ⟨⟨x, hx, rfl⟩, hKmono (Nat.le_succ n) ((seq n).2.1 hx)⟩)
  have hGmono : Monotone G := monotone_nat_of_le_succ fun n x hx ↦
    (hstep n (seq n)).2.2.2.2.2.2.1
      ((hstep n (seq n)).2.2.2.2.2.1 ⟨⟨x, hx, rfl⟩, hKmono (Nat.le_succ n) ((seq n).2.2.1 hx)⟩)
  have hHmono : Monotone H := monotone_nat_of_le_succ fun n x hx ↦
    (hstep n (seq n)).2.2.2.2.2.2.2.2
      ((hstep n (seq n)).2.2.2.2.2.2.2.1
        ⟨⟨x, hx, rfl⟩, hKmono (Nat.le_succ n) ((seq n).2.2.2.1 hx)⟩)
  let U : Set X := ⋃ n, F n
  let V : Set X := ⋃ n, G n
  let W : Set X := ⋃ n, H n
  refine ⟨(π '' U) ×ˢ (π '' V) ×ˢ (π '' W), ?_, ?_, ?_⟩
  · rintro ⟨y₁, y₂, y₃⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ⟨w, hw, rfl⟩⟩
    obtain ⟨n₁, hun₁⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n₂, hvn₂⟩ := Set.mem_iUnion.mp hv
    obtain ⟨n₃, hwn₃⟩ := Set.mem_iUnion.mp hw
    let k : ℕ := max n₁ (max n₂ n₃)
    have hmemk : (u, v, w) ∈ F k ×ˢ G k ×ˢ H k :=
      ⟨hFmono (le_max_left n₁ (max n₂ n₃)) hun₁,
       hGmono ((le_max_left n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hvn₂,
       hHmono ((le_max_right n₂ n₃).trans (le_max_right n₁ (max n₂ n₃))) hwn₃⟩
    exact (seq k).2.2.2.2.2.2.2 hmemk
  · exact (hU_tower.2.isOpen_image_quotientMk_iff.mpr hU_tower.1).prod
      ((hV_tower.2.isOpen_image_quotientMk_iff.mpr hV_tower.1).prod
        (hW_tower.2.isOpen_image_quotientMk_iff.mpr hW_tower.1))
  · exact ⟨⟨a, Set.mem_iUnion.mpr ⟨0, ⟨⟨a, rfl, rfl⟩, haK0⟩⟩, rfl⟩,
      ⟨b, Set.mem_iUnion.mpr ⟨0, ⟨⟨b, rfl, rfl⟩, hbK0⟩⟩, rfl⟩,
      ⟨c, Set.mem_iUnion.mpr ⟨0, ⟨⟨c, rfl, rfl⟩, hcK0⟩⟩, rfl⟩⟩

/-- Direct proof that the quotient of a locally compact $\sigma$-compact topological ternary
semigroup by a closed congruence is a topological ternary semigroup, without invoking Morita's or
Michael's $k_w$-space theorems. -/
@[instance_reducible]
def locallyCompactSigmaCompactQuotientTopologicalTernarySemigroupDirect {S : Type*}
    [TopologicalSpace S] [TopologicalTernarySemigroup S] [LocallyCompactSpace S]
    [SigmaCompactSpace S] {ρ : Setoid S} (hρ : IsTernaryCongruence ρ)
    (hρ_closed : IsClosedRel ρ) :
    TopologicalTernarySemigroup (Quotient ρ) :=
  let hq3 := isQuotientMap_prod3_of_locallyCompact_sigmaCompact hρ_closed
  { toTernarySemigroup := quotientTernarySemigroup ρ hρ
    nonempty := ⟨Quotient.mk ρ (Classical.arbitrary S)⟩
    t2Space := quotient_t2Space_of_isClosedRel_of_isQuotientMap_prod3 hρ_closed hq3
    continuous_tmul := continuous_quotient_tmul_of_isQuotientMap hρ hq3 }

end DirectLocallyCompactSigmaCompact

end Papers.arxiv_2408_09747
