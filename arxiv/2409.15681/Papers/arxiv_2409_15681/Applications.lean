module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Alvarez Avendaño, Breitner
   Ocampo, Pedro Rizzo, "El Teorema de Gelfand Naimark desde una perspectiva Categ\'orica The
   Gelfand--Naimark Theorem from a Categorical Perspective", arXiv:2409.15681,
   https://arxiv.org/abs/2409.15681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Papers.arxiv_2409_15681.SpectrumAndGelfand

import Mathlib.Analysis.Complex.Tietze
import Papers.arxiv_2409_15681.Basic

/-!
# Applications of the Categorical Gelfand--Naimark Theorem

Formalization of Section 6 (`Applications`) of *El Teorema de Gelfand Naimark desde una
perspectiva Categ\'orica / The Gelfand--Naimark Theorem from a Categorical Perspective*
(`arXiv:2409.15681`) under standard Lean axioms.

This module develops two families of applications of Gelfand--Naimark duality:
1. **Zariski topology on maximal ideals and closed-ideal correspondence**: the Zariski closed
   sets $V(I) = \{\mathfrak{m} \in \mathrm{Max}(\mathcal{A}) \mid I \subseteq \mathfrak{m}\}$
   make $\mathrm{Max}(\mathcal{A})$ a $T_1$ space, point-evaluation kernels give homeomorphisms
   $X \simeq_t \mathrm{Max}(C(X, \mathbb{C})) \simeq_t \widehat{C(X, \mathbb{C})}$ for compact
   Hausdorff $X$, and restriction/vanishing gives an order-reversing bijection between closed
   subsets of $X$ and norm-closed ideals of $C(X, \mathbb{C})$ together with the quotient
   isomorphism $C(X, \mathbb{C}) / I_Y \simeq_* C(Y, \mathbb{C})$.
2. **Spectral radius and spectral characterizations**: equality of the spectral radius and the
   norm ($r(a) = \|a\|$) in every commutative unital complex $C^*$-algebra, definition of positive
   elements ($a = b b^*$) and equivalence with the spectral order $0 \le a$, and spectral
   inclusions for self-adjoint, unitary, projection, and positive elements.

## Main declarations

* `maximalZeroLocus`, `maximalZeroLocus_isClosed`, `maximalZeroLocus_bot`,
  `maximalZeroLocus_inf`, `maximalZeroLocus_top`, `maximalZeroLocus_iSup`,
  `maximalSpectrum_isClosed_singleton`: Zariski topology on `MaximalSpectrum A`.
* `evalKerHomeomorphMaximal`, `evalKerHomeomorphMaximal_apply`,
  `evalKerHomeomorphMaximal_image_closed`, `maximalSpectrumHomeomorphCharacterSpace`,
  `maximalSpectrum_ker_characterSpace`: homeomorphisms between $X$,
  `MaximalSpectrum C(X, ℂ)`, and `WeakDual.characterSpace ℂ C(X, ℂ)` for compact Hausdorff $X$.
* `closedSetEquivClosedIdeal`, `closedSetOrderIsoClosedIdeal`,
  `closedIdeal_continuousMap_isClosed_star_smul`, `continuousMapRestrictStarAlgHom`,
  `continuousMapQuotIdealOfSetEquiv`: closed-subset / closed-ideal Galois correspondence and
  Tietze quotient $*$-isomorphism $C(X, \mathbb{C}) \mathbin{/} I_Y \simeq_* C(Y, \mathbb{C})$.
* `commCStarAlgebra_spectralRadius_eq_nnnorm`, `commCStarAlgebra_toReal_spectralRadius_eq_norm`,
  `commCStarAlgebra_gelfandRadius_eq_norm`: equality of spectral radius and norm in commutative
  unital $C^*$-algebras.
* `IsPositiveElement`, `isPositiveElement_def`, `isPositiveElement_iff`,
  `isPositiveElement_iff_nonneg`: positive elements and agreement with `CStarAlgebra.spectralOrder`.
* `spectrum_subset_real_of_isSelfAdjoint`, `spectrum_subset_circle_of_unitary`,
  `spectrum_subset_zero_one_of_isStarProjection`,
  `spectrum_subset_nonneg_real_of_isPositiveElement`: spectral characterizations of special classes
  of elements.
* `circle_applications_witness`: concrete non-degenerate witnesses on `C(Circle, ℂ)` and `ℂ × ℂ`.

## Source correspondence

* Section 6:
  * Zariski topology on $\mathrm{Max}(\mathcal{A})$ (lines 908--920): `maximalZeroLocus`,
    `maximalZeroLocus_isClosed`, `maximalZeroLocus_bot`, `maximalZeroLocus_inf`,
    `maximalZeroLocus_top`, `maximalZeroLocus_iSup`, `maximalZeroLocus_singleton`,
    `maximalSpectrum_isClosed_singleton`.
  * Nullstellensatz-analogue homeomorphisms $X \simeq \mathrm{Max}(C(X)) \simeq \widehat{C(X)}$
    (lines 922--957): `evalKerHomeomorphMaximal`, `evalKerHomeomorphMaximal_apply`,
    `evalKerHomeomorphMaximal_image_closed`, `maximalSpectrumHomeomorphCharacterSpace`,
    `maximalSpectrum_ker_characterSpace`.
  * Closed-set / closed-ideal bijection and quotient $*$-isomorphism
    $C(X) / I_Y \simeq C(Y)$ (lines 960--980): `closedSetEquivClosedIdeal`,
    `closedSetOrderIsoClosedIdeal`, `closedIdeal_continuousMap_isClosed_star_smul`,
    `continuousMapRestrictStarAlgHom`, `continuousMapQuotIdealOfSetEquiv`.
  * Spectral radius equals norm in commutative unital $C^*$-algebras (`\label{radio_norma}`,
    lines 982--987): `commCStarAlgebra_spectralRadius_eq_nnnorm`,
    `commCStarAlgebra_toReal_spectralRadius_eq_norm`, `commCStarAlgebra_gelfandRadius_eq_norm`.
  * Special elements and spectral characterizations (lines 991--1023): `IsPositiveElement`,
    `isPositiveElement_def`, `isPositiveElement_iff`, `isPositiveElement_iff_nonneg`,
    `spectrum_subset_real_of_isSelfAdjoint`, `spectrum_subset_circle_of_unitary`,
    `spectrum_subset_zero_one_of_isStarProjection`,
    `spectrum_subset_nonneg_real_of_isPositiveElement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_15681

open Filter Topology
open scoped ENNReal NNReal

section ZariskiMaximalSpectrum

/-- The Zariski closed subset $V(I) = \{\mathfrak{m} \in \mathrm{Max}(\mathcal{A}) \mid
I \subseteq \mathfrak{m}\}$ of maximal ideals containing an ideal `I` in a commutative unital
complex $C^*$-algebra `A`. -/
def maximalZeroLocus {A : Type*} [CommCStarAlgebra A] (I : Ideal A) :
    Set (MaximalSpectrum A) :=
  {m | I ≤ m.asIdeal}

/-- Definitional characterization of membership in `maximalZeroLocus I`. -/
theorem maximalZeroLocus_def {A : Type*} [CommCStarAlgebra A] (I : Ideal A)
    (m : MaximalSpectrum A) : m ∈ maximalZeroLocus I ↔ I ≤ m.asIdeal :=
  Iff.rfl

/-- Membership in `maximalZeroLocus I` means `I ≤ m.asIdeal`. -/
@[simp, grind =]
theorem mem_maximalZeroLocus {A : Type*} [CommCStarAlgebra A] (I : Ideal A)
    (m : MaximalSpectrum A) : m ∈ maximalZeroLocus I ↔ I ≤ m.asIdeal :=
  Iff.rfl

/-- `maximalZeroLocus I` is the preimage of `PrimeSpectrum.zeroLocus (I : Set A)` under
`MaximalSpectrum.toPrimeSpectrum`. -/
theorem maximalZeroLocus_eq_preimage {A : Type*} [CommCStarAlgebra A] (I : Ideal A) :
    maximalZeroLocus I =
      MaximalSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus (I : Set A) := by
  ext m
  rfl

/-- Every Zariski zero locus `maximalZeroLocus I` is closed in `MaximalSpectrum A`. -/
theorem maximalZeroLocus_isClosed {A : Type*} [CommCStarAlgebra A] (I : Ideal A) :
    IsClosed (maximalZeroLocus I) := by
  rw [maximalZeroLocus_eq_preimage]
  exact (PrimeSpectrum.isClosed_zeroLocus (I : Set A)).preimage
    MaximalSpectrum.toPrimeSpectrum_continuous

/-- The zero locus of the zero ideal `⊥` is the entire maximal spectrum. -/
@[simp]
theorem maximalZeroLocus_bot (A : Type*) [CommCStarAlgebra A] :
    maximalZeroLocus (⊥ : Ideal A) = Set.univ := by
  ext m
  simp

/-- The zero locus of an intersection of two ideals is the union of their zero loci:
`V(I ⊓ J) = V(I) ∪ V(J)`. -/
theorem maximalZeroLocus_inf {A : Type*} [CommCStarAlgebra A] (I J : Ideal A) :
    maximalZeroLocus (I ⊓ J) = maximalZeroLocus I ∪ maximalZeroLocus J := by
  rw [maximalZeroLocus_eq_preimage, PrimeSpectrum.zeroLocus_inf, Set.preimage_union,
    ← maximalZeroLocus_eq_preimage, ← maximalZeroLocus_eq_preimage]

/-- The zero locus of the unit ideal `⊤` is empty. -/
@[simp]
theorem maximalZeroLocus_top (A : Type*) [CommCStarAlgebra A] :
    maximalZeroLocus (⊤ : Ideal A) = ∅ := by
  ext m
  simp only [mem_maximalZeroLocus, top_le_iff, Set.mem_empty_iff_false, iff_false]
  exact m.isMaximal.ne_top

/-- The zero locus of an arbitrary sum (lattice supremum) of ideals is the intersection of their
zero loci: `V(⨆ i, I i) = ⋂ i, V(I i)`. -/
theorem maximalZeroLocus_iSup {A : Type*} [CommCStarAlgebra A] {ι : Sort*} (I : ι → Ideal A) :
    maximalZeroLocus (⨆ i, I i) = ⋂ i, maximalZeroLocus (I i) := by
  ext m
  simp

/-- The zero locus of a maximal ideal `m` is the singleton `{m}`. -/
@[simp]
theorem maximalZeroLocus_singleton {A : Type*} [CommCStarAlgebra A] (m : MaximalSpectrum A) :
    maximalZeroLocus m.asIdeal = {m} := by
  ext m'
  refine ⟨fun hm' => ?_, fun hm' => ?_⟩
  · exact MaximalSpectrum.ext (m.isMaximal.eq_of_le m'.isMaximal.ne_top hm').symm
  · rw [Set.mem_singleton_iff.mp hm']
    exact (le_rfl : m.asIdeal ≤ m.asIdeal)

/-- Every point of `MaximalSpectrum A` is closed in the Zariski topology (`T1Space`). -/
theorem maximalSpectrum_isClosed_singleton {A : Type*} [CommCStarAlgebra A]
    (m : MaximalSpectrum A) : IsClosed ({m} : Set (MaximalSpectrum A)) := by
  rw [← maximalZeroLocus_singleton m]
  exact maximalZeroLocus_isClosed m.asIdeal

end ZariskiMaximalSpectrum

section NullstellensatzHomeomorphism

private theorem evalKer_bijective_aux (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    Function.Bijective (fun x : X =>
      ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
         isMaximal := RingHom.ker_isMaximal_of_surjective
           (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
           ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ))) := by
  refine ⟨fun x y hxy => ?_, fun m => ?_⟩
  · by_contra hne
    obtain ⟨f, hfx, hfy, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr hne)
    let fc : C(X, ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hfx' : fc x = 0 := by
      simp [fc, hfx (Set.mem_singleton x)]
    have hfy' : fc y = 1 := by
      simp [fc, hfy (Set.mem_singleton y)]
    have hmem : fc ∈ RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x) := hfx'
    have heq : RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x) =
        RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ y) :=
      congrArg MaximalSpectrum.asIdeal hxy
    have hmemy : fc ∈ RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ y) := heq ▸ hmem
    change fc y = 0 at hmemy
    rw [hfy'] at hmemy
    exact one_ne_zero hmemy
  · have hclosed : IsClosed (m.asIdeal : Set C(X, ℂ)) :=
      @Ideal.IsMaximal.isClosed _ _ _ m.asIdeal m.isMaximal
    obtain ⟨x, hx⟩ := (ContinuousMap.ideal_isMaximal_iff m.asIdeal).mp m.isMaximal
    refine ⟨x, MaximalSpectrum.ext ?_⟩
    rw [← hx]
    ext f
    simp [RingHom.mem_ker, ContinuousMap.mem_idealOfSet_compl_singleton]

private theorem evalKer_continuous_aux (X : Type*) [TopologicalSpace X] :
    Continuous (fun x : X =>
      ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
         isMaximal := RingHom.ker_isMaximal_of_surjective
           (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
           ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ))) := by
  rw [continuous_iff_isClosed]
  intro Z hZ
  rw [isClosed_induced_iff] at hZ
  rcases hZ with ⟨Z', hZ', rfl⟩
  rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hZ'
  rcases hZ' with ⟨I, rfl⟩
  have hpre : (fun x : X =>
      ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
         isMaximal := RingHom.ker_isMaximal_of_surjective
           (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
           ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ))) ⁻¹'
      (MaximalSpectrum.toPrimeSpectrum ⁻¹' PrimeSpectrum.zeroLocus (I : Set C(X, ℂ))) =
      ⋂ f ∈ I, f ⁻¹' ({0} : Set ℂ) := by
    ext x
    simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, MaximalSpectrum.toPrimeSpectrum,
      SetLike.coe_subset_coe, Set.mem_iInter, Set.mem_singleton_iff]
    exact forall₂_congr fun f _ => Iff.rfl
  rw [hpre]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_singleton.preimage f.continuous

private theorem evalKer_image_closed_aux {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {F : Set X} (hF : IsClosed F) :
    (fun x : X =>
      ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
         isMaximal := RingHom.ker_isMaximal_of_surjective
           (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
           ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ))) '' F =
      maximalZeroLocus (ContinuousMap.idealOfSet ℂ Fᶜ) := by
  ext m
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ f hf
    exact (ContinuousMap.mem_idealOfSet.mp hf) (by simpa using hx)
  · intro hm
    obtain ⟨x, rfl⟩ := (evalKer_bijective_aux X).2 m
    refine ⟨x, ?_, rfl⟩
    have hnot : x ∉ ContinuousMap.setOfIdeal (ContinuousMap.idealOfSet ℂ Fᶜ) := by
      rw [ContinuousMap.notMem_setOfIdeal]
      intro f hf
      exact hm hf
    rwa [ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ hF.isOpen_compl, Set.mem_compl_iff,
      not_not] at hnot

/-- Point-evaluation kernels yield a homeomorphism from a compact Hausdorff space `X` onto the
Zariski maximal spectrum `MaximalSpectrum C(X, ℂ)`. -/
noncomputable def evalKerHomeomorphMaximal (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : X ≃ₜ MaximalSpectrum C(X, ℂ) where
  toEquiv := Equiv.ofBijective
    (fun x : X =>
      ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
         isMaximal := RingHom.ker_isMaximal_of_surjective
           (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
           ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ)))
    (by exact evalKer_bijective_aux X)
  continuous_toFun := by exact evalKer_continuous_aux X
  continuous_invFun := continuous_iff_isClosed.mpr fun F hF => by
    let e := Equiv.ofBijective
      (fun x : X =>
        ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
           isMaximal := RingHom.ker_isMaximal_of_surjective
             (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
             ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ)))
      (evalKer_bijective_aux X)
    have himg : e.symm ⁻¹' F =
        (fun x : X =>
          ({ asIdeal := RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x),
             isMaximal := RingHom.ker_isMaximal_of_surjective
               (ContinuousMap.evalStarAlgHom ℂ ℂ x) fun z =>
               ⟨ContinuousMap.const X z, rfl⟩ } : MaximalSpectrum C(X, ℂ))) '' F := by
      ext m
      refine ⟨fun hm => ⟨e.symm m, hm, e.apply_symm_apply m⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      simpa [e] using hx
    change IsClosed (e.symm ⁻¹' F)
    rw [himg, evalKer_image_closed_aux hF]
    exact maximalZeroLocus_isClosed _

/-- Pointwise evaluation of `evalKerHomeomorphMaximal` sends `x` to the kernel of point
evaluation at `x`. -/
@[simp]
theorem evalKerHomeomorphMaximal_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x : X) :
    (evalKerHomeomorphMaximal X x).asIdeal =
      RingHom.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x) :=
  rfl

/-- The maximal ideal `(evalKerHomeomorphMaximal X x).asIdeal` equals
`ContinuousMap.idealOfSet ℂ {x}ᶜ`. -/
theorem evalKerHomeomorphMaximal_apply_eq_idealOfSet {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (x : X) :
    (evalKerHomeomorphMaximal X x).asIdeal = ContinuousMap.idealOfSet ℂ {x}ᶜ := by
  ext f
  simp [RingHom.mem_ker, ContinuousMap.mem_idealOfSet_compl_singleton]

/-- Under `evalKerHomeomorphMaximal X`, the image of any closed subset `F ⊆ X` is the Zariski
closed set `maximalZeroLocus (ContinuousMap.idealOfSet ℂ Fᶜ)`. -/
theorem evalKerHomeomorphMaximal_image_closed {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {F : Set X} (hF : IsClosed F) :
    evalKerHomeomorphMaximal X '' F =
      maximalZeroLocus (ContinuousMap.idealOfSet ℂ Fᶜ) :=
  evalKer_image_closed_aux hF

/-- Homeomorphism between the Zariski maximal spectrum `MaximalSpectrum C(X, ℂ)` and the
weak-$\star$ character space `WeakDual.characterSpace ℂ C(X, ℂ)` for compact Hausdorff `X`. -/
noncomputable def maximalSpectrumHomeomorphCharacterSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    MaximalSpectrum C(X, ℂ) ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ) :=
  (evalKerHomeomorphMaximal X).symm.trans (evalHomeomorphCharacterSpace X)

/-- The inverse of `maximalSpectrumHomeomorphCharacterSpace` sends every character `φ` to its
kernel maximal ideal `⟨RingHom.ker φ, WeakDual.ker_isMaximal φ⟩`. -/
@[simp]
theorem maximalSpectrum_ker_characterSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (φ : WeakDual.characterSpace ℂ C(X, ℂ)) :
    (maximalSpectrumHomeomorphCharacterSpace X).symm φ =
      ⟨RingHom.ker φ, WeakDual.ker_isMaximal φ⟩ := by
  apply MaximalSpectrum.ext
  ext f
  have hmem : f ∈ ((maximalSpectrumHomeomorphCharacterSpace X).symm φ).asIdeal ↔
      f ((evalHomeomorphCharacterSpace X).symm φ) = 0 := by
    simp [maximalSpectrumHomeomorphCharacterSpace, evalKerHomeomorphMaximal_apply, RingHom.mem_ker]
  have hev : f ((evalHomeomorphCharacterSpace X).symm φ) = φ f := by
    change (evalHomeomorphCharacterSpace X ((evalHomeomorphCharacterSpace X).symm φ)) f = φ f
    rw [(evalHomeomorphCharacterSpace X).apply_symm_apply φ]
  rw [hmem, hev, RingHom.mem_ker]

/-- Evaluating `maximalSpectrumHomeomorphCharacterSpace` at `⟨RingHom.ker φ, _⟩` recovers `φ`. -/
@[simp]
theorem maximalSpectrumHomeomorphCharacterSpace_ker {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (φ : WeakDual.characterSpace ℂ C(X, ℂ)) :
    maximalSpectrumHomeomorphCharacterSpace X ⟨RingHom.ker φ, WeakDual.ker_isMaximal φ⟩ = φ := by
  rw [← maximalSpectrum_ker_characterSpace φ]
  exact (maximalSpectrumHomeomorphCharacterSpace X).apply_symm_apply φ

end NullstellensatzHomeomorphism

section ClosedIdealCorrespondence

/-- Bijective correspondence between closed subsets of a compact Hausdorff space `X` and
norm-closed ideals of `C(X, ℂ)`, sending `Y` to `ContinuousMap.idealOfSet ℂ Yᶜ` and `I` to
`(ContinuousMap.setOfIdeal I)ᶜ`. -/
noncomputable def closedSetEquivClosedIdeal (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    {Y : Set X // IsClosed Y} ≃ {I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))} where
  toFun Y := ⟨ContinuousMap.idealOfSet ℂ Y.1ᶜ, ContinuousMap.idealOfSet_closed ℂ Y.1ᶜ⟩
  invFun I := ⟨(ContinuousMap.setOfIdeal I.1)ᶜ, (ContinuousMap.setOfIdeal_open I.1).isClosed_compl⟩
  left_inv Y := Subtype.ext <| by
    simpa only [compl_compl] using
      congrArg compl (ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ Y.2.isOpen_compl)
  right_inv I := Subtype.ext <| by
    simpa only [compl_compl] using ContinuousMap.idealOfSet_ofIdeal_isClosed I.2

/-- Order-reversal property of `closedSetEquivClosedIdeal`. -/
theorem closedSetEquivClosedIdeal_le_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (Y₁ Y₂ : {Y : Set X // IsClosed Y}) :
    (closedSetEquivClosedIdeal X Y₁).1 ≤ (closedSetEquivClosedIdeal X Y₂).1 ↔ Y₂.1 ⊆ Y₁.1 := by
  change ContinuousMap.idealOfSet ℂ Y₁.1ᶜ ≤ ContinuousMap.idealOfSet ℂ Y₂.1ᶜ ↔ Y₂.1 ⊆ Y₁.1
  refine ⟨fun h x hx => ?_, fun h f hf y hy => ?_⟩
  · by_contra hx'
    have hset : ContinuousMap.setOfIdeal (ContinuousMap.idealOfSet ℂ Y₁.1ᶜ) ⊆
        ContinuousMap.setOfIdeal (ContinuousMap.idealOfSet ℂ Y₂.1ᶜ) := by
      intro z hz
      rw [ContinuousMap.mem_setOfIdeal] at hz ⊢
      exact hz.elim fun f ⟨hf, hfz⟩ => ⟨f, h hf, hfz⟩
    rw [ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ Y₁.2.isOpen_compl,
      ContinuousMap.setOfIdeal_ofSet_of_isOpen ℂ Y₂.2.isOpen_compl] at hset
    exact (hset hx') hx
  · exact ContinuousMap.mem_idealOfSet.mp hf (by simpa using h (by simpa using hy))

/-- Order-reversal property of `(closedSetEquivClosedIdeal X).symm`. -/
theorem closedSetEquivClosedIdeal_symm_le_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (I₁ I₂ : {I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))}) :
    ((closedSetEquivClosedIdeal X).symm I₁).1 ⊆ ((closedSetEquivClosedIdeal X).symm I₂).1 ↔
      I₂.1 ≤ I₁.1 := by
  rw [← closedSetEquivClosedIdeal_le_iff,
    congrArg Subtype.val ((closedSetEquivClosedIdeal X).apply_symm_apply I₂),
    congrArg Subtype.val ((closedSetEquivClosedIdeal X).apply_symm_apply I₁)]

/-- Order-reversing isomorphism between closed subsets of a compact Hausdorff space `X` and
norm-closed ideals of `C(X, ℂ)`. -/
noncomputable def closedSetOrderIsoClosedIdeal (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    {Y : Set X // IsClosed Y} ≃o ({I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))})ᵒᵈ where
  toFun Y := OrderDual.toDual (closedSetEquivClosedIdeal X Y)
  invFun I := (closedSetEquivClosedIdeal X).symm (OrderDual.ofDual I)
  left_inv Y := by simp
  right_inv I := by simp
  map_rel_iff' {Y₁ Y₂} := by
    dsimp
    rw [OrderDual.toDual_le_toDual]
    exact closedSetEquivClosedIdeal_le_iff Y₂ Y₁

/-- Forward evaluation of `closedSetOrderIsoClosedIdeal`. -/
@[simp]
theorem closedSetOrderIsoClosedIdeal_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (Y : {Y : Set X // IsClosed Y}) :
    closedSetOrderIsoClosedIdeal X Y = OrderDual.toDual (closedSetEquivClosedIdeal X Y) :=
  rfl

/-- Inverse evaluation of `closedSetOrderIsoClosedIdeal`. -/
@[simp]
theorem closedSetOrderIsoClosedIdeal_symm_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (I : ({I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))})ᵒᵈ) :
    (closedSetOrderIsoClosedIdeal X).symm I =
      (closedSetEquivClosedIdeal X).symm (OrderDual.ofDual I) :=
  rfl

/-- Forward evaluation of `closedSetEquivClosedIdeal`: `Y` maps to `ContinuousMap.idealOfSet ℂ Yᶜ`.
-/
@[simp]
theorem closedSetEquivClosedIdeal_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (Y : {Y : Set X // IsClosed Y}) :
    (closedSetEquivClosedIdeal X Y : Ideal C(X, ℂ)) = ContinuousMap.idealOfSet ℂ Y.1ᶜ :=
  rfl

/-- Membership characterization for `closedSetEquivClosedIdeal X Y`. -/
theorem mem_closedSetEquivClosedIdeal {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (Y : {Y : Set X // IsClosed Y}) (f : C(X, ℂ)) :
    f ∈ (closedSetEquivClosedIdeal X Y).1 ↔ ∀ y ∈ Y.1, f y = 0 := by
  simp [ContinuousMap.mem_idealOfSet]

/-- Inverse evaluation of `closedSetEquivClosedIdeal`: `I` maps to
`(ContinuousMap.setOfIdeal I)ᶜ`. -/
@[simp]
theorem closedSetEquivClosedIdeal_symm_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (I : {I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))}) :
    ((closedSetEquivClosedIdeal X).symm I : Set X) = (ContinuousMap.setOfIdeal I.1)ᶜ :=
  rfl

/-- Membership characterization for `(closedSetEquivClosedIdeal X).symm I`. -/
theorem mem_closedSetEquivClosedIdeal_symm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (I : {I : Ideal C(X, ℂ) // IsClosed (I : Set C(X, ℂ))}) (x : X) :
    x ∈ ((closedSetEquivClosedIdeal X).symm I).1 ↔ ∀ f ∈ I.1, f x = 0 := by
  simp only [closedSetEquivClosedIdeal_symm_apply, Set.mem_compl_iff,
    ContinuousMap.notMem_setOfIdeal]

/-- Every norm-closed ring ideal of `C(X, ℂ)` is closed under `star` and `ℂ`-scalar
multiplication. -/
theorem closedIdeal_continuousMap_isClosed_star_smul {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (I : Ideal C(X, ℂ)) (hI : IsClosed (I : Set C(X, ℂ))) :
    (∀ f ∈ I, star f ∈ I) ∧ (∀ (c : ℂ) (f : C(X, ℂ)), f ∈ I → c • f ∈ I) := by
  have _ : IsClosed (I : Set C(X, ℂ)) := hI
  refine ⟨fun f hf => closedIdeal_star_mem I hf, fun c f hf => ?_⟩
  rw [Algebra.smul_def]
  exact I.mul_mem_left (algebraMap ℂ C(X, ℂ) c) hf

/-- Restriction of continuous functions on `X` to a subset `Y`, as a unital $*$-algebra
homomorphism `C(X, ℂ) →⋆ₐ[ℂ] C(Y, ℂ)`. -/
noncomputable def continuousMapRestrictStarAlgHom {X : Type*} [TopologicalSpace X] (Y : Set X) :
    C(X, ℂ) →⋆ₐ[ℂ] C(Y, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ ⟨Subtype.val, continuous_subtype_val⟩

/-- Pointwise evaluation of `continuousMapRestrictStarAlgHom`. -/
@[simp]
theorem continuousMapRestrictStarAlgHom_apply {X : Type*} [TopologicalSpace X] (Y : Set X)
    (f : C(X, ℂ)) (y : Y) : continuousMapRestrictStarAlgHom Y f y = f y :=
  rfl

/-- The two-sided ideal kernel of `continuousMapRestrictStarAlgHom Y` equals
`(ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided`. -/
theorem continuousMapRestrictStarAlgHom_ker {X : Type*} [TopologicalSpace X] (Y : Set X) :
    TwoSidedIdeal.ker (continuousMapRestrictStarAlgHom Y) =
      (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided := by
  ext f
  simp only [TwoSidedIdeal.mem_ker, Ideal.mem_toTwoSided, ContinuousMap.mem_idealOfSet,
    Set.mem_compl_iff, not_not, DFunLike.ext_iff, continuousMapRestrictStarAlgHom_apply,
    ContinuousMap.zero_apply, Subtype.forall]

/-- By the Tietze extension theorem, restriction from a compact Hausdorff space `X` to any
closed subset `Y` is surjective on complex continuous functions. -/
theorem continuousMapRestrictStarAlgHom_surjective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {Y : Set X} (hY : IsClosed Y) :
    Function.Surjective (continuousMapRestrictStarAlgHom Y) := by
  intro g
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hY g
  exact ⟨f, hf⟩

/-- Quotient $*$-isomorphism $C(X, \mathbb{C}) \mathbin{/} I_Y \simeq_* C(Y, \mathbb{C})$ for a
closed subset `Y` of a compact Hausdorff space `X`. -/
noncomputable def continuousMapQuotIdealOfSetEquiv {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (Y : Set X) (hY : IsClosed Y) :
    let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
      (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
        ContinuousMap.idealOfSet_closed ℂ Yᶜ
    C(X, ℂ) ⧸ (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided ≃⋆ₐ[ℂ] C(Y, ℂ) :=
  let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
    (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
      ContinuousMap.idealOfSet_closed ℂ Yᶜ
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
  let φ : C(X, ℂ) ⧸ (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided →⋆ₐ[ℂ] C(Y, ℂ) :=
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided
      (continuousMapRestrictStarAlgHom Y) fun f hf => by
      rw [← continuousMapRestrictStarAlgHom_ker] at hf
      exact (TwoSidedIdeal.mem_ker _).mp hf
  have hbij : Function.Bijective φ :=
    ⟨fun x y hxy => by
        obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective _ y
        rw [TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk,
          TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk] at hxy
        have hsub : a - b ∈ (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided := by
          rw [← continuousMapRestrictStarAlgHom_ker, TwoSidedIdeal.mem_ker, map_sub, hxy, sub_self]
        rw [← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
        exact hsub,
      fun g => by
        obtain ⟨f, rfl⟩ := continuousMapRestrictStarAlgHom_surjective hY g
        exact ⟨TwoSidedIdeal.Quotient.mk _ f,
          TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ _ _ f⟩⟩
  { toEquiv := Equiv.ofBijective φ hbij
    map_mul' := map_mul φ
    map_add' := map_add φ
    map_smul' := map_smul φ
    map_star' := map_star φ }

/-- Action of `continuousMapQuotIdealOfSetEquiv` on quotient classes. -/
@[simp]
theorem continuousMapQuotIdealOfSetEquiv_mk {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (Y : Set X) (hY : IsClosed Y) (f : C(X, ℂ)) :
    let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
      (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
        ContinuousMap.idealOfSet_closed ℂ Yᶜ
    continuousMapQuotIdealOfSetEquiv Y hY
      (TwoSidedIdeal.Quotient.mk (ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided f) =
      f.restrict Y := by
  let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
    (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
      ContinuousMap.idealOfSet_closed ℂ Yᶜ
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
  exact TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk _ (continuousMapRestrictStarAlgHom Y) _ f

/-- The quotient $*$-isomorphism `continuousMapQuotIdealOfSetEquiv Y hY` is an isometry. -/
theorem isometry_continuousMapQuotIdealOfSetEquiv {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (Y : Set X) (hY : IsClosed Y) :
    let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
      (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
        ContinuousMap.idealOfSet_closed ℂ Yᶜ
    let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
    Isometry (continuousMapQuotIdealOfSetEquiv Y hY) := by
  let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Yᶜ).toTwoSided : Set C(X, ℂ)) :=
    (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Yᶜ)).symm ▸
      ContinuousMap.idealOfSet_closed ℂ Yᶜ
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
  exact StarAlgEquiv.isometry (continuousMapQuotIdealOfSetEquiv Y hY)

end ClosedIdealCorrespondence

section SpectralRadiusAndCharacterizations

/-- In every commutative unital complex $C^*$-algebra `A`, the spectral radius of any element `a`
equals its `nnnorm` `‖a‖₊`. -/
theorem commCStarAlgebra_spectralRadius_eq_nnnorm {A : Type*} [CommCStarAlgebra A] (a : A) :
    spectralRadius ℂ a = ‖a‖₊ := by
  have hspec : spectralRadius ℂ a = spectralRadius ℂ (gelfandStarTransform A a) := by
    simp only [spectralRadius_eq_of_unital]
    change (⨆ k ∈ spectrum ℂ a, (‖k‖₊ : ℝ≥0∞)) =
      (⨆ k ∈ spectrum ℂ (WeakDual.gelfandTransform ℂ A a), (‖k‖₊ : ℝ≥0∞))
    rw [spectrum.gelfandTransform_eq]
  rw [hspec, continuousMap_spectralRadius_eq_norm (gelfandStarTransform A a),
    StarAlgEquiv.nnNorm_map (gelfandStarTransform A) a]

/-- Real-valued equality of the spectral radius and the norm in a commutative unital complex
$C^*$-algebra. -/
theorem commCStarAlgebra_toReal_spectralRadius_eq_norm {A : Type*} [CommCStarAlgebra A] (a : A) :
    (spectralRadius ℂ a).toReal = ‖a‖ := by
  rw [commCStarAlgebra_spectralRadius_eq_nnnorm a, ENNReal.coe_toReal, coe_nnNorm]

/-- The Gelfand spectral radius `gelfandRadius a` equals `‖a‖` in every commutative unital
complex $C^*$-algebra. -/
theorem commCStarAlgebra_gelfandRadius_eq_norm {A : Type*} [CommCStarAlgebra A] (a : A) :
    gelfandRadius a = ‖a‖ := by
  rw [← (spectralRadius_formula a).2.2.1, commCStarAlgebra_toReal_spectralRadius_eq_norm a]

/-- An element `a` of a unital complex $C^*$-algebra `A` is *positive* if `a = b * star b` for
some `b : A`. -/
def IsPositiveElement {A : Type*} [CStarAlgebra A] (a : A) : Prop :=
  ∃ b : A, a = b * star b

/-- Definitional unfolding of `IsPositiveElement`. -/
theorem isPositiveElement_def {A : Type*} [CStarAlgebra A] (a : A) :
    IsPositiveElement a ↔ ∃ b : A, a = b * star b :=
  Iff.rfl

/-- Characterization of `IsPositiveElement` for `simp` and `grind`. -/
@[simp, grind =]
theorem isPositiveElement_iff {A : Type*} [CStarAlgebra A] (a : A) :
    IsPositiveElement a ↔ ∃ b : A, a = b * star b :=
  Iff.rfl

/-- An element of a unital complex $C^*$-algebra is positive in the sense of `IsPositiveElement`
if and only if `0 ≤ a` in `CStarAlgebra.spectralOrder A`. -/
theorem isPositiveElement_iff_nonneg {A : Type*} [CStarAlgebra A] (a : A) :
    let _ := CStarAlgebra.spectralOrder A
    IsPositiveElement a ↔ 0 ≤ a := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.nonneg_iff_eq_mul_star_self.symm

/-- The spectrum of any self-adjoint element in a commutative unital complex $C^*$-algebra is
contained in $\mathbb{R}$. -/
theorem spectrum_subset_real_of_isSelfAdjoint {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) : spectrum ℂ a ⊆ Set.range ((↑) : ℝ → ℂ) := by
  intro z hz
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists] at hz
  rcases hz with ⟨φ, rfl⟩
  refine ⟨(φ a).re, ?_⟩
  have hconj : star (φ a) = φ a := by
    rw [← map_star, ha.star_eq]
  exact Complex.conj_eq_iff_re.mp hconj

/-- Every element in the spectrum of a self-adjoint element has zero imaginary part. -/
theorem mem_spectrum_im_eq_zero_of_isSelfAdjoint {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) {z : ℂ} (hz : z ∈ spectrum ℂ a) : z.im = 0 := by
  obtain ⟨r, rfl⟩ := spectrum_subset_real_of_isSelfAdjoint ha hz
  exact Complex.ofReal_im r

/-- The spectrum of any unitary element in a commutative unital complex $C^*$-algebra is
contained in the unit circle $S^1 \subseteq \mathbb{C}$. -/
theorem spectrum_subset_circle_of_unitary {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : a ∈ unitary A) : spectrum ℂ a ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro z hz
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists] at hz
  rcases hz with ⟨φ, rfl⟩
  have hmul : φ a * star (φ a) = 1 := by
    rw [← map_star, ← map_mul, (Unitary.mem_iff.mp ha).2, map_one]
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖φ a‖ ^ 2 = 1 := by
    calc
      ‖φ a‖ ^ 2 = ‖φ a‖ * ‖φ a‖ := sq _
      _ = ‖φ a‖ * ‖star (φ a)‖ := by rw [norm_star]
      _ = ‖φ a * star (φ a)‖ := (norm_mul _ _).symm
      _ = 1 := by rw [hmul, norm_one]
  nlinarith [norm_nonneg (φ a)]

/-- The spectrum of any star projection in a commutative unital complex $C^*$-algebra is
contained in $\{0, 1\}$. -/
theorem spectrum_subset_zero_one_of_isStarProjection {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : IsStarProjection a) : spectrum ℂ a ⊆ ({0, 1} : Set ℂ) := by
  intro z hz
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists] at hz
  rcases hz with ⟨φ, rfl⟩
  have hidem : φ a * φ a = φ a := by
    rw [← map_mul, ha.isIdempotentElem.eq]
  have hfac : φ a * (φ a - 1) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The spectrum of any positive element in a commutative unital complex $C^*$-algebra is
contained in $\mathbb{R}_{\ge 0}$. -/
theorem spectrum_subset_nonneg_real_of_isPositiveElement {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : IsPositiveElement a) : spectrum ℂ a ⊆ ((↑) : ℝ → ℂ) '' Set.Ici (0 : ℝ) := by
  rcases ha with ⟨b, rfl⟩
  intro z hz
  rw [WeakDual.CharacterSpace.mem_spectrum_iff_exists] at hz
  rcases hz with ⟨φ, rfl⟩
  refine ⟨Complex.normSq (φ b), Set.mem_Ici.mpr (Complex.normSq_nonneg _), ?_⟩
  rw [map_mul, map_star, RCLike.star_def, Complex.mul_conj]

/-- Every element in the spectrum of a positive element is a nonnegative real number. -/
theorem mem_spectrum_nonneg_of_isPositiveElement {A : Type*} [CommCStarAlgebra A] {a : A}
    (ha : IsPositiveElement a) {z : ℂ} (hz : z ∈ spectrum ℂ a) : z.im = 0 ∧ 0 ≤ z.re := by
  obtain ⟨r, hr, rfl⟩ := spectrum_subset_nonneg_real_of_isPositiveElement ha hz
  exact ⟨Complex.ofReal_im r, by simpa only [Complex.ofReal_re] using Set.mem_Ici.mp hr⟩

end SpectralRadiusAndCharacterizations

section Witnesses

/-- Concrete non-degenerate witness on `C(Circle, ℂ)` and `ℂ × ℂ`:
1. `evalKerHomeomorphMaximal Circle` separates distinct points of `Circle`.
2. `closedSetEquivClosedIdeal Circle` maps `{1}` to a nontrivial proper closed ideal of
   `C(Circle, ℂ)` whose quotient is isometrically $*$-isomorphic to `C(({1} : Set Circle), ℂ)`.
3. The coordinate inclusion `z ↦ z`, its real part `z + star z`, and `(z + 1) * star (z + 1)`
   realize non-constant unitary, self-adjoint, and positive elements in `C(Circle, ℂ)` satisfying
   the spectral inclusions and spectral-radius norm equality, while `(1, 0) : ℂ × ℂ` realizes a
   nontrivial star projection. -/
theorem circle_applications_witness :
    let u : C(Circle, ℂ) := ⟨((↑) : Circle → ℂ), continuous_subtype_val⟩
    let h : C(Circle, ℂ) := u + star u
    let q : C(Circle, ℂ) := (u + 1) * star (u + 1)
    let p : ℂ × ℂ := (1, 0)
    let Y : {S : Set Circle // IsClosed S} := ⟨{(1 : Circle)}, isClosed_singleton⟩
    let I : Ideal C(Circle, ℂ) := (closedSetEquivClosedIdeal Circle Y).1
    evalKerHomeomorphMaximal Circle 1 ≠ evalKerHomeomorphMaximal Circle (Circle.exp Real.pi) ∧
      evalKerHomeomorphMaximal Circle '' Y.1 = maximalZeroLocus I ∧
      maximalSpectrumHomeomorphCharacterSpace Circle (evalKerHomeomorphMaximal Circle 1) =
        evalHomeomorphCharacterSpace Circle 1 ∧
      (I ≠ ⊥ ∧ I ≠ ⊤ ∧ (closedSetEquivClosedIdeal Circle).symm
        (closedSetEquivClosedIdeal Circle Y) = Y ∧
        (let _ : IsClosed ((ContinuousMap.idealOfSet ℂ Y.1ᶜ).toTwoSided : Set C(Circle, ℂ)) :=
          (Ideal.coe_toTwoSided (ContinuousMap.idealOfSet ℂ Y.1ᶜ)).symm ▸
            ContinuousMap.idealOfSet_closed ℂ Y.1ᶜ
        let _ : CompactSpace Y.1 := isCompact_iff_compactSpace.mp Y.2.isCompact
        Isometry (continuousMapQuotIdealOfSetEquiv Y.1 Y.2))) ∧
      (u ∈ unitary C(Circle, ℂ) ∧ u 1 ≠ u (Circle.exp Real.pi) ∧
        gelfandRadius u = 1 ∧ ‖u‖ = 1 ∧ spectrum ℂ u ⊆ Metric.sphere (0 : ℂ) 1) ∧
      (IsSelfAdjoint h ∧ h 1 ≠ h (Circle.exp Real.pi) ∧
        spectrum ℂ h ⊆ Set.range ((↑) : ℝ → ℂ)) ∧
      (IsPositiveElement q ∧ q 1 ≠ q (Circle.exp Real.pi) ∧
        spectrum ℂ q ⊆ ((↑) : ℝ → ℂ) '' Set.Ici (0 : ℝ)) ∧
      (IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 ∧
        (spectralRadius ℂ p).toReal = 1 ∧ ‖p‖ = 1 ∧ spectrum ℂ p ⊆ ({0, 1} : Set ℂ)) := by
  intro u h q p Y I
  have hu1 : u 1 = 1 := rfl
  have hupi : u (Circle.exp Real.pi) = -1 := by
    change (Circle.exp Real.pi : ℂ) = -1
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hu_mem : u ∈ unitary C(Circle, ℂ) := by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · ext z
      change star (z : ℂ) * (z : ℂ) = 1
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    · ext z
      change (z : ℂ) * star (z : ℂ) = 1
      rw [RCLike.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hsep_u : u 1 ≠ u (Circle.exp Real.pi) := by
    rw [hu1, hupi]
    norm_num
  have hh_sa : IsSelfAdjoint h := by
    simp [h, IsSelfAdjoint, add_comm]
  have hh1 : h 1 = 2 := by
    change u 1 + star (u 1) = 2
    rw [hu1, star_one]
    norm_num
  have hhpi : h (Circle.exp Real.pi) = -2 := by
    change u (Circle.exp Real.pi) + star (u (Circle.exp Real.pi)) = -2
    rw [hupi, star_neg, star_one]
    norm_num
  have hsep_h : h 1 ≠ h (Circle.exp Real.pi) := by
    rw [hh1, hhpi]
    norm_num
  have hq_pos : IsPositiveElement q := ⟨u + 1, rfl⟩
  have hq1 : q 1 = 4 := by
    change (u 1 + 1) * star (u 1 + 1) = 4
    rw [hu1]
    norm_num
  have hqpi : q (Circle.exp Real.pi) = 0 := by
    change (u (Circle.exp Real.pi) + 1) * star (u (Circle.exp Real.pi) + 1) = 0
    rw [hupi]
    norm_num
  have hsep_q : q 1 ≠ q (Circle.exp Real.pi) := by
    rw [hq1, hqpi]
    norm_num
  have hp_proj : IsStarProjection p := ⟨by ext <;> simp [p], by ext <;> simp [p]⟩
  have hp_norm : ‖p‖ = 1 := by
    simp [p, Prod.norm_def]
  have hu_norm : ‖u‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le u zero_le_one).mpr fun z => ?_) ?_
    · exact (Circle.norm_coe z).le
    · simpa [hu1] using u.norm_coe_le_norm 1
  refine ⟨fun heq => Circle.exp_pi_ne_one ((evalKerHomeomorphMaximal Circle).injective heq).symm,
    evalKerHomeomorphMaximal_image_closed Y.2,
    by simp [maximalSpectrumHomeomorphCharacterSpace],
    ⟨?_, ?_, (closedSetEquivClosedIdeal Circle).left_inv Y,
      isometry_continuousMapQuotIdealOfSetEquiv Y.1 Y.2⟩,
    ⟨hu_mem, hsep_u, (commCStarAlgebra_gelfandRadius_eq_norm u).trans hu_norm, hu_norm,
      spectrum_subset_circle_of_unitary hu_mem⟩,
    ⟨hh_sa, hsep_h, spectrum_subset_real_of_isSelfAdjoint hh_sa⟩,
    ⟨hq_pos, hsep_q, spectrum_subset_nonneg_real_of_isPositiveElement hq_pos⟩,
    ⟨hp_proj, by simp [p], by simp [p],
      (commCStarAlgebra_toReal_spectralRadius_eq_norm p).trans hp_norm, hp_norm,
      spectrum_subset_zero_one_of_isStarProjection hp_proj⟩⟩
  · intro hbot
    have hmem : u - 1 ∈ I := by
      simp only [I, closedSetEquivClosedIdeal_apply, ContinuousMap.mem_idealOfSet,
        Set.mem_compl_iff, not_not, Set.mem_singleton_iff, forall_eq, Y,
        ContinuousMap.sub_apply, ContinuousMap.one_apply, hu1, sub_self]
    rw [hbot, Ideal.mem_bot] at hmem
    have hev := congrArg (fun f : C(Circle, ℂ) => f (Circle.exp Real.pi)) hmem
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
      hupi] at hev
    norm_num at hev
  · intro htop
    have hmem : (1 : C(Circle, ℂ)) ∈ I := htop ▸ Submodule.mem_top
    simp only [I, closedSetEquivClosedIdeal_apply, ContinuousMap.mem_idealOfSet,
      Set.mem_compl_iff, not_not, Set.mem_singleton_iff, forall_eq,
      ContinuousMap.one_apply, one_ne_zero, Y] at hmem

end Witnesses

end Papers.arxiv_2409_15681
