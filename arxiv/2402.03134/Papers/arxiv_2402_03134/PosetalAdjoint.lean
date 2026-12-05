module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, Martín Hötzel Escardó,
   Ayberk Tosun, "The Patch Topology in Univalent Foundations", arXiv:2402.03134,
   https://arxiv.org/abs/2402.03134, DOI: https://doi.org/10.1017/S0960129525000088. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03134.SpectralAndStone
public import Mathlib.Order.Heyting.Basic

import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.CompleteLattice.Basic

/-!
# Predicative Posetal Adjoint Functor Theorem, Heyting Implication, and Perfect Maps

Formalization of Section 5 of Igor Arrieta, Martín Hötzel Escardó, and Ayberk Tosun,
*The Patch Topology in Univalent Foundations*
(`patch-locale-full.tex`, `arXiv:2402.03134`).

Covers the unspecified-small-basis version of the predicative posetal Adjoint Functor Theorem,
Heyting implication on small-based and spectral `SmallJoinFrame`s, right adjoints of
`SmallFrameHom`s, perfect frame homomorphisms (`Order.SmallFrameHom.IsPerfect`), preservation of
`SmallWayBelow`, spectrality of perfect maps, the equivalence `IsPerfect ↔ IsSpectralMap` when the
domain frame is spectral, and a counterexample showing that the spectrality hypothesis on the
domain frame cannot be weakened to merely having a small basis.

## Main declarations

* `Papers.arxiv_2402_03134.posetalAdjointFunctorTheorem_nonempty`,
  `Papers.arxiv_2402_03134.posetalAdjointFunctorTheorem_nonempty_basis`: unspecified-basis
  versions of the predicative posetal Adjoint Functor Theorem.
* `Papers.arxiv_2402_03134.himpOfNonempty`, `Papers.arxiv_2402_03134.spectralHimp`,
  `Papers.arxiv_2402_03134.spectralHeytingAlgebra`: Heyting implication from an unspecified
  small basis and on any spectral `SmallJoinFrame`.
* `Papers.arxiv_2402_03134.rightAdjointOfNonempty`: right adjoint of a `SmallFrameHom` out of a
  frame with an unspecified small basis.
* `Papers.arxiv_2402_03134.isPerfect_iff_of_nonempty`: basis-independent characterization of
  `Order.SmallFrameHom.IsPerfect`.
* `Papers.arxiv_2402_03134.isSpectralMap_of_isPerfect`: every perfect `SmallFrameHom` is
  spectral.
* `Papers.arxiv_2402_03134.isPerfect_iff_isSpectralMap`: sharp equivalence between perfect and
  spectral maps out of a spectral frame.
* `Papers.arxiv_2402_03134.not_isPerfect_iff_isSpectralMap_of_smallBasis`: counterexample on
  `ULift.{1} ℝ≥0∞` showing that `IsPerfect ↔ IsSpectralMap` fails in general when the domain
  frame only has a small basis.

## Source correspondence

* `patch-locale-full.tex`:
  * `thm:aft`: `posetalAdjointFunctorTheorem_nonempty`,
    `posetalAdjointFunctorTheorem_nonempty_basis`.
  * `defn:heyting-implication`: `himpOfNonempty`, `spectralHimp`, `spectralHeytingAlgebra`.
  * `defn:perfect-map`: `Order.SmallFrameHom.IsPerfect`, `isPerfect_iff_of_nonempty`.
  * `prop:perfect-resp-way-below`: `Order.SmallFrameHom.IsPerfect.map_smallWayBelow` (imported).
  * `cor:perfect-maps-are-spectral`: `isSpectralMap_of_isPerfect`.
  * `lem:perfect-iff-spectral`: `isPerfect_iff_isSpectralMap` (repaired with `IsSmallSpectral` on
    the domain frame; see `## Formalization Notes` in `Papers/arxiv_2402_03134/README.md`).

## Formalization notes

* `lem:perfect-iff-spectral` in `patch-locale-full.tex`
  (`arXiv:2402.03134`) states `IsPerfect ↔ IsSpectralMap` assuming only that the target locale
  has a small basis, whereas its proof appeals to `prop:spectral-yoneda`. We provide the repaired
  statement `isPerfect_iff_isSpectralMap` assuming `IsSmallSpectral` on the source frame (`K`),
  together with the counterexample `not_isPerfect_iff_isSpectralMap_of_smallBasis` on
  `ULift.{1} ℝ≥0∞`.
-/

public section

universe u v₁ v₂ w

namespace Order

section Adjoint

variable {K : Type v₁} {L : Type v₂}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]

/-- Predicative posetal Adjoint Functor Theorem for `SmallJoinFrame`s with a small intensional
basis. -/
theorem SmallJoinFrame.posetalAdjointFunctorTheorem
    (B : SmallIntensionalBasis.{v₁, w} K) {h : K → L} (hmono : Monotone h) :
    (∃ g : L → K, GaloisConnection h g) ↔
      (∀ {I : Type w} (f : I → K), h (famSup f) = famSup (fun i ↦ h (f i))) := by
  refine ⟨fun ⟨g, hgc⟩ _ f ↦ SmallJoinFrame.map_famSup_of_galoisConnection hgc f, fun hsup ↦ ?_⟩
  refine ⟨fun y ↦ famSup (fun j : {i : B.index // h (B.elem i) ≤ y} ↦ B.elem j.1), fun x y ↦ ?_⟩
  refine ⟨fun hxy ↦ ?_, fun hxg ↦ ?_⟩
  · rw [B.cover_eq x]
    refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
    have hj : h (B.elem (B.coverMap x j)) ≤ y :=
      (hmono ((SmallJoinFrame.le_famSup (fun k ↦ B.elem (B.coverMap x k)) j).trans
        (B.cover_eq x).ge)).trans hxy
    exact SmallJoinFrame.le_famSup
      (fun p : {i : B.index // h (B.elem i) ≤ y} ↦ B.elem p.1) ⟨B.coverMap x j, hj⟩
  · calc h x ≤ h (famSup (fun p : {i : B.index // h (B.elem i) ≤ y} ↦ B.elem p.1)) := hmono hxg
      _ = famSup (fun p : {i : B.index // h (B.elem i) ≤ y} ↦ h (B.elem p.1)) := hsup _
      _ ≤ y := SmallJoinFrame.famSup_le _ fun p ↦ p.2

/-- Heyting implication on a `SmallJoinFrame` with a small intensional basis `B`. -/
@[expose]
noncomputable def SmallJoinFrame.himp (B : SmallIntensionalBasis.{v₁, w} K) (a b : K) : K :=
  famSup (fun j : {i : B.index // B.elem i ⊓ a ≤ b} ↦ B.elem j.1)

/-- Adjunction characterization `x ≤ SmallJoinFrame.himp B a b ↔ x ⊓ a ≤ b`. -/
theorem SmallJoinFrame.le_himp_iff (B : SmallIntensionalBasis.{v₁, w} K) {x a b : K} :
    x ≤ SmallJoinFrame.himp B a b ↔ x ⊓ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x ⊓ a ≤ SmallJoinFrame.himp B a b ⊓ a := inf_le_inf_right a h
      _ = famSup (fun j : {i : B.index // B.elem i ⊓ a ≤ b} ↦ B.elem j.1 ⊓ a) :=
          SmallJoinFrame.famSup_inf_eq _ a
      _ ≤ b := SmallJoinFrame.famSup_le _ fun j ↦ j.2
  · rw [B.cover_eq x]
    refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
    have hj : B.elem (B.coverMap x j) ⊓ a ≤ b :=
      (inf_le_inf_right a
        ((SmallJoinFrame.le_famSup (fun k ↦ B.elem (B.coverMap x k)) j).trans
          (B.cover_eq x).ge)).trans h
    exact SmallJoinFrame.le_famSup
      (fun p : {i : B.index // B.elem i ⊓ a ≤ b} ↦ B.elem p.1) ⟨B.coverMap x j, hj⟩

/-- Basis-independence of `SmallJoinFrame.himp`. -/
theorem SmallJoinFrame.himp_eq_himp (B₁ B₂ : SmallIntensionalBasis.{v₁, w} K) (a b : K) :
    SmallJoinFrame.himp B₁ a b = SmallJoinFrame.himp B₂ a b :=
  le_antisymm
    ((SmallJoinFrame.le_himp_iff B₂).mpr ((SmallJoinFrame.le_himp_iff B₁).mp le_rfl))
    ((SmallJoinFrame.le_himp_iff B₁).mpr ((SmallJoinFrame.le_himp_iff B₂).mp le_rfl))

/-- `HeytingAlgebra` structure induced by a small intensional basis `B`. -/
@[expose, instance_reducible]
noncomputable def SmallJoinFrame.toHeytingAlgebra (B : SmallIntensionalBasis.{v₁, w} K) :
    HeytingAlgebra K where
  himp := SmallJoinFrame.himp B
  le_himp_iff _ _ _ := SmallJoinFrame.le_himp_iff B
  compl a := SmallJoinFrame.himp B a ⊥
  himp_bot _ := rfl

/-- Right adjoint of a `SmallFrameHom` using a small intensional basis `B` on the domain. -/
@[expose]
noncomputable def SmallFrameHom.rightAdjoint (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (y : L) : K :=
  famSup (fun j : {i : B.index // f (B.elem i) ≤ y} ↦ B.elem j.1)

/-- Galois connection `(f, f.rightAdjoint B)`. -/
theorem SmallFrameHom.gc (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    GaloisConnection f (f.rightAdjoint B) := by
  intro x y
  refine ⟨fun hxy ↦ ?_, fun hxg ↦ ?_⟩
  · rw [B.cover_eq x]
    refine SmallJoinFrame.famSup_le _ fun j ↦ ?_
    have hj : f (B.elem (B.coverMap x j)) ≤ y :=
      (f.monotone ((SmallJoinFrame.le_famSup (fun k ↦ B.elem (B.coverMap x k)) j).trans
        (B.cover_eq x).ge)).trans hxy
    exact SmallJoinFrame.le_famSup
      (fun p : {i : B.index // f (B.elem i) ≤ y} ↦ B.elem p.1) ⟨B.coverMap x j, hj⟩
  · calc f x ≤ f (f.rightAdjoint B y) := f.monotone hxg
      _ = famSup (fun p : {i : B.index // f (B.elem i) ≤ y} ↦ f (B.elem p.1)) := f.map_famSup _
      _ ≤ y := SmallJoinFrame.famSup_le _ fun p ↦ p.2

/-- Adjunction equivalence `x ≤ f.rightAdjoint B y ↔ f x ≤ y`. -/
theorem SmallFrameHom.le_rightAdjoint_iff (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) {x : K} {y : L} :
    x ≤ f.rightAdjoint B y ↔ f x ≤ y :=
  (f.gc B x y).symm

/-- Counit inequality `f (f.rightAdjoint B y) ≤ y`. -/
theorem SmallFrameHom.apply_rightAdjoint_le (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (y : L) :
    f (f.rightAdjoint B y) ≤ y :=
  (f.le_rightAdjoint_iff B).mp le_rfl

/-- Basis-independence of `SmallFrameHom.rightAdjoint`. -/
theorem SmallFrameHom.rightAdjoint_eq_rightAdjoint
    (B₁ B₂ : SmallIntensionalBasis.{v₁, w} K) (f : SmallFrameHom.{v₁, v₂, w} K L) (y : L) :
    f.rightAdjoint B₁ y = f.rightAdjoint B₂ y :=
  le_antisymm
    ((f.le_rightAdjoint_iff B₂).mpr (f.apply_rightAdjoint_le B₁ y))
    ((f.le_rightAdjoint_iff B₁).mpr (f.apply_rightAdjoint_le B₂ y))

/-- Right adjoints preserve binary meets. -/
theorem SmallFrameHom.rightAdjoint_inf (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (y₁ y₂ : L) :
    f.rightAdjoint B (y₁ ⊓ y₂) = f.rightAdjoint B y₁ ⊓ f.rightAdjoint B y₂ :=
  (f.gc B).u_inf

/-- A `SmallFrameHom` is perfect if it has a right adjoint preserving small-directed joins. -/
@[expose]
def SmallFrameHom.IsPerfect (f : SmallFrameHom.{v₁, v₂, w} K L) : Prop :=
  ∃ g : L → K, GaloisConnection f g ∧
    ∀ ⦃I : Type w⦄ (d : I → L), IsSmallDirected d → g (famSup d) = famSup (fun i ↦ g (d i))

/-- Characterization of `IsPerfect` using a small intensional basis `B`. -/
theorem SmallFrameHom.isPerfect_iff_of_basis (B : SmallIntensionalBasis.{v₁, w} K)
    {f : SmallFrameHom.{v₁, v₂, w} K L} :
    f.IsPerfect ↔
      ∀ {I : Type w} (d : I → L), IsSmallDirected d →
        f.rightAdjoint B (famSup d) = famSup (fun i ↦ f.rightAdjoint B (d i)) := by
  refine ⟨fun ⟨g, hgc, hdir⟩ _ d hd ↦ ?_,
    fun hdir ↦ ⟨f.rightAdjoint B, f.gc B, fun _ d hd ↦ hdir d hd⟩⟩
  have hge : g = f.rightAdjoint B := funext fun y ↦
    le_antisymm ((f.le_rightAdjoint_iff B).mpr (hgc.l_u_le y))
      ((hgc _ _).mp (f.apply_rightAdjoint_le B y))
  rw [← hge]
  exact hdir d hd

/-- Perfect `SmallFrameHom`s preserve `SmallWayBelow`. -/
theorem SmallFrameHom.IsPerfect.map_smallWayBelow {f : SmallFrameHom.{v₁, v₂, w} K L}
    (hf : f.IsPerfect) {u v' : K} (h : SmallWayBelow.{v₁, w} u v') :
    SmallWayBelow.{v₂, w} (f u) (f v') := by
  obtain ⟨g, hgc, hdir⟩ := hf
  intro I d hd hle
  have hv : v' ≤ g (famSup d) := (hgc _ _).mp hle
  rw [hdir d hd] at hv
  obtain ⟨i, hi⟩ := h (fun j ↦ g (d j)) (hd.comp_mono hgc.monotone_u) hv
  exact ⟨i, (hgc _ _).mpr hi⟩

/-- Perfect `SmallFrameHom`s preserve `IsSmallCompact`. -/
theorem SmallFrameHom.IsPerfect.map_isSmallCompact {f : SmallFrameHom.{v₁, v₂, w} K L}
    (hf : f.IsPerfect) {k : K} (hk : IsSmallCompact.{v₁, w} k) :
    IsSmallCompact.{v₂, w} (f k) :=
  hf.map_smallWayBelow hk

end Adjoint

end Order

namespace Papers.arxiv_2402_03134

open Order

section PosetalAdjoint

variable {K : Type v₁} {L : Type v₂}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]

/-- Unspecified-small-basis version of the predicative posetal Adjoint Functor Theorem: a monotone
map `h : K → L` out of a `SmallJoinFrame` admitting an unspecified `SmallIntensionalBasis` has a
right adjoint if and only if it preserves `Type w`-indexed joins. -/
theorem posetalAdjointFunctorTheorem_nonempty
    (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K)) {h : K → L} (hmono : Monotone h) :
    (∃ g : L → K, GaloisConnection h g) ↔
      (∀ {I : Type w} (f : I → K), h (famSup f) = famSup (fun i ↦ h (f i))) := by
  obtain ⟨B⟩ := hB
  exact SmallJoinFrame.posetalAdjointFunctorTheorem B hmono

/-- Unspecified-extensional-basis version of the predicative posetal Adjoint Functor Theorem. -/
theorem posetalAdjointFunctorTheorem_nonempty_basis
    (hB : Nonempty (SmallBasis.{v₁, w} K)) {h : K → L} (hmono : Monotone h) :
    (∃ g : L → K, GaloisConnection h g) ↔
      (∀ {I : Type w} (f : I → K), h (famSup f) = famSup (fun i ↦ h (f i))) :=
  posetalAdjointFunctorTheorem_nonempty ⟨hB.some.toSmallIntensionalBasis⟩ hmono

/-- Heyting implication on a `SmallJoinFrame` admitting an unspecified small basis. Because
Heyting implication is characterized by an adjunction, its value is independent of the chosen
basis representative. -/
noncomputable def himpOfNonempty (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (a b : K) : K :=
  SmallJoinFrame.himp (Classical.choice hB) a b

/-- Definitional formula for `himpOfNonempty`. -/
lemma himpOfNonempty_def (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K)) (a b : K) :
    himpOfNonempty hB a b = SmallJoinFrame.himp (Classical.choice hB) a b := by
  rw [himpOfNonempty]

/-- `himpOfNonempty` agrees with `SmallJoinFrame.himp B` for any basis `B`. -/
theorem himpOfNonempty_eq (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (B : SmallIntensionalBasis.{v₁, w} K) (a b : K) :
    himpOfNonempty hB a b = SmallJoinFrame.himp B a b :=
  SmallJoinFrame.himp_eq_himp (Classical.choice hB) B a b

/-- Adjunction characterization `x ≤ himpOfNonempty hB a b ↔ x ⊓ a ≤ b`. -/
theorem le_himpOfNonempty_iff (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K)) {x a b : K} :
    x ≤ himpOfNonempty hB a b ↔ x ⊓ a ≤ b :=
  SmallJoinFrame.le_himp_iff (Classical.choice hB)

/-- Canonical Heyting implication on a spectral `SmallJoinFrame` using its canonical small basis
of compact opens (`IsSmallSpectral.toSmallBasis`). -/
noncomputable def spectralHimp {A : Type v₁} [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
    (a b : A) : A :=
  SmallJoinFrame.himp (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis a b

/-- Definitional formula for `spectralHimp`. -/
lemma spectralHimp_def {A : Type v₁} [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
    (a b : A) :
    spectralHimp a b =
      SmallJoinFrame.himp (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis a b := by
  rw [spectralHimp]

/-- Adjunction characterization of `spectralHimp`. -/
theorem le_spectralHimp_iff {A : Type v₁} [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
    {x a b : A} :
    x ≤ spectralHimp a b ↔ x ⊓ a ≤ b :=
  SmallJoinFrame.le_himp_iff _

/-- `spectralHimp` agrees with `SmallJoinFrame.himp B` for any small basis `B`. -/
theorem spectralHimp_eq_himp {A : Type v₁} [SmallJoinFrame.{v₁, w} A] [IsSmallSpectral.{v₁, w} A]
    (B : SmallIntensionalBasis.{v₁, w} A) (a b : A) :
    spectralHimp a b = SmallJoinFrame.himp B a b :=
  SmallJoinFrame.himp_eq_himp _ B a b

/-- `HeytingAlgebra` structure on any spectral `SmallJoinFrame` (exposed as a `def` rather than a
global instance). -/
@[instance_reducible]
noncomputable def spectralHeytingAlgebra {A : Type v₁} [SmallJoinFrame.{v₁, w} A]
    [IsSmallSpectral.{v₁, w} A] : HeytingAlgebra A :=
  SmallJoinFrame.toHeytingAlgebra (IsSmallSpectral.toSmallBasis (L := A)).toSmallIntensionalBasis

/-- Right adjoint of a `SmallFrameHom` when the domain frame admits an unspecified small basis.
Because right adjoints are unique, the map does not depend on the chosen representative basis. -/
noncomputable def rightAdjointOfNonempty (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (f : SmallFrameHom.{v₁, v₂, w} K L) : L → K :=
  f.rightAdjoint (Classical.choice hB)

/-- Definitional formula for `rightAdjointOfNonempty`. -/
lemma rightAdjointOfNonempty_def (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    rightAdjointOfNonempty hB f = f.rightAdjoint (Classical.choice hB) := by
  rw [rightAdjointOfNonempty]

/-- `rightAdjointOfNonempty` agrees with `f.rightAdjoint B` for any basis `B`. -/
theorem rightAdjointOfNonempty_eq (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (B : SmallIntensionalBasis.{v₁, w} K) (f : SmallFrameHom.{v₁, v₂, w} K L) (y : L) :
    rightAdjointOfNonempty hB f y = f.rightAdjoint B y :=
  SmallFrameHom.rightAdjoint_eq_rightAdjoint (Classical.choice hB) B f y

/-- Galois connection `(f, rightAdjointOfNonempty hB f)`. -/
theorem gc_of_nonempty (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    GaloisConnection f (rightAdjointOfNonempty hB f) :=
  f.gc (Classical.choice hB)

/-- Perfectness of `f` characterized via `rightAdjointOfNonempty`. -/
theorem isPerfect_iff_of_nonempty (hB : Nonempty (SmallIntensionalBasis.{v₁, w} K))
    {f : SmallFrameHom.{v₁, v₂, w} K L} :
    f.IsPerfect ↔
      ∀ {I : Type w} (d : I → L), IsSmallDirected d →
        rightAdjointOfNonempty hB f (famSup d) =
          famSup (fun i ↦ rightAdjointOfNonempty hB f (d i)) :=
  SmallFrameHom.isPerfect_iff_of_basis (Classical.choice hB)

/-- Every perfect `SmallFrameHom` is spectral. -/
theorem isSpectralMap_of_isPerfect {f : SmallFrameHom.{v₁, v₂, w} K L} (hf : f.IsPerfect) :
    IsSpectralMap.{v₁, v₂, w} f :=
  isSpectralMap_iff.mpr fun _ hk ↦ hf.map_isSmallCompact hk

/-- A `SmallFrameHom` out of a spectral `SmallJoinFrame` is perfect if and only if it is
spectral. -/
theorem isPerfect_iff_isSpectralMap [IsSmallSpectral.{v₁, w} K]
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    f.IsPerfect ↔ IsSpectralMap.{v₁, v₂, w} f := by
  refine ⟨isSpectralMap_of_isPerfect, fun hf ↦ ?_⟩
  rw [isSpectralMap_iff] at hf
  let B := (IsSmallSpectral.toSmallBasis (L := K)).toSmallIntensionalBasis
  refine (SmallFrameHom.isPerfect_iff_of_basis B).mpr fun {I} d hd ↦ le_antisymm ?_ ?_
  · rw [IsSmallSpectral.le_iff_forall_compact]
    intro k hk hkle
    have hfk : f k ≤ famSup d := (f.le_rightAdjoint_iff B).mp hkle
    obtain ⟨i, hi⟩ := (hf hk) d hd hfk
    exact SmallJoinFrame.le_famSup_of_le (fun j ↦ f.rightAdjoint B (d j)) i
      ((f.le_rightAdjoint_iff B).mpr hi)
  · exact SmallJoinFrame.famSup_le _ fun i ↦
      (f.gc B).monotone_u (SmallJoinFrame.le_famSup d i)

end PosetalAdjoint

section ErrataCounterexample

open scoped ENNReal

private noncomputable def flatENNReal (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x ≤ 1 then x else if x ≤ 2 then 1 else x - 1

private lemma flatENNReal_zero : flatENNReal 0 = 0 := by
  simp [flatENNReal]

private lemma flatENNReal_top : flatENNReal ⊤ = ⊤ := by
  simp [flatENNReal]

private lemma one_le_sub_one_of_two_le {x : ℝ≥0∞} (hx : 2 ≤ x) : 1 ≤ x - 1 := by
  refine ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top ?_
  simpa [one_add_one_eq_two] using hx

private lemma flatENNReal_mono : Monotone flatENNReal := by
  intro x y hxy
  unfold flatENNReal
  by_cases hx1 : x ≤ 1
  · by_cases hy1 : y ≤ 1
    · simp [hx1, hy1, hxy]
    · by_cases hy2 : y ≤ 2
      · simp [hx1, hy1, hy2]
      · simp [hx1, hy1, hy2, hx1.trans (one_le_sub_one_of_two_le (le_of_not_ge hy2))]
  · by_cases hx2 : x ≤ 2
    · have hy1 : ¬ y ≤ 1 := fun hy1 ↦ hx1 (hxy.trans hy1)
      by_cases hy2 : y ≤ 2
      · simp [hx1, hx2, hy1, hy2]
      · simp [hx1, hx2, hy1, hy2, one_le_sub_one_of_two_le (le_of_not_ge hy2)]
    · have hy1 : ¬ y ≤ 1 := fun hy1 ↦ hx1 (hxy.trans hy1)
      have hy2 : ¬ y ≤ 2 := fun hy2 ↦ hx2 (hxy.trans hy2)
      simp [hx1, hx2, hy1, hy2, tsub_le_tsub_right hxy 1]

private lemma flatENNReal_ge_one_of_one_lt {x : ℝ≥0∞} (hx : 1 < x) : 1 ≤ flatENNReal x := by
  unfold flatENNReal
  have hx1 : ¬ x ≤ 1 := not_le_of_gt hx
  by_cases hx2 : x ≤ 2
  · simp [hx1, hx2]
  · simp [hx1, hx2, one_le_sub_one_of_two_le (le_of_not_ge hx2)]

private lemma ennreal_lt_sub_of_add_lt {a b c : ℝ≥0∞} (h : a + b < c) :
    a < c - b := by
  by_contra! hle
  have hle' : c ≤ a + b := tsub_le_iff_right.mp hle
  exact not_le_of_gt h hle'

private lemma flatENNReal_iSup {I : Type 0} (g : I → ℝ≥0∞) :
    flatENNReal (⨆ i, g i) = ⨆ i, flatENNReal (g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ flatENNReal_mono (le_iSup g i))
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [flatENNReal_zero]
  · set s := ⨆ i, g i
    set M := ⨆ i, flatENNReal (g i)
    by_cases hs1 : s ≤ 1
    · rw [show flatENNReal s = s by simp [flatENNReal, hs1]]
      refine iSup_le fun i ↦ ?_
      have hgi1 : g i ≤ 1 := (le_iSup g i).trans hs1
      have hfi : flatENNReal (g i) = g i := by simp [flatENNReal, hgi1]
      exact hfi ▸ le_iSup (fun j ↦ flatENNReal (g j)) i
    · by_cases hs2 : s ≤ 2
      · rw [show flatENNReal s = 1 by simp [flatENNReal, hs1, hs2]]
        by_contra! hM
        have h1s : 1 < s := lt_of_not_ge hs1
        have hMs : M < s := hM.trans h1s
        obtain ⟨i, hi⟩ := lt_iSup_iff.mp hMs
        have hgi1 : g i ≤ 1 := by
          by_contra! hgi
          exact (not_le_of_gt hM)
            ((flatENNReal_ge_one_of_one_lt hgi).trans (le_iSup (fun j ↦ flatENNReal (g j)) i))
        have hfi : flatENNReal (g i) = g i := by simp [flatENNReal, hgi1]
        exact (not_le_of_gt hi) (hfi ▸ le_iSup (fun j ↦ flatENNReal (g j)) i)
      · rw [show flatENNReal s = s - 1 by simp [flatENNReal, hs1, hs2]]
        by_contra! hM
        have h2s : 2 < s := lt_of_not_ge hs2
        have hMs : M + 1 < s := by
          have hM' : M < s - 1 := hM
          exact (ENNReal.add_lt_add_right ENNReal.one_ne_top hM').trans_le
            (tsub_add_cancel_of_le ((by norm_num : (1 : ℝ≥0∞) < 2).trans h2s).le).le
        have hmax : max (M + 1) 2 < s := max_lt hMs h2s
        obtain ⟨i, hi⟩ := lt_iSup_iff.mp hmax
        have h2gi : 2 < g i := (le_max_right _ _).trans_lt hi
        have hM1gi : M + 1 < g i := (le_max_left _ _).trans_lt hi
        have hgi1 : ¬ g i ≤ 1 := not_le_of_gt ((by norm_num : (1 : ℝ≥0∞) < 2).trans h2gi)
        have hgi2 : ¬ g i ≤ 2 := not_le_of_gt h2gi
        have hfi : flatENNReal (g i) = g i - 1 := by simp [flatENNReal, hgi1, hgi2]
        have hMlt : M < flatENNReal (g i) := by
          rw [hfi]
          exact ennreal_lt_sub_of_add_lt hM1gi
        exact (not_le_of_gt hMlt) (le_iSup (fun j ↦ flatENNReal (g j)) i)

private lemma exists_inv_succ_lt_of_pos {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ < ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  rcases n with _ | n
  · simp at hn
  · exact ⟨n, by simpa [Nat.cast_succ] using hn⟩

private lemma isSmallCompact_ulift_ennreal_iff
    {k : @ULift.{1, 0} ℝ≥0∞} :
    @IsSmallCompact (ULift.{1, 0} ℝ≥0∞)
      (@SmallJoinFrame.instULift ℝ≥0∞ (SmallJoinFrame.ofFrame.{0, 0} ℝ≥0∞)) k ↔ k = ⊥ := by
  let _ : SmallJoinFrame.{0, 0} ℝ≥0∞ := SmallJoinFrame.ofFrame.{0, 0} ℝ≥0∞
  refine ⟨fun hk ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < k.down := pos_iff_ne_zero.mpr fun h0 ↦
    hne (ULift.ext h0)
  by_cases htop : k.down = ⊤
  · let d : ℕ → ULift.{1, 0} ℝ≥0∞ := fun n ↦ ⟨(n : ℝ≥0∞)⟩
    have hdir : IsSmallDirected d := ⟨⟨0⟩, fun a b ↦ ⟨max a b, by simp [d], by simp [d]⟩⟩
    have hle : k ≤ famSup d := by
      rw [SmallJoinFrame.ulift_down_le_iff, htop]
      change ⊤ ≤ ⨆ n : ℕ, (n : ℝ≥0∞)
      rw [ENNReal.iSup_natCast]
    obtain ⟨n, hn⟩ := hk d hdir hle
    have hlt : (n : ℝ≥0∞) < ⊤ := ENNReal.natCast_lt_top n
    exact (not_le_of_gt hlt) (htop ▸ hn)
  · let d : ℕ → ULift.{1, 0} ℝ≥0∞ := fun n ↦ ⟨k.down - ((n : ℝ≥0∞) + 1)⁻¹⟩
    have hdir : IsSmallDirected d := ⟨⟨0⟩, fun a b ↦ by
      refine ⟨max a b, ?_, ?_⟩
      · exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr
          (add_le_add_left (Nat.cast_le.mpr (le_max_left a b)) 1)) _
      · exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr
          (add_le_add_left (Nat.cast_le.mpr (le_max_right a b)) 1)) _⟩
    have hsup : ⨆ n : ℕ, (k.down - ((n : ℝ≥0∞) + 1)⁻¹) = k.down := by
      refine le_antisymm (iSup_le fun _ ↦ tsub_le_self) ?_
      by_contra! hlt
      set s := ⨆ n : ℕ, (k.down - ((n : ℝ≥0∞) + 1)⁻¹)
      have hdiff : 0 < k.down - s := tsub_pos_of_lt hlt
      obtain ⟨n, hn⟩ := exists_inv_succ_lt_of_pos hdiff
      have hadd : s + ((n : ℝ≥0∞) + 1)⁻¹ < k.down := by
        calc s + ((n : ℝ≥0∞) + 1)⁻¹ < s + (k.down - s) :=
              ENNReal.add_lt_add_left (hlt.trans_le le_top).ne hn
          _ = k.down := add_tsub_cancel_of_le hlt.le
      have hlt_n : s < k.down - ((n : ℝ≥0∞) + 1)⁻¹ :=
        ennreal_lt_sub_of_add_lt hadd
      exact (not_le_of_gt hlt_n) (le_iSup (fun m : ℕ ↦ k.down - ((m : ℝ≥0∞) + 1)⁻¹) n)
    have hle : k ≤ famSup d := by
      rw [SmallJoinFrame.ulift_down_le_iff]
      change k.down ≤ ⨆ n : ℕ, (k.down - ((n : ℝ≥0∞) + 1)⁻¹)
      exact hsup.ge
    obtain ⟨n, hn⟩ := hk d hdir hle
    have hinv_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (by simp [ENNReal.add_eq_top])
    have hlt_k : k.down - ((n : ℝ≥0∞) + 1)⁻¹ < k.down :=
      ENNReal.sub_lt_self htop hpos.ne' hinv_pos.ne'
    exact (not_le_of_gt hlt_k) hn

/-- Counterexample demonstrating that the equivalence between perfect and spectral frame
homomorphisms requires a hypothesis such as `IsSmallSpectral` on the domain frame (`K`): on the
large, locally small frame `ULift.{1} ℝ≥0∞` equipped with a `SmallBasis`, there exists a spectral
`SmallFrameHom` that is not perfect. -/
theorem not_isPerfect_iff_isSpectralMap_of_smallBasis :
    ∃ (K : Type 1) (inst : SmallJoinFrame.{1, 0} K),
      @Nonempty (@SmallBasis.{1, 0} K inst) ∧
      (∀ x y : K, Small.{0} (PLift (@LE.le K inst.toLE x y))) ∧
      ∃ f : @SmallFrameHom.{1, 1, 0} K K inst inst,
        @IsSpectralMap K K inst inst f ∧ ¬ @SmallFrameHom.IsPerfect K K inst inst f := by
  let inst0 : SmallJoinFrame.{0, 0} ℝ≥0∞ := SmallJoinFrame.ofFrame.{0, 0} ℝ≥0∞
  let inst1 : SmallJoinFrame.{1, 0} (ULift.{1, 0} ℝ≥0∞) :=
    @SmallJoinFrame.instULift ℝ≥0∞ inst0
  let B : @SmallBasis.{1, 0} (ULift.{1, 0} ℝ≥0∞) inst1 :=
    { index := ℝ≥0∞
      elem := ULift.up
      coverIndex := fun _ ↦ PUnit
      coverMap := fun a _ ↦ a.down
      cover_directed := fun a ↦ @isSmallDirected_punit _ inst1.toPreorder a
      cover_eq := fun a ↦ by
        symm
        exact @SmallJoinFrame.famSup_unique _ inst1 PUnit _ (fun _ ↦ ⟨a.down⟩)
      embedding := isEmbedding_iff_injective.mpr fun _ _ h ↦ congrArg ULift.down h }
  let f0 : @SmallFrameHom.{0, 0, 0} ℝ≥0∞ ℝ≥0∞ inst0 inst0 :=
    { toFun := flatENNReal
      map_top' := flatENNReal_top
      map_inf' := fun a b ↦ flatENNReal_mono.map_min
      map_famSup' := fun {I} g ↦ flatENNReal_iSup g }
  let f : @SmallFrameHom.{1, 1, 0} (ULift.{1, 0} ℝ≥0∞) (ULift.{1, 0} ℝ≥0∞) inst1 inst1 :=
    @SmallFrameHom.uliftMap ℝ≥0∞ ℝ≥0∞ inst0 inst0 f0
  refine ⟨ULift.{1, 0} ℝ≥0∞, inst1, ⟨B⟩, ?_, f, ?_, ?_⟩
  · intro x y
    exact inferInstance
  · rw [@isSpectralMap_iff _ _ inst1 inst1 f]
    intro k hk
    have hkbot : k = @Bot.bot _ inst1.toBot := isSmallCompact_ulift_ennreal_iff.mp hk
    rw [hkbot, @SmallFrameHom.map_bot _ _ inst1 inst1 f]
    exact @isSmallCompact_bot _ inst1
  · intro hperf
    rw [@SmallFrameHom.isPerfect_iff_of_basis _ _ inst1 inst1 B.toSmallIntensionalBasis f] at hperf
    let d : ℕ → ULift.{1, 0} ℝ≥0∞ := fun n ↦ ⟨1 - ((n : ℝ≥0∞) + 2)⁻¹⟩
    have hdir : @IsSmallDirected _ inst1.toPreorder ℕ d := ⟨⟨0⟩, fun a b ↦ by
      refine ⟨max a b, ?_, ?_⟩
      · exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr
          (add_le_add_left (Nat.cast_le.mpr (le_max_left a b)) 2)) _
      · exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr
          (add_le_add_left (Nat.cast_le.mpr (le_max_right a b)) 2)) _⟩
    have hsup1 : @famSup _ inst1.toFamSup ℕ d = ⟨1⟩ := by
      apply ULift.ext
      change ⨆ n : ℕ, (1 - ((n : ℝ≥0∞) + 2)⁻¹) = 1
      refine le_antisymm (iSup_le fun _ ↦ tsub_le_self) ?_
      by_contra! hlt
      set s := ⨆ n : ℕ, (1 - ((n : ℝ≥0∞) + 2)⁻¹)
      have hdiff : 0 < 1 - s := tsub_pos_of_lt hlt
      obtain ⟨n, hn⟩ := exists_inv_succ_lt_of_pos hdiff
      have hinv2 : ((n : ℝ≥0∞) + 2)⁻¹ ≤ ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_le_inv.mpr (add_le_add_right (by norm_num) (n : ℝ≥0∞))
      have hadd : s + ((n : ℝ≥0∞) + 2)⁻¹ < 1 := by
        calc s + ((n : ℝ≥0∞) + 2)⁻¹ ≤ s + ((n : ℝ≥0∞) + 1)⁻¹ :=
              add_le_add_right hinv2 s
          _ < s + (1 - s) := ENNReal.add_lt_add_left (hlt.trans_le ENNReal.one_lt_top.le).ne hn
          _ = 1 := add_tsub_cancel_of_le hlt.le
      have hlt_n : s < 1 - ((n : ℝ≥0∞) + 2)⁻¹ := ennreal_lt_sub_of_add_lt hadd
      exact (not_le_of_gt hlt_n) (le_iSup (fun m : ℕ ↦ 1 - ((m : ℝ≥0∞) + 2)⁻¹) n)
    have h2le : (⟨2⟩ : ULift.{1, 0} ℝ≥0∞) ≤
        @SmallFrameHom.rightAdjoint _ _ inst1 inst1 B.toSmallIntensionalBasis f
          (@famSup _ inst1.toFamSup ℕ d) := by
      rw [@SmallFrameHom.le_rightAdjoint_iff _ _ inst1 inst1 B.toSmallIntensionalBasis f]
      rw [hsup1]
      change flatENNReal 2 ≤ 1
      simp [flatENNReal]
    rw [hperf d hdir] at h2le
    have hle1 : @famSup _ inst1.toFamSup ℕ
        (fun n ↦ @SmallFrameHom.rightAdjoint _ _ inst1 inst1 B.toSmallIntensionalBasis f (d n)) ≤
        ⟨1⟩ := by
      refine @SmallJoinFrame.famSup_le _ inst1 _ _ _ fun n ↦ ?_
      by_contra! hgt
      have h1 : (1 : ℝ≥0∞) ≤
          flatENNReal
            (@SmallFrameHom.rightAdjoint _ _ inst1 inst1
              B.toSmallIntensionalBasis f (d n)).down :=
        flatENNReal_ge_one_of_one_lt hgt
      have hfn :
          f (@SmallFrameHom.rightAdjoint _ _ inst1 inst1 B.toSmallIntensionalBasis f (d n)) ≤
            d n :=
        @SmallFrameHom.apply_rightAdjoint_le _ _ inst1 inst1 B.toSmallIntensionalBasis f (d n)
      have hinv_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 2)⁻¹ :=
        ENNReal.inv_pos.mpr (by simp [ENNReal.add_eq_top])
      have hdn : (d n).down < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hinv_pos.ne'
      exact (not_le_of_gt hdn) (h1.trans hfn)
    have h21 : (2 : ℝ≥0∞) ≤ 1 := h2le.trans hle1
    norm_num at h21

end ErrataCounterexample

end Papers.arxiv_2402_03134
