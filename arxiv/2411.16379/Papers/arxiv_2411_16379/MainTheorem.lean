module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Papers.arxiv_2411_16379.CharTwoAndGeneric
public import Papers.arxiv_2411_16379.LambdaLifting

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.ProjectiveKernel
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.LinHom.Basic
import TauCeti.RepresentationTheory.OfModule

/-!
# Main Lifting Classification, Homological Non-Vanishing, and Case-2 Refutations

Consolidates the complete corrected lifting classification (`mainTheorem_poly_lifting_iff` and
`mainTheorem_corrected`), the homological non-vanishing corollaries for non-lifting modules,
the vanishing of $\mathrm{Ext}^2$ and $H^2(-, V \otimes V^*)$ for $V_5(5)$ via Borel
restriction and $\mathrm{diag}(2, 3)$-invariance over $S \le B \le \mathrm{SL}_2(5)$, standard-Lean
axiom Case-2 refutations of the literal `Theorem \label{MT}` (`theorem_mt_literal_false`) and
`Corollary` (`corollary_mt_literal_false`), and joint non-vacuity of the standing hypotheses.

## Main declarations

- `Papers.arxiv_2411_16379.mainTheorem_poly_lifting_iff`,
  `Papers.arxiv_2411_16379.mainTheorem_corrected`: complete corrected classification for
  $V_i(p^r)$ ($1 \le i \le p$) and $\Lambda(p^r)$.
- `Papers.arxiv_2411_16379.theorem_mt_literal_false`: Case-2 refutation of literal
  `Theorem \label{MT}` (`LiftingRepresentations.tex`, lines 207--214).
- `Papers.arxiv_2411_16379.ext2_ne_zero_of_not_liftsToPadic`,
  `Papers.arxiv_2411_16379.h2_dualTensor_ne_zero_of_not_liftsModPow_two`,
  `Papers.arxiv_2411_16379.h2_dualTensor_polyRepFp_ne_zero`,
  `Papers.arxiv_2411_16379.h2_dualTensor_lambdaRepFp_ne_zero`: non-vanishing of $\mathrm{Ext}^2$
  and $H^2(G, V \otimes V^*)$ for all non-lifting representations.
- `Papers.arxiv_2411_16379.groupCohomology_end_polyRep_five_eq_zero`,
  `Papers.arxiv_2411_16379.ext2_polyRep_five_eq_zero`,
  `Papers.arxiv_2411_16379.groupCohomology_dualTensor_polyRep_five_eq_zero`,
  `Papers.arxiv_2411_16379.corollary_mt_literal_false`: vanishing of $\mathrm{Ext}^2$ and
  $H^2$ for $V_5(5)$ and Case-2 refutation of literal `Corollary` (`LiftingRepresentations.tex`,
  lines 222--224).
- `Papers.arxiv_2411_16379.standing_hypotheses_nonvacuous`: joint non-vacuity witness.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 1 (`Theorem \label{MT}`, lines
  207--214; `Corollary`, lines 222--224).
-/

public section

namespace Papers.arxiv_2411_16379

noncomputable section

section MainTheorem

private lemma polyRepFp_liftsModPow_two_imp {p r i : ℕ} [hp : Fact p.Prime] (hr : 1 ≤ r)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hLift : LiftsModPow p 2 (polyRepFp p r i)) :
    (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl
    · have hr1 := (charTwo_degreeOne_lifting_iff hr le_rfl).1.mp hLift
      exact Or.inl ⟨hr1, Or.inr (Or.inl rfl)⟩
    · have h22 := (polyRepFp_prime_deg_lifting_iff (p := 2) (r := r) (s := 2) hr le_rfl).1.mp hLift
      rcases h22 with rfl | ⟨_, rfl⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
  · by_cases hip_eq : i = p
    · rw [hip_eq] at hLift
      have hpr := (polyRepFp_prime_deg_lifting_iff (p := p) (r := r) (s := 2) hr le_rfl).1.mp hLift
      rcases hpr with rfl | ⟨hp2', _⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inr hip_eq)⟩
      · exact absurd hp2' hp2
    · by_cases him1 : i = p - 1
      · subst him1
        have hr1 := (polyRepFp_steinberg_lifting_iff (p := p) (r := r) (s := 2) hp2 hr le_rfl).1.mp
          hLift
        exact Or.inl ⟨hr1, Or.inr (Or.inl rfl)⟩
      · by_cases him2 : i = p - 2
        · subst him2
          have hr1 := (polyRepFp_sub_two_lifting_iff (p := p) (r := r) (s := 2) hp2 hr le_rfl).1.mp
            hLift
          exact Or.inl ⟨hr1, Or.inl rfl⟩
        · have hp3 : 3 < p := by
            have := hp.out.two_le
            omega
          exact absurd hLift (not_liftsModPow_two_polyRepFp_generic hp3 hr hi1 (by omega))

private lemma polyRepFp_lifts_of_cases {p r i : ℕ} [hp : Fact p.Prime] (hi1 : 1 ≤ i)
    (hcase : (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2)) :
    LiftsToPadicInt p (polyRepFp p r i) ∧ LiftsToPadic p (polyRepFp p r i) ∧
      ∀ t ≥ 1, LiftsModPow p t (polyRepFp p r i) := by
  rcases hcase with ⟨rfl, hi⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hi with rfl | rfl | hip
    · have hp2 : p ≠ 2 := by
        intro h
        subst h
        omega
      exact ⟨liftsToPadicInt_polyRepFp_sub_two p hp2, liftsToPadic_polyRepFp_sub_two p hp2,
        fun t ht ↦ liftsModPow_polyRepFp_sub_two p t hp2 ht⟩
    · by_cases hp2 : p = 2
      · subst hp2
        exact ⟨liftsToPadicInt_polyRepFp_two_one_one, liftsToPadic_polyRepFp_two_one_one,
          fun t ht ↦ liftsModPow_polyRepFp_two_one_one t ht⟩
      · exact ⟨liftsToPadicInt_polyRepFp_steinberg p, liftsToPadic_polyRepFp_steinberg p,
          fun t ht ↦ liftsModPow_polyRepFp_steinberg p t ht⟩
    · rw [hip]
      exact ⟨liftsToPadicInt_polyRepFp_prime p, liftsToPadic_polyRepFp_prime p,
        fun t ht ↦ liftsModPow_polyRepFp_prime p t ht⟩
  · exact ⟨liftsToPadicInt_polyRepFp_two_two_two, liftsToPadic_polyRepFp_two_two_two,
      fun t ht ↦ liftsModPow_polyRepFp_two_two_two t ht⟩

/-- Exact lifting classification for the homogeneous polynomial representations $V_i(p^r)$
($1 \le i \le p$, $r \ge 1$, $s \ge 2$), correcting `Theorem \label{MT}`: $V_i(p^r)$ lifts to
$\mathbb{Z}/p^s\mathbb{Z}$, $\mathbb{Z}_p$, or $\mathbb{Q}_p$ if and only if either
$r = 1$ with $i \in \{p - 2, p - 1, p\}$, or $(p, r, i) = (2, 2, 2)$. -/
theorem mainTheorem_poly_lifting_iff {p r i s : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hip : i ≤ p) (hs : 2 ≤ s) :
    (LiftsModPow p s (polyRepFp p r i) ↔
        (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2)) ∧
      (LiftsToPadicInt p (polyRepFp p r i) ↔
        (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2)) ∧
      (LiftsToPadic p (polyRepFp p r i) ↔
        (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2)) ∧
      (LiftsModPow p 2 (polyRepFp p r i) →
        LiftsToPadicInt p (polyRepFp p r i) ∧ LiftsToPadic p (polyRepFp p r i) ∧
          ∀ t ≥ 1, LiftsModPow p t (polyRepFp p r i)) := by
  refine ⟨⟨fun h ↦ polyRepFp_liftsModPow_two_imp hr hi1 hip (liftsModPow_two_of_liftsModPow hs h),
      fun hc ↦ (polyRepFp_lifts_of_cases hi1 hc).2.2 s (by omega)⟩,
    ⟨fun h ↦ polyRepFp_liftsModPow_two_imp hr hi1 hip
        (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
      fun hc ↦ (polyRepFp_lifts_of_cases hi1 hc).1⟩,
    ⟨fun h ↦ polyRepFp_liftsModPow_two_imp hr hi1 hip
        (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide)),
      fun hc ↦ (polyRepFp_lifts_of_cases hi1 hc).2.1⟩,
    fun h ↦ polyRepFp_lifts_of_cases hi1 (polyRepFp_liftsModPow_two_imp hr hi1 hip h)⟩

/-- Complete corrected formulation of `Theorem \label{MT}` (`LiftingRepresentations.tex`, lines
207--214) covering both $V_i(p^r)$ ($1 \le i \le p$) and $\Lambda(p^r)$ for all primes $p$,
$r \ge 1$, and $s \ge 2$, together with the $\mathbb{Z}/p^2\mathbb{Z} \implies
\mathbb{Z}_p / \mathbb{Q}_p / \mathbb{Z}/p^t\mathbb{Z}$ upgrading implication. -/
theorem mainTheorem_corrected {p r i s : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hip : i ≤ p) (hs : 2 ≤ s) :
    (LiftsModPow p s (polyRepFp p r i) ↔
        (r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2)) ∧
      (LiftsModPow p s (lambdaRepFp p r) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) ∧
      (LiftsModPow p 2 (polyRepFp p r i) →
        LiftsToPadicInt p (polyRepFp p r i) ∧ LiftsToPadic p (polyRepFp p r i) ∧
          ∀ t ≥ 1, LiftsModPow p t (polyRepFp p r i)) ∧
      (LiftsModPow p 2 (lambdaRepFp p r) →
        LiftsToPadicInt p (lambdaRepFp p r) ∧ LiftsToPadic p (lambdaRepFp p r) ∧
          ∀ t ≥ 1, LiftsModPow p t (lambdaRepFp p r)) := by
  have hP := mainTheorem_poly_lifting_iff (p := p) (r := r) (i := i) (s := s) hr hi1 hip hs
  have hL := lambdaRepFp_lifting_iff (p := p) (r := r) (s := s) hr hs
  have hL2 := lambdaRepFp_lifting_iff (p := p) (r := r) (s := 2) hr le_rfl
  refine ⟨hP.1, hL.1, hP.2.2.2, fun h2 ↦ ?_⟩
  have hcase := hL2.1.mp h2
  refine ⟨hL.2.1.mpr hcase, hL.2.2.mpr hcase, fun t ht ↦ ?_⟩
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · exact liftsModPow_lambdaRepFp_prime p t ht
  · exact liftsModPow_lambdaRepFp_two_two t ht

/-- **Case-2 Refutation of `Theorem \label{MT}`** (`LiftingRepresentations.tex`, lines 207--214):
the literal statement excluding $V_p(p)$ (for odd $p$), $\Lambda(p)$, $V_2(4)$, and $\Lambda(4)$ is
false under all standing hypotheses (witnessed by $V_3(3)$ at $p = 3, r = 1, i = 3$). -/
theorem theorem_mt_literal_false :
    ¬ (∀ (p r : ℕ) [Fact p.Prime], 1 ≤ r →
        ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V]
          (ρ : Representation (ZMod p) (SL2 p r) V),
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ IsoRep ρ (polyRepFp p r i)) ∨
          IsoRep ρ (lambdaRepFp p r)) →
        (LiftsModPow p 2 ρ ↔
          r = 1 ∧
            ((p = 2 ∧ (IsoRep ρ (polyRepFp p r 1) ∨ IsoRep ρ (polyRepFp p r 2))) ∨
             (p ≠ 2 ∧ (IsoRep ρ (polyRepFp p r (p - 2)) ∨
               IsoRep ρ (polyRepFp p r (p - 1))))))) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 := (h 3 1 (by decide) (polyRepFp 3 1 3)
    (Or.inl ⟨3, by decide, by decide, IsoRep.refl _⟩)).mp
    (liftsModPow_polyRepFp_prime 3 2 (by decide))
  rcases h3.2 with ⟨hp2, _⟩ | ⟨_, hIso | hIso⟩
  · norm_num at hp2
  · obtain ⟨e, _⟩ := (isoRep_iff _ _).mp hIso
    have hfin := e.finrank_eq
    rw [finrank_zmod_polySpace 3 1 3 le_rfl, finrank_zmod_polySpace 3 1 (3 - 2) le_rfl] at hfin
    norm_num at hfin
  · obtain ⟨e, _⟩ := (isoRep_iff _ _).mp hIso
    have hfin := e.finrank_eq
    rw [finrank_zmod_polySpace 3 1 3 le_rfl, finrank_zmod_polySpace 3 1 (3 - 1) le_rfl] at hfin
    norm_num at hfin

end MainTheorem

section CohomologyNonVanishing

/-- Contrapositive of Green's lifting theorem: if a finite-dimensional
$\mathbb{F}_p G$-module $V$ does not lift to $\mathbb{Q}_p G$, then
$\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) \ne 0$. -/
theorem ext2_ne_zero_of_not_liftsToPadic {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) [CategoryTheory.HasExt (Rep (ZMod p) G)]
    (hNo : ¬ LiftsToPadic p ρ) :
    ¬ Subsingleton (CategoryTheory.Abelian.Ext (Rep.of ρ) (Rep.of ρ) 2) :=
  fun hExt ↦ hNo (green_lifting_theorem ρ hExt).2.1

/-- If a finite-dimensional $\mathbb{F}_p G$-module $V$ does not lift to $\mathbb{Z}/p^2\mathbb{Z}$,
then $H^2(G, \mathrm{End}_{\mathbb{F}_p}(V)) \ne 0$. -/
theorem h2_linHom_ne_zero_of_not_liftsModPow_two {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (hNo : ¬ LiftsModPow p 2 ρ) :
    ¬ Subsingleton (groupCohomology (Rep.of (Representation.linHom ρ ρ)) 2) :=
  fun hH2 ↦ hNo ((green_lifting_theorem_of_h2 ρ hH2).2.2 2 (by decide))

/-- If a finite-dimensional $\mathbb{F}_p G$-module $V$ does not lift to $\mathbb{Z}/p^2\mathbb{Z}$,
then $H^2(G, V \otimes_{\mathbb{F}_p} V^*) \ne 0$. -/
theorem h2_dualTensor_ne_zero_of_not_liftsModPow_two {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Finite G] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (ρ : Representation (ZMod p) G V) (hNo : ¬ LiftsModPow p 2 ρ) :
    ¬ Subsingleton (groupCohomology (Rep.of (ρ.tprod ρ.dual)) 2) := by
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) G) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod p) G)
  intro hH2
  have hExt : Subsingleton (CategoryTheory.Abelian.Ext.{0} (Rep.of ρ) (Rep.of ρ) 2) :=
    (subsingleton_ext2_iff_h2_dualTensor ρ).mpr hH2
  exact hNo ((green_lifting_theorem ρ hExt).2.2 2 (by decide))

/-- Non-vanishing half of `Corollary` (`LiftingRepresentations.tex`, lines 222--224) for all
non-lifting $V_i(p^r)$: whenever $(p, r, i)$ lies outside the lifting locus, both
$H^2(\mathrm{SL}_2(p^r), V_i(p^r) \otimes V_i(p^r)^*)$ and $\mathrm{Ext}^2(V_i(p^r), V_i(p^r))$
are non-zero. -/
theorem h2_dualTensor_polyRepFp_ne_zero {p r i : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hi1 : 1 ≤ i)
    (hip : i ≤ p)
    (hnot : ¬ ((r = 1 ∧ (i = p - 2 ∨ i = p - 1 ∨ i = p)) ∨ (p = 2 ∧ r = 2 ∧ i = 2))) :
    ¬ Subsingleton (groupCohomology
        (Rep.of ((polyRepFp p r i).tprod (polyRepFp p r i).dual)) 2) ∧
      ¬ Subsingleton (@CategoryTheory.Abelian.Ext.{0} (Rep.{0} (ZMod p) (SL2 p r)) _ _
        (CategoryTheory.hasExt_of_enoughProjectives.{0} _)
        (Rep.of (polyRepFp p r i)) (Rep.of (polyRepFp p r i)) 2) := by
  have : Module.Finite (ZMod p) (PolySpace p r i) :=
    Module.Finite.of_basis (polySpaceZModBasis p r i hr)
  have hNo : ¬ LiftsModPow p 2 (polyRepFp p r i) := fun h ↦
    hnot ((mainTheorem_poly_lifting_iff hr hi1 hip le_rfl).1.mp h)
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) (SL2 p r)) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod p) (SL2 p r))
  refine ⟨h2_dualTensor_ne_zero_of_not_liftsModPow_two (polyRepFp p r i) hNo, ?_⟩
  intro hExt
  exact hNo ((green_lifting_theorem (polyRepFp p r i) hExt).2.2 2 (by decide))

/-- Non-vanishing half of `Corollary` (`LiftingRepresentations.tex`, lines 222--224) for all
non-lifting $\Lambda(p^r)$ ($r \ge 2$ and $(p, r) \ne (2, 2)$). -/
theorem h2_dualTensor_lambdaRepFp_ne_zero {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ Subsingleton (groupCohomology
        (Rep.of ((lambdaRepFp p r).tprod (lambdaRepFp p r).dual)) 2) ∧
      ¬ Subsingleton (@CategoryTheory.Abelian.Ext.{0} (Rep.{0} (ZMod p) (SL2 p r)) _ _
        (CategoryTheory.hasExt_of_enoughProjectives.{0} _)
        (Rep.of (lambdaRepFp p r)) (Rep.of (lambdaRepFp p r)) 2) := by
  have : Module.Finite (GaloisField p r) (PolySpace p r p) :=
    Module.Finite.of_basis (polyMonomialBasis p r p)
  have : Module.Finite (ZMod p) (Module.Dual (GaloisField p r) (PolySpace p r p)) :=
    Module.Finite.trans (GaloisField p r) _
  have hNo : ¬ LiftsModPow p 2 (lambdaRepFp p r) := not_liftsModPow_two_lambdaRepFp hr h22
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) (SL2 p r)) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod p) (SL2 p r))
  refine ⟨h2_dualTensor_ne_zero_of_not_liftsModPow_two (lambdaRepFp p r) hNo, ?_⟩
  intro hExt
  exact hNo ((green_lifting_theorem (lambdaRepFp p r) hExt).2.2 2 (by decide))

end CohomologyNonVanishing

section FivePrimeCounterexample

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

private lemma subsingleton_h2_of_equiv {k G : Type} [CommRing k] [Group G]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂)
    (h : Subsingleton (groupCohomology (Rep.of ρ₂) 2)) :
    Subsingleton (groupCohomology (Rep.of ρ₁) 2) := by
  let iso : groupCohomology (Rep.of ρ₁) 2 ≅ groupCohomology (Rep.of ρ₂) 2 :=
    (groupCohomology.functor k G 2).mapIso (Rep.mkIso e)
  exact (ModuleCat.isZero_iff_subsingleton).mp
    (((ModuleCat.isZero_iff_subsingleton).mpr h).of_iso iso)

private lemma subsingleton_h2_prod {k G : Type} [CommRing k] [Group G]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (h₁ : Subsingleton (groupCohomology (Rep.of ρ₁) 2))
    (h₂ : Subsingleton (groupCohomology (Rep.of ρ₂) 2)) :
    Subsingleton (groupCohomology (Rep.of (ρ₁.prod ρ₂)) 2) := by
  let A : Rep.{0} k G := Rep.of ρ₁
  let B : Rep.{0} k G := Rep.of ρ₂
  let e : groupCohomology (A.binaryBicone B).pt 2 ≃ₗ[k]
      groupCohomology A 2 × groupCohomology B 2 :=
    (Rep.binaryBiconeIsBilimit A B).groupCohomologyProdEquiv 2
  have _ : Subsingleton (groupCohomology A 2) := h₁
  have _ : Subsingleton (groupCohomology B 2) := h₂
  exact e.subsingleton

private def linHomCongr {k G : Type} [CommRing k] [Group G]
    {V₁ V₂ W₁ W₂ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (eV : ρ₁.Equiv ρ₂) (eW : σ₁.Equiv σ₂) :
    (Representation.linHom ρ₁ σ₁).Equiv (Representation.linHom ρ₂ σ₂) := by
  let fwd : (V₁ →ₗ[k] W₁) →ₗ[k] (V₂ →ₗ[k] W₂) :=
    { toFun := fun T ↦ eW.toLinearEquiv.toLinearMap ∘ₗ T ∘ₗ eV.toLinearEquiv.symm.toLinearMap
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv (T₁ (eV.toLinearEquiv.symm x) + T₂ (eV.toLinearEquiv.symm x)) =
          eW.toLinearEquiv (T₁ (eV.toLinearEquiv.symm x)) +
          eW.toLinearEquiv (T₂ (eV.toLinearEquiv.symm x))
        exact map_add eW.toLinearEquiv _ _
      map_smul' := fun r T ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv (r • T (eV.toLinearEquiv.symm x)) =
          r • eW.toLinearEquiv (T (eV.toLinearEquiv.symm x))
        exact map_smul eW.toLinearEquiv r _ }
  let bwd : (V₂ →ₗ[k] W₂) →ₗ[k] (V₁ →ₗ[k] W₁) :=
    { toFun := fun T ↦ eW.toLinearEquiv.symm.toLinearMap ∘ₗ T ∘ₗ eV.toLinearEquiv.toLinearMap
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv.symm (T₁ (eV.toLinearEquiv x) + T₂ (eV.toLinearEquiv x)) =
          eW.toLinearEquiv.symm (T₁ (eV.toLinearEquiv x)) +
          eW.toLinearEquiv.symm (T₂ (eV.toLinearEquiv x))
        exact map_add eW.toLinearEquiv.symm _ _
      map_smul' := fun r T ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv.symm (r • T (eV.toLinearEquiv x)) =
          r • eW.toLinearEquiv.symm (T (eV.toLinearEquiv x))
        exact map_smul eW.toLinearEquiv.symm r _ }
  let E : (V₁ →ₗ[k] W₁) ≃ₗ[k] (V₂ →ₗ[k] W₂) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv (eW.toLinearEquiv.symm
          (T (eV.toLinearEquiv (eV.toLinearEquiv.symm x)))) = T x
        rw [eV.toLinearEquiv.apply_symm_apply, eW.toLinearEquiv.apply_symm_apply])
      (LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ by
        change eW.toLinearEquiv.symm (eW.toLinearEquiv
          (T (eV.toLinearEquiv.symm (eV.toLinearEquiv x)))) = T x
        rw [eV.toLinearEquiv.symm_apply_apply, eW.toLinearEquiv.symm_apply_apply])
  refine Representation.Equiv.mk E fun g ↦ LinearMap.ext fun T ↦ LinearMap.ext fun v₂ ↦ ?_
  have hv := LinearMap.congr_fun (eV.symm.isIntertwining' g⁻¹) v₂
  have hw := LinearMap.congr_fun (eW.isIntertwining' g) (T (ρ₁ g⁻¹ (eV.toLinearEquiv.symm v₂)))
  have hv' : eV.toLinearEquiv.symm (ρ₂ g⁻¹ v₂) = ρ₁ g⁻¹ (eV.toLinearEquiv.symm v₂) := hv
  have hw' : eW.toLinearEquiv (σ₁ g (T (ρ₁ g⁻¹ (eV.toLinearEquiv.symm v₂)))) =
      σ₂ g (eW.toLinearEquiv (T (ρ₁ g⁻¹ (eV.toLinearEquiv.symm v₂)))) := hw
  change eW.toLinearEquiv (σ₁ g (T (ρ₁ g⁻¹ (eV.toLinearEquiv.symm v₂)))) =
    σ₂ g (eW.toLinearEquiv (T (eV.toLinearEquiv.symm (ρ₂ g⁻¹ v₂))))
  rw [hw', hv']

private def linHomProdLeft {k G : Type} [CommRing k] [Group G]
    {V₁ V₂ W : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    [AddCommGroup W] [Module k W]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (σ : Representation k G W) :
    (Representation.linHom (ρ₁.prod ρ₂) σ).Equiv
      ((Representation.linHom ρ₁ σ).prod (Representation.linHom ρ₂ σ)) := by
  let fwd : (V₁ × V₂ →ₗ[k] W) →ₗ[k] ((V₁ →ₗ[k] W) × (V₂ →ₗ[k] W)) :=
    { toFun := fun T ↦ (T.comp (LinearMap.inl k V₁ V₂), T.comp (LinearMap.inr k V₁ V₂))
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let bwd : ((V₁ →ₗ[k] W) × (V₂ →ₗ[k] W)) →ₗ[k] (V₁ × V₂ →ₗ[k] W) :=
    { toFun := fun P ↦ P.1.coprod P.2
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let E : (V₁ × V₂ →ₗ[k] W) ≃ₗ[k] ((V₁ →ₗ[k] W) × (V₂ →ₗ[k] W)) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun P ↦ by ext <;> simp [fwd, bwd])
      (LinearMap.ext fun T ↦ LinearMap.ext fun p ↦ by
        rcases p with ⟨x, y⟩
        simp [fwd, bwd])
  refine Representation.Equiv.mk E fun g ↦ LinearMap.ext fun T ↦ Prod.ext ?_ ?_
  · ext x; dsimp [E, fwd]; simp
  · ext y; dsimp [E, fwd]; simp

private def linHomProdRight {k G : Type} [CommRing k] [Group G]
    {V W₁ W₂ : Type} [AddCommGroup V] [Module k V] [AddCommGroup W₁] [Module k W₁]
    [AddCommGroup W₂] [Module k W₂]
    (ρ : Representation k G V) (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂) :
    (Representation.linHom ρ (σ₁.prod σ₂)).Equiv
      ((Representation.linHom ρ σ₁).prod (Representation.linHom ρ σ₂)) := by
  let fwd : (V →ₗ[k] W₁ × W₂) →ₗ[k] ((V →ₗ[k] W₁) × (V →ₗ[k] W₂)) :=
    { toFun := fun T ↦ ((LinearMap.fst k W₁ W₂).comp T, (LinearMap.snd k W₁ W₂).comp T)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let bwd : ((V →ₗ[k] W₁) × (V →ₗ[k] W₂)) →ₗ[k] (V →ₗ[k] W₁ × W₂) :=
    { toFun := fun P ↦ P.1.prod P.2
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let E : (V →ₗ[k] W₁ × W₂) ≃ₗ[k] ((V →ₗ[k] W₁) × (V →ₗ[k] W₂)) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun P ↦ by ext <;> simp [fwd, bwd])
      (LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ by simp [fwd, bwd])
  refine Representation.Equiv.mk E fun g ↦ LinearMap.ext fun T ↦ Prod.ext ?_ ?_
  · ext x; dsimp [E, fwd]; simp
  · ext x; dsimp [E, fwd]; simp

private def linHomDualEquiv {k G : Type} [Field k] [Group G]
    {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    (Representation.linHom ρ σ).Equiv (Representation.linHom σ.dual ρ.dual) := by
  let fwd : (V →ₗ[k] W) →ₗ[k] (Module.Dual k W →ₗ[k] Module.Dual k V) :=
    { toFun := LinearMap.dualMap
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by simp
      map_smul' := fun r T ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by simp }
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    ext v
    by_contra hv
    let b := Module.finBasis k W
    have h0 : ∀ i, (b.coord i) (T v) = 0 := fun i ↦ by
      have hi := LinearMap.congr_fun (LinearMap.congr_fun hT (b.coord i)) v
      simpa [fwd] using hi
    apply hv
    rw [← b.sum_repr (T v)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      change ((b.coord i) (T v)) • b i = 0
      rw [h0 i, zero_smul]
  have hfin : Module.finrank k (V →ₗ[k] W) =
      Module.finrank k (Module.Dual k W →ₗ[k] Module.Dual k V) := by
    rw [Module.finrank_linearMap, Module.finrank_linearMap, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq, mul_comm]
  let E : (V →ₗ[k] W) ≃ₗ[k] (Module.Dual k W →ₗ[k] Module.Dual k V) :=
    LinearEquiv.ofBijective fwd ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfin).mp hinj⟩
  refine Representation.Equiv.mk E fun g ↦ LinearMap.ext fun T ↦ LinearMap.ext fun φ ↦ ?_
  ext v
  change φ (σ g (T (ρ g⁻¹ v))) = φ (σ (g⁻¹)⁻¹ (T (ρ g⁻¹ v)))
  rw [inv_inv]

private lemma projective_asModule_of_equiv {k G : Type} [CommRing k] [Group G]
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : ρ₁.Equiv ρ₂) [h₁ : Module.Projective k[G] ρ₁.asModule] :
    Module.Projective k[G] ρ₂.asModule := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{0} (k := k) (G := G)
  have hp1 : Projective (Rep.of ρ₁) :=
    (E.map_projective_iff (Rep.of ρ₁)).mp ((IsProjective.iff_projective _).mp h₁)
  have hp2 : Projective (Rep.of ρ₂) := Projective.of_iso (Rep.mkIso e) hp1
  exact (IsProjective.iff_projective ρ₂.asModule).mpr ((E.map_projective_iff (Rep.of ρ₂)).mpr hp2)

private lemma projective_asModule_charTwist {k G : Type} [CommRing k] [Group G]
    (χ : G →* kˣ) {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [hProj : Module.Projective k[G] ρ.asModule] :
    Module.Projective k[G] (Representation.charTwist χ ρ).asModule := by
  obtain ⟨s, hs⟩ := hProj.out
  let π : k[G] ≃ₐ[k] k[G] := MonoidAlgebra.charTwist χ
  let πinv : k[G] ≃ₐ[k] k[G] := π.symm
  let e_tw : (Representation.charTwist χ ρ).asModule ≃ₗ[k] ρ.asModule :=
    (Representation.charTwist χ ρ).asModuleEquiv.trans ρ.asModuleEquiv.symm
  have he_smul : ∀ (a : k[G]) (x : (Representation.charTwist χ ρ).asModule),
      e_tw (a • x) = π a • e_tw x := fun a x ↦ by
    apply ρ.asModuleEquiv.injective
    change ((Representation.charTwist χ ρ).asAlgebraHom a)
        ((Representation.charTwist χ ρ).asModuleEquiv x) =
      ρ.asModuleEquiv (π a • e_tw x)
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_charTwist,
      AlgHom.comp_apply]
    rfl
  let liftπinv : (ρ.asModule →₀ k[G]) →+ ((Representation.charTwist χ ρ).asModule →₀ k[G]) :=
    (Finsupp.mapDomain.addMonoidHom e_tw.symm).comp
      (Finsupp.mapRange.addMonoidHom πinv.toRingEquiv.toAddMonoidHom)
  have hadd : ∀ x₁ x₂, liftπinv (s (e_tw (x₁ + x₂))) =
      liftπinv (s (e_tw x₁)) + liftπinv (s (e_tw x₂)) := fun x₁ x₂ ↦ by
    rw [map_add, map_add, map_add]
  have hsmul : ∀ a x, liftπinv (s (e_tw (a • x))) = a • liftπinv (s (e_tw x)) := fun a x ↦ by
    rw [he_smul, s.map_smul]
    apply Finsupp.ext
    intro z
    obtain ⟨y, rfl⟩ := e_tw.symm.surjective z
    change (liftπinv (π a • s (e_tw x))) (e_tw.symm y) =
      (a • liftπinv (s (e_tw x))) (e_tw.symm y)
    rw [Finsupp.smul_apply, smul_eq_mul]
    change (Finsupp.mapDomain e_tw.symm (Finsupp.mapRange πinv.toRingEquiv.toAddMonoidHom
        (map_zero _) (π a • s (e_tw x)))) (e_tw.symm y) =
      a * (Finsupp.mapDomain e_tw.symm (Finsupp.mapRange πinv.toRingEquiv.toAddMonoidHom
        (map_zero _) (s (e_tw x)))) (e_tw.symm y)
    rw [Finsupp.mapDomain_apply_of_injective e_tw.symm.injective,
      Finsupp.mapDomain_apply_of_injective e_tw.symm.injective,
      Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    change πinv (π a * (s (e_tw x)) y) = a * πinv ((s (e_tw x)) y)
    rw [map_mul, show πinv (π a) = a from π.symm_apply_apply a]
  refine ⟨⟨{ toFun := fun x ↦ liftπinv (s (e_tw x)), map_add' := hadd, map_smul' := hsmul },
    fun x ↦ ?_⟩⟩
  apply e_tw.injective
  have hl : Finsupp.linearCombination k[G] id (liftπinv (s (e_tw x))) =
      Finsupp.sum (s (e_tw x)) (fun y c ↦ πinv c • e_tw.symm y) := by
    rw [Finsupp.linearCombination_apply]
    change (Finsupp.mapDomain e_tw.symm (Finsupp.mapRange πinv.toRingEquiv.toAddMonoidHom
        (map_zero _) (s (e_tw x)))).sum (fun i a ↦ a • i) = _
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
      Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    rfl
  change e_tw (Finsupp.linearCombination k[G] id (liftπinv (s (e_tw x)))) = e_tw x
  rw [hl, map_finsuppSum]
  calc Finsupp.sum (s (e_tw x)) (fun y c ↦ e_tw (πinv c • e_tw.symm y))
      = Finsupp.sum (s (e_tw x)) (fun y c ↦ c • y) := by
        refine Finsupp.sum_congr fun y _ ↦ ?_
        rw [he_smul, show π (πinv _) = _ from π.apply_symm_apply _, e_tw.apply_symm_apply]
    _ = Finsupp.linearCombination k[G] id (s (e_tw x)) := by
        rw [Finsupp.linearCombination_apply]; rfl
    _ = e_tw x := hs (e_tw x)

private lemma indFunctor_preservesEpimorphisms {k G : Type} [CommRing k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] :
    (Rep.indFunctor.{0, 0, 0} k S.subtype).PreservesEpimorphisms where
  preserves {V W} f hf := by
    rw [Rep.epi_iff_surjective] at hf ⊢
    intro y
    let eW := TauCeti.Rep.indSubtypeEquivPi (S := S) W
    let eV := TauCeti.Rep.indSubtypeEquivPi (S := S) V
    have hpre : ∀ q, ∃ v, f.hom v = eW y q := fun q ↦ hf (eW y q)
    choose v hv using hpre
    refine ⟨eV.symm v, ?_⟩
    apply eW.injective
    ext q
    change eW ((Rep.indMap S.subtype f).hom (eV.symm v)) q = eW y q
    rw [Rep.indSubtypeEquivPi_indMap, show eV (eV.symm v) = v from eV.apply_symm_apply v]
    exact hv q

private lemma projective_res_of_projective {k G : Type} [CommRing k] [Group G] [Finite G]
    (S : Subgroup G) {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [hProj : Module.Projective k[G] ρ.asModule] :
    Module.Projective k[S] (Representation.asModule (ρ.comp S.subtype)) := by
  classical
  let _ : S.FiniteIndex := Subgroup.finiteIndex_of_finite
  let _ : (Rep.indFunctor.{0, 0, 0} k S.subtype).PreservesEpimorphisms :=
    indFunctor_preservesEpimorphisms S
  let E_G := Rep.equivalenceModuleMonoidAlgebra.{0} (k := k) (G := G)
  let E_S := Rep.equivalenceModuleMonoidAlgebra.{0} (k := k) (G := S)
  let M : Rep.{0} k G := Rep.of ρ
  have hM : Projective M :=
    (E_G.map_projective_iff M).mp ((IsProjective.iff_projective _).mp hProj)
  have hRes : Projective ((Rep.resFunctor S.subtype).obj M) :=
    (Rep.resIndAdjunction k S).map_projective M hM
  exact (IsProjective.iff_projective (Representation.asModule (ρ.comp S.subtype))).mpr
    ((E_S.map_projective_iff (Rep.res S.subtype M)).mpr hRes)

private lemma projective_steinberg_borel_five :
    Module.Projective (ZMod 5)[@borelSL 5 1 ⟨by decide⟩]
      (@borelSteinbergTwistRep 5 ⟨by decide⟩).asModule := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hSt_proj : Module.Projective (ZMod 5)[SL2 5 1] (polyRepFp 5 1 4).asModule :=
    polyRepFp_projective_steinberg 5
  let ρB : Representation (ZMod 5) (borelSL 5 1) (PolySpace 5 1 4) :=
    (polyRepFp 5 1 4).comp (borelSL 5 1).subtype
  have hRes_proj : Module.Projective (ZMod 5)[borelSL 5 1] ρB.asModule :=
    projective_res_of_projective (borelSL 5 1) (polyRepFp 5 1 4)
  let χ : borelSL 5 1 →* (ZMod 5)ˣ :=
    { toFun := fun g ↦ Units.mk0 (GaloisField.equivZmodP 5 (g.1.1 1 1)) <| by
        intro h0
        have hd0 : g.1.1 1 1 = 0 := (GaloisField.equivZmodP 5).injective (by simpa using h0)
        have hdet := g.1.2
        rw [Matrix.det_fin_two, (mem_borelSL_iff g.1).mp g.2, hd0, mul_zero, zero_mul,
          sub_zero] at hdet
        exact zero_ne_one hdet
      map_one' := Units.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Units.ext <| by
        have hb₂ : g₂.1.1 0 1 = 0 := (mem_borelSL_iff g₂.1).mp g₂.2
        change GaloisField.equivZmodP 5 ((g₁.1 * g₂.1).1 1 1) =
          GaloisField.equivZmodP 5 (g₁.1.1 1 1) * GaloisField.equivZmodP 5 (g₂.1.1 1 1)
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb₂, mul_zero,
          zero_add, map_mul] }
  have hEq : (Representation.charTwist χ ρB).Equiv (borelSteinbergTwistRep 5) :=
    Representation.Equiv.mk (LinearEquiv.refl (ZMod 5) _) fun g ↦ LinearMap.ext fun v ↦ by
      change (Representation.charTwist χ ρB g) v = borelSteinbergTwistRep 5 g v
      rw [Representation.charTwist_apply_apply, borelSteinbergTwistRep_apply]
      rfl
  have _ : Module.Projective (ZMod 5)[borelSL 5 1] (Representation.charTwist χ ρB).asModule :=
    projective_asModule_charTwist χ ρB
  exact projective_asModule_of_equiv hEq

private lemma projective_steinberg_dual_borel_five :
    Module.Projective (ZMod 5)[@borelSL 5 1 ⟨by decide⟩]
      (@borelSteinbergTwistRep 5 ⟨by decide⟩).dual.asModule := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let St := borelSteinbergTwistRep 5
  have : Module.Projective (ZMod 5)[borelSL 5 1] St.asModule :=
    projective_steinberg_borel_five
  have : Module.Finite (ZMod 5) (PolySpace 5 1 4) :=
    Module.Finite.of_basis (polySpaceZModBasis 5 1 4 le_rfl)
  have : Module.Finite (ZMod 5) St.asModule := Module.Finite.equiv St.asModuleEquiv.symm
  have : Module.Finite (ZMod 5)[borelSL 5 1] St.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 5) (ZMod 5)[borelSL 5 1] St.asModule
  have hDual_mod : Module.Projective (ZMod 5)[borelSL 5 1]
      (Representation.ofModule' (k := ZMod 5) (G := borelSL 5 1) St.asModule).dual.asModule :=
    projective_dual_of_projective_of_finite St.asModule
  let eOf : (Representation.ofModule' (k := ZMod 5) (G := borelSL 5 1) St.asModule).Equiv St :=
    Representation.Equiv.mk St.asModuleEquiv fun g ↦ LinearMap.ext fun x ↦ by
      change St.asModuleEquiv (Representation.ofModule' _ g x) = St g (St.asModuleEquiv x)
      rw [TauCeti.Representation.ofModule'_apply]
      have h1 := Representation.asModuleEquiv_symm_map_rho St g (St.asModuleEquiv x)
      rw [St.asModuleEquiv.symm_apply_apply, MonoidAlgebra.of_apply] at h1
      have h2 := congrArg St.asModuleEquiv h1
      rwa [St.asModuleEquiv.apply_symm_apply, eq_comm] at h2
  let eOfDual :
      (Representation.ofModule' (k := ZMod 5) (G := borelSL 5 1) St.asModule).dual.Equiv
        St.dual :=
    Representation.Equiv.mk eOf.toLinearEquiv.symm.dualMap fun g ↦ LinearMap.ext fun φ ↦
      LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.dualMap_apply,
          Representation.dual_apply, Module.Dual.transpose_apply]
        have hinv := LinearMap.congr_fun (eOf.symm.isIntertwining' g⁻¹) v
        exact congrArg φ hinv.symm
  exact projective_asModule_of_equiv eOfDual

private def linHom_borelLine_self_equiv_trivial :
    (Representation.linHom (@borelLineRep 5 ⟨by decide⟩) (@borelLineRep 5 ⟨by decide⟩)).Equiv
      (Representation.trivial (ZMod 5) (@borelSL 5 1 ⟨by decide⟩) (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let fwd : (ZMod 5 →ₗ[ZMod 5] ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
    { toFun := fun T ↦ T 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bwd : ZMod 5 →ₗ[ZMod 5] (ZMod 5 →ₗ[ZMod 5] ZMod 5) :=
    { toFun := fun c ↦ LinearMap.mulLeft (ZMod 5) c
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ by simp [add_mul]
      map_smul' := fun r a ↦ LinearMap.ext fun x ↦ by simp }
  let E : (ZMod 5 →ₗ[ZMod 5] ZMod 5) ≃ₗ[ZMod 5] ZMod 5 :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun c ↦ by simp [fwd, bwd])
      (LinearMap.ext fun T ↦ LinearMap.ext fun x ↦ by
        change T 1 * x = T x
        rw [mul_comm, ← smul_eq_mul, ← T.map_smul, smul_eq_mul, mul_one])
  refine Representation.Equiv.mk E fun g ↦ LinearMap.ext fun T ↦ ?_
  change (borelLineRep 5 g) (T ((borelLineRep 5 g⁻¹) 1)) = T 1
  have hmul : borelLineRep 5 g 1 * borelLineRep 5 g⁻¹ 1 = 1 := by
    have h2 : (borelLineRep 5 g) ((borelLineRep 5 g⁻¹) 1) = 1 := by
      have hmul1 : borelLineRep 5 g * borelLineRep 5 g⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      exact LinearMap.congr_fun hmul1 1
    have hm : ∀ x, borelLineRep 5 g x = borelLineRep 5 g 1 * x := fun x ↦ by
      simp [mul_comm]
    rwa [hm] at h2
  have hT : ∀ c : ZMod 5, T (c • (1 : ZMod 5)) = c • T 1 := fun c ↦ T.map_smul c 1
  calc borelLineRep 5 g (T (borelLineRep 5 g⁻¹ 1))
      = borelLineRep 5 g (T (borelLineRep 5 g⁻¹ 1 • (1 : ZMod 5))) := by simp
    _ = borelLineRep 5 g (borelLineRep 5 g⁻¹ 1 • T 1) := by rw [hT]
    _ = borelLineRep 5 g⁻¹ 1 • borelLineRep 5 g (T 1) := (borelLineRep 5 g).map_smul _ _
    _ = borelLineRep 5 g⁻¹ 1 * (borelLineRep 5 g 1 * T 1) := by
        have hx := (borelLineRep 5 g).map_smul (T 1) 1
        simp only [smul_eq_mul, mul_one] at hx
        change borelLineRep 5 g⁻¹ 1 * borelLineRep 5 g (T 1) = _
        rw [hx, mul_comm (T 1)]
    _ = (borelLineRep 5 g 1 * borelLineRep 5 g⁻¹ 1) * T 1 := by ring
    _ = T 1 := by rw [hmul, one_mul]

private def unipotentFiveGen :
    (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨⟨sl2L 5 1 1,
    unipotentSubgroup_le_borelSL 5 1 (sl2L_mem_unipotentSubgroup 5 1 1)⟩,
    sl2L_mem_unipotentSubgroup 5 1 1⟩

private lemma unipotentFive_card_eq :
    Nat.card ((@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he := Subgroup.subgroupOfEquivOfLe (unipotentSubgroup_le_borelSL 5 1)
  rw [Nat.card_congr he.toEquiv, unipotentSubgroup_card 5 1 le_rfl]
  decide

private lemma unipotentFive_index_ne_zero :
    ((((@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf
      (@borelSL 5 1 ⟨by decide⟩)).index : ℕ) : ZMod 5) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := borelSL 5 1
  let S := unipotentSubgroup 5 1
  let S_B : Subgroup B := S.subgroupOf B
  have hidx_dvd : S_B.index ∣ 24 := by
    have hmul := Subgroup.relIndex_mul_index (unipotentSubgroup_le_borelSL 5 1)
    rw [Subgroup.relIndex] at hmul
    have hS_idx : S.index = 24 := by
      rw [Subgroup.index_eq_card, sl2_quot_unipotentSubgroup_card 5 1 le_rfl]
      decide
    rw [hS_idx] at hmul
    exact ⟨B.index, by simpa [S_B] using hmul.symm⟩
  intro h0
  have h5 : 5 ∣ S_B.index := (ZMod.natCast_eq_zero_iff S_B.index 5).mp h0
  have h524 : 5 ∣ 24 := dvd_trans h5 hidx_dvd
  norm_num at h524

private lemma unipotentFiveGen_orderOf : orderOf unipotentFiveGen = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := borelSL 5 1
  let S := unipotentSubgroup 5 1
  let S_B : Subgroup B := S.subgroupOf B
  have hg₀_SL : unipotentFiveGen.1.1 = sl2L 5 1 1 := rfl
  have hpow : ∀ n : ℕ, (unipotentFiveGen ^ n).1.1 = sl2L 5 1 (n : GaloisField 5 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      change (unipotentFiveGen ^ n).1.1 * unipotentFiveGen.1.1 =
        sl2L 5 1 ((n + 1 : ℕ) : GaloisField 5 1)
      rw [ih, hg₀_SL, sl2L_mul, Nat.cast_succ]
  refine orderOf_eq_prime ?_ (fun h1 ↦ ?_)
  · apply Subtype.ext; apply Subtype.ext
    change (unipotentFiveGen ^ 5).1.1 = 1
    rw [hpow 5, CharP.cast_eq_zero (GaloisField 5 1) 5, sl2L_zero]
  · have h10 := congrArg (fun x : S_B ↦ x.1.1.1 1 0) h1
    simp only [unipotentFiveGen, sl2L_coe, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
    exact one_ne_zero h10

private def unipotentFiveEquiv :
    Fin 5 ≃ (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩) :=
  (finCongr unipotentFiveGen_orderOf.symm).trans
    ((finEquivZPowers (orderOf_pos_iff.mp (by rw [unipotentFiveGen_orderOf]; decide))).trans
      ((MulEquiv.subgroupCongr (Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_zpowers, unipotentFiveGen_orderOf, unipotentFive_card_eq]))).trans
          Subgroup.topEquiv).toEquiv)

private lemma unipotentFiveEquiv_apply (k : Fin 5) :
    unipotentFiveEquiv k = unipotentFiveGen ^ k.1 := by
  dsimp [unipotentFiveEquiv]
  simp [finEquivZPowers_apply]

private lemma unipotentFive_comm
    (x y : (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩)) :
    x * y = y * x := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨tx, htx⟩ := (mem_unipotentSubgroup_iff_exists_sl2L x.1.1).mp x.2
  obtain ⟨ty, hty⟩ := (mem_unipotentSubgroup_iff_exists_sl2L y.1.1).mp y.2
  apply Subtype.ext; apply Subtype.ext
  change x.1.1 * y.1.1 = y.1.1 * x.1.1
  rw [← htx, ← hty, sl2L_mul, sl2L_mul, add_comm]

private lemma borelSL_five_diag_conj_inv :
    ∃ d₀ : @borelSL 5 1 ⟨by decide⟩,
      ∀ s : (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩),
        d₀ * s.1 * d₀⁻¹ = s.1⁻¹ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : GaloisField 5 1) = 0 := CharP.cast_eq_zero (GaloisField 5 1) 5
  have h23 : (2 : GaloisField 5 1) * 3 = 1 := by
    have h : (2 : GaloisField 5 1) * 3 = ((5 + 1 : ℕ) : GaloisField 5 1) := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_ofNat (n := 3), ← Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_ofNat (n := 5), Nat.cast_one, h5, zero_add] at h
    exact h
  have h32 : (3 : GaloisField 5 1) * 2 = 1 := by rw [mul_comm, h23]
  have h33 : (3 : GaloisField 5 1) * 3 = -1 := eq_neg_of_add_eq_zero_left <| by
    have h : (3 : GaloisField 5 1) * 3 + 1 = ((2 * 5 : ℕ) : GaloisField 5 1) := by
      rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, ← Nat.cast_one (R := GaloisField 5 1),
        ← Nat.cast_add]
    rw [Nat.cast_mul, Nat.cast_ofNat (n := 2), Nat.cast_ofNat (n := 5), h5, mul_zero] at h
    exact h
  have h3t3 : ∀ u : GaloisField 5 1, 3 * u * 3 = -u := fun u ↦ by
    rw [mul_right_comm, h33, neg_one_mul]
  let d0_SL : SL2 5 1 :=
    ⟨!![2, 0; 0, 3], by rw [Matrix.det_fin_two_of, h23, mul_zero, sub_zero]⟩
  let d₀ : borelSL 5 1 := ⟨d0_SL, (mem_borelSL_iff d0_SL).mpr (by simp [d0_SL])⟩
  refine ⟨d₀, fun s ↦ ?_⟩
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨t, ht⟩ := (mem_unipotentSubgroup_iff_exists_sl2L s.1.1).mp s.2
  have hinv_d : (d0_SL⁻¹ : SL2 5 1).1 = !![3, 0; 0, 2] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d0_SL]
  change d0_SL.1 * s.1.1.1 * (d0_SL⁻¹).1 = (s.1.1⁻¹).1
  rw [← ht, sl2L_inv, sl2L_coe, sl2L_coe, hinv_d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d0_SL, Matrix.mul_apply, Fin.sum_univ_two, h23, h32, h3t3]

private lemma unipotentFive_cocycle_conj_cob
    (c : groupCohomology.cocycles₂ (Rep.trivial (ZMod 5) (@borelSL 5 1 ⟨by decide⟩) (ZMod 5)))
    {d₀ : @borelSL 5 1 ⟨by decide⟩}
    (hconj_inv : ∀ s : (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩),
      d₀ * s.1 * d₀⁻¹ = s.1⁻¹)
    (x y : (@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩)) :
    c (x.1⁻¹, y.1⁻¹) - c (x.1, y.1) =
      (c (y.1⁻¹, d₀) - c (d₀, y.1)) - (c ((x * y).1⁻¹, d₀) - c (d₀, (x * y).1)) +
        (c (x.1⁻¹, d₀) - c (d₀, x.1)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let T_B : Rep.{0} (ZMod 5) (borelSL 5 1) := Rep.trivial (ZMod 5) (borelSL 5 1) (ZMod 5)
  have hc_coc : ∀ a b c' : borelSL 5 1,
      (c : borelSL 5 1 × borelSL 5 1 → ZMod 5) (b, c') - c (a * b, c') + c (a, b * c') - c (a, b) =
        0 :=
    (groupCohomology.mem_cocycles₂_def _).mp c.2
  have hx' : x.1⁻¹ * d₀ = d₀ * x.1 := by rw [← hconj_inv x]; group
  have hy' : y.1⁻¹ * d₀ = d₀ * y.1 := by rw [← hconj_inv y]; group
  have e1 := hc_coc x.1⁻¹ y.1⁻¹ d₀
  have e2 := hc_coc x.1⁻¹ d₀ y.1
  have e3 := hc_coc d₀ x.1 y.1
  rw [hy'] at e1
  rw [hx'] at e2
  have hm : x.1⁻¹ * y.1⁻¹ = (x * y).1⁻¹ := by
    rw [unipotentFive_comm x y]; simp [_root_.mul_inv_rev]
  rw [hm] at e1
  have hm2 : x.1 * y.1 = (x * y).1 := rfl
  rw [hm2] at e3
  linear_combination -e1 + e2 - e3

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma cyclic5_sum_gen_eq_zero {H : Type} [Group H] [Fintype H]
    (hcard : Fintype.card H = 5) (g₀ : H) (c : H × H → ZMod 5)
    (hc : ∀ a b c' : H, c (b, c') - c (a * b, c') + c (a, b * c') - c (a, b) = 0)
    (α : H → ZMod 5)
    (hconj : ∀ x : H, c (x⁻¹, g₀⁻¹) - c (x, g₀) = α g₀ - α (x * g₀) + α x) :
    ∑ x : H, c (x, g₀) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let I : H → ZMod 5 := fun y ↦ ∑ x : H, c (x, y)
  have hI_hom : ∀ y z : H, I (y * z) = I y + I z := fun y z ↦ by
    dsimp only [I]
    have hsum : ∑ x : H, (c (y, z) - c (x * y, z) + c (x, y * z) - c (x, y)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ hc x y z
    have hconst : ∑ _x : H, c (y, z) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul (ZMod 5),
        ZMod.natCast_self, zero_smul]
    have hshift : ∑ x : H, c (x * y, z) = ∑ x : H, c (x, z) :=
      Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ ↦ rfl
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hconst, hshift, zero_sub] at hsum
    linear_combination hsum
  have hI_one : I 1 = 0 := by
    have h := hI_hom 1 1; rw [one_mul] at h; linear_combination -h
  have hI_inv : ∀ y : H, I y⁻¹ = -I y := fun y ↦ by
    have h := hI_hom y y⁻¹; rw [mul_inv_cancel, hI_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hdiff : ∑ x : H, (c (x⁻¹, g₀⁻¹) - c (x, g₀)) = ∑ x : H, (α g₀ - α (x * g₀) + α x) :=
    Finset.sum_congr rfl fun x _ ↦ hconj x
  have hLHS : ∑ x : H, (c (x⁻¹, g₀⁻¹) - c (x, g₀)) = I g₀⁻¹ - I g₀ := by
    rw [Finset.sum_sub_distrib]
    congr 1
    exact Fintype.sum_equiv (Equiv.inv H) _ _ fun _ ↦ rfl
  have hRHS : ∑ x : H, (α g₀ - α (x * g₀) + α x) = 0 := by
    have hconst : ∑ _x : H, α g₀ = 0 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul (ZMod 5),
        ZMod.natCast_self, zero_smul]
    have hshift : ∑ x : H, α (x * g₀) = ∑ x : H, α x :=
      Fintype.sum_equiv (Equiv.mulRight g₀) _ _ fun _ ↦ rfl
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst, hshift, zero_sub,
      neg_add_cancel]
  rw [hLHS, hRHS, hI_inv] at hdiff
  have h2 : (2 : ZMod 5) * I g₀ = 0 := by linear_combination -hdiff
  exact (mul_eq_zero.mp h2).resolve_left zmod5_two_ne_zero

private lemma cyclic5_cocycle_coboundary {H : Type} [Group H]
    (g₀ : H) (hg₀ : g₀ ^ 5 = 1) (e : Fin 5 ≃ H) (he : ∀ k : Fin 5, e k = g₀ ^ k.1)
    (c : H × H → ZMod 5)
    (hc : ∀ a b c' : H, c (b, c') - c (a * b, c') + c (a, b * c') - c (a, b) = 0)
    (hsum5 : ∑ j ∈ Finset.range 5, c (g₀ ^ j, g₀) = 0) :
    ∃ v : H → ZMod 5, ∀ x y : H, c (x, y) = v y - v (x * y) + v x := by
  let v : H → ZMod 5 := fun x ↦ c (1, 1) - ∑ j ∈ Finset.range (e.symm x).1, c (g₀ ^ j, g₀)
  have hc_one : ∀ y : H, c (1, y) = c (1, 1) := fun y ↦ by
    have h := hc 1 1 y
    rw [one_mul, one_mul] at h
    linear_combination h
  have hv_g₀ : v g₀ = 0 := by
    have he1 : (e.symm g₀).1 = 1 := by
      have h : e ⟨1, by decide⟩ = g₀ := by rw [he, pow_one]
      rw [← h, e.symm_apply_apply]
    dsimp only [v]
    rw [he1, Finset.sum_range_one, pow_zero, hc_one g₀, sub_self]
  have hv_step : ∀ x : H, v x - v (x * g₀) = c (x, g₀) := fun x ↦ by
    let k := e.symm x
    have hx : g₀ ^ k.1 = x := by rw [← he k, e.apply_symm_apply]
    by_cases hk4 : k.1 < 4
    · have hk_succ : e ⟨k.1 + 1, by omega⟩ = x * g₀ := by
        rw [he]; dsimp only; rw [pow_succ, hx]
      have hidx : (e.symm (x * g₀)).1 = k.1 + 1 := by
        rw [← hk_succ, e.symm_apply_apply]
      dsimp only [v]
      change (c (1, 1) - ∑ j ∈ Finset.range k.1, c (g₀ ^ j, g₀)) -
          (c (1, 1) - ∑ j ∈ Finset.range (e.symm (x * g₀)).1, c (g₀ ^ j, g₀)) = c (x, g₀)
      rw [hidx, Finset.sum_range_succ, hx]
      ring
    · have hk_eq : k.1 = 4 := by have := k.isLt; omega
      have hmul_one : x * g₀ = 1 := by rw [← hx, hk_eq, ← pow_succ, hg₀]
      have h0 : (e.symm (x * g₀)).1 = 0 := by
        have h : e 0 = 1 := by rw [he, Fin.val_zero, pow_zero]
        rw [hmul_one, ← h, e.symm_apply_apply]; rfl
      have hsub5 : ∑ j ∈ Finset.range 4, c (g₀ ^ j, g₀) + c (g₀ ^ 4, g₀) = 0 := by
        simpa [Finset.sum_range_succ] using hsum5
      have hx4 : x = g₀ ^ 4 := by rw [← hx, hk_eq]
      dsimp only [v]
      change (c (1, 1) - ∑ j ∈ Finset.range k.1, c (g₀ ^ j, g₀)) -
          (c (1, 1) - ∑ j ∈ Finset.range (e.symm (x * g₀)).1, c (g₀ ^ j, g₀)) = c (x, g₀)
      rw [h0, Finset.sum_range_zero, sub_zero, hk_eq, hx4]
      linear_combination -hsub5
  let ψ : H × H → ZMod 5 := fun xy ↦ c xy - (v xy.2 - v (xy.1 * xy.2) + v xy.1)
  have hψ_coc : ∀ a b c' : H, ψ (b, c') - ψ (a * b, c') + ψ (a, b * c') - ψ (a, b) = 0 :=
    fun a b c' ↦ by
      dsimp only [ψ]
      have h := hc a b c'
      rw [mul_assoc a b c']
      linear_combination h
  have hψ_g₀ : ∀ x : H, ψ (x, g₀) = 0 := fun x ↦ by
    dsimp only [ψ]
    rw [hv_g₀, zero_sub, ← sub_eq_neg_add, hv_step x, sub_self]
  have hψ_one : ∀ x : H, ψ (x, 1) = 0 := fun x ↦ by
    have h := hψ_coc x 1 g₀
    rw [one_mul, mul_one, hψ_g₀ 1, hψ_g₀ x] at h
    linear_combination -h
  have hψ_pow : ∀ (m : ℕ) (x : H), ψ (x, g₀ ^ m) = 0 := fun m ↦ by
    induction m with
    | zero => intro x; rw [pow_zero]; exact hψ_one x
    | succ m ih =>
      intro x
      have h := hψ_coc x (g₀ ^ m) g₀
      rw [hψ_g₀ (g₀ ^ m), hψ_g₀ (x * g₀ ^ m), ih x, ← pow_succ] at h
      linear_combination h
  refine ⟨v, fun x y ↦ ?_⟩
  let k := e.symm y
  have hy : g₀ ^ k.1 = y := by rw [← he k, e.apply_symm_apply]
  have h0 := hψ_pow k.1 x
  rw [hy] at h0
  exact sub_eq_zero.mp h0

private lemma unipotentFive_trivial_res_eq_zero
    (u : groupCohomology (Rep.trivial (ZMod 5) (@borelSL 5 1 ⟨by decide⟩) (ZMod 5)) 2) :
    groupCohomology.map
      ((@unipotentSubgroup 5 1 ⟨by decide⟩).subgroupOf (@borelSL 5 1 ⟨by decide⟩)).subtype
      (𝟙 (Rep.res _ (Rep.trivial (ZMod 5) (@borelSL 5 1 ⟨by decide⟩) (ZMod 5)))) 2 u = 0 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let B := borelSL 5 1
  let S_B : Subgroup B := (unipotentSubgroup 5 1).subgroupOf B
  let T_B : Rep.{0} (ZMod 5) B := Rep.trivial (ZMod 5) B (ZMod 5)
  let T_S : Rep.{0} (ZMod 5) S_B := Rep.res S_B.subtype T_B
  let _ : Fintype S_B := Fintype.ofFinite S_B
  have hFS_card : Fintype.card S_B = 5 := by
    rw [← Nat.card_eq_fintype_card, unipotentFive_card_eq]
  obtain ⟨d₀, hconj_inv⟩ := borelSL_five_diag_conj_inv
  let c := Rep.h2Representative T_B u
  let c_S : groupCohomology.cocycles₂ T_S := groupCohomology.mapCocycles₂ S_B.subtype (𝟙 T_S) c
  have hcS_eq : groupCohomology.H2π T_S c_S = groupCohomology.map S_B.subtype (𝟙 T_S) 2 u := by
    have h := congrArg (fun f : ModuleCat.of (ZMod 5) (groupCohomology.cocycles₂ T_B) ⟶
        groupCohomology T_S 2 ↦ f.hom c) (groupCohomology.H2π_comp_map S_B.subtype (𝟙 T_S)).symm
    change (groupCohomology.H2π T_S).hom c_S =
      (groupCohomology.map S_B.subtype (𝟙 T_S) 2).hom ((groupCohomology.H2π T_B).hom c) at h
    rw [h, Rep.H2π_h2Representative]
  have hcS_coc : ∀ a b c' : S_B,
      c_S (b, c') - c_S (a * b, c') + c_S (a, b * c') - c_S (a, b) = 0 :=
    (groupCohomology.mem_cocycles₂_def _).mp c_S.2
  have hIg₀ : ∑ x : S_B, c_S (x, unipotentFiveGen) = 0 :=
    cyclic5_sum_gen_eq_zero hFS_card unipotentFiveGen c_S hcS_coc
      (fun z ↦ c (z.1⁻¹, d₀) - c (d₀, z.1)) fun x ↦
        unipotentFive_cocycle_conj_cob c hconj_inv x unipotentFiveGen
  have hsum5 : ∑ j ∈ Finset.range 5, c_S (unipotentFiveGen ^ j, unipotentFiveGen) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hbij : ∑ j : Fin 5, c_S (unipotentFiveGen ^ j.1, unipotentFiveGen) =
        ∑ x : S_B, c_S (x, unipotentFiveGen) :=
      Fintype.sum_equiv unipotentFiveEquiv _ _ fun j ↦ by rw [unipotentFiveEquiv_apply]
    rw [hbij]
    exact hIg₀
  have hg₅ : unipotentFiveGen ^ 5 = 1 := by
    have ho := pow_orderOf_eq_one unipotentFiveGen
    rwa [unipotentFiveGen_orderOf] at ho
  obtain ⟨v, hv⟩ := cyclic5_cocycle_coboundary unipotentFiveGen hg₅ unipotentFiveEquiv
    unipotentFiveEquiv_apply c_S hcS_coc hsum5
  rw [← hcS_eq, groupCohomology.H2π_eq_zero_iff]
  refine ⟨v, funext fun xy ↦ ?_⟩
  exact (hv xy.1 xy.2).symm

private lemma subsingleton_h2_borel_trivial_five :
    Subsingleton (groupCohomology
      (Rep.trivial (ZMod 5) (@borelSL 5 1 ⟨by decide⟩) (ZMod 5)) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S_B := (unipotentSubgroup 5 1).subgroupOf (borelSL 5 1)
  refine ⟨fun u v ↦ ?_⟩
  suffices hzero : ∀ w : groupCohomology (Rep.trivial (ZMod 5) (borelSL 5 1) (ZMod 5)) 2,
      w = 0 from (hzero u).trans (hzero v).symm
  intro u
  have huS := unipotentFive_trivial_res_eq_zero u
  have hns := TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero S_B huS
  rw [← Nat.cast_smul_eq_nsmul (ZMod 5)] at hns
  exact (smul_eq_zero.mp hns).resolve_left unipotentFive_index_ne_zero

private lemma borelSL_five_index_not_dvd :
    ¬ 5 ∣ (@borelSL 5 1 ⟨by decide⟩).index := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul := Subgroup.relIndex_mul_index (unipotentSubgroup_le_borelSL 5 1)
  have hS_idx : (unipotentSubgroup 5 1).index = 24 := by
    rw [Subgroup.index_eq_card, sl2_quot_unipotentSubgroup_card 5 1 le_rfl]
    decide
  rw [hS_idx] at hmul
  intro h5
  have h524 : 5 ∣ 24 := dvd_trans h5 ⟨_, by rw [mul_comm]; exact hmul.symm⟩
  norm_num at h524

/-- Over $\mathbb{F}_5 \mathrm{SL}_2(5)$, the second cohomology $H^2(\mathrm{SL}_2(5),
\mathrm{End}_{\mathbb{F}_5}(V_5(5)))$ vanishes, even though $V_5(5)$ is not in
$\{V_3(5), V_4(5), V_2(2)\}$. -/
theorem groupCohomology_end_polyRep_five_eq_zero :
    Subsingleton (groupCohomology (Rep.of (Representation.linHom
      (@polyRepFp 5 1 5 ⟨by decide⟩) (@polyRepFp 5 1 5 ⟨by decide⟩))) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let G := SL2 5 1
  let B := borelSL 5 1
  let ρ := polyRepFp 5 1 5
  let A : Rep.{0} (ZMod 5) G := Rep.of (Representation.linHom ρ ρ)
  let St := borelSteinbergTwistRep 5
  let L₁ := borelLineRep 5
  have : Module.Finite (ZMod 5) (PolySpace 5 1 4) :=
    Module.Finite.of_basis (polySpaceZModBasis 5 1 4 le_rfl)
  have : Module.Finite (ZMod 5) St.asModule := Module.Finite.equiv St.asModuleEquiv.symm
  have : Module.Finite (ZMod 5)[B] St.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 5) (ZMod 5)[B] St.asModule
  have _ : Module.Projective (ZMod 5)[B] St.asModule := projective_steinberg_borel_five
  have _ : Module.Projective (ZMod 5)[B] St.dual.asModule := projective_steinberg_dual_borel_five
  have : Module.Finite (ZMod 5) (Module.Dual (ZMod 5) (PolySpace 5 1 4)) := inferInstance
  have : Module.Finite (ZMod 5) St.dual.asModule := Module.Finite.equiv St.dual.asModuleEquiv.symm
  have : Module.Finite (ZMod 5)[B] St.dual.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 5) (ZMod 5)[B] St.dual.asModule
  have h11 : Subsingleton (groupCohomology (Rep.of (Representation.linHom St St)) 2) :=
    subsingleton_h2_linHom_of_projective St
  have h12 : Subsingleton (groupCohomology (Rep.of (Representation.linHom St L₁)) 2) := by
    have _ : Projective (Rep.of (Representation.linHom St L₁)) :=
      Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective
        (Rep.of (Representation.linHom St L₁))
        (@ModuleCat.projective_of_categoryTheory_projective (ZMod 5)[B] _
          (ModuleCat.of (ZMod 5)[B] (Representation.linHom St L₁).asModule) inferInstance)
    exact (ModuleCat.isZero_iff_subsingleton).mp
      (TauCeti.groupCohomology.isZero_succ_of_projective
        (Rep.of (Representation.linHom St L₁)) 1)
  have h21 : Subsingleton (groupCohomology (Rep.of (Representation.linHom L₁ St)) 2) := by
    have _ : Projective (Rep.of (Representation.linHom St.dual L₁.dual)) :=
      Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective
        (Rep.of (Representation.linHom St.dual L₁.dual))
        (@ModuleCat.projective_of_categoryTheory_projective (ZMod 5)[B] _
          (ModuleCat.of (ZMod 5)[B] (Representation.linHom St.dual L₁.dual).asModule)
          inferInstance)
    have hDual : Subsingleton (groupCohomology
        (Rep.of (Representation.linHom St.dual L₁.dual)) 2) :=
      (ModuleCat.isZero_iff_subsingleton).mp
        (TauCeti.groupCohomology.isZero_succ_of_projective
          (Rep.of (Representation.linHom St.dual L₁.dual)) 1)
    exact subsingleton_h2_of_equiv (linHomDualEquiv L₁ St) hDual
  have h22 : Subsingleton (groupCohomology (Rep.of (Representation.linHom L₁ L₁)) 2) :=
    subsingleton_h2_of_equiv linHom_borelLine_self_equiv_trivial subsingleton_h2_borel_trivial_five
  have hEndProd : Subsingleton (groupCohomology
      (Rep.of (Representation.linHom (St.prod L₁) (St.prod L₁))) 2) := by
    let eR1 := linHomProdRight St St L₁
    let eR2 := linHomProdRight L₁ St L₁
    let hRight : ((Representation.linHom St (St.prod L₁)).prod
          (Representation.linHom L₁ (St.prod L₁))).Equiv
        (((Representation.linHom St St).prod (Representation.linHom St L₁)).prod
          ((Representation.linHom L₁ St).prod (Representation.linHom L₁ L₁))) :=
      Representation.Equiv.mk (eR1.toLinearEquiv.prodCongr eR2.toLinearEquiv) fun g ↦
        LinearMap.ext fun P ↦ Prod.ext
          (LinearMap.congr_fun (eR1.isIntertwining' g) P.1)
          (LinearMap.congr_fun (eR2.isIntertwining' g) P.2)
    have hLeft := (linHomProdLeft St L₁ (St.prod L₁)).trans hRight
    exact subsingleton_h2_of_equiv hLeft
      (subsingleton_h2_prod _ _
        (subsingleton_h2_prod _ _ h11 h12) (subsingleton_h2_prod _ _ h21 h22))
  obtain ⟨eB⟩ := (isoRep_def _ _).mp (polyRepFp_prime_res_borel_iso 5)
  have hB : Subsingleton (groupCohomology (Rep.res B.subtype A) 2) := by
    have eRes : (Rep.res B.subtype A).ρ.Equiv (Representation.linHom (St.prod L₁) (St.prod L₁)) :=
      linHomCongr eB eB
    exact subsingleton_h2_of_equiv eRes hEndProd
  refine ⟨fun x y ↦ ?_⟩
  suffices hz : ∀ z : groupCohomology A 2, z = 0 from (hz x).trans (hz y).symm
  intro z
  have hmap : groupCohomology.map B.subtype (𝟙 (Rep.res B.subtype A)) 2 z = 0 :=
    @Subsingleton.elim _ hB _ _
  have hns := TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero B hmap
  rw [← Nat.cast_smul_eq_nsmul (ZMod 5)] at hns
  have hne : (B.index : ZMod 5) ≠ 0 :=
    fun h0 ↦ borelSL_five_index_not_dvd ((ZMod.natCast_eq_zero_iff B.index 5).mp h0)
  exact (smul_eq_zero.mp hns).resolve_left hne

/-- Over $\mathbb{F}_5 \mathrm{SL}_2(5)$, $\mathrm{Ext}^2_{\mathbb{F}_5 \mathrm{SL}_2(5)}
(V_5(5), V_5(5)) = 0$. -/
theorem ext2_polyRep_five_eq_zero :
    Subsingleton (@CategoryTheory.Abelian.Ext.{0}
      (Rep.{0} (ZMod 5) (@SL2 5 1 ⟨by decide⟩)) _ _
      (CategoryTheory.hasExt_of_enoughProjectives.{0} _)
      (Rep.of (@polyRepFp 5 1 5 ⟨by decide⟩)) (Rep.of (@polyRepFp 5 1 5 ⟨by decide⟩)) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod 5) (SL2 5 1)) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod 5) (SL2 5 1))
  exact (subsingleton_ext2_iff_h2_linHom (polyRepFp 5 1 5)).mpr
    groupCohomology_end_polyRep_five_eq_zero

/-- Over $\mathbb{F}_5 \mathrm{SL}_2(5)$, $H^2(\mathrm{SL}_2(5), V_5(5) \otimes_{\mathbb{F}_5}
V_5(5)^*) = 0$. -/
theorem groupCohomology_dualTensor_polyRep_five_eq_zero :
    Subsingleton (groupCohomology (Rep.of
      ((@polyRepFp 5 1 5 ⟨by decide⟩).tprod (@polyRepFp 5 1 5 ⟨by decide⟩).dual)) 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Module.Finite (ZMod 5) (PolySpace 5 1 5) :=
    Module.Finite.of_basis (polySpaceZModBasis 5 1 5 le_rfl)
  let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod 5) (SL2 5 1)) :=
    CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod 5) (SL2 5 1))
  exact (subsingleton_ext2_iff_h2_dualTensor (polyRepFp 5 1 5)).mp ext2_polyRep_five_eq_zero

/-- **Case-2 Refutation of `Corollary`** (`LiftingRepresentations.tex`, lines 222--224): the
literal claims that $H^2(G, V \otimes V^*) \ne 0$ and $\mathrm{Ext}^2_{\mathbb{F}_p G}(V, V) \ne
0$ unless $V \in \{V_{p-2}(p), V_{p-1}(p), V_2(2)\}$ are both false under all standing
hypotheses (witnessed by $V_5(5)$ at $p = 5, r = 1, i = 5$). -/
theorem corollary_mt_literal_false :
    ¬ (∀ (p r : ℕ) [Fact p.Prime], 1 ≤ r →
        ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
          (ρ : Representation (ZMod p) (SL2 p r) V),
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ IsoRep ρ (polyRepFp p r i)) ∨
          IsoRep ρ (lambdaRepFp p r)) →
        ¬ (r = 1 ∧ (IsoRep ρ (polyRepFp p r (p - 2)) ∨
            IsoRep ρ (polyRepFp p r (p - 1)))) →
        ¬ (p = 2 ∧ r = 1 ∧ IsoRep ρ (polyRepFp p r 2)) →
        ¬ Subsingleton (groupCohomology (Rep.of (ρ.tprod ρ.dual)) 2)) ∧
      ¬ (∀ (p r : ℕ) [Fact p.Prime], 1 ≤ r →
        ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
          (ρ : Representation (ZMod p) (SL2 p r) V)
          [CategoryTheory.HasExt.{0} (Rep.{0} (ZMod p) (SL2 p r))],
        ((∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ IsoRep ρ (polyRepFp p r i)) ∨
          IsoRep ρ (lambdaRepFp p r)) →
        ¬ (r = 1 ∧ (IsoRep ρ (polyRepFp p r (p - 2)) ∨
            IsoRep ρ (polyRepFp p r (p - 1)))) →
        ¬ (p = 2 ∧ r = 1 ∧ IsoRep ρ (polyRepFp p r 2)) →
        ¬ Subsingleton (CategoryTheory.Abelian.Ext.{0} (Rep.of ρ) (Rep.of ρ) 2)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Module.Finite (ZMod 5) (PolySpace 5 1 5) :=
    Module.Finite.of_basis (polySpaceZModBasis 5 1 5 le_rfl)
  have hnot_sub : ¬ (1 = 1 ∧ (IsoRep (polyRepFp 5 1 5) (polyRepFp 5 1 (5 - 2)) ∨
      IsoRep (polyRepFp 5 1 5) (polyRepFp 5 1 (5 - 1)))) := by
    rintro ⟨_, hIso | hIso⟩
    · obtain ⟨e, _⟩ := (isoRep_iff _ _).mp hIso
      have hfin := e.finrank_eq
      rw [finrank_zmod_polySpace 5 1 5 le_rfl, finrank_zmod_polySpace 5 1 (5 - 2) le_rfl] at hfin
      norm_num at hfin
    · obtain ⟨e, _⟩ := (isoRep_iff _ _).mp hIso
      have hfin := e.finrank_eq
      rw [finrank_zmod_polySpace 5 1 5 le_rfl, finrank_zmod_polySpace 5 1 (5 - 1) le_rfl] at hfin
      norm_num at hfin
  have hnot_22 : ¬ (5 = 2 ∧ 1 = 1 ∧ IsoRep (polyRepFp 5 1 5) (polyRepFp 5 1 2)) := by
    intro h2
    exact absurd h2.1 (by decide)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h 5 1 le_rfl (polyRepFp 5 1 5)
      (Or.inl ⟨5, by decide, by decide, IsoRep.refl _⟩) hnot_sub hnot_22
      groupCohomology_dualTensor_polyRep_five_eq_zero
  · let _ : CategoryTheory.HasExt.{0} (Rep.{0} (ZMod 5) (SL2 5 1)) :=
      CategoryTheory.hasExt_of_enoughProjectives.{0} (Rep.{0} (ZMod 5) (SL2 5 1))
    exact h 5 1 le_rfl (polyRepFp 5 1 5)
      (Or.inl ⟨5, by decide, by decide, IsoRep.refl _⟩) hnot_sub hnot_22
      ext2_polyRep_five_eq_zero

end FivePrimeCounterexample

section NonVacuity

/-- Joint non-vacuity witness inhabiting all standing hypotheses across positive lifting cases
($(5, 1, 5)$ and $(2, 2, 2)$), negative non-lifting cases ($(5, 1, 2)$ and $\Lambda(25)$), and the
cohomology-vanishing witness $V_5(5)$. -/
theorem standing_hypotheses_nonvacuous :
    (∃ (p r i s : ℕ) (_ : Fact p.Prime), 1 ≤ r ∧ 1 ≤ i ∧ i ≤ p ∧ 2 ≤ s ∧
        LiftsModPow p s (polyRepFp p r i) ∧ LiftsToPadic p (polyRepFp p r i) ∧
        Subsingleton (groupCohomology
          (Rep.of ((polyRepFp p r i).tprod (polyRepFp p r i).dual)) 2)) ∧
      (∃ (p r i s : ℕ) (_ : Fact p.Prime), 1 ≤ r ∧ 1 ≤ i ∧ i ≤ p ∧ 2 ≤ s ∧
        p = 2 ∧ r = 2 ∧ LiftsModPow p s (polyRepFp p r i) ∧
        LiftsToPadic p (polyRepFp p r i)) ∧
      (∃ (p r i s : ℕ) (_ : Fact p.Prime), 1 ≤ r ∧ 1 ≤ i ∧ i ≤ p ∧ 2 ≤ s ∧
        ¬ LiftsModPow p s (polyRepFp p r i) ∧ ¬ LiftsToPadic p (polyRepFp p r i) ∧
        ¬ Subsingleton (groupCohomology
          (Rep.of ((polyRepFp p r i).tprod (polyRepFp p r i).dual)) 2)) ∧
      (∃ (p r s : ℕ) (_ : Fact p.Prime), 1 ≤ r ∧ 2 ≤ s ∧
        LiftsModPow p s (lambdaRepFp p r) ∧ ¬ LiftsModPow p s (lambdaRepFp p (r + 1))) := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hMT55 := mainTheorem_poly_lifting_iff (p := 5) (r := 1) (i := 5) (s := 2)
    le_rfl (by decide) (by decide) le_rfl
  have hMT22 := mainTheorem_poly_lifting_iff (p := 2) (r := 2) (i := 2) (s := 2)
    (by decide) (by decide) (by decide) le_rfl
  have hMT52 := mainTheorem_poly_lifting_iff (p := 5) (r := 1) (i := 2) (s := 2)
    le_rfl (by decide) (by decide) le_rfl
  have hH2_52 := h2_dualTensor_polyRepFp_ne_zero (p := 5) (r := 1) (i := 2)
    le_rfl (by decide) (by decide) (by omega)
  refine ⟨⟨5, 1, 5, 2, h5, le_rfl, by decide, by decide, le_rfl,
      hMT55.1.mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩),
      hMT55.2.2.1.mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩),
      groupCohomology_dualTensor_polyRep_five_eq_zero⟩,
    ⟨2, 2, 2, 2, h2, by decide, by decide, by decide, le_rfl, rfl, rfl,
      hMT22.1.mpr (Or.inr ⟨rfl, rfl, rfl⟩),
      hMT22.2.2.1.mpr (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
    ⟨5, 1, 2, 2, h5, le_rfl, by decide, by decide, le_rfl,
      fun h ↦ by cases hMT52.1.mp h <;> omega,
      fun h ↦ by cases hMT52.2.2.1.mp h <;> omega,
      hH2_52.1⟩,
    ⟨5, 1, 2, h5, le_rfl, le_rfl,
      liftsModPow_lambdaRepFp_prime 5 2 (by decide),
      not_liftsModPow_lambdaRepFp (p := 5) (r := 2) (s := 2) le_rfl le_rfl (by omega)⟩⟩

end NonVacuity

end

end Papers.arxiv_2411_16379
