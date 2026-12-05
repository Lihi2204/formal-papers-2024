module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Papers.arxiv_2407_14764.SemigroupLift
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Affine Toric Varieties, Monomial Gradings, and Grading Lifts

Connection between affine semigroups in `EuclideanSpace ℝ (Fin n)`, complex affine toric
varieties, monomial `ℕ`-gradings, toric morphisms, and grading lifts under standard Lean axioms:
- Torus monomial maps (`torusMonomialMap`), affine toric point sets (`affineToricPointSet`),
  identification of the vanishing ideal with the binomial toric ideal
  (`vanishingIdeal_range_torusMonomialMap`, `vanishingIdeal_affineToricPointSet`), coordinate
  rings (`affineToricCoordRing`), affine scheme presentations (`affineToricVarietyScheme`,
  `semigroupAlgScheme`, `affineToricVarietySchemeIso`, `semigroupPresentationSchemeIso`), and
  realization of every complex affine toric variety from an inclusion-minimal generating family
  of an affine semigroup (`exists_minimal_generating_subfamily_affineToricVarietySchemeIso`).
- Unrestricted `ℕ`-gradings (`IsAlgebraNatGrading`) versus monomial `ℕ`-gradings
  (`IsMonomialNatGrading`), explicit disproof of the unrestricted dual-semigroup grading
  correspondence on `ℂ[ℕ] ≅ ℂ[X]` (`natRaySemigroup`, `shiftedNatGrading`,
  `lem_dual_gives_gradings_false_unrestricted`, `isEmpty_equiv_dualSemigroup_algebraNatGrading`),
  and the canonical bijection between `dualSemigroup Γ` and monomial `ℕ`-gradings of `ℂ[Γ]`
  (`dualSemigroupEquivMonomialNatGrading`).
- Toric coordinate homomorphisms and scheme morphisms (`toricCoordHom`, `toricSchemeMorphism`,
  `toricSchemeMorphism_injective`, `IsToricMorphism`), grading lifts (`IsGradingLift`),
  equivalence between grading lifts and affine semigroup lifts
  (`isGradingLift_toricSchemeMorphism_iff_isSemigroupLift`,
  `exists_isGradingLift_iff_exists_isSemigroupLift`), and equality of minimal grading-lift
  embedding dimension with minimal lift size (`minGradingLiftEmbeddingDim_eq_minLiftSize`).

## Main declarations

- `Papers.«arxiv-2407.14764».torusMonomialMap`, `Papers.«arxiv-2407.14764».affineToricPointSet`,
  `Papers.«arxiv-2407.14764».vanishingIdeal_affineToricPointSet`,
  `Papers.«arxiv-2407.14764».affineToricCoordRing`,
  `Papers.«arxiv-2407.14764».affineToricVarietyScheme`,
  `Papers.«arxiv-2407.14764».semigroupAlgScheme`
- `Papers.«arxiv-2407.14764».affineToricCoordRingAlgEquiv`,
  `Papers.«arxiv-2407.14764».affineToricVarietySchemeIso`,
  `Papers.«arxiv-2407.14764».semigroupPresentationSchemeIso`,
  `Papers.«arxiv-2407.14764».exists_minimal_generating_subfamily_affineToricVarietySchemeIso`
- `Papers.«arxiv-2407.14764».IsAlgebraNatGrading`,
  `Papers.«arxiv-2407.14764».IsMonomialNatGrading`,
  `Papers.«arxiv-2407.14764».natRaySemigroup`, `Papers.«arxiv-2407.14764».shiftedNatGrading`,
  `Papers.«arxiv-2407.14764».lem_dual_gives_gradings_false_unrestricted`,
  `Papers.«arxiv-2407.14764».isEmpty_equiv_dualSemigroup_algebraNatGrading`,
  `Papers.«arxiv-2407.14764».dualSemigroupEquivMonomialNatGrading`
- `Papers.«arxiv-2407.14764».toricCoordHom`, `Papers.«arxiv-2407.14764».toricSchemeMorphism`,
  `Papers.«arxiv-2407.14764».toricSchemeMorphism_injective`,
  `Papers.«arxiv-2407.14764».IsToricMorphism`, `Papers.«arxiv-2407.14764».IsGradingLift`
- `Papers.«arxiv-2407.14764».isGradingLift_toricSchemeMorphism_iff_isSemigroupLift`,
  `Papers.«arxiv-2407.14764».exists_isGradingLift_iff_exists_isSemigroupLift`,
  `Papers.«arxiv-2407.14764».minGradingLiftEmbeddingDim`,
  `Papers.«arxiv-2407.14764».minGradingLiftEmbeddingDim_eq_minLiftSize`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`),
Subsection 4.2 ("Connection to toric varieties", lines 490–567):
- Torus parameterization, Zariski-closure definition of $Y_{\mathcal{A}}$, and Proposition 4.9
  (lines 492–498): `torusMonomialMap`, `affineToricPointSet`,
  `vanishingIdeal_range_torusMonomialMap`, `vanishingIdeal_affineToricPointSet`,
  `affineToricPointSet_eq_zeroLocus`, `affineToricCoordRing`, `affineToricVarietyScheme`,
  `semigroupAlgScheme`, `affineToricCoordRingAlgEquiv`, `affineToricVarietySchemeIso`,
  `affineToricVarietySchemeIsoOfMinGen`, `semigroupPresentationSchemeIso`,
  `semigroupPresentationSchemeIsoOfMinGen`,
  `exists_minimal_generating_subfamily_affineToricVarietySchemeIso`.
- Lemma 4.10 (`\label{lem:dual_gives_gradings}`, lines 503–516): `IsAlgebraNatGrading`,
  `isAlgebraNatGrading_iff_nonempty_gradedAlgebra`, `IsMonomialNatGrading`,
  `isMonomialNatGrading_of_closure_eq`, `natRaySemigroup`, `shiftedNatGrading`,
  `lem_dual_gives_gradings_false_unrestricted`, `isEmpty_equiv_dualSemigroup_algebraNatGrading`,
  `dualSemigroupEquivMonomialNatGrading`.
- Toric morphisms, Definition 4.11, and Theorem 4.12 (`\label{eq:deg_preserving_morphism}`,
  lines 518–567): `toricCoordHom`, `toricSchemeMorphism`, `toricSchemeMorphism_injective`,
  `IsToricMorphism`, `IsGradingLift`, `isGradingLift_toricSchemeMorphism_iff_isSemigroupLift`,
  `exists_isGradingLift_iff_exists_isSemigroupLift`,
  `exists_isGradingLift_closure_iff_exists_isSemigroupLift`, `minGradingLiftEmbeddingDim`,
  `exists_isGradingLift_minGradingLiftEmbeddingDim`, `minGradingLiftEmbeddingDim_eq_minLiftSize`.

## Formalization notes

In `arXiv:2407.14764`, Lemma 4.10 (`\label{lem:dual_gives_gradings}`, lines 503–516) states
without qualification that for an affine semigroup $\Gamma$, the elements of $\Gamma^*$ correspond
to $\mathbb{N}$-gradings of the coordinate ring $\mathbb{C}[\Gamma]$. In the converse direction of
the proof (line 514), the authors assume that each generator monomial $\chi^{a_i}$ belongs to a
single homogeneous graded piece. Without restricting to monomial (equivalently, torus-equivariant)
$\mathbb{N}$-gradings, this fails even for the positive normal 1D affine semigroup
$\Gamma = \mathbb{Z}_+ \subseteq \mathbb{R}$ (`natRaySemigroup`), where
$\mathbb{C}[\Gamma] \cong \mathbb{C}[X]$: for every $c \in \mathbb{C}$, transporting the standard
degree grading along $X \mapsto X - c$ yields a $\mathbb{C}$-algebra $\mathbb{N}$-grading
(`shiftedNatGrading c`) in which at $c = 1$ the generator $\chi^1$ is inhomogeneous
(`natRayGenerator_notMem_shiftedNatGrading_one`), and `shiftedNatGrading` is injective, so the
type of unrestricted $\mathbb{C}$-algebra $\mathbb{N}$-gradings is uncountable while
$\Gamma^* \cong \mathbb{N}$ is countable (`isEmpty_equiv_dualSemigroup_algebraNatGrading`).
Restricting to monomial $\mathbb{N}$-gradings (`IsMonomialNatGrading`) repairs Lemma 4.10 cleanly
(`dualSemigroupEquivMonomialNatGrading`) and preserves Definition 4.11 and Theorem 4.12 intact.
-/

public section

namespace Papers.arxiv_2407_14764

open CategoryTheory Function
open scoped DirectSum InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Affine Toric Varieties and Semigroup Coordinate Presentations -/

section ToricVarieties
variable {s n : ℕ}

/-- The algebraic torus monomial map $\phi_{\mathcal{A}} : (\mathbb{C}^\times)^n \to \mathbb{C}^s$
sending $t$ to $(t^{a_1}, \ldots, t^{a_s})$ for `a : Fin s → (Fin n → ℤ)`. -/
noncomputable def torusMonomialMap (a : Fin s → (Fin n → ℤ)) (t : Fin n → ℂˣ) : Fin s → ℂ :=
  fun i ↦ ∏ r : Fin n, (t r : ℂ) ^ (a i r)
lemma torusMonomialMap_def (a : Fin s → (Fin n → ℤ)) (t : Fin n → ℂˣ) :
    torusMonomialMap a t = fun i ↦ ∏ r : Fin n, (t r : ℂ) ^ (a i r) := by rfl

@[simp, grind =] theorem torusMonomialMap_apply (a : Fin s → (Fin n → ℤ)) (t : Fin n → ℂˣ)
    (i : Fin s) : torusMonomialMap a t i = ∏ r : Fin n, (t r : ℂ) ^ (a i r) := by rfl

/-- Every coordinate of `torusMonomialMap a t` is nonzero, so `torusMonomialMap` lands in
$(\mathbb{C}^\times)^s \subseteq \mathbb{C}^s$. -/
theorem torusMonomialMap_ne_zero (a : Fin s → (Fin n → ℤ)) (t : Fin n → ℂˣ) (i : Fin s) :
    torusMonomialMap a t i ≠ 0 := by
  rw [torusMonomialMap_apply]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ zpow_ne_zero (a i r) (Units.ne_zero (t r))

/-- The affine toric point set $Y_{\mathcal{A}} \subseteq \mathbb{C}^s$, defined as the Zariski
closure of `Set.range (torusMonomialMap a)`. -/
noncomputable def affineToricPointSet (a : Fin s → (Fin n → ℤ)) : Set (Fin s → ℂ) :=
  MvPolynomial.zariskiClosure ℂ (Set.range (torusMonomialMap a))
lemma affineToricPointSet_def (a : Fin s → (Fin n → ℤ)) :
    affineToricPointSet a = MvPolynomial.zariskiClosure ℂ (Set.range (torusMonomialMap a)) := by
  rfl

private noncomputable def torusChar (m : Fin n → ℤ) : (Fin n → ℂˣ) →* ℂ where
  toFun t := ∏ r : Fin n, (t r : ℂ) ^ (m r)
  map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow, Finset.prod_mul_distrib]

private lemma torusChar_injective : Injective (torusChar (n := n)) := fun m₁ m₂ hm ↦ by
  ext r
  let u2 : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
  have hval := DFunLike.congr_fun hm (Pi.mulSingle r u2)
  have hprod : ∀ m : Fin n → ℤ, torusChar m (Pi.mulSingle r u2) = (2 : ℂ) ^ (m r) := fun m ↦ by
    simp only [torusChar, MonoidHom.coe_mk, OneHom.coe_mk]
    exact Finset.prod_eq_single r (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj])
      (fun hr ↦ (hr (Finset.mem_univ r)).elim) |>.trans (by simp [u2])
  rw [hprod, hprod] at hval
  exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
    (by simpa [norm_zpow] using congrArg norm hval)

private noncomputable def evalTorusAlgHom (t : Fin n → ℂˣ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ)
    { toFun := fun m ↦ torusChar (Multiplicative.toAdd m) t
      map_one' := by simp [torusChar]
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, torusChar, MonoidHom.coe_mk, OneHom.coe_mk,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ ↦ zpow_add₀ (Units.ne_zero (t r)) _ _ }

private lemma evalTorusAlgHom_comp_aeval (a : Fin s → (Fin n → ℤ)) (t : Fin n → ℂˣ) :
    (evalTorusAlgHom t).comp
      (MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (a i) (1 : ℂ)) =
        MvPolynomial.aeval (torusMonomialMap a t) :=
  MvPolynomial.algHom_ext fun _ ↦ by simp [evalTorusAlgHom, torusChar]

/-- The vanishing ideal of the torus image `Set.range (torusMonomialMap a)` in
`MvPolynomial (Fin s) ℂ` coincides with the binomial toric ideal `TauCeti.toricIdeal ℂ a`. -/
theorem vanishingIdeal_range_torusMonomialMap (a : Fin s → (Fin n → ℤ)) :
    MvPolynomial.vanishingIdeal ℂ (Set.range (torusMonomialMap a)) = TauCeti.toricIdeal ℂ a := by
  ext p; rw [MvPolynomial.mem_vanishingIdeal_iff, TauCeti.mem_toricIdeal_iff]
  let q := MvPolynomial.aeval (fun i ↦ AddMonoidAlgebra.single (a i) (1 : ℂ)) p
  have heval : ∀ t : Fin n → ℂˣ, MvPolynomial.aeval (torusMonomialMap a t) p =
      Finsupp.linearCombination ℂ (fun m : Fin n → ℤ ↦ (torusChar m : (Fin n → ℂˣ) → ℂ))
        q.coeff t := fun t ↦ by
    rw [← evalTorusAlgHom_comp_aeval a t, AlgHom.comp_apply]
    change evalTorusAlgHom t q = _
    simp [evalTorusAlgHom, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply,
      Finsupp.sum]
  have hli := (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp torusChar torusChar_injective
  refine ⟨fun h ↦ AddMonoidAlgebra.ext (by
    simpa using linearIndependent_iff.mp hli q.coeff
      (funext fun t ↦ (heval t).symm.trans (h _ ⟨t, rfl⟩))),
    fun hq _ hy ↦ by obtain ⟨t, rfl⟩ := hy; change q = 0 at hq; rw [heval t, hq]; simp⟩

/-- The vanishing ideal of the Zariski-closed affine toric variety `affineToricPointSet a` equals
`TauCeti.toricIdeal ℂ a`. -/
@[simp] theorem vanishingIdeal_affineToricPointSet (a : Fin s → (Fin n → ℤ)) :
    MvPolynomial.vanishingIdeal ℂ (affineToricPointSet a) = TauCeti.toricIdeal ℂ a := by
  rw [affineToricPointSet_def, MvPolynomial.vanishingIdeal_zariskiClosure,
    vanishingIdeal_range_torusMonomialMap]

/-- The affine toric point set `affineToricPointSet a` is the common zero locus of
`TauCeti.toricIdeal ℂ a`. -/
theorem affineToricPointSet_eq_zeroLocus (a : Fin s → (Fin n → ℤ)) :
    affineToricPointSet a = MvPolynomial.zeroLocus ℂ (TauCeti.toricIdeal ℂ a) := by
  rw [affineToricPointSet_def, MvPolynomial.zariskiClosure_apply,
    vanishingIdeal_range_torusMonomialMap]

/-- Coordinate ring $\mathbb{C}[x_1,\ldots,x_s] / I(Y_{\mathcal{A}})$ of the affine toric variety
defined by `a : Fin s → (Fin n → ℤ)`. -/
abbrev affineToricCoordRing (a : Fin s → (Fin n → ℤ)) : Type :=
  MvPolynomial (Fin s) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (affineToricPointSet a)

/-- Affine toric variety scheme $Y_{\mathcal{A}} = \mathrm{Spec}(\mathbb{C}[Y_{\mathcal{A}}])$
associated to `a : Fin s → (Fin n → ℤ)`. -/
@[expose] noncomputable def affineToricVarietyScheme (a : Fin s → (Fin n → ℤ)) :
    AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (affineToricCoordRing a))
lemma affineToricVarietyScheme_def (a : Fin s → (Fin n → ℤ)) :
    affineToricVarietyScheme a =
      AlgebraicGeometry.Spec (CommRingCat.of (affineToricCoordRing a)) := by rfl

/-- Semigroup algebra affine scheme $\mathrm{Spec}(\mathbb{C}[\Gamma])$ associated to an additive
submonoid $\Gamma \subseteq \mathbb{R}^n$. -/
@[expose] noncomputable def semigroupAlgScheme (Γ : AddSubmonoid (E (Fin n))) :
    AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (AddMonoidAlgebra ℂ Γ))
lemma semigroupAlgScheme_def (Γ : AddSubmonoid (E (Fin n))) :
    semigroupAlgScheme Γ =
      AlgebraicGeometry.Spec (CommRingCat.of (AddMonoidAlgebra ℂ Γ)) := by rfl

private noncomputable def specIsoOfRingEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) : AlgebraicGeometry.Spec (.of R) ≅ AlgebraicGeometry.Spec (.of S) where
  hom := AlgebraicGeometry.Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  inv := AlgebraicGeometry.Spec.map (CommRingCat.ofHom e.toRingHom)
  hom_inv_id := by
    rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp,
      e.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id]
  inv_hom_id := by
    rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp,
      e.toRingHom_comp_symm_toRingHom, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id]

private lemma closure_subtype_range_eq_top {Γ : AddSubmonoid (E (Fin n))} {a : Fin s → E (Fin n)}
    (ha : AddSubmonoid.closure (Set.range a) = Γ) :
    AddSubmonoid.closure
      (Set.range fun i ↦ (⟨a i, ha ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ)) = ⊤ :=
  top_unique fun ⟨_, hx⟩ _ ↦ AddSubmonoid.closure_induction
    (motive := fun y hy ↦ (⟨y, ha ▸ hy⟩ : Γ) ∈ AddSubmonoid.closure
      (Set.range fun i ↦ (⟨a i, ha ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ)))
    (fun _ ⟨i, hi⟩ ↦ by subst hi; exact AddSubmonoid.subset_closure (Set.mem_range_self i))
    (zero_mem _) (fun _ _ _ _ ↦ add_mem) (ha.symm ▸ hx)

/-- Binomial presentation isomorphism identifying the quotient by the toric ideal of a generating
family `a : Fin s → ℝⁿ` of `Γ` with `ℂ[Γ]`. -/
noncomputable def semigroupPresentationAlgEquiv {Γ : AddSubmonoid (E (Fin n))}
    {a : Fin s → E (Fin n)} (ha : AddSubmonoid.closure (Set.range a) = Γ) :
    (MvPolynomial (Fin s) ℂ ⧸
      TauCeti.toricIdeal ℂ (fun i ↦ (⟨a i, ha ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ))) ≃ₐ[ℂ]
      AddMonoidAlgebra ℂ Γ :=
  TauCeti.quotientToricIdealAlgEquiv ℂ (closure_subtype_range_eq_top ha)

@[simp] theorem semigroupPresentationAlgEquiv_mk {Γ : AddSubmonoid (E (Fin n))}
    {a : Fin s → E (Fin n)} (ha : AddSubmonoid.closure (Set.range a) = Γ)
    (p : MvPolynomial (Fin s) ℂ) :
    semigroupPresentationAlgEquiv ha (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun i ↦ AddMonoidAlgebra.single
        (⟨a i, ha ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ) (1 : ℂ)) p :=
  TauCeti.quotientToricIdealAlgEquiv_mk ℂ (closure_subtype_range_eq_top ha) p

/-- Scheme isomorphism between the affine toric presentation of a generating family
`a : Fin s → ℝⁿ` of `Γ` and `semigroupAlgScheme Γ`. -/
noncomputable def semigroupPresentationSchemeIso {Γ : AddSubmonoid (E (Fin n))}
    {a : Fin s → E (Fin n)} (ha : AddSubmonoid.closure (Set.range a) = Γ) :
    AlgebraicGeometry.Spec (.of (MvPolynomial (Fin s) ℂ ⧸
      TauCeti.toricIdeal ℂ (fun i ↦ (⟨a i, ha ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ)))) ≅
      semigroupAlgScheme Γ :=
  specIsoOfRingEquiv (semigroupPresentationAlgEquiv ha).toRingEquiv

/-- Specialization of `semigroupPresentationSchemeIso` to a minimal generating family of `Γ`. -/
noncomputable def semigroupPresentationSchemeIsoOfMinGen {Γ : AddSubmonoid (E (Fin n))}
    {a : Fin s → E (Fin n)} (ha : IsMinimalGeneratingFamily Γ a) :
    AlgebraicGeometry.Spec (.of (MvPolynomial (Fin s) ℂ ⧸
      TauCeti.toricIdeal ℂ (fun i ↦ (⟨a i, ha.1 ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ)))) ≅
      semigroupAlgScheme Γ :=
  semigroupPresentationSchemeIso ha.1

/-- Canonical `ℂ`-algebra isomorphism identifying `affineToricCoordRing a` with the semigroup
algebra $\mathbb{C}[\Gamma]$ generated by `a`. -/
noncomputable def affineToricCoordRingAlgEquiv (a : Fin s → (Fin n → ℤ))
    {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : AddSubmonoid.closure (Set.range fun i ↦ intVecToEuclidean (a i)) = Γ) :
    affineToricCoordRing a ≃ₐ[ℂ] AddMonoidAlgebra ℂ Γ := by
  let aΓ : Fin s → Γ := fun i ↦
    ⟨intVecToEuclidean (a i), hΓ ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩
  have hideal : MvPolynomial.vanishingIdeal ℂ (affineToricPointSet a) =
      TauCeti.toricIdeal ℂ aΓ := by
    rw [vanishingIdeal_affineToricPointSet]
    exact (TauCeti.toricIdeal_comp_of_injective ℂ a (intVecToEuclidean_injective (n := n))).symm
      |>.trans (TauCeti.toricIdeal_comp_of_injective ℂ aΓ (AddSubmonoid.subtype_injective Γ))
  exact (Ideal.quotientEquivAlgOfEq ℂ hideal).trans (semigroupPresentationAlgEquiv hΓ)

@[simp] theorem affineToricCoordRingAlgEquiv_mk (a : Fin s → (Fin n → ℤ))
    {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : AddSubmonoid.closure (Set.range fun i ↦ intVecToEuclidean (a i)) = Γ)
    (p : MvPolynomial (Fin s) ℂ) :
    affineToricCoordRingAlgEquiv a hΓ (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun i ↦ AddMonoidAlgebra.single
        (⟨intVecToEuclidean (a i), hΓ ▸ AddSubmonoid.subset_closure ⟨i, rfl⟩⟩ : Γ) (1 : ℂ)) p :=
  semigroupPresentationAlgEquiv_mk hΓ p

/-- Scheme isomorphism $Y_{\mathcal{A}} \cong \mathrm{Spec}(\mathbb{C}[\Gamma])$ whenever `a`
generates $\Gamma$. -/
noncomputable def affineToricVarietySchemeIso (a : Fin s → (Fin n → ℤ))
    {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : AddSubmonoid.closure (Set.range fun i ↦ intVecToEuclidean (a i)) = Γ) :
    affineToricVarietyScheme a ≅ semigroupAlgScheme Γ :=
  specIsoOfRingEquiv (affineToricCoordRingAlgEquiv a hΓ).toRingEquiv

/-- Scheme isomorphism $Y_{\mathcal{A}} \cong \mathrm{Spec}(\mathbb{C}[\Gamma])$ when `a` is a
minimal generating family of $\Gamma$. -/
noncomputable def affineToricVarietySchemeIsoOfMinGen (a : Fin s → (Fin n → ℤ))
    {Γ : AddSubmonoid (E (Fin n))}
    (hmin : IsMinimalGeneratingFamily Γ (fun i ↦ intVecToEuclidean (a i))) :
    affineToricVarietyScheme a ≅ semigroupAlgScheme Γ :=
  affineToricVarietySchemeIso a hmin.1

/-- Every finite integer vector family `a : Fin s → (Fin n → ℤ)` generates an affine semigroup in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isAffineSemigroup_closure_intVecToEuclidean (a : Fin s → (Fin n → ℤ)) :
    IsAffineSemigroup (AddSubmonoid.closure (Set.range fun i ↦ intVecToEuclidean (a i))) := by
  classical
  refine ⟨AddSubmonoid.isAddFG_iff.mpr
    ⟨Finset.univ.image (fun i ↦ intVecToEuclidean (a i)), by simp⟩,
    (isEuclideanLattice_stdLattice n).mono ?_⟩
  rw [diffLattice_closure]
  refine (AddSubgroup.closure_le (stdLattice n)).mpr ?_
  rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩

/-- Every affine toric variety $Y_{\mathcal{A}'}$ arises from an affine semigroup $\Gamma$
generated by an inclusion-minimal integer subfamily $\mathcal{A}$ such that both
$Y_{\mathcal{A}'}$ and $Y_{\mathcal{A}}$ are isomorphic to $\mathrm{Spec}(\mathbb{C}[\Gamma])$. -/
theorem exists_minimal_generating_subfamily_affineToricVarietySchemeIso {s' : ℕ}
    (a' : Fin s' → (Fin n → ℤ)) :
    ∃ (Γ : AddSubmonoid (E (Fin n))) (t : ℕ) (a : Fin t → (Fin n → ℤ)),
      IsAffineSemigroup Γ ∧
      AddSubmonoid.closure (Set.range (intVecToEuclidean ∘ a')) = Γ ∧
      Set.range a ⊆ Set.range a' ∧
      Minimal (fun S : Set (E (Fin n)) ↦ AddSubmonoid.closure S = Γ)
        (Set.range (intVecToEuclidean ∘ a)) ∧
      IsMinimalGeneratingFamily Γ (intVecToEuclidean ∘ a) ∧
      (IsPositiveSemigroup Γ →
        Set.range (intVecToEuclidean ∘ a) = (minGenSet Γ : Set (E (Fin n)))) ∧
      Nonempty (affineToricVarietyScheme a' ≅ semigroupAlgScheme Γ) ∧
      Nonempty (affineToricVarietyScheme a ≅ semigroupAlgScheme Γ) := by
  classical
  let Γ := AddSubmonoid.closure (Set.range (intVecToEuclidean ∘ a'))
  let S₀ : Finset (Fin n → ℤ) := Finset.univ.image a'
  let P : Finset (Fin n → ℤ) → Prop := fun T ↦
    T ⊆ S₀ ∧ AddSubmonoid.closure (intVecToEuclidean '' (T : Set (Fin n → ℤ))) = Γ
  have hP₀ : P S₀ := ⟨Finset.Subset.refl _, by simp [S₀, Γ, Set.range_comp]⟩
  obtain ⟨T, ⟨hTS₀, hTgen⟩, hTcard⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ T : Finset (Fin n → ℤ), P T ∧ T.card = k})
      ⟨S₀.card, S₀, hP₀, rfl⟩
  let e := T.equivFin.symm
  let a : Fin T.card → (Fin n → ℤ) := fun i ↦ (e i).1
  have hrange_a : Set.range a = (T : Set (Fin n → ℤ)) :=
    Set.ext fun z ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp [a]⟩⟩
  have hrange_ea : Set.range (intVecToEuclidean ∘ a) =
      intVecToEuclidean '' (T : Set (Fin n → ℤ)) := by rw [Set.range_comp, hrange_a]
  have hinj_ea : Injective (intVecToEuclidean ∘ a) :=
    intVecToEuclidean_injective.comp fun _ _ h ↦ e.injective (Subtype.ext h)
  have hmin_set : Minimal (fun S : Set (E (Fin n)) ↦ AddSubmonoid.closure S = Γ)
      (Set.range (intVecToEuclidean ∘ a)) := by
    refine ⟨hrange_ea ▸ hTgen, fun B hB hBsub ↦ ?_⟩
    rw [hrange_ea] at hBsub ⊢
    let T' : Finset (Fin n → ℤ) := T.filter fun z ↦ intVecToEuclidean z ∈ B
    have hBT' : intVecToEuclidean '' (T' : Set (Fin n → ℤ)) = B := by
      ext y; simp only [T', Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨_, hzB⟩, hzy⟩ ↦ hzy ▸ hzB, fun hyB ↦ ?_⟩
      obtain ⟨z, hzT, rfl⟩ := hBsub hyB; exact ⟨z, ⟨hzT, hyB⟩, rfl⟩
    have hle : T.card ≤ T'.card :=
      hTcard ▸ Nat.sInf_le ⟨T', ⟨(Finset.filter_subset _ T).trans hTS₀, hBT'.symm ▸ hB⟩, rfl⟩
    have heq : T' = T := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) hle
    rw [← hBT', heq]
  have hmin_fam : IsMinimalGeneratingFamily Γ (intVecToEuclidean ∘ a) := by
    refine ⟨hmin_set.prop, fun i hmem ↦ ?_⟩
    let B := (intVecToEuclidean ∘ a) '' {j : Fin T.card | j ≠ i}
    have hBgen : AddSubmonoid.closure B = Γ :=
      le_antisymm (hmin_set.prop ▸ AddSubmonoid.closure_mono (Set.image_subset_range _ _))
        (hmin_set.prop ▸ AddSubmonoid.closure_le.mpr (by
          rintro _ ⟨j, rfl⟩
          exact if hji : j = i then hji ▸ hmem else AddSubmonoid.subset_closure ⟨j, hji, rfl⟩))
    obtain ⟨j, hji, hja⟩ := hmin_set.le_of_le hBgen (Set.image_subset_range _ _) ⟨i, rfl⟩
    exact hji (hinj_ea hja)
  have haff : IsAffineSemigroup Γ := isAffineSemigroup_closure_intVecToEuclidean a'
  refine ⟨Γ, T.card, a, haff, rfl, ?_, hmin_set, hmin_fam,
    fun hpos ↦ ((isMinimalGeneratingFamily_iff ⟨haff, hpos⟩).mp hmin_fam).2,
    ⟨affineToricVarietySchemeIso a' rfl⟩, ⟨affineToricVarietySchemeIso a hmin_set.prop⟩⟩
  rw [hrange_a]; intro z hz; simpa [S₀] using hTS₀ hz

end ToricVarieties

/-! ### 2. Monomial Gradings, Unrestricted Counterexample, and Dual-Semigroup Bijection -/

section MonomialGradings

/-- `IsAlgebraNatGrading 𝒜` states that `𝒜 : ℕ → Submodule R A` equips the `R`-algebra `A` with an
internal `ℕ`-graded algebra decomposition (`1 ∈ 𝒜 0`, `𝒜 i * 𝒜 j ≤ 𝒜 (i + j)`, and
`DirectSum.IsInternal 𝒜`). -/
def IsAlgebraNatGrading {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) : Prop :=
  (1 : A) ∈ 𝒜 0 ∧ (∀ i j, 𝒜 i * 𝒜 j ≤ 𝒜 (i + j)) ∧ DirectSum.IsInternal 𝒜
lemma isAlgebraNatGrading_def {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) :
    IsAlgebraNatGrading 𝒜 =
      ((1 : A) ∈ 𝒜 0 ∧ (∀ i j, 𝒜 i * 𝒜 j ≤ 𝒜 (i + j)) ∧ DirectSum.IsInternal 𝒜) := by rfl

@[simp, grind =] theorem isAlgebraNatGrading_iff {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} :
    IsAlgebraNatGrading 𝒜 ↔
      (1 : A) ∈ 𝒜 0 ∧ (∀ i j, 𝒜 i * 𝒜 j ≤ 𝒜 (i + j)) ∧ DirectSum.IsInternal 𝒜 := by rfl

/-- `IsAlgebraNatGrading 𝒜` holds if and only if `GradedAlgebra 𝒜` is nonempty. -/
theorem isAlgebraNatGrading_iff_nonempty_gradedAlgebra {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) :
    IsAlgebraNatGrading 𝒜 ↔ Nonempty (GradedAlgebra 𝒜) := by
  rw [isAlgebraNatGrading_iff]
  refine ⟨fun ⟨h1, hmul, hint⟩ ↦ ?_, fun ⟨_⟩ ↦
    ⟨SetLike.one_mem_graded 𝒜,
     fun _ _ ↦ Submodule.mul_le.mpr fun _ hx _ hy ↦ SetLike.mul_mem_graded hx hy,
     DirectSum.Decomposition.isInternal 𝒜⟩⟩
  let _ : SetLike.GradedMonoid 𝒜 :=
    { one_mem := h1
      mul_mem := fun _ _ _ _ hx hy ↦ hmul _ _ (Submodule.mul_mem_mul hx hy) }
  exact ⟨hint.gradedAlgebra⟩

private lemma isAlgebraNatGrading_comap_algEquiv {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {ℳ : ℕ → Submodule R B}
    (hℳ : IsAlgebraNatGrading ℳ) :
    IsAlgebraNatGrading (fun d ↦ (ℳ d).comap e.toLinearMap) := by
  obtain ⟨h1, hmul, hint⟩ := isAlgebraNatGrading_iff.mp hℳ
  rw [isAlgebraNatGrading_iff]
  refine ⟨by simp [h1], fun i j ↦ Submodule.mul_le.mpr fun x hx y hy ↦ ?_, ?_⟩
  · simp only [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_mul] at hx hy ⊢
    exact hmul i j (Submodule.mul_mem_mul hx hy)
  · let f : ∀ d, ↥((ℳ d).comap e.toLinearMap) ≃ₗ[R] ↥(ℳ d) := fun d ↦
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1)
        invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    have hcomp : (e.toLinearMap.comp
        (DirectSum.coeLinearMap fun d ↦ (ℳ d).comap e.toLinearMap) : (⨁ d, _) →ₗ[R] B) =
        (DirectSum.coeLinearMap ℳ).comp (DirectSum.lmap fun d ↦ (f d).toLinearMap) := by
      ext d x; simp [f]
    have hbij_lmap : Bijective (DirectSum.lmap fun d ↦ (f d).toLinearMap) :=
      ⟨fun x y h ↦ DirectSum.ext fun d ↦
        (f d).injective (by simpa using congrArg (fun z ↦ z d) h),
       fun y ↦ ⟨DirectSum.lmap (fun d ↦ (f d).symm.toLinearMap) y, by ext d; simp⟩⟩
    have hbij_lhs : Bijective (e.toLinearMap.comp
        (DirectSum.coeLinearMap fun d ↦ (ℳ d).comap e.toLinearMap)) :=
      hcomp ▸ hint.comp hbij_lmap
    exact ⟨fun _ _ h ↦ hbij_lhs.1 (congrArg e h),
      fun a ↦ let ⟨z, hz⟩ := hbij_lhs.2 (e a); ⟨z, e.injective hz⟩⟩

/-- `IsMonomialNatGrading Γ 𝒜` states that `𝒜` is an `ℕ`-grading of `ℂ[Γ]` in which every
character monomial $\chi^m$ (`m : Γ`) belongs to some homogeneous piece `𝒜 d`. -/
def IsMonomialNatGrading {n : ℕ} (Γ : AddSubmonoid (E (Fin n)))
    (𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)) : Prop :=
  IsAlgebraNatGrading 𝒜 ∧ ∀ m : Γ, ∃ d : ℕ, AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 d
lemma isMonomialNatGrading_def {n : ℕ} (Γ : AddSubmonoid (E (Fin n)))
    (𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)) :
    IsMonomialNatGrading Γ 𝒜 =
      (IsAlgebraNatGrading 𝒜 ∧
        ∀ m : Γ, ∃ d : ℕ, AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 d) := by rfl

@[simp, grind =] theorem isMonomialNatGrading_iff {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)} :
    IsMonomialNatGrading Γ 𝒜 ↔
      IsAlgebraNatGrading 𝒜 ∧ ∀ m : Γ, ∃ d : ℕ, AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 d := by rfl

/-- For any additive homomorphism `φ : Γ →+ ℕ`, `AddMonoidAlgebra.gradeBy ℂ φ` is a monomial
`ℕ`-grading of `ℂ[Γ]`. -/
theorem isMonomialNatGrading_gradeBy {n : ℕ} {Γ : AddSubmonoid (E (Fin n))} (φ : Γ →+ ℕ) :
    IsMonomialNatGrading Γ (AddMonoidAlgebra.gradeBy ℂ φ) :=
  isMonomialNatGrading_iff.mpr
    ⟨(isAlgebraNatGrading_iff_nonempty_gradedAlgebra _).mpr ⟨inferInstance⟩,
     fun m ↦ ⟨φ m, AddMonoidAlgebra.single_mem_gradeBy φ m 1⟩⟩

/-- An `ℕ`-grading of `ℂ[Γ]` in which every generator monomial $\chi^a$ (`a ∈ S`) is homogeneous
is automatically a monomial `ℕ`-grading on all of `Γ`. -/
theorem isMonomialNatGrading_of_closure_eq {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {S : Set (E (Fin n))} (hS : AddSubmonoid.closure S = Γ)
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)} (h𝒜 : IsAlgebraNatGrading 𝒜)
    (hgen : ∀ a (haS : a ∈ S), ∃ d : ℕ,
      AddMonoidAlgebra.single (⟨a, hS ▸ AddSubmonoid.subset_closure haS⟩ : Γ) (1 : ℂ) ∈ 𝒜 d) :
    IsMonomialNatGrading Γ 𝒜 := by
  obtain ⟨h1, hmul, _⟩ := isAlgebraNatGrading_iff.mp h𝒜
  refine isMonomialNatGrading_iff.mpr ⟨h𝒜, fun ⟨m, hm⟩ ↦ AddSubmonoid.closure_induction
    (motive := fun x hx ↦ ∃ d : ℕ,
      AddMonoidAlgebra.single (⟨x, hS ▸ hx⟩ : Γ) (1 : ℂ) ∈ 𝒜 d)
    (fun a haS ↦ hgen a haS)
    ⟨0, by
      have h0 : (⟨0, hS ▸ zero_mem _⟩ : Γ) = 0 := rfl
      rw [h0]; simpa [AddMonoidAlgebra.one_def] using h1⟩
    (fun x y hx hy ⟨dx, hdx⟩ ⟨dy, hdy⟩ ↦ ⟨dx + dy, ?_⟩) (hS.symm ▸ hm)⟩
  have hxy : AddMonoidAlgebra.single (⟨x, hS ▸ hx⟩ : Γ) (1 : ℂ) *
      AddMonoidAlgebra.single (⟨y, hS ▸ hy⟩ : Γ) (1 : ℂ) =
      AddMonoidAlgebra.single (⟨x + y, hS ▸ add_mem hx hy⟩ : Γ) (1 : ℂ) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]; rfl
  exact hxy ▸ hmul dx dy (Submodule.mul_mem_mul hdx hdy)

/-- The 1D positive normal affine semigroup $\mathbb{Z}_+ \subseteq \mathbb{R}^1$ generated by
`1`, used as the concrete carrier refuting unrestricted `ℕ`-gradings. -/
noncomputable def natRaySemigroup : AddSubmonoid (E (Fin 1)) :=
  AddSubmonoid.closure {intVecToEuclidean ![1]}
lemma natRaySemigroup_def :
    natRaySemigroup = AddSubmonoid.closure {intVecToEuclidean ![1]} := by rfl

/-- The canonical generator `1 ∈ natRaySemigroup`. -/
noncomputable def natRayGen : natRaySemigroup :=
  ⟨intVecToEuclidean ![1], AddSubmonoid.subset_closure rfl⟩
@[simp, grind =] theorem coe_natRayGen :
    (natRayGen : E (Fin 1)) = intVecToEuclidean ![1] := by rfl

private lemma mem_natRaySemigroup_iff {v : E (Fin 1)} :
    v ∈ natRaySemigroup ↔ ∃ k : ℕ, k • intVecToEuclidean ![1] = v := by
  rw [natRaySemigroup_def, AddSubmonoid.mem_closure_singleton]

private noncomputable def natRayAddEquiv : ℕ ≃+ natRaySemigroup :=
  AddEquiv.ofBijective
    ({ toFun := fun k ↦ ⟨k • intVecToEuclidean ![1],
         natRaySemigroup_def ▸ nsmul_mem (AddSubmonoid.subset_closure rfl) k⟩
       map_zero' := Subtype.ext (zero_smul ℕ _)
       map_add' := fun a b ↦ Subtype.ext (add_smul a b _) } : ℕ →+ natRaySemigroup)
    ⟨fun _ _ h ↦ Nat.cast_injective (R := ℝ)
        (by simpa using congrArg (fun v : E (Fin 1) ↦ v 0) (congrArg Subtype.val h)),
     fun ⟨_, hv⟩ ↦ let ⟨k, hk⟩ := mem_natRaySemigroup_iff.mp hv; ⟨k, Subtype.ext hk⟩⟩

private lemma diffLattice_natRaySemigroup : diffLattice natRaySemigroup = stdLattice 1 := by
  rw [natRaySemigroup_def, diffLattice_closure]
  refine le_antisymm ((AddSubgroup.closure_le _).mpr fun _ h ↦ h ▸ ⟨![1], rfl⟩) ?_
  rintro _ ⟨z, rfl⟩
  rw [show intVecToEuclidean z = z 0 • intVecToEuclidean ![1] by
    rw [← map_zsmul]; congr 1; ext i; fin_cases i; simp]
  exact zsmul_mem (AddSubgroup.subset_closure rfl) (z 0)

/-- `natRaySemigroup` ($\mathbb{Z}_+ \subseteq \mathbb{R}^1$) is a positive affine semigroup. -/
theorem isPositiveAffineSemigroup_natRaySemigroup :
    IsPositiveAffineSemigroup natRaySemigroup := by
  refine ⟨⟨AddSubmonoid.isAddFG_iff.mpr ⟨{intVecToEuclidean ![1]}, by simp [natRaySemigroup_def]⟩,
    diffLattice_natRaySemigroup.symm ▸ isEuclideanLattice_stdLattice 1⟩, fun x hx hnx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_natRaySemigroup_iff.mp hx
  obtain ⟨b, hb⟩ := mem_natRaySemigroup_iff.mp hnx
  have h0 := congrArg (fun v : E (Fin 1) ↦ v 0) hb
  simp only [PiLp.smul_apply, PiLp.neg_apply, intVecToEuclidean_apply, Matrix.cons_val_zero,
    Int.cast_one, nsmul_eq_mul, mul_one] at h0
  have hab : a + b = 0 := by exact_mod_cast (by linarith : (a : ℝ) + (b : ℝ) = 0)
  simp [show a = 0 by omega]

/-- `natRaySemigroup` ($\mathbb{Z}_+ \subseteq \mathbb{R}^1$) is a normal affine semigroup. -/
theorem isNormalSemigroup_natRaySemigroup : IsNormalSemigroup natRaySemigroup := by
  refine le_antisymm (le_semigroupNormalization _) fun v hv ↦ ?_
  rw [mem_semigroupNormalization_iff, diffLattice_natRaySemigroup, mem_stdLattice_iff,
    natRaySemigroup_def, realCone_closure] at hv
  obtain ⟨⟨z, rfl⟩, hcone⟩ := hv
  have hf : intVecToEuclidean ![1] ∈
      ambientDualCone (PointedCone.hull ℝ ({intVecToEuclidean ![1]} : Set (E (Fin 1)))) := by
    rw [mem_ambientDualCone_hull_iff]; rintro x rfl; simp
  have hR := hf _ hcone; rw [inner_intVecToEuclidean] at hR
  have hz0 : 0 ≤ z 0 := by exact_mod_cast (by simpa [dotProduct] using hR : (0 : ℝ) ≤ z 0)
  refine mem_natRaySemigroup_iff.mpr ⟨(z 0).toNat, ?_⟩
  rw [← map_nsmul]; congr 1; ext i; fin_cases i; simp; omega

/-- Canonical `ℂ`-algebra isomorphism identifying `AddMonoidAlgebra ℂ natRaySemigroup` with
`Polynomial ℂ`. -/
noncomputable def natRayAlgEquivPoly :
    AddMonoidAlgebra ℂ natRaySemigroup ≃ₐ[ℂ] Polynomial ℂ :=
  AddMonoidAlgebra.domCongr ℂ ℂ natRayAddEquiv.symm

private noncomputable def polyShiftAlgEquiv (c : ℂ) : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (Polynomial.X - Polynomial.C c))
    (Polynomial.aeval (Polynomial.X + Polynomial.C c))
    (Polynomial.algHom_ext (by simp)) (Polynomial.algHom_ext (by simp))

/-- `ℂ`-algebra equivalence transporting `AddMonoidAlgebra ℂ natRaySemigroup` along
$X \mapsto X - c$ to `AddMonoidAlgebra ℂ ℕ`. -/
noncomputable def natRayShiftAuto (c : ℂ) :
    AddMonoidAlgebra ℂ natRaySemigroup ≃ₐ[ℂ] AddMonoidAlgebra ℂ ℕ :=
  natRayAlgEquivPoly.trans (polyShiftAlgEquiv c)

/-- Shifted `ℂ`-algebra `ℕ`-grading on `AddMonoidAlgebra ℂ natRaySemigroup` obtained by pulling
back the standard degree grading along $X \mapsto X - c$ for `c : ℂ`. -/
noncomputable def shiftedNatGrading (c : ℂ) :
    ℕ → Submodule ℂ (AddMonoidAlgebra ℂ natRaySemigroup) :=
  fun d ↦ (AddMonoidAlgebra.grade ℂ d).comap (natRayShiftAuto c).toLinearMap
lemma shiftedNatGrading_def (c : ℂ) (d : ℕ) :
    shiftedNatGrading c d =
      (AddMonoidAlgebra.grade ℂ d).comap (natRayShiftAuto c).toLinearMap := by rfl

/-- For every `c : ℂ`, `shiftedNatGrading c` is a valid `ℂ`-algebra `ℕ`-grading of
`AddMonoidAlgebra ℂ natRaySemigroup`. -/
theorem isAlgebraNatGrading_shiftedNatGrading (c : ℂ) :
    IsAlgebraNatGrading (shiftedNatGrading c) :=
  isAlgebraNatGrading_comap_algEquiv (natRayShiftAuto c)
    ((isAlgebraNatGrading_iff_nonempty_gradedAlgebra _).mpr ⟨inferInstance⟩)

private lemma natRayShiftAuto_natRayGen (c : ℂ) :
    natRayShiftAuto c (AddMonoidAlgebra.single natRayGen (1 : ℂ)) =
      AddMonoidAlgebra.single 1 (1 : ℂ) - AddMonoidAlgebra.single 0 c := by
  have hgen : natRayGen = natRayAddEquiv 1 :=
    Subtype.ext (by rw [coe_natRayGen]; exact (one_smul ℕ (intVecToEuclidean ![1])).symm)
  rw [hgen]
  simp only [natRayShiftAuto, natRayAlgEquivPoly, polyShiftAlgEquiv, AlgEquiv.trans_apply,
    AddMonoidAlgebra.domCongr_single, AddEquiv.symm_apply_apply, AlgEquiv.ofAlgHom_apply]
  have hX : AddMonoidAlgebra.single (1 : ℕ) (1 : ℂ) = Polynomial.X :=
    Polynomial.X_eq_single.symm
  have hC : (Polynomial.C c : Polynomial ℂ) = AddMonoidAlgebra.single (0 : ℕ) c := by
    rw [← Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hX, Polynomial.aeval_X, ← hX, hC]

/-- In `shiftedNatGrading 1`, the generator monomial $\chi^1$ of `ℂ[natRaySemigroup]` does not lie
in any single graded piece `shiftedNatGrading 1 d`. -/
theorem natRayGenerator_notMem_shiftedNatGrading_one (d : ℕ) :
    AddMonoidAlgebra.single natRayGen (1 : ℂ) ∉ shiftedNatGrading 1 d := by
  rw [shiftedNatGrading_def, Submodule.mem_comap, AlgEquiv.toLinearMap_apply,
    natRayShiftAuto_natRayGen, AddMonoidAlgebra.mem_grade_iff]
  intro hsub
  have hd0 : 0 = d := Finset.mem_singleton.mp (hsub (by rw [Finsupp.mem_support_iff]; simp))
  have hd1 : 1 = d := Finset.mem_singleton.mp (hsub (by rw [Finsupp.mem_support_iff]; simp))
  omega

/-- Explicit counterexample showing there exists a `ℂ`-algebra `ℕ`-grading of
`AddMonoidAlgebra ℂ natRaySemigroup` that is not a monomial `ℕ`-grading. -/
theorem lem_dual_gives_gradings_false_unrestricted :
    ∃ 𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ natRaySemigroup),
      IsAlgebraNatGrading 𝒜 ∧ ¬ IsMonomialNatGrading natRaySemigroup 𝒜 :=
  ⟨shiftedNatGrading 1, isAlgebraNatGrading_shiftedNatGrading 1, fun hmon ↦
    let ⟨d, hd⟩ := (isMonomialNatGrading_iff.mp hmon).2 natRayGen
    natRayGenerator_notMem_shiftedNatGrading_one d hd⟩

/-- Distinct complex shifts yield distinct `ℕ`-gradings of `ℂ[natRaySemigroup]`. -/
theorem shiftedNatGrading_injective : Injective shiftedNatGrading := fun c₁ c₂ heq ↦ by
  let g : AddMonoidAlgebra ℂ natRaySemigroup :=
    AddMonoidAlgebra.single natRayGen (1 : ℂ) + AddMonoidAlgebra.single 0 c₂
  have hg_img : ∀ c : ℂ, natRayShiftAuto c g =
      AddMonoidAlgebra.single 1 (1 : ℂ) + AddMonoidAlgebra.single 0 (c₂ - c) := fun c ↦ by
    have h0 : natRayShiftAuto c (AddMonoidAlgebra.single (0 : natRaySemigroup) c₂) =
        AddMonoidAlgebra.single (0 : ℕ) c₂ := by
      calc
        natRayShiftAuto c (AddMonoidAlgebra.single (0 : natRaySemigroup) c₂)
            = natRayShiftAuto c (c₂ • (1 : AddMonoidAlgebra ℂ natRaySemigroup)) := by
              rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        _ = c₂ • (1 : AddMonoidAlgebra ℂ ℕ) := by rw [map_smul, map_one]
        _ = AddMonoidAlgebra.single (0 : ℕ) c₂ := by
              rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [map_add, natRayShiftAuto_natRayGen, h0]
    ext k; simp [sub_eq_add_neg, add_comm, add_left_comm]
  have hmem₂ : g ∈ shiftedNatGrading c₂ 1 := by
    rw [shiftedNatGrading_def, Submodule.mem_comap, AlgEquiv.toLinearMap_apply, hg_img c₂,
      sub_self, AddMonoidAlgebra.single_zero, add_zero]
    exact AddMonoidAlgebra.single_mem_grade 1 (1 : ℂ)
  have hmem₁ : g ∈ shiftedNatGrading c₁ 1 := congrFun heq 1 ▸ hmem₂
  rw [shiftedNatGrading_def, Submodule.mem_comap, AlgEquiv.toLinearMap_apply, hg_img c₁,
    AddMonoidAlgebra.mem_grade_iff] at hmem₁
  by_contra hcne
  have h0 : (0 : ℕ) ∈ (AddMonoidAlgebra.single 1 (1 : ℂ) +
      AddMonoidAlgebra.single 0 (c₂ - c₁)).coeff.support := by
    rw [Finsupp.mem_support_iff]; simp [sub_eq_zero, Ne.symm hcne]
  exact absurd (Finset.mem_singleton.mp (hmem₁ h0)) (by decide)

private lemma countable_dualSemigroup_natRaySemigroup :
    Countable (dualSemigroup natRaySemigroup) := by
  let haff : IsAffineSemigroup natRaySemigroup := isPositiveAffineSemigroup_natRaySemigroup.1
  have hinj : Injective (fun y : dualSemigroup natRaySemigroup ↦
      dualSemigroupEquivHom haff y (natRayAddEquiv 1)) := fun y₁ y₂ h ↦ by
    dsimp only at h
    refine (dualSemigroupEquivHom haff).injective (AddMonoidHom.ext fun x ↦ ?_)
    obtain ⟨k, rfl⟩ := natRayAddEquiv.surjective x
    rw [show natRayAddEquiv k = k • natRayAddEquiv 1 by rw [← map_nsmul, smul_eq_mul, mul_one],
      map_nsmul, map_nsmul, h]
  exact hinj.countable

/-- There is no bijection between `dualSemigroup natRaySemigroup` and unrestricted `ℂ`-algebra
`ℕ`-gradings of `AddMonoidAlgebra ℂ natRaySemigroup`. -/
theorem isEmpty_equiv_dualSemigroup_algebraNatGrading :
    IsEmpty (dualSemigroup natRaySemigroup ≃
      {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ natRaySemigroup) // IsAlgebraNatGrading 𝒜}) := by
  refine ⟨fun e ↦ not_countable_complex ?_⟩
  have _ := countable_dualSemigroup_natRaySemigroup
  have _ := e.symm.injective.countable
  have hinj : Injective (fun c : ℂ ↦
      (⟨shiftedNatGrading c, isAlgebraNatGrading_shiftedNatGrading c⟩ :
        {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ natRaySemigroup) // IsAlgebraNatGrading 𝒜})) :=
    fun _ _ h ↦ shiftedNatGrading_injective (congrArg Subtype.val h)
  have _ := hinj.countable
  exact Set.countable_univ

private lemma single_degree_unique {M : Type*} [AddMonoid M]
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ M)} (h𝒜 : IsAlgebraNatGrading 𝒜)
    {m : M} {d₁ d₂ : ℕ} (h₁ : AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 d₁)
    (h₂ : AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 d₂) : d₁ = d₂ := by
  obtain ⟨h1, hmul, hint⟩ := isAlgebraNatGrading_iff.mp h𝒜
  let _ : SetLike.GradedMonoid 𝒜 :=
    { one_mem := h1
      mul_mem := fun _ _ _ _ hx hy ↦ hmul _ _ (Submodule.mul_mem_mul hx hy) }
  let _ : GradedAlgebra 𝒜 := hint.gradedAlgebra
  refine DirectSum.degree_eq_of_mem_mem 𝒜 h₁ h₂ fun h0 ↦ ?_
  have hc := congrArg (fun p : AddMonoidAlgebra ℂ M ↦ p.coeff m) h0
  simp at hc

private noncomputable def monomialDegHom {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)} (h𝒜 : IsMonomialNatGrading Γ 𝒜) :
    Γ →+ ℕ where
  toFun m := ((isMonomialNatGrading_iff.mp h𝒜).2 m).choose
  map_zero' := by
    obtain ⟨halg, hmon⟩ := isMonomialNatGrading_iff.mp h𝒜
    exact single_degree_unique halg (hmon 0).choose_spec
      (by simpa [AddMonoidAlgebra.one_def] using (isAlgebraNatGrading_iff.mp halg).1)
  map_add' m₁ m₂ := by
    obtain ⟨halg, hmon⟩ := isMonomialNatGrading_iff.mp h𝒜
    have hmul : AddMonoidAlgebra.single m₁ (1 : ℂ) * AddMonoidAlgebra.single m₂ (1 : ℂ) =
        AddMonoidAlgebra.single (m₁ + m₂) (1 : ℂ) := by
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
    exact single_degree_unique halg (hmon (m₁ + m₂)).choose_spec
      (hmul ▸ (isAlgebraNatGrading_iff.mp halg).2.1 _ _
        (Submodule.mul_mem_mul (hmon m₁).choose_spec (hmon m₂).choose_spec))

private lemma single_mem_monomialDegHom {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)} (h𝒜 : IsMonomialNatGrading Γ 𝒜) (m : Γ) :
    AddMonoidAlgebra.single m (1 : ℂ) ∈ 𝒜 (monomialDegHom h𝒜 m) :=
  ((isMonomialNatGrading_iff.mp h𝒜).2 m).choose_spec

private lemma gradeBy_monomialDegHom_eq {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)} (h𝒜 : IsMonomialNatGrading Γ 𝒜) :
    AddMonoidAlgebra.gradeBy ℂ (monomialDegHom h𝒜) = 𝒜 := by
  let φ := monomialDegHom h𝒜
  have hle : ∀ j : ℕ, AddMonoidAlgebra.gradeBy ℂ φ j ≤ 𝒜 j := fun j x hx ↦ by
    rw [AddMonoidAlgebra.mem_gradeBy_iff] at hx
    rw [show x = x.coeff.sum fun m c ↦ c • AddMonoidAlgebra.single m (1 : ℂ) by
      ext m; simp [AddMonoidAlgebra.smul_single], Finsupp.sum]
    exact Submodule.sum_mem (𝒜 j) fun m hm ↦
      Submodule.smul_mem (𝒜 j) (x.coeff m) (hx hm ▸ single_mem_monomialDegHom h𝒜 m)
  ext d x
  refine ⟨fun hx ↦ hle d hx, fun hx ↦ ?_⟩
  let z := DirectSum.decompose (AddMonoidAlgebra.gradeBy ℂ φ) x
  let z' : ⨁ j, 𝒜 j := DirectSum.lmap (fun j ↦ Submodule.inclusion (hle j)) z
  have hcomp : (DirectSum.coeLinearMap 𝒜).comp
      (DirectSum.lmap fun j ↦ Submodule.inclusion (hle j)) =
      DirectSum.coeLinearMap (AddMonoidAlgebra.gradeBy ℂ φ) := by ext j y; simp
  have hz'_sum : DirectSum.coeLinearMap 𝒜 z' =
      DirectSum.coeLinearMap 𝒜 (DirectSum.of (fun j ↦ 𝒜 j) d ⟨x, hx⟩) :=
    (DFunLike.congr_fun hcomp z).trans <|
      ((DirectSum.decompose (AddMonoidAlgebra.gradeBy ℂ φ)).left_inv x).trans (by simp)
  have hint := (isAlgebraNatGrading_iff.mp (isMonomialNatGrading_iff.mp h𝒜).1).2.2
  have hzeq : z' = DirectSum.of (fun j ↦ 𝒜 j) d ⟨x, hx⟩ := hint.1 hz'_sum
  have hcoord : (z d : AddMonoidAlgebra ℂ Γ) = x := by
    simpa [z'] using congrArg (fun w : ⨁ j, 𝒜 j ↦ (w d : AddMonoidAlgebra ℂ Γ)) hzeq
  exact hcoord ▸ (z d).2

/-- Canonical bijection between `dualSemigroup Γ` of an affine semigroup `Γ` and the monomial
`ℕ`-gradings of its coordinate ring `AddMonoidAlgebra ℂ Γ`. -/
noncomputable def dualSemigroupEquivMonomialNatGrading {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) :
    dualSemigroup Γ ≃
      {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ) // IsMonomialNatGrading Γ 𝒜} where
  toFun y := ⟨AddMonoidAlgebra.gradeBy ℂ (dualSemigroupEquivHom hΓ y),
    isMonomialNatGrading_gradeBy (dualSemigroupEquivHom hΓ y)⟩
  invFun g := (dualSemigroupEquivHom hΓ).symm (monomialDegHom g.2)
  left_inv y := by
    let hmon := isMonomialNatGrading_gradeBy (dualSemigroupEquivHom hΓ y)
    have hdeg : monomialDegHom hmon = dualSemigroupEquivHom hΓ y := AddMonoidHom.ext fun m ↦
      single_degree_unique
        ((isAlgebraNatGrading_iff_nonempty_gradedAlgebra _).mpr ⟨inferInstance⟩)
        (single_mem_monomialDegHom hmon m)
        (AddMonoidAlgebra.single_mem_gradeBy (dualSemigroupEquivHom hΓ y) m 1)
    dsimp only; rw [hdeg, AddEquiv.symm_apply_apply]
  right_inv g := Subtype.ext <| by
    dsimp only; rw [AddEquiv.apply_symm_apply, gradeBy_monomialDegHom_eq g.2]

@[simp] theorem coe_dualSemigroupEquivMonomialNatGrading_apply {n : ℕ}
    {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ) (y : dualSemigroup Γ) :
    (dualSemigroupEquivMonomialNatGrading hΓ y :
      ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ)) =
      AddMonoidAlgebra.gradeBy ℂ (dualSemigroupEquivHom hΓ y) := by rfl

@[simp] theorem dualSemigroupEquivMonomialNatGrading_symm_gradeBy {n : ℕ}
    {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsAffineSemigroup Γ) (φ : Γ →+ ℕ)
    (hφ : IsMonomialNatGrading Γ (AddMonoidAlgebra.gradeBy ℂ φ)) :
    (dualSemigroupEquivMonomialNatGrading hΓ).symm ⟨AddMonoidAlgebra.gradeBy ℂ φ, hφ⟩ =
      (dualSemigroupEquivHom hΓ).symm φ := by
  apply (dualSemigroupEquivMonomialNatGrading hΓ).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (by
    rw [coe_dualSemigroupEquivMonomialNatGrading_apply, AddEquiv.apply_symm_apply])

/-- Membership in the `d`-th graded piece associated to `y : dualSemigroup Γ` holds iff every
monomial exponent `m` in the support satisfies `⟨m, y⟩ = d`. -/
theorem mem_dualSemigroupEquivMonomialNatGrading_iff {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) (y : dualSemigroup Γ) (d : ℕ) (p : AddMonoidAlgebra ℂ Γ) :
    p ∈ (dualSemigroupEquivMonomialNatGrading hΓ y).1 d ↔
      ∀ m ∈ p.coeff.support, ⟪(m : E (Fin n)), (y : E (Fin n))⟫_ℝ = (d : ℝ) := by
  rw [coe_dualSemigroupEquivMonomialNatGrading_apply, AddMonoidAlgebra.mem_gradeBy_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hd : dualSemigroupEquivHom hΓ y m = d := h hm
    rw [← hd, coe_dualSemigroupEquivHom_apply]
  · exact Nat.cast_injective (R := ℝ) ((coe_dualSemigroupEquivHom_apply hΓ y m).trans (h m hm))

/-- Under `(dualSemigroupEquivMonomialNatGrading hΓ).symm`, the monomial $\chi^m$ has degree
`dualSemigroupEquivHom hΓ ((dualSemigroupEquivMonomialNatGrading hΓ).symm g) m`. -/
@[simp] theorem single_mem_monomialNatGrading_iff {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ)
    (g : {𝒜 : ℕ → Submodule ℂ (AddMonoidAlgebra ℂ Γ) // IsMonomialNatGrading Γ 𝒜})
    (m : Γ) (d : ℕ) :
    AddMonoidAlgebra.single m (1 : ℂ) ∈ g.1 d ↔
      dualSemigroupEquivHom hΓ ((dualSemigroupEquivMonomialNatGrading hΓ).symm g) m = d := by
  conv_lhs => rw [← (dualSemigroupEquivMonomialNatGrading hΓ).apply_symm_apply g]
  rw [coe_dualSemigroupEquivMonomialNatGrading_apply, AddMonoidAlgebra.mem_gradeBy_iff,
    show ((AddMonoidAlgebra.single m (1 : ℂ)).coeff.support : Set Γ) = {m} by ext x; simp,
    Set.singleton_subset_iff, Set.mem_preimage, Set.mem_singleton_iff]

end MonomialGradings

/-! ### 3. Toric Morphisms, Grading Lifts, and Minimal Embedding Dimension -/

section GradingLifts
variable {n m : ℕ}

/-- Coordinate `ℂ`-algebra homomorphism $\mathbb{C}[\Gamma_1] \to \mathbb{C}[\Gamma_2]$ induced
by a semigroup homomorphism $\psi : \Gamma_1 \to+ \Gamma_2$. -/
noncomputable def toricCoordHom {Γ₁ : AddSubmonoid (E (Fin n))} {Γ₂ : AddSubmonoid (E (Fin m))}
    (ψ : Γ₁ →+ Γ₂) : AddMonoidAlgebra ℂ Γ₁ →ₐ[ℂ] AddMonoidAlgebra ℂ Γ₂ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ ψ
lemma toricCoordHom_def {Γ₁ : AddSubmonoid (E (Fin n))} {Γ₂ : AddSubmonoid (E (Fin m))}
    (ψ : Γ₁ →+ Γ₂) : toricCoordHom ψ = AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ ψ := by rfl

@[simp, grind =] theorem toricCoordHom_single {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} (ψ : Γ₁ →+ Γ₂) (x : Γ₁) (c : ℂ) :
    toricCoordHom ψ (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single (ψ x) c := by
  simp [toricCoordHom]

@[simp] theorem toricCoordHom_id (Γ : AddSubmonoid (E (Fin n))) :
    toricCoordHom (AddMonoidHom.id Γ) = AlgHom.id ℂ (AddMonoidAlgebra ℂ Γ) := by
  simp [toricCoordHom]

@[simp] theorem toricCoordHom_comp {p : ℕ} {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {Γ₃ : AddSubmonoid (E (Fin p))}
    (ψ : Γ₁ →+ Γ₂) (φ : Γ₂ →+ Γ₃) :
    toricCoordHom (φ.comp ψ) = (toricCoordHom φ).comp (toricCoordHom ψ) := by
  simp [toricCoordHom]

/-- Toric scheme morphism $\mathrm{Spec}(\mathbb{C}[\Gamma_2]) \to
\mathrm{Spec}(\mathbb{C}[\Gamma_1])$ induced contravariantly by a semigroup homomorphism
$\psi : \Gamma_1 \to+ \Gamma_2$. -/
noncomputable def toricSchemeMorphism {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} (ψ : Γ₁ →+ Γ₂) :
    semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁ :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (toricCoordHom ψ).toRingHom)
lemma toricSchemeMorphism_def {Γ₁ : AddSubmonoid (E (Fin n))} {Γ₂ : AddSubmonoid (E (Fin m))}
    (ψ : Γ₁ →+ Γ₂) : toricSchemeMorphism ψ =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (toricCoordHom ψ).toRingHom) := by rfl

@[simp] theorem toricSchemeMorphism_id (Γ : AddSubmonoid (E (Fin n))) :
    toricSchemeMorphism (AddMonoidHom.id Γ) = 𝟙 (semigroupAlgScheme Γ) := by
  rw [toricSchemeMorphism_def, toricCoordHom_id]
  dsimp only [semigroupAlgScheme]
  exact AlgebraicGeometry.Spec.map_id _

/-- Contravariant functoriality of `toricSchemeMorphism` under composition of semigroup
homomorphisms. -/
theorem toricSchemeMorphism_comp {p : ℕ} {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {Γ₃ : AddSubmonoid (E (Fin p))}
    (ψ : Γ₁ →+ Γ₂) (φ : Γ₂ →+ Γ₃) :
    toricSchemeMorphism (φ.comp ψ) = toricSchemeMorphism φ ≫ toricSchemeMorphism ψ := by
  rw [toricSchemeMorphism_def, toricSchemeMorphism_def, toricSchemeMorphism_def,
    toricCoordHom_comp]
  dsimp only [semigroupAlgScheme]
  exact AlgebraicGeometry.Spec.map_comp
    (CommRingCat.ofHom (toricCoordHom ψ).toRingHom)
    (CommRingCat.ofHom (toricCoordHom φ).toRingHom)

/-- `toricSchemeMorphism` is injective: the underlying semigroup homomorphism `ψ : Γ₁ →+ Γ₂` is
uniquely determined by its induced scheme morphism on `Spec`. -/
theorem toricSchemeMorphism_injective {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} :
    Injective (toricSchemeMorphism (Γ₁ := Γ₁) (Γ₂ := Γ₂)) := fun ψ₁ ψ₂ h ↦ by
  rw [toricSchemeMorphism_def, toricSchemeMorphism_def] at h
  have hhom := AlgebraicGeometry.Spec.map_injective h
  refine AddMonoidHom.ext fun x ↦ ?_
  have hx := congrArg (fun f : CommRingCat.of (AddMonoidAlgebra ℂ Γ₁) ⟶
      CommRingCat.of (AddMonoidAlgebra ℂ Γ₂) ↦ f.hom (AddMonoidAlgebra.single x (1 : ℂ))) hhom
  change toricCoordHom ψ₁ (AddMonoidAlgebra.single x (1 : ℂ)) =
    toricCoordHom ψ₂ (AddMonoidAlgebra.single x (1 : ℂ)) at hx
  rw [toricCoordHom_single, toricCoordHom_single] at hx
  by_contra hne
  have hc := congrArg (fun p : AddMonoidAlgebra ℂ Γ₂ ↦ p.coeff (ψ₁ x)) hx
  simp [hne] at hc

@[simp, grind =] theorem toricSchemeMorphism_inj {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {ψ₁ ψ₂ : Γ₁ →+ Γ₂} :
    toricSchemeMorphism ψ₁ = toricSchemeMorphism ψ₂ ↔ ψ₁ = ψ₂ :=
  toricSchemeMorphism_injective.eq_iff

/-- A scheme morphism `f : Spec(ℂ[Γ₂]) ⟶ Spec(ℂ[Γ₁])` is a *toric morphism* if it is induced by a
semigroup homomorphism `ψ : Γ₁ →+ Γ₂`. -/
def IsToricMorphism (Γ₁ : AddSubmonoid (E (Fin n))) (Γ₂ : AddSubmonoid (E (Fin m)))
    (f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁) : Prop :=
  ∃ ψ : Γ₁ →+ Γ₂, f = toricSchemeMorphism ψ
lemma isToricMorphism_def (Γ₁ : AddSubmonoid (E (Fin n))) (Γ₂ : AddSubmonoid (E (Fin m)))
    (f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁) :
    IsToricMorphism Γ₁ Γ₂ f = ∃ ψ : Γ₁ →+ Γ₂, f = toricSchemeMorphism ψ := by rfl

@[simp, grind =] theorem isToricMorphism_iff {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁} :
    IsToricMorphism Γ₁ Γ₂ f ↔ ∃ ψ : Γ₁ →+ Γ₂, f = toricSchemeMorphism ψ := by rfl

/-- Every `toricSchemeMorphism ψ` satisfies `IsToricMorphism`. -/
theorem isToricMorphism_toricSchemeMorphism {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} (ψ : Γ₁ →+ Γ₂) :
    IsToricMorphism Γ₁ Γ₂ (toricSchemeMorphism ψ) :=
  isToricMorphism_iff.mpr ⟨ψ, rfl⟩

/-- `IsGradingLift Γ₁ Γ₂ f` states that `f : Spec(ℂ[Γ₂]) ⟶ Spec(ℂ[Γ₁])` is a toric morphism
`toricSchemeMorphism ψ` such that every monomial `ℕ`-grading of `ℂ[Γ₁]` admits a monomial
`ℕ`-grading of `ℂ[Γ₂]` into which `toricCoordHom ψ` maps every homogeneous piece degreewise. -/
def IsGradingLift (Γ₁ : AddSubmonoid (E (Fin n))) (Γ₂ : AddSubmonoid (E (Fin m)))
    (f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁) : Prop :=
  ∃ ψ : Γ₁ →+ Γ₂, f = toricSchemeMorphism ψ ∧
    ∀ 𝒜₁, IsMonomialNatGrading Γ₁ 𝒜₁ →
      ∃ 𝒜₂, IsMonomialNatGrading Γ₂ 𝒜₂ ∧
        ∀ d : ℕ, Submodule.map (toricCoordHom ψ).toLinearMap (𝒜₁ d) ≤ 𝒜₂ d
lemma isGradingLift_def (Γ₁ : AddSubmonoid (E (Fin n))) (Γ₂ : AddSubmonoid (E (Fin m)))
    (f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁) :
    IsGradingLift Γ₁ Γ₂ f = (∃ ψ : Γ₁ →+ Γ₂, f = toricSchemeMorphism ψ ∧
      ∀ 𝒜₁, IsMonomialNatGrading Γ₁ 𝒜₁ →
        ∃ 𝒜₂, IsMonomialNatGrading Γ₂ 𝒜₂ ∧
          ∀ d : ℕ, Submodule.map (toricCoordHom ψ).toLinearMap (𝒜₁ d) ≤ 𝒜₂ d) := by rfl

/-- Every grading lift is a toric morphism. -/
theorem IsGradingLift.isToricMorphism {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {f : semigroupAlgScheme Γ₂ ⟶ semigroupAlgScheme Γ₁}
    (hf : IsGradingLift Γ₁ Γ₂ f) : IsToricMorphism Γ₁ Γ₂ f := by
  rw [isGradingLift_def] at hf
  obtain ⟨ψ, rfl, _⟩ := hf
  exact isToricMorphism_toricSchemeMorphism ψ

@[simp, grind =] theorem isGradingLift_toricSchemeMorphism_iff {Γ₁ : AddSubmonoid (E (Fin n))}
    {Γ₂ : AddSubmonoid (E (Fin m))} {ψ : Γ₁ →+ Γ₂} :
    IsGradingLift Γ₁ Γ₂ (toricSchemeMorphism ψ) ↔
      ∀ 𝒜₁, IsMonomialNatGrading Γ₁ 𝒜₁ →
        ∃ 𝒜₂, IsMonomialNatGrading Γ₂ 𝒜₂ ∧
          ∀ d : ℕ, Submodule.map (toricCoordHom ψ).toLinearMap (𝒜₁ d) ≤ 𝒜₂ d := by
  rw [isGradingLift_def]
  exact ⟨fun ⟨_, hψ', h⟩ ↦ toricSchemeMorphism_injective hψ'.symm ▸ h, fun h ↦ ⟨ψ, rfl, h⟩⟩

/-- For positive affine semigroups `Γ` and `Γ'`, the toric morphism `toricSchemeMorphism ψ` is a
grading lift if and only if `ψ : Γ →+ Γ'` is an affine semigroup lift. -/
theorem isGradingLift_toricSchemeMorphism_iff_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (hΓ : IsPositiveAffineSemigroup Γ) (hΓ' : IsPositiveAffineSemigroup Γ') (ψ : Γ →+ Γ') :
    IsGradingLift Γ Γ' (toricSchemeMorphism ψ) ↔ IsSemigroupLift Γ Γ' ψ := by
  rw [isGradingLift_toricSchemeMorphism_iff, isSemigroupLift_iff_surjective_liftAdjoint hΓ hΓ']
  refine ⟨fun hgrad γ ↦ ?_, fun hsurj 𝒜₁ h𝒜₁ ↦ ?_⟩
  · let g₁ := dualSemigroupEquivMonomialNatGrading hΓ.1 γ
    obtain ⟨𝒜₂, h𝒜₂, hmap⟩ := hgrad g₁.1 g₁.2
    let δ := (dualSemigroupEquivMonomialNatGrading hΓ'.1).symm ⟨𝒜₂, h𝒜₂⟩
    refine ⟨δ, (dualSemigroup_ext_iff hΓ.1).mpr fun a ↦ ?_⟩
    rw [inner_liftAdjoint hΓ.1 hΓ'.1 ψ δ a]
    let d := dualSemigroupEquivHom hΓ.1 γ a
    have ha_mem : AddMonoidAlgebra.single a (1 : ℂ) ∈ g₁.1 d := by
      rw [show g₁.1 = AddMonoidAlgebra.gradeBy ℂ (dualSemigroupEquivHom hΓ.1 γ) from
        coe_dualSemigroupEquivMonomialNatGrading_apply hΓ.1 γ]
      exact AddMonoidAlgebra.single_mem_gradeBy (dualSemigroupEquivHom hΓ.1 γ) a 1
    have hψa_mem : AddMonoidAlgebra.single (ψ a) (1 : ℂ) ∈ 𝒜₂ d :=
      hmap d (Submodule.mem_map.mpr ⟨AddMonoidAlgebra.single a (1 : ℂ), ha_mem, by simp⟩)
    have hdeg := (single_mem_monomialNatGrading_iff hΓ'.1 ⟨𝒜₂, h𝒜₂⟩ (ψ a) d).mp hψa_mem
    simpa [d, coe_dualSemigroupEquivHom_apply] using congrArg (Nat.cast (R := ℝ)) hdeg
  · let γ := (dualSemigroupEquivMonomialNatGrading hΓ.1).symm ⟨𝒜₁, h𝒜₁⟩
    have h𝒜₁_eq : 𝒜₁ = AddMonoidAlgebra.gradeBy ℂ (dualSemigroupEquivHom hΓ.1 γ) :=
      (congrArg Subtype.val
        ((dualSemigroupEquivMonomialNatGrading hΓ.1).apply_symm_apply ⟨𝒜₁, h𝒜₁⟩).symm).trans
        (coe_dualSemigroupEquivMonomialNatGrading_apply hΓ.1 γ)
    obtain ⟨δ, hδ⟩ := hsurj γ
    let g₂ := dualSemigroupEquivMonomialNatGrading hΓ'.1 δ
    refine ⟨g₂.1, g₂.2, fun d _ hp_map ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hp_map
    rw [h𝒜₁_eq, AddMonoidAlgebra.mem_gradeBy_iff] at hp
    change toricCoordHom ψ p ∈ g₂.1 d
    rw [show g₂.1 = AddMonoidAlgebra.gradeBy ℂ (dualSemigroupEquivHom hΓ'.1 δ) from
      coe_dualSemigroupEquivMonomialNatGrading_apply hΓ'.1 δ,
      show p = p.coeff.sum fun a c ↦ c • AddMonoidAlgebra.single a (1 : ℂ) by
        ext a; simp [AddMonoidAlgebra.smul_single], Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun a ha ↦ ?_
    rw [map_smul, toricCoordHom_single]
    refine Submodule.smul_mem _ (p.coeff a) ?_
    have hd : dualSemigroupEquivHom hΓ'.1 δ (ψ a) = d := by
      have hγa : dualSemigroupEquivHom hΓ.1 γ a = d := hp ha
      rwa [← hδ, dualSemigroupEquivHom_liftAdjoint, AddMonoidHom.comp_apply] at hγa
    exact hd ▸ AddMonoidAlgebra.single_mem_gradeBy (dualSemigroupEquivHom hΓ'.1 δ) (ψ a) 1

/-- Between positive affine semigroups `Γ` and `Γ'`, a grading lift `Spec(ℂ[Γ']) ⟶ Spec(ℂ[Γ])`
exists if and only if an affine semigroup lift `ι : Γ →+ Γ'` exists. -/
theorem exists_isGradingLift_iff_exists_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    (hΓ : IsPositiveAffineSemigroup Γ) (hΓ' : IsPositiveAffineSemigroup Γ') :
    (∃ f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ, IsGradingLift Γ Γ' f) ↔
      ∃ ι : Γ →+ Γ', IsSemigroupLift Γ Γ' ι := by
  refine ⟨fun ⟨_, hf⟩ ↦ ?_, fun ⟨ι, hι⟩ ↦ ⟨toricSchemeMorphism ι,
    (isGradingLift_toricSchemeMorphism_iff_isSemigroupLift hΓ hΓ' ι).mpr hι⟩⟩
  rw [isGradingLift_def] at hf; obtain ⟨ψ, rfl, h⟩ := hf
  exact ⟨ψ, (isGradingLift_toricSchemeMorphism_iff_isSemigroupLift hΓ hΓ' ψ).mp
    (isGradingLift_toricSchemeMorphism_iff.mpr h)⟩

/-- Generator-set formulation of grading-lift existence: for a positive affine semigroup `Γ` with
generating set `A` and a positive affine semigroup `Γ'` generated by `B`, `Spec(ℂ[Γ'])` is a
grading lift of `Spec(ℂ[Γ])` if and only if `Γ'` is an affine semigroup lift of `Γ`. -/
theorem exists_isGradingLift_closure_iff_exists_isSemigroupLift
    {Γ : AddSubmonoid (E (Fin n))} {Γ' : AddSubmonoid (E (Fin m))}
    {A : Finset (E (Fin n))} {B : Finset (E (Fin m))}
    (hΓ : IsPositiveAffineSemigroup Γ) (hA : AddSubmonoid.closure (A : Set (E (Fin n))) = Γ)
    (hΓ' : IsPositiveAffineSemigroup Γ') (hB : AddSubmonoid.closure (B : Set (E (Fin m))) = Γ') :
    (AddSubmonoid.closure (A : Set (E (Fin n))) = Γ ∧
      AddSubmonoid.closure (B : Set (E (Fin m))) = Γ' ∧
      ∃ f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ, IsGradingLift Γ Γ' f) ↔
      ∃ ι : Γ →+ Γ', IsSemigroupLift Γ Γ' ι :=
  ⟨fun ⟨_, _, hf⟩ ↦ (exists_isGradingLift_iff_exists_isSemigroupLift hΓ hΓ').mp hf,
   fun hι ↦ ⟨hA, hB, (exists_isGradingLift_iff_exists_isSemigroupLift hΓ hΓ').mpr hι⟩⟩

/-- Minimal embedding dimension $|B|$ among all positive affine semigroup grading lifts
`Spec(ℂ[Γ']) ⟶ Spec(ℂ[Γ])` where `B` generates `Γ'`. -/
noncomputable def minGradingLiftEmbeddingDim (Γ : AddSubmonoid (E (Fin n))) : ℕ :=
  sInf {s : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (B : Finset (E (Fin m)))
    (f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ),
    IsPositiveAffineSemigroup Γ' ∧ AddSubmonoid.closure (B : Set (E (Fin m))) = Γ' ∧
      B.card = s ∧ IsGradingLift Γ Γ' f}
lemma minGradingLiftEmbeddingDim_def (Γ : AddSubmonoid (E (Fin n))) :
    minGradingLiftEmbeddingDim Γ =
      sInf {s : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (B : Finset (E (Fin m)))
        (f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ),
        IsPositiveAffineSemigroup Γ' ∧ AddSubmonoid.closure (B : Set (E (Fin m))) = Γ' ∧
          B.card = s ∧ IsGradingLift Γ Γ' f} := by rfl

/-- Every positive affine semigroup `Γ` admits a positive affine semigroup grading lift achieving
`minGradingLiftEmbeddingDim Γ`. -/
theorem exists_isGradingLift_minGradingLiftEmbeddingDim {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m))) (B : Finset (E (Fin m)))
      (f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ),
      IsPositiveAffineSemigroup Γ' ∧ AddSubmonoid.closure (B : Set (E (Fin m))) = Γ' ∧
        B.card = minGradingLiftEmbeddingDim Γ ∧ IsGradingLift Γ Γ' f := by
  rw [minGradingLiftEmbeddingDim_def]
  exact Nat.sInf_mem (s := {s : ℕ | ∃ (m : ℕ) (Γ' : AddSubmonoid (E (Fin m)))
      (B : Finset (E (Fin m))) (f : semigroupAlgScheme Γ' ⟶ semigroupAlgScheme Γ),
      IsPositiveAffineSemigroup Γ' ∧ AddSubmonoid.closure (B : Set (E (Fin m))) = Γ' ∧
        B.card = s ∧ IsGradingLift Γ Γ' f})
    ⟨(minGenSet Γ).card, n, Γ, minGenSet Γ, toricSchemeMorphism (AddMonoidHom.id Γ),
      hΓ, closure_minGenSet hΓ, rfl,
      (isGradingLift_toricSchemeMorphism_iff_isSemigroupLift hΓ hΓ _).mpr hΓ.isSemigroupLift_id⟩

/-- The minimal embedding dimension of a grading lift of `Spec(ℂ[Γ])` equals the minimal lift size
`minLiftSize Γ` of `Γ`. -/
theorem minGradingLiftEmbeddingDim_eq_minLiftSize {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) :
    minGradingLiftEmbeddingDim Γ = minLiftSize Γ := by
  refine le_antisymm ?_ ?_
  · rw [minGradingLiftEmbeddingDim_def]
    obtain ⟨m, Γ', ι, hlift, hcard⟩ := exists_isSemigroupLift_minLiftSize hΓ
    have hΓ' : IsPositiveAffineSemigroup Γ' := (isSemigroupLift_iff.mp hlift).2.1
    exact Nat.sInf_le ⟨m, Γ', minGenSet Γ', toricSchemeMorphism ι, hΓ',
      closure_minGenSet hΓ', hcard,
      (isGradingLift_toricSchemeMorphism_iff_isSemigroupLift hΓ hΓ' ι).mpr hlift⟩
  · obtain ⟨m, Γ', B, f, hΓ', hB, hcard, hf⟩ :=
      exists_isGradingLift_minGradingLiftEmbeddingDim hΓ
    obtain ⟨ι, hlift⟩ := (exists_isGradingLift_iff_exists_isSemigroupLift hΓ hΓ').mp ⟨f, hf⟩
    exact (minLiftSize_le_of_isSemigroupLift hlift).trans <|
      (Finset.card_le_card (Finset.coe_subset.mp (minGenSet_subset_of_closure_eq hΓ' hB))).trans
        hcard.le

end GradingLifts

end Papers.arxiv_2407_14764
