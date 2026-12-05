module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Levin, Alexander Zuevsky, "The
   hierarchies of identities and closed products for multiple complexes", arXiv:2405.16271,
   https://arxiv.org/abs/2405.16271. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_16271/README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Papers.arxiv_2405_16271.DiffIdeals

import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-Graded Differential Algebra Quotients, Reductions, and Grading Restrictions

This module formalizes the construction of multi-graded associative differential algebras from
commutation rules (`\eqref{roda}`), coherent differential and orthogonality conditions
(`\eqref{mordo}`), maximal differential orders, and distributed maximal powers, together with the
universal property of differential quotients, reduction homomorphisms from subsets of relations,
and submonoid restrictions of grading domains from Levin and Zuevsky, *The hierarchies of
identities and closed products for multiple complexes* (`arXiv:2405.16271`, Section 6, lines
3665–3896).

## Main declarations

* `Papers.arxiv_2405_16271.commRelSet`, `condRelSet`, `orthRelSet`, `maxOrdRelSet`,
  `maxPowRelSet`, `diffAlgebraRelSet`: homogeneous relation sets generating the defining ideal.
* `Papers.arxiv_2405_16271.isHomogeneous_diffAlgebraIdeal`, `diffAlgebraQuotientGrading`,
  `multiGradedDiffAlgebra_of_conditions`: multi-graded differential algebra quotient satisfying
  commutation rules `\eqref{roda}`, differential and orthogonality conditions `\eqref{mordo}`,
  maximal differential orders, distributed maximal powers, and the `l`-ary Leibniz rule.
* `Papers.arxiv_2405_16271.liftDiffQuotient`, `diffQuotientReduction`: universal property and
  surjective graded differential reduction maps from subsets of relations.
* `Papers.arxiv_2405_16271.gradedRestrictionSubalgebra`, `restrictGradedSubalgebraDeriv`,
  `nonnegUpperSubmonoid`: submonoid restrictions of grading domains (such as `n ≥ 0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16271

open scoped BigOperators DirectSum
open TauCeti (derivationLieAlgebra)

/-! ### Construction of multi-graded differential algebras -/

section MultiGradedDiffAlgebra

variable (R : Type*) [CommRing R] {A ι : Type*} [Ring A] [Algebra R A]

/-- Homogeneous commutation-relation generators `d_a (d_b x) - coeff a b • d_b (d_a x)` for
homogeneous elements `x ∈ 𝒜 g`. -/
def commRelSet (𝒜 : ι → Submodule R A) (d : DiffDir → derivationLieAlgebra R A)
    (coeff : DiffDir → DiffDir → R) : Set A :=
  { y : A | ∃ (a b : DiffDir) (g : ι) (x : A),
      x ∈ 𝒜 g ∧
        y = (d a : Module.End R A) ((d b : Module.End R A) x) -
          coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) }

/-- Relation generators `c.rel d` arising from a family of differential conditions `conds`. -/
def condRelSet (d : DiffDir → derivationLieAlgebra R A) (conds : Set (DiffCondition R A)) :
    Set A :=
  { y : A | ∃ c ∈ conds, y = c.rel d }

/-- Relation generators `c.lhs d` and `c.rhs d` arising from a family of orthogonality conditions
`orths` (`0 = ·_l(…)` obtained by setting `\mathcal{D}_{\bm{J}_s} \gamma_s = 0` in
`\eqref{mordo}`). -/
def orthRelSet (d : DiffDir → derivationLieAlgebra R A) (orths : Set (DiffCondition R A)) :
    Set A :=
  { y : A | ∃ c ∈ orths, y = c.lhs d ∨ y = c.rhs d }

/-- Relation generators `d_a^p x` arising from a family of maximal differential order bounds
`(a, x, p) ∈ maxOrds`. -/
def maxOrdRelSet (d : DiffDir → derivationLieAlgebra R A) (maxOrds : Set (DiffDir × A × ℕ)) :
    Set A :=
  { y : A | ∃ (a : DiffDir) (x : A) (p : ℕ),
      (a, x, p) ∈ maxOrds ∧ y = ((d a : Module.End R A) ^ p) x }

/-- Homogeneous distributed maximal-power generators `multiProd R l f` containing `q` copies of `x`
and homogeneous entries at all slots, for `(x, q) ∈ maxPows`. -/
def maxPowRelSet (𝒜 : ι → Submodule R A) (maxPows : Set (A × ℕ)) : Set A :=
  { y : A | ∃ (x : A) (q : ℕ), (x, q) ∈ maxPows ∧
      ∃ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
        s.card = q ∧ (∀ i ∈ s, f i = x) ∧ (∀ i, SetLike.IsHomogeneousElem 𝒜 (f i)) ∧
          y = multiProd R l f }

/-- Full homogeneous generating relation set combining commutation rules `\eqref{roda}`,
differential conditions `\eqref{mordo}`, orthogonality conditions, maximal differential orders,
and distributed maximal powers. -/
def diffAlgebraRelSet (𝒜 : ι → Submodule R A) (d : DiffDir → derivationLieAlgebra R A)
    (coeff : DiffDir → DiffDir → R) (conds orths : Set (DiffCondition R A))
    (maxOrds : Set (DiffDir × A × ℕ)) (maxPows : Set (A × ℕ)) : Set A :=
  commRelSet R 𝒜 d coeff ∪ condRelSet R d conds ∪ orthRelSet R d orths ∪
    maxOrdRelSet R d maxOrds ∪ maxPowRelSet R 𝒜 maxPows

variable {R}

/-- Membership characterization of `commRelSet`. -/
theorem mem_commRelSet {𝒜 : ι → Submodule R A} {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} {y : A} :
    y ∈ commRelSet R 𝒜 d coeff ↔
      ∃ (a b : DiffDir) (g : ι) (x : A),
        x ∈ 𝒜 g ∧
          y = (d a : Module.End R A) ((d b : Module.End R A) x) -
            coeff a b • (d b : Module.End R A) ((d a : Module.End R A) x) :=
  Iff.rfl

/-- Membership characterization of `condRelSet`. -/
theorem mem_condRelSet {d : DiffDir → derivationLieAlgebra R A} {conds : Set (DiffCondition R A)}
    {y : A} : y ∈ condRelSet R d conds ↔ ∃ c ∈ conds, y = c.rel d :=
  Iff.rfl

/-- Membership characterization of `orthRelSet`. -/
theorem mem_orthRelSet {d : DiffDir → derivationLieAlgebra R A} {orths : Set (DiffCondition R A)}
    {y : A} : y ∈ orthRelSet R d orths ↔ ∃ c ∈ orths, y = c.lhs d ∨ y = c.rhs d :=
  Iff.rfl

/-- Membership characterization of `maxOrdRelSet`. -/
theorem mem_maxOrdRelSet {d : DiffDir → derivationLieAlgebra R A}
    {maxOrds : Set (DiffDir × A × ℕ)} {y : A} :
    y ∈ maxOrdRelSet R d maxOrds ↔
      ∃ (a : DiffDir) (x : A) (p : ℕ),
        (a, x, p) ∈ maxOrds ∧ y = ((d a : Module.End R A) ^ p) x :=
  Iff.rfl

/-- Membership characterization of `maxPowRelSet`. -/
theorem mem_maxPowRelSet {𝒜 : ι → Submodule R A} {maxPows : Set (A × ℕ)} {y : A} :
    y ∈ maxPowRelSet R 𝒜 maxPows ↔
      ∃ (x : A) (q : ℕ), (x, q) ∈ maxPows ∧
        ∃ (l : ℕ) (f : Fin l → A) (s : Finset (Fin l)),
          s.card = q ∧ (∀ i ∈ s, f i = x) ∧ (∀ i, SetLike.IsHomogeneousElem 𝒜 (f i)) ∧
            y = multiProd R l f :=
  Iff.rfl

/-- Defining equation of `diffAlgebraRelSet`. -/
theorem diffAlgebraRelSet_def (𝒜 : ι → Submodule R A) (d : DiffDir → derivationLieAlgebra R A)
    (coeff : DiffDir → DiffDir → R) (conds orths : Set (DiffCondition R A))
    (maxOrds : Set (DiffDir × A × ℕ)) (maxPows : Set (A × ℕ)) :
    diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows =
      commRelSet R 𝒜 d coeff ∪ condRelSet R d conds ∪ orthRelSet R d orths ∪
        maxOrdRelSet R d maxOrds ∪ maxPowRelSet R 𝒜 maxPows :=
  (rfl)

/-- Membership decomposition of `diffAlgebraRelSet`. -/
theorem mem_diffAlgebraRelSet {𝒜 : ι → Submodule R A} {d : DiffDir → derivationLieAlgebra R A}
    {coeff : DiffDir → DiffDir → R} {conds orths : Set (DiffCondition R A)}
    {maxOrds : Set (DiffDir × A × ℕ)} {maxPows : Set (A × ℕ)} {y : A} :
    y ∈ diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows ↔
      y ∈ commRelSet R 𝒜 d coeff ∨ y ∈ condRelSet R d conds ∨ y ∈ orthRelSet R d orths ∨
        y ∈ maxOrdRelSet R d maxOrds ∨ y ∈ maxPowRelSet R 𝒜 maxPows := by
  simp only [diffAlgebraRelSet_def, Set.mem_union, or_assoc]

/-- Every element of `diffAlgebraRelSet` is homogeneous whenever the derivations are homogeneous,
the differential conditions are coherent, and the orthogonality and maximal-order generators are
homogeneous. -/
theorem isHomogeneousElem_of_mem_diffAlgebraRelSet [AddCommGroup ι] (𝒜 : ι → Submodule R A)
    [SetLike.GradedMonoid 𝒜] {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) (coeff : DiffDir → DiffDir → R)
    {conds orths : Set (DiffCondition R A)} {maxOrds : Set (DiffDir × A × ℕ)}
    (maxPows : Set (A × ℕ))
    (hconds : ∀ c ∈ conds, ∃ degLhs degRhs, c.IsCoherent 𝒜 shift degLhs degRhs)
    (horths : ∀ c ∈ orths,
      SetLike.IsHomogeneousElem 𝒜 c.lhsElem ∧
        ∀ i, SetLike.IsHomogeneousElem 𝒜 (c.rhsFactors i).2)
    (hmaxOrds : ∀ axp ∈ maxOrds, SetLike.IsHomogeneousElem 𝒜 axp.2.1)
    {y : A} (hy : y ∈ diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows) :
    SetLike.IsHomogeneousElem 𝒜 y := by
  rw [mem_diffAlgebraRelSet] at hy
  rcases hy with hcomm | hcond | horth | hord | hpow
  · rcases hcomm with ⟨a, b, g, x, hxg, rfl⟩
    refine ⟨g + shift b + shift a, ?_⟩
    have h1 : (d a : Module.End R A) ((d b : Module.End R A) x) ∈ 𝒜 (g + shift b + shift a) :=
      (hd a).apply ((hd b).apply hxg)
    have h2 : (d b : Module.End R A) ((d a : Module.End R A) x) ∈ 𝒜 (g + shift b + shift a) := by
      have h2' := (hd b).apply ((hd a).apply hxg)
      rwa [add_right_comm] at h2'
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
  · rcases hcond with ⟨c, hc, rfl⟩
    obtain ⟨degLhs, degRhs, hcoh⟩ := hconds c hc
    exact c.isHomogeneousElem_rel hd hcoh
  · rcases horth with ⟨c, hc, rfl | rfl⟩
    · obtain ⟨⟨_, hg⟩, _⟩ := horths c hc
      rw [DiffCondition.lhs_def]
      exact ⟨_, evalDiffWord_mem_grade 𝒜 hd c.lhsWord hg⟩
    · obtain ⟨_, hrhs⟩ := horths c hc
      choose deg hdeg using hrhs
      rw [DiffCondition.rhs_def]
      exact ⟨_, multiProd_mem_grade R 𝒜 fun i ↦
        evalDiffWord_mem_grade 𝒜 hd (c.rhsFactors i).1 (hdeg i)⟩
  · rcases hord with ⟨a, x, p, hmem, rfl⟩
    obtain ⟨_, hg⟩ := hmaxOrds (a, x, p) hmem
    exact ⟨_, (hd a).iterate_mem p hg⟩
  · rcases hpow with ⟨_, _, _, l, f, _, _, _, hhom, rfl⟩
    choose deg hdeg using hhom
    exact ⟨∑ i, deg i, multiProd_mem_grade R 𝒜 hdeg⟩

/-- The defining differential two-sided ideal of `diffAlgebraRelSet` is homogeneous. -/
theorem isHomogeneous_diffAlgebraIdeal [AddCommGroup ι] [DecidableEq ι] (𝒜 : ι → Submodule R A)
    [GradedAlgebra 𝒜] {d : DiffDir → derivationLieAlgebra R A} {shift : DiffDir → ι}
    (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a)) (coeff : DiffDir → DiffDir → R)
    {conds orths : Set (DiffCondition R A)} {maxOrds : Set (DiffDir × A × ℕ)}
    (maxPows : Set (A × ℕ))
    (hconds : ∀ c ∈ conds, ∃ degLhs degRhs, c.IsCoherent 𝒜 shift degLhs degRhs)
    (horths : ∀ c ∈ orths,
      SetLike.IsHomogeneousElem 𝒜 c.lhsElem ∧
        ∀ i, SetLike.IsHomogeneousElem 𝒜 (c.rhsFactors i).2)
    (hmaxOrds : ∀ axp ∈ maxOrds, SetLike.IsHomogeneousElem 𝒜 axp.2.1) :
    (diffTwoSidedIdeal d
      (diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows)).asIdeal.IsHomogeneous 𝒜 :=
  isHomogeneous_asIdeal_diffTwoSidedIdeal 𝒜 hd fun _ hy ↦
    isHomogeneousElem_of_mem_diffAlgebraRelSet 𝒜 hd coeff maxPows hconds horths hmaxOrds hy

/-- Induced internal `ι`-graded `R`-algebra structure on the differential algebra quotient. -/
@[instance_reducible]
noncomputable def diffAlgebraQuotientGrading [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] {d : DiffDir → derivationLieAlgebra R A}
    {shift : DiffDir → ι} (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a))
    (coeff : DiffDir → DiffDir → R) {conds orths : Set (DiffCondition R A)}
    {maxOrds : Set (DiffDir × A × ℕ)} (maxPows : Set (A × ℕ))
    (hconds : ∀ c ∈ conds, ∃ degLhs degRhs, c.IsCoherent 𝒜 shift degLhs degRhs)
    (horths : ∀ c ∈ orths,
      SetLike.IsHomogeneousElem 𝒜 c.lhsElem ∧
        ∀ i, SetLike.IsHomogeneousElem 𝒜 (c.rhsFactors i).2)
    (hmaxOrds : ∀ axp ∈ maxOrds, SetLike.IsHomogeneousElem 𝒜 axp.2.1) :
    GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece 𝒜
      (diffTwoSidedIdeal d
        (diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows)).asIdeal) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 _
    (isHomogeneous_diffAlgebraIdeal 𝒜 hd coeff maxPows hconds horths hmaxOrds)

/-- Imposing commutation rules `\eqref{roda}`, coherent differential conditions `\eqref{mordo}`,
homogeneous orthogonality conditions, and homogeneous maximal differential orders and distributed
maximal powers endows the quotient `A ⧸ (diffTwoSidedIdeal d S).asIdeal` with an internally
`ι`-graded associative differential algebra structure for the `l`-ary product (`l ≥ 0`) satisfying
every imposed relation. -/
theorem multiGradedDiffAlgebra_of_conditions [AddCommGroup ι] [DecidableEq ι]
    (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] {d : DiffDir → derivationLieAlgebra R A}
    {shift : DiffDir → ι} (hd : ∀ a, IsHomogeneousDiff 𝒜 (shift a) (d a))
    (coeff : DiffDir → DiffDir → R) {conds orths : Set (DiffCondition R A)}
    {maxOrds : Set (DiffDir × A × ℕ)} {maxPows : Set (A × ℕ)}
    (hconds : ∀ c ∈ conds, ∃ degLhs degRhs, c.IsCoherent 𝒜 shift degLhs degRhs)
    (horths : ∀ c ∈ orths,
      SetLike.IsHomogeneousElem 𝒜 c.lhsElem ∧
        ∀ i, SetLike.IsHomogeneousElem 𝒜 (c.rhsFactors i).2)
    (hmaxOrds : ∀ axp ∈ maxOrds, SetLike.IsHomogeneousElem 𝒜 axp.2.1)
    (hmaxPows : ∀ xq ∈ maxPows, SetLike.IsHomogeneousElem 𝒜 xq.1) :
    let S := diffAlgebraRelSet R 𝒜 d coeff conds orths maxOrds maxPows
    let I := (diffTwoSidedIdeal d S).asIdeal
    let dQ := quotientDiff d S
    DirectSum.IsInternal (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) ∧
      (∀ a, IsHomogeneousDiff (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) (shift a) (dQ a)) ∧
      (∀ (a : DiffDir) (l : ℕ) (f : Fin l → A ⧸ I),
        (dQ a : Module.End R (A ⧸ I)) (multiProd R l f) =
          ∑ i : Fin l, multiProd R l
            (Function.update f i ((dQ a : Module.End R (A ⧸ I)) (f i)))) ∧
      SatisfiesCommRel dQ coeff ∧
      (∀ c ∈ conds, (c.map (Ideal.Quotient.mkₐ R I)).Holds dQ) ∧
      (∀ c ∈ orths, (c.map (Ideal.Quotient.mkₐ R I)).IsOrthogonality dQ) ∧
      (∀ a x p, (a, x, p) ∈ maxOrds → HasMaxDiffOrder (dQ a) (Ideal.Quotient.mk I x) p) ∧
      (∀ x q, (x, q) ∈ maxPows → HasDistributedMaxPower R (Ideal.Quotient.mk I x) q) := by
  intro S I dQ
  have hHomI : I.IsHomogeneous 𝒜 :=
    isHomogeneous_diffAlgebraIdeal 𝒜 hd coeff maxPows hconds horths hmaxOrds
  refine ⟨TauCeti.GradedAlgebra.isInternal_quotientPiece 𝒜 I hHomI, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ↦ isHomogeneousDiff_quotientDiff 𝒜 S a (hd a)
  · exact fun a l f ↦ quotientDiff_map_multiProd d S a f
  · rw [satisfiesCommRel_iff]
    intro a b q
    classical
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [dQ, quotientDiff_mk]
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum, map_sum, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine I.sum_mem fun g _ ↦ mem_diffTwoSidedIdeal_of_mem d ?_
    exact mem_diffAlgebraRelSet.mpr (Or.inl ⟨a, b, g, _, SetLike.coe_mem _, rfl⟩)
  · intro c hc
    exact quotientDiff_holds_of_mem d (mem_diffAlgebraRelSet.mpr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))
  · intro c hc
    exact quotientDiff_isOrthogonality_of_mem d
      (mem_diffAlgebraRelSet.mpr (Or.inr (Or.inr (Or.inl ⟨c, hc, Or.inl rfl⟩))))
      (mem_diffAlgebraRelSet.mpr (Or.inr (Or.inr (Or.inl ⟨c, hc, Or.inr rfl⟩))))
  · intro a x p hmem
    exact quotientDiff_hasMaxDiffOrder_of_mem d
      (mem_diffAlgebraRelSet.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, x, p, hmem, rfl⟩)))))
  · intro x q hmem
    refine quotientDiff_hasDistributedMaxPower_of_mem_ideal d fun l f s hs hfs ↦ ?_
    refine multiProd_mem_ideal_of_homogeneous 𝒜 I
      (fun i hi ↦ (hfs i hi).symm ▸ hmaxPows (x, q) hmem) fun g hgs hghom ↦ ?_
    exact mem_diffTwoSidedIdeal_of_mem d
      (mem_diffAlgebraRelSet.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨x, q, hmem, l, g, s, hs, fun i hi ↦ (hgs i hi).trans (hfs i hi), hghom, rfl⟩)))))

end MultiGradedDiffAlgebra

/-! ### Universal property and reductions from subsets of conditions -/

section ReductionAndUniversal

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- Any differential `R`-algebra homomorphism `f : A →ₐ[R] B` annihilating `S` annihilates the
entire differential two-sided ideal `diffTwoSidedIdeal d S`. -/
theorem map_eq_zero_of_mem_diffTwoSidedIdeal {d : DiffDir → derivationLieAlgebra R A}
    {dB : DiffDir → derivationLieAlgebra R B} (f : A →ₐ[R] B)
    (hf : ∀ a x, (dB a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    {S : Set A} (hS : ∀ x ∈ S, f x = 0) {x : A} (hx : x ∈ diffTwoSidedIdeal d S) : f x = 0 := by
  let K : TwoSidedIdeal A := (RingHom.ker f.toRingHom).toTwoSided
  have hK : ∀ a y, y ∈ K → (d a : Module.End R A) y ∈ K := by
    intro a y hy
    rw [Ideal.mem_toTwoSided, RingHom.mem_ker] at hy ⊢
    change f ((d a : Module.End R A) y) = 0
    rw [← hf a y]
    change (dB a : Module.End R B) (f.toRingHom y) = 0
    rw [hy, map_zero]
  have hmem : x ∈ K :=
    (diffTwoSidedIdeal_le_iff d hK).mpr (fun y hy ↦ (Ideal.mem_toTwoSided.mpr (hS y hy))) hx
  exact Ideal.mem_toTwoSided.mp hmem

/-- Universal property of `A ⧸ (diffTwoSidedIdeal d S).asIdeal`: any differential `R`-algebra
homomorphism `f : A →ₐ[R] B` vanishing on `S` descends to the differential quotient. -/
def liftDiffQuotient {d : DiffDir → derivationLieAlgebra R A}
    {dB : DiffDir → derivationLieAlgebra R B} (S : Set A) (f : A →ₐ[R] B)
    (hf : ∀ a x, (dB a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (hS : ∀ x ∈ S, f x = 0) : A ⧸ (diffTwoSidedIdeal d S).asIdeal →ₐ[R] B :=
  Ideal.Quotient.liftₐ (diffTwoSidedIdeal d S).asIdeal f fun _ hx ↦
    map_eq_zero_of_mem_diffTwoSidedIdeal f hf hS hx

@[simp]
theorem liftDiffQuotient_mk {d : DiffDir → derivationLieAlgebra R A}
    {dB : DiffDir → derivationLieAlgebra R B} (S : Set A) (f : A →ₐ[R] B)
    (hf : ∀ a x, (dB a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (hS : ∀ x ∈ S, f x = 0) (x : A) :
    liftDiffQuotient S f hf hS (Ideal.Quotient.mk (diffTwoSidedIdeal d S).asIdeal x) = f x :=
  (rfl)

/-- The universal lift `liftDiffQuotient` intertwines the quotient differentials with `dB`. -/
theorem liftDiffQuotient_comm_diff {d : DiffDir → derivationLieAlgebra R A}
    {dB : DiffDir → derivationLieAlgebra R B} (S : Set A) (f : A →ₐ[R] B)
    (hf : ∀ a x, (dB a : Module.End R B) (f x) = f ((d a : Module.End R A) x))
    (hS : ∀ x ∈ S, f x = 0) (a : DiffDir) (q : A ⧸ (diffTwoSidedIdeal d S).asIdeal) :
    (dB a : Module.End R B) (liftDiffQuotient S f hf hS q) =
      liftDiffQuotient S f hf hS
        ((quotientDiff d S a : Module.End R (A ⧸ (diffTwoSidedIdeal d S).asIdeal)) q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [quotientDiff_mk, liftDiffQuotient_mk, liftDiffQuotient_mk]
  exact hf a x

variable (R) in
/-- Canonical reduction homomorphism `A ⧸ I₁ →ₐ[R] A ⧸ I₂` induced by an inclusion `S₁ ⊆ S₂` of
defining relation sets. -/
def diffQuotientReduction (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A} (hS : S₁ ⊆ S₂) :
    A ⧸ (diffTwoSidedIdeal d S₁).asIdeal →ₐ[R] A ⧸ (diffTwoSidedIdeal d S₂).asIdeal :=
  Ideal.Quotient.factorₐ R (asIdeal_diffTwoSidedIdeal_mono d hS)

@[simp]
theorem diffQuotientReduction_mk (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A}
    (hS : S₁ ⊆ S₂) (x : A) :
    diffQuotientReduction R d hS (Ideal.Quotient.mk (diffTwoSidedIdeal d S₁).asIdeal x) =
      Ideal.Quotient.mk (diffTwoSidedIdeal d S₂).asIdeal x :=
  (rfl)

/-- The reduction homomorphism induced by `S₁ ⊆ S₂` is surjective. -/
theorem diffQuotientReduction_surjective (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A}
    (hS : S₁ ⊆ S₂) : Function.Surjective (diffQuotientReduction R d hS) :=
  Ideal.Quotient.factor_surjective (asIdeal_diffTwoSidedIdeal_mono d hS)

/-- The reduction homomorphism intertwines the descended differentials. -/
theorem diffQuotientReduction_comm_diff (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A}
    (hS : S₁ ⊆ S₂) (a : DiffDir) (q : A ⧸ (diffTwoSidedIdeal d S₁).asIdeal) :
    diffQuotientReduction R d hS
        ((quotientDiff d S₁ a : Module.End R (A ⧸ (diffTwoSidedIdeal d S₁).asIdeal)) q) =
      (quotientDiff d S₂ a : Module.End R (A ⧸ (diffTwoSidedIdeal d S₂).asIdeal))
        (diffQuotientReduction R d hS q) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [quotientDiff_mk, diffQuotientReduction_mk, diffQuotientReduction_mk, quotientDiff_mk]

/-- The reduction homomorphism preserves every descended graded piece. -/
theorem diffQuotientReduction_mem_grade {ι : Type*} (𝒜 : ι → Submodule R A)
    (d : DiffDir → derivationLieAlgebra R A) {S₁ S₂ : Set A} (hS : S₁ ⊆ S₂) (g : ι)
    {q : A ⧸ (diffTwoSidedIdeal d S₁).asIdeal}
    (hq : q ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 (diffTwoSidedIdeal d S₁).asIdeal g) :
    diffQuotientReduction R d hS q ∈
      TauCeti.GradedAlgebra.quotientPiece 𝒜 (diffTwoSidedIdeal d S₂).asIdeal g := by
  obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 _).mp hq
  rw [diffQuotientReduction_mk]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 _ hx

end ReductionAndUniversal

/-! ### Grading domain restriction to additive submonoids -/

section GradingRestriction

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup ι]

/-- Restriction of a graded algebra `𝒜 : ι → Submodule R A` to an additive submonoid `M` of
gradings (for instance `n ≥ 0`), forming the `R`-subalgebra `⨆ g : M, 𝒜 g.1`. -/
def gradedRestrictionSubalgebra (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (M : AddSubmonoid ι) : Subalgebra R A where
  carrier := (⨆ g : M, 𝒜 g.1 : Submodule R A)
  mul_mem' := by
    intro x y hx hy
    have hmul : (⨆ g : M, 𝒜 g.1) * (⨆ h : M, 𝒜 h.1) ≤ (⨆ g : M, 𝒜 g.1) := by
      rw [Submodule.mul_le]
      intro a ha b hb
      refine Submodule.iSup_induction' (fun g : M ↦ 𝒜 g.1)
        (motive := fun u _ ↦ u * b ∈ ⨆ g : M, 𝒜 g.1)
        (fun g u hu ↦ ?_) (by simp) (fun u v _ _ ihu ihv ↦ by
          rw [add_mul]; exact Submodule.add_mem _ ihu ihv) ha
      refine Submodule.iSup_induction' (fun h : M ↦ 𝒜 h.1)
        (motive := fun v _ ↦ u * v ∈ ⨆ g : M, 𝒜 g.1)
        (fun h v hv ↦ ?_) (by simp) (fun v w _ _ ihv ihw ↦ by
          rw [mul_add]; exact Submodule.add_mem _ ihv ihw) hb
      exact Submodule.mem_iSup_of_mem ⟨g.1 + h.1, M.add_mem g.2 h.2⟩
        (SetLike.GradedMul.mul_mem hu hv)
    exact hmul (Submodule.mul_mem_mul hx hy)
  one_mem' := Submodule.mem_iSup_of_mem ⟨0, M.zero_mem⟩ SetLike.GradedOne.one_mem
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r
      (Submodule.mem_iSup_of_mem ⟨0, M.zero_mem⟩ SetLike.GradedOne.one_mem)

/-- Membership characterization of `gradedRestrictionSubalgebra`. -/
theorem mem_gradedRestrictionSubalgebra_iff (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (M : AddSubmonoid ι) {x : A} :
    x ∈ gradedRestrictionSubalgebra 𝒜 M ↔ x ∈ (⨆ g : M, 𝒜 g.1 : Submodule R A) :=
  Iff.rfl

/-- Any element of `𝒜 g` with `g ∈ M` belongs to `gradedRestrictionSubalgebra 𝒜 M`. -/
theorem mem_gradedRestrictionSubalgebra_of_mem (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {M : AddSubmonoid ι} {g : ι} (hg : g ∈ M) {x : A} (hx : x ∈ 𝒜 g) :
    x ∈ gradedRestrictionSubalgebra 𝒜 M :=
  Submodule.mem_iSup_of_mem ⟨g, hg⟩ hx

/-- `gradedRestrictionSubalgebra 𝒜 M` is closed under the associative `l`-ary product for all
`l : ℕ`. -/
theorem multiProd_mem_gradedRestrictionSubalgebra (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (M : AddSubmonoid ι) {l : ℕ} {f : Fin l → A}
    (hf : ∀ i, f i ∈ gradedRestrictionSubalgebra 𝒜 M) :
    multiProd R l f ∈ gradedRestrictionSubalgebra 𝒜 M := by
  rw [multiProd_apply]
  refine (gradedRestrictionSubalgebra 𝒜 M).list_prod_mem fun y hy ↦ ?_
  rw [List.mem_ofFn] at hy
  rcases hy with ⟨i, rfl⟩
  exact hf i

/-- A homogeneous derivation of shift `shift ∈ M` preserves `gradedRestrictionSubalgebra 𝒜 M`. -/
theorem map_mem_gradedRestrictionSubalgebra (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {M : AddSubmonoid ι} {shift : ι} (hshift : shift ∈ M) {D : derivationLieAlgebra R A}
    (hD : IsHomogeneousDiff 𝒜 shift D) {x : A} (hx : x ∈ gradedRestrictionSubalgebra 𝒜 M) :
    (D : Module.End R A) x ∈ gradedRestrictionSubalgebra 𝒜 M := by
  rw [mem_gradedRestrictionSubalgebra_iff] at hx
  refine Submodule.iSup_induction' (fun g : M ↦ 𝒜 g.1)
    (motive := fun u _ ↦ (D : Module.End R A) u ∈ gradedRestrictionSubalgebra 𝒜 M)
    (fun g u hu ↦ mem_gradedRestrictionSubalgebra_of_mem 𝒜 (M.add_mem g.2 hshift) (hD.apply hu))
    (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ ihu ihv ↦ by rw [map_add]; exact add_mem ihu ihv) hx

/-- Restriction of a homogeneous derivation with shift in `M` to a derivation in
`TauCeti.derivationLieAlgebra R (gradedRestrictionSubalgebra 𝒜 M)`. -/
def restrictGradedSubalgebraDeriv (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {M : AddSubmonoid ι} {shift : ι} (hshift : shift ∈ M) (D : derivationLieAlgebra R A)
    (hD : IsHomogeneousDiff 𝒜 shift D) :
    derivationLieAlgebra R (gradedRestrictionSubalgebra 𝒜 M) :=
  ⟨{ toFun := fun x ↦ ⟨(D : Module.End R A) x.1,
        map_mem_gradedRestrictionSubalgebra 𝒜 hshift hD x.2⟩
     map_add' := fun x y ↦ Subtype.ext (map_add (D : Module.End R A) x.1 y.1)
     map_smul' := fun r x ↦ Subtype.ext (map_smul (D : Module.End R A) r x.1) },
    TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦
      Subtype.ext (TauCeti.derivationLieAlgebra.leibniz D x.1 y.1)⟩

@[simp]
theorem coe_restrictGradedSubalgebraDeriv (𝒜 : ι → Submodule R A) [SetLike.GradedMonoid 𝒜]
    {M : AddSubmonoid ι} {shift : ι} (hshift : shift ∈ M) (D : derivationLieAlgebra R A)
    (hD : IsHomogeneousDiff 𝒜 shift D) (x : gradedRestrictionSubalgebra 𝒜 M) :
    ((restrictGradedSubalgebraDeriv 𝒜 hshift D hD :
        Module.End R (gradedRestrictionSubalgebra 𝒜 M)) x : A) =
      (D : Module.End R A) x.1 :=
  (rfl)

/-- Additive submonoid of `MultiIndex` enforcing nonnegativity `n_i ≥ 0` on every upper index. -/
def nonnegUpperSubmonoid : AddSubmonoid MultiIndex where
  carrier := { g : MultiIndex | ∀ i : ℤ, 0 ≤ g.1 i }
  add_mem' ha hb i := add_nonneg (ha i) (hb i)
  zero_mem' _ := le_rfl

/-- Membership characterization of `nonnegUpperSubmonoid`. -/
theorem mem_nonnegUpperSubmonoid {g : MultiIndex} :
    g ∈ nonnegUpperSubmonoid ↔ ∀ i : ℤ, 0 ≤ g.1 i :=
  Iff.rfl

/-- Every single-slot differential shift `shiftIndex i` lies in `nonnegUpperSubmonoid`. -/
theorem shiftIndex_mem_nonnegUpperSubmonoid (i : ℤ) : shiftIndex i ∈ nonnegUpperSubmonoid := by
  intro j
  rw [shiftIndex_fst_apply]
  split_ifs <;> decide

end GradingRestriction

end Papers.arxiv_2405_16271
