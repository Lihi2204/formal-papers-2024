module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_05859.CodimOne

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Codimension-Two Abelian Subalgebras: Subalgebra Ideals, Maximal Lie Subalgebras, and Nilpotency

Structural results for finite-dimensional non-unital Poisson algebras admitting a codimension-two
abelian subalgebra, proved under standard Lean axioms:
- Restriction of a Poisson algebra structure to any Poisson subalgebra `S` (`IsSubalgebra B S`),
  producing a codimension-two abelian subalgebra that is an ideal of a codimension-one subalgebra.
- Construction of a codimension-two abelian Poisson ideal when `QMap B a` is non-nilpotent for some
  element `a` of an abelian subalgebra `A` that is an ideal of a codimension-one subalgebra.
- Equivalence between maximal Poisson subalgebras and maximal Lie subalgebras for abelian
  subalgebras of codimension two over arbitrary fields of any characteristic.
- Case 1 of the codimension-two classification when a codimension-one subalgebra containing `A` is
  a Lie ideal, together with its algebraically closed upgrade (`beta = n - 2`) and the nilpotent
  codimension-two theorem (`alpha = n - 2 → beta = n - 2`, and `alphaA = n - 2` forces every
  codimension-two abelian subalgebra to be an ideal).

## Main declarations

- `PoissonAlgebra.subalgebraNonUnitalCommRing`, `PoissonAlgebra.restrictBracket`,
  `PoissonAlgebra.isPoissonBracket_restrictBracket`, `PoissonAlgebra.alpha_restrictBracket_le`,
  `PoissonAlgebra.exists_isAbelian_ideal_of_codimOne_isSubalgebra`
- `PoissonAlgebra.exists_isIdeal_codim_two_of_not_isNilpotent_QMap`,
  `PoissonAlgebra.beta_add_two_eq_of_not_isNilpotent_QMap`,
  `PoissonAlgebra.beta_eq_sub_two_of_not_isNilpotent_QMap`
- `PoissonAlgebra.isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two`,
  `PoissonAlgebra.isMaximalSubalgebra_iff_isCoatom_lieSubalgebra_of_codim_two`
- `PoissonAlgebra.subalgebraLieCenter`, `PoissonAlgebra.codimTwo_of_codimOne_isLieIdeal`,
  `PoissonAlgebra.beta_add_two_eq_of_codimOne_isLieIdeal_algClosed`,
  `PoissonAlgebra.beta_eq_sub_two_of_codimOne_isLieIdeal_algClosed`
- `PoissonAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`,
  `PoissonAlgebra.beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two`,
  `PoissonAlgebra.isIdeal_of_isNilpotent_of_alphaA_add_two_eq`,
  `PoissonAlgebra.isIdeal_of_isNilpotent_of_alphaA_eq_sub_two`
- `LieAlgebra.isNilpotent_zeroMul_iff`,
  `LieAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`,
  `LieAlgebra.beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two`

## Source correspondence

- Lemma `\label{lPACODIM2}`:
  `PoissonAlgebra.exists_isIdeal_codim_two_of_not_isNilpotent_QMap`,
  `PoissonAlgebra.beta_add_two_eq_of_not_isNilpotent_QMap`.
- Lemma `\label{maxLie}`:
  `PoissonAlgebra.isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two`,
  `PoissonAlgebra.isMaximalSubalgebra_iff_isCoatom_lieSubalgebra_of_codim_two`.
- Theorem `\label{lPACODIM2a}` (Case 1) and Theorem `\label{PACODIM2}` (Case 1):
  `PoissonAlgebra.codimTwo_of_codimOne_isLieIdeal`,
  `PoissonAlgebra.beta_add_two_eq_of_codimOne_isLieIdeal_algClosed`.
- Nilpotent codimension-two theorem (Section 4.2):
  `PoissonAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`,
  `PoissonAlgebra.beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two`,
  `PoissonAlgebra.isIdeal_of_isNilpotent_of_alphaA_add_two_eq`,
  `PoissonAlgebra.isIdeal_of_isNilpotent_of_alphaA_eq_sub_two`,
  `LieAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`,
  `LieAlgebra.beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section SubalgebraRestriction

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

/-- Restricted `NonUnitalCommRing` structure on a submodule `S` closed under associative
multiplication (`IsAssocSubalgebra S`). -/
@[expose, instance_reducible]
def subalgebraNonUnitalCommRing {S : Submodule R P} (hS : IsAssocSubalgebra S) :
    NonUnitalCommRing S :=
  { (inferInstance : AddCommGroup S) with
    mul := fun x y ↦ ⟨x.1 * y.1, hS x.1 x.2 y.1 y.2⟩
    left_distrib := fun x y z ↦ Subtype.ext (mul_add x.1 y.1 z.1)
    right_distrib := fun x y z ↦ Subtype.ext (add_mul x.1 y.1 z.1)
    zero_mul := fun x ↦ Subtype.ext (zero_mul x.1)
    mul_zero := fun x ↦ Subtype.ext (mul_zero x.1)
    mul_assoc := fun x y z ↦ Subtype.ext (mul_assoc x.1 y.1 z.1)
    mul_comm := fun x y ↦ Subtype.ext (mul_comm x.1 y.1) }

@[simp] lemma coe_subalgebraMul {S : Submodule R P} (hS : IsAssocSubalgebra S) (x y : S) :
    let _ := subalgebraNonUnitalCommRing hS; ((x * y : S) : P) = (x : P) * (y : P) := rfl

/-- Scalar tower compatibility on an associative subalgebra `S`. -/
lemma subalgebraIsScalarTower [IsScalarTower R P P] {S : Submodule R P}
    (hS : IsAssocSubalgebra S) :
    let _ := subalgebraNonUnitalCommRing hS; IsScalarTower R S S := by
  let _ := subalgebraNonUnitalCommRing hS
  exact ⟨fun r x y ↦ Subtype.ext (smul_mul_assoc r x.1 y.1)⟩

/-- Restriction of a bilinear bracket `B` to a Lie subalgebra `S` (`IsLieSubalgebra B S`). -/
def restrictBracket {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} (hS : IsLieSubalgebra B S) :
    S →ₗ[R] S →ₗ[R] S where
  toFun x :=
    { toFun := fun y ↦ ⟨B x.1 y.1, hS x.1 x.2 y.1 y.2⟩
      map_add' := fun y z ↦ Subtype.ext (map_add (B x.1) y.1 z.1)
      map_smul' := fun r y ↦ Subtype.ext (map_smul (B x.1) r y.1) }
  map_add' x y := LinearMap.ext fun z ↦
    Subtype.ext (by change B (x.1 + y.1) z.1 = B x.1 z.1 + B y.1 z.1; simp)
  map_smul' r x := LinearMap.ext fun z ↦
    Subtype.ext (by change B (r • x.1) z.1 = r • B x.1 z.1; simp)

lemma restrictBracket_def {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsLieSubalgebra B S) (x y : S) :
    restrictBracket hS x y = ⟨B x.1 y.1, hS x.1 x.2 y.1 y.2⟩ := by rfl

lemma coe_restrictBracket_apply {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsLieSubalgebra B S) (x y : S) :
    ((restrictBracket hS x y : S) : P) = B x.1 y.1 := by rfl

@[simp, grind =] lemma restrictBracket_apply {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P}
    (hS : IsLieSubalgebra B S) (x y : S) :
    restrictBracket hS x y = ⟨B x.1 y.1, hS x.1 x.2 y.1 y.2⟩ := by rfl

/-- Restricting a Poisson bracket `B` to a Poisson subalgebra `S` yields a Poisson bracket on `S`.
-/
theorem isPoissonBracket_restrictBracket [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P}
    (hB : IsPoissonBracket B) {S : Submodule R P} (hS : IsSubalgebra B S) :
    let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
    IsPoissonBracket (restrictBracket hS.isLieSubalgebra) := by
  let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
  rw [isPoissonBracket_iff]
  exact ⟨fun x ↦ Subtype.ext (hB.apply_self x.1),
    fun x y z ↦ Subtype.ext (hB.jacobi x.1 y.1 z.1),
    fun x y z ↦ Subtype.ext (hB.leibniz_left x.1 y.1 z.1)⟩

private lemma isAbelian_map_subtype_iff [IsScalarTower R P P] {B : P →ₗ[R] P →ₗ[R] P}
    {S : Submodule R P} (hS : IsSubalgebra B S) (T : Submodule R S) :
    let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
    have _ := subalgebraIsScalarTower hS.isAssocSubalgebra
    IsAbelian B (T.map S.subtype) ↔ IsAbelian (restrictBracket hS.isLieSubalgebra) T := by
  let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
  have _ := subalgebraIsScalarTower hS.isAssocSubalgebra
  dsimp only
  rw [isAbelian_iff, isAbelian_iff]
  constructor
  · intro h x hx y hy
    obtain ⟨hm, hb⟩ := h x.1 (Submodule.mem_map_of_mem hx) y.1 (Submodule.mem_map_of_mem hy)
    exact ⟨Subtype.ext hm, Subtype.ext hb⟩
  · intro h _ hx _ hy
    rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Submodule.mem_map.mp hy with ⟨y', hy', rfl⟩
    obtain ⟨hm, hb⟩ := h x' hx' y' hy'
    exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hb⟩

end SubalgebraRestriction

section SubalgebraFieldRestriction

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
  [FiniteDimensional F P]

/-- The maximal abelian subalgebra dimension `alpha` of a Poisson subalgebra `S` is at most
`alpha F B`. -/
theorem alpha_restrictBracket_le {B : P →ₗ[F] P →ₗ[F] P} {S : Submodule F P}
    (hS : IsSubalgebra B S) :
    let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
    have _ := subalgebraIsScalarTower hS.isAssocSubalgebra
    alpha F (restrictBracket hS.isLieSubalgebra) ≤ alpha F B := by
  let _ := subalgebraNonUnitalCommRing hS.isAssocSubalgebra
  have _ := subalgebraIsScalarTower hS.isAssocSubalgebra
  dsimp only
  obtain ⟨T, hT, hdim⟩ := exists_isAbelian_finrank_eq_alpha F (restrictBracket hS.isLieSubalgebra)
  have hT_map : IsAbelian B (T.map S.subtype) := (isAbelian_map_subtype_iff hS T).mpr hT
  have hdim_eq : Module.finrank F (T.map S.subtype) = Module.finrank F T :=
    (Submodule.equivMapOfInjective S.subtype S.injective_subtype T).symm.finrank_eq
  rw [← hdim, ← hdim_eq]
  exact finrank_le_alpha F hT_map

/-- If a codimension-one Poisson subalgebra `B_sub` of `P` contains a codimension-two abelian
subalgebra `A` and `alpha F B + 2 = Module.finrank F P`, then `B_sub` contains an abelian
subalgebra `A₁` of `P` of codimension two that is an ideal inside `B_sub`. -/
theorem exists_isAbelian_ideal_of_codimOne_isSubalgebra
    {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    (hα : alpha F B + 2 = Module.finrank F P) {A B_sub : Submodule F P}
    (hA : IsAbelian B A) (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub) (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) :
    ∃ A₁ : Submodule F P, A₁ ≤ B_sub ∧ IsAbelian B A₁ ∧
      Module.finrank F A₁ + 2 = Module.finrank F P ∧
      ∀ a ∈ A₁, ∀ b ∈ B_sub, a * b ∈ A₁ ∧ B a b ∈ A₁ := by
  let _ := subalgebraNonUnitalCommRing hB_sub.isAssocSubalgebra
  have _ := subalgebraIsScalarTower hB_sub.isAssocSubalgebra
  let B' := restrictBracket hB_sub.isLieSubalgebra
  have hB' : IsPoissonBracket B' := isPoissonBracket_restrictBracket hB hB_sub
  let A_B : Submodule F B_sub := A.comap B_sub.subtype
  have hmap_AB : A_B.map B_sub.subtype = A :=
    le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha) fun y hy ↦ ⟨⟨y, hAB hy⟩, hy, rfl⟩
  have hA_B_ab : IsAbelian B' A_B :=
    (isAbelian_map_subtype_iff hB_sub A_B).mp (hmap_AB.symm ▸ hA)
  have hdim_AB : Module.finrank F A_B = Module.finrank F A := by
    rw [← hmap_AB]
    exact (Submodule.equivMapOfInjective B_sub.subtype B_sub.injective_subtype A_B).finrank_eq
  have hle₁ : Module.finrank F A ≤ alpha F B' := hdim_AB ▸ finrank_le_alpha F hA_B_ab
  have hle₂ : alpha F B' ≤ alpha F B := alpha_restrictBracket_le hB_sub
  have hαB' : alpha F B' + 1 = Module.finrank F B_sub := by omega
  have hβB' : beta F B' + 1 = Module.finrank F B_sub :=
    beta_add_one_eq_of_alpha_add_one_eq hB' hαB'
  obtain ⟨I_B, hIB_ideal, hIB_ab, hIB_dim⟩ := exists_isIdeal_finrank_eq_beta F B'
  let A₁ : Submodule F P := I_B.map B_sub.subtype
  have hA₁_dim : Module.finrank F A₁ = Module.finrank F I_B :=
    (Submodule.equivMapOfInjective B_sub.subtype B_sub.injective_subtype I_B).symm.finrank_eq
  refine ⟨A₁, Submodule.map_subtype_le B_sub I_B,
    (isAbelian_map_subtype_iff hB_sub I_B).mpr hIB_ab, by omega, fun a ha b hb ↦ ?_⟩
  rcases Submodule.mem_map.mp ha with ⟨a', ha', rfl⟩
  obtain ⟨hm, -, hb', -⟩ := isIdeal_iff.mp hIB_ideal a' ha' ⟨b, hb⟩
  exact ⟨⟨a' * ⟨b, hb⟩, hm, rfl⟩, ⟨B' a' ⟨b, hb⟩, hb', rfl⟩⟩

end SubalgebraFieldRestriction

section LemmaLPACODIM2

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
  [FiniteDimensional F P]

/-- If `alpha F B + 2 = Module.finrank F P` and `A` is a codimension-two abelian subalgebra that is
an ideal inside a codimension-one subspace `B_sub` such that `QMap B a` is not nilpotent on `P` for
some `a ∈ A`, then `P` admits a codimension-two abelian Poisson ideal. -/
theorem exists_isIdeal_codim_two_of_not_isNilpotent_QMap {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub)
    (hA_ideal_B : ∀ a ∈ A, ∀ b ∈ B_sub, a * b ∈ A ∧ B a b ∈ A)
    (hnotnil : ∃ a ∈ A, ¬ _root_.IsNilpotent (QMap B a)) :
    ∃ I : Submodule F P,
      IsIdeal B I ∧ IsAbelian B I ∧ Module.finrank F I + 2 = Module.finrank F P := by
  have hB_le_V0 : B_sub ≤ fittingZero B A := fun b hb ↦ by
    rw [mem_fittingZero_iff]; intro a ha
    rw [Module.End.mem_maxGenEigenspace, Module.End.mem_maxGenEigenspace]
    simp only [zero_smul, sub_zero]
    refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩
    · rw [sq, mul_apply_eq_comp, PMap_apply, PMap_apply]
      exact hA.isAssocAbelian a ha (a * b) (hA_ideal_B a ha b hb).1
    · rw [sq, mul_apply_eq_comp, QMap_apply, QMap_apply]
      exact hA.isLieAbelian a ha (B a b) (hA_ideal_B a ha b hb).2
  obtain ⟨a₀, ha₀, hnotnil_a₀⟩ := hnotnil
  have hV0_ne_top : fittingZero B A ≠ ⊤ := fun htop ↦
    hnotnil_a₀ ((fittingZero_eq_top_iff hA).mp htop a₀ ha₀)
  have hV0_eq : fittingZero B A = B_sub := by
    by_contra hne
    have hlt : B_sub < fittingZero B A := lt_of_le_of_ne hB_le_V0 (Ne.symm hne)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_lt hV0_ne_top
    omega
  have hCompl : IsCompl B_sub (fittingOne B A) := by
    have hc := isCompl_fittingZero_fittingOne hB hA; rwa [hV0_eq] at hc
  let V₁ : Submodule F P := fittingOne B A
  have hdim_V₁ : Module.finrank F V₁ = 1 := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B_sub V₁
    rw [hCompl.sup_eq_top, finrank_top, hCompl.disjoint.eq_bot, finrank_bot, add_zero] at hgrass
    omega
  have hpos_V₁ : 0 < Module.finrank F V₁ := by omega
  have _ : Nontrivial V₁ := Module.finrank_pos_iff.mp hpos_V₁
  obtain ⟨v₁, hv₁_ne⟩ := exists_ne (0 : V₁)
  let x : P := v₁.1
  have hx_mem_V₁ : x ∈ V₁ := v₁.2
  have hx_ne : x ≠ 0 := Submodule.coe_eq_zero.not.mpr hv₁_ne
  have hx_notB : x ∉ B_sub := fun hxB ↦ hx_ne (hCompl.disjoint.le_bot ⟨hxB, hx_mem_V₁⟩)
  have hspan_x_le : Submodule.span F {x} ≤ V₁ :=
    (Submodule.span_singleton_le_iff_mem x V₁).mpr hx_mem_V₁
  have hV₁_eq_span : V₁ = Submodule.span F {x} := by
    let Sx : Submodule F V₁ := (Submodule.span F {x}).comap V₁.subtype
    have hmap : Sx.map V₁.subtype = Submodule.span F {x} :=
      le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha) fun y hy ↦ ⟨⟨y, hspan_x_le hy⟩, hy, rfl⟩
    have hdim_Sx : Module.finrank F Sx = 1 := by
      have heq := (Submodule.equivMapOfInjective V₁.subtype V₁.injective_subtype Sx).finrank_eq
      rw [hmap, finrank_span_singleton hx_ne] at heq; exact heq
    have hSx_top : Sx = ⊤ := Submodule.eq_top_of_finrank_eq (hdim_Sx.trans hdim_V₁.symm)
    calc V₁ = (⊤ : Submodule F V₁).map V₁.subtype := (Submodule.map_subtype_top V₁).symm
      _ = Submodule.span F {x} := by rw [← hSx_top, hmap]
  let coordX : P →ₗ[F] F := codimOneCoord hcodimB hx_notB
  have hmem_V₁_eq : ∀ y ∈ V₁, y = coordX y • x := fun y hy ↦ by
    rw [hV₁_eq_span] at hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [map_smul, codimOneCoord_self hcodimB hx_notB, smul_eq_mul, mul_one]
  have hax_zero : ∀ a ∈ A, a * x = 0 := fun a ha ↦ by
    have hmem : a * x ∈ V₁ := PMap_mem_fittingOne hB hA ha hx_mem_V₁
    let c := coordX (a * x)
    have hcx : a * x = c • x := hmem_V₁_eq (a * x) hmem
    have h0 : a * (a * x) = 0 := by rw [← mul_assoc, hA.isAssocAbelian a ha a ha, zero_mul]
    have hsq : a * (a * x) = (c * c) • x := by
      calc a * (a * x) = a * (c • x) := by rw [hcx]
        _ = c • (a * x) := by rw [mul_comm, smul_mul_assoc, mul_comm]
        _ = (c * c) • x := by rw [hcx, smul_smul]
    rw [h0] at hsq
    have hc0 : c = 0 := mul_self_eq_zero.mp ((smul_eq_zero.mp hsq.symm).resolve_right hx_ne)
    rw [hcx, hc0, zero_smul]
  let μ : A →ₗ[F] F := (coordX.comp (LinearMap.flip B x)).comp A.subtype
  have hBax_eq : ∀ a : A, B a.1 x = μ a • x := fun a ↦
    hmem_V₁_eq (B a.1 x) (QMap_mem_fittingOne hB hA a.2 hx_mem_V₁)
  have hμ_a₀_ne : μ ⟨a₀, ha₀⟩ ≠ 0 := fun hμ0 ↦ hnotnil_a₀ <| by
    refine ⟨2, LinearMap.ext fun z ↦ ?_⟩
    have htop := sup_span_eq_top_of_codim_one hcodimB hx_notB
    rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ B_sub ⊔ Submodule.span F {x}) with
      ⟨b, hb, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
    rw [map_add, map_smul, LinearMap.zero_apply]
    have hb0 : (QMap B a₀ ^ 2) b = 0 := by
      rw [sq, mul_apply_eq_comp, QMap_apply, QMap_apply]
      exact hA.isLieAbelian a₀ ha₀ (B a₀ b) (hA_ideal_B a₀ ha₀ b hb).2
    have hx0 : (QMap B a₀ ^ 2) x = 0 := by
      rw [sq, mul_apply_eq_comp, QMap_apply, QMap_apply, hBax_eq ⟨a₀, ha₀⟩, hμ0, zero_smul,
        map_zero]
    rw [hb0, hx0, smul_zero, add_zero]
  let μ₀ := μ ⟨a₀, ha₀⟩
  let K : Submodule F P := (LinearMap.ker μ).map A.subtype
  have hK_le_A : K ≤ A := Submodule.map_subtype_le A (LinearMap.ker μ)
  have hμ_range : LinearMap.range μ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r * μ₀⁻¹) • ⟨a₀, ha₀⟩, by
      rw [map_smul, smul_eq_mul]; change (r * μ₀⁻¹) * μ₀ = r
      rw [mul_assoc, inv_mul_cancel₀ hμ_a₀_ne, mul_one]⟩
  have hK_dim : Module.finrank F K + 1 = Module.finrank F A := by
    have hrn := LinearMap.finrank_range_add_finrank_ker μ
    rw [hμ_range, finrank_top, Module.finrank_self] at hrn
    have heqK : Module.finrank F K = Module.finrank F (LinearMap.ker μ) :=
      (Submodule.equivMapOfInjective A.subtype A.injective_subtype
        (LinearMap.ker μ)).symm.finrank_eq
    omega
  have hmem_K_iff : ∀ k : P, k ∈ K ↔ ∃ hk : k ∈ A, B k x = 0 := fun k ↦ by
    constructor
    · rintro ⟨⟨k', hk'⟩, hker, rfl⟩
      refine ⟨hk', ?_⟩
      have h0 : μ ⟨k', hk'⟩ = 0 := LinearMap.mem_ker.mp hker
      rw [Submodule.coe_subtype, hBax_eq ⟨k', hk'⟩, h0, zero_smul]
    · rintro ⟨hk, hBkx⟩
      refine ⟨⟨k, hk⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      have h0 : μ ⟨k, hk⟩ • x = 0 := (hBax_eq ⟨k, hk⟩).symm.trans hBkx
      exact (smul_eq_zero.mp h0).resolve_right hx_ne
  let A' : Submodule F P := K ⊔ Submodule.span F {x}
  have hx_notK : x ∉ K := fun hxK ↦ hx_notB (hAB (hK_le_A hxK))
  have hdisj_A' : Disjoint K (Submodule.span F {x}) := disjoint_span_of_notMem hx_notK
  have hA'_dim : Module.finrank F A' = Module.finrank F A := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span F {x})
    rw [show K ⊔ Submodule.span F {x} = A' from rfl, hdisj_A'.eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hx_ne] at hgrass
    omega
  have hxx_zero : x * x = 0 := by
    have hx_eq : x = μ₀⁻¹ • B a₀ x := by
      rw [hBax_eq ⟨a₀, ha₀⟩, smul_smul, inv_mul_cancel₀ hμ_a₀_ne, one_smul]
    have hBa₀x_mul : B a₀ x * x = 0 := by
      have hleib := hB.leibniz_left a₀ x x
      rw [hax_zero a₀ ha₀, map_zero, LinearMap.zero_apply, hB.apply_self x, mul_zero,
        add_zero] at hleib
      exact hleib.symm
    rw [congrArg (· * x) hx_eq, smul_mul_assoc, hBa₀x_mul, smul_zero]
  have hA'_assocAb : IsAssocAbelian A' :=
    isAssocAbelian_sup_span_of_zero
      (fun k₁ hk₁ k₂ hk₂ ↦ hA.isAssocAbelian k₁ (hK_le_A hk₁) k₂ (hK_le_A hk₂))
      (fun k hk ↦ hax_zero k (hK_le_A hk)) hxx_zero
  have hA'_lieAb : IsLieAbelian B A' := fun u hu v hv ↦
    (Submodule.mem_bot F).mp (bilin_sup_span_mem B (U := ⊥)
      (fun k₁ hk₁ k₂ hk₂ ↦
        (Submodule.mem_bot F).mpr (hA.isLieAbelian k₁ (hK_le_A hk₁) k₂ (hK_le_A hk₂)))
      (fun k hk ↦ by
        obtain ⟨-, h0⟩ := (hmem_K_iff k).mp hk
        exact ⟨(Submodule.mem_bot F).mpr h0,
          (Submodule.mem_bot F).mpr (by rw [hB.skew x k, h0, neg_zero])⟩)
      ((Submodule.mem_bot F).mpr (hB.apply_self x)) hu hv)
  have hA'_ab : IsAbelian B A' := fun u hu v hv ↦ ⟨hA'_assocAb u hu v hv, hA'_lieAb u hu v hv⟩
  have hB_sub_x : ∀ b ∈ B_sub, B b x ∈ Submodule.span F {x} := fun b hb ↦ by
    have hjac₁ := hB.leibniz_bracket b a₀ (B a₀ x)
    have hjac₂ := hB.leibniz_bracket b a₀ x
    have hba₀_mem : B b a₀ ∈ A := by
      rw [hB.skew b a₀]; exact A.neg_mem (hA_ideal_B a₀ ha₀ b hb).2
    have h1 : B b (B a₀ (B a₀ x)) =
        B (B b a₀) (B a₀ x) + B a₀ (B (B b a₀) x) + B a₀ (B a₀ (B b x)) := by
      rw [hjac₁, hjac₂, map_add, add_assoc]
    have hlhs : B b (B a₀ (B a₀ x)) = (μ₀ * μ₀) • B b x := by
      rw [hBax_eq ⟨a₀, ha₀⟩, map_smul, hBax_eq ⟨a₀, ha₀⟩, smul_smul, map_smul]
    have ht₁ : B (B b a₀) (B a₀ x) ∈ Submodule.span F {x} := by
      rw [hBax_eq ⟨a₀, ha₀⟩, map_smul, hBax_eq ⟨B b a₀, hba₀_mem⟩, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have ht₂ : B a₀ (B (B b a₀) x) ∈ Submodule.span F {x} := by
      rw [hBax_eq ⟨B b a₀, hba₀_mem⟩, map_smul, hBax_eq ⟨a₀, ha₀⟩, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have ht₃ : B a₀ (B a₀ (B b x)) ∈ Submodule.span F {x} := by
      have hb_part : B b x - coordX (B b x) • x ∈ B_sub :=
        sub_codimOneCoord_smul_mem hcodimB hx_notB (B b x)
      have hdecomp : B b x = (B b x - coordX (B b x) • x) + coordX (B b x) • x :=
        (sub_add_cancel _ _).symm
      rw [hdecomp, map_add, map_smul, map_add, map_smul]
      have hb0 : B a₀ (B a₀ (B b x - coordX (B b x) • x)) = 0 :=
        hA.isLieAbelian a₀ ha₀ _ (hA_ideal_B a₀ ha₀ _ hb_part).2
      rw [hb0, zero_add, hBax_eq ⟨a₀, ha₀⟩, map_smul, hBax_eq ⟨a₀, ha₀⟩, smul_smul, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    have hrhs : (μ₀ * μ₀) • B b x ∈ Submodule.span F {x} := by
      rw [← hlhs, h1]
      exact (Submodule.span F {x}).add_mem ((Submodule.span F {x}).add_mem ht₁ ht₂) ht₃
    have hμ₀_sq_ne : μ₀ * μ₀ ≠ 0 := mul_ne_zero hμ_a₀_ne hμ_a₀_ne
    have hsmul := (Submodule.span F {x}).smul_mem (μ₀ * μ₀)⁻¹ hrhs
    rwa [smul_smul, inv_mul_cancel₀ hμ₀_sq_ne, one_smul] at hsmul
  have hB_sub_K : ∀ b ∈ B_sub, ∀ k ∈ K, B b k ∈ K := fun b hb k hk ↦ by
    obtain ⟨hkA, hBkx⟩ := (hmem_K_iff k).mp hk
    have hBbk_A : B b k ∈ A := by
      rw [hB.skew b k]; exact A.neg_mem (hA_ideal_B k hkA b hb).2
    refine (hmem_K_iff (B b k)).mpr ⟨hBbk_A, ?_⟩
    rcases Submodule.mem_span_singleton.mp (hB_sub_x b hb) with ⟨rb, hBbx⟩
    have hjac := hB.leibniz_bracket b k x
    rw [hBkx, map_zero, ← hBbx, map_smul, hBkx, smul_zero, add_zero] at hjac
    exact hjac.symm
  have hA'_lieIdeal : IsLieIdeal B A' := by
    rw [isLieIdeal_iff_of_isPoissonBracket hB]; intro u hu z
    have htop := sup_span_eq_top_of_codim_one hcodimB hx_notB
    rcases Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : z ∈ B_sub ⊔ Submodule.span F {x}) with
      ⟨b, hb, wx, hwx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hwx with ⟨cx, rfl⟩
    rw [map_add, map_smul]
    refine A'.add_mem ?_ ?_
    · rcases Submodule.mem_sup.mp hu with ⟨k, hk, ux, hux, rfl⟩
      rcases Submodule.mem_span_singleton.mp hux with ⟨cu, rfl⟩
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB.skew k b, hB.skew x b]
      exact A'.add_mem (A'.neg_mem (Submodule.mem_sup_left (hB_sub_K b hb k hk)))
        (A'.smul_mem cu (A'.neg_mem (Submodule.mem_sup_right (hB_sub_x b hb))))
    · have hxA' : x ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      rw [hA'_lieAb u hu x hxA', smul_zero]; exact A'.zero_mem
  have hA'_ideal : IsIdeal B A' :=
    isIdeal_of_isLieIdeal_of_finrank_eq_alpha hB hA'_ab (by omega) hA'_lieIdeal
  exact ⟨A', hA'_ideal, hA'_ab, by omega⟩

/-- Under the hypotheses of `exists_isIdeal_codim_two_of_not_isNilpotent_QMap`, the maximal
abelian ideal dimension satisfies `beta F B + 2 = Module.finrank F P`. -/
theorem beta_add_two_eq_of_not_isNilpotent_QMap {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub)
    (hA_ideal_B : ∀ a ∈ A, ∀ b ∈ B_sub, a * b ∈ A ∧ B a b ∈ A)
    (hnotnil : ∃ a ∈ A, ¬ _root_.IsNilpotent (QMap B a)) :
    beta F B + 2 = Module.finrank F P := by
  obtain ⟨I, hI, hI_ab, hI_codim⟩ := exists_isIdeal_codim_two_of_not_isNilpotent_QMap hB hα hA
    hcodimA hcodimB hAB hA_ideal_B hnotnil
  have hle₁ : Module.finrank F I ≤ beta F B := finrank_le_beta F hI hI_ab
  have hle₂ : beta F B ≤ alpha F B := beta_le_alpha F B
  omega

/-- Subtracted-dimension form of `beta_add_two_eq_of_not_isNilpotent_QMap` when
`alpha F B = Module.finrank F P - 2`. -/
theorem beta_eq_sub_two_of_not_isNilpotent_QMap {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B = Module.finrank F P - 2)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub)
    (hA_ideal_B : ∀ a ∈ A, ∀ b ∈ B_sub, a * b ∈ A ∧ B a b ∈ A)
    (hnotnil : ∃ a ∈ A, ¬ _root_.IsNilpotent (QMap B a)) :
    beta F B = Module.finrank F P - 2 := by
  have hβ := beta_add_two_eq_of_not_isNilpotent_QMap hB (by omega) hA hcodimA hcodimB hAB
    hA_ideal_B hnotnil
  omega

end LemmaLPACODIM2

section LemmaMaxLie

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]

private lemma PMap_pow_apply_mul_mem_of_mapsTo {A : Submodule F P} {b : P}
    (hbA : ∀ a ∈ A, b * a ∈ A) (m : ℕ) :
    ∀ a ∈ A, ((PMap F b ^ m) b) * a ∈ A := by
  induction m with
  | zero => intro a ha; simpa [one_apply_eq_self] using hbA a ha
  | succ m ih =>
    intro a ha
    rw [pow_succ', mul_apply_eq_comp, PMap_apply, mul_assoc]
    exact hbA _ (ih a ha)

private lemma bracket_PMap_pow_apply_sub_mem {B : P →ₗ[F] P →ₗ[F] P} (hB : IsPoissonBracket B)
    {A : Submodule F P} {b a : P} (hbA : ∀ x ∈ A, b * x ∈ A)
    {r : F} (hr : B b a - r • b ∈ A) (m : ℕ) :
    B ((PMap F b ^ m) b) a - ((m + 1 : ℕ) : F) • (r • (PMap F b ^ m) b) ∈ A := by
  induction m with
  | zero => simpa [one_apply_eq_self] using hr
  | succ m ih =>
    let u := (PMap F b ^ m) b
    have hu_eq : (PMap F b ^ (m + 1)) b = b * u := by
      rw [pow_succ', mul_apply_eq_comp, PMap_apply]
    let d₀ := B b a - r • b
    let d_m := B u a - ((m + 1 : ℕ) : F) • (r • u)
    have hBba : B b a = d₀ + r • b := (sub_add_cancel _ _).symm
    have hBua : B u a = d_m + ((m + 1 : ℕ) : F) • (r • u) := (sub_add_cancel _ _).symm
    have hnat : ((m + 1 + 1 : ℕ) : F) = ((m + 1 : ℕ) : F) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    have hcalc : B (b * u) a - ((m + 1 + 1 : ℕ) : F) • (r • (b * u)) =
        u * d₀ + b * d_m := by
      rw [hB.leibniz_left b u a, hBba, hBua, add_mul, mul_add, mul_comm d₀ u, smul_mul_assoc,
        mul_comm b (((m + 1 : ℕ) : F) • (r • u)), smul_mul_assoc, smul_mul_assoc, mul_comm u b,
        hnat, add_smul, one_smul]
      abel
    rw [hu_eq, hcalc]
    exact A.add_mem (PMap_pow_apply_mul_mem_of_mapsTo hbA m d₀ hr) (hbA d_m ih)

variable [FiniteDimensional F P]

/-- Over an arbitrary field, a codimension-two abelian subalgebra `A` of a finite-dimensional
Poisson algebra `P` is a maximal Poisson subalgebra if and only if it is maximal among proper Lie
subalgebras of `P`. -/
theorem isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) :
    IsMaximalSubalgebra B A ↔
      A < ⊤ ∧ ∀ L : Submodule F P, IsLieSubalgebra B L → A < L → L = ⊤ := by
  have hA_lt_top : A < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, finrank_top] at hcodim; omega
  constructor
  · intro hmax
    refine ⟨hA_lt_top, fun L hL hAL ↦ ?_⟩
    by_contra hL_ne_top
    have hlt₁ := Submodule.finrank_lt_finrank_of_lt hAL
    have hlt₂ := Submodule.finrank_lt hL_ne_top
    have hdimL : Module.finrank F L = Module.finrank F A + 1 := by omega
    obtain ⟨b, hbL, hb_notA⟩ := IsConcreteLE.exists_of_lt hAL
    have hAb_eq_L : A ⊔ Submodule.span F {b} = L := by
      have hle : A ⊔ Submodule.span F {b} ≤ L :=
        sup_le hAL.le ((Submodule.span_singleton_le_iff_mem b L).mpr hbL)
      have hlt_sup := finrank_lt_sup_span_of_notMem A hb_notA
      have hle_dim := Submodule.finrank_mono hle
      have heq_dim : Module.finrank F ↥(A ⊔ Submodule.span F {b}) = Module.finrank F L := by omega
      exact Submodule.eq_of_le_of_finrank_eq hle heq_dim
    have hnot_proper_ext : ∀ v : P, v ∉ A →
        IsAssocSubalgebra (A ⊔ Submodule.span F {v}) →
        IsLieSubalgebra B (A ⊔ Submodule.span F {v}) → False := fun v hv hAssoc hLie ↦ by
      let S := A ⊔ Submodule.span F {v}
      have hS_sub : IsSubalgebra B S := fun x hx y hy ↦ ⟨hAssoc x hx y hy, hLie x hx y hy⟩
      have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ A.zero_mem)
      have hdisj : Disjoint A (Submodule.span F {v}) := disjoint_span_of_notMem hv
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {v})
      rw [show A ⊔ Submodule.span F {v} = S from rfl, hdisj.eq_bot, finrank_bot, add_zero,
        finrank_span_singleton hv_ne] at hgrass
      have hS_ne_A : S ≠ A := fun heq ↦
        hv (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      have hS_ne_top : S ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hgrass; omega
      rcases hmax.2.2 S hS_sub le_sup_left with hSA | hStop
      · exact hS_ne_A hSA
      · exact hS_ne_top hStop
    by_cases hba : ∃ a ∈ A, b * a ∉ A
    · obtain ⟨a, ha, hba_notA⟩ := hba
      let S := A ⊔ Submodule.span F {a * b}
      have hab_notA : a * b ∉ A := by rwa [mul_comm]
      have hAssoc : IsAssocSubalgebra S :=
        isAssocSubalgebra_of_isAssocAbelian (isAssocAbelian_sup_span_mul hA.isAssocAbelian ha b)
      have hAv_lie : ∀ a' ∈ A, B a' (a * b) ∈ S ∧ B (a * b) a' ∈ S := fun a' ha' ↦ by
        have h1 : B (a * b) a' ∈ S := by
          rw [mul_comm a b, hB.leibniz_left b a a', hA.isLieAbelian a ha a' ha', mul_zero,
            add_zero]
          have hBba'_L : B b a' ∈ A ⊔ Submodule.span F {b} :=
            hAb_eq_L.symm ▸ hL b hbL a' (hAL.le ha')
          rcases Submodule.mem_sup.mp hBba'_L with ⟨a'', ha'', wb, hwb, hsum⟩
          rcases Submodule.mem_span_singleton.mp hwb with ⟨r, rfl⟩
          rw [← hsum, add_mul, hA.isAssocAbelian a'' ha'' a ha, zero_add, smul_mul_assoc,
            mul_comm b a]
          exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
        exact ⟨by rw [hB.skew a' (a * b)]; exact S.neg_mem h1, h1⟩
      have hLie : IsLieSubalgebra B S := fun x hx y hy ↦
        bilin_sup_span_mem B
          (fun a₁ ha₁ a₂ ha₂ ↦ (hA.isLieAbelian a₁ ha₁ a₂ ha₂) ▸ S.zero_mem)
          hAv_lie ((hB.apply_self _) ▸ S.zero_mem) hx hy
      exact hnot_proper_ext (a * b) hab_notA hAssoc hLie
    · push Not at hba
      classical
      have hBba_decomp : ∀ a ∈ A, ∃ r : F, B b a - r • b ∈ A := fun a ha ↦ by
        have hmem : B b a ∈ A ⊔ Submodule.span F {b} := hAb_eq_L.symm ▸ hL b hbL a (hAL.le ha)
        rcases Submodule.mem_sup.mp hmem with ⟨a₁, ha₁, wb, hwb, hsum⟩
        rcases Submodule.mem_span_singleton.mp hwb with ⟨r, rfl⟩
        exact ⟨r, by rw [← hsum, add_sub_cancel_right]; exact ha₁⟩
      rcases or_exists_isIdempotentElem_mem_span_pow (F := F) b with
        hnil | ⟨e, he_span, he_ne, he_idem⟩
      · obtain ⟨m₀, hm₀⟩ := hnil
        have hex : ∃ m : ℕ, (PMap F b ^ m) b ∈ A := ⟨m₀, hm₀.symm ▸ A.zero_mem⟩
        have hm_spec : (PMap F b ^ Nat.find hex) b ∈ A := Nat.find_spec hex
        have hm_ne : Nat.find hex ≠ 0 := fun hz ↦
          hb_notA (by rw [hz, pow_zero, one_apply_eq_self] at hm_spec; exact hm_spec)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
        let u := (PMap F b ^ k) b
        have hu_notA : u ∉ A := Nat.find_min hex (by omega)
        have hu_succ_A : (PMap F b ^ (k + 1)) b ∈ A := by
          rwa [show k + 1 = Nat.find hex by omega]
        have hu_ge_A : ∀ j : ℕ, k + 1 ≤ j → (PMap F b ^ j) b ∈ A := fun j hj ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
          induction d with
          | zero => simpa using hu_succ_A
          | succ d ihd =>
            rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, pow_succ', mul_apply_eq_comp,
              PMap_apply]
            exact hba _ (ihd (by omega))
        let S := A ⊔ Submodule.span F {u}
        have huu_A : u * u ∈ A := by
          rw [PMap_pow_apply_mul_PMap_pow_apply (F := F) b k k]
          exact hu_ge_A (k + k + 1) (by omega)
        have hAssoc : IsAssocSubalgebra S := fun x hx y hy ↦
          bilin_sup_span_mem (mulBil F P)
            (fun a₁ ha₁ a₂ ha₂ ↦ by
              rw [mulBil_apply, hA.isAssocAbelian a₁ ha₁ a₂ ha₂]; exact S.zero_mem)
            (fun a ha ↦ by
              have h1 : u * a ∈ A := PMap_pow_apply_mul_mem_of_mapsTo hba k a ha
              exact ⟨by rw [mulBil_apply, mul_comm]; exact Submodule.mem_sup_left h1,
                Submodule.mem_sup_left h1⟩)
            (Submodule.mem_sup_left huu_A) hx hy
        have hAu_lie : ∀ a ∈ A, B a u ∈ S ∧ B u a ∈ S := fun a ha ↦ by
          obtain ⟨r, hr⟩ := hBba_decomp a ha
          have hsub : B u a - ((k + 1 : ℕ) : F) • (r • u) ∈ A :=
            bracket_PMap_pow_apply_sub_mem hB hba hr k
          have hBua : B u a ∈ S := by
            rw [show B u a = (B u a - ((k + 1 : ℕ) : F) • (r • u)) +
                (((k + 1 : ℕ) : F) * r) • u by rw [smul_smul]; abel]
            exact S.add_mem (Submodule.mem_sup_left hsub)
              (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
          exact ⟨by rw [hB.skew a u]; exact S.neg_mem hBua, hBua⟩
        have hLie : IsLieSubalgebra B S := fun x hx y hy ↦
          bilin_sup_span_mem B
            (fun a₁ ha₁ a₂ ha₂ ↦ (hA.isLieAbelian a₁ ha₁ a₂ ha₂) ▸ S.zero_mem)
            hAu_lie ((hB.apply_self u) ▸ S.zero_mem) hx hy
        exact hnot_proper_ext u hu_notA hAssoc hLie
      · have he_notA : e ∉ A := fun heA ↦
          he_ne (he_idem.eq.symm.trans (hA.isAssocAbelian e heA e heA))
        have heA_mem : ∀ a ∈ A, e * a ∈ A := fun a ha ↦ by
          refine Submodule.span_induction (p := fun z _ ↦ z * a ∈ A)
            (fun _ hz ↦ ?_) (by rw [zero_mul]; exact A.zero_mem)
            (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact A.add_mem hx hy)
            (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact A.smul_mem c hx) he_span
          rcases hz with ⟨m, rfl⟩
          exact PMap_pow_apply_mul_mem_of_mapsTo hba m a ha
        let S := A ⊔ Submodule.span F {e}
        have hAssoc : IsAssocSubalgebra S := fun x hx y hy ↦
          bilin_sup_span_mem (mulBil F P)
            (fun a₁ ha₁ a₂ ha₂ ↦ by
              rw [mulBil_apply, hA.isAssocAbelian a₁ ha₁ a₂ ha₂]; exact S.zero_mem)
            (fun a ha ↦
              ⟨by rw [mulBil_apply, mul_comm]; exact Submodule.mem_sup_left (heA_mem a ha),
                Submodule.mem_sup_left (heA_mem a ha)⟩)
            (by
              rw [mulBil_apply, he_idem.eq]
              exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)) hx hy
        have hLie : IsLieSubalgebra B S := fun x hx y hy ↦
          bilin_sup_span_mem B
            (fun a₁ ha₁ a₂ ha₂ ↦ (hA.isLieAbelian a₁ ha₁ a₂ ha₂) ▸ S.zero_mem)
            (fun a _ ↦ ⟨by
                rw [hB.skew a e, hB.apply_eq_zero_of_isIdempotentElem he_idem a, neg_zero]
                exact S.zero_mem,
              by
                rw [hB.apply_eq_zero_of_isIdempotentElem he_idem a]; exact S.zero_mem⟩)
            ((hB.apply_self e) ▸ S.zero_mem) hx hy
        exact hnot_proper_ext e he_notA hAssoc hLie
  · rintro ⟨hAlt, hmaxL⟩
    refine ⟨hA.isSubalgebra, hAlt.ne, fun S hS hAS ↦ ?_⟩
    by_cases hSA : S = A
    · exact Or.inl hSA
    · exact Or.inr (hmaxL S hS.isLieSubalgebra (lt_of_le_of_ne hAS (Ne.symm hSA)))

/-- Coatomic `LieSubalgebra` formulation of
`isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two` on `hB.LieAlg`. -/
theorem isMaximalSubalgebra_iff_isCoatom_lieSubalgebra_of_codim_two {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodim : Module.finrank F A + 2 = Module.finrank F P) :
    IsMaximalSubalgebra B A ↔
      IsCoatom ((lieSubalgebraEquiv hB).symm ⟨A, hA.isSubalgebra.isLieSubalgebra⟩) := by
  rw [isMaximalSubalgebra_iff_isMaximalLieSubalgebra_of_codim_two hB hA hcodim, IsCoatom]
  let A_L := (lieSubalgebraEquiv hB).symm ⟨A, hA.isSubalgebra.isLieSubalgebra⟩
  have hmem_AL : ∀ x : hB.LieAlg, x ∈ A_L ↔ x.val ∈ A := fun _ ↦ Iff.rfl
  constructor
  · rintro ⟨hAlt, hmaxL⟩
    refine ⟨fun htop ↦ hAlt.ne (Submodule.eq_top_iff'.mpr fun x ↦ ?_), fun L hAL ↦ ?_⟩
    · have hx_AL : (⟨x⟩ : hB.LieAlg) ∈ A_L := by
        change _ ∈ (lieSubalgebraEquiv hB).symm _; rw [htop]; trivial
      exact (hmem_AL ⟨x⟩).mp hx_AL
    · let S := (lieSubalgebraEquiv hB L).1
      have hAS : A ≤ S := fun x hx ↦ ⟨⟨x⟩, hAL.le hx, rfl⟩
      obtain ⟨y, hyL, hy_notAL⟩ := Set.exists_of_ssubset hAL
      have hAS_lt : A < S := lt_of_le_of_ne hAS fun heq ↦
        hy_notAL ((hmem_AL y).mpr (heq ▸ ⟨y, hyL, rfl⟩))
      have hS_top : S = ⊤ := hmaxL S (lieSubalgebraEquiv hB L).2 hAS_lt
      ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hzS : z.val ∈ S := hS_top ▸ Submodule.mem_top
      rcases Submodule.mem_map.mp hzS with ⟨z', hz', hval⟩
      exact (LiePart.ext hval : z' = z) ▸ hz'
  · rintro ⟨hne_top, hcoatom⟩
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hne_top ?_, fun S hS hAS ↦ ?_⟩
    · ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ htop ▸ Submodule.mem_top⟩
    · let L := (lieSubalgebraEquiv hB).symm ⟨S, hS⟩
      obtain ⟨y, hyS, hy_notA⟩ := IsConcreteLE.exists_of_lt hAS
      have hAL_le : A_L ≤ L := fun z hz ↦ hAS.le hz
      have hAL_lt : A_L < L := lt_of_le_of_ne hAL_le fun heq ↦
        hy_notA ((hmem_AL ⟨y⟩).mp (heq.symm ▸ (hyS : ⟨y⟩ ∈ L)))
      have hL_top : L = ⊤ := hcoatom L hAL_lt
      refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
      have hx_L : (⟨x⟩ : hB.LieAlg) ∈ L := by rw [hL_top]; trivial
      exact hx_L

end LemmaMaxLie

section Case1LieIdeal

/-- The Lie center `{z ∈ S | ∀ y ∈ S, B z y = 0}` of a submodule `S` with respect to `B`. -/
def subalgebraLieCenter {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) : Submodule R P where
  carrier := {z : P | z ∈ S ∧ ∀ y ∈ S, B z y = 0}
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1, fun w hw ↦ by
    rw [map_add, LinearMap.add_apply, hx.2 w hw, hy.2 w hw, add_zero]⟩
  zero_mem' := ⟨S.zero_mem, fun _ _ ↦ by simp⟩
  smul_mem' r _ hx := ⟨S.smul_mem r hx.1, fun w hw ↦ by
    rw [map_smul, LinearMap.smul_apply, hx.2 w hw, smul_zero]⟩

lemma subalgebraLieCenter_def {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) :
    (subalgebraLieCenter B S : Set P) = {z : P | z ∈ S ∧ ∀ y ∈ S, B z y = 0} := by rfl

@[simp, grind =] lemma mem_subalgebraLieCenter_iff {R P : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] {B : P →ₗ[R] P →ₗ[R] P} {S : Submodule R P} {z : P} :
    z ∈ subalgebraLieCenter B S ↔ z ∈ S ∧ ∀ y ∈ S, B z y = 0 := by rfl

lemma subalgebraLieCenter_le {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    (B : P →ₗ[R] P →ₗ[R] P) (S : Submodule R P) :
    subalgebraLieCenter B S ≤ S := fun _ hz ↦ (mem_subalgebraLieCenter_iff.mp hz).1

private lemma map_lieDerivedSeries_succ_le {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : IsPoissonBracket B) {k : ℕ}
    {U W : Submodule R P}
    (hk : (LieAlgebra.derivedSeries R hB.LieAlg k).toSubmodule.map
      LiePart.toLinearEquiv.toLinearMap ≤ U)
    (hUW : ∀ u ∈ U, ∀ v ∈ U, B u v ∈ W) :
    (LieAlgebra.derivedSeries R hB.LieAlg (k + 1)).toSubmodule.map
      LiePart.toLinearEquiv.toLinearMap ≤ W := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
  exact hUW x.val (hk (Submodule.mem_map_of_mem hx)) y.val (hk (Submodule.mem_map_of_mem hy))

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [FiniteDimensional F P]

private lemma lieDerivedSeries_three_eq_bot_of_ideal_chain {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) {A₁ B_sub : Submodule F P}
    (hcodimA : Module.finrank F A₁ + 2 = Module.finrank F P)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A₁ ≤ B_sub)
    (hLieAb : IsLieAbelian B A₁) (hA_lie_B : ∀ a ∈ A₁, ∀ b ∈ B_sub, B a b ∈ A₁)
    (hLieIdeal : IsLieIdeal B B_sub) :
    LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ := by
  have hB_ne_top : B_sub ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimB; omega
  obtain ⟨x, -, hx_notB⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hB_ne_top)
  have htopP := sup_span_eq_top_of_codim_one hcodimB hx_notB
  have hA_lt_B : A₁ < B_sub := lt_of_le_of_ne hAB fun heq ↦ by rw [heq] at hcodimA; omega
  obtain ⟨e₁, he₁B, he₁_notA⟩ := IsConcreteLE.exists_of_lt hA_lt_B
  have hsupB : A₁ ⊔ Submodule.span F {e₁} = B_sub := by
    have hle : A₁ ⊔ Submodule.span F {e₁} ≤ B_sub :=
      sup_le hAB ((Submodule.span_singleton_le_iff_mem e₁ B_sub).mpr he₁B)
    have hlt := finrank_lt_sup_span_of_notMem A₁ he₁_notA
    have hle_dim := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have h0 : (LieAlgebra.derivedSeries F hB.LieAlg 0).toSubmodule.map
      LiePart.toLinearEquiv.toLinearMap ≤ ⊤ := le_top
  have h1 := map_lieDerivedSeries_succ_le hB h0 (W := B_sub) fun u _ v _ ↦
    bilin_sup_span_mem B (fun b₁ hb₁ b₂ _ ↦ (hLieIdeal b₁ hb₁ b₂).1)
      (fun b hb ↦ hLieIdeal b hb x) ((hB.apply_self x) ▸ B_sub.zero_mem)
      (htopP ▸ Submodule.mem_top) (htopP ▸ Submodule.mem_top)
  have h2 := map_lieDerivedSeries_succ_le hB h1 (W := A₁) fun u hu v hv ↦
    bilin_sup_span_mem B (fun a₁ ha₁ a₂ ha₂ ↦ (hLieAb a₁ ha₁ a₂ ha₂) ▸ A₁.zero_mem)
      (fun a ha ↦ ⟨hA_lie_B a ha e₁ he₁B,
        by rw [hB.skew e₁ a]; exact A₁.neg_mem (hA_lie_B a ha e₁ he₁B)⟩)
      ((hB.apply_self e₁) ▸ A₁.zero_mem) (hsupB ▸ hu) (hsupB ▸ hv)
  have h3 := map_lieDerivedSeries_succ_le hB h2 (W := ⊥) fun u hu v hv ↦
    (Submodule.mem_bot F).mpr (hLieAb u hu v hv)
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
  intro z hz
  have hmem : z.val ∈ (⊥ : Submodule F P) :=
    h3 (Submodule.mem_map_of_mem (f := LiePart.toLinearEquiv.toLinearMap) hz)
  exact LiePart.ext ((Submodule.mem_bot F).mp hmem)

variable [IsScalarTower F P P]

/-- Core structural dichotomy for Case 1 when `A` is an ideal of a codimension-one Lie ideal
`B_sub` of `P` and `¬ IsIdeal B A`: `B_sub` is an associatively abelian associative ideal, its
Lie center `Z = subalgebraLieCenter B B_sub ≤ A` is an abelian Poisson ideal of codimension three,
`[B_sub, B_sub] ⊆ Z`, and there exist `x ∉ B_sub` and `e₂ ∈ A \ Z` with `B x e₂ ∈ B_sub \ A`. -/
private theorem caseOne_structure_of_not_isIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P) (hAB : A ≤ B_sub)
    (hA_ideal_B : ∀ a ∈ A, ∀ b ∈ B_sub, a * b ∈ A ∧ B a b ∈ A)
    (hLieIdeal : IsLieIdeal B B_sub) (hnotI : ¬ IsIdeal B A) :
    let Z := subalgebraLieCenter B B_sub
    IsAssocAbelian B_sub ∧ IsAssocIdeal B_sub ∧ Z ≤ A ∧ IsIdeal B Z ∧ IsAbelian B Z ∧
      Module.finrank F Z + 3 = Module.finrank F P ∧
      (∀ b₁ ∈ B_sub, ∀ b₂ ∈ B_sub, B b₁ b₂ ∈ Z) ∧
      ∃ x ∉ B_sub, ∃ e₂ ∈ A, B x e₂ ∈ B_sub ∧ B x e₂ ∉ A ∧ e₂ ∉ Z := by
  intro Z
  have hB_ne_top : B_sub ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimB; omega
  obtain ⟨x, -, hx_notB⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hB_ne_top)
  have htopP := sup_span_eq_top_of_codim_one hcodimB hx_notB
  let coordX : P →ₗ[F] F := codimOneCoord hcodimB hx_notB
  have hnotLieI_A : ¬ IsLieIdeal B A := fun hL ↦
    hnotI (isIdeal_of_isLieIdeal_of_finrank_eq_alpha hB hA (by omega) hL)
  have hex_e₂ : ∃ e₂ ∈ A, B x e₂ ∉ A := by
    by_contra hall; push Not at hall
    refine hnotLieI_A ((isLieIdeal_iff_of_isPoissonBracket hB).mpr fun a ha z ↦ ?_)
    rcases Submodule.mem_sup.mp (htopP ▸ Submodule.mem_top : z ∈ B_sub ⊔ Submodule.span F {x}) with
      ⟨b, hb, wx, hwx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hwx with ⟨cx, rfl⟩
    rw [map_add, map_smul, hB.skew a x]
    exact A.add_mem (hA_ideal_B a ha b hb).2 (A.smul_mem cx (A.neg_mem (hall a ha)))
  obtain ⟨e₂, he₂A, hBxe₂_notA⟩ := hex_e₂
  let e₁ := B x e₂
  have he₁B : e₁ ∈ B_sub := (hLieIdeal e₂ (hAB he₂A) x).2
  have hsupB : A ⊔ Submodule.span F {e₁} = B_sub := by
    have hle : A ⊔ Submodule.span F {e₁} ≤ B_sub :=
      sup_le hAB ((Submodule.span_singleton_le_iff_mem e₁ B_sub).mpr he₁B)
    have hlt := finrank_lt_sup_span_of_notMem A (v := e₁) hBxe₂_notA
    have hle_dim := Submodule.finrank_mono hle
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  let A_B : Submodule F B_sub := A.comap B_sub.subtype
  have hmap_AB : A_B.map B_sub.subtype = A :=
    le_antisymm (by rintro _ ⟨a, ha, rfl⟩; exact ha) fun y hy ↦ ⟨⟨y, hAB hy⟩, hy, rfl⟩
  have hcodim_AB : Module.finrank F A_B + 1 = Module.finrank F B_sub := by
    have heq := (Submodule.equivMapOfInjective B_sub.subtype B_sub.injective_subtype A_B).finrank_eq
    rw [hmap_AB] at heq; omega
  have he₁_notAB : (⟨e₁, he₁B⟩ : B_sub) ∉ A_B := hBxe₂_notA
  let coordE₁ : B_sub →ₗ[F] F := codimOneCoord hcodim_AB he₁_notAB
  have hsub_coordE₁ : ∀ b : B_sub, b.1 - coordE₁ b • e₁ ∈ A := fun b ↦
    sub_codimOneCoord_smul_mem hcodim_AB he₁_notAB b
  have he₁e₂_zero : e₁ * e₂ = 0 := by
    let β₀ := coordX (x * e₂)
    have hb_part : x * e₂ - β₀ • x ∈ B_sub := sub_codimOneCoord_smul_mem hcodimB hx_notB (x * e₂)
    let β₂₁ := coordE₁ ⟨x * e₂ - β₀ • x, hb_part⟩
    let a_part := (x * e₂ - β₀ • x) - β₂₁ • e₁
    have ha_part : a_part ∈ A := hsub_coordE₁ ⟨x * e₂ - β₀ • x, hb_part⟩
    have hxe₂_eq : x * e₂ = a_part + β₂₁ • e₁ + β₀ • x := by simp [a_part]
    have h0 : (x * e₂) * e₂ = 0 := by rw [mul_assoc, hA.isAssocAbelian e₂ he₂A e₂ he₂A, mul_zero]
    have hexp : (x * e₂) * e₂ = β₂₁ • (e₁ * e₂) + β₀ • (x * e₂) := by
      calc (x * e₂) * e₂ = (a_part + β₂₁ • e₁ + β₀ • x) * e₂ :=
            congrArg (· * e₂) hxe₂_eq
        _ = a_part * e₂ + β₂₁ • (e₁ * e₂) + β₀ • (x * e₂) := by
            rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
        _ = β₂₁ • (e₁ * e₂) + β₀ • (x * e₂) := by
            rw [hA.isAssocAbelian a_part ha_part e₂ he₂A, zero_add]
    rw [h0] at hexp
    have he₁e₂_B : e₁ * e₂ ∈ B_sub := hAB (by rw [mul_comm]; exact (hA_ideal_B e₂ he₂A e₁ he₁B).1)
    have hβ₀_mem_B : β₀ • (x * e₂) ∈ B_sub := by
      rw [eq_neg_of_add_eq_zero_right hexp.symm]
      exact B_sub.neg_mem (B_sub.smul_mem β₂₁ he₁e₂_B)
    have hβ₀_zero : β₀ = 0 := by
      by_contra hne
      have hxe₂_B : x * e₂ ∈ B_sub := by
        have hsm := B_sub.smul_mem β₀⁻¹ hβ₀_mem_B
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      exact hne (codimOneCoord_apply_mem hcodimB hx_notB hxe₂_B)
    rw [hβ₀_zero, zero_smul, add_zero] at hexp hxe₂_eq
    by_cases hβ₂₁ : β₂₁ = 0
    · rw [hβ₂₁, zero_smul, add_zero] at hxe₂_eq
      have hleib := hB.leibniz_left x e₂ e₂
      rw [hxe₂_eq, hA.isLieAbelian a_part ha_part e₂ he₂A, hB.apply_self e₂, mul_zero,
        add_zero] at hleib
      exact hleib.symm
    · exact (smul_eq_zero.mp hexp.symm).resolve_left hβ₂₁
  have he₁_mul_B : ∀ b ∈ B_sub, b * e₂ = 0 → e₁ * b = 0 := fun b hb hbe₂ ↦ by
    have hleib := hB.leibniz_right x e₂ b
    rw [mul_comm e₂ b, hbe₂, map_zero] at hleib
    have hBxb_B : B x b ∈ B_sub := (hLieIdeal b hb x).2
    have ha_part : B x b - coordE₁ ⟨B x b, hBxb_B⟩ • e₁ ∈ A := hsub_coordE₁ ⟨B x b, hBxb_B⟩
    have hBxb_eq : B x b = (B x b - coordE₁ ⟨B x b, hBxb_B⟩ • e₁) +
        coordE₁ ⟨B x b, hBxb_B⟩ • e₁ := (sub_add_cancel _ _).symm
    have he₂_Bxb : e₂ * B x b = 0 := by
      rw [hBxb_eq, mul_add, hA.isAssocAbelian e₂ he₂A _ ha_part, zero_add,
        mul_comm e₂, smul_mul_assoc, he₁e₂_zero, smul_zero]
    rw [he₂_Bxb, add_zero] at hleib
    exact hleib.symm
  have he₁_mul_A : ∀ a ∈ A, a * e₁ = 0 := fun a ha ↦ by
    rw [mul_comm]
    exact he₁_mul_B a (hAB ha) (hA.isAssocAbelian a ha e₂ he₂A)
  have he₁e₁_zero : e₁ * e₁ = 0 := he₁_mul_B e₁ he₁B he₁e₂_zero
  have hB_assocAb : IsAssocAbelian B_sub := fun u hu v hv ↦
    isAssocAbelian_sup_span_of_zero hA.isAssocAbelian he₁_mul_A he₁e₁_zero
      u (hsupB ▸ hu) v (hsupB ▸ hv)
  have hB_assocIdeal : IsAssocIdeal B_sub :=
    isAssocIdeal_of_isAssocAbelian_codim_one hB_assocAb hcodimB
  let αMap : A →ₗ[F] F :=
    { toFun := fun a ↦ coordE₁ ⟨B x a.1, (hLieIdeal a.1 (hAB a.2) x).2⟩
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; congr 1; exact Subtype.ext (map_add (B x) a₁.1 a₂.1)
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (map_smul (B x) r a.1) }
  have hα_e₂ : αMap ⟨e₂, he₂A⟩ = 1 := codimOneCoord_self hcodim_AB he₁_notAB
  let VZ : Submodule F P := (LinearMap.ker αMap).map A.subtype
  have hVZ_le_A : VZ ≤ A := Submodule.map_subtype_le A (LinearMap.ker αMap)
  have hVZ_dim : Module.finrank F VZ + 1 = Module.finrank F A := by
    have hrange : LinearMap.range αMap = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
      ⟨r • ⟨e₂, he₂A⟩, by rw [map_smul, hα_e₂, smul_eq_mul, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker αMap
    rw [hrange, finrank_top, Module.finrank_self] at hrn
    have heq : Module.finrank F VZ = Module.finrank F (LinearMap.ker αMap) :=
      (Submodule.equivMapOfInjective A.subtype A.injective_subtype
        (LinearMap.ker αMap)).symm.finrank_eq
    omega
  have hVZ_le_Z : VZ ≤ Z := by
    rintro _ ⟨⟨v, hvA⟩, hker, rfl⟩
    have hα0 : coordE₁ ⟨B x v, (hLieIdeal v (hAB hvA) x).2⟩ = 0 := LinearMap.mem_ker.mp hker
    have hBxv_A : B x v ∈ A := by
      have hsub := hsub_coordE₁ ⟨B x v, (hLieIdeal v (hAB hvA) x).2⟩
      rwa [hα0, zero_smul, sub_zero] at hsub
    have hBe₁v : B e₁ v = 0 := by
      have hjac := hB.leibniz_bracket x e₂ v
      rw [hA.isLieAbelian e₂ he₂A v hvA, map_zero, hA.isLieAbelian e₂ he₂A (B x v) hBxv_A,
        add_zero] at hjac
      exact hjac.symm
    refine mem_subalgebraLieCenter_iff.mpr ⟨hAB hvA, fun y hy ↦ ?_⟩
    rcases Submodule.mem_sup.mp (hsupB ▸ hy : y ∈ A ⊔ Submodule.span F {e₁}) with
      ⟨a, ha, we, hwe, rfl⟩
    rcases Submodule.mem_span_singleton.mp hwe with ⟨ce, rfl⟩
    rw [Submodule.coe_subtype, map_add, map_smul, hA.isLieAbelian v hvA a ha, hB.skew v e₁,
      hBe₁v, neg_zero, smul_zero, add_zero]
  have hA_decomp_VZ : ∀ a : A, a.1 - αMap a • e₂ ∈ VZ := fun a ↦ by
    have hmemA : a.1 - αMap a • e₂ ∈ A := A.sub_mem a.2 (A.smul_mem (αMap a) he₂A)
    refine ⟨⟨a.1 - αMap a • e₂, hmemA⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    change αMap (a - αMap a • ⟨e₂, he₂A⟩) = 0
    rw [map_sub, map_smul, hα_e₂, smul_eq_mul, mul_one, sub_self]
  have hBB_span : ∀ b₁ ∈ B_sub, ∀ b₂ ∈ B_sub, B b₁ b₂ ∈ Submodule.span F {B e₁ e₂} := by
    have hBe₁_A : ∀ a ∈ A, B e₁ a ∈ Submodule.span F {B e₁ e₂} := fun a ha ↦ by
      have hv : a - αMap ⟨a, ha⟩ • e₂ ∈ Z := hVZ_le_Z (hA_decomp_VZ ⟨a, ha⟩)
      have h0 : B e₁ (a - αMap ⟨a, ha⟩ • e₂) = 0 := by
        rw [hB.skew e₁]; exact neg_eq_zero.mpr ((mem_subalgebraLieCenter_iff.mp hv).2 e₁ he₁B)
      have heq : B e₁ a = αMap ⟨a, ha⟩ • B e₁ e₂ := by
        calc B e₁ a = B e₁ ((a - αMap ⟨a, ha⟩ • e₂) + αMap ⟨a, ha⟩ • e₂) := by rw [sub_add_cancel]
          _ = αMap ⟨a, ha⟩ • B e₁ e₂ := by rw [map_add, map_smul, h0, zero_add]
      rw [heq]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    intro b₁ hb₁ b₂ hb₂
    exact bilin_sup_span_mem B
      (fun a₁ ha₁ a₂ ha₂ ↦ (hA.isLieAbelian a₁ ha₁ a₂ ha₂) ▸ (Submodule.span F {B e₁ e₂}).zero_mem)
      (fun a ha ↦ ⟨by rw [hB.skew a e₁]; exact (Submodule.span F {B e₁ e₂}).neg_mem (hBe₁_A a ha),
        hBe₁_A a ha⟩)
      ((hB.apply_self e₁) ▸ (Submodule.span F {B e₁ e₂}).zero_mem)
      (hsupB ▸ hb₁) (hsupB ▸ hb₂)
  have hBe₁e₂_ne : B e₁ e₂ ≠ 0 := fun h0 ↦ by
    have hB_lieAb : IsLieAbelian B B_sub := fun b₁ hb₁ b₂ hb₂ ↦ by
      have hmem := hBB_span b₁ hb₁ b₂ hb₂
      rwa [h0, Submodule.span_zero_singleton, Submodule.mem_bot] at hmem
    have hB_ab : IsAbelian B B_sub := fun b₁ hb₁ b₂ hb₂ ↦
      ⟨hB_assocAb b₁ hb₁ b₂ hb₂, hB_lieAb b₁ hb₁ b₂ hb₂⟩
    have hle := finrank_le_alpha F hB_ab
    omega
  have hZ_eq_VZ : Z = VZ := by
    apply le_antisymm _ hVZ_le_Z
    intro z hz
    obtain ⟨hzB, hz_cent⟩ := mem_subalgebraLieCenter_iff.mp hz
    let c₁ := coordE₁ ⟨z, hzB⟩
    have ha : z - c₁ • e₁ ∈ A := hsub_coordE₁ ⟨z, hzB⟩
    let c₂ := αMap ⟨z - c₁ • e₁, ha⟩
    have hv : (z - c₁ • e₁) - c₂ • e₂ ∈ VZ := hA_decomp_VZ ⟨z - c₁ • e₁, ha⟩
    let v := (z - c₁ • e₁) - c₂ • e₂
    have hz_eq : z = v + c₂ • e₂ + c₁ • e₁ := by simp [v]
    have hvZ : v ∈ Z := hVZ_le_Z hv
    have hc₂_zero : c₂ = 0 := by
      have h0 : B z e₁ = 0 := hz_cent e₁ he₁B
      rw [hz_eq, map_add, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        (mem_subalgebraLieCenter_iff.mp hvZ).2 e₁ he₁B, hB.apply_self e₁, smul_zero, zero_add,
        add_zero, hB.skew e₂ e₁, smul_neg, neg_eq_zero] at h0
      exact (smul_eq_zero.mp h0).resolve_right hBe₁e₂_ne
    have hc₁_zero : c₁ = 0 := by
      have h0 : B z e₂ = 0 := hz_cent e₂ (hAB he₂A)
      rw [hz_eq, hc₂_zero, zero_smul, add_zero, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, (mem_subalgebraLieCenter_iff.mp hvZ).2 e₂ (hAB he₂A),
        zero_add] at h0
      exact (smul_eq_zero.mp h0).resolve_right hBe₁e₂_ne
    rw [hz_eq, hc₂_zero, hc₁_zero, zero_smul, zero_smul, add_zero, add_zero]
    exact hv
  have hZ_le_A : Z ≤ A := hZ_eq_VZ ▸ hVZ_le_A
  have hZ_dim : Module.finrank F Z + 3 = Module.finrank F P := by
    rw [hZ_eq_VZ]; omega
  have hZ_ab : IsAbelian B Z := fun z₁ hz₁ z₂ hz₂ ↦
    ⟨hB_assocAb z₁ (subalgebraLieCenter_le B B_sub hz₁) z₂ (subalgebraLieCenter_le B B_sub hz₂),
      (mem_subalgebraLieCenter_iff.mp hz₁).2 z₂ (subalgebraLieCenter_le B B_sub hz₂)⟩
  have hZ_ideal : IsIdeal B Z := by
    rw [isIdeal_iff_of_isPoissonBracket hB]; intro z hz y
    obtain ⟨hzB, hz_cent⟩ := mem_subalgebraLieCenter_iff.mp hz
    refine ⟨mem_subalgebraLieCenter_iff.mpr ⟨hB_assocIdeal z hzB y, fun b hb ↦ ?_⟩,
      mem_subalgebraLieCenter_iff.mpr ⟨(hLieIdeal z hzB y).1, fun b hb ↦ ?_⟩⟩
    · rw [hB.leibniz_left z y b, hz_cent b hb, zero_mul, zero_add]
      exact hB_assocAb z hzB (B y b) (hLieIdeal b hb y).2
    · have hjac := hB.leibniz_bracket z y b
      rw [hz_cent (B y b) (hLieIdeal b hb y).2, hz_cent b hb, map_zero, add_zero] at hjac
      exact hjac.symm
  have hBe₁e₂_Z : B e₁ e₂ ∈ Z := by
    by_contra hnotZ
    have hBe₁e₂_A : B e₁ e₂ ∈ A := by
      rw [hB.skew e₁ e₂]; exact A.neg_mem (hA_ideal_B e₂ he₂A e₁ he₁B).2
    have hsupA : Z ⊔ Submodule.span F {B e₁ e₂} = A := by
      have hle : Z ⊔ Submodule.span F {B e₁ e₂} ≤ A :=
        sup_le hZ_le_A ((Submodule.span_singleton_le_iff_mem _ A).mpr hBe₁e₂_A)
      have hlt := finrank_lt_sup_span_of_notMem Z hnotZ
      have hle_dim := Submodule.finrank_mono hle
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hBx_Be₁e₂ : B x (B e₁ e₂) ∈ A := by
      have hjac := hB.leibniz_bracket x e₁ e₂
      have hBxe₁_B : B x e₁ ∈ B_sub := (hLieIdeal e₁ he₁B x).2
      have ha₁ : B x e₁ - coordE₁ ⟨B x e₁, hBxe₁_B⟩ • e₁ ∈ A := hsub_coordE₁ ⟨B x e₁, hBxe₁_B⟩
      have heq : B x e₁ = (B x e₁ - coordE₁ ⟨B x e₁, hBxe₁_B⟩ • e₁) +
          coordE₁ ⟨B x e₁, hBxe₁_B⟩ • e₁ := (sub_add_cancel _ _).symm
      rw [hjac, show B x e₂ = e₁ from rfl, hB.apply_self e₁, add_zero, heq, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hA.isLieAbelian _ ha₁ e₂ he₂A, zero_add]
      exact A.smul_mem _ hBe₁e₂_A
    have hBx_A : ∀ a ∈ A, B x a ∈ A := fun a ha ↦ by
      rcases Submodule.mem_sup.mp (hsupA ▸ ha : a ∈ Z ⊔ Submodule.span F {B e₁ e₂}) with
        ⟨z, hz, wu, hwu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hwu with ⟨cu, rfl⟩
      rw [map_add, map_smul]
      exact A.add_mem (hZ_le_A (hZ_ideal z hz x).2.2.2) (A.smul_mem cu hBx_Be₁e₂)
    have hLieI_A : IsLieIdeal B A :=
      (isLieIdeal_iff_of_isPoissonBracket hB).mpr fun a ha y ↦ by
        rcases Submodule.mem_sup.mp (htopP ▸ Submodule.mem_top : y ∈ B_sub ⊔ Submodule.span F {x})
          with ⟨b, hb, wx, hwx, rfl⟩
        rcases Submodule.mem_span_singleton.mp hwx with ⟨cx, rfl⟩
        rw [map_add, map_smul, hB.skew a x]
        exact A.add_mem (hA_ideal_B a ha b hb).2 (A.smul_mem cx (A.neg_mem (hBx_A a ha)))
    exact hnotLieI_A hLieI_A
  have he₂_notZ : e₂ ∉ Z := fun he₂Z ↦
    hBe₁e₂_ne (by
      rw [hB.skew e₁ e₂]
      exact neg_eq_zero.mpr ((mem_subalgebraLieCenter_iff.mp he₂Z).2 e₁ he₁B))
  exact ⟨hB_assocAb, hB_assocIdeal, hZ_le_A, hZ_ideal, hZ_ab, hZ_dim,
    fun b₁ hb₁ b₂ hb₂ ↦ (Submodule.span_singleton_le_iff_mem _ Z).mpr hBe₁e₂_Z
      (hBB_span b₁ hb₁ b₂ hb₂),
    x, hx_notB, e₂, he₂A, he₁B, hBxe₂_notA, he₂_notZ⟩

private theorem exists_isIdeal_codim_two_of_subalgebraLieCenter_ext {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {B_sub : Submodule F P} (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hB_assocAb : IsAssocAbelian B_sub)
    (hZ_ideal : IsIdeal B (subalgebraLieCenter B B_sub))
    (hZ_dim : Module.finrank F (subalgebraLieCenter B B_sub) + 3 = Module.finrank F P)
    (hBB_Z : ∀ b₁ ∈ B_sub, ∀ b₂ ∈ B_sub, B b₁ b₂ ∈ subalgebraLieCenter B B_sub)
    {x w : P} (hx_notB : x ∉ B_sub) (hwB : w ∈ B_sub)
    (hw_notZ : w ∉ subalgebraLieCenter B B_sub)
    (hBxw : B x w ∈ subalgebraLieCenter B B_sub ⊔ Submodule.span F {w}) :
    ∃ I : Submodule F P,
      IsIdeal B I ∧ IsAbelian B I ∧ Module.finrank F I + 2 = Module.finrank F P := by
  let Z := subalgebraLieCenter B B_sub
  have hZ_dim' : Module.finrank F Z + 3 = Module.finrank F P := hZ_dim
  let A' := Z ⊔ Submodule.span F {w}
  have hA'_le_B : A' ≤ B_sub :=
    sup_le (subalgebraLieCenter_le B B_sub) ((Submodule.span_singleton_le_iff_mem w B_sub).mpr hwB)
  have hw_ne : w ≠ 0 := fun h0 ↦ hw_notZ (h0 ▸ Z.zero_mem)
  have hdisj : Disjoint Z (Submodule.span F {w}) := disjoint_span_of_notMem hw_notZ
  have hA'_dim : Module.finrank F A' + 2 = Module.finrank F P := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Z (Submodule.span F {w})
    rw [show Z ⊔ Submodule.span F {w} = A' from rfl, hdisj.eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hw_ne] at hgrass
    omega
  have hA'_lieAb : IsLieAbelian B A' := fun u hu v hv ↦
    (Submodule.mem_bot F).mp (bilin_sup_span_mem B (U := ⊥)
      (fun z₁ hz₁ z₂ hz₂ ↦ (Submodule.mem_bot F).mpr
        ((mem_subalgebraLieCenter_iff.mp hz₁).2 z₂ (subalgebraLieCenter_le B B_sub hz₂)))
      (fun z hz ↦ by
        have h0 := (mem_subalgebraLieCenter_iff.mp hz).2 w hwB
        exact ⟨(Submodule.mem_bot F).mpr h0,
          (Submodule.mem_bot F).mpr (by rw [hB.skew w z, h0, neg_zero])⟩)
      ((Submodule.mem_bot F).mpr (hB.apply_self w)) hu hv)
  have hA'_ab : IsAbelian B A' := fun u hu v hv ↦
    ⟨hB_assocAb u (hA'_le_B hu) v (hA'_le_B hv), hA'_lieAb u hu v hv⟩
  have htopP := sup_span_eq_top_of_codim_one hcodimB hx_notB
  have hA'_lieIdeal : IsLieIdeal B A' := by
    rw [isLieIdeal_iff_of_isPoissonBracket hB]; intro u hu y
    rcases Submodule.mem_sup.mp (htopP ▸ Submodule.mem_top : y ∈ B_sub ⊔ Submodule.span F {x}) with
      ⟨b, hb, wx, hwx, rfl⟩
    rcases Submodule.mem_span_singleton.mp hwx with ⟨cx, rfl⟩
    rw [map_add, map_smul]
    refine A'.add_mem (Submodule.mem_sup_left (hBB_Z u (hA'_le_B hu) b hb)) (A'.smul_mem cx ?_)
    rcases Submodule.mem_sup.mp hu with ⟨z, hz, wu, hwu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hwu with ⟨cu, rfl⟩
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB.skew w x]
    exact A'.add_mem (Submodule.mem_sup_left (hZ_ideal z hz x).2.2.1)
      (A'.smul_mem cu (A'.neg_mem hBxw))
  exact ⟨A', isIdeal_of_isLieIdeal_of_finrank_eq_alpha hB hA'_ab (by omega) hA'_lieIdeal,
    hA'_ab, hA'_dim⟩

/-- Case 1 of the codimension-two classification: if `alpha F B + 2 = Module.finrank F P` and a
codimension-one Poisson subalgebra `B_sub` containing a codimension-two abelian subalgebra `A` is a
Lie ideal of `P`, then `P`'s Lie algebra is `3`-step solvable and either
`beta F B + 2 = Module.finrank F P` or the Lie center `subalgebraLieCenter B B_sub` is an abelian
Poisson ideal of codimension three with `IsAssocAbelian B_sub` and
`beta F B + 3 = Module.finrank F P`. -/
theorem codimTwo_of_codimOne_isLieIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) (hLieIdeal : IsLieIdeal B B_sub) :
    LieAlgebra.derivedSeries F hB.LieAlg 3 = ⊥ ∧
      (beta F B + 2 = Module.finrank F P ∨
        (IsIdeal B (subalgebraLieCenter B B_sub) ∧
          IsAbelian B (subalgebraLieCenter B B_sub) ∧
          Module.finrank F (subalgebraLieCenter B B_sub) + 3 = Module.finrank F P ∧
          IsAssocAbelian B_sub ∧ beta F B + 3 = Module.finrank F P)) := by
  obtain ⟨A₁, hA₁B, hA₁_ab, hA₁_codim, hA₁_ideal_B⟩ :=
    exists_isAbelian_ideal_of_codimOne_isSubalgebra hB hα hA hcodimA hB_sub hcodimB hAB
  have hsolv := lieDerivedSeries_three_eq_bot_of_ideal_chain hB hA₁_codim hcodimB hA₁B
    hA₁_ab.isLieAbelian (fun a ha b hb ↦ (hA₁_ideal_B a ha b hb).2) hLieIdeal
  refine ⟨hsolv, ?_⟩
  by_cases hβ2 : beta F B + 2 = Module.finrank F P
  · exact Or.inl hβ2
  · right
    have hnotI : ¬ IsIdeal B A₁ := fun hI ↦ hβ2 <| by
      have h1 := finrank_le_beta F hI hA₁_ab
      have h2 := beta_le_alpha F B
      omega
    obtain ⟨hB_assocAb, -, -, hZ_ideal, hZ_ab, hZ_dim, -, -⟩ :=
      caseOne_structure_of_not_isIdeal hB hα hA₁_ab hA₁_codim hcodimB hA₁B hA₁_ideal_B hLieIdeal
        hnotI
    have hle₁ := finrank_le_beta F hZ_ideal hZ_ab
    have hle₂ := beta_le_alpha F B
    exact ⟨hZ_ideal, hZ_ab, hZ_dim, hB_assocAb, by omega⟩

end Case1LieIdeal

section AlgClosedCase1

variable {F P : Type*} [Field F] [IsAlgClosed F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [FiniteDimensional F P]

/-- Over an algebraically closed field, if `alpha F B + 2 = Module.finrank F P` and a
codimension-one Poisson subalgebra `B_sub` containing a codimension-two abelian subalgebra `A` is a
Lie ideal of `P`, then `beta F B + 2 = Module.finrank F P`. -/
theorem beta_add_two_eq_of_codimOne_isLieIdeal_algClosed {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B + 2 = Module.finrank F P)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) (hLieIdeal : IsLieIdeal B B_sub) :
    beta F B + 2 = Module.finrank F P := by
  obtain ⟨A₁, hA₁B, hA₁_ab, hA₁_codim, hA₁_ideal_B⟩ :=
    exists_isAbelian_ideal_of_codimOne_isSubalgebra hB hα hA hcodimA hB_sub hcodimB hAB
  by_cases hI : IsIdeal B A₁
  · have h1 := finrank_le_beta F hI hA₁_ab
    have h2 := beta_le_alpha F B
    omega
  · obtain ⟨hB_assocAb, -, -, hZ_ideal, -, hZ_dim, hBB_Z, x, hx_notB, e₂, he₂A, -, -, he₂_notZ⟩ :=
      caseOne_structure_of_not_isIdeal hB hα hA₁_ab hA₁_codim hcodimB hA₁B hA₁_ideal_B hLieIdeal hI
    let Z := subalgebraLieCenter B B_sub
    let Z_B : Submodule F B_sub := Z.comap B_sub.subtype
    have hMapsB : Set.MapsTo (QMap B x) B_sub B_sub := fun b hb ↦ (hLieIdeal b hb x).2
    let gB : Module.End F B_sub := (QMap B x).restrict hMapsB
    have hZB_le : Z_B ≤ Z_B.comap gB := fun z hz ↦ (hZ_ideal z.1 hz x).2.2.2
    let gQ : Module.End F (B_sub ⧸ Z_B) := Submodule.mapQ Z_B Z_B gB hZB_le
    have hq_ne : Z_B.mkQ ⟨e₂, hA₁B he₂A⟩ ≠ 0 := fun h0 ↦
      he₂_notZ ((Submodule.Quotient.mk_eq_zero Z_B).mp h0)
    have _ : Nontrivial (B_sub ⧸ Z_B) := ⟨⟨Z_B.mkQ ⟨e₂, hA₁B he₂A⟩, 0, hq_ne⟩⟩
    obtain ⟨χ, q, hq0, hq_eig⟩ :=
      TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed (fun _ : Unit ↦ gQ)
        (fun _ _ h ↦ (h rfl).elim)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Z_B q
    have hw_notZ : w.1 ∉ Z := fun hwZ ↦ hq0 ((Submodule.Quotient.mk_eq_zero Z_B).mpr hwZ)
    have hq_eq : gQ (Z_B.mkQ w) = χ () • Z_B.mkQ w := Module.End.mem_eigenspace_iff.mp (hq_eig ())
    have hdiff_ZB : gB w - χ () • w ∈ Z_B := by
      rw [← Submodule.Quotient.mk_eq_zero Z_B]
      change Z_B.mkQ (gB w - χ () • w) = 0
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr hq_eq
    have hBxw : B x w.1 ∈ Z ⊔ Submodule.span F {w.1} := by
      have hdz : B x w.1 - χ () • w.1 ∈ Z := hdiff_ZB
      rw [show B x w.1 = (B x w.1 - χ () • w.1) + χ () • w.1 by abel]
      exact (Z ⊔ Submodule.span F {w.1}).add_mem (Submodule.mem_sup_left hdz)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
    obtain ⟨I, hI', hI'_ab, hI'_codim⟩ := exists_isIdeal_codim_two_of_subalgebraLieCenter_ext
      hB hα hcodimB hB_assocAb hZ_ideal hZ_dim hBB_Z hx_notB w.2 hw_notZ hBxw
    have h1 := finrank_le_beta F hI' hI'_ab
    have h2 := beta_le_alpha F B
    omega

/-- Subtracted-dimension form of `beta_add_two_eq_of_codimOne_isLieIdeal_algClosed` when
`alpha F B = Module.finrank F P - 2`. -/
theorem beta_eq_sub_two_of_codimOne_isLieIdeal_algClosed {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hα : alpha F B = Module.finrank F P - 2)
    {A B_sub : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P)
    (hB_sub : IsSubalgebra B B_sub)
    (hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P)
    (hAB : A ≤ B_sub) (hLieIdeal : IsLieIdeal B B_sub) :
    beta F B = Module.finrank F P - 2 := by
  have hβ := beta_add_two_eq_of_codimOne_isLieIdeal_algClosed hB (by omega) hA hcodimA hB_sub
    hcodimB hAB hLieIdeal
  omega

end AlgClosedCase1

section NilpotentCodimTwo

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P]
  [FiniteDimensional F P]

private lemma normalizer_codim_one_and_isIdeal_of_isNilpotent {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B) {A : Submodule F P} (hA : IsAbelian B A)
    (hcodimA : Module.finrank F A + 2 = Module.finrank F P) (hnotI : ¬ IsIdeal B A) :
    A ≤ normalizer B A ∧ IsSubalgebra B (normalizer B A) ∧
      Module.finrank F (normalizer B A) + 1 = Module.finrank F P ∧
      IsIdeal B (normalizer B A) ∧
      ∀ a ∈ A, ∀ b ∈ normalizer B A, a * b ∈ A ∧ B a b ∈ A := by
  let B_sub := normalizer B A
  have hA_ne_top : A ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hcodimA; omega
  have hlt : A < B_sub := Dialgebra.lt_normalizer_of_isNilpotent hnil hA.isSubalgebra hA_ne_top
  have hB_ne_top : B_sub ≠ ⊤ := fun htop ↦ hnotI (normalizer_eq_top_iff_isIdeal.mp htop)
  have hB_sub : IsSubalgebra B B_sub := isSubalgebra_normalizer hB
  have hlt₁ := Submodule.finrank_lt_finrank_of_lt hlt
  have hlt₂ := Submodule.finrank_lt hB_ne_top
  have hcodimB : Module.finrank F B_sub + 1 = Module.finrank F P := by omega
  have hmaxB : IsMaximalSubalgebra B B_sub :=
    ⟨hB_sub, hB_ne_top, fun S _ hBS ↦ by
      by_cases hSB : S = B_sub
      · exact Or.inl hSB
      · right
        have hltS := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hBS (Ne.symm hSB))
        have hleS := Submodule.finrank_le S
        exact Submodule.eq_top_of_finrank_eq (by omega)⟩
  have hIdealB : IsIdeal B B_sub := normalizer_eq_top_iff_isIdeal.mp
    (normalizer_eq_top_of_isNilpotent_of_isMaximalSubalgebra hB hnil hmaxB)
  exact ⟨hlt.le, hB_sub, hcodimB, hIdealB, fun a ha b hb ↦
    ⟨(mem_normalizer_iff.mp hb a ha).1, (mem_normalizer_iff.mp hb a ha).2.2.1⟩⟩

private lemma pos_beta_of_isNilpotent_of_pos_finrank {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B) (hpos : 0 < Module.finrank F P) :
    1 ≤ beta F B := by
  classical
  have htop_ne_bot : (⊤ : Submodule F P) ≠ ⊥ := fun h ↦ by
    rw [← finrank_top F P, h, finrank_bot] at hpos; omega
  have hm_spec : lowerCentralSeries B (Nat.find hnil) = ⊥ := Nat.find_spec hnil
  have hm_ne : Nat.find hnil ≠ 0 := fun hz ↦
    htop_ne_bot (by rw [hz, lowerCentralSeries_zero] at hm_spec; exact hm_spec)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_ne_bot : lowerCentralSeries B k ≠ ⊥ := Nat.find_min hnil (by omega)
  have hk_succ : lowerCentralSeries B (k + 1) = ⊥ := by rwa [show k + 1 = Nat.find hnil by omega]
  obtain ⟨z, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff _).mp hk_ne_bot
  have hz_ann : z ∈ annihilator B := mem_annihilator_iff.mpr fun y ↦
    ⟨(Submodule.mem_bot F).mp (hk_succ ▸ (Dialgebra.mul_mem_lowerCentralSeries_succ hz_mem y).1),
      (Submodule.mem_bot F).mp (hk_succ ▸ (Dialgebra.br_mem_lowerCentralSeries_succ hz_mem y).1)⟩
  have hle_ann : Submodule.span F {z} ≤ annihilator B :=
    (Submodule.span_singleton_le_iff_mem z _).mpr hz_ann
  have hI : IsIdeal B (annihilator B) := isIdeal_annihilator hB
  have hAb : IsAbelian B (annihilator B) := isAbelian_annihilator B
  have h1 : 1 ≤ Module.finrank F (annihilator B) := by
    rw [← finrank_span_singleton (K := F) hz_ne]
    exact Submodule.finrank_mono hle_ann
  exact h1.trans (finrank_le_beta F hI hAb)

/-- In a finite-dimensional nilpotent Poisson algebra over an arbitrary field, if
`alpha F B + 2 = Module.finrank F P`, then `beta F B + 2 = Module.finrank F P`. -/
theorem beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B)
    (hα : alpha F B + 2 = Module.finrank F P) :
    beta F B + 2 = Module.finrank F P := by
  classical
  obtain ⟨A, hA, hA_dim⟩ := exists_isAbelian_finrank_eq_alpha F B
  have hcodimA : Module.finrank F A + 2 = Module.finrank F P := by omega
  by_cases hI : IsIdeal B A
  · have h1 := finrank_le_beta F hI hA
    have h2 := beta_le_alpha F B
    omega
  · obtain ⟨hAB, -, hcodimB, hIdealB, hA_ideal_B⟩ :=
      normalizer_codim_one_and_isIdeal_of_isNilpotent hB hnil hA hcodimA hI
    let B_sub := normalizer B A
    obtain ⟨hB_assocAb, -, -, hZ_ideal, -, hZ_dim, hBB_Z, x, hx_notB, e₂, he₂A, -, -, he₂_notZ⟩ :=
      caseOne_structure_of_not_isIdeal hB hα hA hcodimA hcodimB hAB hA_ideal_B hIdealB.isLieIdeal
        hI
    let Z := subalgebraLieCenter B B_sub
    obtain ⟨m, hm_lcs⟩ := hnil
    have hQx_lcs : ∀ j : ℕ, (QMap B x ^ j) e₂ ∈ lowerCentralSeries B j := fun j ↦ by
      induction j with
      | zero => rw [lowerCentralSeries_zero]; exact Submodule.mem_top
      | succ j ihj =>
        rw [pow_succ', mul_apply_eq_comp, QMap_apply]
        exact (Dialgebra.br_mem_lowerCentralSeries_succ ihj x).2
    have hex : ∃ j : ℕ, (QMap B x ^ j) e₂ ∈ Z := ⟨m, by
      have h0 : (QMap B x ^ m) e₂ = 0 := (Submodule.mem_bot F).mp (hm_lcs ▸ hQx_lcs m)
      exact h0.symm ▸ Z.zero_mem⟩
    have hj_spec : (QMap B x ^ Nat.find hex) e₂ ∈ Z := Nat.find_spec hex
    have hj_ne : Nat.find hex ≠ 0 := fun hz ↦
      he₂_notZ (by rw [hz, pow_zero, one_apply_eq_self] at hj_spec; exact hj_spec)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
    let w := (QMap B x ^ k) e₂
    have hw_notZ : w ∉ Z := Nat.find_min hex (by omega)
    have hBxw_Z : B x w ∈ Z := by
      have hsucc : (QMap B x ^ (k + 1)) e₂ ∈ Z := by rwa [show k + 1 = Nat.find hex by omega]
      rwa [pow_succ', mul_apply_eq_comp, QMap_apply] at hsucc
    have hwB : w ∈ B_sub := by
      have hpowB : ∀ j : ℕ, (QMap B x ^ j) e₂ ∈ B_sub := fun j ↦ by
        induction j with
        | zero => simpa [one_apply_eq_self] using hAB he₂A
        | succ j ihj =>
          rw [pow_succ', mul_apply_eq_comp, QMap_apply]
          exact (hIdealB.isLieIdeal _ ihj x).2
      exact hpowB k
    obtain ⟨I, hI', hI'_ab, hI'_codim⟩ := exists_isIdeal_codim_two_of_subalgebraLieCenter_ext
      hB hα hcodimB hB_assocAb hZ_ideal hZ_dim hBB_Z hx_notB hwB hw_notZ
      (Submodule.mem_sup_left hBxw_Z)
    have h1 := finrank_le_beta F hI' hI'_ab
    have h2 := beta_le_alpha F B
    omega

/-- Subtracted-dimension form of `beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`: in any
finite-dimensional nilpotent Poisson algebra over an arbitrary field,
`alpha F B = Module.finrank F P - 2` implies `beta F B = Module.finrank F P - 2`. -/
theorem beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B)
    (hα : alpha F B = Module.finrank F P - 2) :
    beta F B = Module.finrank F P - 2 := by
  by_cases hge2 : 2 ≤ Module.finrank F P
  · have hβ := beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq hB hnil (by omega)
    omega
  · rcases Nat.eq_zero_or_pos (Module.finrank F P) with h0 | hpos
    · have hle := beta_le_finrank F B; omega
    · have hdim1 : Module.finrank F P = 1 := by omega
      have h1 : 1 ≤ alpha F B :=
        (pos_beta_of_isNilpotent_of_pos_finrank hB hnil hpos).trans (beta_le_alpha F B)
      omega

/-- In a finite-dimensional nilpotent Poisson algebra with `alphaA F P + 2 = Module.finrank F P`,
every codimension-two abelian subalgebra is a Poisson ideal. -/
theorem isIdeal_of_isNilpotent_of_alphaA_add_two_eq {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B)
    (hαA : alphaA F P + 2 = Module.finrank F P) {A : Submodule F P}
    (hA : IsAbelian B A) (hcodimA : Module.finrank F A + 2 = Module.finrank F P) :
    IsIdeal B A := by
  by_contra hnotI
  have hle₁ := finrank_le_alpha F hA
  have hle₂ := alpha_le_alphaA F B
  have hα : alpha F B + 2 = Module.finrank F P := by omega
  obtain ⟨hAB, -, hcodimB, hIdealB, hA_ideal_B⟩ :=
    normalizer_codim_one_and_isIdeal_of_isNilpotent hB hnil hA hcodimA hnotI
  obtain ⟨hB_assocAb, -⟩ :=
    caseOne_structure_of_not_isIdeal hB hα hA hcodimA hcodimB hAB hA_ideal_B hIdealB.isLieIdeal
      hnotI
  have hle_B := finrank_le_alphaA F hB_assocAb
  omega

/-- Subtracted-dimension form of `isIdeal_of_isNilpotent_of_alphaA_add_two_eq` when
`alphaA F P = Module.finrank F P - 2`. -/
theorem isIdeal_of_isNilpotent_of_alphaA_eq_sub_two {B : P →ₗ[F] P →ₗ[F] P}
    (hB : IsPoissonBracket B) (hnil : IsNilpotent B)
    (hαA : alphaA F P = Module.finrank F P - 2) {A : Submodule F P}
    (hA : IsAbelian B A) (hcodimA : Module.finrank F A + 2 = Module.finrank F P) :
    IsIdeal B A :=
  isIdeal_of_isNilpotent_of_alphaA_add_two_eq hB hnil (by omega) hA hcodimA

end NilpotentCodimTwo

end PoissonAlgebra

namespace LieAlgebra

private lemma map_lowerCentralSeries_bracketOnZeroMul (R : Type*) [CommRing R] {L : Type*}
    [LieRing L] [LieAlgebra R L] (k : ℕ) :
    (PoissonAlgebra.lowerCentralSeries (bracketOnZeroMul R (L := L)) k).map
        (PoissonAlgebra.ZeroMul.toLinearEquiv (R := R) (V := L)).toLinearMap =
      (LieModule.lowerCentralSeries R L L k).toSubmodule := by
  let e : PoissonAlgebra.ZeroMul L ≃ₗ[R] L := PoissonAlgebra.ZeroMul.toLinearEquiv
  have hB := isPoissonBracket_bracketOnZeroMul R (L := L)
  induction k with
  | zero =>
    rw [PoissonAlgebra.lowerCentralSeries_zero, LieModule.lowerCentralSeries_zero,
      LieSubmodule.top_toSubmodule, Submodule.eq_top_iff']
    intro y; exact ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩
  | succ k ih =>
    let S := PoissonAlgebra.lowerCentralSeries (bracketOnZeroMul R (L := L)) k
    have hmul_bot :
        Dialgebra.prodSubmodule (PoissonAlgebra.mulBil R (PoissonAlgebra.ZeroMul L)) S ⊤ = ⊥ :=
      eq_bot_iff.mpr <| Dialgebra.prodSubmodule_le_iff.mpr fun u _ v _ ↦ by
        rw [PoissonAlgebra.mulBil_apply, PoissonAlgebra.ZeroMul.mul_eq_zero]
        exact Submodule.zero_mem _
    rw [PoissonAlgebra.lowerCentralSeries_succ_eq hB, hmul_bot, bot_sup_eq,
      Dialgebra.prodSubmodule_def, Submodule.map_span, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1; ext z; constructor
    · rintro ⟨_, ⟨x, hx, y, _, rfl⟩, rfl⟩
      have hx' : e x ∈ (LieModule.lowerCentralSeries R L L k).toSubmodule :=
        ih ▸ Submodule.mem_map_of_mem hx
      refine ⟨-e y, trivial, e x, hx', ?_⟩
      change ⁅-e y, e x⁆ = ⁅e x, e y⁆
      rw [neg_lie, lie_skew]
    · rintro ⟨a, _, b, hb, rfl⟩
      have hb' : b ∈ (LieModule.lowerCentralSeries R L L k).toSubmodule := hb
      rw [← ih] at hb'
      rcases Submodule.mem_map.mp hb' with ⟨y, hy, rfl⟩
      refine ⟨bracketOnZeroMul R y (-e.symm a), ⟨y, hy, -e.symm a, Submodule.mem_top, rfl⟩, ?_⟩
      change ⁅e y, e (-e.symm a)⁆ = ⁅a, e y⁆
      rw [map_neg, e.apply_symm_apply, lie_neg, lie_skew]

/-- `PoissonAlgebra.IsNilpotent` on `(ZeroMul L, bracketOnZeroMul R)` is equivalent to
`LieRing.IsNilpotent L`. -/
theorem isNilpotent_zeroMul_iff (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] :
    PoissonAlgebra.IsNilpotent (bracketOnZeroMul R (L := L)) ↔ LieRing.IsNilpotent L := by
  let e : PoissonAlgebra.ZeroMul L ≃ₗ[R] L := PoissonAlgebra.ZeroMul.toLinearEquiv
  rw [show LieRing.IsNilpotent L ↔ _ from LieModule.isNilpotent_iff R L L]
  constructor
  · rintro ⟨m, hm⟩
    change PoissonAlgebra.lowerCentralSeries (bracketOnZeroMul R (L := L)) m = ⊥ at hm
    refine ⟨m, ?_⟩
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule,
      ← map_lowerCentralSeries_bracketOnZeroMul R m, hm, Submodule.map_bot]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmap :
        (PoissonAlgebra.lowerCentralSeries (bracketOnZeroMul R (L := L)) m).map e.toLinearMap =
          ⊥ := by
      rw [map_lowerCentralSeries_bracketOnZeroMul R m, hm, LieSubmodule.bot_toSubmodule]
    exact eq_bot_iff.mpr fun x hx ↦
      e.injective ((Submodule.mem_bot R).mp (hmap ▸ Submodule.mem_map_of_mem hx) |>.trans
        (map_zero e).symm)

/-- In any finite-dimensional nilpotent Lie algebra `L` over an arbitrary field `F`, if
`LieAlgebra.alpha F L + 2 = Module.finrank F L`, then
`LieAlgebra.beta F L + 2 = Module.finrank F L`. -/
theorem beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq (F : Type*) [Field F] {L : Type*}
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieRing.IsNilpotent L]
    (hα : alpha F L + 2 = Module.finrank F L) :
    beta F L + 2 = Module.finrank F L := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hnil := (isNilpotent_zeroMul_iff F (L := L)).mpr inferInstance
  have hβ := PoissonAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq hB hnil
    (by rw [alpha_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq]; exact hα)
  rwa [beta_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq] at hβ

/-- Subtracted-dimension form of `LieAlgebra.beta_add_two_eq_of_isNilpotent_of_alpha_add_two_eq`.
-/
theorem beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two (F : Type*) [Field F] {L : Type*}
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieRing.IsNilpotent L]
    (hα : alpha F L = Module.finrank F L - 2) :
    beta F L = Module.finrank F L - 2 := by
  have hB := isPoissonBracket_bracketOnZeroMul F (L := L)
  have hnil := (isNilpotent_zeroMul_iff F (L := L)).mpr inferInstance
  have hβ := PoissonAlgebra.beta_eq_sub_two_of_isNilpotent_of_alpha_eq_sub_two hB hnil
    (by rw [alpha_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq]; exact hα)
  rwa [beta_zeroMul_eq F (L := L), PoissonAlgebra.ZeroMul.finrank_eq] at hβ

end LieAlgebra

end Papers.arxiv_2405_05859
