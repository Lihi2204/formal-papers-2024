module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.RegularStar
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_06633.Correspondence
public import Papers.arxiv_2411_06633.MatrixExamples

/-!
# Regular $*$-Semigroups, $*$-Regular Semigroups, and Their Projection Algebras

Formalization of Sections 9.2 and 9.3 of `DRC.tex`: equivalence between Drazin's
$\mathcal{H}$-class characterization and the Nordahl--Pastijn Moore--Penrose equations,
`StarRegularSemigroup` with concrete instances from `RegularStarSemigroup` and square matrices
`Matrix n n R` over star-ordered fields, the categories `SRSCat` and `RSSCat`, Jones' functor
`srsToDRCFunctor : SRSCat ⥤ DRCCat`, non-fullness of `srsToDRCFunctor` on `Multiplicative (ZMod 3)`
versus full faithfulness of `rssToDRCFunctor`, symmetric projection algebras of $*$-regular
semigroups, Imaoka's axioms `(P1')`--`(P5')`, and matrix counterexamples to `(P4')`, `(P5')`,
and `q θ_p = p q p`.

## Main declarations

- **Moore--Penrose characterization & `StarRegularSemigroup`**: `mp_equations_iff_greenH`,
  `mp_inverse_unique`, `StarRegularSemigroup`, `StarRegularSemigroup.ext`,
  `StarRegularSemigroup.ofGreenH`, `mpInv_mpInv`, `mpInv_star`, `greenH_mpInv_star`,
  `greenR_mul_mpInv`, `greenL_mpInv_mul`.
- **Bridges & witnesses**: `instStarRegularSemigroupOfRegularStar`,
  `mpInv_eq_star_iff_regularStar`, `instStarRegularSemigroupMatrix`,
  `matrix_finOne_not_regularStar`, `StarMulHom.map_mpInv`.
- **Categories & Jones' functor**: `SRSCat`, `RSSCat`, `rssToSRSFunctor`,
  `rssToSRSFullyFaithful`, `starRegToDRC`, `existsUnique_isProjection_greenR`,
  `existsUnique_isProjection_greenL`, `srsToDRCFunctor`, `rssToDRCFunctor`,
  `srsToDRCFunctor_not_full`, `drcHom_map_mpInv`, `rssToDRCFunctorFullyFaithful`.
- **Projection algebras & Imaoka's axioms**: `starReg_r_star`, `starReg_d_star`,
  `mem_projSet_starReg_iff_star`, `mem_projSet_starReg_iff_mpInv`,
  `starReg_drcTheta_eq_drcDelta`, `mpInv_proj_mul`, `mpInv_mul_proj`,
  `starReg_drcTheta_val`, `starReg_drcDelta_val`, `regularStar_drcTheta_val`,
  `matrix_remPqp_drcTheta_ne_projOp`, `ImaokaProjAlg`, `ImaokaProjAlg.toProjectionAlgebra`,
  `regularStarImaokaProjAlg`, `starReg_imaoka_p1'`, `starReg_imaoka_p2'`, `starReg_imaoka_p3'`,
  `matrix_finThree_not_p4'`, `matrix_finThree_not_p5'`.

## Source correspondence

- `DRC.tex`, Sections 9.2--9.3 (lines 2874--3060):
  - Drazin vs Nordahl--Pastijn equivalence (`\eqref{eq:*reg}`, lines 2900--2911):
    `mp_equations_iff_greenH`, `mp_inverse_unique`, `StarRegularSemigroup`,
    `StarRegularSemigroup.ofGreenH`
  - Consequences `\eqref{eq:*reg2}` and regular $*$-characterization (lines 2912--2916):
    `mpInv_mpInv`, `mpInv_star`, `instStarRegularSemigroupOfRegularStar`,
    `mpInv_eq_star_iff_regularStar`, `instStarRegularSemigroupMatrix`,
    `matrix_finOne_not_regularStar`
  - Preservation by $*$-morphisms and `\label{thm:Jones}` (lines 2918--2935):
    `StarMulHom.map_mpInv`, `SRSCat`, `RSSCat`, `rssToSRSFunctor`, `starRegToDRC`,
    `existsUnique_isProjection_greenR`, `existsUnique_isProjection_greenL`,
    `srsToDRCFunctor`, `rssToDRCFunctor`
  - Non-fullness and fullness on `RSSCat` (lines 2937--2955):
    `srsToDRCFunctor_not_full`, `drcHom_map_mpInv`, `rssToDRCFunctorFullyFaithful`
  - Involutory DRC-semigroups `\eqref{eq:Ra*}` and symmetry (lines 2973--2989):
    `starReg_r_star`, `starReg_d_star`, `mem_projSet_starReg_iff_star`,
    `mem_projSet_starReg_iff_mpInv`, `starReg_drcTheta_eq_drcDelta`
  - `\label{lem:pa+}`, `\label{rem:pqp}` (lines 2995--3025):
    `mpInv_proj_mul`, `mpInv_mul_proj`, `starReg_drcTheta_val`, `starReg_drcDelta_val`,
    `regularStar_drcTheta_val`, `matrix_remPqp_drcTheta_ne_projOp`
  - Imaoka's axioms `\label{P1'}`--`\label{P5'}` (lines 3028--3050):
    `ImaokaProjAlg`, `ImaokaProjAlg.toProjectionAlgebra`, `regularStarImaokaProjAlg`,
    `starReg_imaoka_p1'`, `starReg_imaoka_p2'`, `starReg_imaoka_p3'`,
    `matrix_finThree_not_p4'`, `matrix_finThree_not_p5'`

## Formalization Notes

- In `DRC.tex` (lines 3038--3049), the `3 × 3` projection triple
  claimed to fail `(P4')` and `(P5')` actually satisfies both laws (`erratum_p4_holds`,
  `erratum_p5_holds` in `MatrixExamples.lean`); `matrix_finThree_not_p4'` and
  `matrix_finThree_not_p5'` witness the failure using `repairedT`, `erratumP`, and `erratumQ`.
- All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open Matrix
open ProjectionAlgebra (th de)

universe u v w

/-! ### 1. Drazin vs. Nordahl--Pastijn characterization and `StarRegularSemigroup` -/

section StarSemigroupChar

variable {S : Type u} [Semigroup S] [StarMul S]

private lemma greenR_of_star_left_idempotent {e : S} (he : e * e = e)
    (hR : Semigroup.GreenRLE e (star e)) : e = star e := by
  have hse : IsIdempotentElem (star e) := by
    rw [IsIdempotentElem, ← star_mul, he]
  have hmul : star e * e = e := hse.mul_eq_right_of_greenRLE hR
  calc e = star e * e := hmul.symm
    _ = star e * star (star e) := by rw [star_star]
    _ = star (star e * e) := (star_mul _ _).symm
    _ = star e := congrArg star hmul

private lemma greenL_of_star_right_idempotent {e : S} (he : e * e = e)
    (hL : Semigroup.GreenLLE e (star e)) : e = star e := by
  have hse : IsIdempotentElem (star e) := by
    rw [IsIdempotentElem, ← star_mul, he]
  have hmul : e * star e = e := hse.mul_eq_left_of_greenLLE hL
  calc e = e * star e := hmul.symm
    _ = star (star e) * star e := by rw [star_star]
    _ = star (e * star e) := (star_mul _ _).symm
    _ = star e := congrArg star hmul

private lemma greenR_star_of_greenL {a b : S} (h : Semigroup.GreenL a b) :
    Semigroup.GreenR (star a) (star b) := by
  have map_le : ∀ {x y : S}, Semigroup.GreenLLE x y →
      Semigroup.GreenRLE (star x) (star y) := by
    intro x y ⟨u, hu⟩
    refine WithOne.cases_on u (fun h1 ↦ ?_) (fun s hs ↦ ?_) hu
    · have hxy : y = x := WithOne.coe_inj.mp ((one_mul (y : WithOne S)).symm.trans h1)
      rw [hxy]
    · have hsy : s * y = x := WithOne.coe_inj.mp ((WithOne.coe_mul s y).trans hs)
      exact ⟨(star s : S), by rw [← WithOne.coe_mul, ← star_mul, hsy]⟩
  exact ⟨map_le h.1, map_le h.2⟩

private lemma greenL_star_of_greenR {a b : S} (h : Semigroup.GreenR a b) :
    Semigroup.GreenL (star a) (star b) := by
  have map_le : ∀ {x y : S}, Semigroup.GreenRLE x y →
      Semigroup.GreenLLE (star x) (star y) := by
    intro x y ⟨u, hu⟩
    refine WithOne.cases_on u (fun h1 ↦ ?_) (fun s hs ↦ ?_) hu
    · have hxy : y = x := WithOne.coe_inj.mp ((mul_one (y : WithOne S)).symm.trans h1)
      rw [hxy]
    · have hys : y * s = x := WithOne.coe_inj.mp ((WithOne.coe_mul y s).trans hs)
      exact ⟨(star s : S), by rw [← WithOne.coe_mul, ← star_mul, hys]⟩
  exact ⟨map_le h.1, map_le h.2⟩

/-- Equivalence of Drazin's $\mathcal{H}$-class definition and the four Nordahl--Pastijn
Moore--Penrose equations in any $*$-semigroup. -/
theorem mp_equations_iff_greenH {a x : S} :
    (a * x * a = a ∧ x * a * x = x ∧ Semigroup.GreenH x (star a)) ↔
      (a * x * a = a ∧ x * a * x = x ∧ star (a * x) = a * x ∧ star (x * a) = x * a) := by
  constructor
  · rintro ⟨h1, h2, hH⟩
    have hLxa : Semigroup.GreenL (x * a) a :=
      ⟨⟨(x : S), (WithOne.coe_mul x a).symm⟩,
        ⟨(a : S), by rw [← WithOne.coe_mul, ← mul_assoc, h1]⟩⟩
    have hRxa : Semigroup.GreenR (x * a) x :=
      ⟨⟨(a : S), (WithOne.coe_mul x a).symm⟩,
        ⟨(x : S), by rw [← WithOne.coe_mul, h2]⟩⟩
    have hRax : Semigroup.GreenR (a * x) a :=
      ⟨⟨(x : S), (WithOne.coe_mul a x).symm⟩,
        ⟨(a : S), by rw [← WithOne.coe_mul, h1]⟩⟩
    have hLax : Semigroup.GreenL (a * x) x :=
      ⟨⟨(a : S), (WithOne.coe_mul a x).symm⟩,
        ⟨(x : S), by rw [← WithOne.coe_mul, ← mul_assoc, h2]⟩⟩
    have hR_xa_star : Semigroup.GreenR (x * a) (star (x * a)) :=
      (hRxa.trans hH.2).trans (greenR_star_of_greenL hLxa).symm
    have hL_ax_star : Semigroup.GreenL (a * x) (star (a * x)) :=
      (hLax.trans hH.1).trans (greenL_star_of_greenR hRax).symm
    have he_xa : (x * a) * (x * a) = x * a := by
      rw [← mul_assoc (x * a) x a, h2]
    have he_ax : (a * x) * (a * x) = a * x := by
      rw [← mul_assoc (a * x) a x, h1]
    exact ⟨h1, h2, (greenL_of_star_right_idempotent he_ax hL_ax_star.1).symm,
      (greenR_of_star_left_idempotent he_xa hR_xa_star.1).symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ⟨⟨⟨(x * star x : S), ?_⟩, ⟨(star a * a : S), ?_⟩⟩,
        ⟨⟨(star x * x : S), ?_⟩, ⟨(a * star a : S), ?_⟩⟩⟩⟩
    · rw [← WithOne.coe_mul, mul_assoc x (star x) (star a), ← star_mul a x, h3,
        ← mul_assoc, h2]
    · rw [← WithOne.coe_mul, mul_assoc (star a) a x, ← h3, ← star_mul (a * x) a, h1]
    · rw [← WithOne.coe_mul, ← mul_assoc (star a) (star x) x, ← star_mul x a, h4, h2]
    · rw [← WithOne.coe_mul, ← mul_assoc x a (star a), ← h4, ← star_mul a (x * a),
        ← mul_assoc, h1]

/-- Uniqueness of the Moore--Penrose inverse in any $*$-semigroup. -/
theorem mp_inverse_unique {a x y : S}
    (hx1 : a * x * a = a) (hx2 : x * a * x = x)
    (hx3 : star (a * x) = a * x) (hx4 : star (x * a) = x * a)
    (hy1 : a * y * a = a) (hy2 : y * a * y = y)
    (hy3 : star (a * y) = a * y) (hy4 : star (y * a) = y * a) : x = y := by
  have hax_eq : ∀ u v : S,
      star (a * u) = a * u →
      a * v * a = a → star (a * v) = a * v →
      a * u = (a * u) * (a * v) := by
    intro u v hu3 hv1 hv3
    calc a * u = star (a * u) := hu3.symm
      _ = star u * star a := star_mul a u
      _ = star u * star (a * v * a) := by rw [hv1]
      _ = star u * (star a * star v * star a) := by simp only [star_mul, mul_assoc]
      _ = (star u * star a) * (star v * star a) := by simp only [mul_assoc]
      _ = star (a * u) * star (a * v) := by rw [← star_mul, ← star_mul]
      _ = (a * u) * (a * v) := by rw [hu3, hv3]
  have hxa_eq : ∀ u v : S,
      star (u * a) = u * a →
      a * v * a = a → star (v * a) = v * a →
      u * a = (v * a) * (u * a) := by
    intro u v hu4 hv1 hv4
    calc u * a = star (u * a) := hu4.symm
      _ = star a * star u := star_mul u a
      _ = star (a * v * a) * star u := by rw [hv1]
      _ = (star a * star v) * (star a * star u) := by simp only [star_mul, mul_assoc]
      _ = star (v * a) * star (u * a) := by rw [← star_mul, ← star_mul]
      _ = (v * a) * (u * a) := by rw [hv4, hu4]
  have hax_ay : a * x = a * y := by
    have h1 := hax_eq x y hx3 hy1 hy3
    have h2 := hax_eq y x hy3 hx1 hx3
    calc a * x = (a * x) * (a * y) := h1
      _ = star (a * x) * star (a * y) := by rw [hx3, hy3]
      _ = star ((a * y) * (a * x)) := (star_mul _ _).symm
      _ = star (a * y) := by rw [← h2]
      _ = a * y := hy3
  have hxa_ya : x * a = y * a := by
    have h1 := hxa_eq x y hx4 hy1 hy4
    have h2 := hxa_eq y x hy4 hx1 hx4
    calc x * a = (y * a) * (x * a) := h1
      _ = star (y * a) * star (x * a) := by rw [hy4, hx4]
      _ = star ((x * a) * (y * a)) := (star_mul _ _).symm
      _ = star (y * a) := by rw [← h2]
      _ = y * a := hy4
  calc x = x * a * x := hx2.symm
    _ = y * a * x := by rw [hxa_ya]
    _ = y * (a * x) := mul_assoc y a x
    _ = y * (a * y) := by rw [hax_ay]
    _ = y * a * y := (mul_assoc y a y).symm
    _ = y := hy2

/-- Uniqueness of the inverse $\mathcal{H}$-related to `star a` in any $*$-semigroup. -/
theorem mp_greenH_unique {a x y : S}
    (hx : a * x * a = a ∧ x * a * x = x ∧ Semigroup.GreenH x (star a))
    (hy : a * y * a = a ∧ y * a * y = y ∧ Semigroup.GreenH y (star a)) : x = y := by
  have hx' := mp_equations_iff_greenH.mp hx
  have hy' := mp_equations_iff_greenH.mp hy
  exact mp_inverse_unique hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2
    hy'.1 hy'.2.1 hy'.2.2.1 hy'.2.2.2

end StarSemigroupChar

/-- A *$*$-regular semigroup*: a $*$-semigroup equipped with the Moore--Penrose inverse operation
`mpInv` ($a \mapsto a^+$) satisfying the four Nordahl--Pastijn equations. -/
class StarRegularSemigroup (S : Type u) extends Semigroup S, StarMul S where
  /-- Moore--Penrose inverse operation $a \mapsto a^+$. -/
  mpInv : S → S
  /-- First Moore--Penrose law: $a a^+ a = a$. -/
  mul_mpInv_mul : ∀ a : S, a * mpInv a * a = a
  /-- Second Moore--Penrose law: $a^+ a a^+ = a^+$. -/
  mpInv_mul_mpInv : ∀ a : S, mpInv a * a * mpInv a = mpInv a
  /-- Third Moore--Penrose law: $(a a^+)^* = a a^+$. -/
  star_mul_mpInv : ∀ a : S, star (a * mpInv a) = a * mpInv a
  /-- Fourth Moore--Penrose law: $(a^+ a)^* = a^+ a$. -/
  star_mpInv_mul : ∀ a : S, star (mpInv a * a) = mpInv a * a

namespace StarRegularSemigroup

private lemma semigroup_ext {S : Type u} {sg₁ sg₂ : Semigroup S}
    (h : ∀ a b : S, sg₁.mul a b = sg₂.mul a b) : sg₁ = sg₂ := by
  cases sg₁; cases sg₂; rename_i m₁ _ m₂ _; cases m₁; cases m₂
  congr; funext a b; exact h a b

private lemma starMul_ext {S : Type u} [Mul S] {sm₁ sm₂ : StarMul S}
    (h : ∀ a : S, sm₁.star a = sm₂.star a) : sm₁ = sm₂ := by
  match sm₁, sm₂ with
  | { toInvolutiveStar := { toStar := ⟨st₁⟩, .. }, .. },
    { toInvolutiveStar := { toStar := ⟨st₂⟩, .. }, .. } =>
    have h' : st₁ = st₂ := funext h
    subst h'; rfl

/-- Extensionality for `StarRegularSemigroup` structures on the same carrier `S`: the
multiplication and `star` operations uniquely determine `mpInv`. -/
@[ext] theorem ext {S : Type u} {s₁ s₂ : StarRegularSemigroup S}
    (hmul : ∀ a b : S, s₁.mul a b = s₂.mul a b)
    (hstar : ∀ a : S, s₁.star a = s₂.star a) : s₁ = s₂ := by
  match s₁, s₂ with
  | { toSemigroup := sg₁, toStarMul := sm₁, mpInv := mp₁,
      mul_mpInv_mul := h11, mpInv_mul_mpInv := h12,
      star_mul_mpInv := h13, star_mpInv_mul := h14 },
    { toSemigroup := sg₂, toStarMul := sm₂, mpInv := mp₂,
      mul_mpInv_mul := h21, mpInv_mul_mpInv := h22,
      star_mul_mpInv := h23, star_mpInv_mul := h24 } =>
    have hsg : sg₁ = sg₂ := semigroup_ext hmul
    subst hsg
    have hsm : sm₁ = sm₂ := @starMul_ext S sg₁.toMul sm₁ sm₂ hstar
    subst hsm
    have hmp : mp₁ = mp₂ := funext fun a ↦
      @mp_inverse_unique S sg₁ sm₁ a (mp₁ a) (mp₂ a)
        (h11 a) (h12 a) (h13 a) (h14 a) (h21 a) (h22 a) (h23 a) (h24 a)
    subst hmp
    rfl

/-- Construct a `StarRegularSemigroup` from Drazin's $\mathcal{H}$-class existence condition. -/
@[instance_reducible]
noncomputable def ofGreenH {S : Type u} [Semigroup S] [StarMul S]
    (h : ∀ a : S, ∃ x : S, a * x * a = a ∧ x * a * x = x ∧ Semigroup.GreenH x (star a)) :
    StarRegularSemigroup S where
  mpInv a := Classical.choose (h a)
  mul_mpInv_mul a := (mp_equations_iff_greenH.mp (Classical.choose_spec (h a))).1
  mpInv_mul_mpInv a := (mp_equations_iff_greenH.mp (Classical.choose_spec (h a))).2.1
  star_mul_mpInv a := (mp_equations_iff_greenH.mp (Classical.choose_spec (h a))).2.2.1
  star_mpInv_mul a := (mp_equations_iff_greenH.mp (Classical.choose_spec (h a))).2.2.2

section CoreLaws

variable {S : Type u} [StarRegularSemigroup S]

/-- Uniqueness characterization of `mpInv a` via the four Moore--Penrose equations. -/
theorem mpInv_eq_of_equations {a x : S} (h1 : a * x * a = a) (h2 : x * a * x = x)
    (h3 : star (a * x) = a * x) (h4 : star (x * a) = x * a) : mpInv a = x :=
  mp_inverse_unique (mul_mpInv_mul a) (mpInv_mul_mpInv a) (star_mul_mpInv a) (star_mpInv_mul a)
    h1 h2 h3 h4

/-- Uniqueness characterization of `mpInv a` via Drazin's $\mathcal{H}$-class condition. -/
theorem mpInv_eq_of_greenH {a x : S} (h1 : a * x * a = a) (h2 : x * a * x = x)
    (hH : Semigroup.GreenH x (star a)) : mpInv a = x := by
  have h := mp_equations_iff_greenH.mp ⟨h1, h2, hH⟩
  exact mpInv_eq_of_equations h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Involution law for Moore--Penrose inverses: $(a^+)^+ = a$. -/
@[simp, grind =] theorem mpInv_mpInv (a : S) : mpInv (mpInv a) = a :=
  mpInv_eq_of_equations (mpInv_mul_mpInv a) (mul_mpInv_mul a)
    (star_mpInv_mul a) (star_mul_mpInv a)

/-- Commutation of `mpInv` and `star`: $(a^*)^+ = (a^+)^*$. -/
@[simp, grind =] theorem mpInv_star (a : S) : mpInv (star a) = star (mpInv a) :=
  mpInv_eq_of_equations
    (by rw [← star_mul, ← star_mul, ← mul_assoc a (mpInv a) a, mul_mpInv_mul a])
    (by rw [← star_mul, ← star_mul, ← mul_assoc (mpInv a) a (mpInv a), mpInv_mul_mpInv a])
    (by rw [← star_mul, star_star, star_mpInv_mul a])
    (by rw [← star_mul, star_star, star_mul_mpInv a])

/-- In any $*$-regular semigroup, $a^+ \mathrel{\mathcal{H}} a^*$. -/
theorem greenH_mpInv_star (a : S) : Semigroup.GreenH (mpInv a) (star a) :=
  (mp_equations_iff_greenH.mpr
    ⟨mul_mpInv_mul a, mpInv_mul_mpInv a, star_mul_mpInv a, star_mpInv_mul a⟩).2.2

/-- In any $*$-regular semigroup, $a \mathrel{\mathcal{R}} a a^+$. -/
theorem greenR_mul_mpInv (a : S) : Semigroup.GreenR a (a * mpInv a) :=
  ⟨⟨(a : S), by rw [← WithOne.coe_mul, mul_mpInv_mul a]⟩,
    ⟨(mpInv a : S), (WithOne.coe_mul a (mpInv a)).symm⟩⟩

/-- In any $*$-regular semigroup, $a \mathrel{\mathcal{L}} a^+ a$. -/
theorem greenL_mpInv_mul (a : S) : Semigroup.GreenL a (mpInv a * a) :=
  ⟨⟨(a : S), by rw [← WithOne.coe_mul, ← mul_assoc, mul_mpInv_mul a]⟩,
    ⟨(mpInv a : S), (WithOne.coe_mul (mpInv a) a).symm⟩⟩

/-- Every projection $p$ satisfies `mpInv p = p`. -/
theorem mpInv_eq_self_of_isProjection {p : S} (hp : RegularStarSemigroup.IsProjection p) :
    mpInv p = p :=
  mpInv_eq_of_equations (by rw [hp.1, hp.1]) (by rw [hp.1, hp.1])
    (by rw [hp.1, hp.2]) (by rw [hp.1, hp.2])

/-- For every $a \in S$, $a a^+$ is a projection. -/
theorem mul_mpInv_isProjection (a : S) : RegularStarSemigroup.IsProjection (a * mpInv a) :=
  ⟨by rw [mul_assoc a (mpInv a) (a * mpInv a), ← mul_assoc (mpInv a) a (mpInv a),
      mpInv_mul_mpInv], star_mul_mpInv a⟩

/-- For every $a \in S$, $a^+ a$ is a projection. -/
theorem mpInv_mul_isProjection (a : S) : RegularStarSemigroup.IsProjection (mpInv a * a) :=
  ⟨by rw [mul_assoc (mpInv a) a (mpInv a * a), ← mul_assoc a (mpInv a) a, mul_mpInv_mul],
    star_mpInv_mul a⟩

end CoreLaws

end StarRegularSemigroup

/-! ### 2. Canonical instances, matrix witness, and $*$-morphisms -/

section Bridges

/-- Every `RegularStarSemigroup` is canonically a `StarRegularSemigroup` with `mpInv := star`. -/
instance (priority := 100) instStarRegularSemigroupOfRegularStar (S : Type u)
    [RegularStarSemigroup S] : StarRegularSemigroup S where
  mpInv := star
  mul_mpInv_mul := RegularStarSemigroup.mul_star_mul_self
  mpInv_mul_mpInv := RegularStarSemigroup.star_mul_self_mul_star
  star_mul_mpInv a := by rw [star_mul, star_star]
  star_mpInv_mul a := by rw [star_mul, star_star]

/-- In a `RegularStarSemigroup`, `StarRegularSemigroup.mpInv` equals `star`. -/
@[simp, grind =] theorem mpInv_eq_star_of_regularStar {S : Type u} [RegularStarSemigroup S]
    (a : S) : StarRegularSemigroup.mpInv a = star a := rfl

/-- A `*`-regular semigroup is a regular `*`-semigroup iff `mpInv a = star a` for all `a`. -/
theorem mpInv_eq_star_iff_regularStar {S : Type u} [StarRegularSemigroup S] :
    (∀ a : S, StarRegularSemigroup.mpInv a = star a) ↔ ∀ a : S, a * star a * a = a := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · rw [← h a]; exact StarRegularSemigroup.mul_mpInv_mul a
  · exact (StarRegularSemigroup.mpInv_eq_of_equations (h a)
      (by simpa only [star_star] using h (star a))
      (by rw [star_mul, star_star]) (by rw [star_mul, star_star]))

/-- Construct a `RegularStarSemigroup` from a `StarRegularSemigroup` satisfying
`∀ a, a * star a * a = a`. -/
@[instance_reducible]
def toRegularStarSemigroup {S : Type u} [StarRegularSemigroup S]
    (h : ∀ a : S, a * star a * a = a) : RegularStarSemigroup S where
  mul_star_mul_self := h

/-- Square matrices `Matrix n n R` over a star-ordered field form a `StarRegularSemigroup`
with `mpInv := Matrix.pinv`. -/
noncomputable instance instStarRegularSemigroupMatrix {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n] :
    StarRegularSemigroup (Matrix n n R) where
  mpInv := Matrix.pinv
  mul_mpInv_mul := Matrix.mul_pinv_mul_self
  mpInv_mul_mpInv := Matrix.pinv_mul_self_mul_pinv
  star_mul_mpInv a := (Matrix.isHermitian_mul_pinv a).eq
  star_mpInv_mul a := (Matrix.isHermitian_pinv_mul a).eq

/-- In `Matrix n n R`, `StarRegularSemigroup.mpInv` equals `Matrix.pinv`. -/
@[simp, grind =] theorem matrix_mpInv_eq_pinv {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]
    (a : Matrix n n R) : StarRegularSemigroup.mpInv a = a.pinv := rfl

/-- Even for `1 × 1` real matrices, `Matrix (Fin 1) (Fin 1) ℝ` is a `*`-regular semigroup that
is not a regular `*`-semigroup (`a = [[2]]` satisfies `a * star a * a ≠ a` and `a.pinv ≠ star a`).
-/
theorem matrix_finOne_not_regularStar :
    ∃ a : Matrix (Fin 1) (Fin 1) ℝ,
      a * star a * a ≠ a ∧ StarRegularSemigroup.mpInv a ≠ star a := by
  let a : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
  have hneq : a * star a * a ≠ a := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [a, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, star_trivial] at h00
    norm_num at h00
  exact ⟨a, hneq, fun hmp ↦ hneq (by rw [← hmp, StarRegularSemigroup.mul_mpInv_mul])⟩

/-- Every $*$-semigroup homomorphism between $*$-regular semigroups preserves `mpInv`. -/
theorem StarMulHom.map_mpInv {S : Type u} {T : Type v}
    [StarRegularSemigroup S] [StarRegularSemigroup T]
    (f : StarMulHom S T) (a : S) :
    f (StarRegularSemigroup.mpInv a) = StarRegularSemigroup.mpInv (f a) := by
  refine (StarRegularSemigroup.mpInv_eq_of_equations ?_ ?_ ?_ ?_).symm
  · rw [← map_mul, ← map_mul, StarRegularSemigroup.mul_mpInv_mul]
  · rw [← map_mul, ← map_mul, StarRegularSemigroup.mpInv_mul_mpInv]
  · rw [← map_mul, ← map_star, StarRegularSemigroup.star_mul_mpInv]
  · rw [← map_mul, ← map_star, StarRegularSemigroup.star_mpInv_mul]

end Bridges

/-! ### 3. Categories `SRSCat` and `RSSCat` and Jones' functor `srsToDRCFunctor` -/

/-- The large concrete category `SRSCat` of $*$-regular semigroups and $*$-morphisms. -/
structure SRSCat : Type (u + 1) where
  /-- Underlying $*$-regular semigroup carrier type. -/
  carrier : Type u
  /-- $*$-regular semigroup structure on `carrier`. -/
  [str : StarRegularSemigroup carrier]

attribute [instance] SRSCat.str

namespace SRSCat

/-- Coercion from `SRSCat` to `Type u`. -/
instance instCoeSort : CoeSort SRSCat.{u} (Type u) := ⟨SRSCat.carrier⟩

attribute [coe] SRSCat.carrier

/-- Bundle a `StarRegularSemigroup` carrier as an object of `SRSCat`. -/
abbrev of (S : Type u) [StarRegularSemigroup S] : SRSCat.{u} := ⟨S⟩

@[simp] lemma coe_of (S : Type u) [StarRegularSemigroup S] : (of S : Type u) = S := rfl

/-- Morphisms in `SRSCat.{u}` wrapping `StarMulHom`. -/
@[ext] structure Hom (S T : SRSCat.{u}) : Type u where
  /-- Underlying $*$-morphism. -/
  hom' : StarMulHom S T

/-- `Category` instance on `SRSCat`. -/
instance instCategory : Category SRSCat.{u} where
  Hom S T := Hom S T
  id S := ⟨StarMulHom.id S⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `SRSCat`. -/
instance instConcreteCategory : ConcreteCategory SRSCat.{u} (StarMulHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `StarMulHom` from a morphism in `SRSCat`. -/
abbrev Hom.hom {S T : SRSCat.{u}} (f : Hom S T) : StarMulHom S T :=
  ConcreteCategory.hom (C := SRSCat.{u}) f

/-- Bundle a `StarMulHom` as a morphism in `SRSCat`. -/
abbrev ofHom {S T : Type u} [StarRegularSemigroup S] [StarRegularSemigroup T]
    (f : StarMulHom S T) : of S ⟶ of T :=
  ConcreteCategory.ofHom (C := SRSCat.{u}) f

@[ext] lemma ext {S T : SRSCat.{u}} {f g : S ⟶ T} (w : ∀ a : S, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {S T : SRSCat.{u}} {f g : S ⟶ T} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp, grind =] lemma hom_id {S : SRSCat.{u}} : (𝟙 S : S ⟶ S).hom = StarMulHom.id S := rfl

@[simp, grind =] lemma hom_comp {S T U : SRSCat.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =] lemma hom_ofHom {S T : Type u} [StarRegularSemigroup S]
    [StarRegularSemigroup T] (f : StarMulHom S T) : (ofHom f).hom = f := rfl

@[simp, grind =] lemma ofHom_hom {S T : SRSCat.{u}} (f : S ⟶ T) : ofHom f.hom = f := rfl

end SRSCat

/-- The large concrete category `RSSCat` of regular $*$-semigroups and $*$-morphisms. -/
structure RSSCat : Type (u + 1) where
  /-- Underlying regular $*$-semigroup carrier type. -/
  carrier : Type u
  /-- Regular $*$-semigroup structure on `carrier`. -/
  [str : RegularStarSemigroup carrier]

attribute [instance] RSSCat.str

namespace RSSCat

/-- Coercion from `RSSCat` to `Type u`. -/
instance instCoeSort : CoeSort RSSCat.{u} (Type u) := ⟨RSSCat.carrier⟩

attribute [coe] RSSCat.carrier

/-- Bundle a `RegularStarSemigroup` carrier as an object of `RSSCat`. -/
abbrev of (S : Type u) [RegularStarSemigroup S] : RSSCat.{u} := ⟨S⟩

@[simp] lemma coe_of (S : Type u) [RegularStarSemigroup S] : (of S : Type u) = S := rfl

/-- Morphisms in `RSSCat.{u}` wrapping `StarMulHom`. -/
@[ext] structure Hom (S T : RSSCat.{u}) : Type u where
  /-- Underlying $*$-morphism. -/
  hom' : StarMulHom S T

/-- `Category` instance on `RSSCat`. -/
instance instCategory : Category RSSCat.{u} where
  Hom S T := Hom S T
  id S := ⟨StarMulHom.id S⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- `ConcreteCategory` instance on `RSSCat`. -/
instance instConcreteCategory : ConcreteCategory RSSCat.{u} (StarMulHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `StarMulHom` from a morphism in `RSSCat`. -/
abbrev Hom.hom {S T : RSSCat.{u}} (f : Hom S T) : StarMulHom S T :=
  ConcreteCategory.hom (C := RSSCat.{u}) f

/-- Bundle a `StarMulHom` as a morphism in `RSSCat`. -/
abbrev ofHom {S T : Type u} [RegularStarSemigroup S] [RegularStarSemigroup T]
    (f : StarMulHom S T) : of S ⟶ of T :=
  ConcreteCategory.ofHom (C := RSSCat.{u}) f

@[ext] lemma ext {S T : RSSCat.{u}} {f g : S ⟶ T} (w : ∀ a : S, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {S T : RSSCat.{u}} {f g : S ⟶ T} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp, grind =] lemma hom_id {S : RSSCat.{u}} : (𝟙 S : S ⟶ S).hom = StarMulHom.id S := rfl

@[simp, grind =] lemma hom_comp {S T U : RSSCat.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =] lemma hom_ofHom {S T : Type u} [RegularStarSemigroup S]
    [RegularStarSemigroup T] (f : StarMulHom S T) : (ofHom f).hom = f := rfl

@[simp, grind =] lemma ofHom_hom {S T : RSSCat.{u}} (f : S ⟶ T) : ofHom f.hom = f := rfl

end RSSCat

/-- Full and faithful inclusion functor `RSSCat.{u} ⥤ SRSCat.{u}`. -/
def rssToSRSFunctor : RSSCat.{u} ⥤ SRSCat.{u} where
  obj S := @SRSCat.of S.carrier (instStarRegularSemigroupOfRegularStar S.carrier)
  map {S T} f := @SRSCat.ofHom S.carrier T.carrier
    (instStarRegularSemigroupOfRegularStar S.carrier)
    (instStarRegularSemigroupOfRegularStar T.carrier) f.hom
  map_id _ := SRSCat.ext fun _ ↦ rfl
  map_comp _ _ := SRSCat.ext fun _ ↦ rfl

/-- `rssToSRSFunctor` is fully faithful. -/
def rssToSRSFullyFaithful : rssToSRSFunctor.{u}.FullyFaithful where
  preimage f := RSSCat.ofHom f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `rssToSRSFunctor` is full. -/
instance instFullRssToSRSFunctor : rssToSRSFunctor.{u}.Full := rssToSRSFullyFaithful.full

/-- `rssToSRSFunctor` is faithful. -/
instance instFaithfulRssToSRSFunctor : rssToSRSFunctor.{u}.Faithful :=
  rssToSRSFullyFaithful.faithful

section JonesTheorem

/-- Two $\mathcal{R}$-related projections in a $*$-semigroup are equal. -/
theorem greenR_proj_eq {S : Type u} [Semigroup S] [StarMul S] {p q : S}
    (hp : RegularStarSemigroup.IsProjection p) (hq : RegularStarSemigroup.IsProjection q)
    (hR : Semigroup.GreenR p q) : p = q := by
  have hqp : q * p = p := hq.isIdempotentElem.mul_eq_right_of_greenRLE hR.1
  have hpq : p * q = q := hp.isIdempotentElem.mul_eq_right_of_greenRLE hR.2
  have hqp' : q * p = q := by
    calc q * p = star q * star p := by rw [hp.2, hq.2]
      _ = star (p * q) := (star_mul p q).symm
      _ = star q := congrArg star hpq
      _ = q := hq.2
  exact hqp.symm.trans hqp'

/-- Two $\mathcal{L}$-related projections in a $*$-semigroup are equal. -/
theorem greenL_proj_eq {S : Type u} [Semigroup S] [StarMul S] {p q : S}
    (hp : RegularStarSemigroup.IsProjection p) (hq : RegularStarSemigroup.IsProjection q)
    (hL : Semigroup.GreenL p q) : p = q := by
  have hpq : p * q = p := hq.isIdempotentElem.mul_eq_left_of_greenLLE hL.1
  have hqp : q * p = q := hp.isIdempotentElem.mul_eq_left_of_greenLLE hL.2
  have hqp' : q * p = p := by
    calc q * p = star q * star p := by rw [hp.2, hq.2]
      _ = star (p * q) := (star_mul p q).symm
      _ = star p := congrArg star hpq
      _ = p := hp.2
  exact hqp'.symm.trans hqp

/-- Jones' DRC-semigroup $\mathbb{I}(S)$ associated to any $*$-regular semigroup `S`, with
$D(a) = a a^+$ and $R(a) = a^+ a$. Marked `@[instance_reducible]` rather than a global `instance`
to avoid typeclass diamonds with arbitrary `DRCSemigroup` instances. -/
@[instance_reducible]
def starRegToDRC (S : Type u) [StarRegularSemigroup S] : DRCSemigroup S where
  d a := a * StarRegularSemigroup.mpInv a
  r a := StarRegularSemigroup.mpInv a * a
  d_mul a := StarRegularSemigroup.mul_mpInv_mul a
  mul_r a := by rw [← mul_assoc, StarRegularSemigroup.mul_mpInv_mul a]
  d_mul_eq a b := by
    have hb : Semigroup.GreenR b (b * StarRegularSemigroup.mpInv b) :=
      StarRegularSemigroup.greenR_mul_mpInv b
    have hR1 : Semigroup.GreenR (a * b) (a * b * StarRegularSemigroup.mpInv (a * b)) :=
      StarRegularSemigroup.greenR_mul_mpInv (a * b)
    have hR2 : Semigroup.GreenR (a * (b * StarRegularSemigroup.mpInv b))
        ((a * (b * StarRegularSemigroup.mpInv b)) *
          StarRegularSemigroup.mpInv (a * (b * StarRegularSemigroup.mpInv b))) :=
      StarRegularSemigroup.greenR_mul_mpInv (a * (b * StarRegularSemigroup.mpInv b))
    exact greenR_proj_eq (StarRegularSemigroup.mul_mpInv_isProjection (a * b))
      (StarRegularSemigroup.mul_mpInv_isProjection (a * (b * StarRegularSemigroup.mpInv b)))
      ((hR1.symm.trans (hb.mul_left a)).trans hR2)
  r_mul_eq a b := by
    have ha : Semigroup.GreenL a (StarRegularSemigroup.mpInv a * a) :=
      StarRegularSemigroup.greenL_mpInv_mul a
    have hL1 : Semigroup.GreenL (a * b) (StarRegularSemigroup.mpInv (a * b) * (a * b)) :=
      StarRegularSemigroup.greenL_mpInv_mul (a * b)
    have hL2 : Semigroup.GreenL ((StarRegularSemigroup.mpInv a * a) * b)
        (StarRegularSemigroup.mpInv ((StarRegularSemigroup.mpInv a * a) * b) *
          ((StarRegularSemigroup.mpInv a * a) * b)) :=
      StarRegularSemigroup.greenL_mpInv_mul ((StarRegularSemigroup.mpInv a * a) * b)
    exact greenL_proj_eq (StarRegularSemigroup.mpInv_mul_isProjection (a * b))
      (StarRegularSemigroup.mpInv_mul_isProjection ((StarRegularSemigroup.mpInv a * a) * b))
      ((hL1.symm.trans (ha.mul_right b)).trans hL2)
  d_mul_sandwich a b := by
    have hda : IsIdempotentElem (a * StarRegularSemigroup.mpInv a) :=
      (StarRegularSemigroup.mul_mpInv_isProjection a).isIdempotentElem
    have hR : Semigroup.GreenRLE ((a * b) * StarRegularSemigroup.mpInv (a * b))
        (a * StarRegularSemigroup.mpInv a) :=
      ((StarRegularSemigroup.greenR_mul_mpInv (a * b)).2).trans
        ((Semigroup.greenRLE_mul_right a b).trans (StarRegularSemigroup.greenR_mul_mpInv a).1)
    have hleft : (a * StarRegularSemigroup.mpInv a) *
        ((a * b) * StarRegularSemigroup.mpInv (a * b)) =
        (a * b) * StarRegularSemigroup.mpInv (a * b) := hda.mul_eq_right_of_greenRLE hR
    have hright : ((a * b) * StarRegularSemigroup.mpInv (a * b)) *
        (a * StarRegularSemigroup.mpInv a) =
        (a * b) * StarRegularSemigroup.mpInv (a * b) := by
      calc ((a * b) * StarRegularSemigroup.mpInv (a * b)) * (a * StarRegularSemigroup.mpInv a)
          = star ((a * b) * StarRegularSemigroup.mpInv (a * b)) *
              star (a * StarRegularSemigroup.mpInv a) := by
            rw [StarRegularSemigroup.star_mul_mpInv, StarRegularSemigroup.star_mul_mpInv]
        _ = star ((a * StarRegularSemigroup.mpInv a) *
              ((a * b) * StarRegularSemigroup.mpInv (a * b))) := (star_mul _ _).symm
        _ = star ((a * b) * StarRegularSemigroup.mpInv (a * b)) := congrArg star hleft
        _ = (a * b) * StarRegularSemigroup.mpInv (a * b) :=
            StarRegularSemigroup.star_mul_mpInv (a * b)
    rw [hleft, hright]
  r_mul_sandwich a b := by
    have hrb : IsIdempotentElem (StarRegularSemigroup.mpInv b * b) :=
      (StarRegularSemigroup.mpInv_mul_isProjection b).isIdempotentElem
    have hL : Semigroup.GreenLLE (StarRegularSemigroup.mpInv (a * b) * (a * b))
        (StarRegularSemigroup.mpInv b * b) :=
      ((StarRegularSemigroup.greenL_mpInv_mul (a * b)).2).trans
        ((Semigroup.greenLLE_mul_left a b).trans (StarRegularSemigroup.greenL_mpInv_mul b).1)
    have hright : (StarRegularSemigroup.mpInv (a * b) * (a * b)) *
        (StarRegularSemigroup.mpInv b * b) =
        StarRegularSemigroup.mpInv (a * b) * (a * b) := hrb.mul_eq_left_of_greenLLE hL
    have hleft : (StarRegularSemigroup.mpInv b * b) *
        (StarRegularSemigroup.mpInv (a * b) * (a * b)) =
        StarRegularSemigroup.mpInv (a * b) * (a * b) := by
      calc (StarRegularSemigroup.mpInv b * b) * (StarRegularSemigroup.mpInv (a * b) * (a * b))
          = star (StarRegularSemigroup.mpInv b * b) *
              star (StarRegularSemigroup.mpInv (a * b) * (a * b)) := by
            rw [StarRegularSemigroup.star_mpInv_mul, StarRegularSemigroup.star_mpInv_mul]
        _ = star ((StarRegularSemigroup.mpInv (a * b) * (a * b)) *
              (StarRegularSemigroup.mpInv b * b)) := (star_mul _ _).symm
        _ = star (StarRegularSemigroup.mpInv (a * b) * (a * b)) := congrArg star hright
        _ = StarRegularSemigroup.mpInv (a * b) * (a * b) :=
            StarRegularSemigroup.star_mpInv_mul (a * b)
    rw [mul_assoc (StarRegularSemigroup.mpInv b * b), hright, hleft]
  r_d a := by
    have hp := StarRegularSemigroup.mpInv_eq_self_of_isProjection
      (StarRegularSemigroup.mul_mpInv_isProjection a)
    change StarRegularSemigroup.mpInv (a * StarRegularSemigroup.mpInv a) *
      (a * StarRegularSemigroup.mpInv a) = a * StarRegularSemigroup.mpInv a
    rw [hp]
    exact (StarRegularSemigroup.mul_mpInv_isProjection a).1
  d_r a := by
    have hp := StarRegularSemigroup.mpInv_eq_self_of_isProjection
      (StarRegularSemigroup.mpInv_mul_isProjection a)
    change (StarRegularSemigroup.mpInv a * a) *
      StarRegularSemigroup.mpInv (StarRegularSemigroup.mpInv a * a) =
      StarRegularSemigroup.mpInv a * a
    rw [hp]
    exact (StarRegularSemigroup.mpInv_mul_isProjection a).1

@[simp, grind =] lemma starRegToDRC_d {S : Type u} [StarRegularSemigroup S] (a : S) :
    @DRCSemigroup.d S (starRegToDRC S) a = a * StarRegularSemigroup.mpInv a := rfl

@[simp, grind =] lemma starRegToDRC_r {S : Type u} [StarRegularSemigroup S] (a : S) :
    @DRCSemigroup.r S (starRegToDRC S) a = StarRegularSemigroup.mpInv a * a := rfl

/-- In a $*$-regular semigroup `S`, $a a^+$ is the unique projection $\mathcal{R}$-related to `a`.
-/
theorem existsUnique_isProjection_greenR {S : Type u} [StarRegularSemigroup S] (a : S) :
    ∃! p : S, RegularStarSemigroup.IsProjection p ∧ Semigroup.GreenR p a :=
  ⟨a * StarRegularSemigroup.mpInv a,
    ⟨StarRegularSemigroup.mul_mpInv_isProjection a,
      (StarRegularSemigroup.greenR_mul_mpInv a).symm⟩,
    fun _ ⟨hp, hR⟩ ↦ greenR_proj_eq hp (StarRegularSemigroup.mul_mpInv_isProjection a)
      (hR.trans (StarRegularSemigroup.greenR_mul_mpInv a))⟩

/-- In a $*$-regular semigroup `S`, $a^+ a$ is the unique projection $\mathcal{L}$-related to `a`.
-/
theorem existsUnique_isProjection_greenL {S : Type u} [StarRegularSemigroup S] (a : S) :
    ∃! q : S, RegularStarSemigroup.IsProjection q ∧ Semigroup.GreenL q a :=
  ⟨StarRegularSemigroup.mpInv a * a,
    ⟨StarRegularSemigroup.mpInv_mul_isProjection a,
      (StarRegularSemigroup.greenL_mpInv_mul a).symm⟩,
    fun _ ⟨hq, hL⟩ ↦ greenL_proj_eq hq (StarRegularSemigroup.mpInv_mul_isProjection a)
      (hL.trans (StarRegularSemigroup.greenL_mpInv_mul a))⟩

/-- In `Matrix n n R`, `starRegToDRC` agrees with `matD` from `MatrixExamples.lean`. -/
theorem starRegToDRC_matrix_d_eq_matD {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]
    (a : Matrix n n R) :
    @DRCSemigroup.d (Matrix n n R) (starRegToDRC (Matrix n n R)) a = matD a := by
  rw [starRegToDRC_d, matD_def, matrix_mpInv_eq_pinv]

/-- In `Matrix n n R`, `starRegToDRC` agrees with `matR` from `MatrixExamples.lean`. -/
theorem starRegToDRC_matrix_r_eq_matR {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]
    (a : Matrix n n R) :
    @DRCSemigroup.r (Matrix n n R) (starRegToDRC (Matrix n n R)) a = matR a := by
  rw [starRegToDRC_r, matR_def, matrix_mpInv_eq_pinv]

/-- DRC-morphism $\mathbb{I}(\phi)$ induced by a $*$-morphism between $*$-regular semigroups. -/
def srsToDRCHom {S : Type u} {T : Type v} [StarRegularSemigroup S] [StarRegularSemigroup T]
    (f : StarMulHom S T) : @DRCHom S T (starRegToDRC S) (starRegToDRC T) :=
  let _ := starRegToDRC S
  let _ := starRegToDRC T
  { toFun := f
    map_mul := map_mul f
    map_d a := by simp only [starRegToDRC_d, map_mul, StarMulHom.map_mpInv]
    map_r a := by simp only [starRegToDRC_r, map_mul, StarMulHom.map_mpInv] }

@[simp, grind =] lemma srsToDRCHom_apply {S : Type u} {T : Type v}
    [StarRegularSemigroup S] [StarRegularSemigroup T] (f : StarMulHom S T) (a : S) :
    srsToDRCHom f a = f a := rfl

/-- Jones' functor $\mathbb{I} : \mathbf{SRS} \to \mathbf{DRC}$ sending a $*$-regular semigroup
`S` to `starRegToDRC S`. -/
def srsToDRCFunctor : SRSCat.{u} ⥤ DRCCat.{u} where
  obj S := @DRCCat.of S.carrier (starRegToDRC S.carrier)
  map {S T} f := @DRCCat.ofHom S.carrier T.carrier (starRegToDRC S.carrier)
    (starRegToDRC T.carrier) (srsToDRCHom f.hom)
  map_id _ := DRCCat.ext fun _ ↦ rfl
  map_comp _ _ := DRCCat.ext fun _ ↦ rfl

/-- Composite functor $\mathbf{RSS} \to \mathbf{DRC}$ obtained by restricting `srsToDRCFunctor`
to `RSSCat`. -/
def rssToDRCFunctor : RSSCat.{u} ⥤ DRCCat.{u} :=
  rssToSRSFunctor ⋙ srsToDRCFunctor

/-- Any abelian group `G` forms a `StarRegularSemigroup` with inversion as `star` and `mpInv`. -/
@[instance_reducible]
def commGroupStarInv (G : Type u) [CommGroup G] : StarRegularSemigroup G where
  toSemigroup := inferInstance
  toStarMul :=
    { star := Inv.inv
      star_involutive := inv_inv
      star_mul := mul_inv_rev }
  mpInv := Inv.inv
  mul_mpInv_mul a := by simp only [mul_inv_cancel, one_mul]
  mpInv_mul_mpInv a := by simp only [inv_mul_cancel, one_mul]
  star_mul_mpInv a := by simp only [mul_inv_cancel, inv_one]
  star_mpInv_mul a := by simp only [inv_mul_cancel, inv_one]

/-- Any abelian group `G` also forms a `StarRegularSemigroup` with `star := id` and
`mpInv := Inv.inv`. -/
@[instance_reducible]
def commGroupStarId (G : Type u) [CommGroup G] : StarRegularSemigroup G where
  toSemigroup := inferInstance
  toStarMul :=
    { star := id
      star_involutive _ := rfl
      star_mul x y := mul_comm x y }
  mpInv := Inv.inv
  mul_mpInv_mul a := by simp only [mul_inv_cancel, one_mul]
  mpInv_mul_mpInv a := by simp only [inv_mul_cancel, one_mul]
  star_mul_mpInv _ := rfl
  star_mpInv_mul _ := rfl

/-- `commGroupStarInv G` and `commGroupStarId G` induce the exact same DRC-semigroup. -/
theorem commGroupStar_drc_eq (G : Type u) [CommGroup G] :
    @starRegToDRC G (commGroupStarInv G) = @starRegToDRC G (commGroupStarId G) :=
  DRCSemigroup.ext (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- On any abelian group `G` with an element `a⁻¹ ≠ a`, `srsToDRCFunctor` fails fullness between
`commGroupStarInv G` and `commGroupStarId G`. -/
theorem commGroup_srsToDRCFunctor_not_full (G : Type u) [CommGroup G]
    (h : ∃ a : G, a⁻¹ ≠ a) :
    let S₁ := @SRSCat.of G (commGroupStarInv G)
    let S₂ := @SRSCat.of G (commGroupStarId G)
    ∃ f : srsToDRCFunctor.obj S₁ ⟶ srsToDRCFunctor.obj S₂,
      ¬ ∃ g : S₁ ⟶ S₂, srsToDRCFunctor.map g = f := by
  intro S₁ S₂
  let hDRC := commGroupStar_drc_eq G
  let fHom : @DRCHom G G (@starRegToDRC G (commGroupStarInv G))
      (@starRegToDRC G (commGroupStarId G)) :=
    @DRCHom.mk G G (@starRegToDRC G (commGroupStarInv G)) (@starRegToDRC G (commGroupStarId G))
      id (fun _ _ ↦ rfl) (fun _ ↦ by rw [← hDRC]; rfl) (fun _ ↦ by rw [← hDRC]; rfl)
  refine ⟨@DRCCat.ofHom G G (@starRegToDRC G (commGroupStarInv G))
    (@starRegToDRC G (commGroupStarId G)) fHom, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨a, ha⟩ := h
  have hid : ∀ x : G, g.hom x = x := fun x ↦
    congrArg (fun (k : srsToDRCFunctor.obj S₁ ⟶ srsToDRCFunctor.obj S₂) ↦ k.hom x) hg
  have hstar : g.hom ((commGroupStarInv G).star a) = (commGroupStarId G).star (g.hom a) :=
    g.hom.2 a
  change g.hom a⁻¹ = g.hom a at hstar
  rw [hid, hid] at hstar
  exact ha hstar

private instance instCommGroupULiftMultZMod3 :
    CommGroup (ULift.{u} (Multiplicative (ZMod 3))) where
  mul x y := ⟨x.down * y.down⟩
  mul_assoc x y z := congrArg ULift.up (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul x := congrArg ULift.up (one_mul _)
  mul_one x := congrArg ULift.up (mul_one _)
  inv x := ⟨x.down⁻¹⟩
  div x y := ⟨x.down * y.down⁻¹⟩
  div_eq_mul_inv _ _ := rfl
  inv_mul_cancel x := congrArg ULift.up (inv_mul_cancel _)
  mul_comm x y := congrArg ULift.up (mul_comm _ _)

/-- `srsToDRCFunctor` is not full (witnessed by `Multiplicative (ZMod 3)`). -/
theorem srsToDRCFunctor_not_full : ¬ srsToDRCFunctor.{u}.Full := by
  intro hFull
  have hne : ∃ a : ULift.{u} (Multiplicative (ZMod 3)), a⁻¹ ≠ a := by
    refine ⟨⟨Multiplicative.ofAdd (1 : ZMod 3)⟩, fun h ↦ ?_⟩
    have h1 := congrArg (fun x : ULift.{u} (Multiplicative (ZMod 3)) ↦
      Multiplicative.toAdd x.down) h
    have h1' : -(1 : ZMod 3) = (1 : ZMod 3) := h1
    revert h1'; decide
  obtain ⟨f, hf⟩ := commGroup_srsToDRCFunctor_not_full (ULift.{u} (Multiplicative (ZMod 3))) hne
  exact hf (hFull.map_surjective f)

/-- Any `DRCHom` between `starRegToDRC S` and `starRegToDRC T` preserves `mpInv`. -/
theorem drcHom_map_mpInv {S : Type u} {T : Type v}
    [StarRegularSemigroup S] [StarRegularSemigroup T]
    (f : @DRCHom S T (starRegToDRC S) (starRegToDRC T)) (a : S) :
    f (StarRegularSemigroup.mpInv a) = StarRegularSemigroup.mpInv (f a) := by
  let _ := starRegToDRC S
  let _ := starRegToDRC T
  have hd : f a * f (StarRegularSemigroup.mpInv a) =
      f a * StarRegularSemigroup.mpInv (f a) := by
    calc f a * f (StarRegularSemigroup.mpInv a)
        = f (a * StarRegularSemigroup.mpInv a) := (f.map_mul' a _).symm
      _ = f (@DRCSemigroup.d S (starRegToDRC S) a) := rfl
      _ = @DRCSemigroup.d T (starRegToDRC T) (f a) := f.map_d' a
      _ = f a * StarRegularSemigroup.mpInv (f a) := rfl
  have hr : f (StarRegularSemigroup.mpInv a) * f a =
      StarRegularSemigroup.mpInv (f a) * f a := by
    calc f (StarRegularSemigroup.mpInv a) * f a
        = f (StarRegularSemigroup.mpInv a * a) := (f.map_mul' _ a).symm
      _ = f (@DRCSemigroup.r S (starRegToDRC S) a) := rfl
      _ = @DRCSemigroup.r T (starRegToDRC T) (f a) := f.map_r' a
      _ = StarRegularSemigroup.mpInv (f a) * f a := rfl
  calc f (StarRegularSemigroup.mpInv a)
      = f (StarRegularSemigroup.mpInv a * a * StarRegularSemigroup.mpInv a) := by
        rw [StarRegularSemigroup.mpInv_mul_mpInv]
    _ = (f (StarRegularSemigroup.mpInv a) * f a) * f (StarRegularSemigroup.mpInv a) := by
        rw [f.map_mul', f.map_mul']
    _ = (StarRegularSemigroup.mpInv (f a) * f a) * f (StarRegularSemigroup.mpInv a) := by
        rw [hr]
    _ = StarRegularSemigroup.mpInv (f a) * (f a * f (StarRegularSemigroup.mpInv a)) :=
        mul_assoc _ _ _
    _ = StarRegularSemigroup.mpInv (f a) * (f a * StarRegularSemigroup.mpInv (f a)) := by
        rw [hd]
    _ = StarRegularSemigroup.mpInv (f a) * f a * StarRegularSemigroup.mpInv (f a) :=
        (mul_assoc _ _ _).symm
    _ = StarRegularSemigroup.mpInv (f a) := StarRegularSemigroup.mpInv_mul_mpInv (f a)

/-- `rssToDRCFunctor` is fully faithful. -/
def rssToDRCFunctorFullyFaithful : rssToDRCFunctor.{u}.FullyFaithful where
  preimage {S T} f := RSSCat.ofHom <|
    StarMulHom.mk ⟨fun x ↦ f.hom x, fun x y ↦ f.hom.map_mul x y⟩ fun a ↦ by
      have h := @drcHom_map_mpInv S.carrier T.carrier
        (instStarRegularSemigroupOfRegularStar S.carrier)
        (instStarRegularSemigroupOfRegularStar T.carrier) f.hom a
      exact (congrArg f.hom (@mpInv_eq_star_of_regularStar S.carrier S.str a)).symm.trans
        (h.trans (@mpInv_eq_star_of_regularStar T.carrier T.str (f.hom a)))
  map_preimage _ := DRCCat.ext fun _ ↦ rfl
  preimage_map _ := RSSCat.ext fun _ ↦ rfl

/-- `rssToDRCFunctor` is full. -/
instance instFullRssToDRCFunctor : rssToDRCFunctor.{u}.Full :=
  rssToDRCFunctorFullyFaithful.full

/-- `rssToDRCFunctor` is faithful. -/
instance instFaithfulRssToDRCFunctor : rssToDRCFunctor.{u}.Faithful :=
  rssToDRCFunctorFullyFaithful.faithful

end JonesTheorem

/-! ### 4. Projection algebras of $*$-regular and regular $*$-semigroups -/

section StarRegProjAlg

variable {S : Type u} [StarRegularSemigroup S]

/-- First involutory DRC identity in `starRegToDRC S`: $R(a^*) = D(a)$. -/
theorem starReg_r_star (a : S) :
    @DRCSemigroup.r S (starRegToDRC S) (star a) = @DRCSemigroup.d S (starRegToDRC S) a := by
  simp only [starRegToDRC_r, starRegToDRC_d, StarRegularSemigroup.mpInv_star, ← star_mul,
    StarRegularSemigroup.star_mul_mpInv]

/-- Second involutory DRC identity in `starRegToDRC S`: $D(a^*) = R(a)$. -/
theorem starReg_d_star (a : S) :
    @DRCSemigroup.d S (starRegToDRC S) (star a) = @DRCSemigroup.r S (starRegToDRC S) a := by
  simp only [starRegToDRC_d, starRegToDRC_r, StarRegularSemigroup.mpInv_star, ← star_mul,
    StarRegularSemigroup.star_mpInv_mul]

/-- Characterization of projections in `starRegToDRC S` as self-adjoint idempotents. -/
theorem mem_projSet_starReg_iff_star {p : S} :
    p ∈ @projSet S (starRegToDRC S) ↔ p * p = p ∧ star p = p := by
  let _ := starRegToDRC S
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hmem := mem_projSet_iff.mp hp
    have hd : p * StarRegularSemigroup.mpInv p = p := hmem.2.1
    exact ⟨hmem.1, by rw [← hd, StarRegularSemigroup.star_mul_mpInv]⟩
  · rw [mem_projSet_iff_d_eq, starRegToDRC_d,
      StarRegularSemigroup.mpInv_eq_self_of_isProjection hp, hp.1]

/-- `projSet` of `starRegToDRC S` coincides with `RegularStarSemigroup.projections S`. -/
theorem projSet_starReg_eq_projections :
    @projSet S (starRegToDRC S) = RegularStarSemigroup.projections S :=
  Set.ext fun _ ↦ mem_projSet_starReg_iff_star

/-- Characterization of projections in `starRegToDRC S` via `mpInv`. -/
theorem mem_projSet_starReg_iff_mpInv {p : S} :
    p ∈ @projSet S (starRegToDRC S) ↔ p * p = p ∧ StarRegularSemigroup.mpInv p = p := by
  rw [mem_projSet_starReg_iff_star]
  refine ⟨fun hp ↦ ⟨hp.1, StarRegularSemigroup.mpInv_eq_self_of_isProjection hp⟩, fun hp ↦ ?_⟩
  refine ⟨hp.1, ?_⟩
  calc star p = star (p * p) := congrArg star hp.1.symm
    _ = star (p * StarRegularSemigroup.mpInv p) := by rw [hp.2]
    _ = p * StarRegularSemigroup.mpInv p := StarRegularSemigroup.star_mul_mpInv p
    _ = p := by rw [hp.2, hp.1]

/-- Symmetry of the projection algebra of `starRegToDRC S`: $\theta_p = \delta_p$. -/
theorem starReg_drcTheta_eq_drcDelta (p q : @Proj S (starRegToDRC S)) :
    @drcTheta S (starRegToDRC S) p q = @drcDelta S (starRegToDRC S) p q := by
  let _ := starRegToDRC S
  apply Proj.ext
  have hp : star p.1 = p.1 := (mem_projSet_starReg_iff_star.mp p.2).2
  have hq : star q.1 = q.1 := (mem_projSet_starReg_iff_star.mp q.2).2
  calc (drcTheta p q).1 = DRCSemigroup.r (q.1 * p.1) := rfl
    _ = DRCSemigroup.r (star q.1 * star p.1) := by rw [hp, hq]
    _ = DRCSemigroup.r (star (p.1 * q.1)) := by rw [star_mul]
    _ = DRCSemigroup.d (p.1 * q.1) := starReg_r_star (p.1 * q.1)
    _ = (drcDelta p q).1 := rfl

/-- Left projection absorption under `mpInv`: $(pa)^+ = (pa)^+ p$. -/
theorem mpInv_proj_mul {p : S} (hp : p ∈ @projSet S (starRegToDRC S)) (a : S) :
    StarRegularSemigroup.mpInv (p * a) = StarRegularSemigroup.mpInv (p * a) * p := by
  obtain ⟨hpp, hps⟩ := mem_projSet_starReg_iff_star.mp hp
  have hL : Semigroup.GreenLLE (StarRegularSemigroup.mpInv (p * a)) p := by
    have hH := (StarRegularSemigroup.greenH_mpInv_star (p * a)).1.1
    have hpa : star (p * a) = star a * p := by rw [star_mul, hps]
    exact hH.trans (hpa ▸ Semigroup.greenLLE_mul_left (star a) p)
  exact (IsIdempotentElem.mul_eq_left_of_greenLLE hpp hL).symm

/-- Right projection absorption under `mpInv`: $(ap)^+ = p (ap)^+$. -/
theorem mpInv_mul_proj {p : S} (hp : p ∈ @projSet S (starRegToDRC S)) (a : S) :
    StarRegularSemigroup.mpInv (a * p) = p * StarRegularSemigroup.mpInv (a * p) := by
  obtain ⟨hpp, hps⟩ := mem_projSet_starReg_iff_star.mp hp
  have hR : Semigroup.GreenRLE (StarRegularSemigroup.mpInv (a * p)) p := by
    have hH := (StarRegularSemigroup.greenH_mpInv_star (a * p)).2.1
    have hap : star (a * p) = p * star a := by rw [star_mul, hps]
    exact hH.trans (hap ▸ Semigroup.greenRLE_mul_right p (star a))
  exact (IsIdempotentElem.mul_eq_right_of_greenRLE hpp hR).symm

/-- Equational formula for `drcTheta` in `starRegToDRC S`:
$q\theta_p = q\delta_p = p (pq)^+ = (qp)^+ p$. -/
theorem starReg_drcTheta_val (p q : @Proj S (starRegToDRC S)) :
    (@drcTheta S (starRegToDRC S) p q).1 = p.1 * StarRegularSemigroup.mpInv (p.1 * q.1) ∧
      (@drcTheta S (starRegToDRC S) p q).1 = StarRegularSemigroup.mpInv (q.1 * p.1) * p.1 := by
  let _ := starRegToDRC S
  have hth : (drcTheta p q).1 = StarRegularSemigroup.mpInv (q.1 * p.1) * p.1 := by
    rw [drcTheta_val, starRegToDRC_r, ← mul_assoc, ← mpInv_proj_mul q.2 p.1]
  have hde : (drcDelta p q).1 = p.1 * StarRegularSemigroup.mpInv (p.1 * q.1) := by
    rw [drcDelta_val, starRegToDRC_d, mul_assoc, ← mpInv_mul_proj q.2 p.1]
  have hsym := congrArg Subtype.val (starReg_drcTheta_eq_drcDelta p q)
  exact ⟨hsym.trans hde, hth⟩

/-- Equational formula for `drcDelta` in `starRegToDRC S`. -/
theorem starReg_drcDelta_val (p q : @Proj S (starRegToDRC S)) :
    (@drcDelta S (starRegToDRC S) p q).1 = p.1 * StarRegularSemigroup.mpInv (p.1 * q.1) ∧
      (@drcDelta S (starRegToDRC S) p q).1 = StarRegularSemigroup.mpInv (q.1 * p.1) * p.1 := by
  have hsym := congrArg Subtype.val (starReg_drcTheta_eq_drcDelta p q)
  rw [← hsym]
  exact starReg_drcTheta_val p q

end StarRegProjAlg

section RegularStarAndMatrixTheta

/-- In any `RegularStarSemigroup`, `drcTheta` reduces to $q\theta_p = p q p$, agreeing with
`RegularStarSemigroup.projOp`. -/
theorem regularStar_drcTheta_val {S : Type u} [RegularStarSemigroup S]
    (p q : @Proj S (starRegToDRC S)) :
    (@drcTheta S (starRegToDRC S) p q).1 = p.1 * q.1 * p.1 ∧
      (@drcTheta S (starRegToDRC S) p q).1 = RegularStarSemigroup.projOp p.1 q.1 := by
  have hp : star p.1 = p.1 := (mem_projSet_starReg_iff_star.mp p.2).2
  have hq : star q.1 = q.1 := (mem_projSet_starReg_iff_star.mp q.2).2
  have h1 : (@drcTheta S (starRegToDRC S) p q).1 = p.1 * q.1 * p.1 := by
    rw [(starReg_drcTheta_val p q).1, mpInv_eq_star_of_regularStar, star_mul, hq, hp, mul_assoc]
  exact ⟨h1, h1.trans (RegularStarSemigroup.projOp_def p.1 q.1).symm⟩

/-- In `Matrix n n R`, `drcTheta` agrees with `projThetaMat` from `MatrixExamples.lean`. -/
theorem matrix_drcTheta_eq_projThetaMat {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]
    (p q : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@drcTheta (Matrix n n R) (starRegToDRC (Matrix n n R)) p q).1 = projThetaMat q.1 p.1 := by
  let _ := starRegToDRC (Matrix n n R)
  rw [drcTheta_val, starRegToDRC_r, projThetaMat_def, matR_def, matrix_mpInv_eq_pinv]

/-- In `Matrix n n R`, `drcDelta` agrees with `projDeltaMat` from `MatrixExamples.lean`. -/
theorem matrix_drcDelta_eq_projDeltaMat {n : Type u} {R : Type v}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]
    (p q : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@drcDelta (Matrix n n R) (starRegToDRC (Matrix n n R)) p q).1 = projDeltaMat q.1 p.1 := by
  let _ := starRegToDRC (Matrix n n R)
  rw [drcDelta_val, starRegToDRC_d, projDeltaMat_def, matD_def, matrix_mpInv_eq_pinv]

/-- Concrete `2 × 2` real matrix counterexample: in `Matrix (Fin 2) (Fin 2) ℝ`, `drcTheta p q`
differs from `RegularStarSemigroup.projOp p q = p * q * p`. -/
theorem matrix_remPqp_drcTheta_ne_projOp :
    let p : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remPqpP, mem_projSet_starReg_iff_star.mpr
        ⟨remPqp_p_proj.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans remPqp_p_proj.2⟩⟩
    let q : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remPqpQ, mem_projSet_starReg_iff_star.mpr
        ⟨remPqp_q_proj.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans remPqp_q_proj.2⟩⟩
    (@drcTheta (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) p q).1 ≠
      RegularStarSemigroup.projOp p.1 q.1 := by
  intro p q
  rw [matrix_drcTheta_eq_projThetaMat, RegularStarSemigroup.projOp_def]
  exact projThetaMat_remPqp_ne

end RegularStarAndMatrixTheta

/-! ### 5. Imaoka's axioms `(P1')`--`(P5')` and `3 × 3` counterexamples -/

/-- Imaoka's axiomatization of projection algebras of regular $*$-semigroups, equipped with
unary operations `th` (`th p q` representing $q\theta_p$) satisfying `(P1')`--`(P5')`. -/
class ImaokaProjAlg (P : Type u) where
  /-- Right projection action `th p q` ($q\theta_p$). -/
  th : P → P → P
  /-- `(P1')`: $p\theta_p = p$. -/
  th_self : ∀ p : P, th p p = p
  /-- `(P2')`: $t\theta_p\theta_p = t\theta_p$. -/
  th_th : ∀ p t : P, th p (th p t) = th p t
  /-- `(P3')`: $p\theta_q\theta_p = q\theta_p$. -/
  th_th_self : ∀ p q : P, th p (th q p) = th p q
  /-- `(P4')`: $t\theta_p\theta_q\theta_p = t\theta_{q\theta_p}$. -/
  th_th_th_eq : ∀ p q t : P, th p (th q (th p t)) = th (th p q) t
  /-- `(P5')`: $t\theta_p\theta_q\theta_p\theta_q = t\theta_p\theta_q$. -/
  th_four : ∀ p q t : P, th q (th p (th q (th p t))) = th q (th p t)

namespace ImaokaProjAlg

/-- Every `ImaokaProjAlg P` induces a symmetric `ProjectionAlgebra P` with `de := th` satisfying
axioms `(P1)`--`(P5)`. Marked `@[instance_reducible]` rather than a global `instance` to avoid
typeclass diamonds with `drcProjAlg`. -/
@[instance_reducible]
def toProjectionAlgebra (P : Type u) [ImaokaProjAlg P] : ProjectionAlgebra P where
  th := th
  de := th
  th_self := th_self
  th_th_self p q := by rw [← th_th_th_eq p q p, th_self, th_th_self]
  th_th_th p q t := by rw [← th_th_th_eq p q (th q t), th_four q p t]
  de_th := th_th
  th_th_de p q t := by rw [← th_th_th_eq q p t, th_four q p t]
  de_self := th_self
  de_de_self p q := by rw [← th_th_th_eq p q p, th_self, th_th_self]
  de_de_de p q t := by rw [← th_th_th_eq p q (th q t), th_four q p t]
  th_de := th_th
  de_de_th p q t := by rw [← th_th_th_eq q p t, th_four q p t]

end ImaokaProjAlg

/-- The projections `Proj S` of any `RegularStarSemigroup S` form an `ImaokaProjAlg`. -/
@[instance_reducible]
def regularStarImaokaProjAlg (S : Type u) [RegularStarSemigroup S] :
    ImaokaProjAlg (@Proj S (starRegToDRC S)) :=
  let _ := starRegToDRC S
  { th := drcTheta
    th_self := drcTheta_self
    th_th p t := Proj.ext <| by
      rw [(regularStar_drcTheta_val p (drcTheta p t)).2, (regularStar_drcTheta_val p t).2]
      exact RegularStarSemigroup.projOp_projOp (mem_projSet_starReg_iff_star.mp p.2) t.1
    th_th_self p q := Proj.ext <| by
      rw [(regularStar_drcTheta_val p (drcTheta q p)).2, (regularStar_drcTheta_val q p).2,
        (regularStar_drcTheta_val p q).2]
      exact RegularStarSemigroup.projOp_projOp_self
        (mem_projSet_starReg_iff_star.mp p.2) (mem_projSet_starReg_iff_star.mp q.2)
    th_th_th_eq p q t := Proj.ext <| by
      rw [(regularStar_drcTheta_val p (drcTheta q (drcTheta p t))).2,
        (regularStar_drcTheta_val q (drcTheta p t)).2, (regularStar_drcTheta_val p t).2,
        (regularStar_drcTheta_val (drcTheta p q) t).2, (regularStar_drcTheta_val p q).2]
      exact RegularStarSemigroup.projOp_eq_projOp_comp p.1 q.1 t.1
    th_four p q t := Proj.ext <| by
      rw [(regularStar_drcTheta_val q (drcTheta p (drcTheta q (drcTheta p t)))).2,
        (regularStar_drcTheta_val p (drcTheta q (drcTheta p t))).2,
        (regularStar_drcTheta_val q (drcTheta p t)).2, (regularStar_drcTheta_val p t).2]
      exact RegularStarSemigroup.projOp_four
        (mem_projSet_starReg_iff_star.mp p.2) (mem_projSet_starReg_iff_star.mp q.2) t.1 }

section StarRegImaokaLaws

variable {S : Type u} [StarRegularSemigroup S]

/-- Imaoka's axiom `(P1')` holds in the projection algebra of any $*$-regular semigroup. -/
theorem starReg_imaoka_p1' (p : @Proj S (starRegToDRC S)) :
    @drcTheta S (starRegToDRC S) p p = p :=
  @drcTheta_self S (starRegToDRC S) p

/-- Imaoka's axiom `(P2')` holds in the projection algebra of any $*$-regular semigroup. -/
theorem starReg_imaoka_p2' (p t : @Proj S (starRegToDRC S)) :
    @drcTheta S (starRegToDRC S) p (@drcTheta S (starRegToDRC S) p t) =
      @drcTheta S (starRegToDRC S) p t := by
  let _ := starRegToDRC S
  let _ := drcProjAlg S
  exact th_th p t

/-- Imaoka's axiom `(P3')` holds in the projection algebra of any $*$-regular semigroup. -/
theorem starReg_imaoka_p3' (p q : @Proj S (starRegToDRC S)) :
    @drcTheta S (starRegToDRC S) p (@drcTheta S (starRegToDRC S) q p) =
      @drcTheta S (starRegToDRC S) p q := by
  let _ := starRegToDRC S
  let _ := drcProjAlg S
  rw [starReg_drcTheta_eq_drcDelta q p]
  exact th_de_th p q

end StarRegImaokaLaws

/-- Concrete `3 × 3` counterexample (`repairedT`, `erratumP`, `erratumQ`) showing Imaoka's axiom
`(P4')` fails in `StarRegularSemigroup (Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem matrix_finThree_not_p4' :
    let t : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨repairedT, mem_projSet_starReg_iff_star.mpr
        ⟨repaired_t_proj.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          repaired_t_proj.2⟩⟩
    let p : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨erratumP, mem_projSet_starReg_iff_star.mpr
        ⟨erratum_projections.2.1.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          erratum_projections.2.1.2⟩⟩
    let q : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨erratumQ, mem_projSet_starReg_iff_star.mpr
        ⟨erratum_projections.2.2.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          erratum_projections.2.2.2⟩⟩
    let θ := @drcTheta (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ))
    θ p (θ q (θ p t)) ≠ θ (θ p q) t := by
  intro t p q θ h
  have hv := congrArg Subtype.val h
  simp only [θ, matrix_drcTheta_eq_projThetaMat] at hv
  exact repaired_not_p4 hv

/-- Concrete `3 × 3` counterexample (`repairedT`, `erratumP`, `erratumQ`) showing Imaoka's axiom
`(P5')` fails in `StarRegularSemigroup (Matrix (Fin 3) (Fin 3) ℝ)`. -/
theorem matrix_finThree_not_p5' :
    let t : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨repairedT, mem_projSet_starReg_iff_star.mpr
        ⟨repaired_t_proj.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          repaired_t_proj.2⟩⟩
    let p : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨erratumP, mem_projSet_starReg_iff_star.mpr
        ⟨erratum_projections.2.1.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          erratum_projections.2.1.2⟩⟩
    let q : @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
      ⟨erratumQ, mem_projSet_starReg_iff_star.mpr
        ⟨erratum_projections.2.2.1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans
          erratum_projections.2.2.2⟩⟩
    let θ := @drcTheta (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ))
    θ q (θ p (θ q (θ p t))) ≠ θ q (θ p t) := by
  intro t p q θ h
  have hv := congrArg Subtype.val h
  simp only [θ, matrix_drcTheta_eq_projThetaMat] at hv
  exact repaired_not_p5 hv

end Papers.arxiv_2411_06633
