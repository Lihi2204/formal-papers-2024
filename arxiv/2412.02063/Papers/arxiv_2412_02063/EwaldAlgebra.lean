module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Gimenez, G. Pelaitay, W. Zuluaga, "A
   Stone-type duality for semilattices with adjunctions", arXiv:2412.02063v1,
   https://arxiv.org/abs/2412.02063v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Cover
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.SuccPred.Nat

/-!
# Ewald-Semilattices with Adjunctions (`ESLata`)

Algebraic theory of Ewald-semilattices with adjunctions (E-SLatas) from Section 5 of
B. Gimenez, G. Pelaitay, and W. Zuluaga, *A Stone-type duality for semilattices with adjunctions*
(`arXiv:2412.02063v1`, `main.tex` lines 674–788), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ESLata`, `ESLata.idESLata`: E-SLata structure (`P ⊣ G`, `F ⊣ H`, `G x ⊓ F y ≤ F (x ⊓ y)`,
  `H x ⊓ P y ≤ P (x ⊓ y)`) with monotonicity, meet/top, unit/counit, and identity APIs.
- `Fig1Carrier`, `fig1OpG`–`fig1OpP`, `fig1ESLata`: 9-element E-SLata on `Fin 3 × Fin 3`,
  12 `CovBy` cover edges, 36 table evaluations, and non-degeneracy witnesses.
- `IsESLataTuple`, `lemma_5_1_iff`, `lemma_5_1_counterexample_bool`: equational
  characterization with monotonicity and `Bool` counterexample without monotonicity.
- `ESLata.map_inf_F_le`, `map_inf_P_le`, `inf_F_le_F_P_inf`, `inf_P_le_P_F_inf`, `F_H_F`,
  `P_G_P`, `G_P_G`, `H_F_H`: derived inequalities and cancellation identities.
- `ESLataHom`, `ESLataEquiv`, `ESLataCat`: homomorphisms, equivalences, and category of E-SLatas.

## Source correspondence (`main.tex`, Section 5)

- Def. 5.1 (`\label{Definicion ELata}`, L683–693): `ESLata`.
- Ex. 5.1 (`\label{fig1}`, L697–753): `Fig1Carrier`, `fig1Zero`–`fig1One`, `fig1ESLata`.
- Lem. 5.1 (L755–769): `IsESLataTuple`, `lemma_5_1_iff`, `lemma_5_1_counterexample_bool`.
- Prop. 5.1 (L771–783): `ESLata.map_inf_F_le`, `map_inf_P_le`, `inf_F_le_F_P_inf`,
  `inf_P_le_P_F_inf`, `comp_F_H_F`, `comp_P_G_P`, `comp_G_P_G`, `comp_H_F_H`.
- Category $\mathsf{ESLata}$ (L787): `ESLataHom`, `ESLataEquiv`, `ESLataCat`.

## Formalization notes

- Lemma 5.1 (`main.tex` L755–769): `(b)` omits monotonicity of `P`, `G`, `F`, `H`. On `Bool`
  (`false < true`), `P = G = F = H = Bool.not` satisfies `(b1)`–`(b3)` while failing `P ⊣ G` and
  `F ⊣ H` (`lemma_5_1_counterexample_bool`). `lemma_5_1_iff` adds `Monotone` hypotheses.
-/

public section

namespace Papers.arxiv_2412_02063

universe u v w

open CategoryTheory

/-! ### Definition of E-SLatas and basic adjunction API -/

/-- An Ewald-semilattice with adjunctions (E-SLata) on a bounded-above meet-semilattice `A`:
four unary operators `P`, `G`, `F`, `H` with `P ⊣ G`, `F ⊣ H`, `G x ⊓ F y ≤ F (x ⊓ y)`, and
`H x ⊓ P y ≤ P (x ⊓ y)`. -/
@[ext]
structure ESLata (A : Type u) [SemilatticeInf A] [OrderTop A] where
  /-- Past left-adjoint tense operator `P`. -/
  P : A → A
  /-- Future right-adjoint tense operator `G` (`P ⊣ G`). -/
  G : A → A
  /-- Future left-adjoint tense operator `F`. -/
  F : A → A
  /-- Past right-adjoint tense operator `H` (`F ⊣ H`). -/
  H : A → A
  /-- Adjunction `P ⊣ G`. -/
  gc_PG : GaloisConnection P G
  /-- Adjunction `F ⊣ H`. -/
  gc_FH : GaloisConnection F H
  /-- Mixed meet inequality `G x ⊓ F y ≤ F (x ⊓ y)`. -/
  inf_G_F_le : ∀ x y : A, G x ⊓ F y ≤ F (x ⊓ y)
  /-- Mixed meet inequality `H x ⊓ P y ≤ P (x ⊓ y)`. -/
  inf_H_P_le : ∀ x y : A, H x ⊓ P y ≤ P (x ⊓ y)

namespace ESLata

section
variable {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A)

/-- `E.P` is monotone. -/
theorem monotone_P : Monotone E.P := E.gc_PG.monotone_l
/-- `E.G` is monotone. -/
theorem monotone_G : Monotone E.G := E.gc_PG.monotone_u
/-- `E.F` is monotone. -/
theorem monotone_F : Monotone E.F := E.gc_FH.monotone_l
/-- `E.H` is monotone. -/
theorem monotone_H : Monotone E.H := E.gc_FH.monotone_u
/-- `E.G` preserves `⊤`. -/
@[simp] theorem map_top_G : E.G ⊤ = ⊤ := E.gc_PG.u_top
/-- `E.G` preserves binary meets. -/
@[simp] theorem map_inf_G (x y : A) : E.G (x ⊓ y) = E.G x ⊓ E.G y := E.gc_PG.u_inf
/-- `E.H` preserves `⊤`. -/
@[simp] theorem map_top_H : E.H ⊤ = ⊤ := E.gc_FH.u_top
/-- `E.H` preserves binary meets. -/
@[simp] theorem map_inf_H (x y : A) : E.H (x ⊓ y) = E.H x ⊓ E.H y := E.gc_FH.u_inf
/-- Unit inequality `x ≤ G (P x)` of `P ⊣ G`. -/
theorem le_G_P (x : A) : x ≤ E.G (E.P x) := E.gc_PG.le_u_l x
/-- Counit inequality `P (G x) ≤ x` of `P ⊣ G`. -/
theorem P_G_le (x : A) : E.P (E.G x) ≤ x := E.gc_PG.l_u_le x
/-- Unit inequality `x ≤ H (F x)` of `F ⊣ H`. -/
theorem le_H_F (x : A) : x ≤ E.H (E.F x) := E.gc_FH.le_u_l x
/-- Counit inequality `F (H x) ≤ x` of `F ⊣ H`. -/
theorem F_H_le (x : A) : E.F (E.H x) ≤ x := E.gc_FH.l_u_le x
end

/-- Trivial E-SLata on any semilattice with top where all four operators are `id`. -/
def idESLata (A : Type u) [SemilatticeInf A] [OrderTop A] : ESLata A where
  P := id; G := id; F := id; H := id
  gc_PG := GaloisConnection.id; gc_FH := GaloisConnection.id
  inf_G_F_le _ _ := le_rfl; inf_H_P_le _ _ := le_rfl

@[simp] theorem idESLata_P (A : Type u) [SemilatticeInf A] [OrderTop A] :
    (idESLata A).P = id := (rfl)
@[simp] theorem idESLata_G (A : Type u) [SemilatticeInf A] [OrderTop A] :
    (idESLata A).G = id := (rfl)
@[simp] theorem idESLata_F (A : Type u) [SemilatticeInf A] [OrderTop A] :
    (idESLata A).F = id := (rfl)
@[simp] theorem idESLata_H (A : Type u) [SemilatticeInf A] [OrderTop A] :
    (idESLata A).H = id := (rfl)

end ESLata

/-! ### Nine-element E-SLata from Figure 1 -/

/-- The 9-element lattice carrier `Fin 3 × Fin 3` for the Figure 1 E-SLata. -/
abbrev Fig1Carrier : Type := Fin 3 × Fin 3

/-- Element `0` of Figure 1 at `(0, 0)`. -/
def fig1Zero : Fig1Carrier := (0, 0)
/-- Element `a` of Figure 1 at `(1, 0)`. -/
def fig1A : Fig1Carrier := (1, 0)
/-- Element `b` of Figure 1 at `(0, 1)`. -/
def fig1B : Fig1Carrier := (0, 1)
/-- Element `c` of Figure 1 at `(2, 0)`. -/
def fig1C : Fig1Carrier := (2, 0)
/-- Element `d` of Figure 1 at `(1, 1)`. -/
def fig1D : Fig1Carrier := (1, 1)
/-- Element `e` of Figure 1 at `(0, 2)`. -/
def fig1E : Fig1Carrier := (0, 2)
/-- Element `f` of Figure 1 at `(2, 1)`. -/
def fig1F : Fig1Carrier := (2, 1)
/-- Element `g` of Figure 1 at `(1, 2)`. -/
def fig1G : Fig1Carrier := (1, 2)
/-- Element `1` of Figure 1 at `(2, 2)`. -/
def fig1One : Fig1Carrier := (2, 2)

theorem fig1Zero_def : fig1Zero = (0, 0) := (rfl)
theorem fig1A_def : fig1A = (1, 0) := (rfl)
theorem fig1B_def : fig1B = (0, 1) := (rfl)
theorem fig1C_def : fig1C = (2, 0) := (rfl)
theorem fig1D_def : fig1D = (1, 1) := (rfl)
theorem fig1E_def : fig1E = (0, 2) := (rfl)
theorem fig1F_def : fig1F = (2, 1) := (rfl)
theorem fig1G_def : fig1G = (1, 2) := (rfl)
theorem fig1One_def : fig1One = (2, 2) := (rfl)
/-- `fig1Zero` is the bottom element of `Fig1Carrier`. -/
theorem fig1Zero_eq_bot : fig1Zero = ⊥ := (rfl)
/-- `fig1One` is the top element of `Fig1Carrier`. -/
theorem fig1One_eq_top : fig1One = ⊤ := (rfl)
/-- Cardinality of `Fig1Carrier` is `9`. -/
theorem fig1Carrier_card : Fintype.card Fig1Carrier = 9 := by decide

/-- The nine named elements exhaust `Fig1Carrier`. -/
theorem fig1Carrier_univ :
    ({fig1Zero, fig1A, fig1B, fig1C, fig1D, fig1E, fig1F, fig1G, fig1One} :
      Finset Fig1Carrier) = Finset.univ := by decide

/-- Every element of `Fig1Carrier` equals one of the nine named elements. -/
theorem fig1Carrier_eq_cases (x : Fig1Carrier) :
    x = fig1Zero ∨ x = fig1A ∨ x = fig1B ∨ x = fig1C ∨ x = fig1D ∨
      x = fig1E ∨ x = fig1F ∨ x = fig1G ∨ x = fig1One := by revert x; decide

/-- The nine named elements of `Fig1Carrier` are pairwise distinct. -/
theorem fig1Carrier_nodup :
    ([fig1Zero, fig1A, fig1B, fig1C, fig1D, fig1E, fig1F, fig1G, fig1One] :
      List Fig1Carrier).Nodup := by decide

/-- Exact characterization of all 12 Hasse cover edges of Figure 1 on `Fig1Carrier`. -/
theorem fig1_covBy_iff (x y : Fig1Carrier) :
    x ⋖ y ↔
      (x = fig1Zero ∧ y = fig1A) ∨ (x = fig1A ∧ y = fig1C) ∨
      (x = fig1C ∧ y = fig1F) ∨ (x = fig1F ∧ y = fig1One) ∨
      (x = fig1Zero ∧ y = fig1B) ∨ (x = fig1B ∧ y = fig1E) ∨
      (x = fig1E ∧ y = fig1G) ∨ (x = fig1G ∧ y = fig1One) ∨
      (x = fig1A ∧ y = fig1D) ∨ (x = fig1D ∧ y = fig1G) ∨
      (x = fig1B ∧ y = fig1D) ∨ (x = fig1D ∧ y = fig1F) := by
  rw [Prod.covBy_iff, Fin.covBy_iff, Fin.covBy_iff, Nat.covBy_iff_add_one_eq,
    Nat.covBy_iff_add_one_eq]
  have h : ∀ p : Fig1Carrier × Fig1Carrier,
      ((p.1.1 : ℕ) + 1 = p.2.1 ∧ p.1.2 = p.2.2 ∨
        (p.1.2 : ℕ) + 1 = p.2.2 ∧ p.1.1 = p.2.1) ↔
        (p.1 = fig1Zero ∧ p.2 = fig1A) ∨ (p.1 = fig1A ∧ p.2 = fig1C) ∨
        (p.1 = fig1C ∧ p.2 = fig1F) ∨ (p.1 = fig1F ∧ p.2 = fig1One) ∨
        (p.1 = fig1Zero ∧ p.2 = fig1B) ∨ (p.1 = fig1B ∧ p.2 = fig1E) ∨
        (p.1 = fig1E ∧ p.2 = fig1G) ∨ (p.1 = fig1G ∧ p.2 = fig1One) ∨
        (p.1 = fig1A ∧ p.2 = fig1D) ∨ (p.1 = fig1D ∧ p.2 = fig1G) ∨
        (p.1 = fig1B ∧ p.2 = fig1D) ∨ (p.1 = fig1D ∧ p.2 = fig1F) := by decide
  exact h (x, y)

/-- All 12 Hasse cover relations drawn in Figure 1 hold on `Fig1Carrier`. -/
theorem fig1_covBy_edges :
    (fig1Zero ⋖ fig1A ∧ fig1A ⋖ fig1C ∧ fig1C ⋖ fig1F ∧ fig1F ⋖ fig1One) ∧
      (fig1Zero ⋖ fig1B ∧ fig1B ⋖ fig1E ∧ fig1E ⋖ fig1G ∧ fig1G ⋖ fig1One) ∧
      (fig1A ⋖ fig1D ∧ fig1D ⋖ fig1G) ∧ (fig1B ⋖ fig1D ∧ fig1D ⋖ fig1F) := by
  simp [fig1_covBy_iff]

/-- Operator `G` on `Fig1Carrier`: `(x.1 ⊓ x.2, x.2)`. -/
def fig1OpG (x : Fig1Carrier) : Fig1Carrier := (x.1 ⊓ x.2, x.2)
/-- Operator `H` on `Fig1Carrier`: `(x.1, x.1 ⊓ x.2)`. -/
def fig1OpH (x : Fig1Carrier) : Fig1Carrier := (x.1, x.1 ⊓ x.2)
/-- Operator `F` on `Fig1Carrier`: `(x.1 ⊔ x.2, x.2)`. -/
def fig1OpF (x : Fig1Carrier) : Fig1Carrier := (x.1 ⊔ x.2, x.2)
/-- Operator `P` on `Fig1Carrier`: `(x.1, x.1 ⊔ x.2)`. -/
def fig1OpP (x : Fig1Carrier) : Fig1Carrier := (x.1, x.1 ⊔ x.2)

theorem fig1OpG_apply (x : Fig1Carrier) : fig1OpG x = (x.1 ⊓ x.2, x.2) := (rfl)
theorem fig1OpH_apply (x : Fig1Carrier) : fig1OpH x = (x.1, x.1 ⊓ x.2) := (rfl)
theorem fig1OpF_apply (x : Fig1Carrier) : fig1OpF x = (x.1 ⊔ x.2, x.2) := (rfl)
theorem fig1OpP_apply (x : Fig1Carrier) : fig1OpP x = (x.1, x.1 ⊔ x.2) := (rfl)

@[simp] theorem fig1OpG_zero : fig1OpG fig1Zero = fig1Zero := by decide
@[simp] theorem fig1OpG_a : fig1OpG fig1A = fig1Zero := by decide
@[simp] theorem fig1OpG_b : fig1OpG fig1B = fig1B := by decide
@[simp] theorem fig1OpG_c : fig1OpG fig1C = fig1Zero := by decide
@[simp] theorem fig1OpG_d : fig1OpG fig1D = fig1D := by decide
@[simp] theorem fig1OpG_e : fig1OpG fig1E = fig1E := by decide
@[simp] theorem fig1OpG_f : fig1OpG fig1F = fig1D := by decide
@[simp] theorem fig1OpG_g : fig1OpG fig1G = fig1G := by decide
@[simp] theorem fig1OpG_one : fig1OpG fig1One = fig1One := by decide
@[simp] theorem fig1OpH_zero : fig1OpH fig1Zero = fig1Zero := by decide
@[simp] theorem fig1OpH_a : fig1OpH fig1A = fig1A := by decide
@[simp] theorem fig1OpH_b : fig1OpH fig1B = fig1Zero := by decide
@[simp] theorem fig1OpH_c : fig1OpH fig1C = fig1C := by decide
@[simp] theorem fig1OpH_d : fig1OpH fig1D = fig1D := by decide
@[simp] theorem fig1OpH_e : fig1OpH fig1E = fig1Zero := by decide
@[simp] theorem fig1OpH_f : fig1OpH fig1F = fig1F := by decide
@[simp] theorem fig1OpH_g : fig1OpH fig1G = fig1D := by decide
@[simp] theorem fig1OpH_one : fig1OpH fig1One = fig1One := by decide
@[simp] theorem fig1OpF_zero : fig1OpF fig1Zero = fig1Zero := by decide
@[simp] theorem fig1OpF_a : fig1OpF fig1A = fig1A := by decide
@[simp] theorem fig1OpF_b : fig1OpF fig1B = fig1D := by decide
@[simp] theorem fig1OpF_c : fig1OpF fig1C = fig1C := by decide
@[simp] theorem fig1OpF_d : fig1OpF fig1D = fig1D := by decide
@[simp] theorem fig1OpF_e : fig1OpF fig1E = fig1One := by decide
@[simp] theorem fig1OpF_f : fig1OpF fig1F = fig1F := by decide
@[simp] theorem fig1OpF_g : fig1OpF fig1G = fig1One := by decide
@[simp] theorem fig1OpF_one : fig1OpF fig1One = fig1One := by decide
@[simp] theorem fig1OpP_zero : fig1OpP fig1Zero = fig1Zero := by decide
@[simp] theorem fig1OpP_a : fig1OpP fig1A = fig1D := by decide
@[simp] theorem fig1OpP_b : fig1OpP fig1B = fig1B := by decide
@[simp] theorem fig1OpP_c : fig1OpP fig1C = fig1One := by decide
@[simp] theorem fig1OpP_d : fig1OpP fig1D = fig1D := by decide
@[simp] theorem fig1OpP_e : fig1OpP fig1E = fig1E := by decide
@[simp] theorem fig1OpP_f : fig1OpP fig1F = fig1One := by decide
@[simp] theorem fig1OpP_g : fig1OpP fig1G = fig1G := by decide
@[simp] theorem fig1OpP_one : fig1OpP fig1One = fig1One := by decide

/-- The 9-element E-SLata structure on `Fig1Carrier` defined by the Figure 1 table. -/
def fig1ESLata : ESLata Fig1Carrier where
  P := fig1OpP; G := fig1OpG; F := fig1OpF; H := fig1OpH
  gc_PG x y := by
    simp only [fig1OpP_apply, fig1OpG_apply, Prod.le_def, sup_le_iff, le_inf_iff]; tauto
  gc_FH x y := by
    simp only [fig1OpF_apply, fig1OpH_apply, Prod.le_def, sup_le_iff, le_inf_iff]; tauto
  inf_G_F_le x y := by
    simp only [fig1OpG_apply, fig1OpF_apply, Prod.le_def, Prod.fst_inf, Prod.snd_inf]
    refine ⟨?_, le_rfl⟩
    rw [inf_sup_left]
    exact sup_le (le_sup_of_le_left (inf_le_inf_right y.1 inf_le_left))
      (le_sup_of_le_right (inf_le_inf_right y.2 inf_le_right))
  inf_H_P_le x y := by
    simp only [fig1OpH_apply, fig1OpP_apply, Prod.le_def, Prod.fst_inf, Prod.snd_inf]
    refine ⟨le_rfl, ?_⟩
    rw [inf_sup_left]
    exact sup_le (le_sup_of_le_left (inf_le_inf_right y.1 inf_le_left))
      (le_sup_of_le_right (inf_le_inf_right y.2 inf_le_right))

@[simp] theorem fig1ESLata_P : fig1ESLata.P = fig1OpP := (rfl)
@[simp] theorem fig1ESLata_G : fig1ESLata.G = fig1OpG := (rfl)
@[simp] theorem fig1ESLata_F : fig1ESLata.F = fig1OpF := (rfl)
@[simp] theorem fig1ESLata_H : fig1ESLata.H = fig1OpH := (rfl)

/-- The Figure 1 E-SLata operators are nontrivial and mutually distinct. -/
theorem fig1_ops_nondegenerate :
    fig1OpP ≠ fig1OpF ∧ fig1OpG ≠ fig1OpH ∧ fig1OpP ≠ fig1OpG ∧
      fig1OpF ≠ fig1OpH ∧ fig1OpP ≠ id ∧ fig1OpG ≠ id ∧ fig1OpF ≠ id ∧ fig1OpH ≠ id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first | exact absurd (congrFun h fig1A) (by decide)
          | exact absurd (congrFun h fig1B) (by decide)

/-! ### Equational characterization of E-SLatas and monotonicity counterexample -/

/-- Predicate asserting that `(P, G, F, H)` satisfies the E-SLata axioms on `A`. -/
def IsESLataTuple {A : Type*} [SemilatticeInf A] (P G F H : A → A) : Prop :=
  GaloisConnection P G ∧ GaloisConnection F H ∧
    (∀ x y : A, G x ⊓ F y ≤ F (x ⊓ y)) ∧ (∀ x y : A, H x ⊓ P y ≤ P (x ⊓ y))

theorem isESLataTuple_def {A : Type*} [SemilatticeInf A] (P G F H : A → A) :
    IsESLataTuple P G F H ↔
      GaloisConnection P G ∧ GaloisConnection F H ∧
        (∀ x y : A, G x ⊓ F y ≤ F (x ⊓ y)) ∧ (∀ x y : A, H x ⊓ P y ≤ P (x ⊓ y)) := Iff.rfl

/-- Any `ESLata A` yields an `IsESLataTuple`. -/
theorem ESLata.isESLataTuple {A : Type*} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    IsESLataTuple E.P E.G E.F E.H := ⟨E.gc_PG, E.gc_FH, E.inf_G_F_le, E.inf_H_P_le⟩

/-- Construct an `ESLata A` from a quadruple satisfying `IsESLataTuple`. -/
def IsESLataTuple.toESLata {A : Type u} [SemilatticeInf A] [OrderTop A] {P G F H : A → A}
    (h : IsESLataTuple P G F H) : ESLata A where
  P := P; G := G; F := F; H := H
  gc_PG := h.1; gc_FH := h.2.1; inf_G_F_le := h.2.2.1; inf_H_P_le := h.2.2.2

/-- Equational characterization of `IsESLataTuple` via monotonicity, mixed meet inequalities,
and unit/counit inequalities. -/
theorem lemma_5_1_iff {A : Type*} [SemilatticeInf A] (P G F H : A → A) :
    IsESLataTuple P G F H ↔
      Monotone P ∧ Monotone G ∧ Monotone F ∧ Monotone H ∧
        (∀ x y, G x ⊓ F y ≤ F (x ⊓ y) ∧ H x ⊓ P y ≤ P (x ⊓ y)) ∧
        (∀ x, x ≤ G (P x) ∧ x ≤ H (F x)) ∧ (∀ x, P (G x) ≤ x ∧ F (H x) ≤ x) := by
  constructor
  · rintro ⟨hPG, hFH, hGF, hHP⟩
    exact ⟨hPG.monotone_l, hPG.monotone_u, hFH.monotone_l, hFH.monotone_u,
      fun x y ↦ ⟨hGF x y, hHP x y⟩,
      fun x ↦ ⟨hPG.le_u_l x, hFH.le_u_l x⟩, fun x ↦ ⟨hPG.l_u_le x, hFH.l_u_le x⟩⟩
  · rintro ⟨hP, hG, hF, hH, hT3, hUnit, hCounit⟩
    refine ⟨GaloisConnection.monotone_intro hG hP (fun x ↦ (hUnit x).1) (fun x ↦ (hCounit x).1),
      GaloisConnection.monotone_intro hH hF (fun x ↦ (hUnit x).2) (fun x ↦ (hCounit x).2),
      fun x y ↦ (hT3 x y).1, fun x y ↦ (hT3 x y).2⟩

/-- Counterexample showing that omitting monotonicity breaks the equational characterization:
on `Bool`, `Bool.not` satisfies `(b1)`–`(b3)` yet fails `P ⊣ G` and `F ⊣ H`. -/
theorem lemma_5_1_counterexample_bool :
    (∀ x y : Bool,
      Bool.not x ⊓ Bool.not y ≤ Bool.not (x ⊓ y) ∧
        Bool.not x ⊓ Bool.not y ≤ Bool.not (x ⊓ y)) ∧
      (∀ x : Bool, x ≤ Bool.not (Bool.not x) ∧ x ≤ Bool.not (Bool.not x)) ∧
      (∀ x : Bool, Bool.not (Bool.not x) ≤ x ∧ Bool.not (Bool.not x) ≤ x) ∧
      ¬ IsESLataTuple Bool.not Bool.not Bool.not Bool.not := by
  refine ⟨by decide, by decide, by decide, fun h ↦ ?_⟩
  exact absurd ((h.1 false false).mpr (by decide : false ≤ Bool.not false)) (by decide)

/-! ### Derived inequalities and cancellation identities -/

namespace ESLata

variable {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A)

/-- Submultiplicativity of `F` with respect to meets. -/
theorem map_inf_F_le (x y : A) : E.F (x ⊓ y) ≤ E.F x ⊓ E.F y := E.monotone_F.map_inf_le x y
/-- Submultiplicativity of `P` with respect to meets. -/
theorem map_inf_P_le (x y : A) : E.P (x ⊓ y) ≤ E.P x ⊓ E.P y := E.monotone_P.map_inf_le x y
/-- Mixed meet bound `x ⊓ F y ≤ F (P x ⊓ y)`. -/
theorem inf_F_le_F_P_inf (x y : A) : x ⊓ E.F y ≤ E.F (E.P x ⊓ y) :=
  (inf_le_inf_right (E.F y) (E.le_G_P x)).trans (E.inf_G_F_le (E.P x) y)
/-- Mixed meet bound `x ⊓ P y ≤ P (F x ⊓ y)`. -/
theorem inf_P_le_P_F_inf (x y : A) : x ⊓ E.P y ≤ E.P (E.F x ⊓ y) :=
  (inf_le_inf_right (E.P y) (E.le_H_F x)).trans (E.inf_H_P_le (E.F x) y)
/-- Cancellation identity `F (H (F x)) = F x`. -/
@[simp] theorem F_H_F (x : A) : E.F (E.H (E.F x)) = E.F x := E.gc_FH.l_u_l_eq_l x
/-- Function-composition form `F ∘ H ∘ F = F`. -/
theorem comp_F_H_F : E.F ∘ E.H ∘ E.F = E.F := E.gc_FH.l_u_l_eq_l'
/-- Cancellation identity `P (G (P x)) = P x`. -/
@[simp] theorem P_G_P (x : A) : E.P (E.G (E.P x)) = E.P x := E.gc_PG.l_u_l_eq_l x
/-- Function-composition form `P ∘ G ∘ P = P`. -/
theorem comp_P_G_P : E.P ∘ E.G ∘ E.P = E.P := E.gc_PG.l_u_l_eq_l'
/-- Cancellation identity `G (P (G x)) = G x`. -/
@[simp] theorem G_P_G (x : A) : E.G (E.P (E.G x)) = E.G x := E.gc_PG.u_l_u_eq_u x
/-- Function-composition form `G ∘ P ∘ G = G`. -/
theorem comp_G_P_G : E.G ∘ E.P ∘ E.G = E.G := E.gc_PG.u_l_u_eq_u'
/-- Cancellation identity `H (F (H x)) = H x`. -/
@[simp] theorem H_F_H (x : A) : E.H (E.F (E.H x)) = E.H x := E.gc_FH.u_l_u_eq_u x
/-- Function-composition form `H ∘ F ∘ H = H`. -/
theorem comp_H_F_H : E.H ∘ E.F ∘ E.H = E.H := E.gc_FH.u_l_u_eq_u'

end ESLata

/-! ### E-SLata homomorphisms, isomorphisms, and category -/

/-- A homomorphism of E-SLatas is a meet-semilattice homomorphism preserving `⊤` and `P`, `G`,
`F`, `H`. -/
structure ESLataHom {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (E₁ : ESLata A₁) (E₂ : ESLata A₂) extends InfTopHom A₁ A₂ where
  /-- Preservation of `P`. -/
  map_P' : ∀ x : A₁, toFun (E₁.P x) = E₂.P (toFun x)
  /-- Preservation of `G`. -/
  map_G' : ∀ x : A₁, toFun (E₁.G x) = E₂.G (toFun x)
  /-- Preservation of `F`. -/
  map_F' : ∀ x : A₁, toFun (E₁.F x) = E₂.F (toFun x)
  /-- Preservation of `H`. -/
  map_H' : ∀ x : A₁, toFun (E₁.H x) = E₂.H (toFun x)

namespace ESLataHom
section
variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w} {A₄ : Type*}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃] [SemilatticeInf A₄] [OrderTop A₄]
  {E₁ : ESLata A₁} {E₂ : ESLata A₂} {E₃ : ESLata A₃} {E₄ : ESLata A₄}

instance : FunLike (ESLataHom E₁ E₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk _ _ _ _ _ => cases g with | mk _ _ _ _ _ =>
    congr; exact DFunLike.coe_injective h

instance : InfTopHomClass (ESLataHom E₁ E₂) A₁ A₂ where
  map_inf f := f.map_inf'; map_top f := f.map_top'

/-- Extensionality for E-SLata homomorphisms. -/
@[ext] theorem ext {f g : ESLataHom E₁ E₂} (h : ∀ x : A₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toInfTopHom (f : ESLataHom E₁ E₂) : (f.toInfTopHom : A₁ → A₂) = f := (rfl)
@[simp] theorem map_P (f : ESLataHom E₁ E₂) (x : A₁) : f (E₁.P x) = E₂.P (f x) := f.map_P' x
@[simp] theorem map_G (f : ESLataHom E₁ E₂) (x : A₁) : f (E₁.G x) = E₂.G (f x) := f.map_G' x
@[simp] theorem map_F (f : ESLataHom E₁ E₂) (x : A₁) : f (E₁.F x) = E₂.F (f x) := f.map_F' x
@[simp] theorem map_H (f : ESLataHom E₁ E₂) (x : A₁) : f (E₁.H x) = E₂.H (f x) := f.map_H' x

/-- Identity homomorphism on an E-SLata. -/
def id (E : ESLata A₁) : ESLataHom E E where
  toInfTopHom := InfTopHom.id A₁
  map_P' _ := rfl; map_G' _ := rfl; map_F' _ := rfl; map_H' _ := rfl

@[simp] theorem coe_id (E : ESLata A₁) : (ESLataHom.id E : A₁ → A₁) = _root_.id := (rfl)
theorem id_apply (E : ESLata A₁) (x : A₁) : ESLataHom.id E x = x := (rfl)

/-- Composition of E-SLata homomorphisms. -/
def comp (g : ESLataHom E₂ E₃) (f : ESLataHom E₁ E₂) : ESLataHom E₁ E₃ where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_P' x := by change g (f (E₁.P x)) = E₃.P (g (f x)); rw [f.map_P, g.map_P]
  map_G' x := by change g (f (E₁.G x)) = E₃.G (g (f x)); rw [f.map_G, g.map_G]
  map_F' x := by change g (f (E₁.F x)) = E₃.F (g (f x)); rw [f.map_F, g.map_F]
  map_H' x := by change g (f (E₁.H x)) = E₃.H (g (f x)); rw [f.map_H, g.map_H]

@[simp] theorem coe_comp (g : ESLataHom E₂ E₃) (f : ESLataHom E₁ E₂) :
    (g.comp f : A₁ → A₃) = g ∘ f := (rfl)
@[simp] theorem comp_apply (g : ESLataHom E₂ E₃) (f : ESLataHom E₁ E₂) (x : A₁) :
    g.comp f x = g (f x) := (rfl)
@[simp] theorem comp_id (f : ESLataHom E₁ E₂) : f.comp (ESLataHom.id E₁) = f := (rfl)
@[simp] theorem id_comp (f : ESLataHom E₁ E₂) : (ESLataHom.id E₂).comp f = f := (rfl)
@[simp] theorem comp_assoc (h : ESLataHom E₃ E₄) (g : ESLataHom E₂ E₃)
    (f : ESLataHom E₁ E₂) : (h.comp g).comp f = h.comp (g.comp f) := (rfl)
end
end ESLataHom

/-- An order isomorphism between E-SLatas preserving `P`, `G`, `F`, and `H`. -/
structure ESLataEquiv {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (E₁ : ESLata A₁) (E₂ : ESLata A₂) extends A₁ ≃o A₂ where
  /-- Preservation of `P`. -/
  map_P' : ∀ x : A₁, toFun (E₁.P x) = E₂.P (toFun x)
  /-- Preservation of `G`. -/
  map_G' : ∀ x : A₁, toFun (E₁.G x) = E₂.G (toFun x)
  /-- Preservation of `F`. -/
  map_F' : ∀ x : A₁, toFun (E₁.F x) = E₂.F (toFun x)
  /-- Preservation of `H`. -/
  map_H' : ∀ x : A₁, toFun (E₁.H x) = E₂.H (toFun x)

namespace ESLataEquiv
section
variable {A₁ : Type u} {A₂ : Type v} {A₃ : Type w}
  [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
  [SemilatticeInf A₃] [OrderTop A₃]
  {E₁ : ESLata A₁} {E₂ : ESLata A₂} {E₃ : ESLata A₃}

instance : EquivLike (ESLataEquiv E₁ E₂) A₁ A₂ where
  coe e := e.toFun; inv e := e.invFun
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk _ _ _ _ _ => cases e₂ with | mk _ _ _ _ _ =>
    congr; exact DFunLike.coe_injective h₁

instance : OrderIsoClass (ESLataEquiv E₁ E₂) A₁ A₂ where map_le_map_iff e := e.map_rel_iff'

/-- Extensionality for E-SLata isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : ESLataEquiv E₁ E₂} (h : ∀ x : A₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem map_P (e : ESLataEquiv E₁ E₂) (x : A₁) : e (E₁.P x) = E₂.P (e x) := e.map_P' x
@[simp] theorem map_G (e : ESLataEquiv E₁ E₂) (x : A₁) : e (E₁.G x) = E₂.G (e x) := e.map_G' x
@[simp] theorem map_F (e : ESLataEquiv E₁ E₂) (x : A₁) : e (E₁.F x) = E₂.F (e x) := e.map_F' x
@[simp] theorem map_H (e : ESLataEquiv E₁ E₂) (x : A₁) : e (E₁.H x) = E₂.H (e x) := e.map_H' x

/-- Reflexivity isomorphism on an E-SLata. -/
def refl (E : ESLata A₁) : ESLataEquiv E E where
  toRelIso := OrderIso.refl A₁
  map_P' _ := rfl; map_G' _ := rfl; map_F' _ := rfl; map_H' _ := rfl

@[simp] theorem coe_refl (E : ESLata A₁) : (ESLataEquiv.refl E : A₁ → A₁) = id := (rfl)

private lemma symm_map_aux {op₁ : A₁ → A₁} {op₂ : A₂ → A₂} (e : ESLataEquiv E₁ E₂)
    (h : ∀ x, e (op₁ x) = op₂ (e x)) (y : A₂) :
    e.toRelIso.symm (op₂ y) = op₁ (e.toRelIso.symm y) := by
  apply e.toEquiv.injective
  have h₁ : e (e.toRelIso.symm (op₂ y)) = op₂ y := e.right_inv (op₂ y)
  have h₂ : e (e.toRelIso.symm y) = y := e.right_inv y
  change e (e.toRelIso.symm (op₂ y)) = e (op₁ (e.toRelIso.symm y))
  rw [h₁, h, h₂]

/-- Inverse of an E-SLata isomorphism. -/
def symm (e : ESLataEquiv E₁ E₂) : ESLataEquiv E₂ E₁ where
  toRelIso := e.toRelIso.symm
  map_P' := symm_map_aux e e.map_P; map_G' := symm_map_aux e e.map_G
  map_F' := symm_map_aux e e.map_F; map_H' := symm_map_aux e e.map_H

@[simp] theorem symm_apply_apply (e : ESLataEquiv E₁ E₂) (x : A₁) : e.symm (e x) = x :=
  e.left_inv x
@[simp] theorem apply_symm_apply (e : ESLataEquiv E₁ E₂) (y : A₂) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of E-SLata isomorphisms. -/
def trans (e₁ : ESLataEquiv E₁ E₂) (e₂ : ESLataEquiv E₂ E₃) : ESLataEquiv E₁ E₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_P' x := by change e₂ (e₁ (E₁.P x)) = E₃.P (e₂ (e₁ x)); rw [e₁.map_P, e₂.map_P]
  map_G' x := by change e₂ (e₁ (E₁.G x)) = E₃.G (e₂ (e₁ x)); rw [e₁.map_G, e₂.map_G]
  map_F' x := by change e₂ (e₁ (E₁.F x)) = E₃.F (e₂ (e₁ x)); rw [e₁.map_F, e₂.map_F]
  map_H' x := by change e₂ (e₁ (E₁.H x)) = E₃.H (e₂ (e₁ x)); rw [e₁.map_H, e₂.map_H]

@[simp] theorem trans_apply (e₁ : ESLataEquiv E₁ E₂) (e₂ : ESLataEquiv E₂ E₃) (x : A₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := (rfl)

/-- Underlying `ESLataHom` of an E-SLata isomorphism. -/
def toESLataHom (e : ESLataEquiv E₁ E₂) : ESLataHom E₁ E₂ where
  toInfTopHom := (e : InfTopHom A₁ A₂)
  map_P' := e.map_P; map_G' := e.map_G; map_F' := e.map_F; map_H' := e.map_H

@[simp] theorem toESLataHom_apply (e : ESLataEquiv E₁ E₂) (x : A₁) :
    e.toESLataHom x = e x := (rfl)

/-- Any bijective E-SLata homomorphism upgrades to an E-SLata isomorphism. -/
noncomputable def ofBijective (f : ESLataHom E₁ E₂) (hf : Function.Bijective f) :
    ESLataEquiv E₁ E₂ where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {x y} := by
    change f x ≤ f y ↔ x ≤ y
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono f h⟩
    have heq : f (x ⊓ y) = f x := by rw [map_inf, inf_eq_left.mpr h]
    exact inf_eq_left.mp (hf.injective heq)
  map_P' := f.map_P; map_G' := f.map_G; map_F' := f.map_F; map_H' := f.map_H

@[simp] theorem coe_ofBijective (f : ESLataHom E₁ E₂) (hf : Function.Bijective f) :
    (ofBijective f hf : A₁ → A₂) = f := (rfl)
end
end ESLataEquiv

/-- Bundled category of E-SLatas and E-SLata homomorphisms. -/
structure ESLataCat : Type (u + 1) where
  /-- Construct a bundled `ESLataCat` object from an underlying E-SLata. -/
  of' ::
  /-- Underlying meet-semilattice carrier. -/
  carrier : Type u
  /-- Meet-semilattice instance on `carrier`. -/
  [isSemilatticeInf : SemilatticeInf carrier]
  /-- Top element instance on `carrier`. -/
  [isOrderTop : OrderTop carrier]
  /-- E-SLata structure on the carrier. -/
  str : ESLata carrier

namespace ESLataCat

instance : CoeSort ESLataCat.{u} (Type u) := ⟨ESLataCat.carrier⟩
instance instSemilatticeInf (X : ESLataCat.{u}) : SemilatticeInf X := X.isSemilatticeInf
instance instOrderTop (X : ESLataCat.{u}) : OrderTop X := X.isOrderTop

/-- Bundle an E-SLata structure into an object of `ESLataCat`. -/
abbrev of {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) : ESLataCat.{u} := ⟨A, E⟩

theorem coe_of {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    (of E : Type u) = A := rfl

instance : Inhabited ESLataCat.{u} := ⟨of (ESLata.idESLata PUnit)⟩

instance : LargeCategory.{u} ESLataCat.{u} where
  Hom X Y := ESLataHom X.str Y.str
  id X := ESLataHom.id X.str
  comp f g := g.comp f
  id_comp _ := ESLataHom.comp_id _
  comp_id _ := ESLataHom.id_comp _
  assoc _ _ _ := (ESLataHom.comp_assoc _ _ _).symm

instance : ConcreteCategory ESLataCat.{u} (fun X Y ↦ ESLataHom X.str Y.str) where
  hom f := f; ofHom f := f

/-- View an `ESLataHom` as a morphism in `ESLataCat`. -/
abbrev ofHom {A₁ A₂ : Type u} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] {E₁ : ESLata A₁} {E₂ : ESLata A₂}
    (f : ESLataHom E₁ E₂) : of E₁ ⟶ of E₂ :=
  ConcreteCategory.ofHom (C := ESLataCat) f

@[simp] theorem coe_id {X : ESLataCat.{u}} : (𝟙 X : X → X) = id := (rfl)
@[simp] theorem coe_comp {X Y Z : ESLataCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = g ∘ f := (rfl)
theorem ofHom_apply {A₁ A₂ : Type u} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] {E₁ : ESLata A₁} {E₂ : ESLata A₂}
    (f : ESLataHom E₁ E₂) (x : A₁) : (ofHom f) x = f x := (rfl)

/-- Construct an isomorphism in `ESLataCat` from an `ESLataEquiv`. -/
def Iso.mk {X Y : ESLataCat.{u}} (e : ESLataEquiv X.str Y.str) : X ≅ Y where
  hom := e.toESLataHom; inv := e.symm.toESLataHom
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y

@[simp] theorem Iso.mk_hom {X Y : ESLataCat.{u}} (e : ESLataEquiv X.str Y.str) :
    (Iso.mk e).hom = e.toESLataHom := (rfl)
@[simp] theorem Iso.mk_inv {X Y : ESLataCat.{u}} (e : ESLataEquiv X.str Y.str) :
    (Iso.mk e).inv = e.symm.toESLataHom := (rfl)

private lemma iso_hom_inv_apply {X Y : ESLataCat.{u}} (e : X ≅ Y) (x : X) :
    ConcreteCategory.hom e.inv (ConcreteCategory.hom e.hom x) = x := by
  have h := congrArg (fun f : X ⟶ X ↦ ConcreteCategory.hom f x) e.hom_inv_id
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

private lemma iso_inv_hom_apply {X Y : ESLataCat.{u}} (e : X ≅ Y) (y : Y) :
    ConcreteCategory.hom e.hom (ConcreteCategory.hom e.inv y) = y := by
  have h := congrArg (fun f : Y ⟶ Y ↦ ConcreteCategory.hom f y) e.inv_hom_id
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- Extract an `ESLataEquiv` from an isomorphism in `ESLataCat`. -/
def Iso.toESLataEquiv {X Y : ESLataCat.{u}} (e : X ≅ Y) : ESLataEquiv X.str Y.str where
  toFun := ConcreteCategory.hom e.hom
  invFun := ConcreteCategory.hom e.inv
  left_inv := iso_hom_inv_apply e
  right_inv := iso_inv_hom_apply e
  map_rel_iff' {x₁ x₂} := by
    change ConcreteCategory.hom e.hom x₁ ≤ ConcreteCategory.hom e.hom x₂ ↔ x₁ ≤ x₂
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono (ConcreteCategory.hom e.hom) h⟩
    have h' := OrderHomClass.mono (ConcreteCategory.hom e.inv) h
    rwa [iso_hom_inv_apply, iso_hom_inv_apply] at h'
  map_P' := (ConcreteCategory.hom e.hom).map_P
  map_G' := (ConcreteCategory.hom e.hom).map_G
  map_F' := (ConcreteCategory.hom e.hom).map_F
  map_H' := (ConcreteCategory.hom e.hom).map_H

@[simp] theorem Iso.toESLataEquiv_apply {X Y : ESLataCat.{u}} (e : X ≅ Y) (x : X) :
    Iso.toESLataEquiv e x = e.hom x := (rfl)
@[simp] theorem Iso.toESLataEquiv_symm_apply {X Y : ESLataCat.{u}} (e : X ≅ Y) (y : Y) :
    (Iso.toESLataEquiv e).symm y = e.inv y := (rfl)

end ESLataCat

end Papers.arxiv_2412_02063
