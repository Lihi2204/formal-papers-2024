module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Foulis-Holland
   theorem for implicative-orthomodular lattices", arXiv:2403.16762v1,
   https://arxiv.org/abs/2403.16762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.16762/README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.BEAlgebra

/-!
# Finite Countermodels for Involutive BE and Ortholattice Systems

This module provides the finite ortholattice countermodels used in the formalization of Lavinia
Corina Ciungu's *Foulis-Holland theorem for implicative-orthomodular lattices*
(`main.tex`, `arXiv:2403.16762v1`):

1. A bridge from `BenzeneO6` (`PaperLib.Logic.NonClassical.OrthomodularLattice`) to the
   six-element implicative involutive BE algebra $\mathbf{O}_6$, verifying its full $6 \times 6$
   implication table $u^{\mathrm{c}} \sqcup v$ and its non-orthomodular / non-IOML witnesses.
2. Construction and full verification of `NonOML8`, the eight-element non-orthomodular
   ortholattice obtained by gluing two four-element Boolean intervals, together with the
   witness showing that divisibility $(z, x)\,Idiv$ and $(z, y)\,Idiv$ need not imply
   distributivity $(x, y, z)\,Idis_1$ in the absence of orthomodularity.

## Main declarations

- `exampleO6ImpTable`, `benzeneO6_compl_sup_eq_exampleO6ImpTable`: explicit $6 \times 6$ implication
  table for `BenzeneO6` under $u^{\mathrm{c}} \sqcup v$.
- `benzeneO6_not_orthomodular`, `benzeneO6_le_L_not_le_Q_witness`,
  `benzeneO6_remark_witness`, `benzeneO6_commutes_cap_ne_witness`: concrete `BenzeneO6`
  witnesses for order mismatch, subalgebra exclusion, and non-orthomodular commutation.
- `NonOML8`, `NonOML8.leBool`, `NonOML8.supFn`, `NonOML8.infFn`, `NonOML8.instOrtholattice`,
  `NonOML8.le_def`, `NonOML8.le_iff_leBool_eq_true`: the eight-element non-orthomodular
  ortholattice.
- `not_orthomodular_nonOML8`, `nonOML8_idiv_witness`, `nonOML8_sasaki_distrib_witness`:
  concrete `NonOML8` witnesses failing orthomodularity and the divisibility-to-distributivity
  implication.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`):

- `\label{dioml-120-40}` (Example 6.4): `exampleO6ImpTable`,
  `benzeneO6_compl_sup_eq_exampleO6ImpTable`, `benzeneO6_le_L_not_le_Q_witness`.
- `\label{dioml-120-50}` (Remark 6.5): `benzeneO6_remark_witness`.
- Counterexample models supporting the Section 4 analysis of implicative involutive BE algebras
  lacking orthomodularity (repaired Propositions 4.5 `\label{dioml-10-05}` and 4.18
  `\label{dioml-110}`): `benzeneO6_commutes_cap_ne_witness`, `NonOML8`,
  `NonOML8.instOrtholattice`, `not_orthomodular_nonOML8`, `nonOML8_idiv_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16762

section BenzeneO6Bridge

/-- Explicit `6 × 6` implication Cayley table on `BenzeneO6` matching the identification
`0 ↦ bot`, `x ↦ a`, `y ↦ bCompl`, `x^* ↦ aCompl`, `y^* ↦ b`, `1 ↦ top`. -/
def exampleO6ImpTable : BenzeneO6 → BenzeneO6 → BenzeneO6
  | .bot, _ => .top
  | .a, .bot | .a, .aCompl | .a, .b => .aCompl
  | .a, .a | .a, .bCompl | .a, .top => .top
  | .bCompl, .bot | .bCompl, .b => .b
  | .bCompl, .aCompl => .aCompl
  | .bCompl, .a | .bCompl, .bCompl | .bCompl, .top => .top
  | .aCompl, .bot | .aCompl, .a => .a
  | .aCompl, .bCompl => .bCompl
  | .aCompl, .aCompl | .aCompl, .b | .aCompl, .top => .top
  | .b, .bot | .b, .a | .b, .bCompl => .bCompl
  | .b, .aCompl | .b, .b | .b, .top => .top
  | .top, v => v

/-- On `BenzeneO6`, the ortholattice implication `uᶜ ⊔ v` agrees everywhere with
`exampleO6ImpTable`. -/
theorem benzeneO6_compl_sup_eq_exampleO6ImpTable (u v : BenzeneO6) :
    uᶜ ⊔ v = exampleO6ImpTable u v := by
  cases u <;> cases v <;> rfl

/-- `BenzeneO6` fails Husimi's orthomodular law. -/
theorem benzeneO6_not_orthomodular :
    ¬ ∀ ⦃u v : BenzeneO6⦄, u ≤ v → v = u ⊔ (v ⊓ uᶜ) :=
  Ortholattice.not_orthomodular_benzeneO6

/-- Concrete `BenzeneO6` witness where `(uᶜ ⊔ vᶜ)ᶜ = u` (`u ≤_L v`) holds while
`((u ⊔ vᶜ)ᶜ ⊔ vᶜ)ᶜ = v ≠ u` (`u ≤_Q v` fails). -/
theorem benzeneO6_le_L_not_le_Q_witness :
    (BenzeneO6.aᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ = BenzeneO6.a ∧
      ((BenzeneO6.a ⊔ BenzeneO6.bComplᶜ)ᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ = BenzeneO6.bCompl ∧
      BenzeneO6.a ≠ BenzeneO6.bCompl := by
  decide

/-- Concrete `BenzeneO6` witness verifying the incompatibility identity distinguishing
`uᶜᶜ ⊔ ((u ⊔ v)ᶜ ⊔ v)ᶜ` from `uᶜᶜ ⊔ ((u ⊔ vᶜ)ᶜ ⊔ vᶜ)ᶜ`. -/
theorem benzeneO6_remark_witness :
    BenzeneO6.aᶜᶜ ⊔ ((BenzeneO6.a ⊔ BenzeneO6.bCompl)ᶜ ⊔ BenzeneO6.bCompl)ᶜ = BenzeneO6.a ∧
      BenzeneO6.aᶜᶜ ⊔ ((BenzeneO6.a ⊔ BenzeneO6.bComplᶜ)ᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ =
        BenzeneO6.bCompl ∧
      BenzeneO6.a ≠ BenzeneO6.bCompl := by
  decide

/-- Concrete `BenzeneO6` witness showing that one-sided commutation
`u = (uᶜ ⊔ vᶜ)ᶜ ⊔ (uᶜ ⊔ v)ᶜ` need not force `((u ⊔ vᶜ)ᶜ ⊔ vᶜ)ᶜ = (uᶜ ⊔ vᶜ)ᶜ` in a
non-orthomodular ortholattice. -/
theorem benzeneO6_commutes_cap_ne_witness :
    (BenzeneO6.aᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ ⊔ (BenzeneO6.aᶜ ⊔ BenzeneO6.bCompl)ᶜ = BenzeneO6.a ∧
      ((BenzeneO6.a ⊔ BenzeneO6.bComplᶜ)ᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ ≠
        (BenzeneO6.aᶜ ⊔ BenzeneO6.bComplᶜ)ᶜ := by
  decide

end BenzeneO6Bridge

/-- The eight-element non-orthomodular ortholattice obtained by gluing two four-element Boolean
intervals `{e0, e1, e3, e5}` and `{e2, e4, e6, e7}` along `e0 < e2` and `e5 < e7`. -/
inductive NonOML8 : Type
  /-- Bottom element `e0` (`e0ᶜ = e7`). -/ | e0
  /-- First atom `e1` lying strictly below `e5` (`e1ᶜ = e6`). -/ | e1
  /-- Second atom `e2` lying strictly below `e4` and `e6` (`e2ᶜ = e5`). -/ | e2
  /-- Third atom `e3` lying strictly below `e5` (`e3ᶜ = e4`). -/ | e3
  /-- First coatom `e4` lying strictly above `e2` (`e4ᶜ = e3`). -/ | e4
  /-- Second coatom `e5` lying strictly above `e1` and `e3` (`e5ᶜ = e2`). -/ | e5
  /-- Third coatom `e6` lying strictly above `e2` (`e6ᶜ = e1`). -/ | e6
  /-- Top element `e7` (`e7ᶜ = e0`). -/ | e7
  deriving DecidableEq, Repr

namespace NonOML8

/-- Explicit eight-element `Fintype` enumeration of `NonOML8`. -/
instance instFintype : Fintype NonOML8 where
  elems := ⟨([e0, e1, e2, e3, e4, e5, e6, e7] : List NonOML8), by decide⟩
  complete x := by cases x <;> decide

/-- `NonOML8` is nontrivial (`e0 ≠ e7`). -/
instance instNontrivial : Nontrivial NonOML8 := ⟨⟨e0, e7, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `NonOML8`. -/
def leBool : NonOML8 → NonOML8 → Bool
  | .e0, _ => true
  | _, .e7 => true
  | .e1, .e1 | .e1, .e5 => true
  | .e2, .e2 | .e2, .e4 | .e2, .e6 => true
  | .e3, .e3 | .e3, .e5 => true
  | .e4, .e4 | .e5, .e5 | .e6, .e6 => true
  | _, _ => false

/-- Orthocomplementation on `NonOML8` pairing `e0 ↔ e7`, `e1 ↔ e6`, `e2 ↔ e5`, and `e3 ↔ e4`. -/
def complFn : NonOML8 → NonOML8
  | .e0 => .e7
  | .e1 => .e6
  | .e2 => .e5
  | .e3 => .e4
  | .e4 => .e3
  | .e5 => .e2
  | .e6 => .e1
  | .e7 => .e0

/-- Binary join operation on `NonOML8`. -/
def supFn (x y : NonOML8) : NonOML8 :=
  if leBool x y then y
  else if leBool y x then x
  else match x, y with
    | .e1, .e3 | .e3, .e1 => .e5
    | _, _ => .e7

/-- Binary meet operation on `NonOML8`. -/
def infFn (x y : NonOML8) : NonOML8 :=
  if leBool x y then x
  else if leBool y x then y
  else match x, y with
    | .e4, .e6 | .e6, .e4 => .e2
    | _, _ => .e0

private lemma leBool_refl (x : NonOML8) : leBool x x = true := by
  cases x <;> rfl

private lemma leBool_e0 (x : NonOML8) : leBool .e0 x = true := by
  cases x <;> rfl

private lemma leBool_e7 (x : NonOML8) : leBool x .e7 = true := by
  cases x <;> rfl

private lemma leBool_eq_or {x z : NonOML8} (h : leBool x z = true) :
    x = .e0 ∨ x = z ∨ (z = .e4 ∧ x = .e2) ∨ (z = .e6 ∧ x = .e2) ∨
      (z = .e5 ∧ (x = .e1 ∨ x = .e3)) ∨ z = .e7 := by
  cases x <;> cases z <;> simp_all [leBool]

private lemma leBool_trans {x y z : NonOML8}
    (hxy : leBool x y = true) (hyz : leBool y z = true) : leBool x z = true := by
  rcases leBool_eq_or hxy with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | rfl
  · exact leBool_e0 z
  · exact hyz
  all_goals cases z <;> simp_all [leBool]

private lemma leBool_antisymm {x y : NonOML8}
    (hxy : leBool x y = true) (hyx : leBool y x = true) : x = y := by
  cases x <;> cases y <;> simp_all [leBool]

private lemma leBool_compl_compl (x y : NonOML8) :
    leBool (complFn x) (complFn y) = leBool y x := by
  cases x <;> cases y <;> rfl

private lemma complFn_complFn (x : NonOML8) : complFn (complFn x) = x := by
  cases x <;> rfl

private lemma supFn_e0_left (y : NonOML8) : supFn .e0 y = y := by
  cases y <;> rfl

private lemma supFn_e0_right (x : NonOML8) : supFn x .e0 = x := by
  cases x <;> rfl

private lemma supFn_idem (x : NonOML8) : supFn x x = x := by
  cases x <;> rfl

private lemma leBool_supFn_left (x y : NonOML8) : leBool x (supFn x y) = true := by
  cases x <;> cases y <;> rfl

private lemma leBool_supFn_right (x y : NonOML8) : leBool y (supFn x y) = true := by
  cases x <;> cases y <;> rfl

private lemma supFn_le_of_le {x y z : NonOML8}
    (hxz : leBool x z = true) (hyz : leBool y z = true) : leBool (supFn x y) z = true := by
  rcases leBool_eq_or hxz with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | rfl
  · rw [supFn_e0_left]; exact hyz
  · rcases leBool_eq_or hyz with rfl | h | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | rfl
    · rw [supFn_e0_right]; exact leBool_refl _
    · rw [h, supFn_idem]; exact leBool_refl _
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl
    · exact leBool_e7 _
  · cases y <;> simp_all [supFn, leBool]
  · cases y <;> simp_all [supFn, leBool]
  · cases y <;> simp_all [supFn, leBool]
  · cases y <;> simp_all [supFn, leBool]
  · exact leBool_e7 (supFn x y)

private lemma infFn_eq_compl_supFn_compl (x y : NonOML8) :
    infFn x y = complFn (supFn (complFn x) (complFn y)) := by
  cases x <;> cases y <;> rfl

private lemma leBool_infFn_left (x y : NonOML8) : leBool (infFn x y) x = true := by
  rw [infFn_eq_compl_supFn_compl]
  conv_lhs => arg 2; rw [← complFn_complFn x]
  rw [leBool_compl_compl]
  exact leBool_supFn_left (complFn x) (complFn y)

private lemma leBool_infFn_right (x y : NonOML8) : leBool (infFn x y) y = true := by
  rw [infFn_eq_compl_supFn_compl]
  conv_lhs => arg 2; rw [← complFn_complFn y]
  rw [leBool_compl_compl]
  exact leBool_supFn_right (complFn x) (complFn y)

private lemma le_infFn_of_le {x y z : NonOML8}
    (hzx : leBool z x = true) (hzy : leBool z y = true) : leBool z (infFn x y) = true := by
  rw [infFn_eq_compl_supFn_compl]
  conv_lhs => arg 1; rw [← complFn_complFn z]
  rw [leBool_compl_compl]
  exact supFn_le_of_le ((leBool_compl_compl x z).symm ▸ hzx)
    ((leBool_compl_compl y z).symm ▸ hzy)

/-- `NonOML8` forms an ortholattice under `leBool`, `supFn`, `infFn`, and `complFn`. -/
instance instOrtholattice : Ortholattice NonOML8 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup := supFn
  inf := infFn
  top := .e7
  bot := .e0
  compl := complFn
  le_refl x := by exact leBool_refl x
  le_trans _ _ _ hxy hyz := by exact leBool_trans hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hxy hyx := by exact leBool_antisymm hxy hyx
  le_sup_left x y := by exact leBool_supFn_left x y
  le_sup_right x y := by exact leBool_supFn_right x y
  sup_le _ _ _ hxz hyz := by exact supFn_le_of_le hxz hyz
  inf_le_left x y := by exact leBool_infFn_left x y
  inf_le_right x y := by exact leBool_infFn_right x y
  le_inf _ _ _ hzx hzy := by exact le_infFn_of_le hzx hzy
  le_top x := by exact leBool_e7 x
  bot_le x := by exact leBool_e0 x
  compl_compl x := by exact complFn_complFn x
  compl_anti {x y} h := by exact (leBool_compl_compl y x).symm ▸ h
  inf_compl_eq_bot x := by cases x <;> rfl
  sup_compl_eq_top x := by cases x <;> rfl

/-- Definitional equality characterizing `≤` on `NonOML8` via `NonOML8.leBool`. -/
lemma le_def (x y : NonOML8) : (x ≤ y) = (leBool x y = true) := rfl

/-- Order characterization on `NonOML8` via `NonOML8.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : NonOML8} : x ≤ y ↔ leBool x y = true := Iff.rfl

end NonOML8

/-- `NonOML8` fails Husimi's orthomodular law (`e1 ≤ e5` with
`e1 ⊔ (e5 ⊓ e1ᶜ) = e1 ≠ e5`). -/
theorem not_orthomodular_nonOML8 :
    ¬ ∀ ⦃x y : NonOML8⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  intro hom
  have h15 : NonOML8.e1 ≤ NonOML8.e5 := rfl
  have heq : NonOML8.e5 = NonOML8.e1 ⊔ (NonOML8.e5 ⊓ NonOML8.e1ᶜ) := hom h15
  nomatch heq

/-- Concrete `NonOML8` counterexample showing that in an ortholattice (hence implicative
involutive BE algebra under `uᶜ ⊔ v`) without orthomodularity, `(z, x) Idiv` and
`(z, y) Idiv` can both hold for `(x, y, z) = (e4, e6, e5)` while `(x, y, z) Idis_1` fails. -/
theorem nonOML8_idiv_witness :
    (NonOML8.e5ᶜ ⊔ (NonOML8.e5ᶜ ⊔ NonOML8.e4)ᶜ = NonOML8.e5ᶜ ⊔ NonOML8.e4ᶜ) ∧
      (NonOML8.e5ᶜ ⊔ (NonOML8.e5ᶜ ⊔ NonOML8.e6)ᶜ = NonOML8.e5ᶜ ⊔ NonOML8.e6ᶜ) ∧
      ((NonOML8.e4ᶜᶜ ⊔ NonOML8.e6)ᶜ ⊔ NonOML8.e5ᶜ)ᶜ ≠
        (NonOML8.e4ᶜ ⊔ NonOML8.e5ᶜ)ᶜ ⊔ (NonOML8.e6ᶜ ⊔ NonOML8.e5ᶜ)ᶜ := by
  decide

/-- Lattice-form version of `nonOML8_idiv_witness` showing that `sasakiProj e5 e4 = e5 ⊓ e4` and
`sasakiProj e5 e6 = e5 ⊓ e6` both hold while `(e4 ⊔ e6) ⊓ e5 ≠ (e4 ⊓ e5) ⊔ (e6 ⊓ e5)`. -/
theorem nonOML8_sasaki_distrib_witness :
    Ortholattice.sasakiProj NonOML8.e5 NonOML8.e4 = NonOML8.e5 ⊓ NonOML8.e4 ∧
      Ortholattice.sasakiProj NonOML8.e5 NonOML8.e6 = NonOML8.e5 ⊓ NonOML8.e6 ∧
      (NonOML8.e4 ⊔ NonOML8.e6) ⊓ NonOML8.e5 ≠
        (NonOML8.e4 ⊓ NonOML8.e5) ⊔ (NonOML8.e6 ⊓ NonOML8.e5) := by
  decide

end Papers.arxiv_2403_16762
