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

public import Papers.arxiv_2403_16762.FoulisHolland
public import PaperLib.Order.Lattice.Orthoposet.Constructions

/-!
# Applications of the Foulis-Holland Theorem for IOMLs

This module formalizes Section 6 (`Applications of Foulis-Holland theorem`, L883–1049) of
`main.tex` (`arXiv:2403.16762v1`) under standard Lean axioms,
together with non-vacuity and intended-domain witnesses for finite and infinite non-distributive
implicative-orthomodular lattices.

## Main declarations

- `ImplicativeInvolutiveBEAlgebra.ioml_iff_bonzio_chajda`,
  `ImplicativeInvolutiveBEAlgebra.bonzio_chajda_ortholattice_iff`: Bonzio–Chajda characterization
  of IOMLs (Theorem 6.1, `\label{dioml-120-10}`, and Remark 6.2, `\label{dioml-120-20}`).
- `ImplicativeOrthomodularLattice.bCompl_imp_cap_bCompl_eq`: Proposition 6.3
  (`\label{dioml-120-30}`), $x^* \to (x \Cap y^*) = x^* \to (x \Cap y)$.
- `not_satisfiesIOM_benzeneO6`, `not_forall_bCompl_imp_cap_bCompl_eq_benzeneO6`,
  `no_embedding_benzeneO6_into_ioml`, `no_embedding_benzeneO6_into_ioml_of_zero_one_imp`:
  non-IOML counterexample `BenzeneO6` (`\mathbb{O}_6`) and its non-embeddability into any IOML
  (Example 6.4, `\label{dioml-120-40}`, and Remark 6.5, `\label{dioml-120-50}`).
- `ImplicativeOrthomodularLattice.imp_cap_bCompl_eq_bCompl_iff`: Proposition 6.6
  (`\label{dioml-120-60}`).
- `ImplicativeOrthomodularLattice.imp_cap_right_fh`, `imp_imp_cap_fh`, `imp_imp_swap_eq`,
  `cup_imp_bCompl_imp_fh`: Foulis-Holland derivations of Proposition 6.7 (`\label{dioml-120-70}`).
- `not_commutes_modularM_atoms`, `commutes_modularM_atom_inl_inr`,
  `isDistributiveTriple_modularM_commuting`, `not_isDistributive_modularM_fin2`: finite
  non-distributive IOML witness on `ModularM (Fin 2 ⊕ Fin 2)` ($MO_2$).
- `spanE0`, `spanE1`, `spanDiag`, `not_commutes_spanDiag_spanE0`, `commutes_spanE0_spanE1`,
  `isDistributiveTriple_spanE0_spanE1`, `not_isDistributive_closedSubmodule_euclideanFin2`:
  infinite Hilbert-space non-distributive IOML witness on
  `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Section 6
(`Applications of Foulis-Holland theorem`, L883–1049):

- `\label{dioml-120-10}` (Theorem 6.1): `ImplicativeInvolutiveBEAlgebra.ioml_iff_bonzio_chajda`.
- `\label{dioml-120-20}` (Remark 6.2):
  `ImplicativeInvolutiveBEAlgebra.bonzio_chajda_ortholattice_iff`.
- `\label{dioml-120-30}` (Proposition 6.3):
  `ImplicativeOrthomodularLattice.bCompl_imp_cap_bCompl_eq`.
- `\label{dioml-120-40}` (Example 6.4): `not_satisfiesIOM_benzeneO6`,
  `not_forall_bCompl_imp_cap_bCompl_eq_benzeneO6`.
- `\label{dioml-120-50}` (Remark 6.5): `no_embedding_benzeneO6_into_ioml`,
  `no_embedding_benzeneO6_into_ioml_of_zero_one_imp`.
- `\label{dioml-120-60}` (Proposition 6.6):
  `ImplicativeOrthomodularLattice.imp_cap_bCompl_eq_bCompl_iff`.
- `\label{dioml-120-70}` (Proposition 6.7): `imp_cap_right_fh`, `imp_imp_cap_fh`,
  `imp_imp_swap_eq`, `cup_imp_bCompl_imp_fh`.
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### Bonzio–Chajda Characterization (Theorem 6.1, Remark 6.2) and Proposition 6.3 -/

section BonzioChajdaAndProp63

namespace ImplicativeOrthomodularLattice

private lemma bonzio_chajda_eq {X : Type*} [ImplicativeOrthomodularLattice X] (x y : X) :
    bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y))) =
      imp (bCompl x) (cap x (bCompl y)) := by
  have hx : Commutes (imp (bCompl x) y) x :=
    Commutes.symm (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_bCompl_imp x y))
  have hy : Commutes (imp (bCompl x) y) (bCompl y) :=
    Commutes.bCompl_right (Commutes.symm
      (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_imp y (bCompl x))))
  have hidis : Idis1 x (bCompl y) (imp (bCompl x) y) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hx hy)).1).1
  rw [idis1_iff] at hidis
  calc
    bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y)))
      = imp (imp x (bCompl (imp (bCompl x) y)))
          (bCompl (imp (bCompl y) (bCompl (imp (bCompl x) y)))) := hidis
    _ = imp (imp (imp (bCompl x) y) (bCompl x)) (bCompl (imp (imp (bCompl x) y) y)) := by
          rw [imp_bCompl_comm x (imp (bCompl x) y), bCompl_imp_bCompl y (imp (bCompl x) y)]
    _ = imp (bCompl x) (bCompl (cup (bCompl x) y)) := by
          rw [ImplicativeBEAlgebra.imp_imp_left (bCompl x) y, ← cup_def]
    _ = imp (bCompl x) (cap x (bCompl y)) := by
          rw [bCompl_cup, bCompl_bCompl]

end ImplicativeOrthomodularLattice

namespace ImplicativeInvolutiveBEAlgebra

/-- Bonzio–Chajda characterization: an implicative involutive BE algebra `X` is an
implicative-orthomodular lattice if and only if
$((x^* \to y^*) \to (x^* \to y)^*)^* = x^* \to (x \Cap y^*)$ for all $x, y \in X$. -/
theorem ioml_iff_bonzio_chajda (X : Type*) [ImplicativeInvolutiveBEAlgebra X] :
    SatisfiesIOM X ↔
      ∀ x y : X,
        bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y))) =
          imp (bCompl x) (cap x (bCompl y)) := by
  constructor
  · intro hiom x y
    let inst : ImplicativeOrthomodularLattice X :=
      { cap_imp_self := satisfiesIOM_iff.mp hiom }
    exact @ImplicativeOrthomodularLattice.bonzio_chajda_eq X inst x y
  · intro hbc
    refine (ioml_tfae_leL X).out 2 1 |>.mp fun x y hxy ↦ ?_
    have hle : leL (bCompl y) (bCompl x) := (leL_iff_bCompl_leL_bCompl x y).1 hxy
    have hy : imp (bCompl x) y = y := by
      simpa only [bCompl_bCompl] using
        ((leL_iff_bCompl_eq_imp_bCompl (bCompl y) (bCompl x)).1 hle).symm
    have hlhs :
        bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y))) = cap x y := by
      rw [hy, ← cap_def]
    have hrhs : imp (bCompl x) (cap x (bCompl y)) = x := by
      rw [cap_eq_bCompl_cup_bCompl, bCompl_bCompl, imp_bCompl_comm, bCompl_bCompl, cup_def, hy,
        BEAlgebra.imp_self, one_imp]
    have heq := hbc x y
    rw [hlhs, hrhs] at heq
    exact (leQ_iff x y).mpr heq.symm

/-- Under `toOrtholattice X`, the Bonzio–Chajda BE identity is equivalent to the ortholattice
identity $x \vee (y' \wedge (x \vee y)) = (x \vee y') \wedge (x \vee y)$. -/
theorem bonzio_chajda_ortholattice_iff (X : Type*) [ImplicativeInvolutiveBEAlgebra X]
    (x y : X) :
    bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y))) =
        imp (bCompl x) (cap x (bCompl y)) ↔
      @Max.max X (toOrtholattice X).toMax x
          (@Min.min X (toOrtholattice X).toMin
            (@Compl.compl X (toOrtholattice X).toCompl y)
            (@Max.max X (toOrtholattice X).toMax x y)) =
        @Min.min X (toOrtholattice X).toMin
          (@Max.max X (toOrtholattice X).toMax x
            (@Compl.compl X (toOrtholattice X).toCompl y))
          (@Max.max X (toOrtholattice X).toMax x y) := by
  simp only [toOrtholattice_sup, toOrtholattice_inf, toOrtholattice_compl,
    oplus_def, odot_def, cap_eq_bCompl_cup_bCompl, bCompl_bCompl, cup_def]
  rw [imp_bCompl_comm (bCompl y) (imp (bCompl x) y), bCompl_bCompl, eq_comm]

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

/-- In every implicative-orthomodular lattice,
$x^* \to (x \Cap y^*) = x^* \to (x \Cap y)$ for all $x, y \in X$. -/
theorem bCompl_imp_cap_bCompl_eq {X : Type*} [ImplicativeOrthomodularLattice X] (x y : X) :
    imp (bCompl x) (cap x (bCompl y)) = imp (bCompl x) (cap x y) := by
  have hx : Commutes (imp (bCompl x) (bCompl y)) x :=
    Commutes.symm
      (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_bCompl_imp x (bCompl y)))
  have hy : Commutes (imp (bCompl x) (bCompl y)) y := by
    have hq := ImplicativeInvolutiveBEAlgebra.commutes_of_leQ
      (leQ_imp (bCompl y) (bCompl x))
    simpa only [bCompl_bCompl] using Commutes.bCompl_right (Commutes.symm hq)
  have hidis : Idis1 x y (imp (bCompl x) (bCompl y)) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hx hy)).1).1
  rw [idis1_iff] at hidis
  have hrhs :
      bCompl (imp (imp (bCompl x) y) (bCompl (imp (bCompl x) (bCompl y)))) =
        imp (bCompl x) (cap x y) := by
    calc
      bCompl (imp (imp (bCompl x) y) (bCompl (imp (bCompl x) (bCompl y))))
        = imp (imp x (bCompl (imp (bCompl x) (bCompl y))))
            (bCompl (imp y (bCompl (imp (bCompl x) (bCompl y))))) := hidis
      _ = imp (imp (imp (bCompl x) (bCompl y)) (bCompl x))
            (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y))) := by
            rw [imp_bCompl_comm x (imp (bCompl x) (bCompl y)),
              imp_bCompl_comm y (imp (bCompl x) (bCompl y))]
      _ = imp (bCompl x) (bCompl (cup (bCompl x) (bCompl y))) := by
            rw [ImplicativeBEAlgebra.imp_imp_left (bCompl x) (bCompl y), ← cup_def]
      _ = imp (bCompl x) (cap x y) := by
            rw [← cap_eq_bCompl_cup_bCompl]
  calc
    imp (bCompl x) (cap x (bCompl y))
      = bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) y))) :=
          (bonzio_chajda_eq x y).symm
    _ = bCompl (imp (imp (bCompl x) y) (bCompl (imp (bCompl x) (bCompl y)))) := by
          rw [imp_bCompl_comm (imp (bCompl x) (bCompl y)) (imp (bCompl x) y)]
    _ = imp (bCompl x) (cap x y) := hrhs

end ImplicativeOrthomodularLattice

end BonzioChajdaAndProp63

/-! ### Example 6.4 (`BenzeneO6`) and Non-Embeddability Remark 6.5 -/

section BenzeneO6Section

/-- Scoped implicative involutive BE algebra structure on the six-element benzene ortholattice
`BenzeneO6` ($\mathbf{O}_6$). -/
@[instance_reducible]
scoped instance instBenzeneO6ImplicativeInvolutiveBEAlgebra :
    ImplicativeInvolutiveBEAlgebra BenzeneO6 :=
  Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6

private lemma instBenzeneO6_eq :
    instBenzeneO6ImplicativeInvolutiveBEAlgebra =
      Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6 := rfl

/-- In `BenzeneO6`, `a ≤_L bCompl` holds whereas `a ≤_Q bCompl` fails. -/
theorem leL_and_not_leQ_benzeneO6 :
    leL BenzeneO6.a BenzeneO6.bCompl ∧ ¬ leQ BenzeneO6.a BenzeneO6.bCompl := by
  have hleL : leL BenzeneO6.a BenzeneO6.bCompl := by
    rw [leL_iff, instBenzeneO6_eq, Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl]
    exact benzeneO6_le_L_not_le_Q_witness.1.symm
  have hnleQ : ¬ leQ BenzeneO6.a BenzeneO6.bCompl := by
    intro hq
    rw [leQ_iff, instBenzeneO6_eq, Ortholattice.toImplicativeInvolutiveBEAlgebra_cap] at hq
    have hcap : (BenzeneO6.a ⊔ BenzeneO6.bComplᶜ) ⊓ BenzeneO6.bCompl = BenzeneO6.bCompl := by
      decide
    rw [hcap] at hq
    exact benzeneO6_le_L_not_le_Q_witness.2.2 hq
  exact ⟨hleL, hnleQ⟩

/-- The six-element implicative involutive BE algebra `BenzeneO6` ($\mathbf{O}_6$) is not an
implicative-orthomodular lattice. -/
theorem not_satisfiesIOM_benzeneO6 : ¬ SatisfiesIOM BenzeneO6 := by
  intro hiom
  have himpl :=
    (ImplicativeInvolutiveBEAlgebra.ioml_tfae_leL BenzeneO6).out 1 2 |>.mp hiom
  exact leL_and_not_leQ_benzeneO6.2 (himpl .a .bCompl leL_and_not_leQ_benzeneO6.1)

/-- `BenzeneO6` violates the identity $x^* \to (x \Cap y^*) = x^* \to (x \Cap y)$ at
`(a, bCompl)`. -/
theorem not_forall_bCompl_imp_cap_bCompl_eq_benzeneO6 :
    ¬ ∀ x y : BenzeneO6, imp (bCompl x) (cap x (bCompl y)) = imp (bCompl x) (cap x y) := by
  intro h
  have h0 := h .a .bCompl
  simp only [Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
    Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
    Ortholattice.toImplicativeInvolutiveBEAlgebra_cap] at h0
  have heq : (BenzeneO6.a : BenzeneO6) = .bCompl := by
    have hlhs : BenzeneO6.aᶜᶜ ⊔ (BenzeneO6.a ⊔ BenzeneO6.bComplᶜᶜ) ⊓ BenzeneO6.bComplᶜ =
        BenzeneO6.a := by decide
    have hrhs : BenzeneO6.aᶜᶜ ⊔ (BenzeneO6.a ⊔ BenzeneO6.bComplᶜ) ⊓ BenzeneO6.bCompl =
        BenzeneO6.bCompl := by decide
    rw [hlhs, hrhs] at h0
    exact h0
  exact benzeneO6_remark_witness.2.2 heq

/-- No implicative-orthomodular lattice contains a subalgebra isomorphic to `BenzeneO6`
($\mathbf{O}_6$): any injective map `f : BenzeneO6 → X` preserving `imp` and `bCompl` yields a
contradiction. -/
theorem no_embedding_benzeneO6_into_ioml {X : Type*} [ImplicativeOrthomodularLattice X]
    (f : BenzeneO6 → X) (hinj : Function.Injective f)
    (himp : ∀ u v : BenzeneO6, f (imp u v) = imp (f u) (f v))
    (hbCompl : ∀ u : BenzeneO6, f (bCompl u) = bCompl (f u)) : False := by
  have hcap (u v : BenzeneO6) : f (cap u v) = cap (f u) (f v) := by
    simp only [cap_def, hbCompl, himp]
  have hid := ImplicativeOrthomodularLattice.bCompl_imp_cap_bCompl_eq (f .a) (f .bCompl)
  rw [← hbCompl .bCompl, ← hcap .a (bCompl .bCompl), ← hbCompl .a, ← himp,
    ← hcap .a .bCompl, ← himp] at hid
  have hlhs : imp (bCompl BenzeneO6.a) (cap BenzeneO6.a (bCompl BenzeneO6.bCompl)) = .a := by
    simp only [Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_cap]
    decide
  have hrhs : imp (bCompl BenzeneO6.a) (cap BenzeneO6.a BenzeneO6.bCompl) = .bCompl := by
    simp only [Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_cap]
    decide
  rw [hlhs, hrhs] at hid
  exact benzeneO6_remark_witness.2.2 (hinj hid)

/-- No injective map `f : BenzeneO6 → X` into an implicative-orthomodular lattice can preserve
`0`, `1`, and `imp`. -/
theorem no_embedding_benzeneO6_into_ioml_of_zero_one_imp {X : Type*}
    [ImplicativeOrthomodularLattice X] (f : BenzeneO6 → X)
    (hinj : Function.Injective f) (hzero : f 0 = 0) (hone : f 1 = 1)
    (himp : ∀ u v : BenzeneO6, f (imp u v) = imp (f u) (f v)) : False := by
  have hbCompl (u : BenzeneO6) : f (bCompl u) = bCompl (f u) := by
    rw [bCompl_def, himp, hzero, ← bCompl_def]
  have hleL_x : leL (f .a) (f .bCompl) := by
    have hleL_o6 := leL_iff.mp leL_and_not_leQ_benzeneO6.1
    rw [leL_iff, ← hbCompl .bCompl, ← himp, ← hbCompl (imp .a (bCompl .bCompl)), ← hleL_o6]
  have hleQ_x : leQ (f .a) (f .bCompl) :=
    ImplicativeOrthomodularLattice.leQ_of_leL hleL_x
  have himp_ba : imp BenzeneO6.bCompl BenzeneO6.a = 1 := by
    simp only [Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_ofNat_one]
    decide
  have hle_x : f .bCompl ≤ f .a := by
    rw [le_iff_imp_eq_one, ← himp, himp_ba, hone]
  have heq : f .a = f .bCompl :=
    InvolutiveBEAlgebra.eq_of_leQ_of_le_swap hleQ_x hle_x
  exact benzeneO6_remark_witness.2.2 (hinj heq)

end BenzeneO6Section

/-! ### Propositions 6.6 and 6.7 -/

section Propositions66And67

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

private lemma bCompl_imp_imp_bCompl_imp_eq (a b : X) :
    bCompl (imp (imp a (bCompl b)) (bCompl (imp a b))) = imp a (cap (bCompl a) (bCompl b)) := by
  have ha : Commutes (imp a b) (bCompl a) := by
    have hq : leQ (bCompl a) (imp a b) := by
      simpa only [bCompl_bCompl] using leQ_bCompl_imp (bCompl a) b
    exact Commutes.symm (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ hq)
  have hb : Commutes (imp a b) (bCompl b) :=
    Commutes.bCompl_right (Commutes.symm
      (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_imp b a)))
  have hidis : Idis1 (bCompl a) (bCompl b) (imp a b) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes ha hb)).1).1
  rw [idis1_iff, bCompl_bCompl] at hidis
  calc
    bCompl (imp (imp a (bCompl b)) (bCompl (imp a b)))
      = imp (imp (bCompl a) (bCompl (imp a b))) (bCompl (imp (bCompl b) (bCompl (imp a b)))) :=
          hidis
    _ = imp (imp (imp a b) a) (bCompl (imp (imp a b) b)) := by
          rw [imp_bCompl_comm (bCompl a) (imp a b), bCompl_bCompl,
            imp_bCompl_comm (bCompl b) (imp a b), bCompl_bCompl]
    _ = imp a (bCompl (cup a b)) := by
          rw [ImplicativeBEAlgebra.imp_imp_left a b, ← cup_def]
    _ = imp a (cap (bCompl a) (bCompl b)) := by
          rw [bCompl_cup]

/-- In every implicative-orthomodular lattice,
$x \to (x^* \Cap y^*) = x^*$ if and only if $y \to (y^* \Cap x^*) = y^*$. -/
theorem imp_cap_bCompl_eq_bCompl_iff (x y : X) :
    imp x (cap (bCompl x) (bCompl y)) = bCompl x ↔
      imp y (cap (bCompl y) (bCompl x)) = bCompl y := by
  rw [← bCompl_imp_imp_bCompl_imp_eq x y, ← bCompl_imp_imp_bCompl_imp_eq y x,
    bCompl_inj, bCompl_inj, eq_comm (a := imp (imp x (bCompl y)) (bCompl (imp x y))),
    eq_comm (a := imp (imp y (bCompl x)) (bCompl (imp y x))), ← commutes_iff, ← commutes_iff]
  exact commutes_comm

/-- Foulis-Holland derivation of $x \to (y \Cap x) = x \to y$. -/
theorem imp_cap_right_fh (x y : X) : imp x (cap y x) = imp x y := by
  have hc₁ : Commutes x (bCompl (imp (bCompl y) (bCompl x))) := by
    have h : Commutes x (imp (bCompl y) (bCompl x)) := by
      simpa only [bCompl_bCompl] using
        Commutes.bCompl_left (ImplicativeInvolutiveBEAlgebra.commutes_imp_right (bCompl x)
          (bCompl y))
    exact Commutes.bCompl_right h
  have hc₂ : Commutes x (bCompl x) := ImplicativeInvolutiveBEAlgebra.commutes_bCompl_right x
  have hidis : Idis1 (bCompl (imp (bCompl y) (bCompl x))) (bCompl x) x :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hc₁ hc₂)).1).1
  rw [idis1_iff, bCompl_bCompl] at hidis
  have heq : bCompl (imp x (cap y x)) = bCompl (imp x y) := by
    calc
      bCompl (imp x (cap y x))
        = bCompl (imp x (bCompl (cup (bCompl y) (bCompl x)))) := by
            rw [cap_eq_bCompl_cup_bCompl]
      _ = bCompl (imp (cup (bCompl y) (bCompl x)) (bCompl x)) := by
            rw [imp_bCompl_comm x (cup (bCompl y) (bCompl x))]
      _ = bCompl (imp (imp (imp (bCompl y) (bCompl x)) (bCompl x)) (bCompl x)) := by
            rw [cup_def (bCompl y) (bCompl x)]
      _ = imp (imp (bCompl (imp (bCompl y) (bCompl x))) (bCompl x))
            (bCompl (imp (bCompl x) (bCompl x))) := hidis
      _ = imp (imp x (imp (bCompl y) (bCompl x))) (bCompl 1) := by
            rw [imp_bCompl_comm (bCompl (imp (bCompl y) (bCompl x))) x, bCompl_bCompl,
              BEAlgebra.imp_self]
      _ = bCompl (imp x (imp x y)) := by
            rw [bCompl_one, ← bCompl_def, bCompl_imp_bCompl]
      _ = bCompl (imp x y) := by
            rw [ImplicativeInvolutiveBEAlgebra.imp_imp_self_left]
  exact bCompl_injective heq

/-- Foulis-Holland derivation of $(x \to y) \to (y \Cap x) = x$. -/
theorem imp_imp_cap_fh (x y : X) : imp (imp x y) (cap y x) = x := by
  have hc₁ : Commutes (imp x y) (bCompl (imp (bCompl y) (bCompl x))) := by
    rw [bCompl_imp_bCompl y x]
    exact ImplicativeInvolutiveBEAlgebra.commutes_bCompl_right (imp x y)
  have hc₂ : Commutes (imp x y) (bCompl x) := by
    have h := ImplicativeInvolutiveBEAlgebra.commutes_imp_right (bCompl x) (bCompl y)
    rw [bCompl_imp_bCompl y x] at h
    exact Commutes.symm h
  have hidis : Idis1 (bCompl (imp (bCompl y) (bCompl x))) (bCompl x) (imp x y) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hc₁ hc₂)).1).1
  rw [idis1_iff, bCompl_bCompl] at hidis
  have heq : bCompl (imp (imp x y) (cap y x)) = bCompl x := by
    calc
      bCompl (imp (imp x y) (cap y x))
        = bCompl (imp (imp x y) (bCompl (cup (bCompl y) (bCompl x)))) := by
            rw [cap_eq_bCompl_cup_bCompl]
      _ = bCompl (imp (cup (bCompl y) (bCompl x)) (bCompl (imp x y))) := by
            rw [imp_bCompl_comm (imp x y) (cup (bCompl y) (bCompl x))]
      _ = bCompl (imp (imp (imp (bCompl y) (bCompl x)) (bCompl x)) (bCompl (imp x y))) := by
            rw [← cup_def]
      _ = imp (imp (bCompl (imp (bCompl y) (bCompl x))) (bCompl (imp x y)))
            (bCompl (imp (bCompl x) (bCompl (imp x y)))) := hidis
      _ = imp (imp (bCompl (imp x y)) (bCompl (imp x y))) (bCompl (imp (imp x y) x)) := by
            rw [bCompl_imp_bCompl y x, imp_bCompl_comm (bCompl x) (imp x y), bCompl_bCompl]
      _ = bCompl x := by
            rw [BEAlgebra.imp_self, one_imp, ImplicativeBEAlgebra.imp_imp_left]
  exact bCompl_injective heq

/-- Implication swap absorption in an implicative-orthomodular lattice:
$(x \to y) \to (y \to x) = y \to x$. -/
theorem imp_imp_swap_eq (x y : X) : imp (imp x y) (imp y x) = imp y x := by
  have hc₁ : Commutes (bCompl (imp (bCompl x) (bCompl y))) (bCompl x) :=
    Commutes.bCompl_right (Commutes.bCompl_left (Commutes.symm
      (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_bCompl_imp x (bCompl y)))))
  have hc₂ : Commutes (bCompl (imp (bCompl x) (bCompl y))) y := by
    have hq := Commutes.bCompl_left (Commutes.symm
      (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_imp (bCompl y) (bCompl x))))
    simpa only [bCompl_bCompl] using Commutes.bCompl_right hq
  have hidis : Idis1 (bCompl x) y (bCompl (imp (bCompl x) (bCompl y))) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hc₁ hc₂)).1).1
  rw [idis1_iff, bCompl_bCompl, bCompl_bCompl] at hidis
  have heq : bCompl (imp (imp x y) (imp y x)) = bCompl (imp y x) := by
    calc
      bCompl (imp (imp x y) (imp y x))
        = bCompl (imp (imp x y) (imp (bCompl x) (bCompl y))) := by
            rw [bCompl_imp_bCompl x y]
      _ = imp (imp (bCompl x) (imp (bCompl x) (bCompl y)))
            (bCompl (imp y (imp (bCompl x) (bCompl y)))) := hidis
      _ = imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) (imp y (bCompl y)))) := by
            rw [ImplicativeInvolutiveBEAlgebra.imp_imp_self_left,
              imp_left_comm y (bCompl x) (bCompl y)]
      _ = imp (imp (bCompl x) (bCompl y)) (bCompl (imp (bCompl x) (bCompl y))) := by
            rw [ImplicativeInvolutiveBEAlgebra.imp_bCompl_self]
      _ = bCompl (imp (bCompl x) (bCompl y)) :=
            ImplicativeInvolutiveBEAlgebra.imp_bCompl_self _
      _ = bCompl (imp y x) := by rw [bCompl_imp_bCompl x y]
  exact bCompl_injective heq

/-- Foulis-Holland derivation of $(x \Cup y) \to (x \to y)^* = y^*$. -/
theorem cup_imp_bCompl_imp_fh (x y : X) : imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  have hc₁ : Commutes (imp x y) (bCompl (imp x y)) :=
    ImplicativeInvolutiveBEAlgebra.commutes_bCompl_right (imp x y)
  have hc₂ : Commutes (imp x y) y :=
    Commutes.symm (ImplicativeInvolutiveBEAlgebra.commutes_of_leQ (leQ_imp y x))
  have hidis : Idis1 (bCompl (imp x y)) y (imp x y) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp (foulis_holland_of_commutes hc₁ hc₂)).1).1
  rw [idis1_iff, bCompl_bCompl] at hidis
  have heq : bCompl (imp (cup x y) (bCompl (imp x y))) = bCompl (bCompl y) := by
    calc
      bCompl (imp (cup x y) (bCompl (imp x y)))
        = bCompl (imp (imp (imp x y) y) (bCompl (imp x y))) := by rw [← cup_def]
      _ = imp (imp (bCompl (imp x y)) (bCompl (imp x y))) (bCompl (imp y (bCompl (imp x y)))) :=
            hidis
      _ = bCompl (imp (imp (bCompl y) (bCompl x)) (bCompl y)) := by
            rw [BEAlgebra.imp_self, one_imp, imp_bCompl_comm y (imp x y),
              ← bCompl_imp_bCompl y x]
      _ = bCompl (bCompl y) := by
            rw [ImplicativeBEAlgebra.imp_imp_left (bCompl y) (bCompl x)]
  exact bCompl_injective heq

end ImplicativeOrthomodularLattice

end Propositions66And67

/-! ### Non-Vacuity and Intended-Domain Non-Distributive IOML Witnesses -/

section NonVacuityWitnesses

section ModularMWitness

/-- Scoped implicative-orthomodular lattice instance on the horizontal sum `ModularM (κ ⊕ κ)`. -/
@[instance_reducible]
noncomputable scoped instance instModularMSumImplicativeOrthomodularLattice {κ : Type*} :
    ImplicativeOrthomodularLattice (_root_.ModularM (κ ⊕ κ)) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice (_root_.ModularM (κ ⊕ κ))

private lemma instModularMSum_toInvolutiveBEAlgebra {κ : Type*} :
    (instModularMSumImplicativeOrthomodularLattice (κ := κ)).toInvolutiveBEAlgebra =
      (Ortholattice.toImplicativeInvolutiveBEAlgebra
        (_root_.ModularM (κ ⊕ κ))).toInvolutiveBEAlgebra :=
  congrArg (fun A : ImplicativeInvolutiveBEAlgebra (_root_.ModularM (κ ⊕ κ)) ↦
      A.toInvolutiveBEAlgebra)
    (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
      (_root_.ModularM (κ ⊕ κ)))

private lemma modularM_compl_atom_inl (i : Fin 2) :
    (_root_.ModularM.atom (Sum.inl i) : _root_.ModularM (Fin 2 ⊕ Fin 2))ᶜ =
      _root_.ModularM.atom (Sum.inr i) :=
  rfl

private lemma modularM_compl_atom_inr (i : Fin 2) :
    (_root_.ModularM.atom (Sum.inr i) : _root_.ModularM (Fin 2 ⊕ Fin 2))ᶜ =
      _root_.ModularM.atom (Sum.inl i) :=
  rfl

/-- Concrete non-commuting atoms in the finite non-distributive IOML `ModularM (Fin 2 ⊕ Fin 2)`
($MO_2$). -/
theorem not_commutes_modularM_atoms :
    ¬ Commutes (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2))
        (_root_.ModularM.atom (Sum.inl (1 : Fin 2))) := by
  have hco :=
    Ortholattice.toImplicativeInvolutiveBEAlgebra_commutes_iff
      (_root_.ModularM (Fin 2 ⊕ Fin 2))
      (_root_.ModularM.atom (Sum.inl (0 : Fin 2)))
      (_root_.ModularM.atom (Sum.inl (1 : Fin 2)))
  change ¬ @Commutes (_root_.ModularM (Fin 2 ⊕ Fin 2))
    (instModularMSumImplicativeOrthomodularLattice (κ := Fin 2)).toInvolutiveBEAlgebra _ _
  rw [instModularMSum_toInvolutiveBEAlgebra, hco, _root_.Ortholattice.commutes_iff,
    modularM_compl_atom_inl]
  have h01 : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1 := by decide
  rw [_root_.ModularM.atom_inf_atom_of_ne h01,
    _root_.ModularM.atom_inf_atom_of_ne Sum.inl_ne_inr, _root_.ModularM.bot_sup]
  intro hbot
  nomatch hbot

/-- Orthogonal complementary atoms `atom (.inl 0)` and `atom (.inr 0)` commute in
`ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem commutes_modularM_atom_inl_inr :
    Commutes (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2))
      (_root_.ModularM.atom (Sum.inr (0 : Fin 2))) := by
  have hb :
      bCompl (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2)) =
        _root_.ModularM.atom (Sum.inr (0 : Fin 2)) := by
    rw [congrArg (fun A : InvolutiveBEAlgebra _ ↦ A.toBoundedBEAlgebra)
        (instModularMSum_toInvolutiveBEAlgebra (κ := Fin 2)),
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl, modularM_compl_atom_inl]
  rw [← hb]
  exact ImplicativeInvolutiveBEAlgebra.commutes_bCompl_right _

/-- Non-trivial commuting triple of atoms in `ModularM (Fin 2 ⊕ Fin 2)` satisfying Foulis-Holland
distributivity. -/
theorem isDistributiveTriple_modularM_commuting :
    IsDistributiveTriple
      (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2))
      (_root_.ModularM.atom (Sum.inr (0 : Fin 2)))
      (_root_.ModularM.atom (Sum.inl (0 : Fin 2))) :=
  ImplicativeOrthomodularLattice.foulis_holland
    (Or.inl ⟨commutes_modularM_atom_inl_inr, ImplicativeInvolutiveBEAlgebra.commutes_self _⟩)

/-- `ModularM (Fin 2 ⊕ Fin 2)` ($MO_2$) is a finite non-distributive implicative-orthomodular
lattice. -/
theorem not_isDistributive_modularM_fin2 :
    ¬ IsDistributive (_root_.ModularM (Fin 2 ⊕ Fin 2)) := by
  intro hdist
  have h1 :
      Idis1 (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2))
        (_root_.ModularM.atom (Sum.inr (0 : Fin 2)))
        (_root_.ModularM.atom (Sum.inl (1 : Fin 2))) :=
    (idis_iff.mp (isDistributiveTriple_iff.mp ((isDistributive_iff.mp hdist) _ _ _)).1).1
  rw [idis1_iff] at h1
  change @bCompl _ (instModularMSumImplicativeOrthomodularLattice (κ := Fin 2)).toBoundedBEAlgebra
      _ = _ at h1
  rw [instModularMSum_toInvolutiveBEAlgebra] at h1
  have h01r : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1 := by decide
  simp only [Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
    Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
    modularM_compl_atom_inl, modularM_compl_atom_inr,
    _root_.ModularM.atom_sup_atom_of_ne Sum.inl_ne_inr,
    _root_.ModularM.atom_sup_atom_of_ne h01r] at h1
  nomatch h1

end ModularMWitness

section HilbertWitness

/-- Scoped implicative-orthomodular lattice instance on `ClosedSubmodule 𝕜 E` obtained from its
canonical `ComplOrthomodularLattice` structure. -/
@[instance_reducible]
scoped instance instClosedSubmoduleImplicativeOrthomodularLattice
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ImplicativeOrthomodularLattice (_root_.ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice (_root_.ClosedSubmodule 𝕜 E)

private lemma instClosedSubmodule_eq
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    (instClosedSubmoduleImplicativeOrthomodularLattice (𝕜 := 𝕜) (E := E)).toInvolutiveBEAlgebra =
      (Ortholattice.toImplicativeInvolutiveBEAlgebra
        (_root_.ClosedSubmodule 𝕜 E)).toInvolutiveBEAlgebra :=
  congrArg (fun A : ImplicativeInvolutiveBEAlgebra (_root_.ClosedSubmodule 𝕜 E) ↦
      A.toInvolutiveBEAlgebra)
    (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toImplicativeInvolutiveBEAlgebra
      (_root_.ClosedSubmodule 𝕜 E))

/-- First canonical 1D closed subspace `span {e₀}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def spanE0 : _root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  toSubmodule := ℝ ∙ EuclideanSpace.single 0 1
  isClosed' := (ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)).isClosed_of_finiteDimensional

/-- Second canonical 1D closed subspace `span {e₁}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def spanE1 : _root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  toSubmodule := ℝ ∙ EuclideanSpace.single 1 1
  isClosed' := (ℝ ∙ EuclideanSpace.single 1 (1 : ℝ)).isClosed_of_finiteDimensional

/-- Diagonal 1D closed subspace `span {e₀ + e₁}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def spanDiag : _root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  toSubmodule := ℝ ∙ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  isClosed' :=
    Submodule.isClosed_of_finiteDimensional
      (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1))

/-- Underlying submodule of `spanE0`. -/
lemma toSubmodule_spanE0 : spanE0.toSubmodule = ℝ ∙ EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- Underlying submodule of `spanE1`. -/
lemma toSubmodule_spanE1 : spanE1.toSubmodule = ℝ ∙ EuclideanSpace.single 1 (1 : ℝ) := by
  rfl

/-- Underlying submodule of `spanDiag`. -/
lemma toSubmodule_spanDiag :
    spanDiag.toSubmodule = ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1) := by
  rfl

/-- Membership characterization for `spanE0`. -/
@[simp]
lemma mem_spanE0_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ spanE0 ↔ ∃ c : ℝ, c • EuclideanSpace.single 0 (1 : ℝ) = w :=
  Submodule.mem_span_singleton

/-- Membership characterization for `spanE1`. -/
@[simp]
lemma mem_spanE1_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ spanE1 ↔ ∃ c : ℝ, c • EuclideanSpace.single 1 (1 : ℝ) = w :=
  Submodule.mem_span_singleton

/-- Membership characterization for `spanDiag`. -/
@[simp]
lemma mem_spanDiag_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ spanDiag ↔
      ∃ c : ℝ, c • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 1) = w :=
  Submodule.mem_span_singleton

private lemma inner_single_eq (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)) i j

private lemma inner_single_zero_zero :
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  rw [inner_single_eq]; split_ifs with h <;> [rfl; exact absurd rfl h]

private lemma inner_single_one_one :
    inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
  rw [inner_single_eq]; split_ifs with h <;> [rfl; exact absurd rfl h]

private lemma inner_single_zero_one :
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  rw [inner_single_eq]; split_ifs with h <;> [exact absurd h (by decide); rfl]

private lemma inner_single_one_zero :
    inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
  rw [inner_single_eq]; split_ifs with h <;> [exact absurd h (by decide); rfl]

private lemma diag_vec_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h0
  have hin : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) = 0 := by
    rw [h0, inner_zero_right]
  rw [inner_add_right, inner_single_zero_zero, inner_single_zero_one, add_zero] at hin
  exact one_ne_zero hin

/-- Non-commutativity of the 1D closed subspaces `span {e₀ + e₁}` and `span {e₀}` in
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_commutes_spanDiag_spanE0 : ¬ Commutes spanDiag spanE0 := by
  have hco :=
    Ortholattice.toImplicativeInvolutiveBEAlgebra_commutes_iff
      (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) spanDiag spanE0
  change ¬ @Commutes (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (instClosedSubmoduleImplicativeOrthomodularLattice (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2))).toInvolutiveBEAlgebra spanDiag spanE0
  rw [instClosedSubmodule_eq, hco, _root_.Ortholattice.commutes_iff]
  have hinf1 : spanDiag ⊓ spanE0 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases (mem_spanDiag_iff v).mp hv.1 with ⟨c, rfl⟩
    rcases (mem_spanE0_iff _).mp hv.2 with ⟨d, hd⟩
    have hc1 : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (c • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = c := by
      rw [inner_smul_right, inner_add_right, inner_single_one_zero, inner_single_one_one,
        zero_add, mul_one]
    have hc2 : inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (c • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = 0 := by
      rw [← hd, inner_smul_right, inner_single_one_zero, mul_zero]
    have hc : c = 0 := hc1.symm.trans hc2
    simp [hc]
  have hinf2 : spanDiag ⊓ spanE0ᶜ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases (mem_spanDiag_iff v).mp hv.1 with ⟨c, rfl⟩
    have hv0 : inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (c • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) = 0 :=
      (_root_.ClosedSubmodule.mem_compl_iff.mp hv.2) _
        ((mem_spanE0_iff _).mpr ⟨1, one_smul ℝ _⟩)
    rw [inner_smul_right, inner_add_right, inner_single_zero_zero, inner_single_zero_one,
      add_zero, mul_one] at hv0
    simp [hv0]
  rw [hinf1, hinf2, bot_sup_eq]
  intro heq
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1 ∈
      (⊥ : _root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← heq]
    exact (mem_spanDiag_iff _).mpr ⟨1, one_smul ℝ _⟩
  exact diag_vec_ne_zero (_root_.ClosedSubmodule.mem_bot.mp hmem)

/-- Orthogonality implies commutativity for the 1D closed subspaces `span {e₀}` and `span {e₁}`
in `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem commutes_spanE0_spanE1 : Commutes spanE0 spanE1 := by
  have hle : spanE0.toSubmodule ≤ spanE1ᶜ.toSubmodule := by
    intro v hv
    change v ∈ spanE1ᶜ
    rw [_root_.ClosedSubmodule.mem_compl_iff]
    intro u hu
    rcases (mem_spanE1_iff u).mp hu with ⟨d, rfl⟩
    rcases (mem_spanE0_iff v).mp hv with ⟨c, rfl⟩
    rw [inner_smul_left, inner_smul_right, inner_single_one_zero, mul_zero, mul_zero]
  have hleL : leL spanE0 (bCompl spanE1) := by
    change @leL (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (instClosedSubmoduleImplicativeOrthomodularLattice (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin 2))).toInvolutiveBEAlgebra
        spanE0 (@bCompl (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (instClosedSubmoduleImplicativeOrthomodularLattice (𝕜 := ℝ)
            (E := EuclideanSpace ℝ (Fin 2))).toBoundedBEAlgebra spanE1)
    rw [instClosedSubmodule_eq,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_leL_iff,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl]
    exact hle
  exact ImplicativeInvolutiveBEAlgebra.commutes_of_leL_bCompl hleL

/-- Foulis-Holland distributive triple for the orthogonal 1D closed subspaces `span {e₀}` and
`span {e₁}` in `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem isDistributiveTriple_spanE0_spanE1 : IsDistributiveTriple spanE0 spanE1 spanE0 :=
  ImplicativeOrthomodularLattice.foulis_holland
    (Or.inl ⟨commutes_spanE0_spanE1, ImplicativeInvolutiveBEAlgebra.commutes_self spanE0⟩)

/-- Infinite Hilbert-space witness: the implicative-orthomodular lattice
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` is not distributive. -/
theorem not_isDistributive_closedSubmodule_euclideanFin2 :
    ¬ IsDistributive (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro hdist
  obtain ⟨A, B, C, hne⟩ := _root_.ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2
  have hidis : Idis1 B C A :=
    (idis_iff.mp (isDistributiveTriple_iff.mp ((isDistributive_iff.mp hdist) B C A)).1).1
  have hidis' :
      @Idis1 (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (Ortholattice.toImplicativeInvolutiveBEAlgebra
          (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toInvolutiveBEAlgebra B C A := by
    change @Idis1 (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (instClosedSubmoduleImplicativeOrthomodularLattice (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2))).toInvolutiveBEAlgebra B C A at hidis
    rwa [instClosedSubmodule_eq] at hidis
  have hlat :
      @ImplicativeInvolutiveBEAlgebra.toOrtholattice
          (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (Ortholattice.toImplicativeInvolutiveBEAlgebra
            (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) =
        _root_.ClosedSubmodule.instOrthomodularLattice.toOrtholattice := by
    have h := (ImplicativeInvolutiveBEAlgebra.equivOrtholattice
      (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).right_inv
      _root_.ClosedSubmodule.instOrthomodularLattice.toOrtholattice
    change (ImplicativeInvolutiveBEAlgebra.equivOrtholattice _)
      ((ImplicativeInvolutiveBEAlgebra.equivOrtholattice _).symm _) = _ at h
    rwa [ImplicativeInvolutiveBEAlgebra.equivOrtholattice_apply,
      ImplicativeInvolutiveBEAlgebra.equivOrtholattice_symm_apply] at h
  have hdistBC := (@ImplicativeInvolutiveBEAlgebra.toOrtholattice_idis1_iff
    (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (Ortholattice.toImplicativeInvolutiveBEAlgebra
      (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) B C A).mp hidis'
  rw [hlat] at hdistBC
  apply hne
  rw [inf_comm A (B ⊔ C), inf_comm A B, inf_comm A C]
  exact hdistBC

end HilbertWitness

end NonVacuityWitnesses

end Papers.arxiv_2403_16762
