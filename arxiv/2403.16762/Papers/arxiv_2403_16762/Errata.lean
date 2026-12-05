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

public import Papers.arxiv_2403_16762.Applications
public import Papers.arxiv_2403_16762.Center

/-!
# Source Statement Discrepancies, Counterexamples, and Repaired Statements

This module collects compiled-source counterexamples and repaired formulations for the five
statement discrepancies identified in `main.tex`
(`arXiv:2403.16762v1`), all proved under standard Lean axioms.

## Discrepancies documented

1. **Lemma 2.4(3) (`\label{qbe-20-10}`, `main.tex:206, 217`)**: claims that $\le_L$ is an order
   relation on every involutive BE algebra, stating that reflexivity is obvious. In fact,
   transitivity (`leL_trans`) and antisymmetry (`leL_antisymm`) hold unconditionally, whereas
   global reflexivity holds if and only if the algebra satisfies axiom `(iG)` (`leL_refl_iff_iG`).
   The canonical 5-element involutive BE algebra `NonQWInvolutiveBE`
   (`PaperLib.Logic.QuantumAlgebra.BEAlgebra`) refutes reflexivity of $\le_L$
   (`erratum_qbe_20_10_refutation`).
2. **Proposition 3.8(6) (`\label{ioml-50}`, `main.tex:314`)**: states that $x \le_Q y$ and $x \le y$
   imply $x = y$ in an implicative-orthomodular lattice. This fails in every nontrivial involutive
   BE algebra (taking $x = 0$, $y = 1$), in particular in `Bool`
   (`erratum_ioml_50_6_refutation_bool`). The intended statement (used in Proposition 4.18) swaps
   the BE inequality to $y \le x$ (`InvolutiveBEAlgebra.eq_of_leQ_of_le_swap`, packaged as
   `erratum_ioml_50_6_repaired`).
3. **Proposition 4.5 (`\label{dioml-10-05}`, `main.tex:463-465`)**: states that $x\,\mathcal{C}\,y$
   implies $x \Cap y = (x \to y^*)^*$ for every implicative involutive BE algebra, whereas the proof
   uses Proposition 3.8(1). It fails in `BenzeneO6` (`\mathbf{O}_6`) at `(a, bCompl)`
   (`erratum_dioml_10_05_refutation_benzeneO6`) and holds for every `ImplicativeOrthomodularLattice`
   (`ImplicativeOrthomodularLattice.cap_eq_odot_of_commutes`).
4. **Proposition 4.18 (`\label{dioml-110}`, `main.tex:675-677`)**: states that `(z, x) Idiv` and
   `(z, y) Idiv` imply `(x, y, z) Idis_1` for every implicative involutive BE algebra, whereas the
   proof uses Proposition 3.8(6) and Lemma 3.9(2). It fails in `NonOML8` at `(e4, e6, e5)`
   (`erratum_dioml_110_refutation_nonOML8`) and holds for every `ImplicativeOrthomodularLattice`
   (`ImplicativeOrthomodularLattice.idis1_of_idivPair`).
5. **Proposition 5.9(3) (`\label{dioml-190}`, `main.tex:869`)**: states $X^c = X$ for every
   implicative-orthomodular lattice $X$. By definition $X^c = \mathcal{C}(X)$
   (`commutor_univ_eq_center`), so $X^c = X$ fails in any non-Boolean IOML such as
   `ModularM (Fin 2 ⊕ Fin 2)` and `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`
   (`erratum_dioml_190_3_refutation_modularM`, `erratum_dioml_190_3_refutation_closedSubmodule`),
   and holds if and only if $X$ satisfies `(Idiv)`
   (`ImplicativeOrthomodularLattice.commutor_univ_eq_univ_iff`).
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### 1. Reflexivity of $\le_L$ in Involutive BE Algebras (`\label{qbe-20-10}`) -/

section Erratum1LeLRefl

/-- The canonical 5-element involutive BE algebra `NonQWInvolutiveBE` violates reflexivity of
$\le_L$. -/
theorem erratum_qbe_20_10_refutation_nonQWInvolutiveBE :
    ¬ ∀ x : NonQWInvolutiveBE, leL x x :=
  not_leL_refl_nonQWInvolutiveBE

/-- There exists an involutive BE algebra in which $\le_L$ is not reflexive. -/
theorem erratum_qbe_20_10_refutation :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X), ¬ ∀ x : X, leL x x :=
  exists_involutiveBE_not_leL_refl

/-- In an involutive BE algebra, $\le_L$ is reflexive if and only if $(iG)$ holds. -/
theorem erratum_qbe_20_10_repaired_iff {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x : X, leL x x) ↔ ∀ x : X, imp (bCompl x) x = x :=
  leL_refl_iff_iG

end Erratum1LeLRefl

/-! ### 2. Antisymmetry-like Order Identity (`\label{ioml-50}` Clause 6) -/

section Erratum2LeQLeSwap

/-- In any nontrivial involutive BE algebra, taking $x = 0$ and $y = 1$ refutes
`x ≤_Q y → x ≤ y → x = y`. -/
theorem not_forall_leQ_le_eq_of_nontrivial (X : Type*) [InvolutiveBEAlgebra X] [Nontrivial X] :
    ¬ ∀ x y : X, leQ x y → x ≤ y → x = y := by
  intro h
  have h01 : (0 : X) = 1 := h 0 1 (zero_leQ 1) (BoundedBEAlgebra.zero_le 1)
  have hconst : ∀ x : X, x = 1 := fun x ↦ by
    have hx : imp (1 : X) x = 1 := by
      conv_lhs => arg 1; rw [← h01]
      exact BoundedBEAlgebra.zero_imp x
    rwa [BEAlgebra.one_imp] at hx
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  exact huv ((hconst u).trans (hconst v).symm)

/-- Concrete refutation of `x ≤_Q y → x ≤ y → x = y` on the Boolean IOML `Bool`. -/
theorem erratum_ioml_50_6_refutation_bool :
    ¬ ∀ x y : _root_.Bool, leQ x y → x ≤ y → x = y :=
  not_forall_leQ_le_eq_of_nontrivial _root_.Bool

/-- Existential refutation of `x ≤_Q y → x ≤ y → x = y` among implicative-orthomodular
lattices. -/
theorem erratum_ioml_50_6_refutation :
    ∃ (X : Type) (_ : ImplicativeOrthomodularLattice X),
      ¬ ∀ x y : X, leQ x y → x ≤ y → x = y :=
  ⟨_root_.Bool, Bool.instImplicativeOrthomodularLattice, erratum_ioml_50_6_refutation_bool⟩

/-- In any involutive BE algebra, $x \le_Q y$ and $y \le x$ imply $x = y$. -/
theorem erratum_ioml_50_6_repaired {X : Type*} [InvolutiveBEAlgebra X] {x y : X}
    (hq : leQ x y) (hl : y ≤ x) : x = y := by
  rw [leQ_iff, cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one y x).1 hl, one_imp, bCompl_bCompl] at hq
  exact hq

end Erratum2LeQLeSwap

/-! ### 3. Commutativity Meet Formula without `(IOM)` (`\label{dioml-10-05}`) -/

section Erratum3CommutesCap

/-- In `BenzeneO6` ($\mathbf{O}_6$) as an implicative involutive BE algebra, `a` commutes with
`bCompl` whereas `a ∩ bCompl ≠ (a → bCompl^*)^*`. -/
theorem benzeneO6_commutes_and_cap_ne_odot :
    let A := Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6
    @Commutes BenzeneO6 A.toInvolutiveBEAlgebra .a .bCompl ∧
      @cap BenzeneO6 A.toInvolutiveBEAlgebra .a .bCompl ≠
        @bCompl BenzeneO6 A.toBoundedBEAlgebra
          (@imp BenzeneO6 A.toBEAlgebra .a (@bCompl BenzeneO6 A.toBoundedBEAlgebra .bCompl)) := by
  let A := Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6
  have hc : @Commutes BenzeneO6 A.toInvolutiveBEAlgebra .a .bCompl := by
    rw [@commutes_iff BenzeneO6 A.toInvolutiveBEAlgebra,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_imp]
    exact benzeneO6_commutes_cap_ne_witness.1.symm
  have hne :
      @cap BenzeneO6 A.toInvolutiveBEAlgebra .a .bCompl ≠
        @bCompl BenzeneO6 A.toBoundedBEAlgebra
          (@imp BenzeneO6 A.toBEAlgebra .a
            (@bCompl BenzeneO6 A.toBoundedBEAlgebra .bCompl)) := by
    rw [Ortholattice.toImplicativeInvolutiveBEAlgebra_cap,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
      Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl]
    exact benzeneO6_commutes_cap_ne_witness.2
  exact ⟨hc, hne⟩

/-- Concrete refutation of `Commutes x y → cap x y = (x → y^*)^*` on `BenzeneO6`. -/
theorem erratum_dioml_10_05_refutation_benzeneO6 :
    let A := Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6
    ¬ ∀ x y : BenzeneO6,
      @Commutes BenzeneO6 A.toInvolutiveBEAlgebra x y →
        @cap BenzeneO6 A.toInvolutiveBEAlgebra x y =
          @bCompl BenzeneO6 A.toBoundedBEAlgebra
            (@imp BenzeneO6 A.toBEAlgebra x (@bCompl BenzeneO6 A.toBoundedBEAlgebra y)) := by
  intro A h
  have hpair := benzeneO6_commutes_and_cap_ne_odot
  exact hpair.2 (h .a .bCompl hpair.1)

/-- Existential refutation of `Commutes x y → cap x y = (x → y^*)^*` among implicative involutive
BE algebras. -/
theorem erratum_dioml_10_05_refutation :
    ∃ (X : Type) (_ : ImplicativeInvolutiveBEAlgebra X),
      ¬ ∀ x y : X, Commutes x y → cap x y = bCompl (imp x (bCompl y)) :=
  ⟨BenzeneO6, Ortholattice.toImplicativeInvolutiveBEAlgebra BenzeneO6,
    erratum_dioml_10_05_refutation_benzeneO6⟩

/-- In any implicative-orthomodular lattice, $x\,\mathcal{C}\,y$ implies
$x \Cap y = (x \to y^*)^*$. -/
theorem erratum_dioml_10_05_repaired {X : Type*} [ImplicativeOrthomodularLattice X] {x y : X}
    (h : Commutes x y) : cap x y = bCompl (imp x (bCompl y)) :=
  ImplicativeOrthomodularLattice.cap_eq_odot_of_commutes h

end Erratum3CommutesCap

/-! ### 4. Divisibility to Distributivity without `(IOM)` (`\label{dioml-110}`) -/

section Erratum4IdivToIdis

/-- In `NonOML8` as an implicative involutive BE algebra, `(e5, e4) Idiv` and `(e5, e6) Idiv` hold
while `(e4, e6, e5) Idis_1` fails. -/
theorem nonOML8_idiv_and_not_idis1 :
    let A := Ortholattice.toImplicativeInvolutiveBEAlgebra NonOML8
    @IdivPair NonOML8 A.toInvolutiveBEAlgebra .e5 .e4 ∧
      @IdivPair NonOML8 A.toInvolutiveBEAlgebra .e5 .e6 ∧
      ¬ @Idis1 NonOML8 A.toInvolutiveBEAlgebra .e4 .e6 .e5 := by
  intro A
  rw [@idivPair_iff NonOML8 A.toInvolutiveBEAlgebra,
    @idivPair_iff NonOML8 A.toInvolutiveBEAlgebra,
    @idis1_iff NonOML8 A.toInvolutiveBEAlgebra]
  simp only [A, Ortholattice.toImplicativeInvolutiveBEAlgebra_imp,
    Ortholattice.toImplicativeInvolutiveBEAlgebra_bCompl]
  exact nonOML8_idiv_witness

/-- Concrete refutation of `IdivPair z x → IdivPair z y → Idis1 x y z` on `NonOML8`. -/
theorem erratum_dioml_110_refutation_nonOML8 :
    let A := Ortholattice.toImplicativeInvolutiveBEAlgebra NonOML8
    ¬ ∀ x y z : NonOML8,
      @IdivPair NonOML8 A.toInvolutiveBEAlgebra z x →
        @IdivPair NonOML8 A.toInvolutiveBEAlgebra z y →
        @Idis1 NonOML8 A.toInvolutiveBEAlgebra x y z := by
  intro A h
  have hw := nonOML8_idiv_and_not_idis1
  exact hw.2.2 (h .e4 .e6 .e5 hw.1 hw.2.1)

/-- Existential refutation of `IdivPair z x → IdivPair z y → Idis1 x y z` among implicative
involutive BE algebras. -/
theorem erratum_dioml_110_refutation :
    ∃ (X : Type) (_ : ImplicativeInvolutiveBEAlgebra X),
      ¬ ∀ x y z : X, IdivPair z x → IdivPair z y → Idis1 x y z :=
  ⟨NonOML8, Ortholattice.toImplicativeInvolutiveBEAlgebra NonOML8,
    erratum_dioml_110_refutation_nonOML8⟩

/-- In any implicative-orthomodular lattice, `(z, x) Idiv` and `(z, y) Idiv` imply
`(x, y, z) Idis_1`. -/
theorem erratum_dioml_110_repaired {X : Type*} [ImplicativeOrthomodularLattice X] {x y z : X}
    (hx : IdivPair z x) (hy : IdivPair z y) : Idis1 x y z :=
  ImplicativeOrthomodularLattice.idis1_of_idivPair hx hy

end Erratum4IdivToIdis

/-! ### 5. Commutor of the Whole Algebra (`\label{dioml-190}` Clause 3) -/

section Erratum5CommutorUniv

open scoped Papers.arxiv_2403_16762 in
/-- Finite non-Boolean IOML refutation of `X^c = X`: on `ModularM (Fin 2 ⊕ Fin 2)`,
`commutor Set.univ ≠ Set.univ`. -/
theorem erratum_dioml_190_3_refutation_modularM :
    commutor (Set.univ : Set (_root_.ModularM (Fin 2 ⊕ Fin 2))) ≠ Set.univ := by
  intro heq
  have hmem : (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) : _root_.ModularM (Fin 2 ⊕ Fin 2)) ∈
      commutor (Set.univ : Set (_root_.ModularM (Fin 2 ⊕ Fin 2))) := by
    rw [heq]; trivial
  exact not_commutes_modularM_atoms
    (mem_commutor_iff.mp hmem (_root_.ModularM.atom (Sum.inl (1 : Fin 2))) trivial)

open scoped Papers.arxiv_2403_16762 in
/-- Infinite Hilbert-space IOML refutation of `X^c = X`: on
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`, `commutor Set.univ ≠ Set.univ`. -/
theorem erratum_dioml_190_3_refutation_closedSubmodule :
    @commutor (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (ClosedSubmodule.toImplicativeOrthomodularLattice ℝ
        (EuclideanSpace ℝ (Fin 2))).toInvolutiveBEAlgebra Set.univ ≠ Set.univ := by
  intro heq
  rw [ClosedSubmodule.toImplicativeOrthomodularLattice_def] at heq
  have hmem : spanDiag ∈
      @commutor (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (ComplOrthomodularLattice.toImplicativeOrthomodularLattice
          (_root_.ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toInvolutiveBEAlgebra
        Set.univ := by
    rw [heq]; trivial
  exact not_commutes_spanDiag_spanE0
    ((mem_commutor_iff.mp hmem) spanE0 trivial)

open scoped Papers.arxiv_2403_16762 in
/-- Existential refutation of `X^c = X` among implicative-orthomodular lattices. -/
theorem erratum_dioml_190_3_refutation :
    ∃ (X : Type) (_ : ImplicativeOrthomodularLattice X),
      commutor (Set.univ : Set X) ≠ Set.univ :=
  ⟨_root_.ModularM (Fin 2 ⊕ Fin 2), inferInstance, erratum_dioml_190_3_refutation_modularM⟩

/-- In any involutive BE algebra, $X^c = \mathcal{C}(X)$. -/
theorem erratum_dioml_190_3_repaired_eq_center (X : Type*) [InvolutiveBEAlgebra X] :
    commutor (Set.univ : Set X) = center X :=
  commutor_univ_eq_center X

/-- Exact characterization of when $X^c = X$ holds in an IOML: if and only if $X$ satisfies
`(Idiv)` (i.e., $X$ is an implicative-Boolean algebra). -/
theorem erratum_dioml_190_3_repaired_iff {X : Type*} [ImplicativeOrthomodularLattice X] :
    commutor (Set.univ : Set X) = Set.univ ↔ SatisfiesIdiv X :=
  ImplicativeOrthomodularLattice.commutor_univ_eq_univ_iff

end Erratum5CommutorUniv

end Papers.arxiv_2403_16762
