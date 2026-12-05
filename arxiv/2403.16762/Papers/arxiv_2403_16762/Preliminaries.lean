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

public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import Papers.arxiv_2403_16762.FiniteModels

/-!
# Preliminaries on BE Algebras and Involutive BE Algebras

This module formalizes the Section 2 preliminaries of
`main.tex` (`arXiv:2403.16762v1`) under standard Lean axioms,
building directly on `PaperLib.Logic.QuantumAlgebra.BEAlgebra`,
`PaperLib.Logic.QuantumAlgebra.QuantumWajsberg`, and `Papers.«arxiv-2403.16762».FiniteModels`.

## Main declarations

- `Papers.«arxiv-2403.16762».leL`, `leL_def`, `leL_iff`, `leL_iff_bCompl_eq_imp_bCompl`,
  `leL_iff_imp_bCompl_eq`, `leL_iff_odot_eq`, `instDecidableLeL`, `zero_leL`, `leL_one`,
  `Bool.leL_iff`: the order-like relation $x \le_L y \iff x = (x \to y^*)^*$ in an involutive
  BE algebra, its equivalent formulations, bounds, decidability, and evaluation on `Bool`.
- `Papers.«arxiv-2403.16762».bCompl_imp_bCompl_imp_comm`: the four-variable implication exchange
  identity $(x_1 \to y_1^*)^* \to (x_2 \to y_2^*) = (x_1 \to x_2^*)^* \to (y_1 \to y_2^*)$.
- `Papers.«arxiv-2403.16762».not_le_transitive_nonQWInvolutiveBE`,
  `not_le_antisymm_nonQWInvolutiveBE`, `not_forall_le_transitive`,
  `not_forall_le_antisymm`: witnesses on `NonQWInvolutiveBE` showing that the BE relation $\le$
  is neither transitive nor antisymmetric in general involutive BE algebras.
- `Papers.«arxiv-2403.16762».le_of_leL`, `leL_antisymm`, `leL_trans`,
  `leL_self_iff_imp_bCompl`, `leL_bCompl_self_iff_iG`, `leL_refl_iff_iG`,
  `leL_refl_iff_imp_bCompl`, `leLPartialOrder_of_iG`, `leL_odot_of_leL`, `leL_odot_of_leL'`:
  properties of $\le_L$, characterization of reflexivity via `(iG)`, the induced `PartialOrder`
  under `(iG)`, and compatibility with $\odot$.
- `Papers.«arxiv-2403.16762».not_leL_c_c_nonQWInvolutiveBE`,
  `not_leL_nonQWInvolutiveBE`, `not_leL_refl_nonQWInvolutiveBE`,
  `exists_involutiveBE_not_leL_refl`:
  counterexamples in `NonQWInvolutiveBE` witnessing the failure of $\le_L$-reflexivity without
  `(iG)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Section 2
(`Preliminaries`, L141–231):

- BE algebras, bounded BE algebras, involutive BE algebras, $\Cup$, $\Cap$, $\le_Q$, and
  `\label{qbe-10}` (Lemma 2.1): directly from `PaperLib.Logic.QuantumAlgebra.BEAlgebra`
  (`BEAlgebra`, `BoundedBEAlgebra`, `InvolutiveBEAlgebra`, `BEAlgebra.cup`,
  `InvolutiveBEAlgebra.cap`, `InvolutiveBEAlgebra.leQ`, `BEAlgebra.imp_imp_self`,
  `BEAlgebra.le_cup`, `BoundedBEAlgebra.imp_bCompl_comm`, `BoundedBEAlgebra.le_bCompl_bCompl`,
  `InvolutiveBEAlgebra.bCompl_imp_comm`, `InvolutiveBEAlgebra.bCompl_imp_bCompl`,
  `InvolutiveBEAlgebra.bCompl_imp_imp`, `InvolutiveBEAlgebra.imp_imp_eq_bCompl_imp_bCompl_imp`,
  `InvolutiveBEAlgebra.bCompl_imp_self_eq`).
- Relation $\le_L$ and characterization $x \le_L y \iff x^* = y \to x^*$: `leL`, `leL_def`,
  `leL_iff`, `leL_iff_bCompl_eq_imp_bCompl`, `leL_iff_imp_bCompl_eq`, `leL_iff_odot_eq`.
- `\label{qbe-10-10}` (Lemma 2.2): `bCompl_imp_bCompl_imp_comm`.
- `\label{qbe-20}` (Proposition 2.3): directly from `PaperLib.Logic.QuantumAlgebra.BEAlgebra`
  (`InvolutiveBEAlgebra.leQ_imp_cap_comm_and_cup`, `InvolutiveBEAlgebra.leQ_refl`,
  `InvolutiveBEAlgebra.leQ_antisymm`, `InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl`,
  `InvolutiveBEAlgebra.cup_eq_bCompl_cap_bCompl`, `InvolutiveBEAlgebra.le_of_leQ`,
  `InvolutiveBEAlgebra.eq_of_leQ_of_imp_eq`, `InvolutiveBEAlgebra.imp_odot_cup`).
- `\label{qbe-20-10}` (Lemma 2.4):
  - Clause (1): `not_le_transitive_nonQWInvolutiveBE`, `not_le_antisymm_nonQWInvolutiveBE`,
    `not_forall_le_transitive`, `not_forall_le_antisymm`.
  - Clause (2): `le_of_leL`.
  - Clause (3): `leL_antisymm`, `leL_trans`, `leL_refl_iff_iG`, `leLPartialOrder_of_iG`,
    `not_leL_c_c_nonQWInvolutiveBE`, `not_leL_nonQWInvolutiveBE`,
    `not_leL_refl_nonQWInvolutiveBE`, `exists_involutiveBE_not_leL_refl`.
  - Clause (4): `leL_odot_of_leL`, `leL_odot_of_leL'`.
- Quantum-Wajsberg algebras and `(QW)` $\iff$ `(QW1) ∧ (QW2)`: directly from
  `PaperLib.Logic.QuantumAlgebra.QuantumWajsberg` (`QuantumWajsbergAlgebra`,
  `InvolutiveBEAlgebra.SatisfiesQW1`, `InvolutiveBEAlgebra.SatisfiesQW2`,
  `InvolutiveBEAlgebra.qw_iff_satisfiesQW1_and_satisfiesQW2`).
-/

public section

namespace Papers.arxiv_2403_16762

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

section RelationLeL

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- The derived relation $x \le_L y$ in an involutive BE algebra, defined by
$x = (x \to y^*)^*$. -/
@[expose] def leL (x y : X) : Prop :=
  x = bCompl (imp x (bCompl y))

/-- Definitional equality unfolding `leL`. -/
lemma leL_def (x y : X) : leL x y = (x = bCompl (imp x (bCompl y))) :=
  rfl

/-- Characterization of `leL` by its defining equation. -/
@[grind =]
lemma leL_iff {x y : X} : leL x y ↔ x = bCompl (imp x (bCompl y)) :=
  Iff.rfl

/-- Characterization $x \le_L y \iff x \to y^* = x^*$. -/
lemma leL_iff_imp_bCompl_eq (x y : X) : leL x y ↔ imp x (bCompl y) = bCompl x := by
  rw [leL_iff]
  constructor
  · intro h
    conv_rhs => rw [h]
    rw [bCompl_bCompl]
  · intro h
    rw [h, bCompl_bCompl]

/-- Characterization $x \le_L y \iff x^* = y \to x^*$. -/
lemma leL_iff_bCompl_eq_imp_bCompl (x y : X) : leL x y ↔ bCompl x = imp y (bCompl x) := by
  rw [leL_iff_imp_bCompl_eq, imp_bCompl_comm, eq_comm]

/-- Characterization $x \le_L y \iff x \odot y = x$. -/
lemma leL_iff_odot_eq (x y : X) : leL x y ↔ odot x y = x := by
  rw [leL_iff, odot_def, eq_comm]

/-- Decidability of `leL` whenever equality on `X` is decidable. -/
instance instDecidableLeL [DecidableEq X] (x y : X) : Decidable (leL x y) :=
  inferInstanceAs (Decidable (x = bCompl (imp x (bCompl y))))

/-- Bottom element law for $\le_L$: $0 \le_L x$. -/
@[simp]
lemma zero_leL (x : X) : leL (0 : X) x := by
  rw [leL_iff_odot_eq, zero_odot]

/-- Top element law for $\le_L$: $x \le_L 1$. -/
@[simp]
lemma leL_one (x : X) : leL x (1 : X) := by
  rw [leL_iff_odot_eq, odot_one]

end RelationLeL

namespace Bool

/-- Evaluation of `leL` on `Bool`, where `leL a b` coincides with the standard Boolean order
`a ≤ b`. -/
@[simp]
lemma leL_iff (a b : Bool) : leL a b ↔ a ≤ b := by
  rw [Papers.arxiv_2403_16762.leL_iff]
  simp only [Bool.bCompl_eq, Bool.imp_eq]
  cases a <;> cases b <;> decide

end Bool

section ExchangeIdentity

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Four-variable implication exchange identity in an involutive BE algebra:
$(x_1 \to y_1^*)^* \to (x_2 \to y_2^*) = (x_1 \to x_2^*)^* \to (y_1 \to y_2^*)$. -/
theorem bCompl_imp_bCompl_imp_comm (x₁ x₂ y₁ y₂ : X) :
    imp (bCompl (imp x₁ (bCompl y₁))) (imp x₂ (bCompl y₂)) =
      imp (bCompl (imp x₁ (bCompl x₂))) (imp y₁ (bCompl y₂)) := by
  rw [← imp_imp_eq_bCompl_imp_bCompl_imp, imp_left_comm y₁ x₂,
    imp_imp_eq_bCompl_imp_bCompl_imp]

end ExchangeIdentity

section OrderProperties

private theorem nonQW_structure :
    (NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≤ .c ∧
      (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≤ .c ∧
      (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≤ .b ∧
      ¬ ((NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≤ .b) ∧
      bCompl NonQWInvolutiveBE.c = .c := by
  have hall (x : NonQWInvolutiveBE) : x = 0 ∨ x = 1 ∨ x = .a ∨ x = .b ∨ x = .c := by
    cases x <;> simp [show (0 : NonQWInvolutiveBE) = .zero from rfl,
      show (1 : NonQWInvolutiveBE) = .one from rfl]
  have ha0 : (NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≠ 0 := by decide
  have ha1 : (NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≠ 1 := by decide
  have hb0 : (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≠ 0 := by decide
  have hb1 : (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≠ 1 := by decide
  have hc0 : (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≠ 0 := by decide
  have hc1 : (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≠ 1 := by decide
  have hba : (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≠ .a := by decide
  have hca : (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≠ .a := by decide
  have hcb : (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≠ .b := by decide
  have hab0 : imp (NonQWInvolutiveBE.a) .b ≠ 0 := by
    intro h0'
    apply hb0
    have hbb_one : bCompl (NonQWInvolutiveBE.b) = 1 := by
      rw [bCompl_def, ← h0', imp_left_comm, BEAlgebra.imp_self, imp_one]
    rw [← bCompl_bCompl (NonQWInvolutiveBE.b), hbb_one, bCompl_one]
  have hab1 : imp (NonQWInvolutiveBE.a) .b ≠ 1 := fun h ↦ by
    have := NonQWInvolutiveBE.cup_imp_a_b_ne_one; rw [h, one_cup] at this; exact this rfl
  have hba1 : imp (NonQWInvolutiveBE.b) .a ≠ 1 := fun h ↦ by
    have := NonQWInvolutiveBE.cup_imp_a_b_ne_one; rw [h, cup_one] at this; exact this rfl
  have hba_eq : imp (NonQWInvolutiveBE.b) .a = .c := by
    rcases hall (imp (NonQWInvolutiveBE.b) .a) with h | h | h | h | h
    · exfalso; apply ha0
      have hba0 : bCompl (NonQWInvolutiveBE.a) = 1 := by
        rw [bCompl_def, ← h, imp_left_comm, BEAlgebra.imp_self, imp_one]
      rw [← bCompl_bCompl (NonQWInvolutiveBE.a), hba0, bCompl_one]
    · exact absurd h hba1
    · exfalso; apply NonQWInvolutiveBE.cap_imp_ne_self; rw [h, cap_self]
    · exfalso; apply hab1
      have h1' : imp (NonQWInvolutiveBE.a) (imp .b .a) = 1 := by
        rw [imp_left_comm, BEAlgebra.imp_self, imp_one]
      rwa [h] at h1'
    · exact h
  have hac : (NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≤ .c := by
    rw [le_iff_imp_eq_one, ← hba_eq, imp_left_comm, BEAlgebra.imp_self, imp_one]
  have hnab : ¬ ((NonQWInvolutiveBE.a : NonQWInvolutiveBE) ≤ .b) := by
    rw [le_iff_imp_eq_one]; exact hab1
  have hba0 : bCompl (NonQWInvolutiveBE.a) ≠ 0 :=
    fun h ↦ ha1 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.a), h, bCompl_zero])
  have hba1' : bCompl (NonQWInvolutiveBE.a) ≠ 1 :=
    fun h ↦ ha0 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.a), h, bCompl_one])
  have hbc0 : bCompl (NonQWInvolutiveBE.c) ≠ 0 :=
    fun h' ↦ hc1 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.c), h', bCompl_zero])
  have hbc1 : bCompl (NonQWInvolutiveBE.c) ≠ 1 :=
    fun h' ↦ hc0 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.c), h', bCompl_one])
  have hbb0 : bCompl (NonQWInvolutiveBE.b) ≠ 0 :=
    fun h' ↦ hb1 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.b), h', bCompl_zero])
  have hbb1 : bCompl (NonQWInvolutiveBE.b) ≠ 1 :=
    fun h' ↦ hb0 (by rw [← bCompl_bCompl (NonQWInvolutiveBE.b), h', bCompl_one])
  have hmain : (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≤ .c ∧
      (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≤ .b ∧
      bCompl NonQWInvolutiveBE.c = .c := by
    rcases hall (bCompl (NonQWInvolutiveBE.a)) with h | h | h | h | h
    · exact absurd h hba0
    · exact absurd h hba1'
    · have hac' : imp (NonQWInvolutiveBE.a) .c = 1 := (le_iff_imp_eq_one _ _).1 hac
      rcases hall (bCompl (NonQWInvolutiveBE.c)) with hc' | hc' | hc' | hc' | hc'
      · exact absurd hc' hbc0
      · exact absurd hc' hbc1
      · exact absurd (bCompl_injective (hc'.trans h.symm)) hca
      · exfalso
        have hbb : bCompl (NonQWInvolutiveBE.b) = .c := by rw [← hc', bCompl_bCompl]
        apply hc1
        rw [← hba_eq, ← bCompl_imp_bCompl, hbb, h]
        exact hac'
      · have hbb : bCompl (NonQWInvolutiveBE.b) = .b := by
          rcases hall (bCompl (NonQWInvolutiveBE.b)) with hb' | hb' | hb' | hb' | hb'
          · exact absurd hb' hbb0
          · exact absurd hb' hbb1
          · exact absurd (bCompl_injective (hb'.trans h.symm)) hba
          · exact hb'
          · exact absurd (bCompl_injective (hb'.trans hc'.symm)) hcb.symm
        have hbc_imp : imp (NonQWInvolutiveBE.b) .c = 1 := by
          rw [← hba_eq, imp_imp_eq_bCompl_imp_bCompl_imp, hbb, BEAlgebra.imp_self,
            bCompl_one, zero_imp]
        have hcb_imp : imp (NonQWInvolutiveBE.c) .b = 1 := by
          rw [← bCompl_imp_bCompl, hbb, hc', hbc_imp]
        exact ⟨(le_iff_imp_eq_one _ _).2 hbc_imp, (le_iff_imp_eq_one _ _).2 hcb_imp, hc'⟩
    · have hbb_comp : bCompl (NonQWInvolutiveBE.b) = .a := by rw [← h, bCompl_bCompl]
      have hbcc : bCompl (NonQWInvolutiveBE.c) = .c := by
        rcases hall (bCompl (NonQWInvolutiveBE.c)) with hc' | hc' | hc' | hc' | hc'
        · exact absurd hc' hbc0
        · exact absurd hc' hbc1
        · exact absurd (bCompl_injective (hc'.trans hbb_comp.symm)) hcb
        · exact absurd (bCompl_injective (hc'.trans h.symm)) hca
        · exact hc'
      have hcb_le : (NonQWInvolutiveBE.c : NonQWInvolutiveBE) ≤ .b := by
        rw [le_iff_imp_eq_one, ← bCompl_imp_bCompl, hbb_comp, hbcc]
        exact (le_iff_imp_eq_one (NonQWInvolutiveBE.a) .c).1 hac
      have hbc_le : (NonQWInvolutiveBE.b : NonQWInvolutiveBE) ≤ .c := by
        rw [le_iff_imp_eq_one]
        rcases hall (imp (NonQWInvolutiveBE.a) .b) with hab' | hab' | hab' | hab' | hab'
        · exact absurd hab' hab0
        · exact absurd hab' hab1
        · exfalso; apply hba1
          have h1' : imp (NonQWInvolutiveBE.b) (imp .a .b) = 1 := by
            rw [imp_left_comm, BEAlgebra.imp_self, imp_one]
          rwa [hab'] at h1'
        · have hcup := NonQWInvolutiveBE.cup_imp_a_b_ne_one
          rw [hab', hba_eq, BEAlgebra.cup_def] at hcup
          rcases hall (imp (NonQWInvolutiveBE.b) .c) with h' | h' | h' | h' | h'
          · exfalso; apply hcup; rw [h', zero_imp]
          · exact h'
          · exfalso; apply hcup; rw [h']; exact (le_iff_imp_eq_one _ _).1 hac
          · exfalso
            have hca_b : imp (NonQWInvolutiveBE.c) .a = .b := by
              rw [← bCompl_imp_bCompl, h, hbcc, h']
            apply hb1
            calc (NonQWInvolutiveBE.b : NonQWInvolutiveBE)
                = imp .a .b := hab'.symm
              _ = imp .a (imp .c .a) := by rw [hca_b]
              _ = imp .c (imp .a .a) := imp_left_comm _ _ _
              _ = 1 := by rw [BEAlgebra.imp_self, imp_one]
          · exfalso; apply hcup; rw [h', BEAlgebra.imp_self]
        · rw [← hab', imp_left_comm, BEAlgebra.imp_self, imp_one]
      exact ⟨hbc_le, hcb_le, hbcc⟩
    · exfalso
      have hbc_comp : bCompl (NonQWInvolutiveBE.c) = .a := by rw [← h, bCompl_bCompl]
      have hbb : bCompl (NonQWInvolutiveBE.b) = .b := by
        rcases hall (bCompl (NonQWInvolutiveBE.b)) with hb' | hb' | hb' | hb' | hb'
        · exact absurd hb' hbb0
        · exact absurd hb' hbb1
        · exact absurd (bCompl_injective (hb'.trans hbc_comp.symm)) hcb.symm
        · exact hb'
        · exact absurd (bCompl_injective (hb'.trans h.symm)) hba
      rcases hall (imp (NonQWInvolutiveBE.a) .b) with hab' | hab' | hab' | hab' | hab'
      · exact absurd hab' hab0
      · exact absurd hab' hab1
      · apply hba1
        have h1' : imp (NonQWInvolutiveBE.b) (imp .a .b) = 1 := by
          rw [imp_left_comm, BEAlgebra.imp_self, imp_one]
        rwa [hab'] at h1'
      · apply hc1
        have hcb_c : imp (NonQWInvolutiveBE.c) .b = .c := by
          rw [← bCompl_imp_bCompl, hbb, hbc_comp, hba_eq]
        have hac' : imp (NonQWInvolutiveBE.a) .c = 1 := (le_iff_imp_eq_one _ _).1 hac
        calc (NonQWInvolutiveBE.c : NonQWInvolutiveBE) = imp .c .b := hcb_c.symm
          _ = imp .c (imp .a .b) := by rw [hab']
          _ = imp .a (imp .c .b) := imp_left_comm _ _ _
          _ = imp .a .c := by rw [hcb_c]
          _ = 1 := hac'
      · have hcb_c : imp (NonQWInvolutiveBE.c) .b = .c := by
          rw [← bCompl_imp_bCompl, hbb, hbc_comp, hba_eq]
        have hcab : cap (NonQWInvolutiveBE.a) .b = .a := by
          rw [cap_eq_bCompl_imp_imp, hba_eq, hbb, hcb_c, hbc_comp]
        have hne := NonQWInvolutiveBE.imp_b_cap_a_cap_one_b_ne
        change imp (NonQWInvolutiveBE.b) (cap .a (cap 1 .b)) ≠ cap (imp .b .a) (imp .b 1) at hne
        rw [one_cap, hcab, hba_eq, imp_one, cap_one] at hne
        exact hne rfl
  exact ⟨hac, hmain.1, hmain.2.1, hnab, hmain.2.2⟩

/-- The BE relation $\le$ fails transitivity on `NonQWInvolutiveBE`. -/
theorem not_le_transitive_nonQWInvolutiveBE :
    ¬ (∀ x y z : NonQWInvolutiveBE, x ≤ y → y ≤ z → x ≤ z) := by
  intro h
  obtain ⟨hac, _, hcb, hnab, _⟩ := nonQW_structure
  exact hnab (h .a .c .b hac hcb)

/-- The BE relation $\le$ fails antisymmetry on `NonQWInvolutiveBE`. -/
theorem not_le_antisymm_nonQWInvolutiveBE :
    ¬ (∀ x y : NonQWInvolutiveBE, x ≤ y → y ≤ x → x = y) := by
  intro h
  obtain ⟨_, hbc, hcb, _, _⟩ := nonQW_structure
  exact absurd (h .b .c hbc hcb) (by decide)

/-- There exists an involutive BE algebra whose BE relation $\le$ is not transitive. -/
theorem not_forall_le_transitive :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X), ¬ ∀ x y z : X, x ≤ y → y ≤ z → x ≤ z :=
  ⟨NonQWInvolutiveBE, inferInstance, not_le_transitive_nonQWInvolutiveBE⟩

/-- There exists an involutive BE algebra whose BE relation $\le$ is not antisymmetric. -/
theorem not_forall_le_antisymm :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X), ¬ ∀ x y : X, x ≤ y → y ≤ x → x = y :=
  ⟨NonQWInvolutiveBE, inferInstance, not_le_antisymm_nonQWInvolutiveBE⟩

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- In any involutive BE algebra, $x \le_L y$ implies $x \le y$. -/
theorem le_of_leL {x y : X} (h : leL x y) : x ≤ y := by
  rw [le_iff_imp_eq_one]
  conv_lhs => rw [leL_iff.1 h]
  rw [bCompl_imp_imp, bCompl_bCompl, BEAlgebra.imp_self, imp_one]

/-- Antisymmetry of $\le_L$ holds unconditionally in any involutive BE algebra. -/
theorem leL_antisymm {x y : X} (hxy : leL x y) (hyx : leL y x) : x = y := by
  have hx : imp x (bCompl y) = bCompl x := (leL_iff_imp_bCompl_eq x y).1 hxy
  have hy : bCompl y = imp x (bCompl y) := (leL_iff_bCompl_eq_imp_bCompl y x).1 hyx
  exact bCompl_injective (hx.symm.trans hy.symm)

/-- Transitivity of $\le_L$ holds unconditionally in any involutive BE algebra. -/
theorem leL_trans {x y z : X} (hxy : leL x y) (hyz : leL y z) : leL x z := by
  rw [leL_iff_bCompl_eq_imp_bCompl]
  have hx : imp x (bCompl y) = bCompl x := (leL_iff_imp_bCompl_eq x y).1 hxy
  have hy : bCompl y = imp z (bCompl y) := (leL_iff_bCompl_eq_imp_bCompl y z).1 hyz
  calc
    bCompl x = imp x (bCompl y) := hx.symm
    _ = imp x (imp z (bCompl y)) := by rw [← hy]
    _ = imp z (imp x (bCompl y)) := imp_left_comm x z (bCompl y)
    _ = imp z (bCompl x) := by rw [hx]

/-- Pointwise characterization of reflexivity of $\le_L$ at $x$:
$x \le_L x$ if and only if $x \to x^* = x^*$. -/
lemma leL_self_iff_imp_bCompl (x : X) : leL x x ↔ imp x (bCompl x) = bCompl x :=
  leL_iff_imp_bCompl_eq x x

/-- Pointwise characterization of reflexivity of $\le_L$ at $x^*$:
$x^* \le_L x^*$ if and only if $x^* \to x = x$. -/
lemma leL_bCompl_self_iff_iG (x : X) : leL (bCompl x) (bCompl x) ↔ imp (bCompl x) x = x := by
  rw [leL_self_iff_imp_bCompl, bCompl_bCompl]

/-- Global characterization of reflexivity of $\le_L$: $\le_L$ is reflexive on $X$ if and only if
$x \to x^* = x^*$ for all $x \in X$. -/
theorem leL_refl_iff_imp_bCompl :
    (∀ x : X, leL x x) ↔ ∀ x : X, imp x (bCompl x) = bCompl x :=
  ⟨fun h x ↦ (leL_self_iff_imp_bCompl x).1 (h x),
    fun h x ↦ (leL_self_iff_imp_bCompl x).2 (h x)⟩

/-- Global characterization of reflexivity of $\le_L$ via `(iG)`: $\le_L$ is reflexive on $X$ if
and only if $x^* \to x = x$ for all $x \in X$. -/
theorem leL_refl_iff_iG :
    (∀ x : X, leL x x) ↔ ∀ x : X, imp (bCompl x) x = x := by
  constructor
  · intro h x
    exact (leL_bCompl_self_iff_iG x).1 (h (bCompl x))
  · intro h x
    exact (leL_self_iff_imp_bCompl x).2 (by simpa only [bCompl_bCompl] using h (bCompl x))

/-- Under axiom `(iG)`, the relation $\le_L$ equips $X$ with a partial order. -/
@[instance_reducible]
def leLPartialOrder_of_iG
    (hiG : ∀ x : X, imp (bCompl x) x = x) : PartialOrder X where
  le := leL
  le_refl := leL_refl_iff_iG.2 hiG
  le_trans _ _ _ := leL_trans
  le_antisymm _ _ := leL_antisymm

/-- `NonQWInvolutiveBE` fails reflexivity of $\le_L$ at `c`. -/
theorem not_leL_c_c_nonQWInvolutiveBE : ¬ leL NonQWInvolutiveBE.c .c := by
  obtain ⟨_, _, _, _, hbcc⟩ := nonQW_structure
  intro h
  have h' := leL_iff.1 h
  rw [hbcc, BEAlgebra.imp_self, bCompl_one] at h'
  exact absurd h' (by decide)

/-- `NonQWInvolutiveBE` has an element failing reflexivity of $\le_L$. -/
theorem not_leL_nonQWInvolutiveBE : ∃ x : NonQWInvolutiveBE, ¬ leL x x :=
  ⟨.c, not_leL_c_c_nonQWInvolutiveBE⟩

/-- Reflexivity of $\le_L$ fails in the involutive BE algebra `NonQWInvolutiveBE`. -/
theorem not_leL_refl_nonQWInvolutiveBE : ¬ ∀ x : NonQWInvolutiveBE, leL x x :=
  fun h ↦ not_leL_c_c_nonQWInvolutiveBE (h .c)

/-- There exists an involutive BE algebra in which $\le_L$ is not reflexive (and therefore not a
partial order). -/
theorem exists_involutiveBE_not_leL_refl :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X), ¬ ∀ x : X, leL x x :=
  ⟨NonQWInvolutiveBE, inferInstance, not_leL_refl_nonQWInvolutiveBE⟩

/-- If $z \le_L x$ and $z \le_L y$, then $z \le_L (x \to y^*)^*$. -/
theorem leL_odot_of_leL {x y z : X} (hx : leL z x) (hy : leL z y) :
    leL z (bCompl (imp x (bCompl y))) := by
  rw [leL_iff_bCompl_eq_imp_bCompl]
  have hx' : bCompl z = imp x (bCompl z) := (leL_iff_bCompl_eq_imp_bCompl z x).1 hx
  have hy' : bCompl z = imp y (bCompl z) := (leL_iff_bCompl_eq_imp_bCompl z y).1 hy
  calc
    bCompl z = imp x (bCompl z) := hx'
    _ = imp x (imp y (bCompl z)) := by rw [← hy']
    _ = imp (bCompl (imp x (bCompl y))) (bCompl z) := imp_imp_eq_bCompl_imp_bCompl_imp x y _

/-- Multiplication form: if $z \le_L x$ and $z \le_L y$, then $z \le_L x \odot y$. -/
theorem leL_odot_of_leL' {x y z : X} (hx : leL z x) (hy : leL z y) : leL z (odot x y) := by
  rw [odot_def]
  exact leL_odot_of_leL hx hy

end OrderProperties

end Papers.arxiv_2403_16762
