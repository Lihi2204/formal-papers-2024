module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-orthomodular lattices", arXiv:2401.12845 (v1),
   https://arxiv.org/abs/2401.12845v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.QuantumMV
public import Papers.arxiv_2401_12845.ImplicativeBE

/-!
# Implicative-Orthomodular Lattices

This module formalizes Section 4 (Part A) of Lavinia Corina Ciungu, *"Implicative-orthomodular
lattices"* (`arXiv:2401.12845v1`), introducing implicative-orthomodular lattices
(`ImplicativeOrthomodularLattice`) as implicative-ortholattices satisfying `(QW₂)`, characterizing
them via `(IOM)`/`(IOM')`/`(IOM'')`, proving their definitional equivalence with orthomodular
lattices (`ComplOrthomodularLattice`), establishing the equivalence of `(QW₁)`, `(QW₂)`, and `(QW)`
under `(Impl)` together with Wajsberg/quantum-MV inclusions and class intersections, and
constructing finite and infinite non-Boolean models (`TenElementIOML`, `ClosedSubmodule 𝕜 E`).

## Main declarations

- `Ortholattice.om_iff_om'`, `Ortholattice.om_iff_orthomodular`,
  `Ortholattice.exists_quantumMVAlgebra_iff_om`, `Ortholattice.om_tfae`: equivalence of `(OM)`,
  `(OM')`, Husimi's orthomodular law, and quantum-MV structure on ortholattices.
- `ImplicativeOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.toImplicativeOrthomodularAlgebra`,
  `ImplicativeOrthomodularLattice.ofIsImplicativeOfSatisfiesQW2`,
  `ImplicativeOrthomodularLattice.ofIsIOM`, `InvolutiveBEAlgebra.ioml_tfae`: bundled typeclass,
  constructors, and `(IOM)`/`(IOM')`/`(IOM'')` characterizations.
- `ComplOrthomodularLattice.toImplicativeOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.toComplOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.leQ_iff_imp_bCompl_eq`,
  `ImplicativeOrthomodularLattice.leQ_iff_odot_eq`: definitional equivalence with orthomodular
  lattices and quantum-order characterizations.
- `ImplicativeOrtholattice.qw_tfae`, `ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra`,
  `ImplicativeOrthomodularLattice.toPreWajsbergAlgebra`,
  `ImplicativeOrthomodularLattice.toMetaWajsbergAlgebra`,
  `ImplicativeOrthomodularLattice.toQuantumMVAlgebra`,
  `ImplicativeOrthomodularLattice.equivIOMAndIOL`, `ImplicativeOrthomodularLattice.equivPreWAndIOL`,
  `ImplicativeOrthomodularLattice.equivQWAndIOL`: `(QW)` equivalences, Wajsberg/quantum-MV
  inclusions, and class intersections.
- `TenElementIOML`, `TenElementIOML.instImplicativeOrthomodularLattice`,
  `Bool.instImplicativeOrthomodularLattice`,
  `Ortholattice.instImplicativeOrthomodularLatticeImplicative`,
  `ClosedSubmodule.implicativeOrthomodularLattice`,
  `ClosedSubmodule.infinite_implicative_euclideanFin2`,
  `ClosedSubmodule.exists_cap_ne_implicative_euclideanFin2`: concrete finite and infinite models.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12845v1`), Section 4 (Part A):
- `\label{ioml-10}`: `ComplOrthomodularLattice`, `ComplOrthomodularLattice.ofOM`,
  `ComplOrthomodularLattice.inf_sup_compl_inf`, `Ortholattice.om_iff_orthomodular`.
- `\label{ioml-10-10}`: `Ortholattice.om_iff_om'`, `ComplOrthomodularLattice.toQuantumMVAlgebra`,
  `ComplOrthomodularLattice.ofQuantumMVAlgebra`, `Ortholattice.exists_quantumMVAlgebra_iff_om`,
  `Ortholattice.om_tfae`, `ImplicativeOrthomodularLattice.toQuantumMVAlgebra`,
  `ImplicativeOrtholattice.exists_quantumMVAlgebra_iff_satisfiesQW2`.
- `\label{ioml-20}`: `ImplicativeOrthomodularLattice`, `ImplicativeOrthomodularLattice.ext`,
  `ImplicativeOrthomodularLattice.toImplicativeOrthomodularAlgebra`,
  `ImplicativeOrthomodularLattice.satisfiesQW2`, `ImplicativeOrthomodularLattice.ofSatisfiesQW2`,
  `ImplicativeOrthomodularLattice.ofIsImplicativeOfSatisfiesQW2`.
- `\label{ioml-30}`: `InvolutiveBEAlgebra.IsIOM`, `InvolutiveBEAlgebra.IsIOM'`,
  `InvolutiveBEAlgebra.IsIOM''`, `InvolutiveBEAlgebra.isIOM_tfae`,
  `ImplicativeOrthomodularAlgebra.cap_imp_self`, `ImplicativeOrthomodularAlgebra.cap_bCompl_imp`,
  `ImplicativeOrthomodularAlgebra.cup_bCompl_imp`.
- `\label{ioml-40}`: `InvolutiveBEAlgebra.cap_cup_left_of_isIOM`,
  `InvolutiveBEAlgebra.cup_cap_left_of_isIOM`,
  `InvolutiveBEAlgebra.cup_eq_self_and_bCompl_leQ_of_leQ_of_isIOM`,
  `InvolutiveBEAlgebra.imp_leQ_imp_of_leQ_of_isIOM`,
  `InvolutiveBEAlgebra.cap_and_cup_leQ_of_leQ_of_isIOM`,
  `ImplicativeOrthomodularLattice.cap_cup_and_cup_cap`,
  `ImplicativeOrthomodularLattice.cup_eq_self_and_bCompl_leQ`,
  `ImplicativeOrthomodularLattice.imp_leQ_imp_of_leQ`,
  `ImplicativeOrthomodularLattice.cap_and_cup_leQ_of_leQ`.
- `\label{ioml-50}`: `InvolutiveBEAlgebra.imp_cap_right_of_isIOM`,
  `InvolutiveBEAlgebra.imp_imp_cap_of_isIOM`, `InvolutiveBEAlgebra.cup_imp_bCompl_imp_of_isIOM`,
  `InvolutiveBEAlgebra.cap_cap_imp_of_isIOM`, `InvolutiveBEAlgebra.cup_cup_bCompl_imp_of_isIOM`,
  `InvolutiveBEAlgebra.not_forall_cup_cup_bCompl_imp_unrepaired`,
  `ImplicativeOrthomodularLattice.imp_cap_right`, `ImplicativeOrthomodularLattice.imp_imp_cap`,
  `ImplicativeOrthomodularLattice.cup_imp_bCompl_imp`, `ImplicativeOrthomodularLattice.cap_cap_imp`,
  `ImplicativeOrthomodularLattice.cup_cup_bCompl_imp`, `Bool.not_prop46_part4_printed`,
  `TenElementIOML.not_prop46_part4_printed`.
- `\label{ioml-60}`: `InvolutiveBEAlgebra.ioml_tfae`, `ImplicativeOrtholattice.satisfiesQW2_tfae`,
  `ImplicativeOrthomodularLattice.ofIsIOM`, `ImplicativeOrthomodularLattice.ofIsIOM'`,
  `ImplicativeOrthomodularLattice.ofIsIOM''`.
- `\label{ioml-70}`: `InvolutiveBEAlgebra.oplus_odot_bCompl_odot_eq`,
  `InvolutiveBEAlgebra.om_odot_iff_isIOM''`, `InvolutiveBEAlgebra.om_odot_iff_satisfiesQW2`,
  `ComplOrthomodularLattice.toImplicativeOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.toComplOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.cap_eq_odot_oplus`,
  `ImplicativeOrthomodularLattice.leQ_iff_odot_eq`.
- `\label{ioml-80}`: `ImplicativeOrthomodularLattice.leQ_iff_imp_bCompl_eq`.
- `\label{ioml-90}`: `ImplicativeOrtholattice.satisfiesQW2_of_satisfiesQW1`,
  `ImplicativeOrtholattice.satisfiesQW1_of_satisfiesQW2`,
  `ImplicativeOrtholattice.satisfiesQW1_iff_satisfiesQW2`, `ImplicativeOrtholattice.qw_tfae`.
- `\label{ioml-100}`: `ImplicativeOrthomodularLattice.satisfiesQW1`,
  `ImplicativeOrthomodularLattice.imp_cap_cap`,
  `ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra`,
  `ImplicativeOrthomodularLattice.toImplicativeOrthomodularAlgebra`,
  `ImplicativeOrthomodularLattice.toPreWajsbergAlgebra`.
- `\label{ioml-110}`: `ImplicativeOrthomodularLattice.isMetaWajsberg`,
  `ImplicativeOrthomodularLattice.toMetaWajsbergAlgebra`.
- `\label{ioml-120}`: `InvolutiveBEAlgebra.ioml_intersection_tfae`,
  `ImplicativeOrthomodularLattice.equivIOMAndIOL`,
  `ImplicativeOrthomodularLattice.equivPreWAndIOL`, `ImplicativeOrthomodularLattice.equivQWAndIOL`,
  `MetaWNotPreW.not_isImplicative`, `MetaWNotPreW.not_exists_implicativeOrthomodularLattice`.
- `\label{ioml-130}`: `TenElementIOML`, `TenElementIOML.impTable`, `TenElementIOML.capTable`,
  `TenElementIOML.cap_eq`, `TenElementIOML.instImplicativeOrthomodularLattice`,
  `TenElementIOML.instQuantumWajsbergAlgebra`, `TenElementIOML.instPreWajsbergAlgebra`,
  `TenElementIOML.instMetaWajsbergAlgebra`.

## Formalization Notes

- In `\label{ioml-50}` part `(4)` (and the final line of its proof), the printed identity
  $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$ omits the outer complement $^*$ on
  $(z^* \to x^*)$, whereas the preceding dual step writes
  $x^* \Cup ((y \to x)^* \Cup (z \to x)^*) = x^*$ and `\label{ioml-60}` applies the complemented
  form $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$. At $x = y = z = 0$ in any nontrivial
  involutive BE algebra, the printed left-hand side evaluates to $0 \Cup (0 \Cup 1) = 1 \neq 0$
  (`InvolutiveBEAlgebra.not_forall_cup_cup_bCompl_imp_unrepaired`, `Bool.not_prop46_part4_printed`,
  `TenElementIOML.not_prop46_part4_printed`); the repaired identity with $(z^* \to x^*)^*$ holds
  under `(IOM)` (`InvolutiveBEAlgebra.cup_cup_bCompl_imp_of_isIOM`,
  `ImplicativeOrthomodularLattice.cup_cup_bCompl_imp`).
- In `\label{ioml-50}` part `(1)`, the statement displays $x \to (y \Cap x) = x \to y$ while the
  proof derives $(x \to y) \to (y \Cap x) = x$; both hold under `(IOM)` and both are formalized
  (`InvolutiveBEAlgebra.imp_cap_right_of_isIOM`, `InvolutiveBEAlgebra.imp_imp_cap_of_isIOM`).
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumMVAlgebra

namespace Papers.arxiv_2401_12845

open Papers.arxiv_2401_12845.InvolutiveBEAlgebra

namespace Ortholattice
section OrthomodularAxioms
variable {L : Type*} [Ortholattice L]

/-- Equivalence of `(OM)` $(x \sqcap y) \sqcup ((x \sqcap y)^c \sqcap x) = x$ with `(OM')`
($x = x \sqcap y \implies x \sqcup (x^c \sqcap y) = y$) in any ortholattice. -/
theorem om_iff_om' :
    (∀ x y : L, (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x) ↔
      (∀ x y : L, x = x ⊓ y → x ⊔ (xᶜ ⊓ y) = y) := by
  refine ⟨fun hOM x y hxy ↦ ?_, fun hOM' x y ↦ ?_⟩
  · have h := hOM y x; rwa [inf_comm y x, ← hxy] at h
  · apply hOM' (x ⊓ y) x; rw [inf_comm (x ⊓ y) x, ← inf_assoc, inf_idem]
/-- Equivalence of `(OM)` with Husimi's orthomodular law $x \le y \implies y = x \sqcup (y \sqcap
x^c)$ in any ortholattice. -/
theorem om_iff_orthomodular :
    (∀ x y : L, (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x) ↔ (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) := by
  refine ⟨fun hOM x y hxy ↦ ?_, fun hom x y ↦ ?_⟩
  · let M : ComplOrthomodularLattice L := ComplOrthomodularLattice.ofOM hOM
    exact @ComplOrthomodularLattice.orthomodular L M x y hxy
  · let M : ComplOrthomodularLattice L := { orthomodular := fun {u v} huv ↦ hom huv }
    exact @ComplOrthomodularLattice.inf_sup_compl_inf L M x y
/-- Dvurečenskij–Pulmannová characterization in `(OM)` form: an ortholattice `L` determines a
`QuantumMVAlgebra` on `(⊔, ᶜ, ⊥, ⊤)` if and only if `L` satisfies `(OM)`. -/
theorem exists_quantumMVAlgebra_iff_om :
    (∃ Q : QuantumMVAlgebra L, @qmvAdd L Q = (· ⊔ ·) ∧ @qmvCompl L Q = Compl.compl ∧
      @Zero.zero L Q.toZero = ⊥ ∧ @One.one L Q.toOne = ⊤) ↔
    (∀ x y : L, (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x) :=
  _root_.Ortholattice.exists_quantumMVAlgebra_iff_orthomodular.trans om_iff_orthomodular.symm

variable (L) in
/-- Four-way equivalence on an ortholattice `L` between `(OM)`, `(OM')`, Husimi's orthomodular
law, and existence of a compatible `QuantumMVAlgebra` structure on `(⊔, ᶜ, ⊥, ⊤)`. -/
theorem om_tfae :
    List.TFAE [∀ x y : L, (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x,
      ∀ x y : L, x = x ⊓ y → x ⊔ (xᶜ ⊓ y) = y, ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ),
      ∃ Q : QuantumMVAlgebra L, @qmvAdd L Q = (· ⊔ ·) ∧ @qmvCompl L Q = Compl.compl ∧
        @Zero.zero L Q.toZero = ⊥ ∧ @One.one L Q.toOne = ⊤] := by
  tfae_have 1 ↔ 2 := om_iff_om'
  tfae_have 1 ↔ 3 := om_iff_orthomodular
  tfae_have 4 ↔ 1 := exists_quantumMVAlgebra_iff_om
  tfae_finish
end OrthomodularAxioms
end Ortholattice

/-- An *implicative-orthomodular lattice* (`IOML`) is an implicative-ortholattice satisfying
axiom `(QW₂)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
class ImplicativeOrthomodularLattice (X : Type*) extends ImplicativeOrtholattice X where
  /-- Axiom `(QW₂)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
  imp_cap_cap_right (x y z : X) : imp x (cap y (cap z x)) = cap (imp x y) (imp x z)

namespace InvolutiveBEAlgebra
section IOMSupplements
variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Under `(IOM)`, $x \le_Q y$ implies $y \Cup x = y$. -/
theorem cup_eq_self_of_leQ_of_isIOM (h : IsIOM X) {x y : X} (hxy : leQ x y) : cup y x = y :=
  (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM h hxy).1.symm
/-- Under `(IOM)`, $x \le_Q y$ implies $y \Cup x = y$ and $y^* \le_Q x^*$. -/
theorem cup_eq_self_and_bCompl_leQ_of_leQ_of_isIOM (h : IsIOM X) {x y : X} (hxy : leQ x y) :
    cup y x = y ∧ leQ (bCompl y) (bCompl x) :=
  ⟨cup_eq_self_of_leQ_of_isIOM h hxy, (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM h hxy).2⟩
/-- Under `(IOM)`, $x \to (y \Cap x) = x \to y$ in any involutive BE algebra. -/
theorem imp_cap_right_of_isIOM (h : IsIOM X) (x y : X) : imp x (cap y x) = imp x y :=
  imp_cap_right_of_satisfiesQW2 (satisfiesQW2_of_isIOM h) x y
/-- In any nontrivial involutive BE algebra, $0 \neq 1$. -/
lemma zero_ne_one_of_nontrivial [Nontrivial X] : (0 : X) ≠ 1 := by
  intro h01; obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have h1 : ∀ a : X, a = 1 := fun a ↦ by simpa only [← h01, zero_imp] using (one_imp a).symm
  exact huv ((h1 u).trans (h1 v).symm)
/-- Uncomplemented $\forall x\, y\, z,\; x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$ fails at
$x = y = z = 0$ in any nontrivial involutive BE algebra. -/
theorem not_forall_cup_cup_bCompl_imp_unrepaired [Nontrivial X] :
    ¬ ∀ x y z : X,
      cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (imp (bCompl z) (bCompl x))) = x := by
  intro h; have h0 := h 0 0 0
  rw [bCompl_zero, BEAlgebra.imp_self, bCompl_one, zero_cup, zero_cup] at h0
  exact zero_ne_one_of_nontrivial h0.symm
/-- Translation $(x \odot y) \oplus ((x \odot y)^* \odot x) = x \Cup (x \to y^*)^*$ in any
involutive BE algebra. -/
theorem oplus_odot_bCompl_odot_eq (x y : X) :
    oplus (odot x y) (odot (bCompl (odot x y)) x) = cup x (bCompl (imp x (bCompl y))) := by
  calc oplus (odot x y) (odot (bCompl (odot x y)) x)
    _ = imp (bCompl (odot x y)) (bCompl (imp (bCompl (odot x y)) (bCompl x))) := by
        rw [oplus_def, odot_def (bCompl (odot x y)) x]
    _ = imp (imp x (odot x y)) (odot x y) := by
        rw [imp_bCompl_comm, bCompl_bCompl, bCompl_imp_bCompl]
    _ = cup x (bCompl (imp x (bCompl y))) := by rw [← cup_def, odot_def]
/-- In any involutive BE algebra, `(OM)` for $(\odot, \oplus, ^*)$ is equivalent to `(IOM'')`. -/
theorem om_odot_iff_isIOM'' :
    (∀ x y : X, oplus (odot x y) (odot (bCompl (odot x y)) x) = x) ↔ IsIOM'' X := by
  rw [isIOM''_iff]; refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hx := h x (bCompl y); rwa [oplus_odot_bCompl_odot_eq, bCompl_bCompl] at hx
  · rw [oplus_odot_bCompl_odot_eq]; exact h x (bCompl y)
/-- In any involutive BE algebra, `(OM)` for $(\odot, \oplus, ^*)$ is equivalent to `(QW₂)`. -/
theorem om_odot_iff_satisfiesQW2 :
    (∀ x y : X, oplus (odot x y) (odot (bCompl (odot x y)) x) = x) ↔ SatisfiesQW2 X :=
  om_odot_iff_isIOM''.trans (isIOM_iff_isIOM''.symm.trans satisfiesQW2_iff_isIOM.symm)

variable (X) in
/-- Characterization of implicative-orthomodular lattices among involutive BE algebras:
`(Impl) ∧ (QW₂)` is equivalent to `(Impl)` conjoined with `(IOM)`, `(IOM')`, or `(IOM'')`. -/
theorem ioml_tfae :
    List.TFAE [BEAlgebra.IsImplicative X ∧ SatisfiesQW2 X, BEAlgebra.IsImplicative X ∧ IsIOM X,
      BEAlgebra.IsImplicative X ∧ IsIOM' X, BEAlgebra.IsImplicative X ∧ IsIOM'' X] := by
  tfae_have 1 ↔ 2 := and_congr_right' satisfiesQW2_iff_isIOM
  tfae_have 2 ↔ 3 := and_congr_right' isIOM_iff_isIOM'
  tfae_have 3 ↔ 4 := and_congr_right' isIOM'_iff_isIOM''
  tfae_finish
end IOMSupplements
end InvolutiveBEAlgebra

namespace ImplicativeOrthomodularAlgebra
variable {X : Type*} [ImplicativeOrthomodularAlgebra X]

/-- Axiom `(IOM)` in an implicative-orthomodular algebra: $x \Cap (y \to x) = x$. -/
@[simp, grind =] theorem cap_imp_self (x y : X) : cap x (imp y x) = x :=
  (isIOM_iff.1 _root_.ImplicativeOrthomodularAlgebra.isIOM) x y
/-- Axiom `(IOM')` in an implicative-orthomodular algebra: $x \Cap (x^* \to y) = x$. -/
@[simp, grind =] theorem cap_bCompl_imp (x y : X) : cap x (imp (bCompl x) y) = x :=
  (isIOM'_iff.1 _root_.ImplicativeOrthomodularAlgebra.isIOM') x y
/-- Axiom `(IOM'')` in an implicative-orthomodular algebra: $x \Cup (x \to y)^* = x$. -/
@[simp, grind =] theorem cup_bCompl_imp (x y : X) : cup x (bCompl (imp x y)) = x :=
  (isIOM''_iff.1 _root_.ImplicativeOrthomodularAlgebra.isIOM'') x y
end ImplicativeOrthomodularAlgebra

namespace ImplicativeOrtholattice
/-- Four-way equivalence of `(QW₂)`, `(IOM)`, `(IOM')`, and `(IOM'')` on any
`ImplicativeOrtholattice`. -/
theorem satisfiesQW2_tfae (X : Type*) [ImplicativeOrtholattice X] :
    List.TFAE [SatisfiesQW2 X, IsIOM X, IsIOM' X, IsIOM'' X] := by
  tfae_have 1 ↔ 2 := satisfiesQW2_iff_isIOM
  tfae_have 2 ↔ 3 := isIOM_iff_isIOM'
  tfae_have 3 ↔ 4 := isIOM'_iff_isIOM''
  tfae_finish
end ImplicativeOrtholattice

namespace ImplicativeOrthomodularLattice

/-- Extensionality for `ImplicativeOrthomodularLattice` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeOrthomodularLattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeOrtholattice.ext h1 h0 himp

/-- Every implicative-orthomodular lattice is an implicative-orthomodular algebra. -/
instance (priority := 100) toImplicativeOrthomodularAlgebra {X : Type*}
    [ImplicativeOrthomodularLattice X] : ImplicativeOrthomodularAlgebra X where
  imp_cap_cap_right := ImplicativeOrthomodularLattice.imp_cap_cap_right

/-- Every `ImplicativeOrthomodularLattice` satisfies `SatisfiesQW2`. -/
lemma satisfiesQW2 {X : Type*} [ImplicativeOrthomodularLattice X] : SatisfiesQW2 X :=
  satisfiesQW2_iff.2 imp_cap_cap_right

/-- Construct an `ImplicativeOrthomodularLattice` from `[ImplicativeOrtholattice X]` and `(QW₂)`. -/
@[instance_reducible] def ofSatisfiesQW2 {X : Type*} [ImplicativeOrtholattice X]
    (h : SatisfiesQW2 X) : ImplicativeOrthomodularLattice X where
  imp_cap_cap_right := satisfiesQW2_iff.1 h

/-- Construct an `ImplicativeOrthomodularLattice` from `[InvolutiveBEAlgebra X]` satisfying `(Impl)`
and `(QW₂)`. -/
@[instance_reducible] def ofIsImplicativeOfSatisfiesQW2 {X : Type*} [InvolutiveBEAlgebra X]
    (himp : BEAlgebra.IsImplicative X) (hqw2 : SatisfiesQW2 X) :
    ImplicativeOrthomodularLattice X :=
  @ofSatisfiesQW2 X (ImplicativeOrtholattice.ofIsImplicative himp) hqw2

/-- Construct an `ImplicativeOrthomodularLattice` from `[ImplicativeOrtholattice X]` and `(IOM)`. -/
@[instance_reducible] def ofIsIOM {X : Type*} [ImplicativeOrtholattice X] (h : IsIOM X) :
    ImplicativeOrthomodularLattice X := ofSatisfiesQW2 (satisfiesQW2_of_isIOM h)
/-- Construct an `ImplicativeOrthomodularLattice` from `(Impl)` and `(IOM')`. -/
@[instance_reducible] def ofIsIOM' {X : Type*} [ImplicativeOrtholattice X] (h : IsIOM' X) :
    ImplicativeOrthomodularLattice X := ofIsIOM (isIOM_iff_isIOM'.2 h)
/-- Construct an `ImplicativeOrthomodularLattice` from `(Impl)` and `(IOM'')`. -/
@[instance_reducible] def ofIsIOM'' {X : Type*} [ImplicativeOrtholattice X] (h : IsIOM'' X) :
    ImplicativeOrthomodularLattice X := ofIsIOM (isIOM_iff_isIOM''.2 h)

section IOMLaws
variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Sasaki absorption laws $x \Cap (y \Cup x) = x$ and $x \Cup (y \Cap x) = x$. -/
theorem cap_cup_and_cup_cap (x y : X) : cap x (cup y x) = x ∧ cup x (cap y x) = x :=
  ⟨cap_cup_left_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y,
    cup_cap_left_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y⟩
/-- In an implicative-orthomodular lattice, $x \le_Q y$ implies $y \Cup x = y$ and
$y^* \le_Q x^*$. -/
theorem cup_eq_self_and_bCompl_leQ {x y : X} (hxy : leQ x y) :
    cup y x = y ∧ leQ (bCompl y) (bCompl x) :=
  cup_eq_self_and_bCompl_leQ_of_leQ_of_isIOM ImplicativeOrthomodularAlgebra.isIOM hxy
/-- Monotonicity/antitonicity of $\to$ with respect to $\le_Q$. -/
theorem imp_leQ_imp_of_leQ {x y : X} (hxy : leQ x y) (z : X) :
    leQ (imp y z) (imp x z) ∧ leQ (imp z x) (imp z y) :=
  imp_leQ_imp_of_leQ_of_isIOM ImplicativeOrthomodularAlgebra.isIOM hxy z
/-- Right compatibility of $\Cap$ and $\Cup$ with $\le_Q$. -/
theorem cap_and_cup_leQ_of_leQ {x y : X} (hxy : leQ x y) (z : X) :
    leQ (cap x z) (cap y z) ∧ leQ (cup x z) (cup y z) :=
  cap_and_cup_leQ_of_leQ_of_isIOM ImplicativeOrthomodularAlgebra.isIOM hxy z
/-- Right Sasaki reduction $x \to (y \Cap x) = x \to y$. -/
theorem imp_cap_right (x y : X) : imp x (cap y x) = imp x y :=
  imp_cap_right_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y
/-- Identity $(x \to y) \to (y \Cap x) = x$. -/
theorem imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x :=
  imp_imp_cap_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y
/-- Identity $(x \Cup y) \to (x \to y)^* = y^*$. -/
theorem cup_imp_bCompl_imp (x y : X) : imp (cup x y) (bCompl (imp x y)) = bCompl y :=
  cup_imp_bCompl_imp_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y
/-- Identity $x \Cap ((y \to x) \Cap (z \to x)) = x$. -/
theorem cap_cap_imp (x y z : X) : cap x (cap (imp y x) (imp z x)) = x :=
  cap_cap_imp_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y z
/-- Identity $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$. -/
theorem cup_cup_bCompl_imp (x y z : X) :
    cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (bCompl (imp (bCompl z) (bCompl x)))) = x :=
  cup_cup_bCompl_imp_of_isIOM ImplicativeOrthomodularAlgebra.isIOM x y z
end IOMLaws

end ImplicativeOrthomodularLattice

namespace ComplOrthomodularLattice
variable {X : Type*}

/-- Transformation $\varphi$: associates an `ImplicativeOrthomodularLattice` to an orthomodular
lattice via $1 := \top$, $0 := \bot$, and $x \to y := (x \sqcap y^c)^c$. -/
@[instance_reducible] def toImplicativeOrthomodularLattice (A : ComplOrthomodularLattice X) :
    ImplicativeOrthomodularLattice X :=
  let iol : ImplicativeOrtholattice X := Ortholattice.toImplicativeOrtholattice A.toOrtholattice
  have hom : ∀ x y : X,
      @oplus X iol.toInvolutiveBEAlgebra (@odot X iol.toInvolutiveBEAlgebra x y)
        (@odot X iol.toInvolutiveBEAlgebra
          (@bCompl X iol.toBoundedBEAlgebra (@odot X iol.toInvolutiveBEAlgebra x y)) x) = x := by
    intro x y
    simp only [iol, Ortholattice.toImplicativeOrtholattice_oplus,
      Ortholattice.toImplicativeOrtholattice_odot, Ortholattice.toImplicativeOrtholattice_bCompl]
    exact @ComplOrthomodularLattice.inf_sup_compl_inf X A x y
  @ImplicativeOrthomodularLattice.ofSatisfiesQW2 X iol
    ((@om_odot_iff_satisfiesQW2 X iol.toInvolutiveBEAlgebra).1 hom)

@[simp] lemma toImplicativeOrthomodularLattice_toImplicativeOrtholattice
    (A : ComplOrthomodularLattice X) :
    (toImplicativeOrthomodularLattice A).toImplicativeOrtholattice =
      Ortholattice.toImplicativeOrtholattice A.toOrtholattice := rfl
@[simp] lemma toImplicativeOrthomodularLattice_one (A : ComplOrthomodularLattice X) :
    @One.one X (toImplicativeOrthomodularLattice A).toOne = @Top.top X A.toTop := rfl
@[simp] lemma toImplicativeOrthomodularLattice_zero (A : ComplOrthomodularLattice X) :
    @Zero.zero X (toImplicativeOrthomodularLattice A).toZero = @Bot.bot X A.toBot := rfl
@[simp] lemma toImplicativeOrthomodularLattice_imp (A : ComplOrthomodularLattice X) (x y : X) :
    @imp X (toImplicativeOrthomodularLattice A).toBEAlgebra x y =
      @Compl.compl X A.toCompl (@Min.min X A.toMin x (@Compl.compl X A.toCompl y)) := rfl
lemma toImplicativeOrthomodularLattice_bCompl (L : ComplOrthomodularLattice X) (x : X) :
    @bCompl X (toImplicativeOrthomodularLattice L).toBoundedBEAlgebra x =
      @Compl.compl X L.toCompl x := Ortholattice.toImplicativeOrtholattice_bCompl L.toOrtholattice x
lemma toImplicativeOrthomodularLattice_odot (L : ComplOrthomodularLattice X) (x y : X) :
    @odot X (toImplicativeOrthomodularLattice L).toInvolutiveBEAlgebra x y =
      @Min.min X L.toMin x y :=
  Ortholattice.toImplicativeOrtholattice_odot L.toOrtholattice x y
lemma toImplicativeOrthomodularLattice_oplus (L : ComplOrthomodularLattice X) (x y : X) :
    @oplus X (toImplicativeOrthomodularLattice L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y :=
  Ortholattice.toImplicativeOrtholattice_oplus L.toOrtholattice x y
/-- In `A.toImplicativeOrthomodularLattice`, $x \Cap y$ coincides with `sasakiProj y x`. -/
lemma toImplicativeOrthomodularLattice_cap (A : ComplOrthomodularLattice X) (x y : X) :
    @cap X (toImplicativeOrthomodularLattice A).toInvolutiveBEAlgebra x y =
      @Ortholattice.sasakiProj X A.toOrtholattice y x :=
  Ortholattice.toImplicativeOrtholattice_cap A.toOrtholattice x y
lemma toImplicativeOrthomodularLattice_le_iff (A : ComplOrthomodularLattice X) (x y : X) :
    @LE.le X (toImplicativeOrthomodularLattice A).toLE x y ↔
      @Min.min X A.toMin x (@Compl.compl X A.toCompl y) = @Bot.bot X A.toBot :=
  Ortholattice.toImplicativeOrtholattice_le_iff A.toOrtholattice x y
end ComplOrthomodularLattice

namespace ImplicativeOrthomodularLattice
variable {X : Type*}

/-- Transformation $\psi$: associates a `ComplOrthomodularLattice` to an
`ImplicativeOrthomodularLattice` via $x \sqcap y := x \odot y$, $x \sqcup y := x \oplus y$, and
$x^c := x^*$. -/
@[instance_reducible] def toComplOrthomodularLattice (A : ImplicativeOrthomodularLattice X) :
    ComplOrthomodularLattice X :=
  let ol : Ortholattice X := A.toImplicativeOrtholattice.toOrtholattice
  have hom : ∀ x y : X,
      @Max.max X ol.toMax (@Min.min X ol.toMin x y)
        (@Min.min X ol.toMin (@Compl.compl X ol.toCompl (@Min.min X ol.toMin x y)) x) = x :=
    (@om_odot_iff_satisfiesQW2 X A.toInvolutiveBEAlgebra).2 (@satisfiesQW2 X A)
  @ComplOrthomodularLattice.ofOM X ol hom

@[simp] lemma toComplOrthomodularLattice_toOrtholattice (A : ImplicativeOrthomodularLattice X) :
    A.toComplOrthomodularLattice.toOrtholattice = A.toImplicativeOrtholattice.toOrtholattice := rfl
lemma toComplOrthomodularLattice_top (A : ImplicativeOrthomodularLattice X) :
    @Top.top X A.toComplOrthomodularLattice.toTop = @One.one X A.toOne := rfl
lemma toComplOrthomodularLattice_bot (A : ImplicativeOrthomodularLattice X) :
    @Bot.bot X A.toComplOrthomodularLattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toComplOrthomodularLattice_inf (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @Min.min X A.toComplOrthomodularLattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toComplOrthomodularLattice_sup (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @Max.max X A.toComplOrthomodularLattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toComplOrthomodularLattice_compl (A : ImplicativeOrthomodularLattice X) (x : X) :
    @Compl.compl X A.toComplOrthomodularLattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl
lemma toComplOrthomodularLattice_le_iff (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @LE.le X A.toComplOrthomodularLattice.toLE x y ↔ @odot X A.toInvolutiveBEAlgebra x y = x :=
  Iff.rfl

/-- Round-trip $\varphi(\psi(A)) = A$ for implicative-orthomodular lattices. -/
lemma toComplOrthomodularLattice_toImplicativeOrthomodularLattice
    (A : ImplicativeOrthomodularLattice X) :
    ComplOrthomodularLattice.toImplicativeOrthomodularLattice A.toComplOrthomodularLattice = A :=
  ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm

/-- Round-trip $\psi(\varphi(L)) = L$ for orthomodular lattices. -/
lemma ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toComplOrthomodularLattice
    (L : ComplOrthomodularLattice X) :
    (ComplOrthomodularLattice.toImplicativeOrthomodularLattice L).toComplOrthomodularLattice = L :=
  ComplOrthomodularLattice.ext (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_odot L)
    (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_bCompl L)

/-- Definitional equivalence between implicative-orthomodular lattices and orthomodular lattices. -/
def equivComplOrthomodularLattice (X : Type*) :
    ImplicativeOrthomodularLattice X ≃ ComplOrthomodularLattice X where
  toFun := toComplOrthomodularLattice
  invFun := ComplOrthomodularLattice.toImplicativeOrthomodularLattice
  left_inv := toComplOrthomodularLattice_toImplicativeOrthomodularLattice
  right_inv :=
    ComplOrthomodularLattice.toImplicativeOrthomodularLattice_toComplOrthomodularLattice

@[simp] lemma equivComplOrthomodularLattice_apply (A : ImplicativeOrthomodularLattice X) :
    equivComplOrthomodularLattice X A = A.toComplOrthomodularLattice := rfl
@[simp] lemma equivComplOrthomodularLattice_symm_apply (L : ComplOrthomodularLattice X) :
    (equivComplOrthomodularLattice X).symm L =
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice L := rfl

section OrderAndSasaki
variable [ImplicativeOrthomodularLattice X]

/-- In any implicative-orthomodular lattice, $x \Cap y$ equals the Sasaki projection expression
$y \odot (y^* \oplus x)$. -/
theorem cap_eq_odot_oplus (x y : X) : cap x y = odot y (oplus (bCompl y) x) := by
  rw [odot_comm, odot_def, oplus_def, bCompl_bCompl, ← cap_eq_bCompl_imp_imp]

/-- Characterization of the quantum order in an implicative-orthomodular lattice:
$x \le_Q y \iff y \to x^* = x^*$. -/
theorem leQ_iff_imp_bCompl_eq (x y : X) : leQ x y ↔ imp y (bCompl x) = bCompl x := by
  constructor
  · intro h; have hx : cap x y = x := ((leQ_iff x y).1 h).symm
    calc imp y (bCompl x)
      _ = imp y (bCompl (cap x y)) := by rw [hx]
      _ = imp y (imp (imp (bCompl x) (bCompl y)) (bCompl y)) := by rw [cap_def, bCompl_bCompl]
      _ = imp (imp (bCompl x) (bCompl y)) (bCompl y) := by
          rw [imp_left_comm, ImplicativeOrtholattice.imp_bCompl_self]
      _ = bCompl (cap x y) := by rw [cap_def, bCompl_bCompl]
      _ = bCompl x := by rw [hx]
  · intro h; rw [leQ_iff]; symm
    calc cap x y
      _ = bCompl (imp (imp (imp y (bCompl x)) (bCompl y)) (bCompl y)) := by rw [cap_def, h]
      _ = bCompl (imp (cup x (bCompl y)) (bCompl y)) := by
          rw [imp_bCompl_comm y x, ← cup_def x (bCompl y)]
      _ = bCompl (imp y (cap (bCompl x) y)) := by rw [imp_bCompl_comm, bCompl_cup, bCompl_bCompl]
      _ = x := by rw [imp_cap_right, h, bCompl_bCompl]

/-- In an implicative-orthomodular lattice, $x \le_Q y$ coincides with $x \odot y = x$. -/
theorem leQ_iff_odot_eq (x y : X) : leQ x y ↔ odot x y = x := by
  rw [leQ_iff_imp_bCompl_eq, odot_def, ← bCompl_inj, bCompl_bCompl, imp_bCompl_comm]

end OrderAndSasaki

/-- The lattice order of `A.toComplOrthomodularLattice` coincides with `leQ`. -/
lemma toComplOrthomodularLattice_le_iff_leQ (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @LE.le X A.toComplOrthomodularLattice.toLE x y ↔ @leQ X A.toInvolutiveBEAlgebra x y := by
  let : ImplicativeOrthomodularLattice X := A; exact (leQ_iff_odot_eq x y).symm

end ImplicativeOrthomodularLattice

namespace ImplicativeOrtholattice
section QWTFAE
variable {X : Type*} [ImplicativeOrtholattice X]

/-- Every implicative-ortholattice satisfying `(QW₁)` also satisfies `(QW₂)`. -/
theorem satisfiesQW2_of_satisfiesQW1 (hqw1 : SatisfiesQW1 X) : SatisfiesQW2 X := by
  have h1 := satisfiesQW1_iff.1 hqw1
  have hstep : ∀ u w : X, imp u (bCompl (imp (imp w (bCompl u)) (bCompl u))) = imp w (bCompl u) :=
    fun u w ↦ by
      have hcap : cap u (imp w (bCompl u)) = bCompl (imp (imp w (bCompl u)) (bCompl u)) := by
        rw [← bCompl_imp_bCompl_imp_self (imp w (bCompl u)) u, imp_imp_bCompl_self]
      have hq := h1 u (imp w (bCompl u)); rwa [hcap, imp_imp_bCompl_eq] at hq
  have hiom'' : IsIOM'' X := by
    rw [isIOM''_iff]; intro x y
    let u : X := imp x (bCompl (bCompl y))
    have hux : imp (bCompl x) (bCompl u) = x := bCompl_imp_bCompl_imp_bCompl_right x (bCompl y)
    have h2 := hstep u (bCompl x)
    rw [hux, imp_bCompl_comm u (imp x (bCompl u)), ← cup_def] at h2
    simpa only [u, bCompl_bCompl] using h2
  exact satisfiesQW2_of_isIOM (isIOM_iff_isIOM''.2 hiom'')

/-- Every implicative-ortholattice satisfying `(QW₂)` also satisfies `(QW₁)`. -/
theorem satisfiesQW1_of_satisfiesQW2 (hqw2 : SatisfiesQW2 X) : SatisfiesQW1 X := by
  have hiom : IsIOM X := satisfiesQW2_iff_isIOM.1 hqw2
  rw [satisfiesQW1_iff]; intro x y
  let u : X := imp (bCompl x) (bCompl y)
  have hx : bCompl (imp x (bCompl u)) = x := bCompl_imp_bCompl_imp_bCompl x (bCompl y)
  have hu : imp u (bCompl (imp u (bCompl y))) = y := by
    calc imp u (bCompl (imp u (bCompl y)))
      _ = cup y (bCompl u) := by rw [imp_bCompl_comm u (imp u _), imp_bCompl_comm u y, ← cup_def]
      _ = bCompl (cap (bCompl y) u) := by rw [cup_eq_bCompl_cap_bCompl, bCompl_bCompl]
      _ = y := by rw [(isIOM_iff.1 hiom) (bCompl y) (bCompl x), bCompl_bCompl]
  calc imp x (cap x y)
    _ = imp x (bCompl (imp u (bCompl y))) := by rw [cap_def]
    _ = imp (bCompl (imp x (bCompl u))) (bCompl (imp u (bCompl y))) := by conv_lhs => rw [← hx]
    _ = imp x y := by rw [bCompl_imp_imp, bCompl_bCompl, hu]

/-- On an implicative-ortholattice, axioms `(QW₁)` and `(QW₂)` are equivalent. -/
theorem satisfiesQW1_iff_satisfiesQW2 : SatisfiesQW1 X ↔ SatisfiesQW2 X :=
  ⟨satisfiesQW2_of_satisfiesQW1, satisfiesQW1_of_satisfiesQW2⟩
/-- On an implicative-ortholattice, `(QW)` is equivalent to `(QW₁)`. -/
theorem qw_iff_satisfiesQW1 :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔ SatisfiesQW1 X := by
  rw [qw_iff_satisfiesQW1_and_satisfiesQW2, and_iff_left_of_imp satisfiesQW2_of_satisfiesQW1]
/-- On an implicative-ortholattice, `(QW)` is equivalent to `(QW₂)`. -/
theorem qw_iff_satisfiesQW2 :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔ SatisfiesQW2 X :=
  qw_iff_satisfiesQW1.trans satisfiesQW1_iff_satisfiesQW2

variable (X) in
/-- Three-way equivalence of `(QW₁)`, `(QW₂)`, and `(QW)` in any implicative-ortholattice. -/
theorem qw_tfae :
    List.TFAE [SatisfiesQW1 X, SatisfiesQW2 X,
      ∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)] := by
  tfae_have 1 ↔ 2 := satisfiesQW1_iff_satisfiesQW2
  tfae_have 3 ↔ 2 := qw_iff_satisfiesQW2
  tfae_finish
end QWTFAE
end ImplicativeOrtholattice

namespace ImplicativeOrthomodularLattice

section WajsbergAndQMV
variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Every `ImplicativeOrthomodularLattice` satisfies `(QW₁)`. -/
lemma satisfiesQW1 : SatisfiesQW1 X :=
  ImplicativeOrtholattice.satisfiesQW1_of_satisfiesQW2 satisfiesQW2
/-- Every `ImplicativeOrthomodularLattice` satisfies the quantum-Wajsberg axiom `(QW)`. -/
theorem imp_cap_cap (x y z : X) :
    imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z) :=
  (ImplicativeOrtholattice.qw_iff_satisfiesQW2.2 satisfiesQW2) x y z
/-- Every implicative-orthomodular lattice is a quantum-Wajsberg algebra. -/
instance (priority := 100) toQuantumWajsbergAlgebra : QuantumWajsbergAlgebra X where
  imp_cap_cap := imp_cap_cap
/-- Every implicative-orthomodular lattice is a pre-Wajsberg algebra. -/
instance (priority := 100) toPreWajsbergAlgebra : PreWajsbergAlgebra X where
  imp_cap_left := satisfiesQW1_iff.1 satisfiesQW1
/-- Every `ImplicativeOrthomodularLattice` satisfies `(QW₃)` (`IsMetaWajsberg`). -/
theorem isMetaWajsberg : IsMetaWajsberg X := QuantumWajsbergAlgebra.isMetaWajsberg
/-- Every implicative-orthomodular lattice is a meta-Wajsberg algebra. -/
instance (priority := 100) toMetaWajsbergAlgebra : MetaWajsbergAlgebra X where
  cap_imp_cap_eq_one := isMetaWajsberg_iff.1 isMetaWajsberg
end WajsbergAndQMV

variable {X : Type*}

/-- Construct an `ImplicativeOrthomodularLattice` from `[ImplicativeOrtholattice X]` and `(QW₁)`. -/
@[instance_reducible] def ofSatisfiesQW1 [ImplicativeOrtholattice X] (h : SatisfiesQW1 X) :
    ImplicativeOrthomodularLattice X :=
  ofSatisfiesQW2 (ImplicativeOrtholattice.satisfiesQW2_of_satisfiesQW1 h)

/-- Associates a `QuantumMVAlgebra` to an `ImplicativeOrthomodularLattice` via `qmvAdd := oplus`
and `qmvCompl := bCompl`. -/
@[instance_reducible] def toQuantumMVAlgebra (A : ImplicativeOrthomodularLattice X) :
    QuantumMVAlgebra X := (@toQuantumWajsbergAlgebra X A).toQuantumMVAlgebra

lemma toQuantumMVAlgebra_zero (A : ImplicativeOrthomodularLattice X) :
    @Zero.zero X A.toQuantumMVAlgebra.toZero = @Zero.zero X A.toZero := rfl
lemma toQuantumMVAlgebra_one (A : ImplicativeOrthomodularLattice X) :
    @One.one X A.toQuantumMVAlgebra.toOne = @One.one X A.toOne := rfl
@[simp] lemma toQuantumMVAlgebra_qmvAdd (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @qmvAdd X A.toQuantumMVAlgebra x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toQuantumMVAlgebra_qmvCompl (A : ImplicativeOrthomodularLattice X) (x : X) :
    @qmvCompl X A.toQuantumMVAlgebra x = @bCompl X A.toBoundedBEAlgebra x := rfl

end ImplicativeOrthomodularLattice

/-- An implicative-ortholattice `X` determines a `QuantumMVAlgebra` with `qmvAdd = oplus`,
`qmvCompl = bCompl`, `0 = 0`, and `1 = 1` if and only if `X` satisfies `(QW₂)`. -/
theorem ImplicativeOrtholattice.exists_quantumMVAlgebra_iff_satisfiesQW2 {X : Type*}
    [ImplicativeOrtholattice X] :
    (∃ Q : QuantumMVAlgebra X, @qmvAdd X Q = oplus ∧ @qmvCompl X Q = bCompl ∧
      @Zero.zero X Q.toZero = 0 ∧ @One.one X Q.toOne = 1) ↔ SatisfiesQW2 X := by
  refine ⟨fun ⟨Q, hAdd, hCompl, _, _⟩ ↦ satisfiesQW2_iff.2 fun x y z ↦ ?_, fun hqw2 ↦
    ⟨(ImplicativeOrthomodularLattice.ofSatisfiesQW2 hqw2).toQuantumMVAlgebra, rfl, rfl, rfl, rfl⟩⟩
  have hb : ∀ u : X, @bCompl X Q.toQuantumWajsbergAlgebra.toBoundedBEAlgebra u = bCompl u :=
    fun u ↦ by rw [QuantumMVAlgebra.toQuantumWajsbergAlgebra_bCompl, hCompl]
  have him : ∀ u v : X, @imp X Q.toQuantumWajsbergAlgebra.toBEAlgebra u v = imp u v :=
    fun u v ↦ by
      rw [QuantumMVAlgebra.toQuantumWajsbergAlgebra_imp, hAdd, hCompl, oplus_def, bCompl_bCompl]
  have hcp : ∀ u v : X, @cap X Q.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra u v = cap u v :=
    fun u v ↦ by
      rw [@cap_def X Q.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra, cap_def, hb, hb, hb, him,
        him]
  have hq := @QuantumWajsbergAlgebra.imp_cap_cap_right X Q.toQuantumWajsbergAlgebra x y z
  rwa [him, him, him, hcp, hcp, hcp] at hq

namespace ImplicativeOrthomodularLattice
variable {X : Type*}

/-- Construct an `ImplicativeOrthomodularLattice` from compatible `ImplicativeOrthomodularAlgebra`
and `ImplicativeOrtholattice` structures. -/
@[instance_reducible] def ofIOMAndIOL (M : ImplicativeOrthomodularAlgebra X)
    (L : ImplicativeOrtholattice X) (h : M.toInvolutiveBEAlgebra = L.toInvolutiveBEAlgebra) :
    ImplicativeOrthomodularLattice X :=
  have hqw2 : @SatisfiesQW2 X L.toInvolutiveBEAlgebra := by
    rw [← h]; exact @ImplicativeOrthomodularAlgebra.satisfiesQW2 X M
  @ofSatisfiesQW2 X L hqw2

/-- Construct an `ImplicativeOrthomodularLattice` from compatible `PreWajsbergAlgebra` and
`ImplicativeOrtholattice` structures. -/
@[instance_reducible] def ofPreWAndIOL (P : PreWajsbergAlgebra X) (L : ImplicativeOrtholattice X)
    (h : P.toInvolutiveBEAlgebra = L.toInvolutiveBEAlgebra) : ImplicativeOrthomodularLattice X :=
  have hqw1 : @SatisfiesQW1 X L.toInvolutiveBEAlgebra := by
    rw [← h]; exact @PreWajsbergAlgebra.satisfiesQW1 X P
  @ofSatisfiesQW1 X L hqw1

/-- Construct an `ImplicativeOrthomodularLattice` from compatible `QuantumWajsbergAlgebra` and
`ImplicativeOrtholattice` structures. -/
@[instance_reducible] def ofQWAndIOL (Q : QuantumWajsbergAlgebra X) (L : ImplicativeOrtholattice X)
    (h : Q.toInvolutiveBEAlgebra = L.toInvolutiveBEAlgebra) : ImplicativeOrthomodularLattice X :=
  have hqw2 : @SatisfiesQW2 X L.toInvolutiveBEAlgebra := by
    rw [← h]; exact @QuantumWajsbergAlgebra.satisfiesQW2 X Q
  @ofSatisfiesQW2 X L hqw2

/-- Bundled class-intersection equivalence $\mathbf{IOML} = \mathbf{IOM} \cap \mathbf{IOL}$. -/
def equivIOMAndIOL (X : Type*) :
    ImplicativeOrthomodularLattice X ≃
      { P : ImplicativeOrthomodularAlgebra X × ImplicativeOrtholattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := ⟨(@toImplicativeOrthomodularAlgebra X A, A.toImplicativeOrtholattice), rfl⟩
  invFun P := ofIOMAndIOL P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := fun ⟨⟨M, L⟩, h⟩ ↦ by cases M; cases L; cases h; rfl

@[simp] lemma equivIOMAndIOL_apply_fst (A : ImplicativeOrthomodularLattice X) :
    (equivIOMAndIOL X A).1.1 = @toImplicativeOrthomodularAlgebra X A := rfl
@[simp] lemma equivIOMAndIOL_apply_snd (A : ImplicativeOrthomodularLattice X) :
    (equivIOMAndIOL X A).1.2 = A.toImplicativeOrtholattice := rfl
@[simp] lemma equivIOMAndIOL_symm_apply
    (P : { P : ImplicativeOrthomodularAlgebra X × ImplicativeOrtholattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivIOMAndIOL X).symm P = ofIOMAndIOL P.1.1 P.1.2 P.2 := rfl

/-- Bundled class-intersection equivalence $\mathbf{IOML} = \mathbf{preW} \cap \mathbf{IOL}$. -/
def equivPreWAndIOL (X : Type*) :
    ImplicativeOrthomodularLattice X ≃
      { P : PreWajsbergAlgebra X × ImplicativeOrtholattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := ⟨(@toPreWajsbergAlgebra X A, A.toImplicativeOrtholattice), rfl⟩
  invFun P := ofPreWAndIOL P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := fun ⟨⟨M, L⟩, h⟩ ↦ by cases M; cases L; cases h; rfl

@[simp] lemma equivPreWAndIOL_apply_fst (A : ImplicativeOrthomodularLattice X) :
    (equivPreWAndIOL X A).1.1 = @toPreWajsbergAlgebra X A := rfl
@[simp] lemma equivPreWAndIOL_apply_snd (A : ImplicativeOrthomodularLattice X) :
    (equivPreWAndIOL X A).1.2 = A.toImplicativeOrtholattice := rfl
@[simp] lemma equivPreWAndIOL_symm_apply
    (P : { P : PreWajsbergAlgebra X × ImplicativeOrtholattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivPreWAndIOL X).symm P = ofPreWAndIOL P.1.1 P.1.2 P.2 := rfl

/-- Bundled class-intersection equivalence $\mathbf{IOML} = \mathbf{QW} \cap \mathbf{IOL}$. -/
def equivQWAndIOL (X : Type*) :
    ImplicativeOrthomodularLattice X ≃
      { P : QuantumWajsbergAlgebra X × ImplicativeOrtholattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := ⟨(@toQuantumWajsbergAlgebra X A, A.toImplicativeOrtholattice), rfl⟩
  invFun P := ofQWAndIOL P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := fun ⟨⟨M, L⟩, h⟩ ↦ by cases M; cases L; cases h; rfl

@[simp] lemma equivQWAndIOL_apply_fst (A : ImplicativeOrthomodularLattice X) :
    (equivQWAndIOL X A).1.1 = @toQuantumWajsbergAlgebra X A := rfl
@[simp] lemma equivQWAndIOL_apply_snd (A : ImplicativeOrthomodularLattice X) :
    (equivQWAndIOL X A).1.2 = A.toImplicativeOrtholattice := rfl
@[simp] lemma equivQWAndIOL_symm_apply
    (P : { P : QuantumWajsbergAlgebra X × ImplicativeOrtholattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivQWAndIOL X).symm P = ofQWAndIOL P.1.1 P.1.2 P.2 := rfl
end ImplicativeOrthomodularLattice

/-- Predicate form of the class intersections $\mathbf{IOML} = \mathbf{IOM} \cap \mathbf{IOL} =
\mathbf{preW} \cap \mathbf{IOL} = \mathbf{QW} \cap \mathbf{IOL}$ on any involutive BE algebra. -/
theorem InvolutiveBEAlgebra.ioml_intersection_tfae (X : Type*) [InvolutiveBEAlgebra X] :
    List.TFAE
      [BEAlgebra.IsImplicative X ∧ SatisfiesQW2 X, SatisfiesQW2 X ∧ BEAlgebra.IsImplicative X,
       SatisfiesQW1 X ∧ BEAlgebra.IsImplicative X,
       (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ∧
         BEAlgebra.IsImplicative X] := by
  tfae_have 1 ↔ 2 := and_comm
  tfae_have 3 ↔ 2 := ⟨fun ⟨h1, himp⟩ ↦ by
      let : ImplicativeOrtholattice X := ImplicativeOrtholattice.ofIsImplicative himp
      exact ⟨ImplicativeOrtholattice.satisfiesQW2_of_satisfiesQW1 h1, himp⟩,
    fun ⟨h2, himp⟩ ↦ by
      let : ImplicativeOrtholattice X := ImplicativeOrtholattice.ofIsImplicative himp
      exact ⟨ImplicativeOrtholattice.satisfiesQW1_of_satisfiesQW2 h2, himp⟩⟩
  tfae_have 4 ↔ 2 := ⟨fun ⟨hqw, himp⟩ ↦ ⟨(qw_iff_satisfiesQW1_and_satisfiesQW2.1 hqw).2, himp⟩,
    fun ⟨h2, himp⟩ ↦ by
      let : ImplicativeOrtholattice X := ImplicativeOrtholattice.ofIsImplicative himp
      exact ⟨ImplicativeOrtholattice.qw_iff_satisfiesQW2.2 h2, himp⟩⟩
  tfae_finish

namespace MetaWNotPreW
/-- The 5-element meta-Wajsberg algebra `MetaWNotPreW` fails `(Impl)`. -/
theorem not_isImplicative : ¬ BEAlgebra.IsImplicative MetaWNotPreW := by
  intro h; have hc := (BEAlgebra.isImplicative_iff.1 h) .c .zero
  simp only [_root_.MetaWNotPreW.imp_eq] at hc; exact absurd hc (by decide)

/-- Witness that $\mathbf{IOML} \subsetneq \mathbf{metaW}$: `MetaWNotPreW` admits no compatible
`ImplicativeOrthomodularLattice` structure. -/
theorem not_exists_implicativeOrthomodularLattice :
    ¬ ∃ A : ImplicativeOrthomodularLattice MetaWNotPreW,
      A.toInvolutiveBEAlgebra = MetaWNotPreW.instInvolutiveBEAlgebra := by
  rintro ⟨A, hA⟩
  have hqw2 : SatisfiesQW2 MetaWNotPreW := by
    rw [← hA]; exact @ImplicativeOrthomodularLattice.satisfiesQW2 MetaWNotPreW A
  exact _root_.MetaWNotPreW.not_satisfiesQW2 hqw2
end MetaWNotPreW

namespace Bool
/-- Canonical two-element Boolean implicative-orthomodular lattice structure on `Bool`. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice Bool where
  imp_cap_cap_right := ImplicativeOrthomodularAlgebra.imp_cap_cap_right

/-- Agreement of `Bool.instImplicativeOrthomodularLattice` with
`ComplOrthomodularLattice.toImplicativeOrthomodularLattice` on `Bool`. -/
theorem instImplicativeOrthomodularLattice_eq :
    Bool.instImplicativeOrthomodularLattice =
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice
        BooleanAlgebra.toComplOrthomodularLattice := by
  refine ImplicativeOrthomodularLattice.ext ?_ ?_ fun a b ↦ ?_
  · rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one]
  · rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_zero]
  · rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp, Bool.imp_eq]
    cases a <;> cases b <;> rfl

/-- Counterexample on `Bool` refuting the uncomplemented identity
$\forall x\, y\, z,\; x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$. -/
theorem not_prop46_part4_printed :
    ¬ ∀ x y z : Bool,
      cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (imp (bCompl z) (bCompl x))) = x :=
  not_forall_cup_cup_bCompl_imp_unrepaired
end Bool

/-- Ten-element non-Boolean implicative-orthomodular lattice $X = \{0, a, b, c, d, e, f, g, h, 1\}$
(realizing $\mathbf{2}^3 \boxplus \mathbf{2}^2$), which is also a quantum-Wajsberg, pre-Wajsberg,
and meta-Wajsberg algebra. -/
inductive TenElementIOML : Type
  | zero | a | b | c | d | e | f | g | h | one
  deriving DecidableEq, Repr

namespace TenElementIOML

/-- Explicit 10-element `Fintype` enumeration of `TenElementIOML`. -/
instance instFintype : Fintype TenElementIOML where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one}
  complete x := by cases x <;> simp

/-- `TenElementIOML` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial TenElementIOML := ⟨⟨.zero, .one, by decide⟩⟩
/-- Bottom element `0` of `TenElementIOML`. -/
instance instZero : Zero TenElementIOML := ⟨.zero⟩
/-- Top element `1` of `TenElementIOML`. -/
instance instOne : One TenElementIOML := ⟨.one⟩

/-- Implication operation table on `TenElementIOML`. -/
def impTable : TenElementIOML → TenElementIOML → TenElementIOML
  | .zero, _ => .one
  | .a, .zero => .b | .a, .a => .one | .a, .b => .b | .a, .c => .one | .a, .d => .one
  | .a, .e => .h | .a, .f => .f | .a, .g => .f | .a, .h => .h | .a, .one => .one
  | .b, .zero => .a | .b, .a => .a | .b, .b => .one | .b, .c => .one | .b, .d => .one
  | .b, .e => .a | .b, .f => .one | .b, .g => .a | .b, .h => .one | .b, .one => .one
  | .c, .zero => .d | .c, .d => .d | .c, _ => .one
  | .d, .zero => .c | .d, .c => .c | .d, _ => .one
  | .e, .zero => .f | .e, .a => .one | .e, .b => .f | .e, .c => .one | .e, .d => .one
  | .e, .e => .one | .e, .f => .f | .e, .g => .f | .e, .h => .one | .e, .one => .one
  | .f, .zero => .e | .f, .a => .a | .f, .b => .h | .f, .c => .one | .f, .d => .one
  | .f, .e => .e | .f, .f => .one | .f, .g => .a | .f, .h => .h | .f, .one => .one
  | .g, .zero => .h | .g, .a => .one | .g, .b => .h | .g, .c => .one | .g, .d => .one
  | .g, .e => .h | .g, .f => .one | .g, .g => .one | .g, .h => .h | .g, .one => .one
  | .h, .zero => .g | .h, .a => .a | .h, .b => .f | .h, .c => .one | .h, .d => .one
  | .h, .e => .a | .h, .f => .f | .h, .g => .g | .h, .h => .one | .h, .one => .one
  | .one, y => y

/-- Sasaki-type operation table $\Cap$ on `TenElementIOML`. -/
def capTable : TenElementIOML → TenElementIOML → TenElementIOML
  | .zero, _ => .zero
  | .a, .zero => .zero | .a, .a => .a | .a, .b => .zero | .a, .c => .c | .a, .d => .d
  | .a, .e => .e | .a, .f => .g | .a, .g => .g | .a, .h => .e | .a, .one => .a
  | .b, .zero => .zero | .b, .a => .zero | .b, .b => .b | .b, .c => .c | .b, .d => .d
  | .b, .e => .zero | .b, .f => .b | .b, .g => .zero | .b, .h => .b | .b, .one => .b
  | .c, .zero => .zero | .c, .d => .zero | .c, .one => .c | .c, y => y
  | .d, .zero => .zero | .d, .c => .zero | .d, .one => .d | .d, y => y
  | .e, .zero => .zero | .e, .a => .e | .e, .b => .zero | .e, .c => .c | .e, .d => .d
  | .e, .e => .e | .e, .f => .zero | .e, .g => .zero | .e, .h => .e | .e, .one => .e
  | .f, .zero => .zero | .f, .a => .g | .f, .b => .b | .f, .c => .c | .f, .d => .d
  | .f, .e => .zero | .f, .f => .f | .f, .g => .g | .f, .h => .b | .f, .one => .f
  | .g, .zero => .zero | .g, .a => .g | .g, .b => .zero | .g, .c => .c | .g, .d => .d
  | .g, .e => .zero | .g, .f => .g | .g, .g => .g | .g, .h => .zero | .g, .one => .g
  | .h, .zero => .zero | .h, .a => .e | .h, .b => .b | .h, .c => .c | .h, .d => .d
  | .h, .e => .e | .h, .f => .b | .h, .g => .zero | .h, .h => .h | .h, .one => .h
  | .one, y => y

/-- BE preorder $x \le y \iff x \to y = 1$ on `TenElementIOML`. -/
instance instLE : LE TenElementIOML := ⟨fun x y ↦ impTable x y = .one⟩
/-- Decidability of `≤` on `TenElementIOML`. -/
instance instDecidableLE (x y : TenElementIOML) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- `TenElementIOML` forms a BE algebra under `impTable`. -/
instance instBEAlgebra : BEAlgebra TenElementIOML where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `TenElementIOML` forms a bounded BE algebra with bottom `zero`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra TenElementIOML where
  zero_le x := by cases x <;> rfl
/-- `TenElementIOML` forms an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra TenElementIOML where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def]; cases x <;> rfl

@[simp] lemma imp_eq (x y : TenElementIOML) : imp x y = impTable x y := rfl
@[simp] lemma bCompl_eq (x : TenElementIOML) : bCompl x = impTable x .zero := by
  rw [bCompl_def]; rfl
/-- The derived operation `cap` on `TenElementIOML` agrees with `capTable` in all 100 entries. -/
@[simp] theorem cap_eq (x y : TenElementIOML) : cap x y = capTable x y := by
  rw [cap_def]; simp only [bCompl_eq, imp_eq]; cases x <;> cases y <;> rfl

/-- `TenElementIOML` is an implicative-ortholattice (verifies `(Impl)`). -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice TenElementIOML where
  imp_imp_eq_left x y := by cases x <;> cases y <;> rfl
/-- `TenElementIOML` satisfies `(IOM)` ($x \Cap (y \to x) = x$). -/
lemma isIOM : IsIOM TenElementIOML := by
  rw [isIOM_iff]; intro x y; rw [cap_eq, imp_eq]; cases x <;> cases y <;> rfl
/-- `TenElementIOML` is an implicative-orthomodular lattice. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice TenElementIOML :=
  ImplicativeOrthomodularLattice.ofIsIOM isIOM
/-- `TenElementIOML` is an implicative-orthomodular algebra. -/
instance instImplicativeOrthomodularAlgebra : ImplicativeOrthomodularAlgebra TenElementIOML :=
  ImplicativeOrthomodularLattice.toImplicativeOrthomodularAlgebra
/-- `TenElementIOML` is a quantum-Wajsberg algebra. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra TenElementIOML :=
  ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra
/-- `TenElementIOML` is a pre-Wajsberg algebra. -/
instance instPreWajsbergAlgebra : PreWajsbergAlgebra TenElementIOML :=
  ImplicativeOrthomodularLattice.toPreWajsbergAlgebra
/-- `TenElementIOML` is a meta-Wajsberg algebra. -/
instance instMetaWajsbergAlgebra : MetaWajsbergAlgebra TenElementIOML :=
  ImplicativeOrthomodularLattice.toMetaWajsbergAlgebra

/-- Witness that `TenElementIOML` is non-Boolean: $a \Cap c \neq c \Cap a$ and
$a \Cap c \neq a \odot c$. -/
theorem cap_a_c_ne_cap_c_a_and_ne_odot :
    cap TenElementIOML.a .c ≠ cap .c .a ∧ cap TenElementIOML.a .c ≠ odot .a .c := by
  rw [odot_def]; simp only [cap_eq, bCompl_eq, imp_eq]; decide

/-- Counterexample on `TenElementIOML` refuting the uncomplemented identity
$\forall x\, y\, z,\; x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)) = x$. -/
theorem not_prop46_part4_printed :
    ¬ ∀ x y z : TenElementIOML,
      cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (imp (bCompl z) (bCompl x))) = x :=
  not_forall_cup_cup_bCompl_imp_unrepaired

end TenElementIOML

namespace Ortholattice
/-- Canonical `ImplicativeOrthomodularLattice` instance on `Ortholattice.Implicative L` for any
orthomodular lattice `L`. -/
instance instImplicativeOrthomodularLatticeImplicative {L : Type*}
    [A : ComplOrthomodularLattice L] :
    ImplicativeOrthomodularLattice (Ortholattice.Implicative L) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice A

@[simp] lemma implicative_cap {L : Type*} [A : Ortholattice L] (x y : L) :
    cap (toImplicative L x) (toImplicative L y) =
      toImplicative L (_root_.Ortholattice.sasakiProj y x) :=
  toImplicativeOrtholattice_cap A x y
end Ortholattice

/-- Sharpness witness ($\mathbf{IOML} \subsetneq \mathbf{IOL}$): the six-element benzene
implicative-ortholattice `BenzeneO6` admits no compatible `ImplicativeOrthomodularLattice`
structure. -/
theorem BenzeneO6.not_exists_implicativeOrthomodularLattice :
    ¬ ∃ A : ImplicativeOrthomodularLattice (Ortholattice.Implicative BenzeneO6),
      A.toImplicativeOrtholattice = Ortholattice.instImplicativeOrtholatticeImplicative := by
  rintro ⟨A, hA⟩
  have hbase : A.toInvolutiveBEAlgebra =
      Ortholattice.instImplicativeOrtholatticeImplicative.toInvolutiveBEAlgebra :=
    congrArg (fun I : ImplicativeOrtholattice _ ↦ I.toInvolutiveBEAlgebra) hA
  have hqw2 : @SatisfiesQW2 (Ortholattice.Implicative BenzeneO6)
      Ortholattice.instImplicativeOrtholatticeImplicative.toInvolutiveBEAlgebra := by
    rw [← hbase]; exact @ImplicativeOrthomodularLattice.satisfiesQW2 _ A
  exact BenzeneO6.not_satisfiesQW2_implicative hqw2

namespace ClosedSubmodule

section HilbertSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
/-- Canonical implicative-orthomodular lattice structure on closed linear subspaces
`ClosedSubmodule 𝕜 E` of a Hilbert space `E`, with $K \to L = (K \sqcap L^{\perp})^{\perp}$. -/
@[instance_reducible] def implicativeOrthomodularLattice :
    ImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice inferInstance
end HilbertSpace

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def e1Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable def lineInEuclideanFin2 (t : ℝ) :
    ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  toSubmodule := ℝ ∙ (e0Vec + t • e1Vec)
  isClosed' := (ℝ ∙ (e0Vec + t • e1Vec)).isClosed_of_finiteDimensional

private lemma lineInEuclideanFin2_injective : Function.Injective lineInEuclideanFin2 := by
  intro s t hst
  have hortho := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2))
  have h00 : inner ℝ e0Vec e0Vec = 1 := by simp [e0Vec]
  have h11 : inner ℝ e1Vec e1Vec = 1 := by simp [e1Vec]
  have h01 : inner ℝ e0Vec e1Vec = 0 := by simpa [e0Vec, e1Vec] using hortho 0 1
  have h10 : inner ℝ e1Vec e0Vec = 0 := by simpa [e0Vec, e1Vec] using hortho 1 0
  have hmem : e0Vec + s • e1Vec ∈ (lineInEuclideanFin2 t).toSubmodule :=
    hst ▸ Submodule.mem_span_singleton_self _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hc1 : c = 1 := by
    have hin := congrArg (inner ℝ e0Vec) hc
    rw [smul_add, smul_smul, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h00, h01, mul_one, mul_zero, mul_zero, add_zero, add_zero] at hin
    exact hin
  have hct : c * t = s := by
    have hin := congrArg (inner ℝ e1Vec) hc
    rw [smul_add, smul_smul, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h10, h11, mul_zero, mul_one, mul_one, zero_add, zero_add] at hin
    exact hin
  rw [hc1, one_mul] at hct; exact hct.symm

/-- The implicative-orthomodular lattice of closed subspaces of `EuclideanSpace ℝ (Fin 2)` is
infinite. -/
instance infinite_implicative_euclideanFin2 :
    Infinite (Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  Infinite.of_injective (fun t : ℝ ↦ Ortholattice.toImplicative _ (lineInEuclideanFin2 t))
    ((Ortholattice.toImplicative _).injective.comp lineInEuclideanFin2_injective)

/-- On `Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))`, `cap` is
non-commutative, witnessing an infinite non-Boolean `ImplicativeOrthomodularLattice`. -/
theorem exists_cap_ne_implicative_euclideanFin2 :
    ∃ X Y : Ortholattice.Implicative (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))),
      cap X Y ≠ cap Y X := by
  obtain ⟨K, L, hKL⟩ := _root_.ClosedSubmodule.exists_qmvCap_ne_euclideanFin2
  refine ⟨Ortholattice.toImplicative _ K, Ortholattice.toImplicative _ L, fun heq ↦ hKL ?_⟩
  rw [ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap,
    ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap]
  exact (Ortholattice.toImplicative _).injective
    (by simpa only [Ortholattice.implicative_cap] using heq)
end ClosedSubmodule

end Papers.arxiv_2401_12845

end
