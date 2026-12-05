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

public import Papers.arxiv_2401_12845.ImplicativeBE

/-!
# Implicative-Orthomodular Softlattices and Widelattices

This module formalizes Section 5 of Lavinia Corina Ciungu, *Implicative-orthomodular lattices*
(`arXiv:2401.12845v1`), introducing implicative-orthomodular softlattices
(`ImplicativeOrthomodularSoftlattice`) and implicative-orthomodular widelattices
(`ImplicativeOrthomodularWidelattice`) over involutive BE algebras satisfying `(QW₂)`.

## Main declarations

- `InvolutiveBEAlgebra.IsPom`, `InvolutiveBEAlgebra.oplus_odot_bCompl_odot_eq_cup_odot`,
  `InvolutiveBEAlgebra.isPom_iff_cup_odot`, `InvolutiveBEAlgebra.cup_odot_eq_iff_satisfiesQW2`,
  `InvolutiveBEAlgebra.isPom_iff_satisfiesQW2`, `InvolutiveBEAlgebra.equivOrthomodularSoftlattice`,
  `InvolutiveBEAlgebra.equivOrthomodularWidelattice`: condition `(Pom)` and OMSL/OMWL bridges.
- `ImplicativeOrthomodularSoftlattice`, `ImplicativeOrthomodularWidelattice`,
  `ImplicativeOrthomodularSoftlattice.equivOrthomodularSoftlattice`,
  `ImplicativeOrthomodularWidelattice.equivOrthomodularWidelattice`: typeclasses and definitional
  equivalences with `OrthomodularSoftlattice` and `OrthomodularWidelattice`.
- `InvolutiveBEAlgebra.isImplicative_of_satisfiesQW2_of_isIG`,
  `InvolutiveBEAlgebra.satisfiesQW1_iff_satisfiesQW2_of_isIG`,
  `InvolutiveBEAlgebra.qw_tfae_of_isIG`, `InvolutiveBEAlgebra.iomsl_iff_ioml`,
  `ImplicativeOrthomodularSoftlattice.equivPreWajsbergAndSoft`,
  `ImplicativeOrthomodularSoftlattice.equivQuantumWajsbergAndSoft`,
  `ImplicativeOrthomodularSoftlattice.equivImplicativeOrtholatticeQW2`: `IOMSL` equivalences.
- `InvolutiveBEAlgebra.satisfiesQW1_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.iomwl_iff_qw_and_isIAbsI`,
  `ImplicativeOrthomodularWidelattice.toQuantumWajsbergAlgebra`,
  `ImplicativeOrthomodularWidelattice.toMetaWajsbergAlgebra`,
  `ImplicativeOrthomodularWidelattice.equivQuantumWajsbergIAbsI`,
  `ImplicativeOrthomodularWidelattice.equivQuantumWajsbergAndWide`: `IOMWL` structure.
- `Bool.instImplicativeOrthomodularSoftlattice`, `Bool.instImplicativeOrthomodularWidelattice`,
  `MetaWNotPreW.isMetaWajsberg_and_not_iomwl`, `SixElementIOMWL`: concrete instances and witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12845v1`), Section 5:
- Preliminaries (lines 913–920): `InvolutiveBEAlgebra.oplus_odot_bCompl_odot_eq_cup_odot`,
  `InvolutiveBEAlgebra.oplus_odot_bCompl_odot_eq_iff`, `InvolutiveBEAlgebra.IsPom`,
  `InvolutiveBEAlgebra.isPom_iff_cup_odot`, `InvolutiveBEAlgebra.cup_odot_eq_iff_isIOM''`,
  `InvolutiveBEAlgebra.cup_odot_eq_iff_satisfiesQW2`, `InvolutiveBEAlgebra.isPom_iff_isIOM''`,
  `InvolutiveBEAlgebra.isPom_iff_satisfiesQW2`, `InvolutiveBEAlgebra.equivOrthomodularSoftlattice`,
  `InvolutiveBEAlgebra.equivOrthomodularWidelattice`.
- `\label{gioml-20}`, `\label{gioml-30}`: `ImplicativeOrthomodularSoftlattice`,
  `ImplicativeOrthomodularWidelattice`,
  `ImplicativeOrthomodularSoftlattice.equivOrthomodularSoftlattice`,
  `ImplicativeOrthomodularWidelattice.equivOrthomodularWidelattice`.
- `\label{gioml-90}`, `\label{gioml-100}`:
  `InvolutiveBEAlgebra.isImplicative_of_satisfiesQW2_of_isIG`,
  `InvolutiveBEAlgebra.satisfiesQW1_of_satisfiesQW2_of_isIG`,
  `InvolutiveBEAlgebra.satisfiesQW2_of_satisfiesQW1_of_isIG`,
  `InvolutiveBEAlgebra.satisfiesQW1_iff_satisfiesQW2_of_isIG`,
  `InvolutiveBEAlgebra.qw_tfae_of_isIG`, `ImplicativeOrthosoftlattice.qw_tfae`,
  `ImplicativeOrthomodularSoftlattice.equivPreWajsbergAndSoft`,
  `ImplicativeOrthomodularSoftlattice.equivQuantumWajsbergAndSoft`,
  `InvolutiveBEAlgebra.iomsl_iff_ioml`,
  `ImplicativeOrthomodularSoftlattice.equivImplicativeOrtholatticeQW2`.
- `\label{gioml-150}`, `\label{gioml-160}`:
  `InvolutiveBEAlgebra.imp_imp_bCompl_imp_bCompl_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_imp_imp_left_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_imp_bCompl_imp_imp_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_bCompl_imp_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_bCompl_swap_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_bCompl_imp_self_of_satisfiesQW2`,
  `InvolutiveBEAlgebra.imp_imp_bCompl_imp_eq_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.imp_imp_bCompl_imp_bCompl_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_bCompl_bCompl_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_self_subst_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.imp_bCompl_imp_bCompl_right_of_satisfiesQW2_of_isIAbsI`.
- `\label{gioml-170}`,
  `\label{gioml-210}`: `InvolutiveBEAlgebra.satisfiesQW1_of_satisfiesQW2_of_isIAbsI`,
  `InvolutiveBEAlgebra.iomwl_iff_qw_and_isIAbsI`,
  `ImplicativeOrthomodularWidelattice.toQuantumWajsbergAlgebra`,
  `ImplicativeOrthomodularWidelattice.toMetaWajsbergAlgebra`,
  `ImplicativeOrthomodularWidelattice.equivQuantumWajsbergIAbsI`,
  `ImplicativeOrthomodularWidelattice.equivQuantumWajsbergAndWide`,
  `MetaWNotPreW.isMetaWajsberg_and_not_iomwl`, `SixElementIOMWL`, `SixElementIOMWL.cap_eq`,
  `SixElementIOMWL.not_isImplicative`, `SixElementIOMWL.not_isIG`.

## Formalization Notes

Three intermediate algebraic statements in Section 5 contain complement-placement typos in the
compiled TeX where the proof explicitly specifies the intended substitution:
1. **Lemma 5.10(5) (`\label{gioml-150}`, lines 1046–1048)**: The printed second antecedent writes
   $((y \to z^*) \to (x \to ((y \to z^*) \to (x \to (y \to (y \to z^*)^*))^*)))^*$, omitting $^*$
   on $(y \to (y \to z^*)^*)^*$ and placing $^*$ on $(x \to \cdots)$ rather than on
   $((y \to z^*) \to (x \to (y \to (y \to z^*)^*)^*))$. Refuted on `Bool`
   (`Bool.imp_printed_subst_ne`) and `SixElementIOMWL` (`SixElementIOMWL.imp_printed_subst_ne`);
   the proof substitution (line 1074) into Lemma 5.10(3) yields
   `InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2`.
2. **Lemma 5.11(3) (`\label{gioml-160}`, line 1082)**: The printed LHS
   $x \to (y^* \to (y \to ((x \to y) \to ((y \to z)^* \to (x \to (x \to y)^*)))))$ omits two outer
   complements and writes $(y \to z)^*$ for $y \to z^*$. Refuted on `Bool`
   (`Bool.imp_bCompl_imp_uncomplemented_ne`) and `SixElementIOMWL`
   (`SixElementIOMWL.imp_bCompl_imp_uncomplemented_ne`); the proof substitution (line 1108) into
   Lemma 5.11(2) yields `InvolutiveBEAlgebra.imp_bCompl_imp_subst_of_satisfiesQW2_of_isIAbsI`.
3. **Lemma 5.11(5) (`\label{gioml-160}`, lines 1084–1085)**: The printed RHS reads
   $(x \to (x \to y^*)) \to y$, omitting $^*$ on $(x \to y^*)^*$. Refuted on `Bool`
   (`Bool.imp_bCompl_imp_rhs_uncomplemented_ne`) and `SixElementIOMWL`
   (`SixElementIOMWL.imp_bCompl_imp_rhs_uncomplemented_ne`); the proof substitution (line 1110)
   into Lemma 5.11(4) yields
   `InvolutiveBEAlgebra.imp_bCompl_imp_self_subst_of_satisfiesQW2_of_isIAbsI`.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

namespace Papers.arxiv_2401_12845

open Papers.arxiv_2401_12845.InvolutiveBEAlgebra

namespace InvolutiveBEAlgebra

section Pom
variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Identical equality $(x \odot y) \oplus ((x \odot y)^* \odot x) = x \Cup (x \odot y)$. -/
theorem oplus_odot_bCompl_odot_eq_cup_odot (x y : X) :
    oplus (odot x y) (odot (bCompl (odot x y)) x) = cup x (odot x y) := by
  rw [oplus_def, odot_def (bCompl (odot x y)) x, bCompl_imp_bCompl, bCompl_imp_bCompl, ← cup_def]
/-- Pointwise equivalence between $(x \odot y) \oplus ((x \odot y)^* \odot x) = x$ and
$x \Cup (x \odot y) = x$. -/
theorem oplus_odot_bCompl_odot_eq_iff (x y : X) :
    oplus (odot x y) (odot (bCompl (odot x y)) x) = x ↔ cup x (odot x y) = x := by
  rw [oplus_odot_bCompl_odot_eq_cup_odot]

variable (X) in
/-- Orthomodular multiplication-disjunction axiom `(Pom)`:
$(x \odot y) \oplus ((x \odot y)^* \odot x) = x$ for all $x, y \in X$. -/
def IsPom : Prop := ∀ x y : X, oplus (odot x y) (odot (bCompl (odot x y)) x) = x
variable (X) in
/-- Definitional unfolding of `InvolutiveBEAlgebra.IsPom`. -/
lemma isPom_def : IsPom X = (∀ x y : X, oplus (odot x y) (odot (bCompl (odot x y)) x) = x) := rfl
@[simp, grind =] lemma isPom_iff :
    IsPom X ↔ ∀ x y : X, oplus (odot x y) (odot (bCompl (odot x y)) x) = x := Iff.rfl

/-- Equivalence of `(Pom)` with $x \Cup (x \odot y) = x$ for all $x, y \in X$. -/
theorem isPom_iff_cup_odot : IsPom X ↔ ∀ x y : X, cup x (odot x y) = x := by
  simp only [isPom_iff, oplus_odot_bCompl_odot_eq_iff]
/-- Equivalence of $\forall x\, y,\, x \Cup (x \odot y) = x$ with `(IOM'')`. -/
theorem cup_odot_eq_iff_isIOM'' : (∀ x y : X, cup x (odot x y) = x) ↔ IsIOM'' X := by
  rw [isIOM''_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ by rw [odot_def]; exact h x (bCompl y)⟩
  have hx := h x (bCompl y); rwa [odot_def, bCompl_bCompl] at hx
/-- Equivalence of $\forall x\, y,\, x \Cup (x \odot y) = x$ with `(QW₂)`. -/
theorem cup_odot_eq_iff_satisfiesQW2 : (∀ x y : X, cup x (odot x y) = x) ↔ SatisfiesQW2 X :=
  cup_odot_eq_iff_isIOM''.trans (satisfiesQW2_iff_isIOM.trans isIOM_iff_isIOM'').symm
/-- Equivalence of `(Pom)` with `(IOM'')` in any involutive BE algebra. -/
theorem isPom_iff_isIOM'' : IsPom X ↔ IsIOM'' X := isPom_iff_cup_odot.trans cup_odot_eq_iff_isIOM''
/-- Equivalence of `(Pom)` with `(QW₂)` in any involutive BE algebra. -/
theorem isPom_iff_satisfiesQW2 : IsPom X ↔ SatisfiesQW2 X :=
  isPom_iff_cup_odot.trans cup_odot_eq_iff_satisfiesQW2
/-- Equivalence of `(Pom) ∧ (G)` with `(QW₂) ∧ (iG)` in any involutive BE algebra. -/
theorem omsl_iff_satisfiesQW2_and_isIG :
    (IsPom X ∧ ∀ x : X, odot x x = x) ↔ (SatisfiesQW2 X ∧ IsIG X) :=
  and_congr isPom_iff_satisfiesQW2 isIG_iff_odot_self.symm
/-- Equivalence of `(Pom) ∧ (m-Pabs-i)` with `(QW₂) ∧ (Iabs-i)` in any involutive BE algebra. -/
theorem omwl_iff_satisfiesQW2_and_isIAbsI :
    (IsPom X ∧ ∀ x y : X, odot x (oplus (oplus x x) y) = x) ↔ (SatisfiesQW2 X ∧ IsIAbsI X) :=
  and_congr isPom_iff_satisfiesQW2 isIAbsI_iff_odot_oplus_oplus.symm
end Pom

/-- Equivalence of `(Pom)` with the left-orthomodular law across $\Phi$ into
`InvolutiveLeftMBEAlgebra`. -/
theorem isPom_iff_mOdot_mOplus_mCompl_mOdot {X : Type*} (A : InvolutiveBEAlgebra X) :
    @IsPom X A ↔ ∀ x y : X, @LeftMBEAlgebra.mOplus X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra
      (@LeftMBEAlgebra.mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y)
      (@LeftMBEAlgebra.mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra
        (@LeftMBEAlgebra.mCompl X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra
          (@LeftMBEAlgebra.mOdot X A.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y)) x) = x := by
  let : InvolutiveBEAlgebra X := A
  simp only [isPom_iff, toInvolutiveLeftMBEAlgebra_mOdot, toInvolutiveLeftMBEAlgebra_mCompl,
    toInvolutiveLeftMBEAlgebra_mOplus]

section SoftAndWideCalculus
variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Any involutive BE algebra satisfying `(QW₂)` and `(iG)` is implicative (`(Impl)`). -/
theorem isImplicative_of_satisfiesQW2_of_isIG (hqw : SatisfiesQW2 X) (hig : IsIG X) :
    BEAlgebra.IsImplicative X := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  have hig' := isIG_iff_imp_bCompl_self.1 hig
  rw [BEAlgebra.isImplicative_iff]; intro x y
  calc imp (imp x y) x
      = imp (imp x y) (imp (imp x (bCompl (imp x y))) (bCompl (imp x y))) := by
        rw [← cup_def, hiom'' x y]
    _ = imp (imp x (bCompl (imp x y))) (imp (imp x y) (bCompl (imp x y))) := imp_left_comm _ _ _
    _ = x := by rw [hig' (imp x y), ← cup_def, hiom'' x y]

/-- In an involutive BE algebra, `(QW₂)` and `(iG)` imply `(QW₁)`. -/
theorem satisfiesQW1_of_satisfiesQW2_of_isIG (hqw : SatisfiesQW2 X) (hig : IsIG X) :
    SatisfiesQW1 X := by
  have himp := BEAlgebra.isImplicative_iff.1 (isImplicative_of_satisfiesQW2_of_isIG hqw hig)
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  rw [satisfiesQW1_iff]; intro x y
  calc imp x (cap x y)
      = imp (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl x)))
          (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y))) := by
        rw [himp (bCompl x) (bCompl y), bCompl_bCompl, cap_def]
    _ = imp (bCompl (imp x (bCompl (imp y x)))) (bCompl (imp y (bCompl (imp y x)))) := by
        rw [bCompl_imp_bCompl x y, imp_bCompl_comm (imp y x) x, imp_bCompl_comm (imp y x) y]
    _ = imp x (cup y (bCompl (imp y x))) := by rw [bCompl_imp_bCompl, imp_left_comm, ← cup_def]
    _ = imp x y := by rw [hiom'' y x]

/-- In an involutive BE algebra, `(QW₁)` and `(iG)` imply `(QW₂)`. -/
theorem satisfiesQW2_of_satisfiesQW1_of_isIG (hqw : SatisfiesQW1 X) (hig : IsIG X) :
    SatisfiesQW2 X := by
  have himp := BEAlgebra.isImplicative_iff.1 (isImplicative_of_satisfiesQW1_of_isIG hqw hig)
  have hqw1 := satisfiesQW1_iff.1 hqw; have hig' := isIG_iff_imp_bCompl_self.1 hig
  have hcomm : ∀ u v : X, imp u (cap (bCompl v) u) = imp u (bCompl v) := fun u v ↦ by
    have h0 := hqw1 u (imp v (bCompl u))
    have hcup : cup (bCompl u) (bCompl (imp v (bCompl u))) = cup v (bCompl u) := by
      rw [cup_def, bCompl_imp_bCompl, imp_bCompl_comm v u, himp u (bCompl v),
        ← imp_bCompl_comm v u, imp_bCompl_comm u (imp v (bCompl u)), ← cup_def]
    rwa [cap_eq_bCompl_cup_bCompl, hcup, ← bCompl_bCompl v, ← cap_eq_bCompl_cup_bCompl,
      bCompl_bCompl, imp_left_comm u, hig' u, imp_bCompl_comm] at h0
  refine satisfiesQW2_iff_isIOM.2 (isIOM_iff_isIOM''.2 (isIOM''_iff.2 fun x y ↦ ?_))
  have h1 := hcomm (imp x y) (bCompl x)
  rwa [bCompl_bCompl, himp x y, cap_eq_bCompl_cup_bCompl, imp_bCompl_comm (imp x y),
    cup_def (bCompl x), bCompl_imp_bCompl, himp x y, ← cup_def] at h1

/-- Under `(iG)`, axioms `(QW₁)` and `(QW₂)` are equivalent in an involutive BE algebra. -/
theorem satisfiesQW1_iff_satisfiesQW2_of_isIG (hig : IsIG X) : SatisfiesQW1 X ↔ SatisfiesQW2 X :=
  ⟨fun h ↦ satisfiesQW2_of_satisfiesQW1_of_isIG h hig,
   fun h ↦ satisfiesQW1_of_satisfiesQW2_of_isIG h hig⟩
/-- Under `(iG)`, axioms `(QW₁)`, `(QW₂)`, and `(QW)` are pairwise equivalent. -/
theorem qw_tfae_of_isIG (hig : IsIG X) :
    List.TFAE [SatisfiesQW1 X, SatisfiesQW2 X,
      ∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)] := by
  tfae_have 1 ↔ 2 := satisfiesQW1_iff_satisfiesQW2_of_isIG hig
  tfae_have 3 ↔ 1 := qw_iff_satisfiesQW1_and_satisfiesQW2.trans
    (and_iff_left_of_imp fun h ↦ satisfiesQW2_of_satisfiesQW1_of_isIG h hig)
  tfae_finish
/-- Predicate intersection $\mathbf{IOMSL} = \mathbf{preW} \cap \mathbf{IOSL}$. -/
theorem iomsl_iff_preWajsberg_and_isIG : (SatisfiesQW2 X ∧ IsIG X) ↔ (SatisfiesQW1 X ∧ IsIG X) :=
  and_congr_left fun hig ↦ (satisfiesQW1_iff_satisfiesQW2_of_isIG hig).symm
/-- Predicate intersection $\mathbf{IOMSL} = \mathbf{QW} \cap \mathbf{IOSL}$. -/
theorem iomsl_iff_qw_and_isIG :
    (SatisfiesQW2 X ∧ IsIG X) ↔
      ((∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ∧ IsIG X) := by
  rw [qw_iff_satisfiesQW1_and_satisfiesQW2]
  exact ⟨fun ⟨hqw, hig⟩ ↦ ⟨⟨satisfiesQW1_of_satisfiesQW2_of_isIG hqw hig, hqw⟩, hig⟩,
    fun ⟨⟨_, hqw⟩, hig⟩ ↦ ⟨hqw, hig⟩⟩
/-- Predicate equivalence between `IOMSL` (`(QW₂) ∧ (iG)`) and `IOML` (`(Impl) ∧ (QW₂)`). -/
theorem iomsl_iff_ioml : (SatisfiesQW2 X ∧ IsIG X) ↔ (BEAlgebra.IsImplicative X ∧ SatisfiesQW2 X) :=
  ⟨fun ⟨hqw, hig⟩ ↦ ⟨isImplicative_of_satisfiesQW2_of_isIG hqw hig, hqw⟩,
   fun ⟨himp, hqw⟩ ↦ ⟨hqw, isIG_of_isImplicative himp⟩⟩

/-- Under `(QW₂)`, $(y \to (x \to y^*)^*) \to (z \to (x \to y^*)^*) = z \to y$. -/
theorem imp_imp_bCompl_imp_bCompl_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp y (bCompl (imp x (bCompl y)))) (imp z (bCompl (imp x (bCompl y)))) = imp z y := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  rw [← imp_cup, imp_bCompl_comm x y, hiom'' y (bCompl x)]
/-- Under `(QW₂)`, $((x \to y) \to y) \to ((x \to y) \to z) = y \to z$. -/
theorem imp_imp_imp_left_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp (imp x y) y) (imp (imp x y) z) = imp y z := by
  simpa only [bCompl_bCompl, bCompl_imp_bCompl] using
    imp_imp_bCompl_imp_bCompl_of_satisfiesQW2 hqw x (bCompl y) (bCompl z)
/-- Under `(QW₂)`, $(x \to (y \to z^*)) \to (x \to (y \to (x \to (y \to z^*))^*))^* =
(x \to y^*)^*$. -/
theorem imp_imp_bCompl_imp_imp_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp x (imp y (bCompl z)))
      (bCompl (imp x (imp y (bCompl (imp x (imp y (bCompl z))))))) =
      bCompl (imp x (bCompl y)) := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  rw [imp_imp_eq_bCompl_imp_bCompl_imp x y (bCompl z),
    imp_imp_eq_bCompl_imp_bCompl_imp x y (bCompl (imp _ (bCompl z))), imp_bCompl_comm, ← cup_def]
  exact hiom'' (bCompl (imp x (bCompl y))) (bCompl z)
/-- Under `(QW₂)`, $(x \to y^*) \to (z \to (x \to (x \to y^*)^*)^*) = z \to x$. -/
theorem imp_bCompl_imp_bCompl_imp_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp x (bCompl y)) (imp z (bCompl (imp x (bCompl (imp x (bCompl y)))))) = imp z x := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  rw [imp_left_comm, imp_bCompl_comm (imp x (bCompl y)), ← cup_def, hiom'' x (bCompl y)]
/-- Under `(QW₂)`, setting $u = (y \to z^*) \to (x \to (y \to (y \to z^*)^*)^*)$, one has
$u \to ((y \to z^*) \to (x \to u^*))^* = ((y \to z^*) \to x^*)^*$. -/
theorem imp_bCompl_imp_subst_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    let u := imp (imp y (bCompl z)) (imp x (bCompl (imp y (bCompl (imp y (bCompl z))))))
    imp u (bCompl (imp (imp y (bCompl z)) (imp x (bCompl u)))) =
      bCompl (imp (imp y (bCompl z)) (bCompl x)) :=
  imp_imp_bCompl_imp_imp_of_satisfiesQW2 hqw (imp y (bCompl z)) x
    (imp y (bCompl (imp y (bCompl z))))
/-- Under `(QW₂)`, $(y \to z^*) \to (x \to (y \to (y \to z^*)^*)^*) = x \to y$. -/
theorem imp_bCompl_imp_bCompl_swap_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp y (bCompl z)) (imp x (bCompl (imp y (bCompl (imp y (bCompl z)))))) = imp x y :=
  imp_bCompl_imp_bCompl_imp_of_satisfiesQW2 hqw y z x
/-- Under `(QW₂)`, $(x \to y) \to ((y \to z^*) \to (x \to (x \to y)^*))^* =
((y \to z^*) \to x^*)^*$. -/
theorem imp_bCompl_imp_bCompl_imp_self_of_satisfiesQW2 (hqw : SatisfiesQW2 X) (x y z : X) :
    imp (imp x y) (bCompl (imp (imp y (bCompl z)) (imp x (bCompl (imp x y))))) =
      bCompl (imp (imp y (bCompl z)) (bCompl x)) := by
  have h5 := imp_bCompl_imp_subst_of_satisfiesQW2 hqw x y z; dsimp only at h5
  rwa [imp_bCompl_imp_bCompl_swap_of_satisfiesQW2 hqw x y z] at h5

/-- Under `(QW₂)` and `(Iabs-i)`, $((x \to y^*) \to (z \to y)) \to (x \to y^*) = x \to y^*$. -/
theorem imp_imp_bCompl_imp_eq_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y z : X) :
    imp (imp (imp x (bCompl y)) (imp z y)) (imp x (bCompl y)) = imp x (bCompl y) := by
  have h0 := (isIAbsI_iff.1 hiabs) (imp x (bCompl y))
    (imp (imp y (bCompl (imp x (bCompl y)))) (bCompl z))
  rwa [imp_left_comm (imp x (bCompl y)) (imp y (bCompl (imp x (bCompl y)))) (bCompl z),
    imp_bCompl_comm (imp x (bCompl y)) z,
    imp_imp_bCompl_imp_bCompl_of_satisfiesQW2 hqw x y z] at h0
/-- Under `(QW₂)` and `(Iabs-i)`, $x \to (y \to (y^* \to ((x \to y^*) \to z^*))^*) = x \to y^*$. -/
theorem imp_imp_bCompl_imp_bCompl_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y z : X) :
    imp x (imp y (bCompl (imp (bCompl y) (imp (imp x (bCompl y)) (bCompl z))))) =
      imp x (bCompl y) := by
  rw [imp_bCompl_comm (imp x (bCompl y)) z, imp_imp_eq_bCompl_imp_bCompl_imp (bCompl y) z,
    bCompl_imp_bCompl (imp (bCompl y) (bCompl z)) (imp x (bCompl y)), bCompl_imp_bCompl y z,
    imp_imp_eq_bCompl_imp_bCompl_imp x y, bCompl_imp_bCompl]
  exact imp_imp_bCompl_imp_eq_of_satisfiesQW2_of_isIAbsI hqw hiabs x y z
/-- Under `(QW₂)` and `(Iabs-i)`,
$x \to (y^* \to (y \to ((x \to y) \to ((y \to z^*) \to (x \to (x \to y)^*))^*))^*) = x \to y$. -/
theorem imp_bCompl_imp_subst_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y z : X) :
    imp x (imp (bCompl y) (bCompl (imp y (imp (imp x y)
      (bCompl (imp (imp y (bCompl z)) (imp x (bCompl (imp x y))))))))) = imp x y := by
  simpa only [bCompl_bCompl] using
    imp_imp_bCompl_imp_bCompl_of_satisfiesQW2_of_isIAbsI hqw hiabs x (bCompl y)
      (imp (imp y (bCompl z)) (imp x (bCompl (imp x y))))
/-- Under `(QW₂)` and `(Iabs-i)`, $x \to (y^* \to (y \to ((y \to z^*) \to x^*)^*)^*) = x \to y$. -/
theorem imp_bCompl_imp_bCompl_bCompl_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y z : X) :
    imp x (imp (bCompl y) (bCompl (imp y (bCompl (imp (imp y (bCompl z)) (bCompl x)))))) =
      imp x y := by
  have h3 := imp_bCompl_imp_subst_of_satisfiesQW2_of_isIAbsI hqw hiabs x y z
  rwa [imp_bCompl_imp_bCompl_imp_self_of_satisfiesQW2 hqw x y z] at h3
/-- Under `(QW₂)` and `(Iabs-i)`, setting $w = x \to (x \to y^*)^*$, one has
$w \to (y^* \to (y \to ((y \to x^*) \to w^*)^*)^*) = w \to y$. -/
theorem imp_bCompl_imp_self_subst_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y : X) :
    imp (imp x (bCompl (imp x (bCompl y))))
      (imp (bCompl y) (bCompl (imp y (bCompl (imp (imp y (bCompl x))
        (bCompl (imp x (bCompl (imp x (bCompl y)))))))))) =
      imp (imp x (bCompl (imp x (bCompl y)))) y :=
  imp_bCompl_imp_bCompl_bCompl_of_satisfiesQW2_of_isIAbsI hqw hiabs
    (imp x (bCompl (imp x (bCompl y)))) y x
/-- Under `(QW₂)` and `(Iabs-i)`,
$(x \to (x \to y^*)^*) \to (y^* \to (y \to x^*)^*) = (x \to (x \to y^*)^*) \to y$. -/
theorem imp_bCompl_imp_bCompl_right_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) (x y : X) :
    imp (imp x (bCompl (imp x (bCompl y)))) (imp (bCompl y) (bCompl (imp y (bCompl x)))) =
      imp (imp x (bCompl (imp x (bCompl y)))) y := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  have hx : imp (imp y (bCompl x)) (bCompl (imp x (bCompl (imp x (bCompl y))))) = x := by
    rw [imp_bCompl_comm (imp y (bCompl x)), imp_bCompl_comm y x, ← cup_def]
    exact hiom'' x (bCompl y)
  have h5 := imp_bCompl_imp_self_subst_of_satisfiesQW2_of_isIAbsI hqw hiabs x y; rwa [hx] at h5

/-- In an involutive BE algebra, `(QW₂)` and `(Iabs-i)` imply `(QW₁)`. -/
theorem satisfiesQW1_of_satisfiesQW2_of_isIAbsI (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) :
    SatisfiesQW1 X := by
  have hiom'' := isIOM''_iff.1 (isIOM_iff_isIOM''.1 (satisfiesQW2_iff_isIOM.1 hqw))
  have haux : ∀ u v : X,
      imp (bCompl v) (bCompl (imp u (bCompl (imp u (bCompl v))))) = imp (bCompl v) u :=
    fun u v ↦ by
      have h6 := imp_bCompl_imp_bCompl_right_of_satisfiesQW2_of_isIAbsI hqw hiabs u v
      rw [imp_bCompl_comm v u, imp_left_comm, ← cup_def, hiom'' u (bCompl v)] at h6
      rw [imp_bCompl_comm, bCompl_bCompl, h6]
  rw [satisfiesQW1_iff]; intro x y
  have hx := haux y (bCompl x); rwa [bCompl_bCompl, bCompl_imp_bCompl_imp_self] at hx
/-- Predicate equivalence between `IOMWL` (`(QW₂) ∧ (Iabs-i)`) and `(QW) ∧ (Iabs-i)`. -/
theorem iomwl_iff_qw_and_isIAbsI :
    (SatisfiesQW2 X ∧ IsIAbsI X) ↔
      ((∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ∧ IsIAbsI X) := by
  rw [qw_iff_satisfiesQW1_and_satisfiesQW2]
  exact ⟨fun ⟨hqw, hiabs⟩ ↦ ⟨⟨satisfiesQW1_of_satisfiesQW2_of_isIAbsI hqw hiabs, hqw⟩, hiabs⟩,
    fun ⟨⟨_, hqw⟩, hiabs⟩ ↦ ⟨hqw, hiabs⟩⟩
/-- Any involutive BE algebra satisfying `(QW₂)` and `(Iabs-i)` satisfies `(QW₃)` and `(Iabs-i)`. -/
theorem isMetaWajsberg_and_isIAbsI_of_satisfiesQW2_of_isIAbsI
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) : IsMetaWajsberg X ∧ IsIAbsI X :=
  ⟨isMetaWajsberg_of_satisfiesQW1 (satisfiesQW1_of_satisfiesQW2_of_isIAbsI hqw hiabs), hiabs⟩
end SoftAndWideCalculus

end InvolutiveBEAlgebra

namespace ImplicativeOrthosoftlattice
/-- In any implicative-orthosoftlattice, `(QW₁)` and `(QW₂)` are equivalent. -/
theorem satisfiesQW1_iff_satisfiesQW2 (X : Type*) [ImplicativeOrthosoftlattice X] :
    SatisfiesQW1 X ↔ SatisfiesQW2 X := satisfiesQW1_iff_satisfiesQW2_of_isIG isIG
/-- In any implicative-orthosoftlattice, `(QW₁)`, `(QW₂)`, and `(QW)` are equivalent. -/
theorem qw_tfae (X : Type*) [ImplicativeOrthosoftlattice X] :
    List.TFAE [SatisfiesQW1 X, SatisfiesQW2 X,
      ∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)] :=
  qw_tfae_of_isIG isIG
end ImplicativeOrthosoftlattice

/-- An *implicative-orthomodular softlattice* (`IOMSL`) is an implicative-orthomodular algebra
(`InvolutiveBEAlgebra` satisfying `(QW₂)`) that also satisfies `(iG)`: $x^* \to x = x$. -/
class ImplicativeOrthomodularSoftlattice (X : Type*)
    extends ImplicativeOrthomodularAlgebra X where
  /-- Axiom `(iG)`: $x^* \to x = x$. -/
  bCompl_imp_self (x : X) : BEAlgebra.imp (BoundedBEAlgebra.bCompl x) x = x

/-- An *implicative-orthomodular widelattice* (`IOMWL`) is an implicative-orthomodular algebra
(`InvolutiveBEAlgebra` satisfying `(QW₂)`) that also satisfies `(Iabs-i)`:
$(x \to (x \to y)) \to x = x$. -/
class ImplicativeOrthomodularWidelattice (X : Type*)
    extends ImplicativeOrthomodularAlgebra X where
  /-- Axiom `(Iabs-i)`: $(x \to (x \to y)) \to x = x$. -/
  imp_imp_imp_self (x y : X) : BEAlgebra.imp (BEAlgebra.imp x (BEAlgebra.imp x y)) x = x

attribute [grind =]
  ImplicativeOrthomodularSoftlattice.bCompl_imp_self
  ImplicativeOrthomodularWidelattice.imp_imp_imp_self

namespace ImplicativeOrthomodularWidelattice
variable {X : Type*}

/-- Extensionality for `ImplicativeOrthomodularWidelattice` instances on the same carrier `X`. -/
@[ext] theorem ext {A B : ImplicativeOrthomodularWidelattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeOrthomodularAlgebra.ext h1 h0 himp
/-- Every `ImplicativeOrthomodularWidelattice` is an `ImplicativeOrthowidelattice`. -/
instance (priority := 100) toImplicativeOrthowidelattice
    [ImplicativeOrthomodularWidelattice X] : ImplicativeOrthowidelattice X where
  imp_imp_imp_self := ImplicativeOrthomodularWidelattice.imp_imp_imp_self
/-- Construct an `ImplicativeOrthomodularWidelattice` from `(QW₂)` and `(Iabs-i)`. -/
@[instance_reducible] def ofSatisfiesQW2OfIsIAbsI [InvolutiveBEAlgebra X]
    (hqw : SatisfiesQW2 X) (hiabs : IsIAbsI X) : ImplicativeOrthomodularWidelattice X where
  imp_cap_cap_right := satisfiesQW2_iff.1 hqw
  imp_imp_imp_self := isIAbsI_iff.1 hiabs
/-- Every `ImplicativeOrthomodularWidelattice` satisfies `IsIAbsI`. -/
lemma isIAbsI [ImplicativeOrthomodularWidelattice X] : IsIAbsI X := isIAbsI_iff.2 imp_imp_imp_self
/-- Every `ImplicativeOrthomodularWidelattice` satisfies `(Pom)`. -/
lemma isPom [ImplicativeOrthomodularWidelattice X] : IsPom X :=
  isPom_iff_satisfiesQW2.2 ImplicativeOrthomodularAlgebra.satisfiesQW2
/-- Every `ImplicativeOrthomodularWidelattice` satisfies `(QW₁)`. -/
theorem satisfiesQW1 [ImplicativeOrthomodularWidelattice X] : SatisfiesQW1 X :=
  satisfiesQW1_of_satisfiesQW2_of_isIAbsI ImplicativeOrthomodularAlgebra.satisfiesQW2 isIAbsI
/-- Every `ImplicativeOrthomodularWidelattice` is a `QuantumWajsbergAlgebra`. -/
instance (priority := 100) toQuantumWajsbergAlgebra
    [A : ImplicativeOrthomodularWidelattice X] : QuantumWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_cap := qw_iff_satisfiesQW1_and_satisfiesQW2.2
    ⟨satisfiesQW1, ImplicativeOrthomodularAlgebra.satisfiesQW2⟩
/-- Every `ImplicativeOrthomodularWidelattice` is a `PreWajsbergAlgebra`. -/
instance (priority := 100) toPreWajsbergAlgebra
    [ImplicativeOrthomodularWidelattice X] : PreWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toPreWajsbergAlgebra inferInstance
/-- Every `ImplicativeOrthomodularWidelattice` satisfies `(QW₃)` (`IsMetaWajsberg`). -/
theorem isMetaWajsberg [ImplicativeOrthomodularWidelattice X] : IsMetaWajsberg X :=
  isMetaWajsberg_of_satisfiesQW1 satisfiesQW1
/-- Every `ImplicativeOrthomodularWidelattice` is a `MetaWajsbergAlgebra`. -/
instance (priority := 100) toMetaWajsbergAlgebra
    [ImplicativeOrthomodularWidelattice X] : MetaWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toMetaWajsbergAlgebra inferInstance

/-- Associates an `OrthomodularWidelattice` to an `ImplicativeOrthomodularWidelattice` via
$x \sqcap y := x \odot y$, $x \sqcup y := x \oplus y$, $\top := 1$, $\bot := 0$, $x^c := x^*$. -/
@[instance_reducible] def toOrthomodularWidelattice
    (A : ImplicativeOrthomodularWidelattice X) : OrthomodularWidelattice X :=
  let : ImplicativeOrthomodularWidelattice X := A
  { toOrthowidelattice := ImplicativeOrthowidelattice.toOrthowidelattice inferInstance
    inf_sup_compl_inf := isPom_iff.1 isPom }
@[simp] lemma toOrthomodularWidelattice_top (A : ImplicativeOrthomodularWidelattice X) :
    @Top.top X A.toOrthomodularWidelattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toOrthomodularWidelattice_bot (A : ImplicativeOrthomodularWidelattice X) :
    @Bot.bot X A.toOrthomodularWidelattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toOrthomodularWidelattice_inf (A : ImplicativeOrthomodularWidelattice X) (x y : X) :
    @Min.min X A.toOrthomodularWidelattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthomodularWidelattice_sup (A : ImplicativeOrthomodularWidelattice X) (x y : X) :
    @Max.max X A.toOrthomodularWidelattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthomodularWidelattice_compl (A : ImplicativeOrthomodularWidelattice X) (x : X) :
    @Compl.compl X A.toOrthomodularWidelattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl

/-- Bundled equivalence between implicative-orthomodular widelattices and quantum-Wajsberg algebras
verifying `(Iabs-i)`. -/
def equivQuantumWajsbergIAbsI (X : Type*) :
    ImplicativeOrthomodularWidelattice X ≃
      { A : QuantumWajsbergAlgebra X // @IsIAbsI X A.toInvolutiveBEAlgebra } where
  toFun A := ⟨@toQuantumWajsbergAlgebra X A, @isIAbsI X A⟩
  invFun p := @ofSatisfiesQW2OfIsIAbsI X p.1.toInvolutiveBEAlgebra
    (@QuantumWajsbergAlgebra.satisfiesQW2 X p.1) p.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv _ := Subtype.ext (QuantumWajsbergAlgebra.ext rfl rfl fun _ _ ↦ rfl)
@[simp] lemma equivQuantumWajsbergIAbsI_apply (A : ImplicativeOrthomodularWidelattice X) :
    (equivQuantumWajsbergIAbsI X A).1 = @toQuantumWajsbergAlgebra X A := rfl
@[simp] lemma equivQuantumWajsbergIAbsI_symm_apply
    (p : { A : QuantumWajsbergAlgebra X // @IsIAbsI X A.toInvolutiveBEAlgebra }) :
    (equivQuantumWajsbergIAbsI X).symm p = @ofSatisfiesQW2OfIsIAbsI X p.1.toInvolutiveBEAlgebra
      (@QuantumWajsbergAlgebra.satisfiesQW2 X p.1) p.2 := rfl

/-- Construct an `ImplicativeOrthomodularWidelattice` from compatible `QuantumWajsbergAlgebra` and
`ImplicativeOrthowidelattice` structures. -/
@[instance_reducible] def ofQuantumWajsbergAndWide (Q : QuantumWajsbergAlgebra X)
    (W : ImplicativeOrthowidelattice X) (h : Q.toInvolutiveBEAlgebra = W.toInvolutiveBEAlgebra) :
    ImplicativeOrthomodularWidelattice X :=
  have hqw2 : @SatisfiesQW2 X W.toInvolutiveBEAlgebra := by
    have hq := @QuantumWajsbergAlgebra.satisfiesQW2 X Q; rwa [h] at hq
  @ofSatisfiesQW2OfIsIAbsI X W.toInvolutiveBEAlgebra hqw2 (@ImplicativeOrthowidelattice.isIAbsI X W)
/-- Bundled class-intersection equivalence $\mathbf{IOMWL} = \mathbf{QW} \cap \mathbf{IOWL}$. -/
def equivQuantumWajsbergAndWide (X : Type*) :
    ImplicativeOrthomodularWidelattice X ≃
      { P : QuantumWajsbergAlgebra X × ImplicativeOrthowidelattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := ⟨(@toQuantumWajsbergAlgebra X A, @toImplicativeOrthowidelattice X A), rfl⟩
  invFun P := ofQuantumWajsbergAndWide P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := by rintro ⟨⟨Q, W⟩, h⟩; cases Q; cases W; cases h; rfl
@[simp] lemma equivQuantumWajsbergAndWide_apply_fst (A : ImplicativeOrthomodularWidelattice X) :
    (equivQuantumWajsbergAndWide X A).1.1 = @toQuantumWajsbergAlgebra X A := rfl
@[simp] lemma equivQuantumWajsbergAndWide_apply_snd (A : ImplicativeOrthomodularWidelattice X) :
    (equivQuantumWajsbergAndWide X A).1.2 = @toImplicativeOrthowidelattice X A := rfl
@[simp] lemma equivQuantumWajsbergAndWide_symm_apply
    (P : { P : QuantumWajsbergAlgebra X × ImplicativeOrthowidelattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivQuantumWajsbergAndWide X).symm P = ofQuantumWajsbergAndWide P.1.1 P.1.2 P.2 := rfl
end ImplicativeOrthomodularWidelattice

namespace OrthomodularWidelattice
variable {X : Type*}
/-- Associates an `ImplicativeOrthomodularWidelattice` to an `OrthomodularWidelattice` via
$x \to y := (x \sqcap y^c)^c$, $1 := \top$, and $0 := \bot$. -/
@[instance_reducible] def toImplicativeOrthomodularWidelattice
    (L : OrthomodularWidelattice X) : ImplicativeOrthomodularWidelattice X :=
  let W := Orthowidelattice.toImplicativeOrthowidelattice L.toOrthowidelattice
  have hpom : @IsPom X W.toInvolutiveBEAlgebra :=
    (@isPom_iff X W.toInvolutiveBEAlgebra).2 fun x y ↦ by
      simpa only [Orthowidelattice.toImplicativeOrthowidelattice_odot,
        Orthowidelattice.toImplicativeOrthowidelattice_bCompl,
        Orthowidelattice.toImplicativeOrthowidelattice_oplus] using L.inf_sup_compl_inf x y
  @ImplicativeOrthomodularWidelattice.ofSatisfiesQW2OfIsIAbsI X W.toInvolutiveBEAlgebra
    ((@isPom_iff_satisfiesQW2 X W.toInvolutiveBEAlgebra).1 hpom)
    (@ImplicativeOrthowidelattice.isIAbsI X W)
@[simp] lemma toImplicativeOrthomodularWidelattice_one (L : OrthomodularWidelattice X) :
    @One.one X (toImplicativeOrthomodularWidelattice L).toOne = @Top.top X L.toTop := rfl
@[simp] lemma toImplicativeOrthomodularWidelattice_zero (L : OrthomodularWidelattice X) :
    @Zero.zero X (toImplicativeOrthomodularWidelattice L).toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma toImplicativeOrthomodularWidelattice_imp (L : OrthomodularWidelattice X) (x y : X) :
    @imp X (toImplicativeOrthomodularWidelattice L).toBEAlgebra x y =
      @Compl.compl X L.toCompl (@Min.min X L.toMin x (@Compl.compl X L.toCompl y)) := rfl
lemma toImplicativeOrthomodularWidelattice_bCompl (L : OrthomodularWidelattice X) (x : X) :
    @bCompl X (toImplicativeOrthomodularWidelattice L).toBoundedBEAlgebra x =
      @Compl.compl X L.toCompl x :=
  Orthowidelattice.toImplicativeOrthowidelattice_bCompl L.toOrthowidelattice x
lemma toImplicativeOrthomodularWidelattice_odot (L : OrthomodularWidelattice X) (x y : X) :
    @odot X (toImplicativeOrthomodularWidelattice L).toInvolutiveBEAlgebra x y =
      @Min.min X L.toMin x y :=
  Orthowidelattice.toImplicativeOrthowidelattice_odot L.toOrthowidelattice x y
lemma toImplicativeOrthomodularWidelattice_oplus (L : OrthomodularWidelattice X) (x y : X) :
    @oplus X (toImplicativeOrthomodularWidelattice L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y :=
  Orthowidelattice.toImplicativeOrthowidelattice_oplus L.toOrthowidelattice x y
end OrthomodularWidelattice

namespace ImplicativeOrthomodularWidelattice
/-- Definitional equivalence between implicative-orthomodular widelattices and orthomodular
widelattices on `X`. -/
def equivOrthomodularWidelattice (X : Type*) :
    ImplicativeOrthomodularWidelattice X ≃ OrthomodularWidelattice X where
  toFun := toOrthomodularWidelattice
  invFun := OrthomodularWidelattice.toImplicativeOrthomodularWidelattice
  left_inv A :=
    ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv L :=
    OrthomodularWidelattice.ext
      (funext₂ (OrthomodularWidelattice.toImplicativeOrthomodularWidelattice_odot L))
      (funext₂ (OrthomodularWidelattice.toImplicativeOrthomodularWidelattice_oplus L))
      rfl rfl (funext (OrthomodularWidelattice.toImplicativeOrthomodularWidelattice_bCompl L))
@[simp] lemma equivOrthomodularWidelattice_apply {X : Type*}
    (A : ImplicativeOrthomodularWidelattice X) :
    equivOrthomodularWidelattice X A = A.toOrthomodularWidelattice := rfl
@[simp] lemma equivOrthomodularWidelattice_symm_apply {X : Type*} (L : OrthomodularWidelattice X) :
    (equivOrthomodularWidelattice X).symm L =
      OrthomodularWidelattice.toImplicativeOrthomodularWidelattice L := rfl
end ImplicativeOrthomodularWidelattice

namespace ImplicativeOrthomodularSoftlattice
variable {X : Type*}

/-- Extensionality for `ImplicativeOrthomodularSoftlattice` instances on the same carrier `X`. -/
@[ext] theorem ext {A B : ImplicativeOrthomodularSoftlattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeOrthomodularAlgebra.ext h1 h0 himp
/-- Every `ImplicativeOrthomodularSoftlattice` is an `ImplicativeOrthosoftlattice`. -/
instance (priority := 100) toImplicativeOrthosoftlattice
    [ImplicativeOrthomodularSoftlattice X] : ImplicativeOrthosoftlattice X where
  bCompl_imp_self := ImplicativeOrthomodularSoftlattice.bCompl_imp_self
/-- Construct an `ImplicativeOrthomodularSoftlattice` from `(QW₂)` and `(iG)`. -/
@[instance_reducible] def ofSatisfiesQW2OfIsIG [InvolutiveBEAlgebra X]
    (hqw : SatisfiesQW2 X) (hig : IsIG X) : ImplicativeOrthomodularSoftlattice X where
  imp_cap_cap_right := satisfiesQW2_iff.1 hqw
  bCompl_imp_self := isIG_iff.1 hig
/-- Every `ImplicativeOrthomodularSoftlattice` satisfies `IsIG`. -/
lemma isIG [ImplicativeOrthomodularSoftlattice X] : IsIG X := isIG_iff.2 bCompl_imp_self
/-- Every `ImplicativeOrthomodularSoftlattice` satisfies `(Pom)`. -/
lemma isPom [ImplicativeOrthomodularSoftlattice X] : IsPom X :=
  isPom_iff_satisfiesQW2.2 ImplicativeOrthomodularAlgebra.satisfiesQW2
/-- Every `ImplicativeOrthomodularSoftlattice` is an `ImplicativeOrtholattice`. -/
instance (priority := 100) toImplicativeOrtholattice
    [A : ImplicativeOrthomodularSoftlattice X] : ImplicativeOrtholattice X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_imp_eq_left := BEAlgebra.isImplicative_iff.1
    (isImplicative_of_satisfiesQW2_of_isIG ImplicativeOrthomodularAlgebra.satisfiesQW2 isIG)
/-- Every `ImplicativeOrthomodularSoftlattice` is an `ImplicativeOrthomodularWidelattice`. -/
instance (priority := 100) toImplicativeOrthomodularWidelattice
    [ImplicativeOrthomodularSoftlattice X] : ImplicativeOrthomodularWidelattice X where
  imp_imp_imp_self := ImplicativeOrtholattice.imp_imp_imp_self

/-- Associates an `OrthomodularSoftlattice` to an `ImplicativeOrthomodularSoftlattice` via
$x \sqcap y := x \odot y$, $x \sqcup y := x \oplus y$, $\top := 1$, $\bot := 0$, $x^c := x^*$. -/
@[instance_reducible] def toOrthomodularSoftlattice
    (A : ImplicativeOrthomodularSoftlattice X) : OrthomodularSoftlattice X :=
  let : ImplicativeOrthomodularSoftlattice X := A
  { toOrthosoftlattice := ImplicativeOrthosoftlattice.toOrthosoftlattice inferInstance
    inf_sup_compl_inf := isPom_iff.1 isPom }
@[simp] lemma toOrthomodularSoftlattice_top (A : ImplicativeOrthomodularSoftlattice X) :
    @Top.top X A.toOrthomodularSoftlattice.toTop = @One.one X A.toOne := rfl
@[simp] lemma toOrthomodularSoftlattice_bot (A : ImplicativeOrthomodularSoftlattice X) :
    @Bot.bot X A.toOrthomodularSoftlattice.toBot = @Zero.zero X A.toZero := rfl
@[simp] lemma toOrthomodularSoftlattice_inf (A : ImplicativeOrthomodularSoftlattice X) (x y : X) :
    @Min.min X A.toOrthomodularSoftlattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthomodularSoftlattice_sup (A : ImplicativeOrthomodularSoftlattice X) (x y : X) :
    @Max.max X A.toOrthomodularSoftlattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := rfl
@[simp] lemma toOrthomodularSoftlattice_compl (A : ImplicativeOrthomodularSoftlattice X) (x : X) :
    @Compl.compl X A.toOrthomodularSoftlattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := rfl

/-- Construct an `ImplicativeOrthomodularSoftlattice` from compatible `PreWajsbergAlgebra` and
`ImplicativeOrthosoftlattice` structures. -/
@[instance_reducible] def ofPreWajsbergAndSoft (P : PreWajsbergAlgebra X)
    (S : ImplicativeOrthosoftlattice X) (h : P.toInvolutiveBEAlgebra = S.toInvolutiveBEAlgebra) :
    ImplicativeOrthomodularSoftlattice X :=
  have hqw1 : @SatisfiesQW1 X S.toInvolutiveBEAlgebra := by
    have hp := @PreWajsbergAlgebra.satisfiesQW1 X P; rwa [h] at hp
  @ofSatisfiesQW2OfIsIG X S.toInvolutiveBEAlgebra
    (@satisfiesQW2_of_satisfiesQW1_of_isIG X S.toInvolutiveBEAlgebra hqw1
      (@ImplicativeOrthosoftlattice.isIG X S)) (@ImplicativeOrthosoftlattice.isIG X S)
/-- Bundled class-intersection equivalence $\mathbf{IOMSL} = \mathbf{preW} \cap \mathbf{IOSL}$. -/
def equivPreWajsbergAndSoft (X : Type*) :
    ImplicativeOrthomodularSoftlattice X ≃
      { P : PreWajsbergAlgebra X × ImplicativeOrthosoftlattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := let : ImplicativeOrthomodularSoftlattice X := A; ⟨(inferInstance, inferInstance), rfl⟩
  invFun P := ofPreWajsbergAndSoft P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := by rintro ⟨⟨W, S⟩, h⟩; cases W; cases S; cases h; rfl
@[simp] lemma equivPreWajsbergAndSoft_apply_fst (A : ImplicativeOrthomodularSoftlattice X) :
    (equivPreWajsbergAndSoft X A).1.1 =
      @ImplicativeOrthomodularWidelattice.toPreWajsbergAlgebra X
        (@toImplicativeOrthomodularWidelattice X A) := rfl
@[simp] lemma equivPreWajsbergAndSoft_apply_snd (A : ImplicativeOrthomodularSoftlattice X) :
    (equivPreWajsbergAndSoft X A).1.2 = @toImplicativeOrthosoftlattice X A := rfl
@[simp] lemma equivPreWajsbergAndSoft_symm_apply
    (P : { P : PreWajsbergAlgebra X × ImplicativeOrthosoftlattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivPreWajsbergAndSoft X).symm P = ofPreWajsbergAndSoft P.1.1 P.1.2 P.2 := rfl

/-- Construct an `ImplicativeOrthomodularSoftlattice` from compatible `QuantumWajsbergAlgebra` and
`ImplicativeOrthosoftlattice` structures. -/
@[instance_reducible] def ofQuantumWajsbergAndSoft (Q : QuantumWajsbergAlgebra X)
    (S : ImplicativeOrthosoftlattice X) (h : Q.toInvolutiveBEAlgebra = S.toInvolutiveBEAlgebra) :
    ImplicativeOrthomodularSoftlattice X :=
  have hqw2 : @SatisfiesQW2 X S.toInvolutiveBEAlgebra := by
    have hq := @QuantumWajsbergAlgebra.satisfiesQW2 X Q; rwa [h] at hq
  @ofSatisfiesQW2OfIsIG X S.toInvolutiveBEAlgebra hqw2 (@ImplicativeOrthosoftlattice.isIG X S)
/-- Bundled class-intersection equivalence $\mathbf{IOMSL} = \mathbf{QW} \cap \mathbf{IOSL}$. -/
def equivQuantumWajsbergAndSoft (X : Type*) :
    ImplicativeOrthomodularSoftlattice X ≃
      { P : QuantumWajsbergAlgebra X × ImplicativeOrthosoftlattice X //
        P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra } where
  toFun A := let : ImplicativeOrthomodularSoftlattice X := A; ⟨(inferInstance, inferInstance), rfl⟩
  invFun P := ofQuantumWajsbergAndSoft P.1.1 P.1.2 P.2
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv := by rintro ⟨⟨Q, S⟩, h⟩; cases Q; cases S; cases h; rfl
@[simp] lemma equivQuantumWajsbergAndSoft_apply_fst (A : ImplicativeOrthomodularSoftlattice X) :
    (equivQuantumWajsbergAndSoft X A).1.1 =
      @ImplicativeOrthomodularWidelattice.toQuantumWajsbergAlgebra X
        (@toImplicativeOrthomodularWidelattice X A) := rfl
@[simp] lemma equivQuantumWajsbergAndSoft_apply_snd (A : ImplicativeOrthomodularSoftlattice X) :
    (equivQuantumWajsbergAndSoft X A).1.2 = @toImplicativeOrthosoftlattice X A := rfl
@[simp] lemma equivQuantumWajsbergAndSoft_symm_apply
    (P : { P : QuantumWajsbergAlgebra X × ImplicativeOrthosoftlattice X //
      P.1.toInvolutiveBEAlgebra = P.2.toInvolutiveBEAlgebra }) :
    (equivQuantumWajsbergAndSoft X).symm P = ofQuantumWajsbergAndSoft P.1.1 P.1.2 P.2 := rfl

/-- Bundled equivalence between implicative-orthomodular softlattices and implicative-ortholattices
satisfying `(QW₂)` (implicative-orthomodular lattices). -/
def equivImplicativeOrtholatticeQW2 (X : Type*) :
    ImplicativeOrthomodularSoftlattice X ≃
      { A : ImplicativeOrtholattice X // @SatisfiesQW2 X A.toInvolutiveBEAlgebra } where
  toFun A :=
    ⟨@toImplicativeOrtholattice X A,
     @ImplicativeOrthomodularAlgebra.satisfiesQW2 X A.toImplicativeOrthomodularAlgebra⟩
  invFun p := @ofSatisfiesQW2OfIsIG X p.1.toInvolutiveBEAlgebra p.2
    (@isIG_of_isImplicative X p.1.toInvolutiveBEAlgebra
      (@ImplicativeOrtholattice.isImplicative X p.1))
  left_inv _ := ext rfl rfl fun _ _ ↦ rfl
  right_inv _ := Subtype.ext (ImplicativeOrtholattice.ext rfl rfl fun _ _ ↦ rfl)
@[simp] lemma equivImplicativeOrtholatticeQW2_apply (A : ImplicativeOrthomodularSoftlattice X) :
    (equivImplicativeOrtholatticeQW2 X A).1 = @toImplicativeOrtholattice X A := rfl
@[simp] lemma equivImplicativeOrtholatticeQW2_symm_apply
    (p : { A : ImplicativeOrtholattice X // @SatisfiesQW2 X A.toInvolutiveBEAlgebra }) :
    (equivImplicativeOrtholatticeQW2 X).symm p =
      @ofSatisfiesQW2OfIsIG X p.1.toInvolutiveBEAlgebra p.2
        (@isIG_of_isImplicative X p.1.toInvolutiveBEAlgebra
          (@ImplicativeOrtholattice.isImplicative X p.1)) := rfl
end ImplicativeOrthomodularSoftlattice

namespace OrthomodularSoftlattice
variable {X : Type*}
/-- Associates an `ImplicativeOrthomodularSoftlattice` to an `OrthomodularSoftlattice` via
$x \to y := (x \sqcap y^c)^c$, $1 := \top$, and $0 := \bot$. -/
@[instance_reducible] def toImplicativeOrthomodularSoftlattice
    (L : OrthomodularSoftlattice X) : ImplicativeOrthomodularSoftlattice X :=
  let S := Orthosoftlattice.toImplicativeOrthosoftlattice L.toOrthosoftlattice
  have hpom : @IsPom X S.toInvolutiveBEAlgebra :=
    (@isPom_iff X S.toInvolutiveBEAlgebra).2 fun x y ↦ by
      simpa only [Orthosoftlattice.toImplicativeOrthosoftlattice_odot,
        Orthosoftlattice.toImplicativeOrthosoftlattice_bCompl,
        Orthosoftlattice.toImplicativeOrthosoftlattice_oplus] using L.inf_sup_compl_inf x y
  @ImplicativeOrthomodularSoftlattice.ofSatisfiesQW2OfIsIG X S.toInvolutiveBEAlgebra
    ((@isPom_iff_satisfiesQW2 X S.toInvolutiveBEAlgebra).1 hpom)
    (@ImplicativeOrthosoftlattice.isIG X S)
@[simp] lemma toImplicativeOrthomodularSoftlattice_one (L : OrthomodularSoftlattice X) :
    @One.one X (toImplicativeOrthomodularSoftlattice L).toOne = @Top.top X L.toTop := rfl
@[simp] lemma toImplicativeOrthomodularSoftlattice_zero (L : OrthomodularSoftlattice X) :
    @Zero.zero X (toImplicativeOrthomodularSoftlattice L).toZero = @Bot.bot X L.toBot := rfl
@[simp] lemma toImplicativeOrthomodularSoftlattice_imp (L : OrthomodularSoftlattice X) (x y : X) :
    @imp X (toImplicativeOrthomodularSoftlattice L).toBEAlgebra x y =
      @Compl.compl X L.toCompl (@Min.min X L.toMin x (@Compl.compl X L.toCompl y)) := rfl
lemma toImplicativeOrthomodularSoftlattice_bCompl (L : OrthomodularSoftlattice X) (x : X) :
    @bCompl X (toImplicativeOrthomodularSoftlattice L).toBoundedBEAlgebra x =
      @Compl.compl X L.toCompl x :=
  Orthosoftlattice.toImplicativeOrthosoftlattice_bCompl L.toOrthosoftlattice x
lemma toImplicativeOrthomodularSoftlattice_odot (L : OrthomodularSoftlattice X) (x y : X) :
    @odot X (toImplicativeOrthomodularSoftlattice L).toInvolutiveBEAlgebra x y =
      @Min.min X L.toMin x y :=
  Orthosoftlattice.toImplicativeOrthosoftlattice_odot L.toOrthosoftlattice x y
lemma toImplicativeOrthomodularSoftlattice_oplus (L : OrthomodularSoftlattice X) (x y : X) :
    @oplus X (toImplicativeOrthomodularSoftlattice L).toInvolutiveBEAlgebra x y =
      @Max.max X L.toMax x y :=
  Orthosoftlattice.toImplicativeOrthosoftlattice_oplus L.toOrthosoftlattice x y
end OrthomodularSoftlattice

namespace ImplicativeOrthomodularSoftlattice
/-- Definitional equivalence between implicative-orthomodular softlattices and orthomodular
softlattices on `X`. -/
def equivOrthomodularSoftlattice (X : Type*) :
    ImplicativeOrthomodularSoftlattice X ≃ OrthomodularSoftlattice X where
  toFun := toOrthomodularSoftlattice
  invFun := OrthomodularSoftlattice.toImplicativeOrthomodularSoftlattice
  left_inv A :=
    ext rfl rfl fun x y ↦ (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm
  right_inv L :=
    OrthomodularSoftlattice.ext
      (funext₂ (OrthomodularSoftlattice.toImplicativeOrthomodularSoftlattice_odot L))
      (funext₂ (OrthomodularSoftlattice.toImplicativeOrthomodularSoftlattice_oplus L))
      rfl rfl (funext (OrthomodularSoftlattice.toImplicativeOrthomodularSoftlattice_bCompl L))
@[simp] lemma equivOrthomodularSoftlattice_apply {X : Type*}
    (A : ImplicativeOrthomodularSoftlattice X) :
    equivOrthomodularSoftlattice X A = A.toOrthomodularSoftlattice := rfl
@[simp] lemma equivOrthomodularSoftlattice_symm_apply {X : Type*} (L : OrthomodularSoftlattice X) :
    (equivOrthomodularSoftlattice X).symm L =
      OrthomodularSoftlattice.toImplicativeOrthomodularSoftlattice L := rfl
end ImplicativeOrthomodularSoftlattice

namespace InvolutiveBEAlgebra
/-- Bundled equivalence between involutive BE algebras satisfying `(Pom)` and `(G)` and
`OrthomodularSoftlattice` structures (compatible across $\Phi$ with `equivOrthomodularAlgebra`). -/
def equivOrthomodularSoftlattice (X : Type*) :
    { A : InvolutiveBEAlgebra X // @IsPom X A ∧ ∀ x : X, @odot X A x x = x } ≃
      OrthomodularSoftlattice X :=
  Equiv.trans
    { toFun := fun p ↦ let h := (@omsl_iff_satisfiesQW2_and_isIG X p.1).1 p.2
        @ImplicativeOrthomodularSoftlattice.ofSatisfiesQW2OfIsIG X p.1 h.1 h.2
      invFun := fun A ↦ ⟨A.toInvolutiveBEAlgebra,
        (@omsl_iff_satisfiesQW2_and_isIG X A.toInvolutiveBEAlgebra).2
          ⟨@ImplicativeOrthomodularAlgebra.satisfiesQW2 X A.toImplicativeOrthomodularAlgebra,
           @ImplicativeOrthomodularSoftlattice.isIG X A⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ ImplicativeOrthomodularSoftlattice.ext rfl rfl fun _ _ ↦ rfl }
    (ImplicativeOrthomodularSoftlattice.equivOrthomodularSoftlattice X)
/-- Bundled equivalence between involutive BE algebras satisfying `(Pom)` and `(m-Pabs-i)` and
`OrthomodularWidelattice` structures (compatible across $\Phi$ with `equivOrthomodularAlgebra`). -/
def equivOrthomodularWidelattice (X : Type*) :
    { A : InvolutiveBEAlgebra X //
        @IsPom X A ∧ ∀ x y : X, @odot X A x (@oplus X A (@oplus X A x x) y) = x } ≃
      OrthomodularWidelattice X :=
  Equiv.trans
    { toFun := fun p ↦ let h := (@omwl_iff_satisfiesQW2_and_isIAbsI X p.1).1 p.2
        @ImplicativeOrthomodularWidelattice.ofSatisfiesQW2OfIsIAbsI X p.1 h.1 h.2
      invFun := fun A ↦ ⟨A.toInvolutiveBEAlgebra,
        (@omwl_iff_satisfiesQW2_and_isIAbsI X A.toInvolutiveBEAlgebra).2
          ⟨@ImplicativeOrthomodularAlgebra.satisfiesQW2 X A.toImplicativeOrthomodularAlgebra,
           @ImplicativeOrthomodularWidelattice.isIAbsI X A⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ ImplicativeOrthomodularWidelattice.ext rfl rfl fun _ _ ↦ rfl }
    (ImplicativeOrthomodularWidelattice.equivOrthomodularWidelattice X)
/-- Compatibility of `equivOrthomodularSoftlattice` with
`OrthomodularSoftlattice.equivOrthomodularAlgebra` across $\Phi$. -/
lemma equivOrthomodularSoftlattice_toLeftMBE {X : Type*}
    (p : { A : InvolutiveBEAlgebra X // @IsPom X A ∧ ∀ x : X, @odot X A x x = x }) :
    (OrthomodularSoftlattice.equivOrthomodularAlgebra X
      (equivOrthomodularSoftlattice X p)).1.toInvolutiveLeftMBEAlgebra =
      p.1.toInvolutiveLeftMBEAlgebra :=
  InvolutiveLeftMBEAlgebra.ext (toInvolutiveLeftMBEAlgebra_one p.1).symm
    (toInvolutiveLeftMBEAlgebra_zero p.1).symm
    (fun x y ↦ (toInvolutiveLeftMBEAlgebra_mOdot p.1 x y).symm)
    (fun x ↦ (toInvolutiveLeftMBEAlgebra_mCompl p.1 x).symm)
/-- Compatibility of `equivOrthomodularWidelattice` with
`OrthomodularWidelattice.equivOrthomodularAlgebra` across $\Phi$. -/
lemma equivOrthomodularWidelattice_toLeftMBE {X : Type*}
    (p : { A : InvolutiveBEAlgebra X //
      @IsPom X A ∧ ∀ x y : X, @odot X A x (@oplus X A (@oplus X A x x) y) = x }) :
    (OrthomodularWidelattice.equivOrthomodularAlgebra X
      (equivOrthomodularWidelattice X p)).1.toInvolutiveLeftMBEAlgebra =
      p.1.toInvolutiveLeftMBEAlgebra :=
  InvolutiveLeftMBEAlgebra.ext (toInvolutiveLeftMBEAlgebra_one p.1).symm
    (toInvolutiveLeftMBEAlgebra_zero p.1).symm
    (fun x y ↦ (toInvolutiveLeftMBEAlgebra_mOdot p.1 x y).symm)
    (fun x ↦ (toInvolutiveLeftMBEAlgebra_mCompl p.1 x).symm)
end InvolutiveBEAlgebra

namespace Bool
/-- Canonical two-element Boolean implicative-orthomodular softlattice structure on `Bool`. -/
instance instImplicativeOrthomodularSoftlattice : ImplicativeOrthomodularSoftlattice Bool where
  bCompl_imp_self a := by simp only [Bool.bCompl_eq, Bool.imp_eq]; cases a <;> rfl
/-- Canonical two-element Boolean implicative-orthomodular widelattice structure on `Bool`. -/
instance instImplicativeOrthomodularWidelattice : ImplicativeOrthomodularWidelattice Bool where
  imp_imp_imp_self a b := by simp only [Bool.imp_eq]; cases a <;> cases b <;> rfl
/-- Counterexample on `Bool` (`x = true, y = true, z = false`) refuting the uncomplemented inner
term in the printed substitution identity under `(QW₂)`. -/
theorem imp_printed_subst_ne :
    imp (imp (imp true (bCompl false))
      (imp true (bCompl (imp true (bCompl (imp true (bCompl false)))))))
      (bCompl (imp (imp true (bCompl false)) (imp true (imp (imp true (bCompl false))
        (bCompl (imp true (imp true (bCompl (imp true (bCompl false)))))))))) ≠
      bCompl (imp (imp true (bCompl false)) (bCompl true)) := by
  intro h; simp only [Bool.bCompl_eq, Bool.imp_eq] at h; cases h
/-- Counterexample on `Bool` (`x = true, y = false, z = false`) refuting the printed uncomplemented
identity under `(QW₂)` and `(Iabs-i)`. -/
theorem imp_bCompl_imp_uncomplemented_ne :
    imp true (imp (bCompl false) (imp false (imp (imp true false)
      (imp (bCompl (imp false false)) (imp true (bCompl (imp true false))))))) ≠
      imp true false := by
  intro h; simp only [Bool.bCompl_eq, Bool.imp_eq] at h; cases h
/-- Counterexample on `Bool` (`x = true, y = false`) refuting the printed RHS
$(x \to (x \to y^*)) \to y$ missing $^*$ on $(x \to y^*)^*$. -/
theorem imp_bCompl_imp_rhs_uncomplemented_ne :
    imp (imp true (bCompl (imp true (bCompl false)))) (imp (bCompl false)
      (bCompl (imp false (bCompl (imp (imp false (bCompl true))
        (bCompl (imp true (bCompl (imp true (bCompl false)))))))))) ≠
      imp (imp true (imp true (bCompl false))) false := by
  intro h; simp only [Bool.bCompl_eq, Bool.imp_eq] at h; cases h
end Bool

namespace MetaWNotPreW
/-- Strictness witness for $\mathbf{IOMWL} \subsetneq \mathbf{metaW}$: `MetaWNotPreW` satisfies
`(QW₃)` (`IsMetaWajsberg`) but not `(QW₂) ∧ (Iabs-i)`. -/
theorem isMetaWajsberg_and_not_iomwl :
    IsMetaWajsberg MetaWNotPreW ∧ ¬ (SatisfiesQW2 MetaWNotPreW ∧ IsIAbsI MetaWNotPreW) :=
  ⟨MetaWajsbergAlgebra.isMetaWajsberg, fun ⟨hqw, _⟩ ↦ _root_.MetaWNotPreW.not_satisfiesQW2 hqw⟩
/-- No `ImplicativeOrthomodularWidelattice` structure extends `instInvolutiveBEAlgebra` on
`MetaWNotPreW`, witnessing $\mathbf{IOMWL} \subsetneq \mathbf{metaW}$ at the bundled level. -/
theorem not_exists_implicativeOrthomodularWidelattice :
    ¬ ∃ A : ImplicativeOrthomodularWidelattice MetaWNotPreW,
        A.toInvolutiveBEAlgebra = MetaWNotPreW.instInvolutiveBEAlgebra := by
  rintro ⟨A, hA⟩
  have hqw := @ImplicativeOrthomodularAlgebra.satisfiesQW2 MetaWNotPreW
    A.toImplicativeOrthomodularAlgebra
  rw [hA] at hqw; exact _root_.MetaWNotPreW.not_satisfiesQW2 hqw
end MetaWNotPreW

/-- Six-element implicative-orthomodular widelattice $X = \{0, a, b, c, d, 1\}$ that fails `(Impl)`
and `(iG)`, witnessing $\mathbf{IOML} = \mathbf{IOMSL} \subsetneq \mathbf{IOMWL}$. -/
inductive SixElementIOMWL : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace SixElementIOMWL

instance instFintype : Fintype SixElementIOMWL where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp
instance instNontrivial : Nontrivial SixElementIOMWL := ⟨⟨.zero, .one, by decide⟩⟩
instance instZero : Zero SixElementIOMWL := ⟨.zero⟩
instance instOne : One SixElementIOMWL := ⟨.one⟩

/-- Implication table of `SixElementIOMWL`. -/
def impTable : SixElementIOMWL → SixElementIOMWL → SixElementIOMWL
  | .zero, _ => .one
  | .a, .zero | .a, .d => .d
  | .b, .zero => .c
  | .c, .zero => .b
  | .d, .zero | .d, .a => .a
  | .one, y => y
  | _, _ => .one

/-- Derived $\Cap$ table of `SixElementIOMWL`. -/
def capTable : SixElementIOMWL → SixElementIOMWL → SixElementIOMWL
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .d | .d, .a => .zero
  | _, y => y

instance instLE : LE SixElementIOMWL := ⟨fun x y ↦ impTable x y = .one⟩
instance instDecidableLE (x y : SixElementIOMWL) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))
instance instBEAlgebra : BEAlgebra SixElementIOMWL where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl
instance instBoundedBEAlgebra : BoundedBEAlgebra SixElementIOMWL where
  zero_le x := by cases x <;> rfl
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra SixElementIOMWL where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def]; cases x <;> rfl

@[simp] lemma zero_eq : (0 : SixElementIOMWL) = .zero := rfl
@[simp] lemma one_eq : (1 : SixElementIOMWL) = .one := rfl
@[simp] lemma imp_eq (x y : SixElementIOMWL) : imp x y = impTable x y := rfl
@[simp] lemma bCompl_eq (x : SixElementIOMWL) : bCompl x = impTable x .zero := by
  rw [bCompl_def]; rfl

/-- The derived operation `cap` on `SixElementIOMWL` agrees with `capTable`. -/
@[simp] theorem cap_eq (x y : SixElementIOMWL) : cap x y = capTable x y := by
  rw [cap_def]; simp only [bCompl_eq, imp_eq]; cases x <;> cases y <;> rfl
instance instImplicativeOrthomodularAlgebra : ImplicativeOrthomodularAlgebra SixElementIOMWL where
  imp_cap_cap_right x y z := by
    simp only [cap_eq, imp_eq]; cases x <;> cases y <;> cases z <;> rfl
/-- `SixElementIOMWL` is an implicative-orthomodular widelattice (and hence also a
`QuantumWajsbergAlgebra`, `PreWajsbergAlgebra`, and `MetaWajsbergAlgebra`). -/
instance instImplicativeOrthomodularWidelattice :
    ImplicativeOrthomodularWidelattice SixElementIOMWL where
  imp_imp_imp_self x y := by simp only [imp_eq]; cases x <;> cases y <;> rfl

/-- In `SixElementIOMWL`, $(b \to 0) \to b = 1$. -/
theorem imp_imp_b_zero_b : imp (imp SixElementIOMWL.b 0) .b = 1 := by
  simp only [zero_eq, one_eq, imp_eq]; rfl
/-- In `SixElementIOMWL`, $1 \neq b$. -/
theorem one_ne_b : (1 : SixElementIOMWL) ≠ .b := fun h ↦ nomatch h
/-- `SixElementIOMWL` fails `(Impl)`, so it is not an implicative-ortholattice or
implicative-orthomodular lattice. -/
theorem not_isImplicative : ¬ BEAlgebra.IsImplicative SixElementIOMWL := by
  intro h; have hb := (BEAlgebra.isImplicative_iff.1 h) .b 0
  rw [imp_imp_b_zero_b] at hb; exact one_ne_b hb
/-- `SixElementIOMWL` fails `(iG)`, so it is not an implicative-orthomodular softlattice. -/
theorem not_isIG : ¬ IsIG SixElementIOMWL := fun h ↦
  not_isImplicative
    (isImplicative_of_satisfiesQW2_of_isIG ImplicativeOrthomodularAlgebra.satisfiesQW2 h)

/-- Counterexample on `SixElementIOMWL` (`x = a, y = a, z = 0`) refuting the uncomplemented inner
term in the printed substitution identity under `(QW₂)`. -/
theorem imp_printed_subst_ne :
    imp (imp (imp SixElementIOMWL.a (bCompl 0))
          (imp .a (bCompl (imp .a (bCompl (imp .a (bCompl 0)))))))
      (bCompl (imp (imp .a (bCompl 0))
        (imp .a (imp (imp .a (bCompl 0))
          (bCompl (imp .a (imp .a (bCompl (imp .a (bCompl 0)))))))))) ≠
      bCompl (imp (imp .a (bCompl 0)) (bCompl .a)) := by
  intro h; simp only [zero_eq, bCompl_eq, imp_eq] at h; cases h
/-- Counterexample on `SixElementIOMWL` (`x = a, y = 0, z = 0`) refuting the printed uncomplemented
identity under `(QW₂)` and `(Iabs-i)`. -/
theorem imp_bCompl_imp_uncomplemented_ne :
    imp SixElementIOMWL.a (imp (bCompl 0) (imp 0 (imp (imp .a 0)
      (imp (bCompl (imp 0 0)) (imp .a (bCompl (imp .a 0))))))) ≠ imp .a 0 := by
  intro h; simp only [zero_eq, bCompl_eq, imp_eq] at h; cases h
/-- Counterexample on `SixElementIOMWL` (`x = a, y = 0`) refuting the printed RHS
$(x \to (x \to y^*)) \to y$ missing $^*$ on $(x \to y^*)^*$. -/
theorem imp_bCompl_imp_rhs_uncomplemented_ne :
    imp (imp SixElementIOMWL.a (bCompl (imp .a (bCompl 0))))
      (imp (bCompl 0) (bCompl (imp 0 (bCompl (imp (imp 0 (bCompl .a))
        (bCompl (imp .a (bCompl (imp .a (bCompl 0)))))))))) ≠
      imp (imp .a (imp .a (bCompl 0))) 0 := by
  intro h; simp only [zero_eq, bCompl_eq, imp_eq] at h; cases h

end SixElementIOMWL

end Papers.arxiv_2401_12845

end
