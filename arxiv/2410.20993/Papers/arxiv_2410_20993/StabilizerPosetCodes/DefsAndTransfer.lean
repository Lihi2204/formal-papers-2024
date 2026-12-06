module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.QuadraticExtension
public import PaperLib.InformationTheory.Quantum.StabilizerSubspace

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilizer Poset Code Definitions and Symplectic Transfer

Core definitions for stabilizer poset codes (`opPosetWeight`, `IsNonScalarError`,
`HasQuantumPosetMinDist`, `quantumPosetMinDist`, `IsPosetPureTo`, `IsPosetPure`,
`IsMDSStabilizerPosetCode`, `IsIdealPerfectStabilizerPosetCode`) and the stabilizer transfer
theory (`stabilizer_structure_facts`, `symplecticCode_image_centralizer`,
`stabilizer_transfer_self_orthogonal`, `hasQuantumPosetMinDist_transfer`,
`quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff`,
`quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff`) from Sections 1, 2.2, 3, and 4 of
Mahir Bilen Can, *"MDS Stabilizer Poset Codes"* (`arXiv:2410.20993v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2410_20993.opPosetWeight`, `Papers.arxiv_2410_20993.IsNonScalarError`,
  `Papers.arxiv_2410_20993.HasQuantumPosetMinDist`,
  `Papers.arxiv_2410_20993.quantumPosetMinDist`, `Papers.arxiv_2410_20993.IsPosetPureTo`,
  `Papers.arxiv_2410_20993.IsPosetPure`, `Papers.arxiv_2410_20993.IsMDSStabilizerPosetCode`,
  `Papers.arxiv_2410_20993.IsIdealPerfectStabilizerPosetCode`.
- `Papers.arxiv_2410_20993.stabilizer_structure_facts`,
  `Papers.arxiv_2410_20993.symplecticCode_image_centralizer`,
  `Papers.arxiv_2410_20993.stabilizer_transfer_self_orthogonal`,
  `Papers.arxiv_2410_20993.natCard_quotient_symplecticDual_eq`,
  `Papers.arxiv_2410_20993.symplecticDual_sdiff_nonempty_of_one_lt_finrank`,
  `Papers.arxiv_2410_20993.hasQuantumPosetMinDist_transfer`,
  `Papers.arxiv_2410_20993.quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff`,
  `Papers.arxiv_2410_20993.isPosetPure_iff_quantumPosetMinDist_le_symplectic`,
  `Papers.arxiv_2410_20993.isPosetPure_iff_symplecticPosetMinDist`,
  `Papers.arxiv_2410_20993.quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff`,
  `Papers.arxiv_2410_20993.natCard_quditErrorGroup_eq_pow`.

## Source correspondence

* `smds.tex` (`arXiv:2410.20993v1`):
  * Section 1 (lines 136–198, 252–256): operator `P`-weight (`opPosetWeight`), minimum quantum
    `P`-weight (`HasQuantumPosetMinDist`, `quantumPosetMinDist`), `P`-purity (`IsPosetPureTo`,
    `IsPosetPure`), MDS stabilizer `P`-code (`IsMDSStabilizerPosetCode`), and ideal-perfectness
    (`IsIdealPerfectStabilizerPosetCode`).
  * Section 2.2 (lines 378–426, Eq. (2.4) and Eq. (2.5)): error-group cardinality
    (`natCard_quditErrorGroup_eq_pow`) and stabilizer structure facts
    (`stabilizer_structure_facts`).
  * Section 4 (lines 857–907, Theorem 1.2): symplectic self-orthogonality
    (`stabilizer_transfer_self_orthogonal`), centralizer image (`symplecticCode_image_centralizer`),
    minimum-weight transfer (`hasQuantumPosetMinDist_transfer`,
    `quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff`), and `P`-pure pairwise-distance
    transfer (`quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff_iff`,
    `quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff`).

## Formalization Notes

* Following Eq. (2.4) in Section 2.2 (lines 381–383), the `n`-qudit error group
  `G_n = {ξ^c X(a) Z(b)}` over `F_q` (`q = p^m`) has exact order `p * q ^ (2 * n) =
  p ^ (2 * m * n + 1)` rather than `2 * p ^ (2 * m + 1)` (`natCard_quditErrorGroup_eq_pow`; see
  also `quditErrorGroup_card_discrepancy` in `Witnesses.lean`).
-/

public section

namespace Papers.arxiv_2410_20993

open scoped Matrix
open PaperLib

/-! ### 1. Stabilizer Poset Code Definitions -/

section NonScalarDef

/-- Predicate asserting that a complex matrix `M : Matrix V V ℂ` is not a scalar multiple of the
identity matrix. -/
@[nolint defsWithUnderscore]
def IsNonScalarError {V : Type*} [DecidableEq V] (M : Matrix V V ℂ) : Prop :=
  ¬ ∃ lam : ℂ, M = lam • (1 : Matrix V V ℂ)

/-- Definitional unfolding of `IsNonScalarError`. -/
theorem isNonScalarError_def {V : Type*} [DecidableEq V] (M : Matrix V V ℂ) :
    IsNonScalarError M ↔ ¬ ∃ lam : ℂ, M = lam • (1 : Matrix V V ℂ) :=
  Iff.rfl

end NonScalarDef

section Definitions
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- Operator `P`-weight `wt_P(g)` of an error operator `g : Matrix.quditErrorGroup α β J`,
defined as the cardinality of the lower order ideal generated by `Matrix.quditErrorOpSupport hαβ g`.
-/
@[nolint defsWithUnderscore]
noncomputable def opPosetWeight (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (g : Matrix.quditErrorGroup α β J) : ℕ :=
  Nat.card (@_root_.lowerClosure J P.toPreorder (Matrix.quditErrorOpSupport hαβ g))

/-- Definitional unfolding of `opPosetWeight`. -/
theorem opPosetWeight_def (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (g : Matrix.quditErrorGroup α β J) :
    opPosetWeight hαβ P g =
      Nat.card (@_root_.lowerClosure J P.toPreorder (Matrix.quditErrorOpSupport hαβ g)) := by
  rfl

/-- Operator `P`-weight agrees with the symplectic `P`-weight of the symplectic coordinates. -/
@[simp]
theorem opPosetWeight_eq_symplecticPosetWeight (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (g : Matrix.quditErrorGroup α β J) :
    opPosetWeight hαβ P g =
      QuantumInformation.symplecticPosetWeight P (Matrix.quditErrorGroup.toSymplecticFun hαβ g) :=
  QuantumInformation.symplecticPosetWeight_eq_opPosetWeight hαβ P g

/-- The identity operator has operator `P`-weight `0`. -/
theorem opPosetWeight_one (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J) :
    opPosetWeight hαβ P 1 = 0 := by simp

/-- Inversion preserves operator `P`-weight. -/
theorem opPosetWeight_inv (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (g : Matrix.quditErrorGroup α β J) :
    opPosetWeight hαβ P g⁻¹ = opPosetWeight hαβ P g := by simp

/-- The operator `P`-weight of any error operator is bounded by `Fintype.card J`. -/
theorem opPosetWeight_le_card (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (g : Matrix.quditErrorGroup α β J) :
    opPosetWeight hαβ P g ≤ Fintype.card J := by
  rw [opPosetWeight_eq_symplecticPosetWeight]
  exact QuantumInformation.symplecticPosetWeight_le_card P _

/-- An element of `Matrix.quditErrorGroup α β J` is non-scalar iff it lies outside the group
center (equivalently, iff its symplectic projection is nonzero). -/
theorem isNonScalarError_quditErrorGroup_iff (hαβ : FiniteField.IsTraceDualBasis p α β)
    (g : Matrix.quditErrorGroup α β J) :
    IsNonScalarError (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ↔
      g ∉ Subgroup.center (Matrix.quditErrorGroup α β J) := by
  classical
  let _ := Fintype.ofFinite F
  rw [isNonScalarError_def, not_iff_not]
  constructor
  · rintro ⟨lam, hlam⟩
    obtain ⟨c, a, b, hmat⟩ := (Matrix.mem_quditErrorGroup_iff hαβ).mp g.2
    have hab : a = 0 ∧ b = 0 := by
      by_contra hne
      have htr1 : ((Matrix.quditPauli α β a b)ᴴ *
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)).trace =
          WeylHeisenberg.rootOfUnity c * ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) := by
        rw [hmat, mul_smul_comm, Matrix.trace_smul,
          Matrix.quditPauli_conjTranspose_mul_self, Matrix.trace_one,
          Matrix.card_quditIndex_eq α, smul_eq_mul]
      have htr2 : ((Matrix.quditPauli α β a b)ᴴ *
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)).trace = 0 := by
        rw [hlam, ← Matrix.quditPauli_zero_zero (J := J) α β, mul_smul_comm,
          Matrix.trace_smul, Matrix.trace_conjTranspose_quditPauli_mul hαβ]
        simp [hne]
      have hroot : WeylHeisenberg.rootOfUnity c ≠ 0 := by
        rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
      have hcard : ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)
      exact mul_ne_zero hroot hcard (htr1.symm.trans htr2)
    rcases hab with ⟨rfl, rfl⟩
    rw [Matrix.quditPauli_zero_zero] at hmat
    exact (Matrix.mem_center_quditErrorGroup_iff_exists hαβ).mpr ⟨c, hmat⟩
  · intro hgZ
    obtain ⟨c, hc⟩ := (Matrix.mem_center_quditErrorGroup_iff_exists hαβ).mp hgZ
    exact ⟨WeylHeisenberg.rootOfUnity c, hc⟩

/-- An element of `Matrix.quditErrorGroup α β J` is non-scalar iff its symplectic coordinate vector
is nonzero. -/
theorem isNonScalarError_quditErrorGroup_iff_toSymplecticFun_ne_zero
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g : Matrix.quditErrorGroup α β J) :
    IsNonScalarError (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ↔
      Matrix.quditErrorGroup.toSymplecticFun hαβ g ≠ 0 := by
  rw [isNonScalarError_quditErrorGroup_iff hαβ, ne_eq,
    Matrix.mem_center_quditErrorGroup_iff hαβ]

/-- Predicate asserting that a quantum code `Q ≤ EuclideanSpace ℂ (J → I → ZMod p)` has minimum
`P`-poset weight `d`: `Q` detects every error operator in `Matrix.quditErrorGroup α β J` of
operator `P`-weight strictly less than `d`, and fails to detect some error operator of operator
`P`-weight `d`. -/
@[nolint defsWithUnderscore]
def HasQuantumPosetMinDist (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))) (d : ℕ) : Prop :=
  (∀ g : Matrix.quditErrorGroup α β J,
      opPosetWeight hαβ P g < d →
        QuantumInformation.Detects Q
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) ∧
    ∃ g : Matrix.quditErrorGroup α β J,
      opPosetWeight hαβ P g = d ∧
        ¬ QuantumInformation.Detects Q
            (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)

/-- Definitional unfolding of `HasQuantumPosetMinDist`. -/
theorem hasQuantumPosetMinDist_def (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))) (d : ℕ) :
    HasQuantumPosetMinDist hαβ P Q d ↔
      (∀ g : Matrix.quditErrorGroup α β J,
          opPosetWeight hαβ P g < d →
            QuantumInformation.Detects Q
              (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) ∧
        ∃ g : Matrix.quditErrorGroup α β J,
          opPosetWeight hαβ P g = d ∧
            ¬ QuantumInformation.Detects Q
                (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
  Iff.rfl

/-- Minimum quantum `P`-poset weight `d_P(Q)` of a quantum code
`Q ≤ EuclideanSpace ℂ (J → I → ZMod p)`, defined as the infimum of `opPosetWeight hαβ P g` over all
errors `g : Matrix.quditErrorGroup α β J` not detected by `Q` (defaulting to `Fintype.card J + 1`
when every error in `Matrix.quditErrorGroup α β J` is detected). -/
@[nolint defsWithUnderscore]
noncomputable def quantumPosetMinDist (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))) : ℕ := by
  classical
  exact if ∃ g : Matrix.quditErrorGroup α β J,
      ¬ QuantumInformation.Detects Q
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) then
    sInf {d : ℕ | ∃ g : Matrix.quditErrorGroup α β J,
      opPosetWeight hαβ P g = d ∧
        ¬ QuantumInformation.Detects Q
            (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)}
  else Fintype.card J + 1

/-- Definitional unfolding of `quantumPosetMinDist`. -/
theorem quantumPosetMinDist_def (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))) :
    quantumPosetMinDist hαβ P Q = by
      classical
      exact if ∃ g : Matrix.quditErrorGroup α β J,
          ¬ QuantumInformation.Detects Q
              (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) then
        sInf {d : ℕ | ∃ g : Matrix.quditErrorGroup α β J,
          opPosetWeight hαβ P g = d ∧
            ¬ QuantumInformation.Detects Q
                (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)}
      else Fintype.card J + 1 := by
  classical
  rfl

/-- When at least one error in `Matrix.quditErrorGroup α β J` is not detected by `Q`,
`quantumPosetMinDist hαβ P Q` equals the infimum of `opPosetWeight hαβ P g` over undetected errors.
-/
theorem quantumPosetMinDist_eq_sInf_of_exists_not_detects
    (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)))
    (hex : ∃ g : Matrix.quditErrorGroup α β J,
      ¬ QuantumInformation.Detects Q
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) :
    quantumPosetMinDist hαβ P Q =
      sInf {d : ℕ | ∃ g : Matrix.quditErrorGroup α β J,
        opPosetWeight hαβ P g = d ∧
          ¬ QuantumInformation.Detects Q
              (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)} := by
  classical
  rw [quantumPosetMinDist_def]; split_ifs; rfl

/-- When an undetected error exists in `Matrix.quditErrorGroup α β J`, `HasQuantumPosetMinDist`
is equivalent to `quantumPosetMinDist hαβ P Q = d`. -/
theorem hasQuantumPosetMinDist_iff_quantumPosetMinDist_eq
    (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)))
    (hex : ∃ g : Matrix.quditErrorGroup α β J,
      ¬ QuantumInformation.Detects Q
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
    (d : ℕ) :
    HasQuantumPosetMinDist hαβ P Q d ↔ quantumPosetMinDist hαβ P Q = d := by
  rw [hasQuantumPosetMinDist_def, quantumPosetMinDist_eq_sInf_of_exists_not_detects hαβ P Q hex]
  set W : Set ℕ := {k : ℕ | ∃ g : Matrix.quditErrorGroup α β J,
    opPosetWeight hαβ P g = k ∧
      ¬ QuantumInformation.Detects Q
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)}
  have hWne : W.Nonempty := by
    obtain ⟨g, hg⟩ := hex; exact ⟨opPosetWeight hαβ P g, g, rfl, hg⟩
  have hmem : ∃ g : Matrix.quditErrorGroup α β J,
      opPosetWeight hαβ P g = sInf W ∧
        ¬ QuantumInformation.Detects Q
            (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
    Nat.sInf_mem hWne
  constructor
  · rintro ⟨hlt, g, rfl, hg⟩
    refine le_antisymm (Nat.sInf_le ⟨g, rfl, hg⟩) ?_
    obtain ⟨g₀, hg₀_wt, hg₀_ndet⟩ := hmem
    by_contra! hlt_inf
    exact hg₀_ndet (hlt g₀ (hg₀_wt.symm ▸ hlt_inf))
  · rintro rfl
    refine ⟨fun g hlt ↦ ?_, hmem⟩
    by_contra hndet
    have hle := Nat.sInf_le (s := W) ⟨g, rfl, hndet⟩
    omega

/-- `HasQuantumPosetMinDist hαβ P Q d` determines `quantumPosetMinDist hαβ P Q = d`. -/
theorem quantumPosetMinDist_eq_of_hasQuantumPosetMinDist
    (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)))
    {d : ℕ} (hd : HasQuantumPosetMinDist hαβ P Q d) :
    quantumPosetMinDist hαβ P Q = d :=
  (hasQuantumPosetMinDist_iff_quantumPosetMinDist_eq hαβ P Q
    ⟨hd.2.choose, hd.2.choose_spec.2⟩ d).mp hd

/-- Upper bound `quantumPosetMinDist hαβ P Q ≤ Fintype.card J + 1` for every quantum code `Q`. -/
theorem quantumPosetMinDist_le_card_add_one (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (Q : Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p))) :
    quantumPosetMinDist hαβ P Q ≤ Fintype.card J + 1 := by
  classical
  rw [quantumPosetMinDist_def]
  split_ifs with hex
  · obtain ⟨g, hg⟩ := hex
    have hmem : opPosetWeight hαβ P g ∈
        {d : ℕ | ∃ g : Matrix.quditErrorGroup α β J,
          opPosetWeight hαβ P g = d ∧
            ¬ QuantumInformation.Detects Q
                (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)} := ⟨g, rfl, hg⟩
    exact (Nat.sInf_le hmem).trans ((opPosetWeight_le_card hαβ P g).trans (Nat.le_succ _))
  · exact le_rfl

/-- Purity to weight `t`: a stabilizer subgroup `S ≤ Matrix.quditErrorGroup α β J` is `P`-pure
to `t` if every non-scalar operator `g ∈ S` satisfies `t ≤ opPosetWeight hαβ P g`. -/
@[nolint defsWithUnderscore]
def IsPosetPureTo (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) (t : ℕ) : Prop :=
  ∀ g ∈ S,
    IsNonScalarError (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) →
      t ≤ opPosetWeight hαβ P g

/-- Definitional unfolding of `IsPosetPureTo`. -/
theorem isPosetPureTo_def (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) (t : ℕ) :
    IsPosetPureTo hαβ P S t ↔
      ∀ g ∈ S,
        IsNonScalarError (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) →
          t ≤ opPosetWeight hαβ P g :=
  Iff.rfl

/-- A stabilizer subgroup `S ≤ Matrix.quditErrorGroup α β J` is `P`-pure if it is `P`-pure to the
minimum quantum `P`-poset weight of `QuantumInformation.stabilizerSubmodule α β S`. -/
@[nolint defsWithUnderscore]
def IsPosetPure (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) : Prop :=
  IsPosetPureTo hαβ P S
    (quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S))

/-- Definitional unfolding of `IsPosetPure`. -/
theorem isPosetPure_def (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsPosetPure hαβ P S ↔
      IsPosetPureTo hαβ P S
        (quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)) :=
  Iff.rfl

/-- Elementwise characterization of `IsPosetPure` in terms of non-scalar elements of `S`. -/
theorem isPosetPure_iff (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsPosetPure hαβ P S ↔
      ∀ g ∈ S,
        IsNonScalarError (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) →
          quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) ≤
            opPosetWeight hαβ P g :=
  Iff.rfl

end Definitions

section FintypeDefinitions
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- A stabilizer subgroup `S ≤ Matrix.quditErrorGroup α β J` defines an MDS stabilizer `P`-code
if `finrank ℂ Q * |F| ^ (2 * d_P(Q)) = |F| ^ (|J| + 2)`, where
`Q = QuantumInformation.stabilizerSubmodule α β S`. -/
@[nolint defsWithUnderscore]
def IsMDSStabilizerPosetCode (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) : Prop :=
  Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) *
      (Fintype.card F) ^
        (2 * quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)) =
    (Fintype.card F) ^ (Fintype.card J + 2)

/-- Definitional unfolding of `IsMDSStabilizerPosetCode`. -/
theorem isMDSStabilizerPosetCode_def (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsMDSStabilizerPosetCode hαβ P S ↔
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) *
          (Fintype.card F) ^
            (2 * quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)) =
        (Fintype.card F) ^ (Fintype.card J + 2) :=
  Iff.rfl

/-- Real integer-power characterization of `IsMDSStabilizerPosetCode`. -/
@[simp]
theorem isMDSStabilizerPosetCode_iff_zpow (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsMDSStabilizerPosetCode hαβ P S ↔
      (Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) : ℝ) =
        (Fintype.card F : ℝ) ^
          ((Fintype.card J : ℤ) -
            2 * (quantumPosetMinDist hαβ P
              (QuantumInformation.stabilizerSubmodule α β S) : ℤ) + 2) := by
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let K : ℕ := Module.finrank ℂ Q
  let d : ℕ := quantumPosetMinDist hαβ P Q
  let q : ℕ := Fintype.card F
  let n : ℕ := Fintype.card J
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isMDSStabilizerPosetCode_def]
  change K * q ^ (2 * d) = q ^ (n + 2) ↔
    (K : ℝ) = (q : ℝ) ^ ((n : ℤ) - 2 * (d : ℤ) + 2)
  constructor
  · intro h
    have hR : (K : ℝ) * (q : ℝ) ^ ((2 * d : ℕ) : ℤ) = (q : ℝ) ^ ((n + 2 : ℕ) : ℤ) := by
      exact_mod_cast h
    have hdiv : (K : ℝ) = (q : ℝ) ^ ((n + 2 : ℕ) : ℤ) / (q : ℝ) ^ ((2 * d : ℕ) : ℤ) :=
      eq_div_of_mul_eq (zpow_ne_zero _ hqR_ne) hR
    rw [hdiv, ← zpow_sub₀ hqR_ne]; congr 1; omega
  · intro h
    have hexp : ((n + 2 : ℕ) : ℤ) = ((n : ℤ) - 2 * (d : ℤ) + 2) + ((2 * d : ℕ) : ℤ) := by
      omega
    have hR : ((K * q ^ (2 * d) : ℕ) : ℝ) = ((q ^ (n + 2) : ℕ) : ℝ) := by
      push_cast
      rw [h, ← zpow_natCast (q : ℝ) (2 * d), ← zpow_add₀ hqR_ne, ← hexp, zpow_natCast]
    exact Nat.cast_injective hR

/-- Natural-number power characterization of `IsMDSStabilizerPosetCode`. -/
theorem isMDSStabilizerPosetCode_iff_eq_pow (hαβ : FiniteField.IsTraceDualBasis p α β)
    (P : PartialOrder J) (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsMDSStabilizerPosetCode hαβ P S ↔
      2 * quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) ≤
          Fintype.card J + 2 ∧
        Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) =
          (Fintype.card F) ^
            (Fintype.card J + 2 -
              2 * quantumPosetMinDist hαβ P
                (QuantumInformation.stabilizerSubmodule α β S)) := by
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let K : ℕ := Module.finrank ℂ Q
  let d : ℕ := quantumPosetMinDist hαβ P Q
  let q : ℕ := Fintype.card F
  let n : ℕ := Fintype.card J
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  rw [isMDSStabilizerPosetCode_def]
  change K * q ^ (2 * d) = q ^ (n + 2) ↔ 2 * d ≤ n + 2 ∧ K = q ^ (n + 2 - 2 * d)
  constructor
  · intro h
    have hK_pos : 0 < K := by
      by_contra! hK0
      have hK_eq : K = 0 := by omega
      rw [hK_eq, zero_mul] at h
      exact (pow_ne_zero (n + 2) hq_pos.ne') h.symm
    have hpow_le : q ^ (2 * d) ≤ q ^ (n + 2) := by
      calc q ^ (2 * d) = 1 * q ^ (2 * d) := (one_mul _).symm
        _ ≤ K * q ^ (2 * d) := Nat.mul_le_mul_right _ hK_pos
        _ = q ^ (n + 2) := h
    have hle : 2 * d ≤ n + 2 := (Nat.pow_le_pow_iff_right hq_gt).mp hpow_le
    refine ⟨hle, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hq_pos (2 * d))
    rw [h, ← pow_add, Nat.sub_add_cancel hle]
  · rintro ⟨hle, hK⟩
    rw [hK, ← pow_add, Nat.sub_add_cancel hle]

/-- Ideal-perfectness for stabilizer poset codes: `S` is `I`-perfect with respect to `P` and
quadratic extension `E / F` (with generator `γ ∉ F`) if the trace-alternating dual of the
quadratic-extension image of `Matrix.symplecticCode hαβ S` is an `I`-ideal-perfect `P`-code in
`J → E`. -/
@[nolint defsWithUnderscore]
def IsIdealPerfectStabilizerPosetCode (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Fintype E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (P : PartialOrder J) (L : @LowerSet J P.toLE)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) : Prop :=
  PosetCode.IsIdealPerfectPosetCode P L
    (AddSubgroup.traceAlternatingDual p F E hEF hγ
      ((Matrix.symplecticCode hαβ S).map
        (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
      Set (J → E))

/-- Definitional unfolding of `IsIdealPerfectStabilizerPosetCode`. -/
theorem isIdealPerfectStabilizerPosetCode_def (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Fintype E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (P : PartialOrder J) (L : @LowerSet J P.toLE)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsIdealPerfectStabilizerPosetCode hαβ hEF hγ P L S ↔
      PosetCode.IsIdealPerfectPosetCode P L
        (AddSubgroup.traceAlternatingDual p F E hEF hγ
          ((Matrix.symplecticCode hαβ S).map
            (QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
          Set (J → E)) :=
  Iff.rfl

/-- Partition characterization of `IsIdealPerfectStabilizerPosetCode` by pairwise disjoint `L`-balls
covering `J → E`. -/
theorem isIdealPerfectStabilizerPosetCode_iff (hαβ : FiniteField.IsTraceDualBasis p α β)
    {E : Type*} [Field E] [Fintype E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    (P : PartialOrder J) (L : @LowerSet J P.toLE)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    IsIdealPerfectStabilizerPosetCode hαβ hEF hγ P L S ↔
      let D_dual : Set (J → E) :=
        (AddSubgroup.traceAlternatingDual p F E hEF hγ
          ((Matrix.symplecticCode hαβ S).map
            (QuantumInformation.symplecticToQuadraticEquiv
              F E hEF hγ J).toAddEquiv.toAddMonoidHom) :
          Set (J → E))
      D_dual.PairwiseDisjoint (PosetCode.posetBall P L) ∧
        ⋃ u ∈ D_dual, PosetCode.posetBall P L u = Set.univ :=
  PosetCode.isIdealPerfectPosetCode_def P L _

end FintypeDefinitions

/-! ### 2. Stabilizer Code Structure and Symplectic Transfer Theorem -/

section StructureAndTransfer
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}

/-- Structural facts for any nontrivial stabilizer code `Q(S) ≠ ⊥`:
(1) `S` is abelian;
(2) `S` intersects the center of `Matrix.quditErrorGroup α β J` trivially;
(3) `Z(G_n) ⊔ S ≤ C_{G_n}(S)`. -/
theorem stabilizer_structure_facts {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥) :
    IsMulCommutative S ∧
      Disjoint S (Subgroup.center (Matrix.quditErrorGroup α β J)) ∧
      Subgroup.center (Matrix.quditErrorGroup α β J) ⊔ S ≤
        Subgroup.centralizer (S : Set (Matrix.quditErrorGroup α β J)) := by
  refine ⟨QuantumInformation.isAbelian_of_stabilizerSubmodule_ne_bot hS,
    QuantumInformation.disjoint_center_of_stabilizerSubmodule_ne_bot hS, sup_le ?_ ?_⟩
  · intro z hz s _; exact (Subgroup.mem_center_iff.mp hz) s
  · intro g hg s hs; exact QuantumInformation.commute_of_mem_stabilizerSubmodule_ne_bot hS hs hg

/-- The symplectic projection maps `Subgroup.centralizer S` onto the symplectic orthogonal
complement `(Matrix.symplecticCode hαβ S).symplecticDual p`. -/
theorem symplecticCode_image_centralizer (hαβ : FiniteField.IsTraceDualBasis p α β)
    (S : Subgroup (Matrix.quditErrorGroup α β J)) :
    Matrix.quditErrorGroup.toSymplecticFun hαβ ''
        (Subgroup.centralizer (S : Set (Matrix.quditErrorGroup α β J)) :
          Set (Matrix.quditErrorGroup α β J)) =
      ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) := by
  ext u
  simp only [Set.mem_image, SetLike.mem_coe, Matrix.quditErrorGroup.mem_centralizer_iff hαβ]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro hu
    obtain ⟨g, rfl⟩ := Matrix.quditErrorGroup.toSymplecticFun_surjective (J := J) hαβ u
    exact ⟨g, hu, rfl⟩

/-- If `QuantumInformation.stabilizerSubmodule α β S ≠ ⊥`, then `Matrix.symplecticCode hαβ S`
is self-orthogonal with respect to `Matrix.traceSymplecticForm p`. -/
theorem stabilizer_transfer_self_orthogonal (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥) :
    Matrix.symplecticCode hαβ S ≤ (Matrix.symplecticCode hαβ S).symplecticDual p :=
  QuantumInformation.symplecticCode_le_symplecticDual_of_stabilizerSubmodule_ne_bot hαβ hS

/-- Any stabilizer code of complex dimension greater than `1` is nonzero. -/
theorem stabilizerSubmodule_ne_bot_of_one_lt_finrank
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S)) :
    QuantumInformation.stabilizerSubmodule α β S ≠ ⊥ := by
  intro hbot; rw [hbot, finrank_bot] at hK; omega

/-- Exact quotient cardinality `[C^{⊥_s} : C] = (finrank ℂ Q(S))^2` for a nontrivial stabilizer
code. -/
theorem natCard_quotient_symplecticDual_eq (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥) :
    Nat.card
        ((Matrix.symplecticCode hαβ S).symplecticDual p ⧸
          (Matrix.symplecticCode hαβ S).addSubgroupOf
            ((Matrix.symplecticCode hαβ S).symplecticDual p)) =
      Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ^ 2 := by
  let _ := Fintype.ofFinite F
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let C := Matrix.symplecticCode hαβ S
  let D := C.symplecticDual p
  have hCD : C ≤ D := stabilizer_transfer_self_orthogonal hαβ hS
  have hlag : Nat.card (D ⧸ C.addSubgroupOf D) * Nat.card (C.addSubgroupOf D) = Nat.card D :=
    (C.addSubgroupOf D).card_eq_card_quotient_mul_card_addSubgroup.symm
  have hsub_card : Nat.card (C.addSubgroupOf D) = Nat.card C :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hCD).toEquiv
  have hC_card : Nat.card C = Nat.card S := QuantumInformation.natCard_symplecticCode_eq hαβ hS
  have hD_card : Nat.card D = Module.finrank ℂ Q * (Fintype.card F) ^ (Fintype.card J) :=
    QuantumInformation.natCard_symplecticDual_eq hαβ hS
  have hfin : Module.finrank ℂ Q * Nat.card S = (Fintype.card F) ^ (Fintype.card J) :=
    QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq hS
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := S))
  calc Nat.card (D ⧸ C.addSubgroupOf D) * Nat.card S
      = Nat.card (D ⧸ C.addSubgroupOf D) * Nat.card (C.addSubgroupOf D) := by
          rw [hsub_card, hC_card]
    _ = Nat.card D := hlag
    _ = Module.finrank ℂ Q * (Module.finrank ℂ Q * Nat.card S) := by rw [hD_card, hfin]
    _ = Module.finrank ℂ Q ^ 2 * Nat.card S := by ring

/-- When `1 < finrank ℂ Q(S)`, the complement `C^{⊥_s} \ C` is nonempty. -/
theorem symplecticDual_sdiff_nonempty_of_one_lt_finrank
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S)) :
    (((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
        Matrix.symplecticCode hαβ S).Nonempty := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  have hquot := natCard_quotient_symplecticDual_eq hαβ hS
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  let C := Matrix.symplecticCode hαβ S
  let D := C.symplecticDual p
  have hsub : C.addSubgroupOf D = ⊤ := eq_top_iff.mpr fun x _ ↦ hempty x.2
  have hsubsing : Subsingleton (D ⧸ C.addSubgroupOf D) :=
    hsub ▸ QuotientAddGroup.subsingleton_quotient_top
  have hcard1 : Nat.card (D ⧸ C.addSubgroupOf D) = 1 :=
    Nat.card_of_subsingleton (0 : D ⧸ C.addSubgroupOf D)
  change Nat.card (D ⧸ C.addSubgroupOf D) =
    Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S) ^ 2 at hquot
  rw [hcard1] at hquot; nlinarith

/-- Any stabilizer code of complex dimension greater than `1` admits at least one undetected error
in `Matrix.quditErrorGroup α β J`. -/
theorem exists_not_detects_of_one_lt_finrank (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S)) :
    ∃ g : Matrix.quditErrorGroup α β J,
      ¬ QuantumInformation.Detects (QuantumInformation.stabilizerSubmodule α β S)
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  obtain ⟨w, hwD, hwC⟩ := symplecticDual_sdiff_nonempty_of_one_lt_finrank hαβ hK
  obtain ⟨g, rfl⟩ := Matrix.quditErrorGroup.toSymplecticFun_surjective (J := J) hαβ w
  refine ⟨g, ?_⟩
  rw [QuantumInformation.not_detects_stabilizerSubmodule_iff hαβ hS,
    Matrix.quditErrorGroup.mem_centralizer_iff hαβ,
    Matrix.quditErrorGroup.mem_center_sup_iff hαβ]
  exact ⟨hwD, hwC⟩

/-- **Transfer Theorem (error-detection characterization)**: for any nontrivial stabilizer code
`Q(S) ≠ ⊥`, `HasQuantumPosetMinDist hαβ P Q(S) d` holds iff every vector in `C^{⊥_s} \ C` has
symplectic `P`-weight at least `d` and some vector in `C^{⊥_s} \ C` has symplectic `P`-weight
equal to `d`. -/
theorem hasQuantumPosetMinDist_transfer (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hS : QuantumInformation.stabilizerSubmodule α β S ≠ ⊥)
    (P : PartialOrder J) (d : ℕ) :
    HasQuantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) d ↔
      (∀ w ∈ ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
          Matrix.symplecticCode hαβ S,
        d ≤ QuantumInformation.symplecticPosetWeight P w) ∧
      ∃ w ∈ ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
          Matrix.symplecticCode hαβ S,
        QuantumInformation.symplecticPosetWeight P w = d := by
  rw [hasQuantumPosetMinDist_def]
  have hsurj := Matrix.quditErrorGroup.toSymplecticFun_surjective (J := J) hαβ
  have hndet : ∀ g : Matrix.quditErrorGroup α β J,
      ¬ QuantumInformation.Detects (QuantumInformation.stabilizerSubmodule α β S)
          (g.1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ↔
        Matrix.quditErrorGroup.toSymplecticFun hαβ g ∈
          ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
            Matrix.symplecticCode hαβ S := fun g ↦ by
    rw [QuantumInformation.not_detects_stabilizerSubmodule_iff hαβ hS,
      Matrix.quditErrorGroup.mem_centralizer_iff hαβ,
      Matrix.quditErrorGroup.mem_center_sup_iff hαβ]
    rfl
  refine and_congr ?_ ?_
  · constructor
    · intro hlt w hw
      obtain ⟨g, rfl⟩ := hsurj w
      by_contra! hlt_w
      rw [← opPosetWeight_eq_symplecticPosetWeight hαβ P g] at hlt_w
      exact (hndet g).mpr hw (hlt g hlt_w)
    · intro hge g hlt_g
      by_contra hnot
      have hle := hge _ ((hndet g).mp hnot)
      rw [← opPosetWeight_eq_symplecticPosetWeight hαβ P g] at hle
      omega
  · constructor
    · rintro ⟨g, rfl, hg⟩
      exact ⟨_, (hndet g).mp hg, (opPosetWeight_eq_symplecticPosetWeight hαβ P g).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨g, rfl⟩ := hsurj w
      exact ⟨g, opPosetWeight_eq_symplecticPosetWeight hαβ P g, (hndet g).mpr hw⟩

/-- **Transfer Theorem (minimum-weight formula)**: when `1 < finrank ℂ Q(S)`,
`quantumPosetMinDist hαβ P Q(S)` equals the infimum of
`QuantumInformation.symplecticPosetWeight P w` over
`w ∈ C^{⊥_s} \ C`. -/
theorem quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
      sInf {d : ℕ | ∃ w ∈ ((Matrix.symplecticCode hαβ S).symplecticDual p :
          Set ((J → F) × (J → F))) \ Matrix.symplecticCode hαβ S,
        QuantumInformation.symplecticPosetWeight P w = d} := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  rw [quantumPosetMinDist_eq_sInf_of_exists_not_detects hαβ P _
    (exists_not_detects_of_one_lt_finrank hαβ hK)]
  congr 1; ext d; constructor
  · rintro ⟨g, rfl, hg⟩
    rw [QuantumInformation.not_detects_stabilizerSubmodule_iff hαβ hS,
      Matrix.quditErrorGroup.mem_centralizer_iff hαβ,
      Matrix.quditErrorGroup.mem_center_sup_iff hαβ] at hg
    exact ⟨_, hg, (opPosetWeight_eq_symplecticPosetWeight hαβ P g).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨g, rfl⟩ := Matrix.quditErrorGroup.toSymplecticFun_surjective (J := J) hαβ w
    refine ⟨g, opPosetWeight_eq_symplecticPosetWeight hαβ P g, ?_⟩
    rw [QuantumInformation.not_detects_stabilizerSubmodule_iff hαβ hS,
      Matrix.quditErrorGroup.mem_centralizer_iff hαβ,
      Matrix.quditErrorGroup.mem_center_sup_iff hαβ]
    exact hw

/-- For `1 < finrank ℂ Q(S)`, the symplectic minimum `P`-distance of `C^{⊥_s}` is at most
`quantumPosetMinDist hαβ P Q(S)`. -/
theorem symplecticPosetMinDist_dual_le_quantumPosetMinDist
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    QuantumInformation.symplecticPosetMinDist P
        ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) ≤
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  have hex := exists_not_detects_of_one_lt_finrank hαβ hK
  have hd : HasQuantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)
      (quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S)) :=
    (hasQuantumPosetMinDist_iff_quantumPosetMinDist_eq hαβ P _ hex _).mpr rfl
  obtain ⟨_, w, ⟨hwD, hwC⟩, hw_eq⟩ := (hasQuantumPosetMinDist_transfer hαβ hS P _).mp hd
  have hw0 : w ≠ 0 := fun h ↦ hwC (h ▸ (Matrix.symplecticCode hαβ S).zero_mem)
  rw [← hw_eq, ← QuantumInformation.symplecticPosetDist_zero_right P w]
  exact QuantumInformation.symplecticPosetMinDist_le P hwD
    ((Matrix.symplecticCode hαβ S).symplecticDual p).zero_mem hw0

/-- For `1 < finrank ℂ Q(S)`, the pairwise symplectic minimum `P`-distance on `C^{⊥_s} \ C` is at
most `quantumPosetMinDist hαβ P Q(S)`. -/
theorem symplecticPosetMinDist_sdiff_le_quantumPosetMinDist
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    QuantumInformation.symplecticPosetMinDist P
        (((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
          Matrix.symplecticCode hαβ S) ≤
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  have hCD := stabilizer_transfer_self_orthogonal hαβ hS
  have hquot : 2 < Nat.card
      ((Matrix.symplecticCode hαβ S).symplecticDual p ⧸
        (Matrix.symplecticCode hαβ S).addSubgroupOf
          ((Matrix.symplecticCode hαβ S).symplecticDual p)) := by
    rw [natCard_quotient_symplecticDual_eq hαβ hS]; nlinarith
  rw [QuantumInformation.symplecticPosetMinDist_sdiff_eq_of_two_lt_natCard_quotient P hCD hquot]
  exact symplecticPosetMinDist_dual_le_quantumPosetMinDist hαβ hK P

/-- Characterization of `P`-purity of `S` in terms of `QuantumInformation.symplecticPosetMinDist` of
`Matrix.symplecticCode hαβ S`. -/
theorem isPosetPure_iff_quantumPosetMinDist_le_symplectic
    (hαβ : FiniteField.IsTraceDualBasis p α β) (S : Subgroup (Matrix.quditErrorGroup α β J))
    (P : PartialOrder J) :
    IsPosetPure hαβ P S ↔
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) ≤
        QuantumInformation.symplecticPosetMinDist P
          (Matrix.symplecticCode hαβ S : Set ((J → F) × (J → F))) := by
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let C := Matrix.symplecticCode hαβ S
  have hpure_symp : IsPosetPure hαβ P S ↔
      ∀ w ∈ C, w ≠ 0 →
        quantumPosetMinDist hαβ P Q ≤ QuantumInformation.symplecticPosetWeight P w := by
    rw [isPosetPure_iff]
    constructor
    · intro hp w hw hw0
      obtain ⟨g, hg, rfl⟩ := (Matrix.mem_symplecticCode_iff hαβ S w).mp hw
      have hns := (isNonScalarError_quditErrorGroup_iff_toSymplecticFun_ne_zero hαβ g).mpr hw0
      simpa using hp g hg hns
    · intro hp g hg hns
      have hw0 := (isNonScalarError_quditErrorGroup_iff_toSymplecticFun_ne_zero hαβ g).mp hns
      have hw : Matrix.quditErrorGroup.toSymplecticFun hαβ g ∈ C :=
        (Matrix.mem_symplecticCode_iff hαβ S _).mpr ⟨g, hg, rfl⟩
      simpa using hp _ hw hw0
  rw [hpure_symp]
  by_cases hC : C = ⊥
  · have hCset : (C : Set ((J → F) × (J → F))) = {0} := by rw [hC]; ext x; simp
    rw [hCset, QuantumInformation.symplecticPosetMinDist_singleton]
    refine ⟨fun _ ↦ quantumPosetMinDist_le_card_add_one hαβ P Q, fun _ w hw hw0 ↦ ?_⟩
    rw [hC, AddSubgroup.mem_bot] at hw; exact (hw0 hw).elim
  · exact (QuantumInformation.le_symplecticPosetMinDist_addSubgroup_iff P hC).symm

/-- For `1 < finrank ℂ Q(S)`, `S` is `P`-pure iff `quantumPosetMinDist hαβ P Q(S)` equals the
symplectic poset minimum distance of `C^{⊥_s}`. -/
theorem isPosetPure_iff_symplecticPosetMinDist (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    IsPosetPure hαβ P S ↔
      quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
        QuantumInformation.symplecticPosetMinDist P
          ((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  let Q := QuantumInformation.stabilizerSubmodule α β S
  let C := Matrix.symplecticCode hαβ S
  let D := C.symplecticDual p
  have hCD : C ≤ D := stabilizer_transfer_self_orthogonal hαβ hS
  have hD_le_Q := symplecticPosetMinDist_dual_le_quantumPosetMinDist hαβ hK P
  have hex := exists_not_detects_of_one_lt_finrank hαβ hK
  have hd : HasQuantumPosetMinDist hαβ P Q (quantumPosetMinDist hαβ P Q) :=
    (hasQuantumPosetMinDist_iff_quantumPosetMinDist_eq hαβ P Q hex _).mpr rfl
  obtain ⟨hsdiff_ge, w₀, ⟨hw₀D, hw₀C⟩, _⟩ := (hasQuantumPosetMinDist_transfer hαβ hS P _).mp hd
  have hw₀0 : w₀ ≠ 0 := fun h ↦ hw₀C (h ▸ C.zero_mem)
  have hD_ne : D ≠ ⊥ := fun hbot ↦ hw₀0 (AddSubgroup.mem_bot.mp (hbot ▸ hw₀D))
  rw [isPosetPure_iff_quantumPosetMinDist_le_symplectic hαβ S P]
  constructor
  · intro hQ_le_C
    refine le_antisymm ?_ hD_le_Q
    obtain ⟨w₁, hw₁D, hw₁0, hw₁_eq⟩ :=
      QuantumInformation.exists_symplecticPosetWeight_eq_of_ne_bot P hD_ne
    rw [← hw₁_eq]
    by_cases hw₁C : w₁ ∈ C
    · have hC_le_w₁ : QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) ≤
          QuantumInformation.symplecticPosetWeight P w₁ := by
        rw [← QuantumInformation.symplecticPosetDist_zero_right P w₁]
        exact QuantumInformation.symplecticPosetMinDist_le P hw₁C C.zero_mem hw₁0
      exact hQ_le_C.trans hC_le_w₁
    · exact hsdiff_ge w₁ ⟨hw₁D, hw₁C⟩
  · intro hQ_eq_D
    rw [hQ_eq_D]
    by_cases hC : C = ⊥
    · have hCset : (C : Set ((J → F) × (J → F))) = {0} := by rw [hC]; ext x; simp
      rw [hCset, QuantumInformation.symplecticPosetMinDist_singleton]
      exact QuantumInformation.symplecticPosetMinDist_le_card_add_one P
        (D : Set ((J → F) × (J → F)))
    · obtain ⟨w, hwC, hw0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
      exact QuantumInformation.symplecticPosetMinDist_le_of_subset P
        ⟨w, hwC, 0, C.zero_mem, hw0⟩ hCD

/-- When `1 < finrank ℂ Q(S)`, `quantumPosetMinDist hαβ P Q(S)` equals
`QuantumInformation.symplecticPosetMinDist P (C^{⊥_s} \ C)` iff `S` is `P`-pure. -/
theorem quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) :
    quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
        QuantumInformation.symplecticPosetMinDist P
          (((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
            Matrix.symplecticCode hαβ S) ↔
      IsPosetPure hαβ P S := by
  have hS := stabilizerSubmodule_ne_bot_of_one_lt_finrank hK
  have hCD := stabilizer_transfer_self_orthogonal hαβ hS
  have hquot : 2 < Nat.card
      ((Matrix.symplecticCode hαβ S).symplecticDual p ⧸
        (Matrix.symplecticCode hαβ S).addSubgroupOf
          ((Matrix.symplecticCode hαβ S).symplecticDual p)) := by
    rw [natCard_quotient_symplecticDual_eq hαβ hS]; nlinarith
  rw [QuantumInformation.symplecticPosetMinDist_sdiff_eq_of_two_lt_natCard_quotient P hCD hquot]
  exact (isPosetPure_iff_symplecticPosetMinDist hαβ hK P).symm

/-- For a `P`-pure stabilizer code with `1 < finrank ℂ Q(S)`, `quantumPosetMinDist hαβ P Q(S)`
equals `QuantumInformation.symplecticPosetMinDist P (C^{⊥_s} \ C)`. -/
theorem quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff
    (hαβ : FiniteField.IsTraceDualBasis p α β) {S : Subgroup (Matrix.quditErrorGroup α β J)}
    (hK : 1 < Module.finrank ℂ (QuantumInformation.stabilizerSubmodule α β S))
    (P : PartialOrder J) (hpure : IsPosetPure hαβ P S) :
    quantumPosetMinDist hαβ P (QuantumInformation.stabilizerSubmodule α β S) =
      QuantumInformation.symplecticPosetMinDist P
        (((Matrix.symplecticCode hαβ S).symplecticDual p : Set ((J → F) × (J → F))) \
          Matrix.symplecticCode hαβ S) :=
  (quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff_iff hαβ hK P).mpr hpure

/-- Exact order of the `J`-qudit error group `Matrix.quditErrorGroup α β J` over a field `F` of
`ZMod p`-dimension `m = Module.finrank (ZMod p) F` and `n = Fintype.card J` registers:
`Nat.card (Matrix.quditErrorGroup α β J) = p ^ (2 * m * n + 1)`. -/
theorem natCard_quditErrorGroup_eq_pow (hαβ : FiniteField.IsTraceDualBasis p α β) :
    Nat.card (Matrix.quditErrorGroup α β J) =
      p ^ (2 * Module.finrank (ZMod p) F * Fintype.card J + 1) := by
  let _ := Fintype.ofFinite F
  rw [Matrix.natCard_quditErrorGroup hαβ, Module.card_eq_pow_finrank (K := ZMod p) (V := F),
    ZMod.card p, ← pow_mul, mul_comm p, ← pow_succ]
  congr 1
  ring

end StructureAndTransfer

end Papers.arxiv_2410_20993
