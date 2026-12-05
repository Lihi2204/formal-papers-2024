module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy G. Bardakov, Nafaa Chbili, Tatyana
   A. Kozlovskaya, "Extensions of braid group representations to the monoid of singular braids",
   arXiv:2403.00516, https://arxiv.org/abs/2403.00516v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.KnotTheory.Burau.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Singular Braid Monoid, Singular Braid Group, and Group-Algebra Extensions

This module formalizes the foundational objects, classical representation bridges, unit-promotion
machinery, and group-algebra representation extensions from Valeriy G. Bardakov, Nafaa Chbili, and
Tatyana A. Kozlovskaya, *Extensions of braid group representations to the monoid of singular
braids* (`arXiv:2403.00516v1`), under standard Lean axioms:

1. **Baez–Birman singular braid monoid (`SingularBraidMonoid n`)**: presentation via
   `PresentedMonoid` on `SingularBraidGen n` modulo `SingularBraidRel n`, universal lifting
   (`lift`, `liftOfBraid`, `liftOfUnits`), canonical braid inclusion `ofBraid`, conjugacy of all
   elementary singular generators `tau i` by braid units, and adjacent pure-braid commutation
   `sigma_sq_conj_comm_tau`.
2. **Singular braid group (`SingularBraidGroup n`) and unit promotion**: presentation via
   `PresentedGroup`, canonical map `toGroup`, retraction `retractToBraid` establishing injectivity
   of `ofBraid` on both `SingularBraidMonoid n` and `SingularBraidGroup n`, singular degree
   homomorphism `tauDegree` proving `¬ IsUnit (tau i)`, and unit promotion (`promoteToGroup`,
   `promoteMatrixToGL`) together with determinant invariance `det_map_tau_eq`.
3. **Classical Artin and Burau generator bridges**: verification that `TauCeti.BraidGroup.artinRep`
   and `TauCeti.KnotTheory.burau` act on the standard free-group and row-module generators by the
   three-branch formulas stated in the paper.
4. **Associative-algebra and group-algebra extensions**: extension predicate `IsBraidRepExtension`,
   three-term associative-algebra extension `algebraThreeTermExt`, group-algebra extension
   `groupAlgebraExt`, and the Birman representation `birmanRep`.

## Main declarations

- `Papers.arxiv_2403_00516.SingularBraidGen`, `Papers.arxiv_2403_00516.SingularBraidRel`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid`: Baez–Birman singular braid monoid $SM_n$.
- `Papers.arxiv_2403_00516.SingularBraidMonoid.lift`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.liftOfBraid`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.liftOfUnits`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.ofBraid`: universal property and braid inclusion.
- `Papers.arxiv_2403_00516.SingularBraidMonoid.exists_unit_conj_tau`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.sigma_sq_conj_comm_tau`: unit conjugacy of
  singular generators and pure-braid commutation.
- `Papers.arxiv_2403_00516.SingularBraidGroup`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.toGroup`,
  `Papers.arxiv_2403_00516.SingularBraidGroup.retractToBraid`: singular braid group $SB_n$ and
  braid retraction.
- `Papers.arxiv_2403_00516.SingularBraidMonoid.promoteToGroup`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.promoteMatrixToGL`,
  `Papers.arxiv_2403_00516.SingularBraidMonoid.det_map_tau_eq`: unit promotion from $SM_n$ to
  $SB_n$ and determinant invariance across singular generators.
- `Papers.arxiv_2403_00516.IsBraidRepExtension`,
  `Papers.arxiv_2403_00516.algebraThreeTermExt`,
  `Papers.arxiv_2403_00516.groupAlgebraExt`,
  `Papers.arxiv_2403_00516.birmanRep`: extensions of braid representations to associative
  algebras and group algebras, including Birman's representation into $k[B_n]$.

## Source correspondence

- `LBKR17.tex`:
  - Section 1 (`Notations`, lines 186–188): `IsBraidRepExtension`,
    `SingularBraidMonoid.isUnit_tau_iff`, `SingularBraidMonoid.promoteToGroup`,
    `SingularBraidMonoid.promoteMatrixToGL`.
  - Section 2 (, , , , ,
    , , , lines 202–285): `SingularBraidGen`,
    `SingularBraidRel`, `SingularBraidMonoid`, `SingularBraidGroup`, `artinRep_sigma_of_eq_ite`,
    `vecMul_burauMatrix_single_strand`, `vecMul_burauMatrix_single_strandSucc`,
    `vecMul_burauMatrix_single_of_ne`, `vecMulLinear_burau_sigma_single`.
  - Section 3, Remark 3.3 (lines 438–447): `SingularBraidMonoid.tau_eq_conj_of_adj`,
    `SingularBraidMonoid.exists_braid_conj_tau`, `SingularBraidMonoid.exists_unit_conj_tau`,
    `SingularBraidMonoid.det_map_tau_eq`, `SingularBraidMonoid.sigma_sq_conj_comm_tau`.
  - Section 4 (, Proposition 4.1 , Birman representation,
    lines 541–603): `algebraThreeTermExt`, `groupAlgebraExt`, `birmanRep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2403_00516

/-! ### 1. Baez–Birman Singular Braid Monoid (`SingularBraidMonoid n`) -/

/-- Generator alphabet for the Baez–Birman singular braid monoid on `n` strands, comprising
positive crossings `sigmaPos i`, negative crossings `sigmaNeg i`, and singular crossings
`tauGen i` for `i : Fin (n - 1)`. -/
inductive SingularBraidGen (n : ℕ) : Type
  | sigmaPos : Fin (n - 1) → SingularBraidGen n
  | sigmaNeg : Fin (n - 1) → SingularBraidGen n
  | tauGen : Fin (n - 1) → SingularBraidGen n
  deriving DecidableEq, Repr

/-- Defining generating relations on `FreeMonoid (SingularBraidGen n)` for the Baez–Birman
singular braid monoid on `n` strands. -/
inductive SingularBraidRel (n : ℕ) :
    FreeMonoid (SingularBraidGen n) → FreeMonoid (SingularBraidGen n) → Prop
  | sigma_mul_inv (i : Fin (n - 1)) :
      SingularBraidRel n (FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaNeg i)) 1
  | inv_mul_sigma (i : Fin (n - 1)) :
      SingularBraidRel n (FreeMonoid.of (.sigmaNeg i) * FreeMonoid.of (.sigmaPos i)) 1
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        (FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaPos j))
        (FreeMonoid.of (.sigmaPos j) * FreeMonoid.of (.sigmaPos i))
  | sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      SingularBraidRel n
        (FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaPos j) * FreeMonoid.of (.sigmaPos i))
        (FreeMonoid.of (.sigmaPos j) * FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaPos j))
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        (FreeMonoid.of (.tauGen i) * FreeMonoid.of (.tauGen j))
        (FreeMonoid.of (.tauGen j) * FreeMonoid.of (.tauGen i))
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        (FreeMonoid.of (.tauGen i) * FreeMonoid.of (.sigmaPos j))
        (FreeMonoid.of (.sigmaPos j) * FreeMonoid.of (.tauGen i))
  | tau_sigma_self (i : Fin (n - 1)) :
      SingularBraidRel n
        (FreeMonoid.of (.tauGen i) * FreeMonoid.of (.sigmaPos i))
        (FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.tauGen i))
  | sigma_sigma_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      SingularBraidRel n
        (FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaPos j) * FreeMonoid.of (.tauGen i))
        (FreeMonoid.of (.tauGen j) * FreeMonoid.of (.sigmaPos i) * FreeMonoid.of (.sigmaPos j))

/-- The Baez–Birman singular braid monoid on `n` strands, constructed as the presented monoid on
`SingularBraidGen n` modulo `SingularBraidRel n`. -/
abbrev SingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (SingularBraidRel n)

namespace SingularBraidMonoid

instance (n : ℕ) : Inhabited (SingularBraidMonoid n) := ⟨1⟩

/-- Elementary positive braid generator `σ_i` in `SingularBraidMonoid n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.sigmaPos i)

/-- Elementary negative braid generator `σ_i⁻¹` in `SingularBraidMonoid n`. -/
def sigmaInv {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.sigmaNeg i)

/-- Elementary singular generator `τ_i` in `SingularBraidMonoid n`. -/
def tau {n : ℕ} (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of (SingularBraidRel n) (.tauGen i)

/-- Definitional presentation formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) :
    sigma i = PresentedMonoid.of (SingularBraidRel n) (.sigmaPos i) := rfl

/-- Definitional presentation formula for `sigmaInv i`. -/
lemma sigmaInv_def {n : ℕ} (i : Fin (n - 1)) :
    sigmaInv i = PresentedMonoid.of (SingularBraidRel n) (.sigmaNeg i) := rfl

/-- Definitional presentation formula for `tau i`. -/
lemma tau_def {n : ℕ} (i : Fin (n - 1)) :
    tau i = PresentedMonoid.of (SingularBraidRel n) (.tauGen i) := rfl

/-- Right inverse relation `σ_i * σ_i⁻¹ = 1` in `SingularBraidMonoid n`. -/
@[simp, grind =]
theorem sigma_mul_sigmaInv {n : ℕ} (i : Fin (n - 1)) : sigma i * sigmaInv i = 1 := by
  simpa only [sigma_def, sigmaInv_def, PresentedMonoid.of, map_mul, map_one] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_mul_inv i)

/-- Left inverse relation `σ_i⁻¹ * σ_i = 1` in `SingularBraidMonoid n`. -/
@[simp, grind =]
theorem sigmaInv_mul_sigma {n : ℕ} (i : Fin (n - 1)) : sigmaInv i * sigma i = 1 := by
  simpa only [sigma_def, sigmaInv_def, PresentedMonoid.of, map_mul, map_one] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.inv_mul_sigma i)

/-- Unit witness in `(SingularBraidMonoid n)ˣ` for `sigma i`, with inverse `sigmaInv i`. -/
def sigmaUnit {n : ℕ} (i : Fin (n - 1)) : (SingularBraidMonoid n)ˣ where
  val := sigma i
  inv := sigmaInv i
  val_inv := by exact sigma_mul_sigmaInv i
  inv_val := by exact sigmaInv_mul_sigma i

/-- Coercing `sigmaUnit i` to `SingularBraidMonoid n` yields `sigma i`. -/
@[simp, grind =]
theorem val_sigmaUnit {n : ℕ} (i : Fin (n - 1)) :
    ((sigmaUnit i : (SingularBraidMonoid n)ˣ) : SingularBraidMonoid n) = sigma i := rfl

/-- Coercing `(sigmaUnit i)⁻¹` to `SingularBraidMonoid n` yields `sigmaInv i`. -/
@[simp, grind =]
theorem val_inv_sigmaUnit {n : ℕ} (i : Fin (n - 1)) :
    (((sigmaUnit i)⁻¹ : (SingularBraidMonoid n)ˣ) : SingularBraidMonoid n) = sigmaInv i := rfl

/-- Every positive crossing generator `sigma i` is a unit in `SingularBraidMonoid n`. -/
theorem isUnit_sigma {n : ℕ} (i : Fin (n - 1)) : IsUnit (sigma i) := (sigmaUnit i).isUnit

/-- Every negative crossing generator `sigmaInv i` is a unit in `SingularBraidMonoid n`. -/
theorem isUnit_sigmaInv {n : ℕ} (i : Fin (n - 1)) : IsUnit (sigmaInv i) := (sigmaUnit i)⁻¹.isUnit

/-- Distant positive braid generators commute in `SingularBraidMonoid n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i := by
  simpa only [sigma_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_comm h)

/-- Adjacent positive braid generators satisfy the Artin braid relation in
`SingularBraidMonoid n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  simpa only [sigma_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_braid h)

/-- Distant singular generators commute in `SingularBraidMonoid n`. -/
theorem tau_mul_tau_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * tau j = tau j * tau i := by
  simpa only [tau_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.tau_comm h)

/-- Distant singular and positive braid generators commute in `SingularBraidMonoid n`. -/
theorem tau_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * sigma j = sigma j * tau i := by
  simpa only [tau_def, sigma_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.tau_sigma_comm h)

/-- Distant singular and negative braid generators commute in `SingularBraidMonoid n`. -/
theorem tau_mul_sigmaInv_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * sigmaInv j = sigmaInv j * tau i := by
  calc tau i * sigmaInv j
      = sigmaInv j * (sigma j * tau i) * sigmaInv j := by
        rw [← mul_assoc, sigmaInv_mul_sigma, one_mul]
    _ = sigmaInv j * (tau i * sigma j) * sigmaInv j := by rw [tau_mul_sigma_comm h]
    _ = sigmaInv j * tau i := by rw [mul_assoc, mul_assoc, sigma_mul_sigmaInv, mul_one]

/-- Each singular generator `tau i` commutes with its corresponding crossing `sigma i`. -/
theorem tau_mul_sigma_self {n : ℕ} (i : Fin (n - 1)) : tau i * sigma i = sigma i * tau i := by
  simpa only [tau_def, sigma_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.tau_sigma_self i)

/-- Each singular generator `tau i` commutes with its corresponding inverse `sigmaInv i`. -/
theorem tau_mul_sigmaInv_self {n : ℕ} (i : Fin (n - 1)) :
    tau i * sigmaInv i = sigmaInv i * tau i := by
  calc tau i * sigmaInv i
      = sigmaInv i * (sigma i * tau i) * sigmaInv i := by
        rw [← mul_assoc, sigmaInv_mul_sigma, one_mul]
    _ = sigmaInv i * (tau i * sigma i) * sigmaInv i := by rw [tau_mul_sigma_self i]
    _ = sigmaInv i * tau i := by rw [mul_assoc, mul_assoc, sigma_mul_sigmaInv, mul_one]

/-- Mixed adjacent braid-singular relation `σ_i * σ_j * τ_i = τ_j * σ_i * σ_j` for `|i - j| = 1`
in `SingularBraidMonoid n`. -/
theorem sigma_mul_sigma_mul_tau {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * tau i = tau j * sigma i * sigma j := by
  simpa only [sigma_def, tau_def, PresentedMonoid.of, map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (SingularBraidRel.sigma_sigma_tau h)

/-- Forward adjacent braid-singular relation `σ_i * σ_{i+1} * τ_i = τ_{i+1} * σ_i * σ_{i+1}` for
`(i : ℕ) + 1 = j`. -/
theorem sigma_mul_sigmaSucc_mul_tau {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma i * sigma j * tau i = tau j * sigma i * sigma j :=
  sigma_mul_sigma_mul_tau (Or.inl h)

/-- Reverse adjacent braid-singular relation `σ_{i+1} * σ_i * τ_{i+1} = τ_i * σ_{i+1} * σ_i` for
`(i : ℕ) + 1 = j`. -/
theorem sigmaSucc_mul_sigma_mul_tauSucc {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma j * sigma i * tau j = tau i * sigma j * sigma i :=
  sigma_mul_sigma_mul_tau (Or.inr h)

/-- Universal property of `SingularBraidMonoid n`: families `sPos`, `sNeg`, `t` in a monoid `M`
satisfying the inverse, braid, singular, and mixed relations determine a monoid homomorphism
`SingularBraidMonoid n →* M`. -/
def lift {n : ℕ} {M : Type*} [Monoid M] (sPos sNeg t : Fin (n - 1) → M)
    (hMulInv : ∀ i : Fin (n - 1), sPos i * sNeg i = 1)
    (hInvMul : ∀ i : Fin (n - 1), sNeg i * sPos i = 1)
    (hSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → sPos i * sPos j = sPos j * sPos i)
    (hSigmaBraid : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → sPos i * sPos j * sPos i = sPos j * sPos i * sPos j)
    (hTauComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * t j = t j * t i)
    (hTauSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * sPos j = sPos j * t i)
    (hTauSigmaSelf : ∀ i : Fin (n - 1), t i * sPos i = sPos i * t i)
    (hSigmaSigmaTau : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → sPos i * sPos j * t i = t j * sPos i * sPos j) :
    SingularBraidMonoid n →* M :=
  PresentedMonoid.lift
    (fun g ↦ match g with | .sigmaPos i => sPos i | .sigmaNeg i => sNeg i | .tauGen i => t i)
    (by
      intro a b hab
      rcases hab with i | i | h | h | h | h | i | h
      · simpa using hMulInv i
      · simpa using hInvMul i
      · simpa using hSigmaComm h
      · simpa using hSigmaBraid h
      · simpa using hTauComm h
      · simpa using hTauSigmaComm h
      · simpa using hTauSigmaSelf i
      · simpa using hSigmaSigmaTau h)

/-- `SingularBraidMonoid.lift` evaluates on `sigma i` to `sPos i`. -/
@[simp, grind =]
theorem lift_sigma {n : ℕ} {M : Type*} [Monoid M] (sPos sNeg t : Fin (n - 1) → M)
    (hMulInv) (hInvMul) (hSigmaComm) (hSigmaBraid) (hTauComm) (hTauSigmaComm) (hTauSigmaSelf)
    (hSigmaSigmaTau) (i : Fin (n - 1)) :
    lift sPos sNeg t hMulInv hInvMul hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (sigma i) = sPos i := rfl

/-- `SingularBraidMonoid.lift` evaluates on `sigmaInv i` to `sNeg i`. -/
@[simp, grind =]
theorem lift_sigmaInv {n : ℕ} {M : Type*} [Monoid M] (sPos sNeg t : Fin (n - 1) → M)
    (hMulInv) (hInvMul) (hSigmaComm) (hSigmaBraid) (hTauComm) (hTauSigmaComm) (hTauSigmaSelf)
    (hSigmaSigmaTau) (i : Fin (n - 1)) :
    lift sPos sNeg t hMulInv hInvMul hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (sigmaInv i) = sNeg i := rfl

/-- `SingularBraidMonoid.lift` evaluates on `tau i` to `t i`. -/
@[simp, grind =]
theorem lift_tau {n : ℕ} {M : Type*} [Monoid M] (sPos sNeg t : Fin (n - 1) → M)
    (hMulInv) (hInvMul) (hSigmaComm) (hSigmaBraid) (hTauComm) (hTauSigmaComm) (hTauSigmaSelf)
    (hSigmaSigmaTau) (i : Fin (n - 1)) :
    lift sPos sNeg t hMulInv hInvMul hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (tau i) = t i := rfl

/-- Two monoid homomorphisms from `SingularBraidMonoid n` are equal once they agree on all
positive crossings `sigma i` and all singular crossings `tau i`. -/
theorem hom_ext {n : ℕ} {M : Type*} [Monoid M] {f g : SingularBraidMonoid n →* M}
    (hSigma : ∀ i : Fin (n - 1), f (sigma i) = g (sigma i))
    (hTau : ∀ i : Fin (n - 1), f (tau i) = g (tau i)) : f = g := by
  refine PresentedMonoid.ext (SingularBraidRel n) fun x ↦ ?_
  cases x with
  | sigmaPos i => exact hSigma i
  | sigmaNeg i =>
    calc f (sigmaInv i)
        = f (sigmaInv i) * (g (sigma i) * g (sigmaInv i)) := by
          rw [← map_mul, sigma_mul_sigmaInv, map_one, mul_one]
      _ = (f (sigmaInv i) * f (sigma i)) * g (sigmaInv i) := by rw [← hSigma i, mul_assoc]
      _ = g (sigmaInv i) := by rw [← map_mul, sigmaInv_mul_sigma, map_one, one_mul]
  | tauGen i => exact hTau i

/-- Canonical homomorphism from `TauCeti.BraidGroup n` into `(SingularBraidMonoid n)ˣ`. -/
def ofBraidUnits {n : ℕ} : TauCeti.BraidGroup n →* (SingularBraidMonoid n)ˣ :=
  TauCeti.BraidGroup.lift sigmaUnit
    (fun h ↦ Units.ext (sigma_mul_sigma_comm h))
    (fun h ↦ Units.ext (sigma_braid h))

/-- `ofBraidUnits` maps `TauCeti.BraidGroup.sigma i` to `sigmaUnit i`. -/
@[simp, grind =]
theorem ofBraidUnits_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraidUnits (TauCeti.BraidGroup.sigma i) = sigmaUnit i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Canonical monoid homomorphism from `TauCeti.BraidGroup n` to `SingularBraidMonoid n`. -/
def ofBraid {n : ℕ} : TauCeti.BraidGroup n →* SingularBraidMonoid n :=
  (Units.coeHom (SingularBraidMonoid n)).comp ofBraidUnits

/-- Definitional factorization of `ofBraid` through `ofBraidUnits`. -/
lemma ofBraid_def {n : ℕ} :
    (ofBraid (n := n)) = (Units.coeHom (SingularBraidMonoid n)).comp ofBraidUnits := rfl

/-- `ofBraid` sends `TauCeti.BraidGroup.sigma i` to `sigma i`. -/
@[simp, grind =]
theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid_def, MonoidHom.comp_apply, ofBraidUnits_sigma, Units.coeHom_apply, val_sigmaUnit]

/-- `ofBraid` sends `(TauCeti.BraidGroup.sigma i)⁻¹` to `sigmaInv i`. -/
@[simp, grind =]
theorem ofBraid_sigma_inv {n : ℕ} (i : Fin (n - 1)) :
    ofBraid (TauCeti.BraidGroup.sigma i)⁻¹ = sigmaInv i := by
  rw [ofBraid_def, MonoidHom.comp_apply, map_inv, ofBraidUnits_sigma, Units.coeHom_apply,
    val_inv_sigmaUnit]

/-- Construct `SingularBraidMonoid n →* M` extending a braid representation
`φ : TauCeti.BraidGroup n →* Mˣ` together with singular images `t : Fin (n - 1) → M` satisfying
the singular and mixed relations. -/
def liftOfBraid {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * t j = t j * t i)
    (hTauSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
        t i * (φ (TauCeti.BraidGroup.sigma j) : M) =
          (φ (TauCeti.BraidGroup.sigma j) : M) * t i)
    (hTauSigmaSelf : ∀ i : Fin (n - 1),
      t i * (φ (TauCeti.BraidGroup.sigma i) : M) =
        (φ (TauCeti.BraidGroup.sigma i) : M) * t i)
    (hSigmaSigmaTau : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        (φ (TauCeti.BraidGroup.sigma i) : M) * (φ (TauCeti.BraidGroup.sigma j) : M) * t i =
          t j * (φ (TauCeti.BraidGroup.sigma i) : M) * (φ (TauCeti.BraidGroup.sigma j) : M)) :
    SingularBraidMonoid n →* M :=
  lift
    (fun i ↦ (φ (TauCeti.BraidGroup.sigma i) : M))
    (fun i ↦ (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Mˣ) : M))
    t (fun _ ↦ Units.mul_inv _) (fun _ ↦ Units.inv_mul _)
    (fun h ↦ by simp only [← Units.val_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm h])
    (fun h ↦ by simp only [← Units.val_mul, ← map_mul, TauCeti.BraidGroup.sigma_braid h])
    hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau

/-- `liftOfBraid` evaluates on `sigma i` to `(φ (TauCeti.BraidGroup.sigma i) : M)`. -/
@[simp, grind =]
theorem liftOfBraid_sigma {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau (sigma i) =
      (φ (TauCeti.BraidGroup.sigma i) : M) := rfl

/-- `liftOfBraid` evaluates on `sigmaInv i` to `((φ (TauCeti.BraidGroup.sigma i))⁻¹ : M)`. -/
@[simp, grind =]
theorem liftOfBraid_sigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau (sigmaInv i) =
      (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Mˣ) : M) := rfl

/-- `liftOfBraid` evaluates on `tau i` to `t i`. -/
@[simp, grind =]
theorem liftOfBraid_tau {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau (tau i) = t i := rfl

/-- Composing `liftOfBraid φ t ...` with `ofBraid` recovers `(Units.coeHom M).comp φ`. -/
@[simp, grind =]
theorem liftOfBraid_comp_ofBraid {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) :
    (liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau).comp ofBraid =
      (Units.coeHom M).comp φ := by
  ext b
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul x y ihx ihy => simp_all
  | inv x ihx =>
    simp only [MonoidHom.comp_apply, Units.coeHom_apply] at ihx ⊢
    set F := liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau
    calc F (ofBraid x⁻¹)
        = F (ofBraid x⁻¹) * ((φ x : M) * (((φ x)⁻¹ : Mˣ) : M)) := by
          rw [Units.mul_inv, mul_one]
      _ = (F (ofBraid x⁻¹) * F (ofBraid x)) * (((φ x)⁻¹ : Mˣ) : M) := by rw [← ihx, mul_assoc]
      _ = (φ x⁻¹ : M) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul, map_inv]

/-- Pointwise evaluation of `liftOfBraid` on an embedded braid `ofBraid b`. -/
@[simp, grind =]
theorem liftOfBraid_ofBraid {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (b : TauCeti.BraidGroup n) :
    liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau (ofBraid b) =
      (φ b : M) :=
  DFunLike.congr_fun
    (liftOfBraid_comp_ofBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau) b

/-- Construct `SingularBraidMonoid n →* M` directly from a family of units `s : Fin (n - 1) → Mˣ`
satisfying the braid relations and a family `t : Fin (n - 1) → M` satisfying the singular and
mixed relations. -/
def liftOfUnits {n : ℕ} {M : Type*} [Monoid M]
    (s : Fin (n - 1) → Mˣ) (t : Fin (n - 1) → M)
    (hSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → (s i : M) * (s j : M) = (s j : M) * (s i : M))
    (hSigmaBraid : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        (s i : M) * (s j : M) * (s i : M) = (s j : M) * (s i : M) * (s j : M))
    (hTauComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * t j = t j * t i)
    (hTauSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * (s j : M) = (s j : M) * t i)
    (hTauSigmaSelf : ∀ i : Fin (n - 1), t i * (s i : M) = (s i : M) * t i)
    (hSigmaSigmaTau : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        (s i : M) * (s j : M) * t i = t j * (s i : M) * (s j : M)) :
    SingularBraidMonoid n →* M :=
  liftOfBraid
    (TauCeti.BraidGroup.lift s
      (fun h ↦ Units.ext (hSigmaComm h)) (fun h ↦ Units.ext (hSigmaBraid h)))
    t hTauComm
    (fun h ↦ by simpa using hTauSigmaComm h)
    (fun i ↦ by simpa using hTauSigmaSelf i)
    (fun h ↦ by simpa using hSigmaSigmaTau h)

/-- `liftOfUnits` evaluates on `sigma i` to `(s i : M)`. -/
@[simp, grind =]
theorem liftOfUnits_sigma {n : ℕ} {M : Type*} [Monoid M]
    (s : Fin (n - 1) → Mˣ) (t : Fin (n - 1) → M) (hSigmaComm) (hSigmaBraid)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfUnits s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (sigma i) = (s i : M) := by simp [liftOfUnits]

/-- `liftOfUnits` evaluates on `sigmaInv i` to `((s i)⁻¹ : M)`. -/
@[simp, grind =]
theorem liftOfUnits_sigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (s : Fin (n - 1) → Mˣ) (t : Fin (n - 1) → M) (hSigmaComm) (hSigmaBraid)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfUnits s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (sigmaInv i) = (((s i)⁻¹ : Mˣ) : M) := by simp [liftOfUnits]

/-- `liftOfUnits` evaluates on `tau i` to `t i`. -/
@[simp, grind =]
theorem liftOfUnits_tau {n : ℕ} {M : Type*} [Monoid M]
    (s : Fin (n - 1) → Mˣ) (t : Fin (n - 1) → M) (hSigmaComm) (hSigmaBraid)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) (i : Fin (n - 1)) :
    liftOfUnits s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau (tau i) = t i := rfl

/-- Composing `liftOfUnits s t ...` with `ofBraid` recovers the lifted classical braid
representation into `M`. -/
@[simp, grind =]
theorem liftOfUnits_comp_ofBraid {n : ℕ} {M : Type*} [Monoid M]
    (s : Fin (n - 1) → Mˣ) (t : Fin (n - 1) → M) (hSigmaComm) (hSigmaBraid)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) :
    (liftOfUnits s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm
      hTauSigmaSelf hSigmaSigmaTau).comp ofBraid =
      (Units.coeHom M).comp
        (TauCeti.BraidGroup.lift s
          (fun h ↦ Units.ext (hSigmaComm h)) (fun h ↦ Units.ext (hSigmaBraid h))) :=
  liftOfBraid_comp_ofBraid _ _ _ _ _ _

/-! ### Conjugacy of Singular Generators and Pure-Braid Commutation -/

/-- Adjacent singular generators in `SingularBraidMonoid n` are conjugate via
`σ_i * σ_j * τ_i * σ_j⁻¹ * σ_i⁻¹ = τ_j` whenever `|i - j| = 1`. -/
theorem tau_eq_conj_of_adj {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * tau i * sigmaInv j * sigmaInv i = tau j := by
  rw [sigma_mul_sigma_mul_tau h, mul_assoc (tau j * sigma i), sigma_mul_sigmaInv, mul_one,
    mul_assoc, sigma_mul_sigmaInv, mul_one]

private lemma exists_braid_conj_tau_of_le {n : ℕ} :
    ∀ (d : ℕ) {i j : Fin (n - 1)}, (j : ℕ) - (i : ℕ) = d → (i : ℕ) ≤ j →
      ∃ b : TauCeti.BraidGroup n, ofBraid b * tau i * ofBraid b⁻¹ = tau j
  | 0, i, j, hd, hij => by
    have hij' : i = j := Fin.ext (by omega)
    subst hij'
    exact ⟨1, by simp⟩
  | d + 1, i, j, hd, hij => by
    let m : Fin (n - 1) := ⟨(i : ℕ) + 1, by have := j.isLt; omega⟩
    have hm_le : (m : ℕ) ≤ j := by simp [m]; omega
    have hm_diff : (j : ℕ) - (m : ℕ) = d := by simp [m]; omega
    obtain ⟨b₂, hb₂⟩ := exists_braid_conj_tau_of_le d hm_diff hm_le
    set b₁ : TauCeti.BraidGroup n :=
      TauCeti.BraidGroup.sigma i * TauCeti.BraidGroup.sigma m with hb₁_def
    have hb₁ : ofBraid b₁ * tau i * ofBraid b₁⁻¹ = tau m := by
      rw [hb₁_def]
      simp only [mul_inv_rev, map_mul, ofBraid_sigma, ofBraid_sigma_inv]
      simpa only [mul_assoc] using tau_eq_conj_of_adj (i := i) (j := m) (Or.inl rfl)
    refine ⟨b₂ * b₁, ?_⟩
    calc ofBraid (b₂ * b₁) * tau i * ofBraid (b₂ * b₁)⁻¹
        = ofBraid b₂ * (ofBraid b₁ * tau i * ofBraid b₁⁻¹) * ofBraid b₂⁻¹ := by
          rw [mul_inv_rev, ofBraid.map_mul b₂ b₁, ofBraid.map_mul b₁⁻¹ b₂⁻¹]
          simp only [mul_assoc]
      _ = tau j := by rw [hb₁, hb₂]

/-- Every pair of singular generators `tau i` and `tau j` in `SingularBraidMonoid n` is conjugate
by an embedded classical braid `ofBraid b`. -/
theorem exists_braid_conj_tau {n : ℕ} (i j : Fin (n - 1)) :
    ∃ b : TauCeti.BraidGroup n, ofBraid b * tau i * ofBraid b⁻¹ = tau j := by
  rcases le_total (i : ℕ) (j : ℕ) with hij | hji
  · exact exists_braid_conj_tau_of_le ((j : ℕ) - (i : ℕ)) rfl hij
  · obtain ⟨b, hb⟩ := exists_braid_conj_tau_of_le ((i : ℕ) - (j : ℕ)) rfl hji
    refine ⟨b⁻¹, ?_⟩
    rw [inv_inv, ← hb]
    calc ofBraid b⁻¹ * (ofBraid b * tau j * ofBraid b⁻¹) * ofBraid b
        = (ofBraid b⁻¹ * ofBraid b) * tau j * (ofBraid b⁻¹ * ofBraid b) := by
          simp only [mul_assoc]
      _ = tau j := by simp only [← map_mul, inv_mul_cancel, map_one, one_mul, mul_one]

/-- Every pair of singular generators `tau i` and `tau j` in `SingularBraidMonoid n` is conjugate
by a unit in `(SingularBraidMonoid n)ˣ`. -/
theorem exists_unit_conj_tau {n : ℕ} (i j : Fin (n - 1)) :
    ∃ u : (SingularBraidMonoid n)ˣ,
      (u : SingularBraidMonoid n) * tau i * ↑u⁻¹ = tau j := by
  obtain ⟨b, hb⟩ := exists_braid_conj_tau i j
  exact ⟨ofBraidUnits b, by
    simpa only [ofBraid_def, MonoidHom.comp_apply, map_inv, Units.coeHom_apply] using hb⟩

/-- Adjacent pure-braid commutation identity in `SingularBraidMonoid n`: for `|i - j| = 1`, the
element `σ_j * (σ_i * σ_i) * σ_j` commutes with `τ_i`. -/
theorem sigma_sq_conj_comm_tau {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (sigma j * (sigma i * sigma i) * sigma j) * tau i =
      tau i * (sigma j * (sigma i * sigma i) * sigma j) := by
  calc (sigma j * (sigma i * sigma i) * sigma j) * tau i
      = sigma j * sigma i * (sigma i * sigma j * tau i) := by simp only [mul_assoc]
    _ = (sigma j * sigma i * tau j) * sigma i * sigma j := by
        rw [sigma_mul_sigma_mul_tau h]; simp only [mul_assoc]
    _ = tau i * (sigma j * (sigma i * sigma i) * sigma j) := by
        rw [sigma_mul_sigma_mul_tau h.symm]; simp only [mul_assoc]

end SingularBraidMonoid

/-! ### 2. Singular Braid Group (`SingularBraidGroup n`), Non-Degeneracy, and Unit Promotion -/

/-- Inductive relator predicate on `FreeGroup (Fin (n - 1) ⊕ Fin (n - 1))` defining the singular
braid group on `n` strands, with `Sum.inl i` for `σ_i` and `Sum.inr i` for `τ_i`. -/
inductive SingularBraidGroupRelWord (n : ℕ) :
    FreeGroup (Fin (n - 1) ⊕ Fin (n - 1)) → Prop
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inl i) * FreeGroup.of (.inl j)) *
          (FreeGroup.of (.inl j) * FreeGroup.of (.inl i))⁻¹)
  | sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inl i) * FreeGroup.of (.inl j) * FreeGroup.of (.inl i)) *
          (FreeGroup.of (.inl j) * FreeGroup.of (.inl i) * FreeGroup.of (.inl j))⁻¹)
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inr i) * FreeGroup.of (.inr j)) *
          (FreeGroup.of (.inr j) * FreeGroup.of (.inr i))⁻¹)
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inr i) * FreeGroup.of (.inl j)) *
          (FreeGroup.of (.inl j) * FreeGroup.of (.inr i))⁻¹)
  | tau_sigma_self (i : Fin (n - 1)) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inr i) * FreeGroup.of (.inl i)) *
          (FreeGroup.of (.inl i) * FreeGroup.of (.inr i))⁻¹)
  | sigma_sigma_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      SingularBraidGroupRelWord n
        ((FreeGroup.of (.inl i) * FreeGroup.of (.inl j) * FreeGroup.of (.inr i)) *
          (FreeGroup.of (.inr j) * FreeGroup.of (.inl i) * FreeGroup.of (.inl j))⁻¹)

/-- Relator set in `FreeGroup (Fin (n - 1) ⊕ Fin (n - 1))` for `SingularBraidGroup n`. -/
def SingularBraidGroupRel (n : ℕ) : Set (FreeGroup (Fin (n - 1) ⊕ Fin (n - 1))) :=
  Set.ofPred (SingularBraidGroupRelWord n)

/-- The singular braid group on `n` strands, constructed as the group presented on
`Fin (n - 1) ⊕ Fin (n - 1)` by `SingularBraidGroupRel n`. -/
abbrev SingularBraidGroup (n : ℕ) : Type :=
  PresentedGroup (SingularBraidGroupRel n)

namespace SingularBraidGroup

/-- Elementary braid generator `σ_i` in `SingularBraidGroup n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : SingularBraidGroup n := PresentedGroup.of (.inl i)

/-- Elementary singular generator `τ_i` in `SingularBraidGroup n`. -/
def tau {n : ℕ} (i : Fin (n - 1)) : SingularBraidGroup n := PresentedGroup.of (.inr i)

/-- Definitional presentation formula for `SingularBraidGroup.sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) :
    sigma i = PresentedGroup.of (rels := SingularBraidGroupRel n) (.inl i) := rfl

/-- Definitional presentation formula for `SingularBraidGroup.tau i`. -/
lemma tau_def {n : ℕ} (i : Fin (n - 1)) :
    tau i = PresentedGroup.of (rels := SingularBraidGroupRel n) (.inr i) := rfl

/-- Distant braid generators commute in `SingularBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i := by
  simpa only [sigma_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.sigma_comm h)

/-- Adjacent braid generators satisfy the Artin braid relation in `SingularBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  simpa only [sigma_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.sigma_braid h)

/-- Distant singular generators commute in `SingularBraidGroup n`. -/
theorem tau_mul_tau_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * tau j = tau j * tau i := by
  simpa only [tau_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.tau_comm h)

/-- Distant singular and braid generators commute in `SingularBraidGroup n`. -/
theorem tau_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : tau i * sigma j = sigma j * tau i := by
  simpa only [tau_def, sigma_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.tau_sigma_comm h)

/-- Each singular generator `tau i` commutes with `sigma i` in `SingularBraidGroup n`. -/
theorem tau_mul_sigma_self {n : ℕ} (i : Fin (n - 1)) : tau i * sigma i = sigma i * tau i := by
  simpa only [tau_def, sigma_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.tau_sigma_self i)

/-- Mixed adjacent braid-singular relation `σ_i * σ_j * τ_i = τ_j * σ_i * σ_j` for `|i - j| = 1`
in `SingularBraidGroup n`. -/
theorem sigma_mul_sigma_mul_tau {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * tau i = tau j * sigma i * sigma j := by
  simpa only [sigma_def, tau_def, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := SingularBraidGroupRel n)
      (SingularBraidGroupRelWord.sigma_sigma_tau h)

/-- Universal property of `SingularBraidGroup n`: families `s, t : Fin (n - 1) → G` in a group `G`
satisfying the braid, singular, and mixed relations extend to a group homomorphism
`SingularBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (s t : Fin (n - 1) → G)
    (hSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → s i * s j = s j * s i)
    (hSigmaBraid : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → s i * s j * s i = s j * s i * s j)
    (hTauComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * t j = t j * t i)
    (hTauSigmaComm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → t i * s j = s j * t i)
    (hTauSigmaSelf : ∀ i : Fin (n - 1), t i * s i = s i * t i)
    (hSigmaSigmaTau : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → s i * s j * t i = t j * s i * s j) :
    SingularBraidGroup n →* G :=
  PresentedGroup.toGroup (f := Sum.elim s t) (rels := SingularBraidGroupRel n) <| by
    intro r hr
    rcases hr with h | h | h | h | i | h
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, mul_inv_eq_one] using
        hSigmaComm h
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, mul_inv_eq_one] using
        hSigmaBraid h
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr, mul_inv_eq_one] using
        hTauComm h
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        mul_inv_eq_one] using hTauSigmaComm h
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        mul_inv_eq_one] using hTauSigmaSelf i
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        mul_inv_eq_one] using hSigmaSigmaTau h

/-- `SingularBraidGroup.lift` evaluates on `sigma i` to `s i`. -/
@[simp, grind =]
theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (s t : Fin (n - 1) → G)
    (hSigmaComm) (hSigmaBraid) (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau)
    (i : Fin (n - 1)) :
    lift s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau
      (sigma i) = s i := PresentedGroup.toGroup.of _

/-- `SingularBraidGroup.lift` evaluates on `tau i` to `t i`. -/
@[simp, grind =]
theorem lift_tau {n : ℕ} {G : Type*} [Group G] (s t : Fin (n - 1) → G)
    (hSigmaComm) (hSigmaBraid) (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau)
    (i : Fin (n - 1)) :
    lift s t hSigmaComm hSigmaBraid hTauComm hTauSigmaComm hTauSigmaSelf hSigmaSigmaTau
      (tau i) = t i := PresentedGroup.toGroup.of _

/-- Two group homomorphisms from `SingularBraidGroup n` are equal if they agree on all `sigma i`
and `tau i`. -/
theorem hom_ext {n : ℕ} {G : Type*} [Group G] {f g : SingularBraidGroup n →* G}
    (hSigma : ∀ i : Fin (n - 1), f (sigma i) = g (sigma i))
    (hTau : ∀ i : Fin (n - 1), f (tau i) = g (tau i)) : f = g :=
  PresentedGroup.ext (Sum.rec hSigma hTau)

/-- Canonical inclusion homomorphism from `TauCeti.BraidGroup n` into `SingularBraidGroup n`. -/
def ofBraid {n : ℕ} : TauCeti.BraidGroup n →* SingularBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- `SingularBraidGroup.ofBraid` maps `TauCeti.BraidGroup.sigma i` to `sigma i`. -/
@[simp, grind =]
theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid (TauCeti.BraidGroup.sigma i) = sigma i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Retraction homomorphism `SingularBraidGroup n →* TauCeti.BraidGroup n` sending `sigma i` to
`sigma i` and killing every singular generator `tau i ↦ 1`. -/
def retractToBraid {n : ℕ} : SingularBraidGroup n →* TauCeti.BraidGroup n :=
  lift TauCeti.BraidGroup.sigma (fun _ ↦ 1)
    (fun h ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm h)
    (fun h ↦ TauCeti.BraidGroup.sigma_braid h)
    (fun _ ↦ rfl) (fun _ ↦ by rw [one_mul, mul_one])
    (fun _ ↦ by rw [one_mul, mul_one]) (fun _ ↦ by rw [mul_one, one_mul])

/-- `retractToBraid` preserves `sigma i`. -/
@[simp, grind =]
theorem retractToBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    retractToBraid (sigma i) = TauCeti.BraidGroup.sigma i := lift_sigma _ _ _ _ _ _ _ _ i

/-- `retractToBraid` sends `tau i` to `1`. -/
@[simp, grind =]
theorem retractToBraid_tau {n : ℕ} (i : Fin (n - 1)) :
    retractToBraid (tau i) = 1 := lift_tau _ _ _ _ _ _ _ _ i

/-- `retractToBraid` is a left inverse to `SingularBraidGroup.ofBraid` as a group homomorphism. -/
@[simp, grind =]
theorem retractToBraid_comp_ofBraid {n : ℕ} :
    (retractToBraid (n := n)).comp ofBraid = MonoidHom.id (TauCeti.BraidGroup n) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- Pointwise retraction identity `retractToBraid (ofBraid b) = b`. -/
@[simp, grind =]
theorem retractToBraid_ofBraid {n : ℕ} (b : TauCeti.BraidGroup n) :
    retractToBraid (ofBraid b) = b :=
  DFunLike.congr_fun retractToBraid_comp_ofBraid b

/-- The canonical homomorphism `TauCeti.BraidGroup n →* SingularBraidGroup n` is injective. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (ofBraid (n := n)) :=
  Function.LeftInverse.injective retractToBraid_ofBraid

/-- Singular exponent-sum homomorphism `SingularBraidGroup n →* Multiplicative ℤ` sending
`sigma i ↦ 1` and `tau i ↦ ofAdd 1`. -/
def tauExpSum {n : ℕ} : SingularBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [mul_one, one_mul]) (fun _ ↦ by rw [mul_one, one_mul])
    (fun _ ↦ by rw [one_mul, one_mul, mul_one, mul_one])

/-- `tauExpSum` sends `sigma i` to `1`. -/
@[simp, grind =]
theorem tauExpSum_sigma {n : ℕ} (i : Fin (n - 1)) : tauExpSum (sigma i) = 1 :=
  lift_sigma _ _ _ _ _ _ _ _ i

/-- `tauExpSum` sends `tau i` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem tauExpSum_tau {n : ℕ} (i : Fin (n - 1)) :
    tauExpSum (tau i) = Multiplicative.ofAdd 1 := lift_tau _ _ _ _ _ _ _ _ i

/-- Every elementary singular generator in `SingularBraidGroup n` is nontrivial. -/
@[simp]
theorem tau_ne_one {n : ℕ} (i : Fin (n - 1)) : tau i ≠ 1 := by
  intro h
  have h1 := congrArg (fun x ↦ Multiplicative.toAdd (tauExpSum x)) h
  simp at h1

/-- Every elementary braid generator in `SingularBraidGroup n` is nontrivial. -/
@[simp]
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h1 := congrArg retractToBraid h
  rw [retractToBraid_sigma, map_one] at h1
  exact TauCeti.BraidGroup.sigma_ne_one i h1

end SingularBraidGroup

namespace SingularBraidMonoid

/-- Canonical monoid homomorphism from `SingularBraidMonoid n` to `SingularBraidGroup n`. -/
def toGroup {n : ℕ} : SingularBraidMonoid n →* SingularBraidGroup n :=
  lift SingularBraidGroup.sigma (fun i ↦ (SingularBraidGroup.sigma i)⁻¹) SingularBraidGroup.tau
    (fun _ ↦ mul_inv_cancel _) (fun _ ↦ inv_mul_cancel _)
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_comm h)
    (fun h ↦ SingularBraidGroup.sigma_braid h)
    (fun h ↦ SingularBraidGroup.tau_mul_tau_comm h)
    (fun h ↦ SingularBraidGroup.tau_mul_sigma_comm h)
    (fun i ↦ SingularBraidGroup.tau_mul_sigma_self i)
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_mul_tau h)

/-- `toGroup` maps `SingularBraidMonoid.sigma i` to `SingularBraidGroup.sigma i`. -/
@[simp, grind =]
theorem toGroup_sigma {n : ℕ} (i : Fin (n - 1)) :
    toGroup (sigma i) = SingularBraidGroup.sigma i := rfl

/-- `toGroup` maps `SingularBraidMonoid.sigmaInv i` to `(SingularBraidGroup.sigma i)⁻¹`. -/
@[simp, grind =]
theorem toGroup_sigmaInv {n : ℕ} (i : Fin (n - 1)) :
    toGroup (sigmaInv i) = (SingularBraidGroup.sigma i)⁻¹ := rfl

/-- `toGroup` maps `SingularBraidMonoid.tau i` to `SingularBraidGroup.tau i`. -/
@[simp, grind =]
theorem toGroup_tau {n : ℕ} (i : Fin (n - 1)) :
    toGroup (tau i) = SingularBraidGroup.tau i := rfl

/-- Compatibility between `toGroup` and the canonical braid inclusions into `SingularBraidMonoid n`
and `SingularBraidGroup n`. -/
@[simp, grind =]
theorem toGroup_comp_ofBraid {n : ℕ} :
    (toGroup (n := n)).comp ofBraid = SingularBraidGroup.ofBraid :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- Pointwise compatibility `toGroup (ofBraid b) = SingularBraidGroup.ofBraid b`. -/
@[simp, grind =]
theorem toGroup_ofBraid {n : ℕ} (b : TauCeti.BraidGroup n) :
    toGroup (ofBraid b) = SingularBraidGroup.ofBraid b :=
  DFunLike.congr_fun toGroup_comp_ofBraid b

/-- The canonical inclusion `TauCeti.BraidGroup n →* SingularBraidMonoid n` is injective. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (ofBraid (n := n)) :=
  Function.Injective.of_comp (f := toGroup (n := n))
    (by simpa only [← MonoidHom.coe_comp, toGroup_comp_ofBraid] using
      SingularBraidGroup.ofBraid_injective n)

/-- Singular degree homomorphism `SingularBraidMonoid n →* Multiplicative ℕ` counting the total
number of singular crossings `tau i` in a singular braid word. -/
def tauDegree {n : ℕ} : SingularBraidMonoid n →* Multiplicative ℕ :=
  lift (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ mul_one 1) (fun _ ↦ mul_one 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [mul_one, one_mul]) (fun _ ↦ by rw [mul_one, one_mul])
    (fun _ ↦ by rw [one_mul, one_mul, mul_one, mul_one])

/-- `tauDegree` vanishes on positive crossings `sigma i`. -/
@[simp, grind =]
theorem tauDegree_sigma {n : ℕ} (i : Fin (n - 1)) : tauDegree (sigma i) = 1 := rfl

/-- `tauDegree` vanishes on negative crossings `sigmaInv i`. -/
@[simp, grind =]
theorem tauDegree_sigmaInv {n : ℕ} (i : Fin (n - 1)) : tauDegree (sigmaInv i) = 1 := rfl

/-- `tauDegree` assigns `Multiplicative.ofAdd 1` to each singular crossing `tau i`. -/
@[simp, grind =]
theorem tauDegree_tau {n : ℕ} (i : Fin (n - 1)) :
    tauDegree (tau i) = Multiplicative.ofAdd 1 := rfl

/-- Every classical braid embedded via `ofBraid` has singular degree `1` (`ofAdd 0`). -/
@[simp, grind =]
theorem tauDegree_ofBraid {n : ℕ} (b : TauCeti.BraidGroup n) : tauDegree (ofBraid b) = 1 := by
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul x y ihx ihy => simp [ihx, ihy]
  | inv x _ =>
    have hmul : tauDegree (ofBraid x⁻¹) * tauDegree (ofBraid x) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    have hadd := congrArg Multiplicative.toAdd hmul
    simp only [toAdd_mul, toAdd_one, Nat.add_eq_zero_iff] at hadd
    exact Multiplicative.toAdd.injective hadd.1

/-- No elementary singular generator `tau i` is invertible in `SingularBraidMonoid n`. -/
theorem not_isUnit_tau {n : ℕ} (i : Fin (n - 1)) : ¬ IsUnit (tau i) := by
  intro hu
  obtain ⟨u, hu'⟩ := hu.map tauDegree
  have hmul : Multiplicative.toAdd (u.val * u.inv) = Multiplicative.toAdd (1 : Multiplicative ℕ) :=
    congrArg Multiplicative.toAdd u.val_inv
  have hval : Multiplicative.toAdd u.val = 1 := by
    simpa [← hu'] using congrArg Multiplicative.toAdd (tauDegree_tau i)
  rw [toAdd_mul, hval, toAdd_one] at hmul
  omega

/-- Every elementary singular generator `tau i` in `SingularBraidMonoid n` is distinct from `1`. -/
@[simp]
theorem tau_ne_one {n : ℕ} (i : Fin (n - 1)) : tau i ≠ 1 :=
  fun h ↦ not_isUnit_tau i (h ▸ isUnit_one)

/-- Every elementary crossing generator `sigma i` in `SingularBraidMonoid n` is distinct from
`1`. -/
@[simp]
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h' : ofBraid (TauCeti.BraidGroup.sigma i) = ofBraid 1 := by simpa using h
  exact TauCeti.BraidGroup.sigma_ne_one i (ofBraid_injective n h')

/-! ### Unit Promotion from `SingularBraidMonoid n` to `SingularBraidGroup n` -/

/-- Under any monoid homomorphism `Φ : SingularBraidMonoid n →* M`, invertibility of `Φ (tau i)` is
independent of the strand index `i : Fin (n - 1)`. -/
theorem isUnit_tau_iff {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (i j : Fin (n - 1)) :
    IsUnit (Φ (tau i)) ↔ IsUnit (Φ (tau j)) := by
  suffices ∀ a b : Fin (n - 1), IsUnit (Φ (tau a)) → IsUnit (Φ (tau b)) from
    ⟨this i j, this j i⟩
  intro a b ha
  obtain ⟨u, hu⟩ := exists_unit_conj_tau a b
  rw [← hu, map_mul, map_mul]
  exact ((u.isUnit.map Φ).mul ha).mul (u⁻¹.isUnit.map Φ)

/-- Promote a monoid representation `Φ : SingularBraidMonoid n →* M` sending every singular
generator `tau i` to a unit in `M` to a group homomorphism `SingularBraidGroup n →* Mˣ`. -/
noncomputable def promoteToGroup {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i))) :
    SingularBraidGroup n →* Mˣ :=
  SingularBraidGroup.lift
    (fun i ↦ Units.map Φ (sigmaUnit i))
    (fun i ↦ (h i).unit)
    (fun hcomm ↦ Units.ext <| by
      simp only [Units.val_mul, Units.coe_map, val_sigmaUnit, ← map_mul,
        sigma_mul_sigma_comm hcomm])
    (fun hbraid ↦ Units.ext <| by
      simp only [Units.val_mul, Units.coe_map, val_sigmaUnit, ← map_mul, sigma_braid hbraid])
    (fun hcomm ↦ Units.ext <| by
      simp only [Units.val_mul, IsUnit.unit_spec, ← map_mul, tau_mul_tau_comm hcomm])
    (fun hcomm ↦ Units.ext <| by
      simp only [Units.val_mul, IsUnit.unit_spec, Units.coe_map, val_sigmaUnit, ← map_mul,
        tau_mul_sigma_comm hcomm])
    (fun i ↦ Units.ext <| by
      simp only [Units.val_mul, IsUnit.unit_spec, Units.coe_map, val_sigmaUnit, ← map_mul,
        tau_mul_sigma_self i])
    (fun hadj ↦ Units.ext <| by
      simp only [Units.val_mul, IsUnit.unit_spec, Units.coe_map, val_sigmaUnit, ← map_mul,
        sigma_mul_sigma_mul_tau hadj])

/-- Coercing `promoteToGroup Φ h (SingularBraidGroup.sigma i)` to `M` recovers `Φ (sigma i)`. -/
@[simp, grind =]
theorem val_promoteToGroup_sigma {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i)))
    (i : Fin (n - 1)) :
    (promoteToGroup Φ h (SingularBraidGroup.sigma i) : M) = Φ (sigma i) := by
  simp [promoteToGroup]

/-- Coercing `promoteToGroup Φ h (SingularBraidGroup.tau i)` to `M` recovers `Φ (tau i)`. -/
@[simp, grind =]
theorem val_promoteToGroup_tau {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i)))
    (i : Fin (n - 1)) :
    (promoteToGroup Φ h (SingularBraidGroup.tau i) : M) = Φ (tau i) := by
  simp [promoteToGroup]

/-- `promoteToGroup Φ h` extends `Φ` along `SingularBraidMonoid.toGroup`. -/
@[simp, grind =]
theorem coeHom_comp_promoteToGroup_comp_toGroup {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i))) :
    ((Units.coeHom M).comp (promoteToGroup Φ h)).comp toGroup = Φ := by
  refine hom_ext (fun i ↦ ?_) (fun i ↦ ?_) <;> simp

/-- Pointwise factorization `(promoteToGroup Φ h (toGroup x) : M) = Φ x`. -/
@[simp, grind =]
theorem val_promoteToGroup_toGroup {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i)))
    (x : SingularBraidMonoid n) :
    (promoteToGroup Φ h (toGroup x) : M) = Φ x :=
  DFunLike.congr_fun (coeHom_comp_promoteToGroup_comp_toGroup Φ h) x

/-- Uniqueness of `promoteToGroup Φ h`: any homomorphism `Ψ : SingularBraidGroup n →* Mˣ` whose
restriction along `toGroup` equals `Φ` coincides with `promoteToGroup Φ h`. -/
theorem promoteToGroup_unique {n : ℕ} {M : Type*} [Monoid M]
    (Φ : SingularBraidMonoid n →* M) (h : ∀ i : Fin (n - 1), IsUnit (Φ (tau i)))
    (Ψ : SingularBraidGroup n →* Mˣ) (hΨ : ((Units.coeHom M).comp Ψ).comp toGroup = Φ) :
    Ψ = promoteToGroup Φ h := by
  refine SingularBraidGroup.hom_ext (fun i ↦ Units.ext ?_) (fun i ↦ Units.ext ?_)
  · simpa using DFunLike.congr_fun hΨ (sigma i)
  · simpa using DFunLike.congr_fun hΨ (tau i)

/-- Determinant invariance across singular generators: for any matrix representation
`Φ : SingularBraidMonoid n →* Matrix I I R` over a commutative ring `R`, `(Φ (tau i)).det` is
independent of `i : Fin (n - 1)`. -/
theorem det_map_tau_eq {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (Φ : SingularBraidMonoid n →* Matrix I I R) (i j : Fin (n - 1)) :
    (Φ (tau i)).det = (Φ (tau j)).det := by
  obtain ⟨u, hu⟩ := exists_unit_conj_tau i j
  have hdet : (Φ u).det * (Φ ↑u⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, Units.mul_inv, map_one, Matrix.det_one]
  calc (Φ (tau i)).det
      = (Φ (tau i)).det * ((Φ u).det * (Φ ↑u⁻¹).det) := by rw [hdet, mul_one]
    _ = (Φ u).det * (Φ (tau i)).det * (Φ ↑u⁻¹).det := by ring
    _ = (Φ (tau j)).det := by rw [← Matrix.det_mul, ← Matrix.det_mul, ← map_mul, ← map_mul, hu]

/-- Invertibility of `(Φ (tau i)).det` in `R` is independent of `i : Fin (n - 1)`. -/
theorem isUnit_det_map_tau_iff {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (Φ : SingularBraidMonoid n →* Matrix I I R) (i j : Fin (n - 1)) :
    IsUnit ((Φ (tau i)).det) ↔ IsUnit ((Φ (tau j)).det) := by
  rw [det_map_tau_eq Φ i j]

/-- Promote a matrix representation `Φ : SingularBraidMonoid n →* Matrix I I R` whose singular
generator matrices have unit determinants to a group representation
`SingularBraidGroup n →* Matrix.GeneralLinearGroup I R`. -/
noncomputable def promoteMatrixToGL {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (Φ : SingularBraidMonoid n →* Matrix I I R)
    (h : ∀ i : Fin (n - 1), IsUnit ((Φ (tau i)).det)) :
    SingularBraidGroup n →* Matrix.GeneralLinearGroup I R :=
  promoteToGroup Φ fun i ↦ (Φ (tau i)).isUnit_iff_isUnit_det.mpr (h i)

/-- `promoteMatrixToGL` evaluates on `SingularBraidGroup.sigma i` to `Φ (sigma i)`. -/
@[simp, grind =]
theorem coe_promoteMatrixToGL_sigma {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (Φ : SingularBraidMonoid n →* Matrix I I R)
    (h : ∀ i : Fin (n - 1), IsUnit ((Φ (tau i)).det)) (i : Fin (n - 1)) :
    (promoteMatrixToGL Φ h (SingularBraidGroup.sigma i) : Matrix I I R) = Φ (sigma i) :=
  val_promoteToGroup_sigma Φ _ i

/-- `promoteMatrixToGL` evaluates on `SingularBraidGroup.tau i` to `Φ (tau i)`. -/
@[simp, grind =]
theorem coe_promoteMatrixToGL_tau {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (Φ : SingularBraidMonoid n →* Matrix I I R)
    (h : ∀ i : Fin (n - 1), IsUnit ((Φ (tau i)).det)) (i : Fin (n - 1)) :
    (promoteMatrixToGL Φ h (SingularBraidGroup.tau i) : Matrix I I R) = Φ (tau i) :=
  val_promoteToGroup_tau Φ _ i

/-- Pointwise factorization `(promoteMatrixToGL Φ h (toGroup x) : Matrix I I R) = Φ x`. -/
@[simp, grind =]
theorem coe_promoteMatrixToGL_toGroup {n : ℕ} {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (Φ : SingularBraidMonoid n →* Matrix I I R)
    (h : ∀ i : Fin (n - 1), IsUnit ((Φ (tau i)).det)) (x : SingularBraidMonoid n) :
    (promoteMatrixToGL Φ h (toGroup x) : Matrix I I R) = Φ x :=
  val_promoteToGroup_toGroup Φ _ x

end SingularBraidMonoid

/-! ### 3. Classical Artin and Burau Representation Bridges -/

/-- Unified three-branch action of `TauCeti.BraidGroup.artinRep` on a standard free-group
generator `FreeGroup.of k`, matching the classical Artin representation formula. -/
theorem artinRep_sigma_of_eq_ite {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    TauCeti.BraidGroup.artinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k) =
      if k = TauCeti.BraidGroup.strand i then
        FreeGroup.of (TauCeti.BraidGroup.strand i) *
          FreeGroup.of (TauCeti.BraidGroup.strandSucc i) *
          (FreeGroup.of (TauCeti.BraidGroup.strand i))⁻¹
      else if k = TauCeti.BraidGroup.strandSucc i then
        FreeGroup.of (TauCeti.BraidGroup.strand i)
      else
        FreeGroup.of k := by
  rw [TauCeti.BraidGroup.artinRep_sigma, TauCeti.BraidGroup.artinAut_of,
    TauCeti.BraidGroup.artinGen_def]

private lemma burauRow_eq_sub_single {R : Type*} [Ring R] {n : ℕ} (i : Fin (n - 1)) :
    TauCeti.KnotTheory.burauRow R i =
      (Pi.single (TauCeti.BraidGroup.strand i) 1 : Fin n → R) -
        (Pi.single (TauCeti.BraidGroup.strandSucc i) 1 : Fin n → R) := by
  ext m
  simp [TauCeti.KnotTheory.burauRow_apply, Pi.single_apply]

/-- Row action of an elementary Burau matrix on the lower crossed basis vector
`Pi.single (strand i) 1` gives `(1 - t) • w_i + t • w_{i+1}`. -/
@[grind =]
theorem vecMul_burauMatrix_single_strand {R : Type*} [Ring R] {n : ℕ} (t : R) (i : Fin (n - 1)) :
    (Pi.single (TauCeti.BraidGroup.strand i) 1 : Fin n → R) ᵥ*
        TauCeti.KnotTheory.burauMatrix t i =
      (1 - t) • (Pi.single (TauCeti.BraidGroup.strand i) 1 : Fin n → R) +
        t • (Pi.single (TauCeti.BraidGroup.strandSucc i) 1 : Fin n → R) := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol,
    burauRow_eq_sub_single]
  have hne : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strand i :=
    (TauCeti.BraidGroup.strand_ne_strandSucc i).symm
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, one_mul, sub_zero]
  ext m
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul, one_mul]
  abel

/-- Row action of an elementary Burau matrix on the upper crossed basis vector
`Pi.single (strandSucc i) 1` gives `w_i`. -/
@[grind =]
theorem vecMul_burauMatrix_single_strandSucc {R : Type*} [Ring R] {n : ℕ} (t : R)
    (i : Fin (n - 1)) :
    (Pi.single (TauCeti.BraidGroup.strandSucc i) 1 : Fin n → R) ᵥ*
        TauCeti.KnotTheory.burauMatrix t i =
      (Pi.single (TauCeti.BraidGroup.strand i) 1 : Fin n → R) := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol,
    burauRow_eq_sub_single]
  have hne : TauCeti.BraidGroup.strand i ≠ TauCeti.BraidGroup.strandSucc i :=
    TauCeti.BraidGroup.strand_ne_strandSucc i
  simp only [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_mul, zero_sub, neg_smul, one_smul,
    sub_neg_eq_add]
  abel

/-- Row action of an elementary Burau matrix fixes every basis vector `Pi.single k 1` away from
`strand i` and `strandSucc i`. -/
@[grind =]
theorem vecMul_burauMatrix_single_of_ne {R : Type*} [Ring R] {n : ℕ} (t : R) (i : Fin (n - 1))
    {k : Fin n} (hk₁ : k ≠ TauCeti.BraidGroup.strand i)
    (hk₂ : k ≠ TauCeti.BraidGroup.strandSucc i) :
    (Pi.single k 1 : Fin n → R) ᵥ* TauCeti.KnotTheory.burauMatrix t i =
      (Pi.single k 1 : Fin n → R) := by
  rw [TauCeti.KnotTheory.vecMul_burauMatrix, TauCeti.KnotTheory.dotProduct_burauCol]
  simp only [Pi.single_eq_of_ne hk₁.symm, Pi.single_eq_of_ne hk₂.symm, zero_mul, sub_self,
    zero_smul, sub_zero]

/-- Unified three-branch row-space action of `TauCeti.KnotTheory.burau` via `Matrix.vecMulLinear`
on the standard basis vectors `Pi.single k 1`, matching the paper's Burau representation rule. -/
theorem vecMulLinear_burau_sigma_single {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    (i : Fin (n - 1)) (k : Fin n) :
    Matrix.vecMulLinear
        (TauCeti.KnotTheory.burau n t (TauCeti.BraidGroup.sigma i) : Matrix (Fin n) (Fin n) R)
        (Pi.single k 1) =
      if k = TauCeti.BraidGroup.strand i then
        (1 - (t : R)) • Pi.single (TauCeti.BraidGroup.strand i) 1 +
          (t : R) • Pi.single (TauCeti.BraidGroup.strandSucc i) 1
      else if k = TauCeti.BraidGroup.strandSucc i then
        Pi.single (TauCeti.BraidGroup.strand i) 1
      else
        Pi.single k 1 := by
  rw [Matrix.vecMulLinear_apply, TauCeti.KnotTheory.burau_sigma, TauCeti.KnotTheory.coe_burauGL]
  by_cases hk₁ : k = TauCeti.BraidGroup.strand i
  · subst hk₁; simp only [↓reduceIte, vecMul_burauMatrix_single_strand]
  · by_cases hk₂ : k = TauCeti.BraidGroup.strandSucc i
    · subst hk₂; simp only [hk₁, ↓reduceIte, vecMul_burauMatrix_single_strandSucc]
    · simp only [hk₁, hk₂, ↓reduceIte, vecMul_burauMatrix_single_of_ne (t : R) i hk₁ hk₂]

/-! ### 4. Associative-Algebra and Group-Algebra Extensions, and the Birman Representation -/

/-- A monoid representation `Φ : SingularBraidMonoid n →* M` extends a braid-group representation
`φ : TauCeti.BraidGroup n →* Mˣ` when its restriction along `SingularBraidMonoid.ofBraid` agrees
with `(Units.coeHom M).comp φ`. -/
def IsBraidRepExtension {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (Φ : SingularBraidMonoid n →* M) : Prop :=
  Φ.comp SingularBraidMonoid.ofBraid = (Units.coeHom M).comp φ

/-- Definitional equation of `IsBraidRepExtension`. -/
lemma isBraidRepExtension_def {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (Φ : SingularBraidMonoid n →* M) :
    IsBraidRepExtension φ Φ = (Φ.comp SingularBraidMonoid.ofBraid = (Units.coeHom M).comp φ) := rfl

/-- Pointwise characterization of `IsBraidRepExtension` on all classical braids. -/
theorem isBraidRepExtension_iff {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (Φ : SingularBraidMonoid n →* M) :
    IsBraidRepExtension φ Φ ↔
      ∀ b : TauCeti.BraidGroup n, Φ (SingularBraidMonoid.ofBraid b) = (φ b : M) :=
  DFunLike.ext_iff

/-- Generator characterization of `IsBraidRepExtension`: `Φ` extends `φ` if and only if
`Φ (sigma i) = (φ (sigma i) : M)` for every `i : Fin (n - 1)`. -/
theorem isBraidRepExtension_iff_sigma {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (Φ : SingularBraidMonoid n →* M) :
    IsBraidRepExtension φ Φ ↔
      ∀ i : Fin (n - 1),
        Φ (SingularBraidMonoid.sigma i) = (φ (TauCeti.BraidGroup.sigma i) : M) := by
  rw [isBraidRepExtension_iff]
  refine ⟨fun h i ↦ by simpa using h (TauCeti.BraidGroup.sigma i), fun h b ↦ ?_⟩
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => simpa using h i
  | one => simp
  | mul x y ihx ihy => simp [ihx, ihy]
  | inv x ihx =>
    calc Φ (SingularBraidMonoid.ofBraid x⁻¹)
        = Φ (SingularBraidMonoid.ofBraid x⁻¹) * ((φ x : M) * (((φ x)⁻¹ : Mˣ) : M)) := by
          rw [Units.mul_inv, mul_one]
      _ = (Φ (SingularBraidMonoid.ofBraid x⁻¹) * Φ (SingularBraidMonoid.ofBraid x)) *
            (((φ x)⁻¹ : Mˣ) : M) := by rw [← ihx, mul_assoc]
      _ = (φ x⁻¹ : M) := by
          rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul, map_inv]

/-- An extension `Φ` of `φ` evaluates on `sigma i` to `(φ (sigma i) : M)`. -/
theorem IsBraidRepExtension.map_sigma {n : ℕ} {M : Type*} [Monoid M]
    {φ : TauCeti.BraidGroup n →* Mˣ} {Φ : SingularBraidMonoid n →* M}
    (h : IsBraidRepExtension φ Φ) (i : Fin (n - 1)) :
    Φ (SingularBraidMonoid.sigma i) = (φ (TauCeti.BraidGroup.sigma i) : M) :=
  (isBraidRepExtension_iff_sigma φ Φ).mp h i

/-- An extension `Φ` of `φ` evaluates on `sigmaInv i` to `((φ (sigma i))⁻¹ : M)`. -/
theorem IsBraidRepExtension.map_sigmaInv {n : ℕ} {M : Type*} [Monoid M]
    {φ : TauCeti.BraidGroup n →* Mˣ} {Φ : SingularBraidMonoid n →* M}
    (h : IsBraidRepExtension φ Φ) (i : Fin (n - 1)) :
    Φ (SingularBraidMonoid.sigmaInv i) = (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Mˣ) : M) := by
  simpa using (isBraidRepExtension_iff φ Φ).mp h (TauCeti.BraidGroup.sigma i)⁻¹

/-- An extension `Φ` of `φ` evaluates on `ofBraid b` to `(φ b : M)`. -/
theorem IsBraidRepExtension.map_ofBraid {n : ℕ} {M : Type*} [Monoid M]
    {φ : TauCeti.BraidGroup n →* Mˣ} {Φ : SingularBraidMonoid n →* M}
    (h : IsBraidRepExtension φ Φ) (b : TauCeti.BraidGroup n) :
    Φ (SingularBraidMonoid.ofBraid b) = (φ b : M) :=
  (isBraidRepExtension_iff φ Φ).mp h b

/-- Every homomorphism constructed by `SingularBraidMonoid.liftOfBraid φ t ...` extends `φ`. -/
theorem isBraidRepExtension_liftOfBraid {n : ℕ} {M : Type*} [Monoid M]
    (φ : TauCeti.BraidGroup n →* Mˣ) (t : Fin (n - 1) → M)
    (hTauComm) (hTauSigmaComm) (hTauSigmaSelf) (hSigmaSigmaTau) :
    IsBraidRepExtension φ
      (SingularBraidMonoid.liftOfBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf
        hSigmaSigmaTau) :=
  SingularBraidMonoid.liftOfBraid_comp_ofBraid φ t hTauComm hTauSigmaComm hTauSigmaSelf
    hSigmaSigmaTau

private lemma sigma_mul_sigma_mul_inv_eq {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    TauCeti.BraidGroup.sigma i * TauCeti.BraidGroup.sigma j * (TauCeti.BraidGroup.sigma i)⁻¹ =
      (TauCeti.BraidGroup.sigma j)⁻¹ * TauCeti.BraidGroup.sigma i *
        TauCeti.BraidGroup.sigma j := by
  have hbr := TauCeti.BraidGroup.sigma_braid h
  calc TauCeti.BraidGroup.sigma i * TauCeti.BraidGroup.sigma j * (TauCeti.BraidGroup.sigma i)⁻¹
      = (TauCeti.BraidGroup.sigma j)⁻¹ *
          (TauCeti.BraidGroup.sigma j * TauCeti.BraidGroup.sigma i *
            TauCeti.BraidGroup.sigma j) * (TauCeti.BraidGroup.sigma i)⁻¹ := by group
    _ = (TauCeti.BraidGroup.sigma j)⁻¹ *
          (TauCeti.BraidGroup.sigma i * TauCeti.BraidGroup.sigma j *
            TauCeti.BraidGroup.sigma i) * (TauCeti.BraidGroup.sigma i)⁻¹ := by rw [← hbr]
    _ = (TauCeti.BraidGroup.sigma j)⁻¹ * TauCeti.BraidGroup.sigma i *
          TauCeti.BraidGroup.sigma j := by group

private lemma threeTerm_commute_unit {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    {u v : Aˣ} (h : Commute u v) (a b c : k) :
    Commute (a • (u : A) + b • ((u⁻¹ : Aˣ) : A) + c • (1 : A)) (v : A) :=
  (((Commute.smul_left (Units.ext_iff.mp h) a).add_left
    (Commute.smul_left (Units.ext_iff.mp h.inv_left) b)).add_left
      ((Commute.one_left _).smul_left c))

/-- General three-term associative-algebra extension of a braid representation
`φ : TauCeti.BraidGroup n →* Aˣ` into a `k`-algebra `A`, mapping `sigma i ↦ φ (sigma i)` and
`tau i ↦ a • φ (sigma i) + b • (φ (sigma i))⁻¹ + c • 1`. -/
def algebraThreeTermExt {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) :
    SingularBraidMonoid n →* A :=
  SingularBraidMonoid.liftOfBraid φ
    (fun i ↦ a • (φ (TauCeti.BraidGroup.sigma i) : A) +
      b • (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Aˣ) : A) + c • (1 : A))
    (fun {i j} h ↦ by
      have hc : Commute (φ (TauCeti.BraidGroup.sigma i)) (φ (TauCeti.BraidGroup.sigma j)) := by
        change φ (TauCeti.BraidGroup.sigma i) * φ (TauCeti.BraidGroup.sigma j) = _
        rw [← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm h]
      exact ((((threeTerm_commute_unit hc a b c).smul_right a).add_right
        ((threeTerm_commute_unit hc.inv_right a b c).smul_right b)).add_right
          ((Commute.one_right _).smul_right c)).eq)
    (fun {i j} h ↦ by
      have hc : Commute (φ (TauCeti.BraidGroup.sigma i)) (φ (TauCeti.BraidGroup.sigma j)) := by
        change φ (TauCeti.BraidGroup.sigma i) * φ (TauCeti.BraidGroup.sigma j) = _
        rw [← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm h]
      exact (threeTerm_commute_unit hc a b c).eq)
    (fun i ↦ by
      exact (threeTerm_commute_unit (Commute.refl (φ (TauCeti.BraidGroup.sigma i))) a b c).eq)
    (fun {i j} h ↦ by
      have hbr : (φ (TauCeti.BraidGroup.sigma i) : A) * (φ (TauCeti.BraidGroup.sigma j) : A) *
            (φ (TauCeti.BraidGroup.sigma i) : A) =
          (φ (TauCeti.BraidGroup.sigma j) : A) * (φ (TauCeti.BraidGroup.sigma i) : A) *
            (φ (TauCeti.BraidGroup.sigma j) : A) := by
        simp only [← Units.val_mul, ← map_mul, TauCeti.BraidGroup.sigma_braid h]
      have hinv : (φ (TauCeti.BraidGroup.sigma i) : A) * (φ (TauCeti.BraidGroup.sigma j) : A) *
            (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Aˣ) : A) =
          (((φ (TauCeti.BraidGroup.sigma j))⁻¹ : Aˣ) : A) *
            (φ (TauCeti.BraidGroup.sigma i) : A) * (φ (TauCeti.BraidGroup.sigma j) : A) := by
        simp only [← map_inv, ← Units.val_mul, ← map_mul, sigma_mul_sigma_mul_inv_eq h]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hbr, hinv])

/-- `algebraThreeTermExt` evaluates on `sigma i` to `(φ (sigma i) : A)`. -/
@[simp, grind =]
theorem algebraThreeTermExt_sigma {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) (i : Fin (n - 1)) :
    algebraThreeTermExt φ a b c (SingularBraidMonoid.sigma i) =
      (φ (TauCeti.BraidGroup.sigma i) : A) := rfl

/-- `algebraThreeTermExt` evaluates on `sigmaInv i` to `((φ (sigma i))⁻¹ : A)`. -/
@[simp, grind =]
theorem algebraThreeTermExt_sigmaInv {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) (i : Fin (n - 1)) :
    algebraThreeTermExt φ a b c (SingularBraidMonoid.sigmaInv i) =
      (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Aˣ) : A) := rfl

/-- `algebraThreeTermExt` evaluates on `tau i` to
`a • φ (sigma i) + b • (φ (sigma i))⁻¹ + c • 1`. -/
@[simp, grind =]
theorem algebraThreeTermExt_tau {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) (i : Fin (n - 1)) :
    algebraThreeTermExt φ a b c (SingularBraidMonoid.tau i) =
      a • (φ (TauCeti.BraidGroup.sigma i) : A) +
        b • (((φ (TauCeti.BraidGroup.sigma i))⁻¹ : Aˣ) : A) + c • (1 : A) := rfl

/-- Composing `algebraThreeTermExt φ a b c` with `ofBraid` recovers `(Units.coeHom A).comp φ`. -/
@[simp, grind =]
theorem algebraThreeTermExt_comp_ofBraid {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) :
    (algebraThreeTermExt φ a b c).comp SingularBraidMonoid.ofBraid =
      (Units.coeHom A).comp φ :=
  SingularBraidMonoid.liftOfBraid_comp_ofBraid _ _ _ _ _ _

/-- Pointwise evaluation of `algebraThreeTermExt` on `ofBraid g`. -/
@[simp, grind =]
theorem algebraThreeTermExt_ofBraid {n : ℕ} {k A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) (g : TauCeti.BraidGroup n) :
    algebraThreeTermExt φ a b c (SingularBraidMonoid.ofBraid g) = (φ g : A) :=
  SingularBraidMonoid.liftOfBraid_ofBraid _ _ _ _ _ _ g

/-- `algebraThreeTermExt φ a b c` is an extension of `φ`. -/
theorem isBraidRepExtension_algebraThreeTermExt {n : ℕ} {k A : Type*} [CommSemiring k]
    [Semiring A] [Algebra k A] (φ : TauCeti.BraidGroup n →* Aˣ) (a b c : k) :
    IsBraidRepExtension φ (algebraThreeTermExt φ a b c) :=
  algebraThreeTermExt_comp_ofBraid φ a b c

/-- Group-algebra representation extension `Φ_{a,b,c} : SM_n →* k[G]` associated to a braid-group
representation `φ : TauCeti.BraidGroup n →* G` and scalars `a, b, c : k`, sending
`sigma i ↦ single (φ (sigma i)) 1` and
`tau i ↦ a • single (φ (sigma i)) 1 + b • single (φ (sigma i))⁻¹ 1 + c • 1`. -/
noncomputable def groupAlgebraExt {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) :
    SingularBraidMonoid n →* MonoidAlgebra k G :=
  algebraThreeTermExt (((MonoidAlgebra.of k G).comp φ).toHomUnits) a b c

private lemma val_inv_toHomUnits_of {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (x : TauCeti.BraidGroup n) :
    (((((MonoidAlgebra.of k G).comp φ).toHomUnits x)⁻¹ : (MonoidAlgebra k G)ˣ) :
        MonoidAlgebra k G) =
      MonoidAlgebra.single (φ x)⁻¹ 1 := by
  have hx : (((MonoidAlgebra.of k G).comp φ).toHomUnits x)⁻¹ =
      ((MonoidAlgebra.of k G).comp φ).toHomUnits x⁻¹ := (map_inv _ x).symm
  rw [hx, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, map_inv, MonoidAlgebra.of_apply]

/-- `groupAlgebraExt` evaluates on `sigma i` to `MonoidAlgebra.single (φ (sigma i)) 1`. -/
@[simp, grind =]
theorem groupAlgebraExt_sigma {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) (i : Fin (n - 1)) :
    groupAlgebraExt φ a b c (SingularBraidMonoid.sigma i) =
      MonoidAlgebra.single (φ (TauCeti.BraidGroup.sigma i)) 1 := by
  simp [groupAlgebraExt]

/-- `groupAlgebraExt` evaluates on `sigmaInv i` to `MonoidAlgebra.single (φ (sigma i))⁻¹ 1`. -/
@[simp, grind =]
theorem groupAlgebraExt_sigmaInv {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) (i : Fin (n - 1)) :
    groupAlgebraExt φ a b c (SingularBraidMonoid.sigmaInv i) =
      MonoidAlgebra.single (φ (TauCeti.BraidGroup.sigma i))⁻¹ 1 := by
  rw [groupAlgebraExt, algebraThreeTermExt_sigmaInv, val_inv_toHomUnits_of]

/-- `groupAlgebraExt` evaluates on `tau i` to
`a • single (φ (sigma i)) 1 + b • single (φ (sigma i))⁻¹ 1 + c • 1`. -/
@[simp, grind =]
theorem groupAlgebraExt_tau {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) (i : Fin (n - 1)) :
    groupAlgebraExt φ a b c (SingularBraidMonoid.tau i) =
      a • MonoidAlgebra.single (φ (TauCeti.BraidGroup.sigma i)) 1 +
        b • MonoidAlgebra.single (φ (TauCeti.BraidGroup.sigma i))⁻¹ 1 + c • 1 := by
  rw [groupAlgebraExt, algebraThreeTermExt_tau, val_inv_toHomUnits_of]
  simp only [MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, MonoidAlgebra.of_apply]

/-- Composing `groupAlgebraExt φ a b c` with `ofBraid` equals `(MonoidAlgebra.of k G).comp φ`. -/
@[simp, grind =]
theorem groupAlgebraExt_comp_ofBraid {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) :
    (groupAlgebraExt φ a b c).comp SingularBraidMonoid.ofBraid =
      (MonoidAlgebra.of k G).comp φ := by
  ext g; simp [groupAlgebraExt]

/-- Pointwise evaluation of `groupAlgebraExt` on an embedded braid `ofBraid g`. -/
@[simp, grind =]
theorem groupAlgebraExt_ofBraid {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) (g : TauCeti.BraidGroup n) :
    groupAlgebraExt φ a b c (SingularBraidMonoid.ofBraid g) = MonoidAlgebra.single (φ g) 1 := by
  simp [groupAlgebraExt]

/-- `groupAlgebraExt φ a b c` is an extension of `((MonoidAlgebra.of k G).comp φ).toHomUnits`. -/
theorem isBraidRepExtension_groupAlgebraExt {n : ℕ} {G k : Type*} [Group G] [CommSemiring k]
    (φ : TauCeti.BraidGroup n →* G) (a b c : k) :
    IsBraidRepExtension (((MonoidAlgebra.of k G).comp φ).toHomUnits)
      (groupAlgebraExt φ a b c) :=
  isBraidRepExtension_algebraThreeTermExt _ a b c

/-- Birman's representation `SM_n →* k[B_n]` sending `sigma i ↦ single (sigma i) 1` and
`tau i ↦ single (sigma i) 1 - single (sigma i)⁻¹ 1`, obtained as
`groupAlgebraExt (.id _) 1 (-1) 0`. -/
noncomputable def birmanRep (k : Type*) [CommRing k] (n : ℕ) :
    SingularBraidMonoid n →* MonoidAlgebra k (TauCeti.BraidGroup n) :=
  groupAlgebraExt (.id _) 1 (-1) 0

/-- Definitional specialization formula for `birmanRep`. -/
lemma birmanRep_def (k : Type*) [CommRing k] (n : ℕ) :
    birmanRep k n = groupAlgebraExt (.id _) 1 (-1) 0 := rfl

/-- `birmanRep` maps `sigma i` to `MonoidAlgebra.single (sigma i) 1`. -/
@[simp, grind =]
theorem birmanRep_sigma (k : Type*) [CommRing k] {n : ℕ} (i : Fin (n - 1)) :
    birmanRep k n (SingularBraidMonoid.sigma i) =
      MonoidAlgebra.single (TauCeti.BraidGroup.sigma i) 1 := by simp [birmanRep]

/-- `birmanRep` maps `sigmaInv i` to `MonoidAlgebra.single (sigma i)⁻¹ 1`. -/
@[simp, grind =]
theorem birmanRep_sigmaInv (k : Type*) [CommRing k] {n : ℕ} (i : Fin (n - 1)) :
    birmanRep k n (SingularBraidMonoid.sigmaInv i) =
      MonoidAlgebra.single (TauCeti.BraidGroup.sigma i)⁻¹ 1 := by simp [birmanRep]

/-- `birmanRep` maps `tau i` to `single (sigma i) 1 - single (sigma i)⁻¹ 1`. -/
@[simp, grind =]
theorem birmanRep_tau (k : Type*) [CommRing k] {n : ℕ} (i : Fin (n - 1)) :
    birmanRep k n (SingularBraidMonoid.tau i) =
      MonoidAlgebra.single (TauCeti.BraidGroup.sigma i) 1 -
        MonoidAlgebra.single (TauCeti.BraidGroup.sigma i)⁻¹ 1 := by
  rw [birmanRep_def, groupAlgebraExt_tau]
  simp [sub_eq_add_neg]

/-- Composing `birmanRep k n` with `ofBraid` recovers
`MonoidAlgebra.of k (TauCeti.BraidGroup n)`. -/
@[simp, grind =]
theorem birmanRep_comp_ofBraid (k : Type*) [CommRing k] (n : ℕ) :
    (birmanRep k n).comp SingularBraidMonoid.ofBraid =
      MonoidAlgebra.of k (TauCeti.BraidGroup n) := by
  ext b; simp [birmanRep]

/-- Pointwise evaluation of `birmanRep k n` on `ofBraid b`. -/
@[simp, grind =]
theorem birmanRep_ofBraid (k : Type*) [CommRing k] {n : ℕ} (b : TauCeti.BraidGroup n) :
    birmanRep k n (SingularBraidMonoid.ofBraid b) = MonoidAlgebra.single b 1 := by
  simp [birmanRep]

/-- Over any nontrivial commutative ring `k`, every singular generator `tau i` maps to a nonzero
element `σ_i - σ_i⁻¹ ≠ 0` under `birmanRep k n`. -/
theorem birmanRep_tau_ne_zero (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    (i : Fin (n - 1)) :
    birmanRep k n (SingularBraidMonoid.tau i) ≠ 0 := by
  intro h
  rw [birmanRep_tau, sub_eq_zero] at h
  have heq := MonoidAlgebra.single_left_injective (one_ne_zero (α := k)) h
  have hsq : TauCeti.BraidGroup.sigma i ^ 2 = 1 := by
    rw [sq]
    nth_rw 2 [heq]
    exact mul_inv_cancel _
  exact absurd ((TauCeti.BraidGroup.sigma_pow_eq_one_iff i 2).mp hsq) (by decide)

end Papers.arxiv_2403_00516
