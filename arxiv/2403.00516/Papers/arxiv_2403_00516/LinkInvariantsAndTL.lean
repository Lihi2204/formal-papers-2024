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

public import PaperLib.KnotTheory.Braid.HalfTwist
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2403_00516.KrammerRep
public import Papers.arxiv_2403_00516.SingularBraid
public import TauCeti.Algebra.TemperleyLieb.Basic
public import TauCeti.KnotTheory.Markov.Closure

import PaperLib.KnotTheory.JonesPolynomial.TorusLinks
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# LKB Link Invariants, Explicit Characteristic Polynomials, and the Temperley–Lieb Representation

This module formalizes Section 6 of Valeriy G. Bardakov, Nafaa Chbili, and
Tatyana A. Kozlovskaya, *Extensions of braid group representations to the monoid of singular
braids* (`arXiv:2403.00516v1`), under standard Lean axioms:

1. **LKB characteristic polynomials and Markov link invariants**:
   for unit parameters `q, t : Rˣ` over any commutative ring `R` and any braid
   `β : TauCeti.MarkovBraid`, we define `lkbCharPoly q t β = det(φ_LKB(β) - λ · I)`, prove its
   signed comparison `lkbCharPoly_eq_sign_charpoly` with `Matrix.charpoly`, establish Markov
   Move I invariance `lkbCharPoly_conj` and `lkbCharPoly_conj'`, construct the Markov-induced
   equivalence relation `LkbMarkovPolyEquiv` on `LkbCharPolySet q t`, and prove that both the
   polynomial equivalence class `lkbCharPolyClass q t` and the Markov-orbit
   polynomial set `lkbMarkovPolySet q t` descend to `TauCeti.MarkovQuotient`.
2. **All seven explicit characteristic polynomials and closure properties**:
   for the five unknot braids (`σ_1 σ_2`, `σ_1⁻¹ σ_2`, `σ_1 σ_2⁻¹`, `σ_1⁻¹ σ_2⁻¹` in `B_3` and
   `σ_1 σ_2 σ_3` in `B_4`), the 3-strand Hopf braid `σ_1^2 σ_2`, and the 3-strand trefoil braid
   `σ_1^3 σ_2`, we prove their Markov equivalences and closure component counts, show that the
   unknot polynomial set contains polynomials of distinct degrees (`3 ≠ 6`), and prove all seven
   exact characteristic polynomial identities in `Polynomial R` together with their evaluated
   polynomial identities.
3. **Temperley–Lieb representation of `SingularBraidMonoid n`**:
   for loop parameter `tlLoopParam t = -t^2 - t^{-2}` and arbitrary scalars `a, b : R`, we
   construct `tlSingularRep t a b : SingularBraidMonoid n →* TauCeti.TemperleyLieb R _ n`, prove
   that it extends `tlBraidRep t` via `IsBraidRepExtension`, and establish parameter separation
   over any nontrivial commutative ring on `n = 2` strands.

## Main declarations

- `Papers.arxiv_2403_00516.lkbCharPoly`,
  `Papers.arxiv_2403_00516.lkbCharPoly_eq_sign_charpoly`,
  `Papers.arxiv_2403_00516.lkbCharPoly_conj`,
  `Papers.arxiv_2403_00516.lkbCharPoly_conj'`,
  `Papers.arxiv_2403_00516.LkbCharPolySet`,
  `Papers.arxiv_2403_00516.lkbCharPolyMem`,
  `Papers.arxiv_2403_00516.LkbMarkovPolyStep`,
  `Papers.arxiv_2403_00516.LkbMarkovPolyEquiv`,
  `Papers.arxiv_2403_00516.lkbMarkovPolySetoid`,
  `Papers.arxiv_2403_00516.lkbCharPolyClass`,
  `Papers.arxiv_2403_00516.lkbQuotientCharPolyClass`,
  `Papers.arxiv_2403_00516.lkbMarkovPolySet`,
  `Papers.arxiv_2403_00516.lkbQuotientPolySet`.
- `Papers.arxiv_2403_00516.unknotThreePosPos`,
  `Papers.arxiv_2403_00516.unknotThreeNegPos`,
  `Papers.arxiv_2403_00516.unknotThreePosNeg`,
  `Papers.arxiv_2403_00516.unknotThreeNegNeg`,
  `Papers.arxiv_2403_00516.unknotFourPos`,
  `Papers.arxiv_2403_00516.hopfThreeBraid`,
  `Papers.arxiv_2403_00516.trefoilThreeBraid`,
  `Papers.arxiv_2403_00516.lkbCharPoly_unknotThreePosPos`,
  `Papers.arxiv_2403_00516.lkbCharPoly_unknotThreeNegPos`,
  `Papers.arxiv_2403_00516.lkbCharPoly_unknotThreePosNeg`,
  `Papers.arxiv_2403_00516.lkbCharPoly_unknotThreeNegNeg`,
  `Papers.arxiv_2403_00516.lkbCharPoly_unknotFourPos`,
  `Papers.arxiv_2403_00516.lkbCharPoly_hopfThreeBraid`,
  `Papers.arxiv_2403_00516.lkbCharPoly_trefoilThreeBraid`.
- `Papers.arxiv_2403_00516.tlLoopParam`,
  `Papers.arxiv_2403_00516.tlBraidRep`,
  `Papers.arxiv_2403_00516.tlSingularRep`,
  `Papers.arxiv_2403_00516.isBraidRepExtension_tlSingularRep`,
  `Papers.arxiv_2403_00516.tlSingularRep_two_injective`.

## Source correspondence

- `LBKR17.tex` (`arXiv:2403.00516v1`):
  - Section 6, Subsection 6.1, Proposition 6.1, Corollary 6.3
    (lines 996–1035): `lkbCharPoly`, `lkbCharPoly_eq_sign_charpoly`, `lkbCharPoly_conj`,
    `lkbCharPoly_conj'`, `LkbCharPolySet`, `LkbMarkovPolyStep`, `LkbMarkovPolyEquiv`,
    `lkbCharPolyClass`, `lkbCharPolyClass_eq_of_markovEquiv`, `lkbQuotientCharPolyClass`,
    `lkbMarkovPolySet`, `lkbMarkovPolySet_eq_of_markovEquiv`, `lkbQuotientPolySet`.
  - Section 6, Subsection 6.1, Example 6.4 (lines 1038–1082): `unknotThreePosPos`,
    `unknotThreeNegPos`, `unknotThreePosNeg`, `unknotThreeNegNeg`, `unknotFourPos`,
    `hopfThreeBraid`, `trefoilThreeBraid`, `lkbCharPoly_unknotThreePosPos`,
    `lkbCharPoly_unknotThreeNegPos`, `lkbCharPoly_unknotThreePosNeg`,
    `lkbCharPoly_unknotThreeNegNeg`, `lkbCharPoly_unknotFourPos`, `lkbCharPoly_hopfThreeBraid`,
    `lkbCharPoly_trefoilThreeBraid`, `natDegree_lkbCharPoly_unknotThreePosPos_ne_unknotFourPos`.
  - Section 6, Subsection 6.3 (lines 1093–1109): `tlLoopParam`, `tlBraidRep`, `tlSingularRep`,
    `tlSingularRep_sigma`, `tlSingularRep_sigmaInv`, `tlSingularRep_tau`,
    `isBraidRepExtension_tlSingularRep`, `tlSingularRep_two_injective`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial TauCeti.BraidGroup

namespace Papers.arxiv_2403_00516

/-! ### 1. LKB Characteristic Polynomials and Closed-Braid Markov Invariants -/

section LkbLinkInvariants

variable {R : Type*} [CommRing R]

/-- The Lawrence–Krammer–Bigelow characteristic polynomial
`f_β(q, t, X) = det(φ_LKB(β) - X • 1)` of a Markov braid `β` on `β.predStrands + 1` strands. -/
noncomputable def lkbCharPoly (q t : Rˣ) (β : TauCeti.MarkovBraid) : Polynomial R :=
  ((lkbRep q t β.braid :
      Matrix (StrandPair (β.predStrands + 1)) (StrandPair (β.predStrands + 1)) R).map
        (Polynomial.C : R →+* Polynomial R) -
    (Polynomial.X : Polynomial R) • 1).det

/-- Definitional formula for `lkbCharPoly`. -/
theorem lkbCharPoly_def (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbCharPoly q t β =
      ((lkbRep q t β.braid :
          Matrix (StrandPair (β.predStrands + 1)) (StrandPair (β.predStrands + 1)) R).map
            (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1).det := rfl

/-- Evaluating `lkbCharPoly q t β` at `w : R` computes `det(φ_LKB(β) - w • 1)`. -/
theorem eval_lkbCharPoly (q t : Rˣ) (β : TauCeti.MarkovBraid) (w : R) :
    (lkbCharPoly q t β).eval w =
      ((lkbRep q t β.braid :
          Matrix (StrandPair (β.predStrands + 1)) (StrandPair (β.predStrands + 1)) R) -
        w • 1).det := by
  rw [lkbCharPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext p r; by_cases h : p = r <;> simp [h]

/-- Exact signed relation between `lkbCharPoly q t β` and `Matrix.charpoly`:
`det(A - X • 1) = (-1)^(choose (n + 1) 2) * A.charpoly`. -/
theorem lkbCharPoly_eq_sign_charpoly (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbCharPoly q t β =
      (-1) ^ (Nat.choose (β.predStrands + 1) 2) *
        (lkbRep q t β.braid :
          Matrix (StrandPair (β.predStrands + 1)) (StrandPair (β.predStrands + 1)) R).charpoly := by
  let A : Matrix (StrandPair (β.predStrands + 1)) (StrandPair (β.predStrands + 1)) R :=
    (lkbRep q t β.braid).val
  have hmat :
      A.map (Polynomial.C : R →+* Polynomial R) - (Polynomial.X : Polynomial R) • 1 =
        -Matrix.charmatrix A := by
    ext p r; by_cases h : p = r <;> simp [h, Matrix.charmatrix]
  change (A.map (Polynomial.C : R →+* Polynomial R) - (Polynomial.X : Polynomial R) • 1).det =
    (-1) ^ (Nat.choose (β.predStrands + 1) 2) * A.charpoly
  rw [hmat, Matrix.det_neg, card_strandPair]; rfl

/-- Markov Move I (right-conjugation) invariance of `lkbCharPoly`:
`f_{α⁻¹ β α} = f_β` for all `α, β ∈ B_{n + 1}`. -/
@[simp, grind =]
theorem lkbCharPoly_conj (q t : Rˣ) {n : ℕ} (α β : TauCeti.BraidGroup (n + 1)) :
    lkbCharPoly q t ⟨n, α⁻¹ * β * α⟩ = lkbCharPoly q t ⟨n, β⟩ := by
  rw [lkbCharPoly_eq_sign_charpoly, lkbCharPoly_eq_sign_charpoly]; congr 1
  let u : GL (StrandPair (n + 1)) R := lkbRep q t α
  let B : Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R := (lkbRep q t β).val
  have hval :
      ((lkbRep q t (α⁻¹ * β * α) : GL (StrandPair (n + 1)) R) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) =
        (u⁻¹).val * B * u.val := by
    rw [map_mul, map_mul, map_inv]; rfl
  have hmul_inv : u.val * (u⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hval, mul_assoc, Matrix.charpoly_mul_comm, ← mul_assoc u.val, hmul_inv, one_mul]

/-- Markov Move I (left-conjugation) invariance of `lkbCharPoly`:
`f_{α β α⁻¹} = f_β` for all `α, β ∈ B_{n + 1}`. -/
@[simp, grind =]
theorem lkbCharPoly_conj' (q t : Rˣ) {n : ℕ} (α β : TauCeti.BraidGroup (n + 1)) :
    lkbCharPoly q t ⟨n, α * β * α⁻¹⟩ = lkbCharPoly q t ⟨n, β⟩ := by
  simpa using lkbCharPoly_conj q t α⁻¹ β

/-- The set `F = { f_β | β ∈ B_∞ }` of all LKB characteristic polynomials across all strand
counts. -/
noncomputable def LkbCharPolySet (q t : Rˣ) : Set (Polynomial R) := Set.range (lkbCharPoly q t)

/-- Definitional formula for `LkbCharPolySet`. -/
theorem lkbCharPolySet_def (q t : Rˣ) : LkbCharPolySet q t = Set.range (lkbCharPoly q t) := rfl

/-- Membership characterization for `LkbCharPolySet q t`. -/
@[simp, grind =]
theorem mem_lkbCharPolySet_iff (q t : Rˣ) {f : Polynomial R} :
    f ∈ LkbCharPolySet q t ↔ ∃ β : TauCeti.MarkovBraid, lkbCharPoly q t β = f := Iff.rfl

/-- The LKB characteristic polynomial of `β` bundled as an element of `LkbCharPolySet q t`. -/
noncomputable def lkbCharPolyMem (q t : Rˣ) (β : TauCeti.MarkovBraid) : LkbCharPolySet q t :=
  ⟨lkbCharPoly q t β, ⟨β, rfl⟩⟩

/-- Underlying polynomial of `lkbCharPolyMem q t β` is `lkbCharPoly q t β`. -/
@[simp, grind =]
theorem coe_lkbCharPolyMem (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    (lkbCharPolyMem q t β : Polynomial R) = lkbCharPoly q t β := rfl

/-- Direct Markov-induced step relation on `LkbCharPolySet q t`: `f` and `g` are directly related
when they arise as `f_β` and `f_γ` for Markov-equivalent braids `β` and `γ`. -/
def LkbMarkovPolyStep (q t : Rˣ) (f g : LkbCharPolySet q t) : Prop :=
  ∃ β γ : TauCeti.MarkovBraid,
    lkbCharPoly q t β = f.1 ∧ lkbCharPoly q t γ = g.1 ∧ TauCeti.MarkovEquiv β γ

/-- Definitional characterization of `LkbMarkovPolyStep`. -/
theorem lkbMarkovPolyStep_iff (q t : Rˣ) {f g : LkbCharPolySet q t} :
    LkbMarkovPolyStep q t f g ↔
      ∃ β γ : TauCeti.MarkovBraid,
        lkbCharPoly q t β = f.1 ∧ lkbCharPoly q t γ = g.1 ∧ TauCeti.MarkovEquiv β γ := Iff.rfl

/-- The equivalence relation `∼_M` on `LkbCharPolySet q t` generated by `LkbMarkovPolyStep q t`. -/
def LkbMarkovPolyEquiv (q t : Rˣ) : LkbCharPolySet q t → LkbCharPolySet q t → Prop :=
  Relation.EqvGen (LkbMarkovPolyStep q t)

/-- Definitional equation for `LkbMarkovPolyEquiv`. -/
theorem lkbMarkovPolyEquiv_def (q t : Rˣ) :
    LkbMarkovPolyEquiv q t = Relation.EqvGen (LkbMarkovPolyStep q t) := rfl

/-- Reflexivity of `LkbMarkovPolyEquiv q t`. -/
theorem LkbMarkovPolyEquiv.refl (q t : Rˣ) (f : LkbCharPolySet q t) :
    LkbMarkovPolyEquiv q t f f := Relation.EqvGen.refl f

/-- Symmetry of `LkbMarkovPolyEquiv q t`. -/
theorem LkbMarkovPolyEquiv.symm {q t : Rˣ} {f g : LkbCharPolySet q t}
    (h : LkbMarkovPolyEquiv q t f g) : LkbMarkovPolyEquiv q t g f := Relation.EqvGen.symm _ _ h

/-- Transitivity of `LkbMarkovPolyEquiv q t`. -/
theorem LkbMarkovPolyEquiv.trans {q t : Rˣ} {f g k : LkbCharPolySet q t}
    (h₁ : LkbMarkovPolyEquiv q t f g) (h₂ : LkbMarkovPolyEquiv q t g k) :
    LkbMarkovPolyEquiv q t f k := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- `LkbMarkovPolyEquiv q t` is an equivalence relation on `LkbCharPolySet q t`. -/
theorem lkbMarkovPolyEquiv_equivalence (q t : Rˣ) : Equivalence (LkbMarkovPolyEquiv q t) :=
  Relation.EqvGen.is_equivalence (LkbMarkovPolyStep q t)

/-- Setoid packaging `LkbMarkovPolyEquiv q t` on `LkbCharPolySet q t`. -/
noncomputable def lkbMarkovPolySetoid (q t : Rˣ) : Setoid (LkbCharPolySet q t) :=
  ⟨LkbMarkovPolyEquiv q t, by exact lkbMarkovPolyEquiv_equivalence q t⟩

/-- The equivalence class `[f_β]` of `lkbCharPolyMem q t β` modulo `lkbMarkovPolySetoid q t`. -/
noncomputable def lkbCharPolyClass (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    Quotient (lkbMarkovPolySetoid q t) :=
  Quotient.mk (lkbMarkovPolySetoid q t) (lkbCharPolyMem q t β)

/-- Definitional formula for `lkbCharPolyClass`. -/
theorem lkbCharPolyClass_def (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbCharPolyClass q t β = Quotient.mk (lkbMarkovPolySetoid q t) (lkbCharPolyMem q t β) := rfl

/-- Equality of LKB characteristic polynomial classes iff `LkbMarkovPolyEquiv`. -/
@[simp, grind =]
theorem lkbCharPolyClass_eq_iff (q t : Rˣ) {β γ : TauCeti.MarkovBraid} :
    lkbCharPolyClass q t β = lkbCharPolyClass q t γ ↔
      LkbMarkovPolyEquiv q t (lkbCharPolyMem q t β) (lkbCharPolyMem q t γ) := Quotient.eq

/-- Markov-equivalent braids have equal LKB characteristic polynomial classes `[f_β] = [f_γ]`. -/
theorem lkbCharPolyClass_eq_of_markovEquiv (q t : Rˣ) {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) :
    lkbCharPolyClass q t β = lkbCharPolyClass q t γ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨β, γ, rfl, rfl, h⟩)

/-- The LKB characteristic polynomial equivalence class descended to the closed-braid link
quotient `PaperLib.MarkovQuotient`. -/
noncomputable def lkbQuotientCharPolyClass (q t : Rˣ) :
    PaperLib.MarkovQuotient → Quotient (lkbMarkovPolySetoid q t) :=
  Quotient.lift (lkbCharPolyClass q t) fun _ _ h ↦ by
    exact lkbCharPolyClass_eq_of_markovEquiv q t h

/-- Evaluating `lkbQuotientCharPolyClass` on `PaperLib.MarkovBraid.toMarkovQuotient β` recovers
`lkbCharPolyClass q t β`. -/
@[simp, grind =]
theorem lkbQuotientCharPolyClass_toMarkovQuotient (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbQuotientCharPolyClass q t (PaperLib.MarkovBraid.toMarkovQuotient β) =
      lkbCharPolyClass q t β := rfl

/-- The Markov-orbit set `F_L = { f_γ | β ∼_M γ }` of LKB characteristic polynomials of all braids
Markov-equivalent to `β`. -/
noncomputable def lkbMarkovPolySet (q t : Rˣ) (β : TauCeti.MarkovBraid) : Set (Polynomial R) :=
  { f | ∃ γ : TauCeti.MarkovBraid, TauCeti.MarkovEquiv β γ ∧ lkbCharPoly q t γ = f }

/-- Definitional equation for `lkbMarkovPolySet`. -/
theorem lkbMarkovPolySet_def (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbMarkovPolySet q t β =
      { f | ∃ γ : TauCeti.MarkovBraid, TauCeti.MarkovEquiv β γ ∧ lkbCharPoly q t γ = f } := rfl

/-- Definitional membership characterization for `lkbMarkovPolySet q t β`. -/
@[simp, grind =]
theorem mem_lkbMarkovPolySet_iff (q t : Rˣ) (β : TauCeti.MarkovBraid) {f : Polynomial R} :
    f ∈ lkbMarkovPolySet q t β ↔
      ∃ γ : TauCeti.MarkovBraid, TauCeti.MarkovEquiv β γ ∧ lkbCharPoly q t γ = f := Iff.rfl

/-- Every braid's own characteristic polynomial `lkbCharPoly q t β` belongs to
`lkbMarkovPolySet q t β`. -/
theorem mem_lkbMarkovPolySet_self (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbCharPoly q t β ∈ lkbMarkovPolySet q t β :=
  ⟨β, TauCeti.MarkovEquiv.refl β, rfl⟩

/-- Every polynomial in `lkbMarkovPolySet q t β` belongs to `LkbCharPolySet q t`. -/
theorem lkbMarkovPolySet_subset_lkbCharPolySet (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbMarkovPolySet q t β ⊆ LkbCharPolySet q t := by rintro f ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩

/-- Markov-equivalent braids determine the exact same polynomial set `F_L`. -/
theorem lkbMarkovPolySet_eq_of_markovEquiv (q t : Rˣ) {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ) :
    lkbMarkovPolySet q t β = lkbMarkovPolySet q t γ := by
  ext f
  exact ⟨fun ⟨δ, hβδ, hf⟩ ↦ ⟨δ, h.symm.trans hβδ, hf⟩,
    fun ⟨δ, hγδ, hf⟩ ↦ ⟨δ, h.trans hγδ, hf⟩⟩

/-- The Markov-orbit set of LKB characteristic polynomials descended to the closed-braid link
quotient `PaperLib.MarkovQuotient`. -/
noncomputable def lkbQuotientPolySet (q t : Rˣ) : PaperLib.MarkovQuotient → Set (Polynomial R) :=
  Quotient.lift (lkbMarkovPolySet q t) fun _ _ h ↦ by
    exact lkbMarkovPolySet_eq_of_markovEquiv q t h

/-- Evaluating `lkbQuotientPolySet` on `PaperLib.MarkovBraid.toMarkovQuotient β` recovers
`lkbMarkovPolySet q t β`. -/
@[simp, grind =]
theorem lkbQuotientPolySet_toMarkovQuotient (q t : Rˣ) (β : TauCeti.MarkovBraid) :
    lkbQuotientPolySet q t (PaperLib.MarkovBraid.toMarkovQuotient β) =
      lkbMarkovPolySet q t β := rfl

end LkbLinkInvariants

/-! ### 2. Explicit Characteristic Polynomials and Closure Properties for Seven Braids -/

section ExplicitExamples

/-- Three-strand positive unknot braid `σ_1 σ_2 ∈ B_3`. -/
def unknotThreePosPos : TauCeti.MarkovBraid := ⟨2, sigma 0 * sigma 1⟩

/-- Definitional equation for `unknotThreePosPos`. -/
theorem unknotThreePosPos_def : unknotThreePosPos = ⟨2, sigma 0 * sigma 1⟩ := rfl

/-- Three-strand mixed unknot braid `σ_1⁻¹ σ_2 ∈ B_3`. -/
def unknotThreeNegPos : TauCeti.MarkovBraid := ⟨2, (sigma 0)⁻¹ * sigma 1⟩

/-- Definitional equation for `unknotThreeNegPos`. -/
theorem unknotThreeNegPos_def : unknotThreeNegPos = ⟨2, (sigma 0)⁻¹ * sigma 1⟩ := rfl

/-- Three-strand mixed unknot braid `σ_1 σ_2⁻¹ ∈ B_3`. -/
def unknotThreePosNeg : TauCeti.MarkovBraid := ⟨2, sigma 0 * (sigma 1)⁻¹⟩

/-- Definitional equation for `unknotThreePosNeg`. -/
theorem unknotThreePosNeg_def : unknotThreePosNeg = ⟨2, sigma 0 * (sigma 1)⁻¹⟩ := rfl

/-- Three-strand negative unknot braid `σ_1⁻¹ σ_2⁻¹ ∈ B_3`. -/
def unknotThreeNegNeg : TauCeti.MarkovBraid := ⟨2, (sigma 0)⁻¹ * (sigma 1)⁻¹⟩

/-- Definitional equation for `unknotThreeNegNeg`. -/
theorem unknotThreeNegNeg_def : unknotThreeNegNeg = ⟨2, (sigma 0)⁻¹ * (sigma 1)⁻¹⟩ := rfl

/-- Four-strand positive unknot braid `σ_1 σ_2 σ_3 ∈ B_4`. -/
def unknotFourPos : TauCeti.MarkovBraid := ⟨3, sigma 0 * sigma 1 * sigma 2⟩

/-- Definitional equation for `unknotFourPos`. -/
theorem unknotFourPos_def : unknotFourPos = ⟨3, sigma 0 * sigma 1 * sigma 2⟩ := rfl

/-- Three-strand Hopf-link braid `σ_1^2 σ_2 ∈ B_3`. -/
def hopfThreeBraid : TauCeti.MarkovBraid := ⟨2, sigma 0 ^ 2 * sigma 1⟩

/-- Definitional equation for `hopfThreeBraid`. -/
theorem hopfThreeBraid_def : hopfThreeBraid = ⟨2, sigma 0 ^ 2 * sigma 1⟩ := rfl

/-- Three-strand trefoil-knot braid `σ_1^3 σ_2 ∈ B_3`. -/
def trefoilThreeBraid : TauCeti.MarkovBraid := ⟨2, sigma 0 ^ 3 * sigma 1⟩

/-- Definitional equation for `trefoilThreeBraid`. -/
theorem trefoilThreeBraid_def : trefoilThreeBraid = ⟨2, sigma 0 ^ 3 * sigma 1⟩ := rfl

private theorem markovEquiv_sigma_inv_last_one_one :
    TauCeti.MarkovEquiv ⟨1, (sigma (0 : Fin 1))⁻¹⟩ ⟨0, (1 : TauCeti.BraidGroup 1)⟩ := by
  have h := (TauCeti.IsMarkovMove.stabilizeInv (1 : TauCeti.BraidGroup 1)).markovEquiv
  rwa [map_one, one_mul] at h

/-- `unknotThreePosPos` (`σ_1 σ_2 ∈ B_3`) is Markov equivalent to the one-strand unknot `⟨0, 1⟩`. -/
theorem markovEquiv_unknotThreePosPos :
    TauCeti.MarkovEquiv unknotThreePosPos ⟨0, 1⟩ := by
  have h1 : unknotThreePosPos = ⟨2, strandIncl (sigma (0 : Fin 1)) * sigma (Fin.last 1)⟩ := by
    simp [unknotThreePosPos, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilize (sigma (0 : Fin 1))).markovEquiv.trans
    TauCeti.markovEquiv_sigma_last_one_one

/-- `unknotThreeNegPos` (`σ_1⁻¹ σ_2 ∈ B_3`) is Markov equivalent to the one-strand unknot
`⟨0, 1⟩`. -/
theorem markovEquiv_unknotThreeNegPos :
    TauCeti.MarkovEquiv unknotThreeNegPos ⟨0, 1⟩ := by
  have h1 : unknotThreeNegPos = ⟨2, strandIncl (sigma (0 : Fin 1))⁻¹ * sigma (Fin.last 1)⟩ := by
    simp [unknotThreeNegPos, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilize (sigma (0 : Fin 1))⁻¹).markovEquiv.trans
    markovEquiv_sigma_inv_last_one_one

/-- `unknotThreePosNeg` (`σ_1 σ_2⁻¹ ∈ B_3`) is Markov equivalent to the one-strand unknot
`⟨0, 1⟩`. -/
theorem markovEquiv_unknotThreePosNeg :
    TauCeti.MarkovEquiv unknotThreePosNeg ⟨0, 1⟩ := by
  have h1 : unknotThreePosNeg = ⟨2, strandIncl (sigma (0 : Fin 1)) * (sigma (Fin.last 1))⁻¹⟩ := by
    simp [unknotThreePosNeg, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilizeInv (sigma (0 : Fin 1))).markovEquiv.trans
    TauCeti.markovEquiv_sigma_last_one_one

/-- `unknotThreeNegNeg` (`σ_1⁻¹ σ_2⁻¹ ∈ B_3`) is Markov equivalent to the one-strand unknot
`⟨0, 1⟩`. -/
theorem markovEquiv_unknotThreeNegNeg :
    TauCeti.MarkovEquiv unknotThreeNegNeg ⟨0, 1⟩ := by
  have h1 :
      unknotThreeNegNeg = ⟨2, strandIncl (sigma (0 : Fin 1))⁻¹ * (sigma (Fin.last 1))⁻¹⟩ := by
    simp [unknotThreeNegNeg, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilizeInv (sigma (0 : Fin 1))⁻¹).markovEquiv.trans
    markovEquiv_sigma_inv_last_one_one

/-- `unknotFourPos` (`σ_1 σ_2 σ_3 ∈ B_4`) is Markov equivalent to the one-strand unknot `⟨0, 1⟩`. -/
theorem markovEquiv_unknotFourPos :
    TauCeti.MarkovEquiv unknotFourPos ⟨0, 1⟩ := by
  have h1 :
      unknotFourPos =
        ⟨3, strandIncl (sigma (0 : Fin 2) * sigma (1 : Fin 2)) * sigma (Fin.last 2)⟩ := by
    simp [unknotFourPos, map_mul, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilize (sigma (0 : Fin 2) * sigma (1 : Fin 2))).markovEquiv.trans
    markovEquiv_unknotThreePosPos

/-- `hopfThreeBraid` (`σ_1^2 σ_2 ∈ B_3`) is Markov equivalent to the two-strand Hopf braid
`⟨1, σ_1^2⟩`. -/
theorem markovEquiv_hopfThreeBraid :
    TauCeti.MarkovEquiv hopfThreeBraid ⟨1, sigma 0 ^ 2⟩ := by
  have h1 : hopfThreeBraid = ⟨2, strandIncl (sigma (0 : Fin 1) ^ 2) * sigma (Fin.last 1)⟩ := by
    simp [hopfThreeBraid, map_pow, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilize (sigma (0 : Fin 1) ^ 2)).markovEquiv

/-- The closure of `hopfThreeBraid` has `2` link components. -/
@[simp, grind =]
theorem componentCount_hopfThreeBraid : hopfThreeBraid.componentCount = 2 := by
  rw [markovEquiv_hopfThreeBraid.componentCount_eq]
  have hnot : ¬ Odd (2 : ℤ) := by decide
  simpa [TauCeti.MarkovBraid.twoStrand_def, hnot] using
    TauCeti.MarkovBraid.componentCount_twoStrand 2

/-- `trefoilThreeBraid` (`σ_1^3 σ_2 ∈ B_3`) is Markov equivalent to the two-strand trefoil braid
`⟨1, σ_1^3⟩`. -/
theorem markovEquiv_trefoilThreeBraid :
    TauCeti.MarkovEquiv trefoilThreeBraid ⟨1, sigma 0 ^ 3⟩ := by
  have h1 : trefoilThreeBraid = ⟨2, strandIncl (sigma (0 : Fin 1) ^ 3) * sigma (Fin.last 1)⟩ := by
    simp [trefoilThreeBraid, map_pow, strandIncl_sigma]
  rw [h1]
  exact (TauCeti.IsMarkovMove.stabilize (sigma (0 : Fin 1) ^ 3)).markovEquiv

/-- The closure of `trefoilThreeBraid` has `1` component (it is a knot). -/
@[simp, grind =]
theorem componentCount_trefoilThreeBraid : trefoilThreeBraid.componentCount = 1 := by
  rw [markovEquiv_trefoilThreeBraid.componentCount_eq]
  have hodd : Odd (3 : ℤ) := by decide
  simpa [TauCeti.MarkovBraid.twoStrand_def, hodd] using
    TauCeti.MarkovBraid.componentCount_twoStrand 3

/-- Pairwise Markov inequivalence of the unknot, the 3-strand Hopf braid, and the 3-strand trefoil
braid. -/
theorem not_markovEquiv_unknot_hopf_trefoil :
    ¬ TauCeti.MarkovEquiv hopfThreeBraid ⟨0, 1⟩ ∧
    ¬ TauCeti.MarkovEquiv trefoilThreeBraid ⟨0, 1⟩ ∧
    ¬ TauCeti.MarkovEquiv hopfThreeBraid trefoilThreeBraid := by
  have hc0 : (⟨0, 1⟩ : TauCeti.MarkovBraid).componentCount = 1 :=
    TauCeti.MarkovBraid.isKnot_iff _ |>.mp TauCeti.MarkovBraid.isKnot_unknot
  refine ⟨fun h ↦ by
      have := h.componentCount_eq
      rw [componentCount_hopfThreeBraid, hc0] at this
      omega,
    fun h ↦ ?_,
    fun h ↦ by
      have := h.componentCount_eq
      rw [componentCount_hopfThreeBraid, componentCount_trefoilThreeBraid] at this
      omega⟩
  have h2 : TauCeti.MarkovEquiv (TauCeti.MarkovBraid.twoStrand (2 * (1 : ℤ) + 1)) ⟨0, 1⟩ := by
    simpa [TauCeti.MarkovBraid.twoStrand_def] using markovEquiv_trefoilThreeBraid.symm.trans h
  exact TauCeti.MarkovBraid.not_markovEquiv_twoStrand_odd_unknot (r := 1) le_rfl h2

section CharacteristicPolynomialFormulas

variable {R : Type*} [CommRing R]

/-- All five unknot braids determine the same Markov-orbit polynomial set `F_U`. -/
theorem lkbMarkovPolySet_unknot_eq (q t : Rˣ) :
    lkbMarkovPolySet q t unknotThreePosPos = lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    lkbMarkovPolySet q t unknotThreeNegPos = lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    lkbMarkovPolySet q t unknotThreePosNeg = lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    lkbMarkovPolySet q t unknotThreeNegNeg = lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    lkbMarkovPolySet q t unknotFourPos = lkbMarkovPolySet q t ⟨0, 1⟩ :=
  ⟨lkbMarkovPolySet_eq_of_markovEquiv q t markovEquiv_unknotThreePosPos,
    lkbMarkovPolySet_eq_of_markovEquiv q t markovEquiv_unknotThreeNegPos,
    lkbMarkovPolySet_eq_of_markovEquiv q t markovEquiv_unknotThreePosNeg,
    lkbMarkovPolySet_eq_of_markovEquiv q t markovEquiv_unknotThreeNegNeg,
    lkbMarkovPolySet_eq_of_markovEquiv q t markovEquiv_unknotFourPos⟩

private theorem lkbCharPoly_reindex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e : n ≃ m) (A : Matrix n n R) :
    ((Matrix.reindex e e A).map (Polynomial.C : R →+* Polynomial R) -
      (Polynomial.X : Polynomial R) • 1).det =
    (A.map (Polynomial.C : R →+* Polynomial R) - (Polynomial.X : Polynomial R) • 1).det := by
  have hmap :
      (Matrix.reindex e e A).map (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1 =
      Matrix.reindex e e
        (A.map (Polynomial.C : R →+* Polynomial R) - (Polynomial.X : Polynomial R) • 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmap, Matrix.det_reindex_self]

private theorem lkbCharPoly_three_eq_det (q t : Rˣ) (b : TauCeti.BraidGroup 3) :
    lkbCharPoly q t ⟨2, b⟩ =
      ((lkbRepThree q t b : Matrix (Fin 3) (Fin 3) R).map (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1).det := by
  rw [lkbCharPoly_def, coe_lkbRepThree, lkbCharPoly_reindex]

private theorem lkbCharPoly_four_eq_det (q t : Rˣ) (b : TauCeti.BraidGroup 4) :
    lkbCharPoly q t ⟨3, b⟩ =
      ((lkbRepFour q t b : Matrix (Fin 6) (Fin 6) R).map (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1).det := by
  rw [lkbCharPoly_def, coe_lkbRepFour, lkbCharPoly_reindex]

private theorem det_map_C_sub_X_three_of
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    ((Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).map
        (Polynomial.C : R →+* Polynomial R) -
      (Polynomial.X : Polynomial R) • 1).det =
      C (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
          a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20) -
        X ^ 3 +
        C (a00 + a11 + a22) * X ^ 2 -
        C (a00 * a11 - a01 * a10 + a00 * a22 - a02 * a20 + a11 * a22 - a12 * a21) * X := by
  have hmat :
      (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).map
          (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1 =
      Matrix.of ![![C a00 - X, C a01, C a02],
                  ![C a10, C a11 - X, C a12],
                  ![C a20, C a21, C a22 - X]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat, Matrix.det_fin_three]
  change (C a00 - X) * (C a11 - X) * (C a22 - X) - (C a00 - X) * C a12 * C a21 -
      C a01 * C a10 * (C a22 - X) + C a01 * C a12 * C a20 +
      C a02 * C a10 * C a21 - C a02 * (C a11 - X) * C a20 = _
  simp only [map_add, map_sub, map_mul]
  ring

private theorem lkbMatrixThree_sigma0_mul_sigma1 (q t : R) :
    lkbMatrixThree q t 0 * lkbMatrixThree q t 1 =
      Matrix.of
        ![![t * q ^ 2 * (1 - q), t * q ^ 3, t * q ^ 3 * (q - 1)],
          ![1 - q - t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1),
            t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3],
          ![1, 0, 0]] := by
  rw [lkbMatrixThree_zero, lkbMatrixThree_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem lkbMatrixThree_sigma0_sq_mul_sigma1 (q t : R) :
    lkbMatrixThree q t 0 * (lkbMatrixThree q t 0 * lkbMatrixThree q t 1) =
      Matrix.of
        ![![t ^ 2 * q ^ 4 * (1 - q), t ^ 2 * q ^ 5, t ^ 2 * q ^ 5 * (q - 1)],
          ![t * q * (q - 1) * (t * q ^ 2 * (1 - q)) + (1 - q) * (1 - q - t * q * (q - 1) ^ 2) + q,
            t * q * (q - 1) * (t * q ^ 3) + (1 - q) * (t * q ^ 2 * (q - 1)),
            t * q * (q - 1) * (t * q ^ 3 * (q - 1)) +
              (1 - q) * (t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3)],
          ![1 - q - t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1),
            t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3]] := by
  rw [lkbMatrixThree_sigma0_mul_sigma1, lkbMatrixThree_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact LKB characteristic polynomial of `σ_1 σ_2 ∈ B_3`: `f_{σ_1 σ_2} = q^6 t^2 - X^3`. -/
theorem lkbCharPoly_unknotThreePosPos (q t : Rˣ) :
    lkbCharPoly q t unknotThreePosPos = C ((q : R) ^ 6 * (t : R) ^ 2) - X ^ 3 := by
  rw [unknotThreePosPos_def, lkbCharPoly_three_eq_det]
  have hrep :
      (lkbRepThree q t (sigma 0 * sigma 1) : Matrix (Fin 3) (Fin 3) R) =
        lkbMatrixThree (q : R) (t : R) 0 * lkbMatrixThree (q : R) (t : R) 1 := by
    rw [map_mul, Units.val_mul, coe_lkbRepThree_sigma, coe_lkbRepThree_sigma]
  rw [hrep, lkbMatrixThree_sigma0_mul_sigma1, det_map_C_sub_X_three_of]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero]
  ring

/-- Evaluated LKB characteristic polynomial of `σ_1 σ_2 ∈ B_3`: `f_{σ_1 σ_2}(w) = q^6 t^2 - w^3`. -/
theorem eval_lkbCharPoly_unknotThreePosPos (q t : Rˣ) (w : R) :
    (lkbCharPoly q t unknotThreePosPos).eval w = (q : R) ^ 6 * (t : R) ^ 2 - w ^ 3 := by
  simp [lkbCharPoly_unknotThreePosPos]

/-- Exact LKB characteristic polynomial of `σ_1⁻¹ σ_2 ∈ B_3` over any commutative ring `R`. -/
theorem lkbCharPoly_unknotThreeNegPos (q t : Rˣ) :
    lkbCharPoly q t unknotThreeNegPos =
      C 1 - X ^ 3 +
        C (-((q⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) + (q : R) ^ 2 * (t : R) - (q : R) * (t : R) -
            (q : R) + 2 - ((q⁻¹ : Rˣ) : R) + ((q⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R)) *
          X ^ 2 +
        C (((q⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) - (q : R) ^ 2 * (t : R) + (q : R) * (t : R) +
            (q : R) - 2 + ((q⁻¹ : Rˣ) : R) - ((q⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R)) *
          X := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rw [unknotThreeNegPos_def, lkbCharPoly_three_eq_det]
  have hmat :
      (lkbRepThree q t ((sigma 0)⁻¹ * sigma 1) : Matrix (Fin 3) (Fin 3) R) =
        Matrix.of
          ![![((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R)),
              ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R),
              ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) * ((q : R) - 1)],
            ![0, 0, (t : R) * (q : R) ^ 2],
            ![((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R)) ^ 2 + ((q⁻¹ : Rˣ) : R),
              ((q⁻¹ : Rˣ) : R) * (1 - (q : R)),
              ((q⁻¹ : Rˣ) : R) * (1 - (q : R)) * ((q : R) - 1) +
                (1 - ((q⁻¹ : Rˣ) : R)) * (t : R) * (q : R) ^ 2]] := by
    rw [map_mul, Units.val_mul, coe_lkbRepThree_sigma_zero_inv, coe_lkbRepThree_sigma,
      lkbMatrixThree_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) * hq
    · linear_combination (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) * ((q : R) - 1)) * hq
    · ring
    · linear_combination (((q⁻¹ : Rˣ) : R) * (1 - (q : R))) * hq
    · linear_combination (((q⁻¹ : Rˣ) : R) * (1 - (q : R)) * ((q : R) - 1)) * hq
  rw [hmat, det_map_C_sub_X_three_of]
  set qi : R := ((q⁻¹ : Rˣ) : R)
  set ti : R := ((t⁻¹ : Rˣ) : R)
  have h_det :
      (ti * qi ^ 2 * (1 - (q : R))) * 0 *
          (qi * (1 - (q : R)) * ((q : R) - 1) + (1 - qi) * (t : R) * (q : R) ^ 2) -
        (ti * qi ^ 2 * (1 - (q : R))) * ((t : R) * (q : R) ^ 2) * (qi * (1 - (q : R))) -
        (ti * qi) * 0 *
          (qi * (1 - (q : R)) * ((q : R) - 1) + (1 - qi) * (t : R) * (q : R) ^ 2) +
        (ti * qi) * ((t : R) * (q : R) ^ 2) * (qi ^ 2 * (1 - (q : R)) ^ 2 + qi) +
        (ti * qi * ((q : R) - 1)) * 0 * (qi * (1 - (q : R))) -
        (ti * qi * ((q : R) - 1)) * 0 * (qi ^ 2 * (1 - (q : R)) ^ 2 + qi) = 1 := by
    linear_combination ((q : R) ^ 2 * qi ^ 2) * ht + ((q : R) * qi + 1) * hq
  have h_tr :
      ti * qi ^ 2 * (1 - (q : R)) + 0 +
          (qi * (1 - (q : R)) * ((q : R) - 1) + (1 - qi) * (t : R) * (q : R) ^ 2) =
        -qi * ti + (q : R) ^ 2 * (t : R) - (q : R) * (t : R) - (q : R) + 2 - qi +
          qi ^ 2 * ti := by
    linear_combination (-ti * qi - ((q : R) - 2) - (t : R) * (q : R)) * hq
  have h_lin :
      (ti * qi ^ 2 * (1 - (q : R))) * 0 - (ti * qi) * 0 +
          (ti * qi ^ 2 * (1 - (q : R))) *
            (qi * (1 - (q : R)) * ((q : R) - 1) + (1 - qi) * (t : R) * (q : R) ^ 2) -
          (ti * qi * ((q : R) - 1)) * (qi ^ 2 * (1 - (q : R)) ^ 2 + qi) +
          0 * (qi * (1 - (q : R)) * ((q : R) - 1) + (1 - qi) * (t : R) * (q : R) ^ 2) -
          ((t : R) * (q : R) ^ 2) * (qi * (1 - (q : R))) =
      -(qi * ti - (q : R) ^ 2 * (t : R) + (q : R) * (t : R) + (q : R) - 2 + qi -
          qi ^ 2 * ti) := by
    linear_combination
      (((q : R) * qi) ^ 2 * (1 - (q : R)) * (1 - qi)) * ht +
      ((((q : R) * qi + 1) * (1 - (q : R) - qi) + ((q : R) * qi) ^ 2 + (q : R) * qi + 1) -
        ti * qi + (t : R) * (q : R) ^ 2 - (t : R) * (q : R)) * hq
  rw [h_det, h_tr, h_lin, map_neg]
  ring

/-- Cleared-denominator evaluation formula for `f_{σ_1⁻¹ σ_2}(w)` matching the source polynomial
identity verbatim. -/
theorem mul_eval_lkbCharPoly_unknotThreeNegPos (q t : Rˣ) (w : R) :
    (q : R) ^ 2 * (t : R) * (lkbCharPoly q t unknotThreeNegPos).eval w =
      (q : R) ^ 2 * (t : R) - (q : R) ^ 2 * (t : R) * w ^ 3 - (q : R) * w ^ 2 +
        (q : R) ^ 4 * (t : R) ^ 2 * w ^ 2 - (q : R) ^ 3 * (t : R) ^ 2 * w ^ 2 -
        (q : R) ^ 3 * (t : R) * w ^ 2 + 2 * (q : R) ^ 2 * (t : R) * w ^ 2 -
        (q : R) * (t : R) * w ^ 2 + w ^ 2 + (q : R) * w -
        (q : R) ^ 4 * (t : R) ^ 2 * w + (q : R) ^ 3 * (t : R) ^ 2 * w +
        (q : R) ^ 3 * (t : R) * w - 2 * (q : R) ^ 2 * (t : R) * w +
        (q : R) * (t : R) * w - w := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rw [lkbCharPoly_unknotThreeNegPos]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  calc
    _ = (q : R) ^ 2 * (t : R) - (q : R) ^ 2 * (t : R) * w ^ 3 +
          (-(q : R) * ((q : R) * ((q⁻¹ : Rˣ) : R)) * ((t : R) * ((t⁻¹ : Rˣ) : R)) +
            (q : R) ^ 4 * (t : R) ^ 2 - (q : R) ^ 3 * (t : R) ^ 2 -
            (q : R) ^ 3 * (t : R) + 2 * (q : R) ^ 2 * (t : R) -
            (q : R) * (t : R) * ((q : R) * ((q⁻¹ : Rˣ) : R)) +
            ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 * ((t : R) * ((t⁻¹ : Rˣ) : R))) * w ^ 2 +
          ((q : R) * ((q : R) * ((q⁻¹ : Rˣ) : R)) * ((t : R) * ((t⁻¹ : Rˣ) : R)) -
            (q : R) ^ 4 * (t : R) ^ 2 + (q : R) ^ 3 * (t : R) ^ 2 +
            (q : R) ^ 3 * (t : R) - 2 * (q : R) ^ 2 * (t : R) +
            (q : R) * (t : R) * ((q : R) * ((q⁻¹ : Rˣ) : R)) -
            ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 * ((t : R) * ((t⁻¹ : Rˣ) : R))) * w := by ring
    _ = _ := by rw [hq, ht]; ring

/-- The mixed unknot braids `σ_1 σ_2⁻¹` and `σ_1⁻¹ σ_2` have identical LKB characteristic
polynomials (since `σ_1 σ_2⁻¹` is conjugate to `σ_1⁻¹ σ_2` via Garside's half-twist `Δ_3`). -/
theorem lkbCharPoly_unknotThreePosNeg_eq_negPos (q t : Rˣ) :
    lkbCharPoly q t unknotThreePosNeg = lkbCharPoly q t unknotThreeNegPos := by
  have hrev :
      TauCeti.BraidGroup.strandRev 3
          ((sigma (0 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
            (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)) =
        (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
          (sigma (0 : Fin 2) : TauCeti.BraidGroup 3) := by
    rw [map_mul, map_inv, strandRev_sigma, strandRev_sigma]; rfl
  have hconj1 :
      halfTwist 3 *
          ((sigma (0 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
            (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)) *
          (halfTwist 3)⁻¹ =
        (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
          (sigma (0 : Fin 2) : TauCeti.BraidGroup 3) := by
    rw [PaperLib.BraidGroup.halfTwist_conj, hrev]
  have hconj2 :
      (sigma (1 : Fin 2) : TauCeti.BraidGroup 3) *
          ((sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
            (sigma (0 : Fin 2) : TauCeti.BraidGroup 3)) *
          (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ =
        (sigma (0 : Fin 2) : TauCeti.BraidGroup 3) *
          (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ := by group
  calc
    lkbCharPoly q t unknotThreePosNeg = lkbCharPoly q t ⟨2, sigma 0 * (sigma 1)⁻¹⟩ := rfl
    _ = lkbCharPoly q t ⟨2, (sigma 1)⁻¹ * sigma 0⟩ := by rw [← hconj2, lkbCharPoly_conj']
    _ = lkbCharPoly q t ⟨2, (sigma 0)⁻¹ * sigma 1⟩ := by rw [← hconj1, lkbCharPoly_conj']
    _ = lkbCharPoly q t unknotThreeNegPos := rfl

/-- Exact LKB characteristic polynomial of `σ_1 σ_2⁻¹ ∈ B_3` over any commutative ring `R`. -/
theorem lkbCharPoly_unknotThreePosNeg (q t : Rˣ) :
    lkbCharPoly q t unknotThreePosNeg =
      C 1 - X ^ 3 +
        C (-((q⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) + (q : R) ^ 2 * (t : R) - (q : R) * (t : R) -
            (q : R) + 2 - ((q⁻¹ : Rˣ) : R) + ((q⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R)) *
          X ^ 2 +
        C (((q⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) - (q : R) ^ 2 * (t : R) + (q : R) * (t : R) +
            (q : R) - 2 + ((q⁻¹ : Rˣ) : R) - ((q⁻¹ : Rˣ) : R) ^ 2 * ((t⁻¹ : Rˣ) : R)) *
          X := by
  rw [lkbCharPoly_unknotThreePosNeg_eq_negPos, lkbCharPoly_unknotThreeNegPos]

/-- Cleared-denominator evaluation formula for `f_{σ_1 σ_2⁻¹}(w)` matching the source polynomial
identity verbatim. -/
theorem mul_eval_lkbCharPoly_unknotThreePosNeg (q t : Rˣ) (w : R) :
    (q : R) ^ 2 * (t : R) * (lkbCharPoly q t unknotThreePosNeg).eval w =
      (q : R) ^ 2 * (t : R) - (q : R) ^ 2 * (t : R) * w ^ 3 - (q : R) * w ^ 2 +
        (q : R) ^ 4 * (t : R) ^ 2 * w ^ 2 - (q : R) ^ 3 * (t : R) ^ 2 * w ^ 2 -
        (q : R) ^ 3 * (t : R) * w ^ 2 + 2 * (q : R) ^ 2 * (t : R) * w ^ 2 -
        (q : R) * (t : R) * w ^ 2 + w ^ 2 + (q : R) * w -
        (q : R) ^ 4 * (t : R) ^ 2 * w + (q : R) ^ 3 * (t : R) ^ 2 * w +
        (q : R) ^ 3 * (t : R) * w - 2 * (q : R) ^ 2 * (t : R) * w +
        (q : R) * (t : R) * w - w := by
  rw [lkbCharPoly_unknotThreePosNeg_eq_negPos, mul_eval_lkbCharPoly_unknotThreeNegPos]

/-- Exact LKB characteristic polynomial of `σ_1⁻¹ σ_2⁻¹ ∈ B_3`:
`f_{σ_1⁻¹ σ_2⁻¹} = (q⁻¹)^6 (t⁻¹)^2 - X^3`. -/
theorem lkbCharPoly_unknotThreeNegNeg (q t : Rˣ) :
    lkbCharPoly q t unknotThreeNegNeg =
      C (((q⁻¹ : Rˣ) : R) ^ 6 * ((t⁻¹ : Rˣ) : R) ^ 2) - X ^ 3 := by
  have hconj :
      (sigma (0 : Fin 2) : TauCeti.BraidGroup 3) *
          ((sigma (0 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ *
            (sigma (1 : Fin 2) : TauCeti.BraidGroup 3)⁻¹) *
          (sigma (0 : Fin 2) : TauCeti.BraidGroup 3)⁻¹ =
        ((sigma (0 : Fin 2) : TauCeti.BraidGroup 3) *
          (sigma (1 : Fin 2) : TauCeti.BraidGroup 3))⁻¹ := by group
  calc
    lkbCharPoly q t unknotThreeNegNeg =
        lkbCharPoly q t ⟨2, (sigma 0)⁻¹ * (sigma 1)⁻¹⟩ := rfl
    _ = lkbCharPoly q t ⟨2, (sigma 0 * sigma 1)⁻¹⟩ := by
      rw [← hconj, lkbCharPoly_conj']
    _ = C (((q⁻¹ : Rˣ) : R) ^ 6 * ((t⁻¹ : Rˣ) : R) ^ 2) - X ^ 3 := by
      have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
      rw [lkbCharPoly_three_eq_det]
      have hmat :
          (lkbRepThree q t ((sigma 0 * sigma 1)⁻¹) : Matrix (Fin 3) (Fin 3) R) =
            Matrix.of
              ![![0, 0, 1],
                ![((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3 +
                    ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 4 * (1 - (q : R)) ^ 2,
                  ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3 * (1 - (q : R)),
                  ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R)) *
                    (1 - ((q⁻¹ : Rˣ) : R)) + 1 - ((q⁻¹ : Rˣ) : R)],
                ![((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 4 * (1 - (q : R)),
                  ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3,
                  ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2 * (1 - ((q⁻¹ : Rˣ) : R))]] := by
        rw [_root_.mul_inv_rev, map_mul, Units.val_mul, coe_lkbRepThree_sigma_one_inv,
          coe_lkbRepThree_sigma_zero_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
      rw [hmat, det_map_C_sub_X_three_of]
      set qi : R := ((q⁻¹ : Rˣ) : R)
      set ti : R := ((t⁻¹ : Rˣ) : R)
      have h_det :
          0 * (ti * qi ^ 3 * (1 - (q : R))) * (ti * qi ^ 2 * (1 - qi)) -
            0 * (ti * qi ^ 2 * (1 - (q : R)) * (1 - qi) + 1 - qi) * (ti * qi ^ 3) -
            0 * (ti * qi ^ 3 + ti * qi ^ 4 * (1 - (q : R)) ^ 2) * (ti * qi ^ 2 * (1 - qi)) +
            0 * (ti * qi ^ 2 * (1 - (q : R)) * (1 - qi) + 1 - qi) *
              (ti * qi ^ 4 * (1 - (q : R))) +
            1 * (ti * qi ^ 3 + ti * qi ^ 4 * (1 - (q : R)) ^ 2) * (ti * qi ^ 3) -
            1 * (ti * qi ^ 3 * (1 - (q : R))) * (ti * qi ^ 4 * (1 - (q : R))) =
          qi ^ 6 * ti ^ 2 := by ring
      have h_tr : 0 + ti * qi ^ 3 * (1 - (q : R)) + ti * qi ^ 2 * (1 - qi) = 0 := by
        linear_combination (-ti * qi ^ 2) * hq
      have h_lin :
          0 * (ti * qi ^ 3 * (1 - (q : R))) -
            0 * (ti * qi ^ 3 + ti * qi ^ 4 * (1 - (q : R)) ^ 2) +
            0 * (ti * qi ^ 2 * (1 - qi)) - 1 * (ti * qi ^ 4 * (1 - (q : R))) +
            (ti * qi ^ 3 * (1 - (q : R))) * (ti * qi ^ 2 * (1 - qi)) -
            (ti * qi ^ 2 * (1 - (q : R)) * (1 - qi) + 1 - qi) * (ti * qi ^ 3) = 0 := by
        linear_combination (ti * qi ^ 3) * hq
      rw [h_det, h_tr, h_lin]
      simp only [C_0, zero_mul, add_zero, sub_zero]

/-- Cleared-denominator evaluation formula for `f_{σ_1⁻¹ σ_2⁻¹}(w)` matching the source identity
`f_{σ_1⁻¹ σ_2⁻¹}(w) = (-q^6 t^2 w^3 + 1) / (q^6 t^2)`. -/
theorem mul_eval_lkbCharPoly_unknotThreeNegNeg (q t : Rˣ) (w : R) :
    (q : R) ^ 6 * (t : R) ^ 2 * (lkbCharPoly q t unknotThreeNegNeg).eval w =
      -(q : R) ^ 6 * (t : R) ^ 2 * w ^ 3 + 1 := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := Units.mul_inv q
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rw [lkbCharPoly_unknotThreeNegNeg]
  simp only [eval_sub, eval_pow, eval_C, eval_X]
  calc
    _ = -(q : R) ^ 6 * (t : R) ^ 2 * w ^ 3 +
        ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 6 * ((t : R) * ((t⁻¹ : Rˣ) : R)) ^ 2 := by ring
    _ = -(q : R) ^ 6 * (t : R) ^ 2 * w ^ 3 + 1 := by rw [hq, ht]; ring

private theorem lkbMatrixFour_unknotFourPos_eq (q t : R) :
    lkbMatrixFour q t 0 * lkbMatrixFour q t 1 * lkbMatrixFour q t 2 =
      Matrix.of
        ![![t * q ^ 2 * (1 - q), t * q ^ 3 * (1 - q), t * q ^ 4,
            t * q ^ 3 * (q - 1) * (1 - q), t * q ^ 4 * (q - 1), t * q ^ 4 * q * (q - 1)],
          ![1 - q - t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1) * (1 - q), t * q ^ 3 * (q - 1),
            (t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3) * (1 - q),
            (t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3) * q,
            t * q ^ 3 * (q - 1) ^ 2 + (t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3) * q * (q - 1)],
          ![-t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1) * (1 - q) + (1 - q), t * q ^ 3 * (q - 1),
            (t * q ^ 3 * (q - 1) + q) * (1 - q), t * q ^ 4 * (q - 1),
            t * q ^ 3 * (q - 1) ^ 2 + t * q ^ 4 * (q - 1) ^ 2 + t * q ^ 4],
          ![1, 0, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0, 0],
          ![0, 0, 0, 1, 0, 0]] := by
  have h01 :
      lkbMatrixFour q t 0 * lkbMatrixFour q t 1 =
        Matrix.of
          ![![t * q ^ 2 * (1 - q), t * q ^ 3, 0, t * q ^ 3 * (q - 1), 0, 0],
            ![1 - q - t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1), 0,
              t * q ^ 2 * (q - 1) ^ 2 + t * q ^ 3, 0, 0],
            ![-t * q * (q - 1) ^ 2, t * q ^ 2 * (q - 1), 1 - q,
              t * q ^ 3 * (q - 1), q * (1 - q), q ^ 2],
            ![1, 0, 0, 0, 0, 0],
            ![0, 0, 1, 0, 0, 0],
            ![0, 0, 0, 0, 1, 0]] := by
    rw [lkbMatrixFour_zero, lkbMatrixFour_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six] <;> ring
  rw [h01, lkbMatrixFour_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six] <;> ring

private theorem det_three_of {S : Type*} [CommRing S]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : S) :
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).det =
      a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 +
        a01 * a12 * a20 + a02 * a10 * a21 - a02 * a11 * a20 := by
  rw [Matrix.det_fin_three]
  rfl

private theorem det_four_row_three {S : Type*} [CommRing S]
    (b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 d : S) :
    (Matrix.of ![![b00, b01, b02, b03], ![b10, b11, b12, b13], ![b20, b21, b22, b23],
      ![1, 0, 0, d]]).det =
      d * (Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]).det -
        (Matrix.of ![![b01, b02, b03], ![b11, b12, b13], ![b21, b22, b23]]).det := by
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  have hs0 : ((Matrix.of ![![b00, b01, b02, b03], ![b10, b11, b12, b13], ![b20, b21, b22, b23],
      ![1, 0, 0, d]]).submatrix (Fin.succAbove 3) (Fin.succAbove 0)) =
      Matrix.of ![![b01, b02, b03], ![b11, b12, b13], ![b21, b22, b23]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs3 : ((Matrix.of ![![b00, b01, b02, b03], ![b10, b11, b12, b13], ![b20, b21, b22, b23],
      ![1, 0, 0, d]]).submatrix (Fin.succAbove 3) (Fin.succAbove 3)) =
      Matrix.of ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hs0, hs3]
  change (-1 : S) ^ (3 + 0 : ℕ) * 1 * _ + (-1 : S) ^ (3 + 1 : ℕ) * 0 * _ +
      (-1 : S) ^ (3 + 2 : ℕ) * 0 * _ + (-1 : S) ^ (3 + 3 : ℕ) * d * _ = _
  ring

private theorem det_sparse_six {S : Type*} [CommRing S]
    (a00 a01 a02 a03 a04 a05 a10 a11 a12 a13 a14 a15 a20 a21 a22 a23 a24 a25 x : S) :
    (Matrix.of
      ![![a00 - x, a01, a02, a03, a04, a05], ![a10, a11 - x, a12, a13, a14, a15],
        ![a20, a21, a22 - x, a23, a24, a25], ![1, 0, 0, -x, 0, 0],
        ![0, 1, 0, 0, -x, 0], ![0, 0, 0, 1, 0, -x]]).det =
      -((a00 * x ^ 2 + a03 * x + a05 - x ^ 3) * (a11 * x + a14 - x ^ 2) * (a22 - x) -
        (a00 * x ^ 2 + a03 * x + a05 - x ^ 3) * a12 * (a21 * x + a24) -
        (a01 * x + a04) * (a10 * x ^ 2 + a13 * x + a15) * (a22 - x) +
        (a01 * x + a04) * a12 * (a20 * x ^ 2 + a23 * x + a25) +
        a02 * (a10 * x ^ 2 + a13 * x + a15) * (a21 * x + a24) -
        a02 * (a11 * x + a14 - x ^ 2) * (a20 * x ^ 2 + a23 * x + a25)) := by
  let M := Matrix.of
    ![![a00 - x, a01, a02, a03, a04, a05], ![a10, a11 - x, a12, a13, a14, a15],
      ![a20, a21, a22 - x, a23, a24, a25], ![1, 0, 0, -x, 0, 0],
      ![0, 1, 0, 0, -x, 0], ![0, 0, 0, 1, 0, -x]]
  let N1 := Matrix.of ![![a00 - x, a01, a02, a04, a05], ![a10, a11 - x, a12, a14, a15],
    ![a20, a21, a22 - x, a24, a25], ![1, 0, 0, 0, 0], ![0, 1, 0, -x, 0]]
  let N2 := Matrix.of ![![a00 - x, a01, a02, a03, a04], ![a10, a11 - x, a12, a13, a14],
    ![a20, a21, a22 - x, a23, a24], ![1, 0, 0, -x, 0], ![0, 1, 0, 0, -x]]
  have hs3 : M.submatrix (Fin.succAbove 5) (Fin.succAbove 3) = N1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs5 : M.submatrix (Fin.succAbove 5) (Fin.succAbove 5) = N2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM : M.det = N1.det - x * N2.det := by
    rw [Matrix.det_succ_row M 5, Fin.sum_univ_six, hs3, hs5]
    change (-1 : S) ^ (5 + 0 : ℕ) * 0 * _ + (-1 : S) ^ (5 + 1 : ℕ) * 0 * _ +
        (-1 : S) ^ (5 + 2 : ℕ) * 0 * _ + (-1 : S) ^ (5 + 3 : ℕ) * 1 * N1.det +
        (-1 : S) ^ (5 + 4 : ℕ) * 0 * _ + (-1 : S) ^ (5 + 5 : ℕ) * (-x) * N2.det = _
    ring
  have hN1 : N1.det =
      -(Matrix.of ![![a00 - x, a02, a04, a05], ![a10, a12, a14, a15],
          ![a20, a22 - x, a24, a25], ![1, 0, 0, 0]]).det +
        x * (Matrix.of ![![a00 - x, a01, a02, a05], ![a10, a11 - x, a12, a15],
          ![a20, a21, a22 - x, a25], ![1, 0, 0, 0]]).det := by
    have h11 : N1.submatrix (Fin.succAbove 4) (Fin.succAbove 1) =
        Matrix.of ![![a00 - x, a02, a04, a05], ![a10, a12, a14, a15],
          ![a20, a22 - x, a24, a25], ![1, 0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h13 : N1.submatrix (Fin.succAbove 4) (Fin.succAbove 3) =
        Matrix.of ![![a00 - x, a01, a02, a05], ![a10, a11 - x, a12, a15],
          ![a20, a21, a22 - x, a25], ![1, 0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row N1 4, Fin.sum_univ_five, h11, h13]
    change (-1 : S) ^ (4 + 0 : ℕ) * 0 * _ + (-1 : S) ^ (4 + 1 : ℕ) * 1 * _ +
        (-1 : S) ^ (4 + 2 : ℕ) * 0 * _ + (-1 : S) ^ (4 + 3 : ℕ) * (-x) * _ +
        (-1 : S) ^ (4 + 4 : ℕ) * 0 * _ = _
    ring
  have hN2 : N2.det =
      -(Matrix.of ![![a00 - x, a02, a03, a04], ![a10, a12, a13, a14],
          ![a20, a22 - x, a23, a24], ![1, 0, -x, 0]]).det -
        x * (Matrix.of ![![a00 - x, a01, a02, a03], ![a10, a11 - x, a12, a13],
          ![a20, a21, a22 - x, a23], ![1, 0, 0, -x]]).det := by
    have h21 : N2.submatrix (Fin.succAbove 4) (Fin.succAbove 1) =
        Matrix.of ![![a00 - x, a02, a03, a04], ![a10, a12, a13, a14],
          ![a20, a22 - x, a23, a24], ![1, 0, -x, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h24 : N2.submatrix (Fin.succAbove 4) (Fin.succAbove 4) =
        Matrix.of ![![a00 - x, a01, a02, a03], ![a10, a11 - x, a12, a13],
          ![a20, a21, a22 - x, a23], ![1, 0, 0, -x]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row N2 4, Fin.sum_univ_five, h21, h24]
    change (-1 : S) ^ (4 + 0 : ℕ) * 0 * _ + (-1 : S) ^ (4 + 1 : ℕ) * 1 * _ +
        (-1 : S) ^ (4 + 2 : ℕ) * 0 * _ + (-1 : S) ^ (4 + 3 : ℕ) * 0 * _ +
        (-1 : S) ^ (4 + 4 : ℕ) * (-x) * _ = _
    ring
  have hN2_sub :
      (Matrix.of ![![a00 - x, a02, a03, a04], ![a10, a12, a13, a14],
        ![a20, a22 - x, a23, a24], ![1, 0, -x, 0]]).det =
      -(Matrix.of ![![a02, a03, a04], ![a12, a13, a14], ![a22 - x, a23, a24]]).det +
        x * (Matrix.of ![![a00 - x, a02, a04], ![a10, a12, a14], ![a20, a22 - x, a24]]).det := by
    have hs0' : ((Matrix.of ![![a00 - x, a02, a03, a04], ![a10, a12, a13, a14],
        ![a20, a22 - x, a23, a24], ![1, 0, -x, 0]]).submatrix (Fin.succAbove 3) (Fin.succAbove 0)) =
        Matrix.of ![![a02, a03, a04], ![a12, a13, a14], ![a22 - x, a23, a24]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hs2' : ((Matrix.of ![![a00 - x, a02, a03, a04], ![a10, a12, a13, a14],
        ![a20, a22 - x, a23, a24], ![1, 0, -x, 0]]).submatrix (Fin.succAbove 3) (Fin.succAbove 2)) =
        Matrix.of ![![a00 - x, a02, a04], ![a10, a12, a14], ![a20, a22 - x, a24]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four, hs0', hs2']
    change (-1 : S) ^ (3 + 0 : ℕ) * 1 * _ + (-1 : S) ^ (3 + 1 : ℕ) * 0 * _ +
        (-1 : S) ^ (3 + 2 : ℕ) * (-x) * _ + (-1 : S) ^ (3 + 3 : ℕ) * 0 * _ = _
    ring
  change M.det = _
  rw [hM, hN1, hN2, hN2_sub, det_four_row_three, det_four_row_three, det_four_row_three]
  simp only [det_three_of]
  ring

/-- Exact LKB characteristic polynomial of `σ_1 σ_2 σ_3 ∈ B_4`:
`f_{σ_1 σ_2 σ_3} = q^{12} t^3 + X^6 - q^4 t X^4 - q^8 t^2 X^2`. -/
theorem lkbCharPoly_unknotFourPos (q t : Rˣ) :
    lkbCharPoly q t unknotFourPos =
      C ((q : R) ^ 12 * (t : R) ^ 3) + X ^ 6 -
        C ((q : R) ^ 4 * (t : R)) * X ^ 4 -
        C ((q : R) ^ 8 * (t : R) ^ 2) * X ^ 2 := by
  rw [unknotFourPos_def, lkbCharPoly_four_eq_det]
  have hrep :
      (lkbRepFour q t (sigma 0 * sigma 1 * sigma 2) : Matrix (Fin 6) (Fin 6) R) =
        lkbMatrixFour (q : R) (t : R) 0 * lkbMatrixFour (q : R) (t : R) 1 *
          lkbMatrixFour (q : R) (t : R) 2 := by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, coe_lkbRepFour_sigma, coe_lkbRepFour_sigma,
      coe_lkbRepFour_sigma]
  rw [hrep, lkbMatrixFour_unknotFourPos_eq]
  have hmat_sub :
      (Matrix.of
        ![![(t : R) * (q : R) ^ 2 * (1 - (q : R)), (t : R) * (q : R) ^ 3 * (1 - (q : R)),
            (t : R) * (q : R) ^ 4, (t : R) * (q : R) ^ 3 * ((q : R) - 1) * (1 - (q : R)),
            (t : R) * (q : R) ^ 4 * ((q : R) - 1), (t : R) * (q : R) ^ 4 * (q : R) * ((q : R) - 1)],
          ![1 - (q : R) - (t : R) * (q : R) * ((q : R) - 1) ^ 2,
            (t : R) * (q : R) ^ 2 * ((q : R) - 1) * (1 - (q : R)),
            (t : R) * (q : R) ^ 3 * ((q : R) - 1),
            ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (1 - (q : R)),
            ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (q : R),
            (t : R) * (q : R) ^ 3 * ((q : R) - 1) ^ 2 +
              ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (q : R) *
                ((q : R) - 1)],
          ![-(t : R) * (q : R) * ((q : R) - 1) ^ 2,
            (t : R) * (q : R) ^ 2 * ((q : R) - 1) * (1 - (q : R)) + (1 - (q : R)),
            (t : R) * (q : R) ^ 3 * ((q : R) - 1),
            ((t : R) * (q : R) ^ 3 * ((q : R) - 1) + (q : R)) * (1 - (q : R)),
            (t : R) * (q : R) ^ 4 * ((q : R) - 1),
            (t : R) * (q : R) ^ 3 * ((q : R) - 1) ^ 2 +
              (t : R) * (q : R) ^ 4 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 4],
          ![1, 0, 0, 0, 0, 0],
          ![0, 1, 0, 0, 0, 0],
          ![0, 0, 0, 1, 0, 0]]).map (Polynomial.C : R →+* Polynomial R) -
        (Polynomial.X : Polynomial R) • 1 =
      Matrix.of
        ![![C ((t : R) * (q : R) ^ 2 * (1 - (q : R))) - X,
            C ((t : R) * (q : R) ^ 3 * (1 - (q : R))),
            C ((t : R) * (q : R) ^ 4),
            C ((t : R) * (q : R) ^ 3 * ((q : R) - 1) * (1 - (q : R))),
            C ((t : R) * (q : R) ^ 4 * ((q : R) - 1)),
            C ((t : R) * (q : R) ^ 4 * (q : R) * ((q : R) - 1))],
          ![C (1 - (q : R) - (t : R) * (q : R) * ((q : R) - 1) ^ 2),
            C ((t : R) * (q : R) ^ 2 * ((q : R) - 1) * (1 - (q : R))) - X,
            C ((t : R) * (q : R) ^ 3 * ((q : R) - 1)),
            C (((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (1 - (q : R))),
            C (((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (q : R)),
            C ((t : R) * (q : R) ^ 3 * ((q : R) - 1) ^ 2 +
              ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3) * (q : R) *
                ((q : R) - 1))],
          ![C (-(t : R) * (q : R) * ((q : R) - 1) ^ 2),
            C ((t : R) * (q : R) ^ 2 * ((q : R) - 1) * (1 - (q : R)) + (1 - (q : R))),
            C ((t : R) * (q : R) ^ 3 * ((q : R) - 1)) - X,
            C (((t : R) * (q : R) ^ 3 * ((q : R) - 1) + (q : R)) * (1 - (q : R))),
            C ((t : R) * (q : R) ^ 4 * ((q : R) - 1)),
            C ((t : R) * (q : R) ^ 3 * ((q : R) - 1) ^ 2 +
              (t : R) * (q : R) ^ 4 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 4)],
          ![1, 0, 0, -X, 0, 0],
          ![0, 1, 0, 0, -X, 0],
          ![0, 0, 0, 1, 0, -X]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat_sub, det_sparse_six]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one]
  ring

/-- Evaluated LKB characteristic polynomial of `σ_1 σ_2 σ_3 ∈ B_4`:
`f_{σ_1 σ_2 σ_3}(w) = q^{12} t^3 + w^6 - q^4 t w^4 - q^8 t^2 w^2`. -/
theorem eval_lkbCharPoly_unknotFourPos (q t : Rˣ) (w : R) :
    (lkbCharPoly q t unknotFourPos).eval w =
      (q : R) ^ 12 * (t : R) ^ 3 + w ^ 6 -
        (q : R) ^ 4 * (t : R) * w ^ 4 - (q : R) ^ 8 * (t : R) ^ 2 * w ^ 2 := by
  simp [lkbCharPoly_unknotFourPos]

/-- Exact LKB characteristic polynomial of the 3-strand Hopf braid `σ_1^2 σ_2 ∈ B_3`:
`f_{σ_1^2 σ_2} = -q^9 t^3 - X^3 + q^3 t X^2 + q^6 t^2 X`. -/
theorem lkbCharPoly_hopfThreeBraid (q t : Rˣ) :
    lkbCharPoly q t hopfThreeBraid =
      -C ((q : R) ^ 9 * (t : R) ^ 3) - X ^ 3 +
        C ((q : R) ^ 3 * (t : R)) * X ^ 2 +
        C ((q : R) ^ 6 * (t : R) ^ 2) * X := by
  rw [hopfThreeBraid_def, lkbCharPoly_three_eq_det]
  have hrep :
      (lkbRepThree q t (sigma 0 ^ 2 * sigma 1) : Matrix (Fin 3) (Fin 3) R) =
        lkbMatrixThree (q : R) (t : R) 0 *
          (lkbMatrixThree (q : R) (t : R) 0 * lkbMatrixThree (q : R) (t : R) 1) := by
    rw [sq, mul_assoc, map_mul, map_mul, Units.val_mul, Units.val_mul, coe_lkbRepThree_sigma,
      coe_lkbRepThree_sigma]
  rw [hrep, lkbMatrixThree_sigma0_sq_mul_sigma1, det_map_C_sub_X_three_of]
  simp only [map_add, map_sub, map_mul, map_pow, map_one]
  ring

/-- Evaluated LKB characteristic polynomial of `σ_1^2 σ_2 ∈ B_3`:
`f_{σ_1^2 σ_2}(w) = -q^9 t^3 - w^3 + q^3 t w^2 + q^6 t^2 w`. -/
theorem eval_lkbCharPoly_hopfThreeBraid (q t : Rˣ) (w : R) :
    (lkbCharPoly q t hopfThreeBraid).eval w =
      -(q : R) ^ 9 * (t : R) ^ 3 - w ^ 3 +
        (q : R) ^ 3 * (t : R) * w ^ 2 + (q : R) ^ 6 * (t : R) ^ 2 * w := by
  simp [lkbCharPoly_hopfThreeBraid]

/-- Exact LKB characteristic polynomial of the 3-strand trefoil braid `σ_1^3 σ_2 ∈ B_3`:
`f_{σ_1^3 σ_2} = q^{12} t^4 - X^3`. -/
theorem lkbCharPoly_trefoilThreeBraid (q t : Rˣ) :
    lkbCharPoly q t trefoilThreeBraid = C ((q : R) ^ 12 * (t : R) ^ 4) - X ^ 3 := by
  rw [trefoilThreeBraid_def, lkbCharPoly_three_eq_det]
  have hp :
      (sigma (0 : Fin 2) : TauCeti.BraidGroup 3) ^ 3 *
          (sigma (1 : Fin 2) : TauCeti.BraidGroup 3) =
        sigma 0 * (sigma 0 ^ 2 * sigma 1) := by group
  have hrep :
      (lkbRepThree q t (sigma 0 ^ 3 * sigma 1) : Matrix (Fin 3) (Fin 3) R) =
        lkbMatrixThree (q : R) (t : R) 0 *
          (lkbMatrixThree (q : R) (t : R) 0 *
            (lkbMatrixThree (q : R) (t : R) 0 * lkbMatrixThree (q : R) (t : R) 1)) := by
    rw [hp, sq, mul_assoc (sigma 0), map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
      Units.val_mul, coe_lkbRepThree_sigma, coe_lkbRepThree_sigma]
  let m10 : R :=
    (t : R) * (q : R) * ((q : R) - 1) * ((t : R) * (q : R) ^ 2 * (1 - (q : R))) +
      (1 - (q : R)) * (1 - (q : R) - (t : R) * (q : R) * ((q : R) - 1) ^ 2) + (q : R)
  let m11 : R :=
    (t : R) * (q : R) * ((q : R) - 1) * ((t : R) * (q : R) ^ 3) +
      (1 - (q : R)) * ((t : R) * (q : R) ^ 2 * ((q : R) - 1))
  let m12 : R :=
    (t : R) * (q : R) * ((q : R) - 1) * ((t : R) * (q : R) ^ 3 * ((q : R) - 1)) +
      (1 - (q : R)) * ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3)
  have hprod :
      lkbMatrixThree (q : R) (t : R) 0 *
        (lkbMatrixThree (q : R) (t : R) 0 *
          (lkbMatrixThree (q : R) (t : R) 0 * lkbMatrixThree (q : R) (t : R) 1)) =
        Matrix.of
          ![![(t : R) ^ 3 * (q : R) ^ 6 * (1 - (q : R)),
              (t : R) ^ 3 * (q : R) ^ 7,
              (t : R) ^ 3 * (q : R) ^ 7 * ((q : R) - 1)],
            ![(t : R) * (q : R) * ((q : R) - 1) * ((t : R) ^ 2 * (q : R) ^ 4 * (1 - (q : R))) +
                (1 - (q : R)) * m10 +
                (q : R) * (1 - (q : R) - (t : R) * (q : R) * ((q : R) - 1) ^ 2),
              (t : R) * (q : R) * ((q : R) - 1) * ((t : R) ^ 2 * (q : R) ^ 5) +
                (1 - (q : R)) * m11 +
                (q : R) * ((t : R) * (q : R) ^ 2 * ((q : R) - 1)),
              (t : R) * (q : R) * ((q : R) - 1) * ((t : R) ^ 2 * (q : R) ^ 5 * ((q : R) - 1)) +
                (1 - (q : R)) * m12 +
                (q : R) * ((t : R) * (q : R) ^ 2 * ((q : R) - 1) ^ 2 + (t : R) * (q : R) ^ 3)],
            ![m10, m11, m12]] := by
    rw [lkbMatrixThree_sigma0_sq_mul_sigma1, lkbMatrixThree_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, m10, m11, m12] <;> ring
  rw [hrep, hprod, det_map_C_sub_X_three_of]
  simp only [m10, m11, m12, map_add, map_sub, map_mul, map_pow, map_one]
  ring

/-- Evaluated LKB characteristic polynomial of `σ_1^3 σ_2 ∈ B_3`:
`f_{σ_1^3 σ_2}(w) = q^{12} t^4 - w^3`. -/
theorem eval_lkbCharPoly_trefoilThreeBraid (q t : Rˣ) (w : R) :
    (lkbCharPoly q t trefoilThreeBraid).eval w =
      (q : R) ^ 12 * (t : R) ^ 4 - w ^ 3 := by
  simp [lkbCharPoly_trefoilThreeBraid]

end CharacteristicPolynomialFormulas

/-- Concrete non-degeneracy of the unknot polynomial set `F_U` over `ℚ`: at `(q, t) = (2, 3)`,
both `lkbCharPoly q t unknotThreePosPos` (degree `3`) and `lkbCharPoly q t unknotFourPos`
(degree `6`) lie in `lkbMarkovPolySet q t ⟨0, 1⟩` and have distinct degrees. -/
theorem natDegree_lkbCharPoly_unknotThreePosPos_ne_unknotFourPos :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let t : ℚˣ := Units.mk0 3 (by norm_num)
    lkbCharPoly q t unknotThreePosPos ∈ lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    lkbCharPoly q t unknotFourPos ∈ lkbMarkovPolySet q t ⟨0, 1⟩ ∧
    (lkbCharPoly q t unknotThreePosPos).natDegree = 3 ∧
    (lkbCharPoly q t unknotFourPos).natDegree = 6 ∧
    lkbCharPoly q t unknotThreePosPos ≠ lkbCharPoly q t unknotFourPos := by
  intro q t
  have hmem3 : lkbCharPoly q t unknotThreePosPos ∈ lkbMarkovPolySet q t ⟨0, 1⟩ := by
    rw [← (lkbMarkovPolySet_unknot_eq q t).1]
    exact mem_lkbMarkovPolySet_self q t unknotThreePosPos
  have hmem4 : lkbCharPoly q t unknotFourPos ∈ lkbMarkovPolySet q t ⟨0, 1⟩ := by
    rw [← (lkbMarkovPolySet_unknot_eq q t).2.2.2.2]
    exact mem_lkbMarkovPolySet_self q t unknotFourPos
  have hd3 : (lkbCharPoly q t unknotThreePosPos).natDegree = 3 := by
    rw [lkbCharPoly_unknotThreePosPos]; compute_degree!
  have hd4 : (lkbCharPoly q t unknotFourPos).natDegree = 6 := by
    rw [lkbCharPoly_unknotFourPos]; compute_degree!
  exact ⟨hmem3, hmem4, hd3, hd4, fun heq ↦ by have := congrArg Polynomial.natDegree heq; omega⟩

end ExplicitExamples

/-! ### 3. Temperley–Lieb Representation of the Singular Braid Monoid -/

section TemperleyLiebRepresentation

variable {R : Type*} [CommRing R]

/-- Loop parameter `δ(t) = -t^2 - t^{-2}` for the Temperley–Lieb algebra `TL_n` associated to a
unit parameter `t : Rˣ`. -/
def tlLoopParam (t : Rˣ) : R := -(t : R) ^ 2 - ((t⁻¹ : Rˣ) : R) ^ 2

/-- Definitional formula for `tlLoopParam`. -/
theorem tlLoopParam_def (t : Rˣ) : tlLoopParam t = -(t : R) ^ 2 - ((t⁻¹ : Rˣ) : R) ^ 2 := rfl

private theorem tlCrossing_sigma_eq (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    TauCeti.TemperleyLieb.crossing (tlLoopParam t) (t : R) ((t⁻¹ : Rˣ) : R) i =
      ((t⁻¹ : Rˣ) : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + (t : R) • 1 := by
  rw [TauCeti.TemperleyLieb.crossing_def, add_comm]

private theorem tlCrossing_sigmaInv_eq (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    TauCeti.TemperleyLieb.crossing (tlLoopParam t) ((t⁻¹ : Rˣ) : R) (t : R) i =
      (t : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + ((t⁻¹ : Rˣ) : R) • 1 := by
  rw [TauCeti.TemperleyLieb.crossing_def, add_comm]

private theorem tlCrossing_tau_eq (t : Rˣ) {n : ℕ} (a b : R) (i : Fin (n - 1)) :
    TauCeti.TemperleyLieb.crossing (tlLoopParam t) b a i =
      a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1 := by
  rw [TauCeti.TemperleyLieb.crossing_def, add_comm]

private theorem tlLoopParam_poly (t : Rˣ) :
    (t : R) ^ 2 + (t : R) * ((t⁻¹ : Rˣ) : R) * tlLoopParam t + ((t⁻¹ : Rˣ) : R) ^ 2 = 0 := by
  rw [Units.mul_inv, one_mul, tlLoopParam_def]; ring

/-- Invertible Temperley–Lieb crossing unit `t⁻¹ u_i + t · 1` with inverse `t u_i + t⁻¹ · 1`. -/
def tlCrossingUnit (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (TauCeti.TemperleyLieb R (tlLoopParam t) n)ˣ where
  val := ((t⁻¹ : Rˣ) : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + (t : R) • 1
  inv := (t : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + ((t⁻¹ : Rˣ) : R) • 1
  val_inv := by
    rw [← tlCrossing_sigma_eq, ← tlCrossing_sigmaInv_eq]
    exact TauCeti.TemperleyLieb.crossing_mul_crossing_swap_eq_one_of_polynomial
      (Units.mul_inv t) (tlLoopParam_poly t) i
  inv_val := by
    rw [← tlCrossing_sigma_eq, ← tlCrossing_sigmaInv_eq]
    exact TauCeti.TemperleyLieb.crossing_mul_crossing_swap_eq_one_of_polynomial
      (Units.inv_mul t) (by rw [Units.inv_mul, one_mul, tlLoopParam_def]; ring) i

/-- Underlying Temperley–Lieb element of `tlCrossingUnit t i`. -/
@[simp, grind =]
theorem val_tlCrossingUnit (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    ((tlCrossingUnit t i : (TauCeti.TemperleyLieb R (tlLoopParam t) n)ˣ) :
        TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      ((t⁻¹ : Rˣ) : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + (t : R) • 1 := rfl

/-- Underlying Temperley–Lieb element of `(tlCrossingUnit t i)⁻¹`. -/
@[simp, grind =]
theorem val_inv_tlCrossingUnit (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (((tlCrossingUnit t i)⁻¹ : (TauCeti.TemperleyLieb R (tlLoopParam t) n)ˣ) :
        TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      (t : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + ((t⁻¹ : Rˣ) : R) • 1 := rfl

theorem tlCrossingUnit_comm (t : Rˣ) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) := by
  rw [val_tlCrossingUnit, val_tlCrossingUnit, ← tlCrossing_sigma_eq, ← tlCrossing_sigma_eq]
  exact TauCeti.TemperleyLieb.crossing_mul_crossing_comm (t : R) ((t⁻¹ : Rˣ) : R)
    (t : R) ((t⁻¹ : Rˣ) : R) h

theorem tlCrossingUnit_braid (t : Rˣ) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) := by
  rw [val_tlCrossingUnit, val_tlCrossingUnit, ← tlCrossing_sigma_eq, ← tlCrossing_sigma_eq]
  exact TauCeti.TemperleyLieb.crossing_braid (by rw [tlLoopParam_poly t, mul_zero]) h

/-- Classical braid-group representation `B_n →* (TL_n(R, -t^2 - t^{-2}))ˣ` sending
`σ_i ↦ t⁻¹ u_i + t · 1`. -/
def tlBraidRep (t : Rˣ) {n : ℕ} :
    TauCeti.BraidGroup n →* (TauCeti.TemperleyLieb R (tlLoopParam t) n)ˣ :=
  TauCeti.BraidGroup.lift (tlCrossingUnit t)
    (fun h ↦ by exact Units.ext (tlCrossingUnit_comm t h))
    (fun h ↦ by exact Units.ext (tlCrossingUnit_braid t h))

/-- `tlBraidRep t` sends `sigma i` to `tlCrossingUnit t i`. -/
@[simp, grind =]
theorem tlBraidRep_sigma (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    tlBraidRep t (sigma i) = tlCrossingUnit t i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

private theorem tlCrossing_tau_comm (t : Rˣ) {n : ℕ} (a b : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) *
        (a • TauCeti.TemperleyLieb.e (tlLoopParam t) j + b • 1) =
      (a • TauCeti.TemperleyLieb.e (tlLoopParam t) j + b • 1) *
        (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) := by
  rw [← tlCrossing_tau_eq, ← tlCrossing_tau_eq]
  exact TauCeti.TemperleyLieb.crossing_mul_crossing_comm b a b a h

private theorem tlCrossing_tau_sigma_comm (t : Rˣ) {n : ℕ} (a b : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) := by
  rw [val_tlCrossingUnit, ← tlCrossing_sigma_eq, ← tlCrossing_tau_eq]
  exact TauCeti.TemperleyLieb.crossing_mul_crossing_comm b a (t : R) ((t⁻¹ : Rˣ) : R) h

private theorem tlCrossing_tau_sigma_self (t : Rˣ) {n : ℕ} (a b : R) (i : Fin (n - 1)) :
    (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) *
        (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) =
      (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) := by
  rw [val_tlCrossingUnit, ← tlCrossing_sigma_eq, ← tlCrossing_tau_eq,
    TauCeti.TemperleyLieb.crossing_mul_crossing, TauCeti.TemperleyLieb.crossing_mul_crossing,
    TauCeti.TemperleyLieb.e_mul_self]
  module

private theorem tlCrossing_sigma_sigma_tau (t : Rˣ) {n : ℕ} (a b : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1) =
      (a • TauCeti.TemperleyLieb.e (tlLoopParam t) j + b • 1) *
        (tlCrossingUnit t i : TauCeti.TemperleyLieb R (tlLoopParam t) n) *
        (tlCrossingUnit t j : TauCeti.TemperleyLieb R (tlLoopParam t) n) := by
  rw [val_tlCrossingUnit, val_tlCrossingUnit, ← tlCrossing_sigma_eq, ← tlCrossing_sigma_eq,
    ← tlCrossing_tau_eq, ← tlCrossing_tau_eq]
  have h1 := TauCeti.TemperleyLieb.e_mul_e_mul_e (R := R) (δ := tlLoopParam t) h
  have h2 := TauCeti.TemperleyLieb.e_mul_e_mul_e (R := R) (δ := tlLoopParam t) h.symm
  have hti : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  have hzero :
      (t : R) * (t : R) * a + ((t⁻¹ : Rˣ) : R) * (t : R) * a * tlLoopParam t +
        ((t⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R) * a = 0 := by
    calc _ = a * ((t : R) ^ 2 + ((t : R) * ((t⁻¹ : Rˣ) : R)) * tlLoopParam t +
          ((t⁻¹ : Rˣ) : R) ^ 2) := by ring
      _ = 0 := by rw [hti, one_mul, tlLoopParam_def]; ring
  have hlhs :
      TauCeti.TemperleyLieb.crossing (tlLoopParam t) (t : R) ((t⁻¹ : Rˣ) : R) i *
        TauCeti.TemperleyLieb.crossing (tlLoopParam t) (t : R) ((t⁻¹ : Rˣ) : R) j *
        TauCeti.TemperleyLieb.crossing (tlLoopParam t) b a i =
      ((t : R) ^ 2 * b) • 1 +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * b) • TauCeti.TemperleyLieb.e (tlLoopParam t) i +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * b) • TauCeti.TemperleyLieb.e (tlLoopParam t) j +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * a) •
          (TauCeti.TemperleyLieb.e (tlLoopParam t) j *
            TauCeti.TemperleyLieb.e (tlLoopParam t) i) +
        (((t⁻¹ : Rˣ) : R) ^ 2 * b) •
          (TauCeti.TemperleyLieb.e (tlLoopParam t) i *
            TauCeti.TemperleyLieb.e (tlLoopParam t) j) := by
    rw [TauCeti.TemperleyLieb.crossing_mul_crossing, TauCeti.TemperleyLieb.crossing_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      h1, TauCeti.TemperleyLieb.e_mul_self]
    match_scalars
    · ring
    · ring
    · linear_combination hzero
    · ring
    · ring
  have hrhs :
      TauCeti.TemperleyLieb.crossing (tlLoopParam t) b a j *
        TauCeti.TemperleyLieb.crossing (tlLoopParam t) (t : R) ((t⁻¹ : Rˣ) : R) i *
        TauCeti.TemperleyLieb.crossing (tlLoopParam t) (t : R) ((t⁻¹ : Rˣ) : R) j =
      ((t : R) ^ 2 * b) • 1 +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * b) • TauCeti.TemperleyLieb.e (tlLoopParam t) i +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * b) • TauCeti.TemperleyLieb.e (tlLoopParam t) j +
        ((t : R) * ((t⁻¹ : Rˣ) : R) * a) •
          (TauCeti.TemperleyLieb.e (tlLoopParam t) j *
            TauCeti.TemperleyLieb.e (tlLoopParam t) i) +
        (((t⁻¹ : Rˣ) : R) ^ 2 * b) •
          (TauCeti.TemperleyLieb.e (tlLoopParam t) i *
            TauCeti.TemperleyLieb.e (tlLoopParam t) j) := by
    rw [TauCeti.TemperleyLieb.crossing_mul_crossing, TauCeti.TemperleyLieb.crossing_def]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      h2, TauCeti.TemperleyLieb.e_mul_self]
    match_scalars
    · ring
    · ring
    · linear_combination hzero
    · ring
    · ring
  rw [hlhs, hrhs]

/-- Representation `ρ_{a, b} : SM_n →* TL_n(R, -t^2 - t^{-2})` of the singular braid monoid into
the Temperley–Lieb algebra sending `σ_i ↦ t⁻¹ u_i + t · 1`, `σ_i⁻¹ ↦ t u_i + t⁻¹ · 1`, and
`τ_i ↦ a u_i + b · 1`. -/
def tlSingularRep (t : Rˣ) {n : ℕ} (a b : R) :
    SingularBraidMonoid n →* TauCeti.TemperleyLieb R (tlLoopParam t) n :=
  SingularBraidMonoid.liftOfUnits
    (tlCrossingUnit t)
    (fun i ↦ a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1)
    (fun h ↦ by exact tlCrossingUnit_comm t h)
    (fun h ↦ by exact tlCrossingUnit_braid t h)
    (fun h ↦ by exact tlCrossing_tau_comm t a b h)
    (fun h ↦ by exact tlCrossing_tau_sigma_comm t a b h)
    (fun i ↦ by exact tlCrossing_tau_sigma_self t a b i)
    (fun h ↦ by exact tlCrossing_sigma_sigma_tau t a b h)

/-- `tlSingularRep t a b` maps `sigma i` to `t⁻¹ u_i + t · 1`. -/
@[simp, grind =]
theorem tlSingularRep_sigma (t : Rˣ) {n : ℕ} (a b : R) (i : Fin (n - 1)) :
    tlSingularRep t a b (SingularBraidMonoid.sigma i) =
      ((t⁻¹ : Rˣ) : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + (t : R) • 1 := by
  simp [tlSingularRep]

/-- `tlSingularRep t a b` maps `sigmaInv i` to `t u_i + t⁻¹ · 1`. -/
@[simp, grind =]
theorem tlSingularRep_sigmaInv (t : Rˣ) {n : ℕ} (a b : R) (i : Fin (n - 1)) :
    tlSingularRep t a b (SingularBraidMonoid.sigmaInv i) =
      (t : R) • TauCeti.TemperleyLieb.e (tlLoopParam t) i + ((t⁻¹ : Rˣ) : R) • 1 := by
  simp [tlSingularRep]

/-- `tlSingularRep t a b` maps `tau i` to `a u_i + b · 1`. -/
@[simp, grind =]
theorem tlSingularRep_tau (t : Rˣ) {n : ℕ} (a b : R) (i : Fin (n - 1)) :
    tlSingularRep t a b (SingularBraidMonoid.tau i) =
      a • TauCeti.TemperleyLieb.e (tlLoopParam t) i + b • 1 := by
  simp [tlSingularRep]

/-- `tlSingularRep t a b` extends the classical Temperley–Lieb braid representation
`tlBraidRep t`. -/
theorem isBraidRepExtension_tlSingularRep (t : Rˣ) {n : ℕ} (a b : R) :
    IsBraidRepExtension (tlBraidRep t (n := n)) (tlSingularRep t a b) := by
  rw [isBraidRepExtension_iff_sigma]
  intro i
  simp

/-- Non-degeneracy on `n = 2` strands: over any commutative ring `R`, the assignment
`(a, b) ↦ tlSingularRep t a b` on `SingularBraidMonoid 2` is injective (and hence separates all
distinct parameter pairs `(a, b)` over any `[Nontrivial R]`). -/
theorem tlSingularRep_two_injective (t : Rˣ) :
    Function.Injective (fun p : R × R ↦ tlSingularRep t (n := 2) p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hrep
  have htau :
      tlSingularRep t (n := 2) a₁ b₁ (SingularBraidMonoid.tau 0) =
        tlSingularRep t (n := 2) a₂ b₂ (SingularBraidMonoid.tau 0) :=
    DFunLike.congr_fun hrep (SingularBraidMonoid.tau 0)
  rw [tlSingularRep_tau, tlSingularRep_tau] at htau
  have hb : b₁ = b₂ := by
    have haug := congrArg (TauCeti.TemperleyLieb.aug (R := R) (δ := tlLoopParam t) (n := 2)) htau
    simpa [Algebra.smul_def] using haug
  subst hb
  have ha : a₁ = a₂ := by
    have hmat :=
      congrArg
        (fun x ↦ TauCeti.TemperleyLieb.twoStrandRep (tlLoopParam t) x 1 0)
        (add_right_cancel htau)
    simpa using hmat
  subst ha
  rfl

/-- Concrete separation witness on `n = 2` strands over any `[Nontrivial R]`: the singular
generator `tau 0` acts non-trivially (`tlSingularRep t 1 0 (tau 0) ≠ 0` and
`tlSingularRep t 1 0 (tau 0) ≠ 1`). -/
theorem tlSingularRep_two_tau_ne [Nontrivial R] (t : Rˣ) :
    tlSingularRep t (n := 2) 1 0 (SingularBraidMonoid.tau 0) ≠ 0 ∧
    tlSingularRep t (n := 2) 1 0 (SingularBraidMonoid.tau 0) ≠ 1 := by
  rw [tlSingularRep_tau, one_smul, zero_smul, add_zero]
  refine ⟨TauCeti.TemperleyLieb.e_ne_zero_two 0, fun h1 ↦ ?_⟩
  have haug := congrArg (TauCeti.TemperleyLieb.aug (R := R) (δ := tlLoopParam t) (n := 2)) h1
  simp at haug

end TemperleyLiebRepresentation

end Papers.arxiv_2403_00516
