module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "Specht
   property for the graded identities of the pair $(M_2(D), sl_2(D))$", arXiv:2402.13982,
   https://arxiv.org/abs/2402.13982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.Defs.FreePoly
public import PaperLib.Algebra.Superalgebra.Involution
public import Mathlib.Algebra.Lie.Classical
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import PaperLib.Algebra.PolynomialIdentity.Graded

/-!
# Graded Weak Identities of $(M_2(D), sl_2(D))$

Formalization of $\mathbb{Z}_2$-graded pairs, weak graded polynomial identities, graded weak
$T$-ideals (including Erratum #2), quotient reciprocity, and the pair $(M_2(D), sl_2(D))$ with its
basic identities.

## Main declarations

- `GradedPair.yVar`, `GradedPair.zVar`, `GradedPair.wordParity`, `GradedPair.freeGrading`,
  `GradedPair.instGradedAlgebraFreeGrading`, `GradedPair.freeLieSubalgebra`,
  `GradedPair.IsHomogeneousLieSubalgebra`, `GradedPair.instIsHomogeneousLieSubalgebraFree`.
- `GradedPair.GradedPairHom`, `GradedPair.IsGradedWeakValuation`, `GradedPair.liftGradedPairHom`,
  `GradedPair.SatisfiesWeakPoly`, `GradedPair.weakId`, `GradedPair.weakId_isHomogeneous`,
  `GradedPair.weakId_map_mem`, `GradedPair.IsGradedWeakTIdeal`,
  `GradedPair.gradedWeakTIdealSpan`, `GradedPair.gradedWeakTIdealSpan_eq_span`,
  `GradedPair.gradedWeakTIdealSpan_eq_span_of_homogeneous`.
- `GradedPair.IsWeakTIdealNaive`, `GradedPair.weakTIdealSpanNaive`,
  `GradedPair.erratumTwoCounterexample`,
  `GradedPair.not_isHomogeneous_weakTIdealSpanNaive_zmod2`,
  `GradedPair.weakTIdealSpanNaive_ne_gradedWeakTIdealSpan_zmod2`,
  `GradedPair.weakTIdealSpanNaive_ne_weakId_zmod2`,
  `GradedPair.not_isHomogeneous_weakTIdealSpanNaive_int`,
  `GradedPair.weakTIdealSpanNaive_ne_gradedWeakTIdealSpan_int`,
  `GradedPair.weakTIdealSpanNaive_ne_weakId_int`.
- `GradedPair.quotientLieSubalgebra`, `GradedPair.isHomogeneousLieSubalgebra_quotient`,
  `GradedPair.weakId_quotient_eq`, `GradedPair.relFreeQuotientLift`,
  `GradedPair.IsWeakConsequence`, `GradedPair.WeakIdentityEquiv`.
- `GradedPair.instIsHomogeneousLieSubalgebraCheckerboardSl`, `GradedPair.commutatorYY`,
  `GradedPair.tripleZZZ`, `GradedPair.antiCommYZ`, `GradedPair.basisGenerators`,
  `GradedPair.basisIdeal`, `GradedPair.commutatorYY_mem_weakId_sl2`,
  `GradedPair.tripleZZZ_mem_weakId_sl2`, `GradedPair.antiCommYZ_mem_weakId_sl2`,
  `GradedPair.basisIdeal_le_weakId_sl2`, `GradedPair.yVar_zero_notMem_weakId_sl2`.

## Source correspondence

- `main.tex` lines 65–76: free $\mathbb{Z}_2$-graded pair, weak
  identities, weak $T$-ideals, quotient reciprocity, relative freeness, weak-identity equivalence,
  and the graded pair $(M_2(D), sl_2(D))$.
- `main.tex` `\label{basicids}` (lines 129–145): basic identities.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2402_13982

namespace GradedPair

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma proj_eq_of_add {D M : Type*} [Semiring D] [AddCommMonoid M] [Module D M]
    (ℳ : ZMod 2 → Submodule D M) [DirectSum.Decomposition ℳ] {x x₀ x₁ : M}
    (hx₀ : x₀ ∈ ℳ 0) (hx₁ : x₁ ∈ ℳ 1) (hsum : x = x₀ + x₁) (d : ZMod 2) :
    Superalgebra.proj ℳ d x = if d = 0 then x₀ else x₁ := by
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;> rw [hsum, map_add]
  · rw [Superalgebra.proj_of_mem_same _ hx₀,
      Superalgebra.proj_of_mem_ne _ hx₁ (by decide : (1 : ZMod 2) ≠ 0), add_zero]; rfl
  · rw [Superalgebra.proj_of_mem_ne _ hx₀ (by decide : (0 : ZMod 2) ≠ 1),
      Superalgebra.proj_of_mem_same _ hx₁, zero_add]; simp

private lemma proj_mul {D A : Type*} [CommSemiring D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) [GradedAlgebra 𝒜] (d : ZMod 2) (a b : A) :
    Superalgebra.proj 𝒜 d (a * b) =
      if d = 0 then Superalgebra.proj 𝒜 0 a * Superalgebra.proj 𝒜 0 b +
          Superalgebra.proj 𝒜 1 a * Superalgebra.proj 𝒜 1 b
      else Superalgebra.proj 𝒜 0 a * Superalgebra.proj 𝒜 1 b +
          Superalgebra.proj 𝒜 1 a * Superalgebra.proj 𝒜 0 b := by
  have ha0 := Superalgebra.proj_mem 𝒜 0 a; have ha1 := Superalgebra.proj_mem 𝒜 1 a
  have hb0 := Superalgebra.proj_mem 𝒜 0 b; have hb1 := Superalgebra.proj_mem 𝒜 1 b
  have h0 := (𝒜 0).add_mem (zero_add (0 : ZMod 2) ▸ SetLike.GradedMul.mul_mem ha0 hb0)
    (zmod2_one_add_one ▸ SetLike.GradedMul.mul_mem ha1 hb1)
  have h1 := (𝒜 1).add_mem (zero_add (1 : ZMod 2) ▸ SetLike.GradedMul.mul_mem ha0 hb1)
    (add_zero (1 : ZMod 2) ▸ SetLike.GradedMul.mul_mem ha1 hb0)
  have hsum : a * b =
      (Superalgebra.proj 𝒜 0 a * Superalgebra.proj 𝒜 0 b +
        Superalgebra.proj 𝒜 1 a * Superalgebra.proj 𝒜 1 b) +
      (Superalgebra.proj 𝒜 0 a * Superalgebra.proj 𝒜 1 b +
        Superalgebra.proj 𝒜 1 a * Superalgebra.proj 𝒜 0 b) := by
    conv_lhs =>
      rw [← Superalgebra.proj_zero_add_proj_one 𝒜 a, ← Superalgebra.proj_zero_add_proj_one 𝒜 b]
    rw [add_mul, mul_add, mul_add]; abel
  exact proj_eq_of_add 𝒜 h0 h1 hsum d

/-! ### 1. Free $\mathbb{Z}_2$-graded associative algebra and Lie subalgebra -/

section FreeGrading

/-- Even generator $y_i$ (index `Sum.inl i`) in `FreeAlgebra D (ℕ ⊕ ℕ)`. -/
def yVar (D : Type*) [CommSemiring D] (i : ℕ) : FreeAlgebra D (ℕ ⊕ ℕ) :=
  FreeAlgebra.ι D (Sum.inl i)
/-- Odd generator $z_i$ (index `Sum.inr i`) in `FreeAlgebra D (ℕ ⊕ ℕ)`. -/
def zVar (D : Type*) [CommSemiring D] (i : ℕ) : FreeAlgebra D (ℕ ⊕ ℕ) :=
  FreeAlgebra.ι D (Sum.inr i)
/-- Definitional unfolding of `GradedPair.yVar`. -/
theorem yVar_def (D : Type*) [CommSemiring D] (i : ℕ) :
    yVar D i = FreeAlgebra.ι D (Sum.inl i) := rfl
/-- Definitional unfolding of `GradedPair.zVar`. -/
theorem zVar_def (D : Type*) [CommSemiring D] (i : ℕ) :
    zVar D i = FreeAlgebra.ι D (Sum.inr i) := rfl
/-- Evaluating `FreeAlgebra.lift D v` on `yVar D i` yields `v (Sum.inl i)`. -/
@[simp, grind =] theorem lift_yVar {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]
    (v : ℕ ⊕ ℕ → A) (i : ℕ) : FreeAlgebra.lift D v (yVar D i) = v (Sum.inl i) := by simp [yVar]
/-- Evaluating `FreeAlgebra.lift D v` on `zVar D i` yields `v (Sum.inr i)`. -/
@[simp, grind =] theorem lift_zVar {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]
    (v : ℕ ⊕ ℕ → A) (i : ℕ) : FreeAlgebra.lift D v (zVar D i) = v (Sum.inr i) := by simp [zVar]

/-- The $\mathbb{Z}_2$-parity of a word in `FreeMonoid (ℕ ⊕ ℕ)` (`0` on `inl`, `1` on `inr`). -/
def wordParity : FreeMonoid (ℕ ⊕ ℕ) → ZMod 2 :=
  Multiplicative.toAdd ∘ FreeMonoid.lift (Sum.elim (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd 1))
/-- Definitional unfolding of `GradedPair.wordParity`. -/
theorem wordParity_def : wordParity = Multiplicative.toAdd ∘
    FreeMonoid.lift (Sum.elim (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd 1)) := rfl
/-- The empty word has parity `0`. -/
@[simp, grind =] theorem wordParity_one : wordParity 1 = 0 := by simp [wordParity]
/-- A single-letter word has parity `0` on `Sum.inl _` and `1` on `Sum.inr _`. -/
@[grind =] theorem wordParity_of (x : ℕ ⊕ ℕ) :
    wordParity (FreeMonoid.of x) = Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ 1) x := by
  cases x <;> rfl
/-- An even generator word `FreeMonoid.of (Sum.inl i)` has parity `0`. -/
@[simp, grind =] theorem wordParity_of_inl (i : ℕ) : wordParity (FreeMonoid.of (Sum.inl i)) = 0 :=
  rfl
/-- An odd generator word `FreeMonoid.of (Sum.inr i)` has parity `1`. -/
@[simp, grind =] theorem wordParity_of_inr (i : ℕ) : wordParity (FreeMonoid.of (Sum.inr i)) = 1 :=
  rfl
/-- Word parity is additive with respect to word concatenation. -/
@[simp, grind =] theorem wordParity_mul (u v : FreeMonoid (ℕ ⊕ ℕ)) :
    wordParity (u * v) = wordParity u + wordParity v := by simp [wordParity, map_mul]
/-- The parity of `FreeMonoid.ofList l` is the sum of generator parities along `l`. -/
@[simp, grind =] theorem wordParity_ofList (l : List (ℕ ⊕ ℕ)) : wordParity (FreeMonoid.ofList l) =
    (l.map (Sum.elim (fun _ ↦ (0 : ZMod 2)) (fun _ ↦ 1))).sum := by
  induction l with
  | nil => simp [FreeMonoid.ofList_nil]
  | cons x xs ih => simp [FreeMonoid.ofList_cons, wordParity_of, ih]

variable (D : Type*) [CommSemiring D]

/-- The internal `ZMod 2`-grading on `FreeAlgebra D (ℕ ⊕ ℕ)` with `yVar` even and `zVar` odd. -/
def freeGrading (d : ZMod 2) : Submodule D (FreeAlgebra D (ℕ ⊕ ℕ)) where
  carrier := {f | ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → wordParity w = d}
  zero_mem' w hw := absurd (FreeAlgebra.wordCoeff_zero w) hw
  add_mem' {a b} ha hb w hw := by
    rw [FreeAlgebra.wordCoeff_add] at hw
    by_cases hwa : FreeAlgebra.wordCoeff a w = 0
    · exact hb w (fun hwb ↦ hw (by rw [hwa, hwb, add_zero]))
    · exact ha w hwa
  smul_mem' _ {a} ha w hw := by
    rw [FreeAlgebra.wordCoeff_smul, smul_eq_mul] at hw
    exact ha w (fun hwa ↦ hw (by rw [hwa, mul_zero]))

/-- Carrier characterization of `GradedPair.freeGrading`. -/
theorem freeGrading_def (d : ZMod 2) : (freeGrading D d : Set (FreeAlgebra D (ℕ ⊕ ℕ))) =
    {f | ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → wordParity w = d} := rfl

variable {D} in
/-- Membership characterization of `GradedPair.freeGrading`. -/
@[grind =] theorem mem_freeGrading_iff {d : ZMod 2} {f : FreeAlgebra D (ℕ ⊕ ℕ)} :
    f ∈ freeGrading D d ↔
      ∀ w : FreeMonoid (ℕ ⊕ ℕ), FreeAlgebra.wordCoeff f w ≠ 0 → wordParity w = d := Iff.rfl

/-- Every even generator `yVar D i` belongs to `freeGrading D 0`. -/
@[simp] theorem yVar_mem_freeGrading (i : ℕ) : yVar D i ∈ freeGrading D 0 := fun w hw ↦ by
  rw [yVar_def, FreeAlgebra.wordCoeff_ι] at hw
  have hwl : w.toList = [Sum.inl i] := by by_contra hne; simp [hne] at hw
  rw [show w = FreeMonoid.of (Sum.inl i) from FreeMonoid.ext (by simpa using hwl),
    wordParity_of_inl]

/-- Every odd generator `zVar D i` belongs to `freeGrading D 1`. -/
@[simp] theorem zVar_mem_freeGrading (i : ℕ) : zVar D i ∈ freeGrading D 1 := fun w hw ↦ by
  rw [zVar_def, FreeAlgebra.wordCoeff_ι] at hw
  have hwl : w.toList = [Sum.inr i] := by by_contra hne; simp [hne] at hw
  rw [show w = FreeMonoid.of (Sum.inr i) from FreeMonoid.ext (by simpa using hwl),
    wordParity_of_inr]

/-- Multiplicative grading instance `SetLike.GradedMonoid (freeGrading D)`. -/
instance instSetLikeGradedMonoidFreeGrading : SetLike.GradedMonoid (freeGrading D) where
  one_mem w hw := by
    rw [FreeAlgebra.wordCoeff_one] at hw
    have hwl : w.toList = [] := by by_contra hne; simp [hne] at hw
    rw [show w = 1 from FreeMonoid.ext (by simpa using hwl), wordParity_one]
  mul_mem i j a b ha hb w hw := by
    classical
    rw [FreeAlgebra.wordCoeff_def, map_mul FreeAlgebra.equivMonoidAlgebraFreeMonoid a b,
      MonoidAlgebra.coeff_mul, Finsupp.sum] at hw
    obtain ⟨u, hu_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.sum] at hsum_ne
    obtain ⟨v, hv_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have huv : u * v = w := by by_contra hne; simp [hne] at hterm_ne
    rw [← huv, wordParity_mul,
      ha u (by simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hu_mem),
      hb v (by simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hv_mem)]

/-- Every generator word `(l.map (FreeAlgebra.ι D)).prod` is homogeneous of parity
`wordParity (FreeMonoid.ofList l)`. -/
theorem list_prod_map_ι_mem_freeGrading (l : List (ℕ ⊕ ℕ)) :
    (l.map (FreeAlgebra.ι D)).prod ∈ freeGrading D (wordParity (FreeMonoid.ofList l)) := by
  induction l with
  | nil => simpa [FreeMonoid.ofList_nil] using SetLike.one_mem_graded (freeGrading D)
  | cons x xs ih =>
    have hx : FreeAlgebra.ι D x ∈ freeGrading D (wordParity (FreeMonoid.of x)) := by
      cases x with
      | inl i => exact yVar_mem_freeGrading D i
      | inr i => exact zVar_mem_freeGrading D i
    rw [List.map_cons, List.prod_cons, FreeMonoid.ofList_cons, wordParity_mul]
    exact SetLike.GradedMul.mul_mem hx ih

/-- Internal `ZMod 2`-graded algebra structure on `FreeAlgebra D (ℕ ⊕ ℕ)` for `freeGrading D`. -/
instance instGradedAlgebraFreeGrading : GradedAlgebra (freeGrading D) :=
  let liftHom : FreeAlgebra D (ℕ ⊕ ℕ) →ₐ[D] ⨁ d : ZMod 2, freeGrading D d :=
    FreeAlgebra.lift D (Sum.elim
      (fun i ↦ DirectSum.of (fun d ↦ freeGrading D d) 0 ⟨yVar D i, yVar_mem_freeGrading D i⟩)
      (fun i ↦ DirectSum.of (fun d ↦ freeGrading D d) 1 ⟨zVar D i, zVar_mem_freeGrading D i⟩))
  GradedAlgebra.ofAlgHom (freeGrading D) liftHom
    (FreeAlgebra.hom_ext <| funext fun x ↦ by
      cases x <;> simp [liftHom, yVar_def, zVar_def])
    (fun d ⟨f, hf⟩ ↦ by
      classical
      have hlift (l : List (ℕ ⊕ ℕ)) : liftHom ((l.map (FreeAlgebra.ι D)).prod) =
          DirectSum.of (fun e ↦ freeGrading D e) (wordParity (FreeMonoid.ofList l))
            ⟨(l.map (FreeAlgebra.ι D)).prod, list_prod_map_ι_mem_freeGrading D l⟩ := by
        induction l with
        | nil => simp only [List.map_nil, List.prod_nil, map_one, FreeMonoid.ofList_nil]; rfl
        | cons x xs ih =>
          conv_lhs => rw [List.map_cons, List.prod_cons, map_mul, ih]
          change FreeAlgebra.lift D _ (FreeAlgebra.ι D x) * _ = _
          rw [FreeAlgebra.lift_ι_apply]
          cases x with
          | inl i =>
            have hdeg : (0 : ZMod 2) + wordParity (FreeMonoid.ofList xs) =
                wordParity (FreeMonoid.ofList (Sum.inl i :: xs)) := by
              rw [FreeMonoid.ofList_cons, wordParity_mul, wordParity_of_inl]
            rw [Sum.elim_inl, DirectSum.of_mul_of]
            exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)
          | inr i =>
            have hdeg : (1 : ZMod 2) + wordParity (FreeMonoid.ofList xs) =
                wordParity (FreeMonoid.ofList (Sum.inr i :: xs)) := by
              rw [FreeMonoid.ofList_cons, wordParity_mul, wordParity_of_inr]
            rw [Sum.elim_inr, DirectSum.of_mul_of]
            exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hdeg rfl)
      dsimp only
      conv_lhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
      rw [map_sum]
      let supp := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
      have hdeg (w : FreeMonoid (ℕ ⊕ ℕ)) (hw : w ∈ supp) :
          wordParity (FreeMonoid.ofList w.toList) = d := by
        rw [FreeMonoid.ofList_toList]
        exact hf w (by simpa [supp, FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw)
      let term (w : FreeMonoid (ℕ ⊕ ℕ)) : freeGrading D d :=
        if hw : w ∈ supp then
          ⟨FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι D)).prod,
            Submodule.smul_mem _ _ (hdeg w hw ▸ list_prod_map_ι_mem_freeGrading D w.toList)⟩
        else 0
      have hterm w (hw : w ∈ supp) :
          liftHom (FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι D)).prod) =
            DirectSum.of (fun h ↦ freeGrading D h) d (term w) := by
        rw [map_smul, hlift, ← DirectSum.of_smul D (wordParity (FreeMonoid.ofList w.toList))]
        simp only [term, hw, ↓reduceDIte]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (hdeg w hw) rfl)
      rw [Finset.sum_congr rfl hterm, ← map_sum]
      refine congrArg _ (Subtype.ext ?_); rw [Submodule.coe_sum]
      exact (Finset.sum_congr rfl fun w hw ↦ by simp only [term, hw, ↓reduceDIte]).trans
        (FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f).symm)

end FreeGrading

section FreeLieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The free Lie subalgebra generated by `Set.range (FreeAlgebra.ι D)`. -/
def freeLieSubalgebra (D : Type*) [CommRing D] : LieSubalgebra D (FreeAlgebra D (ℕ ⊕ ℕ)) :=
  LieSubalgebra.lieSpan D (FreeAlgebra D (ℕ ⊕ ℕ)) (Set.range (FreeAlgebra.ι D))
/-- Definitional unfolding of `GradedPair.freeLieSubalgebra`. -/
theorem freeLieSubalgebra_def (D : Type*) [CommRing D] : freeLieSubalgebra D =
    LieSubalgebra.lieSpan D (FreeAlgebra D (ℕ ⊕ ℕ)) (Set.range (FreeAlgebra.ι D)) := rfl
/-- Every even generator `yVar D i` lies in `freeLieSubalgebra D`. -/
@[simp] theorem yVar_mem_freeLieSubalgebra (D : Type*) [CommRing D] (i : ℕ) :
    yVar D i ∈ freeLieSubalgebra D := LieSubalgebra.subset_lieSpan ⟨Sum.inl i, rfl⟩
/-- Every odd generator `zVar D i` lies in `freeLieSubalgebra D`. -/
@[simp] theorem zVar_mem_freeLieSubalgebra (D : Type*) [CommRing D] (i : ℕ) :
    zVar D i ∈ freeLieSubalgebra D := LieSubalgebra.subset_lieSpan ⟨Sum.inr i, rfl⟩

/-- A Lie subalgebra `L ⊆ A` of a `ZMod 2`-graded `D`-algebra `𝒜` is homogeneous if it is closed
under `Superalgebra.proj 𝒜 d`. -/
class IsHomogeneousLieSubalgebra {D A : Type*} [CommRing D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) [DirectSum.Decomposition 𝒜] (L : LieSubalgebra D A) : Prop where
  /-- Every homogeneous projection of an element of `L` remains in `L`. -/
  proj_mem : ∀ d x, x ∈ L → Superalgebra.proj 𝒜 d x ∈ L

/-- Characterization of `IsHomogeneousLieSubalgebra 𝒜 L`. -/
theorem isHomogeneousLieSubalgebra_iff {D A : Type*} [CommRing D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) [DirectSum.Decomposition 𝒜] (L : LieSubalgebra D A) :
    IsHomogeneousLieSubalgebra 𝒜 L ↔ ∀ d x, x ∈ L → Superalgebra.proj 𝒜 d x ∈ L :=
  ⟨fun h ↦ h.proj_mem, fun h ↦ ⟨h⟩⟩

/-- An element `x` lies in a homogeneous Lie subalgebra `L` iff all `Superalgebra.proj 𝒜 d x`
lie in `L`. -/
theorem IsHomogeneousLieSubalgebra.mem_iff_proj_mem {D A : Type*} [CommRing D] [Ring A]
    [Algebra D A] (𝒜 : ZMod 2 → Submodule D A) [DirectSum.Decomposition 𝒜]
    (L : LieSubalgebra D A) [hL : IsHomogeneousLieSubalgebra 𝒜 L] {x : A} :
    x ∈ L ↔ ∀ d : ZMod 2, Superalgebra.proj 𝒜 d x ∈ L := by
  refine ⟨fun hx d ↦ hL.proj_mem d x hx, fun h ↦ ?_⟩
  rw [← Superalgebra.proj_zero_add_proj_one 𝒜 x]; exact L.add_mem (h 0) (h 1)

private lemma proj_lie {D A : Type*} [CommRing D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) [GradedAlgebra 𝒜] (d : ZMod 2) (a b : A) :
    Superalgebra.proj 𝒜 d ⁅a, b⁆ =
      if d = 0 then
        ⁅Superalgebra.proj 𝒜 0 a, Superalgebra.proj 𝒜 0 b⁆ +
          ⁅Superalgebra.proj 𝒜 1 a, Superalgebra.proj 𝒜 1 b⁆
      else
        ⁅Superalgebra.proj 𝒜 0 a, Superalgebra.proj 𝒜 1 b⁆ +
          ⁅Superalgebra.proj 𝒜 1 a, Superalgebra.proj 𝒜 0 b⁆ := by
  change Superalgebra.proj 𝒜 d (a * b - b * a) = _
  rw [map_sub, proj_mul, proj_mul]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;>
    · simp only [↓reduceIte, one_ne_zero]; change _ = (_ - _) + (_ - _); abel

/-- The free Lie subalgebra `freeLieSubalgebra D` is homogeneous for `freeGrading D`. -/
instance instIsHomogeneousLieSubalgebraFree (D : Type*) [CommRing D] :
    IsHomogeneousLieSubalgebra (freeGrading D) (freeLieSubalgebra D) where
  proj_mem d x hx := by
    have hproj : ∀ y ∈ freeLieSubalgebra D,
        ∀ e : ZMod 2, Superalgebra.proj (freeGrading D) e y ∈ freeLieSubalgebra D := by
      intro y hy
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem _ hu =>
        rcases hu with ⟨t, rfl⟩; intro e; cases t with
        | inl i =>
          rcases Superalgebra.eq_zero_or_eq_one e with rfl | rfl
          · exact Superalgebra.proj_of_mem_same _ (yVar_mem_freeGrading D i) ▸
              yVar_mem_freeLieSubalgebra D i
          · exact Superalgebra.proj_of_mem_ne _ (yVar_mem_freeGrading D i)
              (by decide : (0 : ZMod 2) ≠ 1) ▸ LieSubalgebra.zero_mem _
        | inr i =>
          rcases Superalgebra.eq_zero_or_eq_one e with rfl | rfl
          · exact Superalgebra.proj_of_mem_ne _ (zVar_mem_freeGrading D i)
              (by decide : (1 : ZMod 2) ≠ 0) ▸ LieSubalgebra.zero_mem _
          · exact Superalgebra.proj_of_mem_same _ (zVar_mem_freeGrading D i) ▸
              zVar_mem_freeLieSubalgebra D i
      | zero => intro e; rw [map_zero]; exact LieSubalgebra.zero_mem _
      | add _ _ _ _ ha hb => intro e; rw [map_add]; exact LieSubalgebra.add_mem _ (ha e) (hb e)
      | smul r _ _ ha => intro e; rw [map_smul]; exact LieSubalgebra.smul_mem _ r (ha e)
      | lie _ _ _ _ ha hb =>
        intro e; rw [proj_lie]; split_ifs
        · exact LieSubalgebra.add_mem _ (LieSubalgebra.lie_mem _ (ha 0) (hb 0))
            (LieSubalgebra.lie_mem _ (ha 1) (hb 1))
        · exact LieSubalgebra.add_mem _ (LieSubalgebra.lie_mem _ (ha 0) (hb 1))
            (LieSubalgebra.lie_mem _ (ha 1) (hb 0))
    exact hproj x hx d

end FreeLieSubalgebra

/-! ### 2. Graded pair homomorphisms, weak $T$-ideals, Erratum #2, and quotients -/

section GradedPairMor

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Morphism of $\mathbb{Z}_2$-graded pairs `(𝒜, L₁) → (ℬ, L₂)` over `D`. -/
structure GradedPairHom {D A B : Type*} [CommRing D] [Ring A] [Ring B]
    [Algebra D A] [Algebra D B] (𝒜 : ZMod 2 → Submodule D A) (ℬ : ZMod 2 → Submodule D B)
    (L₁ : LieSubalgebra D A) (L₂ : LieSubalgebra D B) extends A →ₐ[D] B where
  /-- Homogeneous elements are mapped into the corresponding homogeneous components. -/
  map_mem_grade' : ∀ ⦃d : ZMod 2⦄ ⦃a : A⦄, a ∈ 𝒜 d → toAlgHom a ∈ ℬ d
  /-- Elements of `L₁` are mapped into `L₂`. -/
  map_mem_lie' : ∀ ⦃a : A⦄, a ∈ L₁ → toAlgHom a ∈ L₂

namespace GradedPairHom

section Basic

variable {D A B C : Type*} [CommRing D] [Ring A] [Ring B] [Ring C]
  [Algebra D A] [Algebra D B] [Algebra D C]
  {𝒜 : ZMod 2 → Submodule D A} {ℬ : ZMod 2 → Submodule D B} {𝒞 : ZMod 2 → Submodule D C}
  {L₁ : LieSubalgebra D A} {L₂ : LieSubalgebra D B} {L₃ : LieSubalgebra D C}

instance : FunLike (GradedPairHom 𝒜 ℬ L₁ L₂) A B where
  coe φ := φ.toAlgHom
  coe_injective φ ψ h := by
    rcases φ with ⟨f, _, _⟩; rcases ψ with ⟨g, _, _⟩
    have hfg : f = g := AlgHom.ext (congrFun h); subst hfg; rfl

instance : AlgHomClass (GradedPairHom 𝒜 ℬ L₁ L₂) D A B where
  map_add φ := φ.toAlgHom.map_add; map_zero φ := φ.toAlgHom.map_zero
  map_mul φ := φ.toAlgHom.map_mul; map_one φ := φ.toAlgHom.map_one
  commutes φ := φ.toAlgHom.commutes

/-- Coercing `φ.toAlgHom` agrees with coercing `φ`. -/
@[simp] theorem coe_toAlgHom (φ : GradedPairHom 𝒜 ℬ L₁ L₂) : ⇑φ.toAlgHom = φ := rfl
/-- Applying `φ.toAlgHom` agrees with applying `φ`. -/
@[simp, grind =] theorem toAlgHom_apply (φ : GradedPairHom 𝒜 ℬ L₁ L₂) (a : A) :
    φ.toAlgHom a = φ a := rfl
/-- Two graded pair morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {φ ψ : GradedPairHom 𝒜 ℬ L₁ L₂} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h
/-- Forgetting the grading and Lie preservation to `A →ₐ[D] B` is injective. -/
theorem toAlgHom_injective :
    Function.Injective (toAlgHom : GradedPairHom 𝒜 ℬ L₁ L₂ → A →ₐ[D] B) :=
  fun _ _ h ↦ ext (AlgHom.congr_fun h)
/-- A graded pair morphism preserves homogeneous components. -/
theorem map_mem_grade (φ : GradedPairHom 𝒜 ℬ L₁ L₂) {d : ZMod 2} {a : A} (ha : a ∈ 𝒜 d) :
    φ a ∈ ℬ d := φ.map_mem_grade' ha
/-- A graded pair morphism maps `L₁` into `L₂`. -/
theorem map_mem_lie (φ : GradedPairHom 𝒜 ℬ L₁ L₂) {a : A} (ha : a ∈ L₁) : φ a ∈ L₂ :=
  φ.map_mem_lie' ha

/-- Every graded pair morphism commutes with homogeneous projections. -/
theorem map_proj [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    (φ : GradedPairHom 𝒜 ℬ L₁ L₂) (d : ZMod 2) (a : A) :
    φ (Superalgebra.proj 𝒜 d a) = Superalgebra.proj ℬ d (φ a) := by
  have hsum : φ a = φ (Superalgebra.proj 𝒜 0 a) + φ (Superalgebra.proj 𝒜 1 a) := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one]
  rw [proj_eq_of_add ℬ (φ.map_mem_grade (Superalgebra.proj_mem 𝒜 0 a))
    (φ.map_mem_grade (Superalgebra.proj_mem 𝒜 1 a)) hsum d]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;> simp

variable (𝒜 L₁) in
/-- Identity morphism of a graded pair `(𝒜, L₁)`. -/
def id : GradedPairHom 𝒜 𝒜 L₁ L₁ where
  toAlgHom := AlgHom.id D A; map_mem_grade' _ _ h := h; map_mem_lie' _ h := h
/-- Applying the identity graded pair morphism fixes every element. -/
@[simp, grind =] theorem id_apply (a : A) : id 𝒜 L₁ a = a := rfl
/-- Composition of graded pair morphisms. -/
def comp (ψ : GradedPairHom ℬ 𝒞 L₂ L₃) (φ : GradedPairHom 𝒜 ℬ L₁ L₂) :
    GradedPairHom 𝒜 𝒞 L₁ L₃ where
  toAlgHom := ψ.toAlgHom.comp φ.toAlgHom
  map_mem_grade' _ _ ha := ψ.map_mem_grade (φ.map_mem_grade ha)
  map_mem_lie' _ ha := ψ.map_mem_lie (φ.map_mem_lie ha)
/-- Pointwise evaluation of composition of graded pair morphisms. -/
@[simp, grind =] theorem comp_apply (ψ : GradedPairHom ℬ 𝒞 L₂ L₃) (φ : GradedPairHom 𝒜 ℬ L₁ L₂)
    (a : A) : ψ.comp φ a = ψ (φ a) := rfl

end Basic

end GradedPairHom

private lemma lift_list_prod_map_ι_mem {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]
    {𝒜 : ZMod 2 → Submodule D A} [SetLike.GradedMonoid 𝒜] {v : ℕ ⊕ ℕ → A}
    (h0 : ∀ i, v (Sum.inl i) ∈ 𝒜 0) (h1 : ∀ j, v (Sum.inr j) ∈ 𝒜 1) (l : List (ℕ ⊕ ℕ)) :
    FreeAlgebra.lift D v ((l.map (FreeAlgebra.ι D)).prod) ∈
      𝒜 (wordParity (FreeMonoid.ofList l)) := by
  induction l with
  | nil => simpa [FreeMonoid.ofList_nil] using SetLike.one_mem_graded 𝒜
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply, FreeMonoid.ofList_cons,
      wordParity_mul]
    cases x with
    | inl i => exact SetLike.GradedMul.mul_mem (h0 i) ih
    | inr j => exact SetLike.GradedMul.mul_mem (h1 j) ih

/-- Evaluating `FreeAlgebra.lift D v` on a homogeneous polynomial of parity `d` lands in `𝒜 d`
whenever `v` sends `Sum.inl` into `𝒜 0` and `Sum.inr` into `𝒜 1`. -/
theorem lift_mem_of_mem_freeGrading {D A : Type*} [CommSemiring D] [Semiring A] [Algebra D A]
    {𝒜 : ZMod 2 → Submodule D A} [SetLike.GradedMonoid 𝒜] {v : ℕ ⊕ ℕ → A}
    (h0 : ∀ i, v (Sum.inl i) ∈ 𝒜 0) (h1 : ∀ j, v (Sum.inr j) ∈ 𝒜 1)
    {d : ZMod 2} {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : f ∈ freeGrading D d) :
    FreeAlgebra.lift D v f ∈ 𝒜 d := by
  rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f, map_sum]
  refine Submodule.sum_mem (𝒜 d) fun w hw ↦ ?_
  have hdeg : wordParity (FreeMonoid.ofList w.toList) = d := by
    rw [FreeMonoid.ofList_toList]
    exact hf w (by simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hw)
  rw [map_smul]; exact Submodule.smul_mem _ _ (hdeg ▸ lift_list_prod_map_ι_mem h0 h1 w.toList)

section ValuationAndLift

variable {D A : Type*} [CommRing D] [Ring A] [Algebra D A]

/-- A map `v : ℕ ⊕ ℕ → A` is a graded weak valuation for `(𝒜, L)` if `v (Sum.inl i) ∈ 𝒜 0 ⊓ L`
and `v (Sum.inr j) ∈ 𝒜 1 ⊓ L` for all `i, j : ℕ`. -/
def IsGradedWeakValuation (𝒜 : ZMod 2 → Submodule D A) (L : LieSubalgebra D A) (v : ℕ ⊕ ℕ → A) :
    Prop :=
  (∀ i : ℕ, v (Sum.inl i) ∈ 𝒜 0 ∧ v (Sum.inl i) ∈ L) ∧
    (∀ j : ℕ, v (Sum.inr j) ∈ 𝒜 1 ∧ v (Sum.inr j) ∈ L)
/-- Definitional unfolding of `GradedPair.IsGradedWeakValuation`. -/
theorem isGradedWeakValuation_def (𝒜 : ZMod 2 → Submodule D A) (L : LieSubalgebra D A)
    (v : ℕ ⊕ ℕ → A) : IsGradedWeakValuation 𝒜 L v =
      ((∀ i : ℕ, v (Sum.inl i) ∈ 𝒜 0 ∧ v (Sum.inl i) ∈ L) ∧
        (∀ j : ℕ, v (Sum.inr j) ∈ 𝒜 1 ∧ v (Sum.inr j) ∈ L)) := rfl
/-- Characterization of `GradedPair.IsGradedWeakValuation`. -/
@[grind =] theorem isGradedWeakValuation_iff {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}
    {v : ℕ ⊕ ℕ → A} : IsGradedWeakValuation 𝒜 L v ↔
      (∀ i : ℕ, v (Sum.inl i) ∈ 𝒜 0 ∧ v (Sum.inl i) ∈ L) ∧
        (∀ j : ℕ, v (Sum.inr j) ∈ 𝒜 1 ∧ v (Sum.inr j) ∈ L) := Iff.rfl
/-- An even generator value of a graded weak valuation lies in `𝒜 0`. -/
theorem IsGradedWeakValuation.mem_grade_inl {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}
    {v : ℕ ⊕ ℕ → A} (hv : IsGradedWeakValuation 𝒜 L v) (i : ℕ) : v (Sum.inl i) ∈ 𝒜 0 :=
  (hv.1 i).1
/-- An odd generator value of a graded weak valuation lies in `𝒜 1`. -/
theorem IsGradedWeakValuation.mem_grade_inr {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}
    {v : ℕ ⊕ ℕ → A} (hv : IsGradedWeakValuation 𝒜 L v) (j : ℕ) : v (Sum.inr j) ∈ 𝒜 1 :=
  (hv.2 j).1
/-- Every generator value of a graded weak valuation lies in `L`. -/
theorem IsGradedWeakValuation.mem_lie {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}
    {v : ℕ ⊕ ℕ → A} (hv : IsGradedWeakValuation 𝒜 L v) (x : ℕ ⊕ ℕ) : v x ∈ L := by
  cases x with | inl i => exact (hv.1 i).2 | inr j => exact (hv.2 j).2

/-- Evaluating `FreeAlgebra.lift D v` on any Lie polynomial in `freeLieSubalgebra D` lands in `L`
when `v` is a graded weak valuation into `(𝒜, L)`. -/
theorem IsGradedWeakValuation.lift_mem_lie {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}
    {v : ℕ ⊕ ℕ → A} (hv : IsGradedWeakValuation 𝒜 L v) {f : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : f ∈ freeLieSubalgebra D) : FreeAlgebra.lift D v f ∈ L := by
  induction hf using LieSubalgebra.lieSpan_induction with
  | mem _ hu => rcases hu with ⟨x, rfl⟩; rw [FreeAlgebra.lift_ι_apply]; exact hv.mem_lie x
  | zero => rw [map_zero]; exact L.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact L.add_mem ha hb
  | smul r _ _ ha => rw [map_smul]; exact L.smul_mem r ha
  | lie a b _ _ ha hb =>
    change FreeAlgebra.lift D v (a * b - b * a) ∈ L
    rw [map_sub, map_mul, map_mul]; exact L.lie_mem ha hb

/-- Two graded pair morphisms out of `(freeGrading D, freeLieSubalgebra D)` coincide if they agree
on all generators `FreeAlgebra.ι D x`. -/
theorem gradedPairHom_ext (𝒜 : ZMod 2 → Submodule D A) (L : LieSubalgebra D A)
    {φ ψ : GradedPairHom (freeGrading D) 𝒜 (freeLieSubalgebra D) L}
    (h : ∀ x : ℕ ⊕ ℕ, φ (FreeAlgebra.ι D x) = ψ (FreeAlgebra.ι D x)) : φ = ψ :=
  GradedPairHom.toAlgHom_injective (FreeAlgebra.hom_ext (funext h))

variable (𝒜 : ZMod 2 → Submodule D A) [SetLike.GradedMonoid 𝒜] (L : LieSubalgebra D A)

/-- Universal property of `(freeGrading D, freeLieSubalgebra D)`: every graded weak valuation `v`
on `(𝒜, L)` lifts to a `GradedPairHom`. -/
def liftGradedPairHom (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v) :
    GradedPairHom (freeGrading D) 𝒜 (freeLieSubalgebra D) L where
  toAlgHom := FreeAlgebra.lift D v
  map_mem_grade' _ _ hf := lift_mem_of_mem_freeGrading hv.mem_grade_inl hv.mem_grade_inr hf
  map_mem_lie' _ hf := hv.lift_mem_lie hf
/-- Definitional unfolding of `GradedPair.liftGradedPairHom`. -/
theorem liftGradedPairHom_def (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v) :
    liftGradedPairHom 𝒜 L v hv = {
      toAlgHom := FreeAlgebra.lift D v,
      map_mem_grade' := fun _ _ hf ↦
        lift_mem_of_mem_freeGrading hv.mem_grade_inl hv.mem_grade_inr hf,
      map_mem_lie' := fun _ hf ↦ hv.lift_mem_lie hf } := rfl
/-- The underlying `AlgHom` of `liftGradedPairHom 𝒜 L v hv` is `FreeAlgebra.lift D v`. -/
@[simp, grind =] theorem toAlgHom_liftGradedPairHom (v : ℕ ⊕ ℕ → A)
    (hv : IsGradedWeakValuation 𝒜 L v) :
    (liftGradedPairHom 𝒜 L v hv).toAlgHom = FreeAlgebra.lift D v := rfl
/-- Applying `liftGradedPairHom 𝒜 L v hv` agrees with `FreeAlgebra.lift D v`. -/
@[simp, grind =] theorem liftGradedPairHom_apply (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v)
    (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    liftGradedPairHom 𝒜 L v hv f = FreeAlgebra.lift D v f := rfl
/-- Evaluating `liftGradedPairHom 𝒜 L v hv` on `FreeAlgebra.ι D x` gives `v x`. -/
@[grind =] theorem liftGradedPairHom_ι (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v)
    (x : ℕ ⊕ ℕ) : liftGradedPairHom 𝒜 L v hv (FreeAlgebra.ι D x) = v x :=
  FreeAlgebra.lift_ι_apply v x
/-- Evaluating `liftGradedPairHom 𝒜 L v hv` on `yVar D i` gives `v (Sum.inl i)`. -/
@[grind =] theorem liftGradedPairHom_yVar (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v)
    (i : ℕ) : liftGradedPairHom 𝒜 L v hv (yVar D i) = v (Sum.inl i) := lift_yVar v i
/-- Evaluating `liftGradedPairHom 𝒜 L v hv` on `zVar D j` gives `v (Sum.inr j)`. -/
@[grind =] theorem liftGradedPairHom_zVar (v : ℕ ⊕ ℕ → A) (hv : IsGradedWeakValuation 𝒜 L v)
    (j : ℕ) : liftGradedPairHom 𝒜 L v hv (zVar D j) = v (Sum.inr j) := lift_zVar v j

/-- Every graded pair morphism out of `(freeGrading D, freeLieSubalgebra D)` equals the lift of
its generator restriction `φ ∘ FreeAlgebra.ι D`. -/
@[simp] theorem liftGradedPairHom_comp_ι
    (φ : GradedPairHom (freeGrading D) 𝒜 (freeLieSubalgebra D) L) :
    liftGradedPairHom 𝒜 L (φ ∘ FreeAlgebra.ι D)
        ⟨fun i ↦ ⟨φ.map_mem_grade (yVar_mem_freeGrading D i),
            φ.map_mem_lie (yVar_mem_freeLieSubalgebra D i)⟩,
         fun j ↦ ⟨φ.map_mem_grade (zVar_mem_freeGrading D j),
            φ.map_mem_lie (zVar_mem_freeLieSubalgebra D j)⟩⟩ = φ :=
  gradedPairHom_ext 𝒜 L fun x ↦ liftGradedPairHom_ι 𝒜 L _ _ x

end ValuationAndLift

/-- `FreeAlgebra.ι D` is a graded weak valuation for `(freeGrading D, freeLieSubalgebra D)`. -/
@[simp] theorem isGradedWeakValuation_ι (D : Type*) [CommRing D] :
    IsGradedWeakValuation (freeGrading D) (freeLieSubalgebra D) (FreeAlgebra.ι D) :=
  ⟨fun i ↦ ⟨yVar_mem_freeGrading D i, yVar_mem_freeLieSubalgebra D i⟩,
   fun j ↦ ⟨zVar_mem_freeGrading D j, zVar_mem_freeLieSubalgebra D j⟩⟩

/-- A polynomial `f : FreeAlgebra D (ℕ ⊕ ℕ)` is a weak graded identity of `(𝒜, L)` if it
vanishes under every graded weak valuation `v` on `(𝒜, L)`. -/
def SatisfiesWeakPoly (D : Type*) {A : Type*} [CommRing D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) (L : LieSubalgebra D A) (f : FreeAlgebra D (ℕ ⊕ ℕ)) : Prop :=
  ∀ v : ℕ ⊕ ℕ → A, IsGradedWeakValuation 𝒜 L v → FreeAlgebra.lift D v f = 0

section SatisfiesWeakPolyAPI

variable {D A : Type*} [CommRing D] [Ring A] [Algebra D A]
  {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}

/-- Definitional unfolding of `GradedPair.SatisfiesWeakPoly`. -/
theorem satisfiesWeakPoly_def (f : FreeAlgebra D (ℕ ⊕ ℕ)) : SatisfiesWeakPoly D 𝒜 L f =
    ∀ v : ℕ ⊕ ℕ → A, IsGradedWeakValuation 𝒜 L v → FreeAlgebra.lift D v f = 0 := rfl
/-- Characterization of `GradedPair.SatisfiesWeakPoly`. -/
@[grind =] theorem satisfiesWeakPoly_iff {f : FreeAlgebra D (ℕ ⊕ ℕ)} :
    SatisfiesWeakPoly D 𝒜 L f ↔
      ∀ v : ℕ ⊕ ℕ → A, IsGradedWeakValuation 𝒜 L v → FreeAlgebra.lift D v f = 0 := Iff.rfl
/-- Every graded pair satisfies the zero polynomial. -/
@[simp] theorem satisfiesWeakPoly_zero :
    SatisfiesWeakPoly D 𝒜 L (0 : FreeAlgebra D (ℕ ⊕ ℕ)) := fun _ _ ↦ map_zero _
/-- Weak graded identities are closed under addition. -/
theorem SatisfiesWeakPoly.add {f g : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : SatisfiesWeakPoly D 𝒜 L f) (hg : SatisfiesWeakPoly D 𝒜 L g) :
    SatisfiesWeakPoly D 𝒜 L (f + g) := fun v hv ↦ by rw [map_add, hf v hv, hg v hv, add_zero]
/-- Weak graded identities are closed under negation. -/
theorem SatisfiesWeakPoly.neg {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : SatisfiesWeakPoly D 𝒜 L f) :
    SatisfiesWeakPoly D 𝒜 L (-f) := fun v hv ↦ by rw [map_neg, hf v hv, neg_zero]
/-- Weak graded identities are closed under subtraction. -/
theorem SatisfiesWeakPoly.sub {f g : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : SatisfiesWeakPoly D 𝒜 L f) (hg : SatisfiesWeakPoly D 𝒜 L g) :
    SatisfiesWeakPoly D 𝒜 L (f - g) := fun v hv ↦ by rw [map_sub, hf v hv, hg v hv, sub_zero]
/-- Weak graded identities are closed under scalar multiplication. -/
theorem SatisfiesWeakPoly.smul (r : D) {f : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : SatisfiesWeakPoly D 𝒜 L f) :
    SatisfiesWeakPoly D 𝒜 L (r • f) := fun v hv ↦ by rw [map_smul, hf v hv, smul_zero]
/-- Weak graded identities absorb left multiplication. -/
theorem SatisfiesWeakPoly.mul_left (g : FreeAlgebra D (ℕ ⊕ ℕ)) {f : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : SatisfiesWeakPoly D 𝒜 L f) :
    SatisfiesWeakPoly D 𝒜 L (g * f) := fun v hv ↦ by rw [map_mul, hf v hv, mul_zero]
/-- Weak graded identities absorb right multiplication. -/
theorem SatisfiesWeakPoly.mul_right {f : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : SatisfiesWeakPoly D 𝒜 L f) (g : FreeAlgebra D (ℕ ⊕ ℕ)) :
    SatisfiesWeakPoly D 𝒜 L (f * g) := fun v hv ↦ by rw [map_mul, hf v hv, zero_mul]

/-- Weak graded identities are invariant under graded pair endomorphisms of the free pair. -/
theorem SatisfiesWeakPoly.comp_gradedPairHom [SetLike.GradedMonoid 𝒜]
    (φ : GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D))
    {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : SatisfiesWeakPoly D 𝒜 L f) :
    SatisfiesWeakPoly D 𝒜 L (φ f) := fun v hv ↦ by
  let ψ := (liftGradedPairHom 𝒜 L v hv).comp φ
  have hcomp : (FreeAlgebra.lift D v).comp φ.toAlgHom =
      FreeAlgebra.lift D (ψ ∘ FreeAlgebra.ι D) := by ext x; simp [ψ]
  have hw : IsGradedWeakValuation 𝒜 L (ψ ∘ FreeAlgebra.ι D) :=
    ⟨fun i ↦ ⟨ψ.map_mem_grade (yVar_mem_freeGrading D i),
        ψ.map_mem_lie (yVar_mem_freeLieSubalgebra D i)⟩,
     fun j ↦ ⟨ψ.map_mem_grade (zVar_mem_freeGrading D j),
        ψ.map_mem_lie (zVar_mem_freeLieSubalgebra D j)⟩⟩
  change ((FreeAlgebra.lift D v).comp φ.toAlgHom) f = 0; rw [hcomp]; exact hf _ hw

end SatisfiesWeakPolyAPI

/-- The verbal ideal of weak graded identities `weakId D 𝒜 L` of a graded pair `(𝒜, L)`. -/
def weakId (D : Type*) {A : Type*} [CommRing D] [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) (L : LieSubalgebra D A) :
    TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
  TwoSidedIdeal.mk' {f : FreeAlgebra D (ℕ ⊕ ℕ) | SatisfiesWeakPoly D 𝒜 L f}
    satisfiesWeakPoly_zero (fun hf hg ↦ hf.add hg) (fun hf ↦ hf.neg)
    (fun hf ↦ hf.mul_left _) (fun hf ↦ hf.mul_right _)

section WeakIdAPI

variable {D A : Type*} [CommRing D] [Ring A] [Algebra D A]
  {𝒜 : ZMod 2 → Submodule D A} {L : LieSubalgebra D A}

/-- Carrier characterization of `GradedPair.weakId`. -/
theorem weakId_def : (weakId D 𝒜 L : Set (FreeAlgebra D (ℕ ⊕ ℕ))) =
    {f : FreeAlgebra D (ℕ ⊕ ℕ) | SatisfiesWeakPoly D 𝒜 L f} := TwoSidedIdeal.coe_mk' _ _ _ _ _ _
/-- Membership in `weakId D 𝒜 L` is equivalent to `SatisfiesWeakPoly D 𝒜 L`. -/
@[simp, grind =] theorem mem_weakId_iff {f : FreeAlgebra D (ℕ ⊕ ℕ)} :
    f ∈ weakId D 𝒜 L ↔ SatisfiesWeakPoly D 𝒜 L f := by simp [weakId]
/-- Membership in `(weakId D 𝒜 L).asIdeal` is equivalent to `SatisfiesWeakPoly D 𝒜 L`. -/
@[grind =] theorem mem_asIdeal_weakId_iff {f : FreeAlgebra D (ℕ ⊕ ℕ)} :
    f ∈ (weakId D 𝒜 L).asIdeal ↔ SatisfiesWeakPoly D 𝒜 L f := by simp

/-- Over any commutative ring `D`, `weakId D 𝒜 L` is homogeneous for `freeGrading D`. -/
theorem weakId_isHomogeneous [GradedAlgebra 𝒜] :
    DirectSum.SetLike.IsHomogeneous (freeGrading D) (weakId D 𝒜 L) := by
  intro d f hf; rw [mem_weakId_iff] at hf ⊢; intro v hv
  let φ := liftGradedPairHom 𝒜 L v hv
  have hf0 : φ f = 0 := hf v hv
  have hsum : φ f = φ (Superalgebra.proj (freeGrading D) 0 f) +
      φ (Superalgebra.proj (freeGrading D) 1 f) := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one]
  have h0 : φ (Superalgebra.proj (freeGrading D) 0 f) = 0 := by
    have heq : φ (Superalgebra.proj (freeGrading D) 0 f) =
        -φ (Superalgebra.proj (freeGrading D) 1 f) := eq_neg_of_add_eq_zero_left (hf0 ▸ hsum).symm
    have hbot : φ (Superalgebra.proj (freeGrading D) 0 f) ∈ (⊥ : Submodule D A) := by
      rw [← Superalgebra.inf_eq_bot 𝒜]
      exact ⟨φ.map_mem_grade (Superalgebra.proj_mem _ 0 f),
        heq ▸ (𝒜 1).neg_mem (φ.map_mem_grade (Superalgebra.proj_mem _ 1 f))⟩
    rwa [Submodule.mem_bot] at hbot
  have h1 : φ (Superalgebra.proj (freeGrading D) 1 f) = 0 := by
    rw [hf0, h0, zero_add] at hsum; exact hsum.symm
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · simpa [φ, Superalgebra.proj_apply] using h0
  · simpa [φ, Superalgebra.proj_apply] using h1

/-- Over any commutative ring `D`, `weakId D 𝒜 L` is invariant under graded pair endomorphisms of
the free graded pair. -/
theorem weakId_map_mem [SetLike.GradedMonoid 𝒜]
    (φ : GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D))
    {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : f ∈ weakId D 𝒜 L) : φ f ∈ weakId D 𝒜 L :=
  mem_weakId_iff.mpr ((mem_weakId_iff.mp hf).comp_gradedPairHom φ)

end WeakIdAPI

/-! ### Weak $T$-ideals and generated weak $T$-ideals -/

section WeakTIdeal

variable (D : Type*) [CommRing D]

/-- A two-sided ideal `I` of `FreeAlgebra D (ℕ ⊕ ℕ)` is a graded weak $T$-ideal if it is
homogeneous for `freeGrading D` and invariant under every graded pair endomorphism of
`(freeGrading D, freeLieSubalgebra D)`. -/
def IsGradedWeakTIdeal (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) : Prop :=
  DirectSum.SetLike.IsHomogeneous (freeGrading D) I ∧
    ∀ φ : GradedPairHom (freeGrading D) (freeGrading D)
        (freeLieSubalgebra D) (freeLieSubalgebra D),
      ∀ f ∈ I, φ f ∈ I

variable {D}

/-- Definitional unfolding of `GradedPair.IsGradedWeakTIdeal`. -/
theorem isGradedWeakTIdeal_def (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    IsGradedWeakTIdeal D I = (DirectSum.SetLike.IsHomogeneous (freeGrading D) I ∧
      ∀ φ : GradedPairHom (freeGrading D) (freeGrading D)
          (freeLieSubalgebra D) (freeLieSubalgebra D), ∀ f ∈ I, φ f ∈ I) := rfl
/-- Characterization of `GradedPair.IsGradedWeakTIdeal`. -/
@[grind =] theorem isGradedWeakTIdeal_iff {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))} :
    IsGradedWeakTIdeal D I ↔ DirectSum.SetLike.IsHomogeneous (freeGrading D) I ∧
      ∀ φ : GradedPairHom (freeGrading D) (freeGrading D)
          (freeLieSubalgebra D) (freeLieSubalgebra D), ∀ f ∈ I, φ f ∈ I := Iff.rfl
/-- Every graded weak $T$-ideal is homogeneous for `freeGrading D`. -/
theorem IsGradedWeakTIdeal.isHomogeneous {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) : DirectSum.SetLike.IsHomogeneous (freeGrading D) I := hI.1
/-- The underlying `Ideal` of a graded weak $T$-ideal is homogeneous for `freeGrading D`. -/
theorem IsGradedWeakTIdeal.asIdeal_isHomogeneous {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) : I.asIdeal.IsHomogeneous (freeGrading D) := hI.1
/-- Every graded weak $T$-ideal is invariant under graded pair endomorphisms. -/
theorem IsGradedWeakTIdeal.map_mem {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I)
    (φ : GradedPairHom (freeGrading D) (freeGrading D) (freeLieSubalgebra D) (freeLieSubalgebra D))
    {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : f ∈ I) : φ f ∈ I := hI.2 φ f hf
/-- Arbitrary intersections of graded weak $T$-ideals are graded weak $T$-ideals. -/
theorem IsGradedWeakTIdeal.sInf {S : Set (TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)))}
    (hS : ∀ I ∈ S, IsGradedWeakTIdeal D I) : IsGradedWeakTIdeal D (sInf S) := by
  refine ⟨fun d f hf ↦ ?_, fun φ f hf ↦ ?_⟩ <;> rw [TwoSidedIdeal.mem_sInf] at hf ⊢
  · exact fun I hI ↦ (hS I hI).1 d (hf I hI)
  · exact fun I hI ↦ (hS I hI).2 φ f (hf I hI)
/-- `weakId D 𝒜 L` is a graded weak $T$-ideal whenever `[GradedAlgebra 𝒜]`. -/
theorem isGradedWeakTIdeal_weakId {A : Type*} [Ring A] [Algebra D A]
    (𝒜 : ZMod 2 → Submodule D A) [GradedAlgebra 𝒜] (L : LieSubalgebra D A) :
    IsGradedWeakTIdeal D (weakId D 𝒜 L) :=
  ⟨weakId_isHomogeneous, fun φ _ hf ↦ weakId_map_mem φ hf⟩

variable (D) in
/-- The graded weak $T$-ideal generated by `S` as the intersection of all graded weak $T$-ideals
containing `S`. -/
def gradedWeakTIdealSpan (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
  sInf {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) | IsGradedWeakTIdeal D I ∧ S ⊆ I}
/-- Definitional unfolding of `GradedPair.gradedWeakTIdealSpan`. -/
theorem gradedWeakTIdealSpan_def (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) : gradedWeakTIdealSpan D S =
    sInf {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) | IsGradedWeakTIdeal D I ∧ S ⊆ I} := rfl
/-- `gradedWeakTIdealSpan D S` is a graded weak $T$-ideal. -/
theorem isGradedWeakTIdeal_gradedWeakTIdealSpan (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    IsGradedWeakTIdeal D (gradedWeakTIdealSpan D S) := IsGradedWeakTIdeal.sInf fun _ hI ↦ hI.1
/-- The generating set `S` is contained in `gradedWeakTIdealSpan D S`. -/
theorem subset_gradedWeakTIdealSpan (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    S ⊆ (gradedWeakTIdealSpan D S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) := fun _ hf ↦ by
  rw [SetLike.mem_coe, gradedWeakTIdealSpan_def, TwoSidedIdeal.mem_sInf]; exact fun _ hI ↦ hI.2 hf
/-- Minimality of `gradedWeakTIdealSpan D S`. -/
theorem gradedWeakTIdealSpan_le_iff {S : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))} (hI : IsGradedWeakTIdeal D I) :
    gradedWeakTIdealSpan D S ≤ I ↔ S ⊆ (I : Set (FreeAlgebra D (ℕ ⊕ ℕ))) := by
  refine ⟨fun hle ↦ (subset_gradedWeakTIdealSpan S).trans hle, fun hsub _ hf ↦ ?_⟩
  rw [gradedWeakTIdealSpan_def, TwoSidedIdeal.mem_sInf] at hf; exact hf I ⟨hI, hsub⟩
/-- Graded pair endomorphisms preserve membership from `S` into `gradedWeakTIdealSpan D S`. -/
theorem apply_mem_gradedWeakTIdealSpan {S : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : f ∈ S)
    (φ : GradedPairHom (freeGrading D) (freeGrading D)
      (freeLieSubalgebra D) (freeLieSubalgebra D)) :
    φ f ∈ gradedWeakTIdealSpan D S :=
  (isGradedWeakTIdeal_gradedWeakTIdealSpan S).map_mem φ (subset_gradedWeakTIdealSpan S hf)
/-- Homogeneous projections preserve membership in `gradedWeakTIdealSpan D S`. -/
theorem proj_mem_gradedWeakTIdealSpan {S : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    {f : FreeAlgebra D (ℕ ⊕ ℕ)} (hf : f ∈ gradedWeakTIdealSpan D S) (d : ZMod 2) :
    Superalgebra.proj (freeGrading D) d f ∈ gradedWeakTIdealSpan D S :=
  (isGradedWeakTIdeal_gradedWeakTIdealSpan S).isHomogeneous d hf

private lemma isHomogeneous_twoSidedIdeal_span {S : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hS : ∀ g ∈ S, SetLike.IsHomogeneousElem (freeGrading D) g) :
    DirectSum.SetLike.IsHomogeneous (freeGrading D) (TwoSidedIdeal.span S) := fun e f hf ↦ by
  change Superalgebra.proj (freeGrading D) e f ∈ TwoSidedIdeal.span S
  induction hf using TwoSidedIdeal.span_induction generalizing e with
  | mem g hg =>
    obtain ⟨p, hp⟩ := hS g hg; by_cases hpe : p = e
    · subst hpe; rw [Superalgebra.proj_of_mem_same _ hp]; exact TwoSidedIdeal.subset_span hg
    · rw [Superalgebra.proj_of_mem_ne _ hp hpe]; exact TwoSidedIdeal.zero_mem _
  | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact TwoSidedIdeal.add_mem _ (hx e) (hy e)
  | neg _ _ hx => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ (hx e)
  | left_absorb _ _ _ hx =>
    rw [proj_mul]; split_ifs
    · exact TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.mul_mem_left _ _ _ (hx 0)) (TwoSidedIdeal.mul_mem_left _ _ _ (hx 1))
    · exact TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.mul_mem_left _ _ _ (hx 1)) (TwoSidedIdeal.mul_mem_left _ _ _ (hx 0))
  | right_absorb _ _ _ hx =>
    rw [proj_mul]; split_ifs
    · exact TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.mul_mem_right _ _ _ (hx 0)) (TwoSidedIdeal.mul_mem_right _ _ _ (hx 1))
    · exact TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.mul_mem_right _ _ _ (hx 0)) (TwoSidedIdeal.mul_mem_right _ _ _ (hx 1))

private lemma inv_twoSidedIdeal_span {G : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hG : ∀ ψ : GradedPairHom (freeGrading D) (freeGrading D)
        (freeLieSubalgebra D) (freeLieSubalgebra D), ∀ g ∈ G, ψ g ∈ TwoSidedIdeal.span G) :
    ∀ ψ : GradedPairHom (freeGrading D) (freeGrading D)
        (freeLieSubalgebra D) (freeLieSubalgebra D),
      ∀ x ∈ TwoSidedIdeal.span G, ψ x ∈ TwoSidedIdeal.span G := fun ψ x hx ↦ by
  induction hx using TwoSidedIdeal.span_induction with
  | mem g hg => exact hG ψ g hg
  | zero => rw [map_zero]; exact TwoSidedIdeal.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact TwoSidedIdeal.add_mem _ ha hb
  | neg _ _ ha => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ha
  | left_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx
  | right_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx

/-- Explicit two-sided ideal span description of `gradedWeakTIdealSpan D S` via homogeneous
projections of graded pair endomorphism evaluations. -/
theorem gradedWeakTIdealSpan_eq_span (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    gradedWeakTIdealSpan D S = TwoSidedIdeal.span {g : FreeAlgebra D (ℕ ⊕ ℕ) | ∃ f ∈ S,
      ∃ φ : GradedPairHom (freeGrading D) (freeGrading D)
          (freeLieSubalgebra D) (freeLieSubalgebra D),
        ∃ d : ZMod 2, Superalgebra.proj (freeGrading D) d (φ f) = g} := by
  let G : Set (FreeAlgebra D (ℕ ⊕ ℕ)) := {g | ∃ f ∈ S,
    ∃ φ : GradedPairHom (freeGrading D) (freeGrading D)
        (freeLieSubalgebra D) (freeLieSubalgebra D),
      ∃ d : ZMod 2, Superalgebra.proj (freeGrading D) d (φ f) = g}
  let J := TwoSidedIdeal.span G
  have hJ_hom := isHomogeneous_twoSidedIdeal_span (S := G) fun _ ⟨_, _, _, d, hd⟩ ↦
    ⟨d, hd ▸ Superalgebra.proj_mem _ d _⟩
  have hJ_inv := inv_twoSidedIdeal_span (G := G) fun ψ _ ⟨f, hf, φ, d, h⟩ ↦ by
    rw [← h, ψ.map_proj]; exact TwoSidedIdeal.subset_span ⟨f, hf, ψ.comp φ, d, rfl⟩
  have hS_sub : S ⊆ (J : Set (FreeAlgebra D (ℕ ⊕ ℕ))) := fun f hf ↦ by
    rw [SetLike.mem_coe, ← Superalgebra.proj_zero_add_proj_one (freeGrading D) f]
    exact TwoSidedIdeal.add_mem J (TwoSidedIdeal.subset_span ⟨f, hf, GradedPairHom.id _ _, 0, rfl⟩)
      (TwoSidedIdeal.subset_span ⟨f, hf, GradedPairHom.id _ _, 1, rfl⟩)
  refine le_antisymm ((gradedWeakTIdealSpan_le_iff ⟨hJ_hom, hJ_inv⟩).mpr hS_sub) ?_
  rw [TwoSidedIdeal.span_le]; rintro _ ⟨f, hf, φ, d, rfl⟩
  exact proj_mem_gradedWeakTIdealSpan (apply_mem_gradedWeakTIdealSpan hf φ) d

/-- When every generator in `S` is homogeneous, `gradedWeakTIdealSpan D S` coincides with the
two-sided ideal generated directly by graded pair evaluations `φ f`. -/
theorem gradedWeakTIdealSpan_eq_span_of_homogeneous {S : Set (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hS : ∀ f ∈ S, SetLike.IsHomogeneousElem (freeGrading D) f) :
    gradedWeakTIdealSpan D S = TwoSidedIdeal.span {g : FreeAlgebra D (ℕ ⊕ ℕ) | ∃ f ∈ S,
      ∃ φ : GradedPairHom (freeGrading D) (freeGrading D)
          (freeLieSubalgebra D) (freeLieSubalgebra D), φ f = g} := by
  refine le_antisymm ?_ ?_
  · rw [gradedWeakTIdealSpan_eq_span, TwoSidedIdeal.span_le]; rintro _ ⟨f, hf, φ, d, rfl⟩
    obtain ⟨p, hp⟩ := hS f hf; by_cases hpd : p = d
    · subst hpd; rw [Superalgebra.proj_of_mem_same _ (φ.map_mem_grade hp)]
      exact TwoSidedIdeal.subset_span ⟨f, hf, φ, rfl⟩
    · rw [Superalgebra.proj_of_mem_ne _ (φ.map_mem_grade hp) hpd]; exact TwoSidedIdeal.zero_mem _
  · rw [TwoSidedIdeal.span_le]; rintro _ ⟨f, hf, φ, rfl⟩
    exact apply_mem_gradedWeakTIdealSpan hf φ

end WeakTIdeal

/-! ### Erratum #2: Naive unhomogeneous weak $T$-ideals fail to be homogeneous -/

section ErratumTwo

attribute [local instance 1050] LieAlgebra.ofAssociativeAlgebra
attribute [local instance 1100] Algebra.toModule

/-- Naive unhomogeneous weak $T$-ideal predicate omitting the homogeneity condition. -/
def IsWeakTIdealNaive (D : Type*) [CommRing D] (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    Prop :=
  ∀ φ : GradedPairHom (freeGrading D) (freeGrading D)
      (freeLieSubalgebra D) (freeLieSubalgebra D), ∀ f ∈ I, φ f ∈ I
/-- Definitional unfolding of `GradedPair.IsWeakTIdealNaive`. -/
theorem isWeakTIdealNaive_def (D : Type*) [CommRing D]
    (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) : IsWeakTIdealNaive D I =
      ∀ φ : GradedPairHom (freeGrading D) (freeGrading D)
          (freeLieSubalgebra D) (freeLieSubalgebra D), ∀ f ∈ I, φ f ∈ I := rfl
/-- Naive unhomogeneous weak $T$-ideal generated by `S`. -/
def weakTIdealSpanNaive (D : Type*) [CommRing D] (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
  sInf {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) | IsWeakTIdealNaive D I ∧ S ⊆ I}
/-- Definitional unfolding of `GradedPair.weakTIdealSpanNaive`. -/
theorem weakTIdealSpanNaive_def (D : Type*) [CommRing D] (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    weakTIdealSpanNaive D S =
      sInf {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) | IsWeakTIdealNaive D I ∧ S ⊆ I} := rfl
/-- The generating set `S` is contained in `weakTIdealSpanNaive D S`. -/
theorem subset_weakTIdealSpanNaive {D : Type*} [CommRing D] (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) :
    S ⊆ (weakTIdealSpanNaive D S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) := fun _ hf ↦ by
  rw [SetLike.mem_coe, weakTIdealSpanNaive_def, TwoSidedIdeal.mem_sInf]; exact fun _ hI ↦ hI.2 hf
/-- Inhomogeneous counterexample polynomial $y_0 z_0 + y_0 z_0^2$. -/
def erratumTwoCounterexample (D : Type*) [CommRing D] : FreeAlgebra D (ℕ ⊕ ℕ) :=
  yVar D 0 * zVar D 0 + yVar D 0 * zVar D 0 ^ 2
/-- Definitional unfolding of `GradedPair.erratumTwoCounterexample`. -/
theorem erratumTwoCounterexample_def (D : Type*) [CommRing D] :
    erratumTwoCounterexample D = yVar D 0 * zVar D 0 + yVar D 0 * zVar D 0 ^ 2 := rfl

private lemma not_isHomogeneous_weakTIdealSpanNaive_of_algebra_zmod2 (D : Type*) [CommRing D]
    [Algebra D (ZMod 2)] : ¬ DirectSum.SetLike.IsHomogeneous (freeGrading D)
      (weakTIdealSpanNaive D {erratumTwoCounterexample D}) := by
  let f0 := erratumTwoCounterexample D
  let G : Set (FreeAlgebra D (ℕ ⊕ ℕ)) :=
    {g | ∃ φ : GradedPairHom (freeGrading D) (freeGrading D)
        (freeLieSubalgebra D) (freeLieSubalgebra D), φ f0 = g}
  let J := TwoSidedIdeal.span G
  have hJ_naive : IsWeakTIdealNaive D J :=
    inv_twoSidedIdeal_span (G := G) fun ψ _ ⟨φ, hφ⟩ ↦ hφ ▸ TwoSidedIdeal.subset_span ⟨ψ.comp φ, rfl⟩
  have hf0_J : ({f0} : Set (FreeAlgebra D (ℕ ⊕ ℕ))) ⊆ J := fun _ hg ↦ by
    rcases Set.mem_singleton_iff.mp hg with rfl
    exact TwoSidedIdeal.subset_span ⟨GradedPairHom.id _ _, rfl⟩
  let ψ : FreeAlgebra D (ℕ ⊕ ℕ) →+* ZMod 2 :=
    (FreeAlgebra.lift D (fun _ : ℕ ⊕ ℕ ↦ (1 : ZMod 2))).toRingHom
  have hJ_le_ker : J ≤ TwoSidedIdeal.ker ψ := by
    rw [TwoSidedIdeal.span_le]; rintro _ ⟨φ, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    have hz : ∀ b : ZMod 2, b + b ^ 2 = 0 := by decide
    change FreeAlgebra.lift D (fun _ : ℕ ⊕ ℕ ↦ (1 : ZMod 2)) (φ f0) = 0
    rw [show f0 = yVar D 0 * zVar D 0 + yVar D 0 * zVar D 0 ^ 2 from rfl,
      map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow, ← mul_add, hz,
      mul_zero]
  have hnaive_le_ker : weakTIdealSpanNaive D {f0} ≤ TwoSidedIdeal.ker ψ := by
    rw [weakTIdealSpanNaive_def]
    exact (sInf_le (s := {I | IsWeakTIdealNaive D I ∧
      ({f0} : Set (FreeAlgebra D (ℕ ⊕ ℕ))) ⊆ I}) ⟨hJ_naive, hf0_J⟩).trans hJ_le_ker
  intro hhom
  have hcomp_mem : (DirectSum.decompose (freeGrading D) f0 1 : FreeAlgebra D (ℕ ⊕ ℕ)) ∈
      weakTIdealSpanNaive D {f0} := hhom 1 (subset_weakTIdealSpanNaive {f0} (Set.mem_singleton f0))
  have h1_mem : yVar D 0 * zVar D 0 ∈ freeGrading D 1 :=
    zero_add (1 : ZMod 2) ▸
      SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D 0) (zVar_mem_freeGrading D 0)
  have h0_mem : yVar D 0 * zVar D 0 ^ 2 ∈ freeGrading D 0 :=
    zero_add (0 : ZMod 2) ▸ SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D 0)
      (by rw [pow_two]; exact zmod2_one_add_one ▸
        SetLike.GradedMul.mul_mem (zVar_mem_freeGrading D 0) (zVar_mem_freeGrading D 0))
  have hdecomp : (DirectSum.decompose (freeGrading D) f0 1 : FreeAlgebra D (ℕ ⊕ ℕ)) =
      yVar D 0 * zVar D 0 := by
    change Superalgebra.proj (freeGrading D) 1 (yVar D 0 * zVar D 0 + yVar D 0 * zVar D 0 ^ 2) =
      yVar D 0 * zVar D 0
    rw [map_add, Superalgebra.proj_of_mem_same _ h1_mem,
      Superalgebra.proj_of_mem_ne _ h0_mem (by decide), add_zero]
  rw [hdecomp] at hcomp_mem
  have hker := (TwoSidedIdeal.mem_ker ψ).mp (hnaive_le_ker hcomp_mem)
  have hψ1 : ψ (yVar D 0 * zVar D 0) = 1 := by simp [ψ, yVar, zVar]
  exact one_ne_zero (hψ1 ▸ hker)

/-- Erratum #2 disproof over `ZMod 2`: `weakTIdealSpanNaive (ZMod 2) {f₀}` is not homogeneous. -/
theorem not_isHomogeneous_weakTIdealSpanNaive_zmod2 :
    ¬ DirectSum.SetLike.IsHomogeneous (freeGrading (ZMod 2))
        (weakTIdealSpanNaive (ZMod 2) {erratumTwoCounterexample (ZMod 2)}) :=
  not_isHomogeneous_weakTIdealSpanNaive_of_algebra_zmod2 (ZMod 2)
/-- Erratum #2 disproof over `ZMod 2`: `weakTIdealSpanNaive ≠ gradedWeakTIdealSpan`. -/
theorem weakTIdealSpanNaive_ne_gradedWeakTIdealSpan_zmod2 :
    weakTIdealSpanNaive (ZMod 2) {erratumTwoCounterexample (ZMod 2)} ≠
      gradedWeakTIdealSpan (ZMod 2) {erratumTwoCounterexample (ZMod 2)} := fun heq ↦
  not_isHomogeneous_weakTIdealSpanNaive_zmod2
    (heq ▸ (isGradedWeakTIdeal_gradedWeakTIdealSpan {erratumTwoCounterexample (ZMod 2)}).1)
/-- Over `ZMod 2`, `weakTIdealSpanNaive` on `erratumTwoCounterexample` cannot equal `weakId` of any
graded pair with `[GradedAlgebra 𝒜]`. -/
theorem weakTIdealSpanNaive_ne_weakId_zmod2 {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (𝒜 : ZMod 2 → Submodule (ZMod 2) A) [GradedAlgebra 𝒜] (L : LieSubalgebra (ZMod 2) A) :
    weakTIdealSpanNaive (ZMod 2) {erratumTwoCounterexample (ZMod 2)} ≠ weakId (ZMod 2) 𝒜 L :=
  fun heq ↦ not_isHomogeneous_weakTIdealSpanNaive_zmod2 (heq ▸ weakId_isHomogeneous)

/-- Erratum #2 disproof over `ℤ`: `weakTIdealSpanNaive ℤ {f₀}` is not homogeneous. -/
theorem not_isHomogeneous_weakTIdealSpanNaive_int :
    ¬ DirectSum.SetLike.IsHomogeneous (freeGrading ℤ)
        (weakTIdealSpanNaive ℤ {erratumTwoCounterexample ℤ}) :=
  not_isHomogeneous_weakTIdealSpanNaive_of_algebra_zmod2 ℤ
/-- Erratum #2 disproof over `ℤ`: `weakTIdealSpanNaive ≠ gradedWeakTIdealSpan`. -/
theorem weakTIdealSpanNaive_ne_gradedWeakTIdealSpan_int :
    weakTIdealSpanNaive ℤ {erratumTwoCounterexample ℤ} ≠
      gradedWeakTIdealSpan ℤ {erratumTwoCounterexample ℤ} := fun heq ↦
  not_isHomogeneous_weakTIdealSpanNaive_int
    (heq ▸ (isGradedWeakTIdeal_gradedWeakTIdealSpan {erratumTwoCounterexample ℤ}).1)
/-- Over `ℤ`, `weakTIdealSpanNaive` on `erratumTwoCounterexample` cannot equal `weakId` of any
graded pair with `[GradedAlgebra 𝒜]`. -/
theorem weakTIdealSpanNaive_ne_weakId_int {A : Type*} [Ring A] [Algebra ℤ A]
    (𝒜 : ZMod 2 → Submodule ℤ A) [GradedAlgebra 𝒜] (L : LieSubalgebra ℤ A) :
    weakTIdealSpanNaive ℤ {erratumTwoCounterexample ℤ} ≠ weakId ℤ 𝒜 L :=
  fun heq ↦ not_isHomogeneous_weakTIdealSpanNaive_int (heq ▸ weakId_isHomogeneous)

end ErratumTwo

/-! ### Quotient graded pairs, reciprocity, relative freeness, and identity equivalence -/

section QuotientPair

variable (D : Type*) [CommRing D]

/-- The image of `freeLieSubalgebra D` in `FreeAlgebra D (ℕ ⊕ ℕ) ⧸ I.asIdeal`. -/
def quotientLieSubalgebra (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    LieSubalgebra D (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ I.asIdeal) :=
  LieSubalgebra.map (Ideal.Quotient.mkₐ D I.asIdeal).toLieHom (freeLieSubalgebra D)

variable {D}

/-- Definitional unfolding of `GradedPair.quotientLieSubalgebra`. -/
theorem quotientLieSubalgebra_def (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    quotientLieSubalgebra D I =
      LieSubalgebra.map (Ideal.Quotient.mkₐ D I.asIdeal).toLieHom (freeLieSubalgebra D) := rfl

private lemma proj_quotientPiece_mk {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) (d : ZMod 2) (x : FreeAlgebra D (ℕ ⊕ ℕ)) :
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (freeGrading D) I.asIdeal
      hI.asIdeal_isHomogeneous
    Superalgebra.proj (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal) d
        (Ideal.Quotient.mk I.asIdeal x) =
      Ideal.Quotient.mk I.asIdeal (Superalgebra.proj (freeGrading D) d x) := by
  intro _
  let 𝒬 := TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal
  have hx : Ideal.Quotient.mk I.asIdeal x =
      Ideal.Quotient.mk I.asIdeal (Superalgebra.proj (freeGrading D) 0 x) +
        Ideal.Quotient.mk I.asIdeal (Superalgebra.proj (freeGrading D) 1 x) := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one]
  rw [proj_eq_of_add 𝒬
    (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (Superalgebra.proj_mem _ 0 x))
    (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (Superalgebra.proj_mem _ 1 x)) hx d]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;> simp

/-- The quotient Lie subalgebra `quotientLieSubalgebra D I` is homogeneous for the descended
quotient grading when `I` is a graded weak $T$-ideal. -/
theorem isHomogeneousLieSubalgebra_quotient {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) :
    @IsHomogeneousLieSubalgebra D (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ I.asIdeal) _ _ _
      (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal)
      (TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (freeGrading D) I.asIdeal
        hI.asIdeal_isHomogeneous).toDecomposition
      (quotientLieSubalgebra D I) := by
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (freeGrading D) I.asIdeal
    hI.asIdeal_isHomogeneous
  refine ⟨fun d qx hqx ↦ ?_⟩
  rw [quotientLieSubalgebra_def, LieSubalgebra.mem_map] at hqx ⊢
  rcases hqx with ⟨x, hx, rfl⟩
  refine ⟨Superalgebra.proj (freeGrading D) d x,
    (instIsHomogeneousLieSubalgebraFree D).proj_mem d x hx, ?_⟩
  simp only [AlgHom.toLieHom_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact (proj_quotientPiece_mk hI d x).symm

/-- The weak identity ideal of the quotient pair is always contained in `I`. -/
theorem weakId_quotient_le (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    weakId D (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal)
      (quotientLieSubalgebra D I) ≤ I := by
  intro f hf; rw [mem_weakId_iff] at hf
  let mk := Ideal.Quotient.mkₐ D I.asIdeal
  have hv : IsGradedWeakValuation (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal)
      (quotientLieSubalgebra D I) (mk ∘ FreeAlgebra.ι D) :=
    ⟨fun i ↦ ⟨TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (yVar_mem_freeGrading D i), by
        rw [quotientLieSubalgebra_def, LieSubalgebra.mem_map]
        exact ⟨yVar D i, yVar_mem_freeLieSubalgebra D i, rfl⟩⟩,
     fun j ↦ ⟨TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (zVar_mem_freeGrading D j), by
        rw [quotientLieSubalgebra_def, LieSubalgebra.mem_map]
        exact ⟨zVar D j, zVar_mem_freeLieSubalgebra D j, rfl⟩⟩⟩
  have hcomp : FreeAlgebra.lift D (mk ∘ FreeAlgebra.ι D) = mk := by ext x; simp
  have hmk : Ideal.Quotient.mk I.asIdeal f = 0 := by change mk f = 0; rw [← hcomp]; exact hf _ hv
  exact TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

private lemma exists_lift_of_mem_quotientPiece_and_lie {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) {d : ZMod 2} {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ I.asIdeal}
    (hq_grade : q ∈ TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal d)
    (hq_lie : q ∈ quotientLieSubalgebra D I) :
    ∃ u : FreeAlgebra D (ℕ ⊕ ℕ),
      u ∈ freeGrading D d ∧ u ∈ freeLieSubalgebra D ∧ Ideal.Quotient.mk I.asIdeal u = q := by
  rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff (freeGrading D) I.asIdeal).mp hq_grade with
    ⟨u2, hu2_grade, hqu2⟩
  rw [quotientLieSubalgebra_def, LieSubalgebra.mem_map] at hq_lie
  rcases hq_lie with ⟨u1, hu1_lie, hqu1⟩
  refine ⟨Superalgebra.proj (freeGrading D) d u1, Superalgebra.proj_mem _ d u1,
    (instIsHomogeneousLieSubalgebraFree D).proj_mem d u1 hu1_lie, ?_⟩
  have hdiff : u1 - u2 ∈ I := by
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change Ideal.Quotient.mk I.asIdeal u1 - Ideal.Quotient.mk I.asIdeal u2 = 0
    rw [show Ideal.Quotient.mk I.asIdeal u1 = q from hqu1, hqu2, sub_self]
  have hproj_diff : u1 - Superalgebra.proj (freeGrading D) d u1 ∈ I := by
    rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · have h1 : Superalgebra.proj (freeGrading D) 1 (u1 - u2) ∈ I := by
        simpa [Superalgebra.proj_apply] using hI.isHomogeneous 1 hdiff
      rw [map_sub, Superalgebra.proj_of_mem_ne _ hu2_grade (by decide), sub_zero] at h1
      rw [show u1 - Superalgebra.proj (freeGrading D) 0 u1 =
          Superalgebra.proj (freeGrading D) 1 u1 from
        sub_eq_iff_eq_add'.mpr (Superalgebra.proj_zero_add_proj_one (freeGrading D) u1).symm]
      exact h1
    · have h0 : Superalgebra.proj (freeGrading D) 0 (u1 - u2) ∈ I := by
        simpa [Superalgebra.proj_apply] using hI.isHomogeneous 0 hdiff
      rw [map_sub, Superalgebra.proj_of_mem_ne _ hu2_grade (by decide), sub_zero] at h0
      rw [show u1 - Superalgebra.proj (freeGrading D) 1 u1 =
          Superalgebra.proj (freeGrading D) 0 u1 from
        sub_eq_iff_eq_add.mpr (Superalgebra.proj_zero_add_proj_one (freeGrading D) u1).symm]
      exact h0
  rw [show Ideal.Quotient.mk I.asIdeal (Superalgebra.proj (freeGrading D) d u1) =
      Ideal.Quotient.mk I.asIdeal u1 from
    Ideal.Quotient.eq.mpr (by simpa using TwoSidedIdeal.mem_asIdeal.mpr (I.neg_mem hproj_diff))]
  exact hqu1

/-- Quotient reciprocity for graded weak $T$-ideals: if `I` is a graded weak $T$-ideal, then
`weakId D (quotientPiece (freeGrading D) I.asIdeal) (quotientLieSubalgebra D I) = I`. -/
theorem weakId_quotient_eq {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : IsGradedWeakTIdeal D I) :
    weakId D (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal)
      (quotientLieSubalgebra D I) = I := by
  refine le_antisymm (weakId_quotient_le I) fun f hf ↦ ?_
  rw [mem_weakId_iff]; intro v hv
  choose u0 hu0_g hu0_l hu0_eq using fun i ↦
    exists_lift_of_mem_quotientPiece_and_lie hI (hv.mem_grade_inl i) (hv.mem_lie (Sum.inl i))
  choose u1 hu1_g hu1_l hu1_eq using fun j ↦
    exists_lift_of_mem_quotientPiece_and_lie hI (hv.mem_grade_inr j) (hv.mem_lie (Sum.inr j))
  let φ := liftGradedPairHom (freeGrading D) (freeLieSubalgebra D) (Sum.elim u0 u1)
    ⟨fun i ↦ ⟨hu0_g i, hu0_l i⟩, fun j ↦ ⟨hu1_g j, hu1_l j⟩⟩
  have hcomp : (Ideal.Quotient.mkₐ D I.asIdeal).comp φ.toAlgHom = FreeAlgebra.lift D v := by
    refine FreeAlgebra.hom_ext <| funext fun x ↦ ?_
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    cases x with
    | inl i =>
      rw [← hu0_eq i]; congr 1
      exact liftGradedPairHom_ι (freeGrading D) (freeLieSubalgebra D) _ _ (Sum.inl i)
    | inr j =>
      rw [← hu1_eq j]; congr 1
      exact liftGradedPairHom_ι (freeGrading D) (freeLieSubalgebra D) _ _ (Sum.inr j)
  rw [← hcomp, AlgHom.comp_apply]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (TwoSidedIdeal.mem_asIdeal.mpr (hI.map_mem φ hf))

/-- For homogeneous `I`, `IsGradedWeakTIdeal D I` iff `I` is the weak identity ideal of its
quotient pair. -/
theorem isGradedWeakTIdeal_iff_of_isHomogeneous {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))}
    (hI : DirectSum.SetLike.IsHomogeneous (freeGrading D) I) :
    IsGradedWeakTIdeal D I ↔ weakId D (TauCeti.GradedAlgebra.quotientPiece (freeGrading D)
      I.asIdeal) (quotientLieSubalgebra D I) = I := by
  refine ⟨weakId_quotient_eq, fun h ↦ ?_⟩
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (freeGrading D) I.asIdeal hI
  exact h ▸ isGradedWeakTIdeal_weakId _ _

section RelFreeLift

variable {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))} {B : Type*} [Ring B] [Algebra D B]
  (ℬ : ZMod 2 → Submodule D B) [SetLike.GradedMonoid ℬ] (L₂ : LieSubalgebra D B)
  (hI : I ≤ weakId D ℬ L₂) (v : ℕ ⊕ ℕ → B) (hv : IsGradedWeakValuation ℬ L₂ v)

/-- Relatively free quotient lifting: every graded weak valuation `v` on `(ℬ, L₂)` with
`I ≤ weakId D ℬ L₂` descends to a `GradedPairHom` out of the quotient pair. -/
def relFreeQuotientLift :
    GradedPairHom (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal) ℬ
      (quotientLieSubalgebra D I) L₂ where
  toAlgHom := Ideal.Quotient.liftₐ I.asIdeal (FreeAlgebra.lift D v) fun f hf ↦
    (mem_weakId_iff.mp (hI (TwoSidedIdeal.mem_asIdeal.mp hf))) v hv
  map_mem_grade' d q hq := by
    rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff (freeGrading D) I.asIdeal).mp hq with
      ⟨f, hf_grade, rfl⟩
    exact lift_mem_of_mem_freeGrading hv.mem_grade_inl hv.mem_grade_inr hf_grade
  map_mem_lie' q hq := by
    rw [quotientLieSubalgebra_def, LieSubalgebra.mem_map] at hq
    rcases hq with ⟨f, hf_lie, rfl⟩; exact hv.lift_mem_lie hf_lie

/-- Evaluating `relFreeQuotientLift` on `Ideal.Quotient.mk I.asIdeal f` gives
`FreeAlgebra.lift D v f`. -/
@[simp, grind =] theorem relFreeQuotientLift_mk (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    relFreeQuotientLift ℬ L₂ hI v hv (Ideal.Quotient.mk I.asIdeal f) = FreeAlgebra.lift D v f :=
  rfl

/-- Uniqueness of the relatively free quotient lift on quotient generator cosets. -/
theorem relFreeQuotientLift_unique
    (φ : GradedPairHom (TauCeti.GradedAlgebra.quotientPiece (freeGrading D) I.asIdeal) ℬ
      (quotientLieSubalgebra D I) L₂)
    (hgen : ∀ x : ℕ ⊕ ℕ, φ (Ideal.Quotient.mk I.asIdeal (FreeAlgebra.ι D x)) = v x) :
    φ = relFreeQuotientLift ℬ L₂ hI v hv := by
  ext q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [relFreeQuotientLift_mk]
  have hcomp : φ.toAlgHom.comp (Ideal.Quotient.mkₐ D I.asIdeal) = FreeAlgebra.lift D v := by
    ext x; simpa using hgen x
  exact AlgHom.congr_fun hcomp f

end RelFreeLift

variable (D)

/-- `f` is a weak graded consequence of `S` if `f ∈ gradedWeakTIdealSpan D S`. -/
def IsWeakConsequence (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) (f : FreeAlgebra D (ℕ ⊕ ℕ)) : Prop :=
  f ∈ gradedWeakTIdealSpan D S
/-- Definitional unfolding of `GradedPair.IsWeakConsequence`. -/
theorem isWeakConsequence_def (S : Set (FreeAlgebra D (ℕ ⊕ ℕ))) (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
    IsWeakConsequence D S f = (f ∈ gradedWeakTIdealSpan D S) := rfl
/-- Two polynomials `f` and `g` are equivalent as weak graded identities if they generate the same
graded weak $T$-ideal. -/
def WeakIdentityEquiv (f g : FreeAlgebra D (ℕ ⊕ ℕ)) : Prop :=
  gradedWeakTIdealSpan D {f} = gradedWeakTIdealSpan D {g}
/-- Definitional unfolding of `GradedPair.WeakIdentityEquiv`. -/
theorem weakIdentityEquiv_def (f g : FreeAlgebra D (ℕ ⊕ ℕ)) :
    WeakIdentityEquiv D f g = (gradedWeakTIdealSpan D {f} = gradedWeakTIdealSpan D {g}) := rfl

variable {D}

/-- Two polynomials are equivalent as weak graded identities iff each follows from the other. -/
theorem weakIdentityEquiv_iff {f g : FreeAlgebra D (ℕ ⊕ ℕ)} :
    WeakIdentityEquiv D f g ↔ IsWeakConsequence D {g} f ∧ IsWeakConsequence D {f} g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hfg, hgf⟩ ↦ le_antisymm ?_ ?_⟩
  · rw [IsWeakConsequence, ← h]; exact subset_gradedWeakTIdealSpan {f} (Set.mem_singleton f)
  · rw [IsWeakConsequence, h]; exact subset_gradedWeakTIdealSpan {g} (Set.mem_singleton g)
  · exact (gradedWeakTIdealSpan_le_iff (isGradedWeakTIdeal_gradedWeakTIdealSpan {g})).mpr
      (Set.singleton_subset_iff.mpr hfg)
  · exact (gradedWeakTIdealSpan_le_iff (isGradedWeakTIdeal_gradedWeakTIdealSpan {f})).mpr
      (Set.singleton_subset_iff.mpr hgf)

/-- Weak-identity equivalence `WeakIdentityEquiv D` is an equivalence relation. -/
theorem equivalence_weakIdentityEquiv : Equivalence (WeakIdentityEquiv D) where
  refl _ := rfl; symm h := h.symm; trans h1 h2 := h1.trans h2

end QuotientPair

end GradedPairMor

/-! ### 3. The graded pair $(M_2(D), sl_2(D))$ and basic identities -/

section MatrixSlTwo

attribute [local instance 100] LieRing.ofAssociativeRing

variable (D : Type*) [CommRing D]

/-- `Superalgebra.proj (checkerboardGrading D)` agrees with `Superalgebra.checkerboardProj D`. -/
theorem proj_checkerboardGrading_eq (d : ZMod 2) (M : Matrix (Fin 2) (Fin 2) D) :
    Superalgebra.proj (Superalgebra.checkerboardGrading D) d M =
      Superalgebra.checkerboardProj D d M := by
  have hsum : M = Superalgebra.checkerboardProj D 0 M + Superalgebra.checkerboardProj D 1 M := by
    ext i j; rcases Superalgebra.eq_zero_or_eq_one
        (Superalgebra.finTwoParity i + Superalgebra.finTwoParity j) with h | h <;> simp [h]
  rw [proj_eq_of_add (Superalgebra.checkerboardGrading D)
    (Superalgebra.checkerboardProj_mem D 0 M) (Superalgebra.checkerboardProj_mem D 1 M) hsum d]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl <;> simp

/-- `sl (Fin 2) D` is homogeneous with respect to `Superalgebra.checkerboardGrading D`. -/
instance instIsHomogeneousLieSubalgebraCheckerboardSl :
    IsHomogeneousLieSubalgebra (Superalgebra.checkerboardGrading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D) where
  proj_mem d M hM := by
    have htr : Matrix.trace M = 0 := hM
    rw [proj_checkerboardGrading_eq]; change Matrix.trace (Superalgebra.checkerboardProj D d M) = 0
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Superalgebra.checkerboardProj_apply]
    rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
    · simpa [Matrix.trace, Fin.sum_univ_two, zmod2_one_add_one] using htr
    · simp

variable {D}

/-- Traceless diagonal `2 × 2` matrix `diag(a, -a)` over `D`. -/
def diagSlMat (a : D) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then -a else 0
/-- Off-diagonal `2 × 2` matrix with `(0, 1)` entry `b` and `(1, 0)` entry `c`. -/
def offDiagMat (b c : D) : Matrix (Fin 2) (Fin 2) D :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 0 then c else 0
/-- Entry evaluation of `diagSlMat a`. -/
@[simp, grind =] theorem diagSlMat_apply (a : D) (i j : Fin 2) :
    diagSlMat a i j = if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then -a else 0 := rfl
/-- Entry evaluation of `offDiagMat b c`. -/
@[simp, grind =] theorem offDiagMat_apply (b c : D) (i j : Fin 2) :
    offDiagMat b c i j = if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 0 then c else 0 := rfl
/-- Every `diagSlMat a` lies in `Superalgebra.checkerboardGrading D 0`. -/
theorem diagSlMat_mem_checkerboardGrading_zero (a : D) :
    diagSlMat a ∈ Superalgebra.checkerboardGrading D 0 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp
/-- Every `diagSlMat a` lies in `LieAlgebra.SpecialLinear.sl (Fin 2) D`. -/
@[simp] theorem diagSlMat_mem_sl (a : D) :
    diagSlMat a ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D := by
  change Matrix.trace (diagSlMat a) = 0; simp [Matrix.trace, Fin.sum_univ_two]
/-- Every `offDiagMat b c` lies in `Superalgebra.checkerboardGrading D 1`. -/
theorem offDiagMat_mem_checkerboardGrading_one (b c : D) :
    offDiagMat b c ∈ Superalgebra.checkerboardGrading D 1 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hij | simp
/-- Every `offDiagMat b c` lies in `LieAlgebra.SpecialLinear.sl (Fin 2) D`. -/
@[simp] theorem offDiagMat_mem_sl (b c : D) :
    offDiagMat b c ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D := by
  change Matrix.trace (offDiagMat b c) = 0; simp [Matrix.trace, Fin.sum_univ_two]

/-- Characterization of the even component `checkerboardGrading D 0 ⊓ sl (Fin 2) D`. -/
theorem mem_checkerboardGrading_zero_and_sl_iff {M : Matrix (Fin 2) (Fin 2) D} :
    M ∈ Superalgebra.checkerboardGrading D 0 ∧ M ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D ↔
      ∃ a : D, M = diagSlMat a := by
  refine ⟨fun ⟨h0, hsl⟩ ↦ ⟨M 0 0, Matrix.ext fun i j ↦ ?_⟩, ?_⟩
  · have htr : Matrix.trace M = 0 := hsl; rw [Matrix.trace, Fin.sum_univ_two] at htr
    have h01 := h0 0 1 (by decide); have h10 := h0 1 0 (by decide)
    have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]
  · rintro ⟨a, rfl⟩; exact ⟨diagSlMat_mem_checkerboardGrading_zero a, diagSlMat_mem_sl a⟩

/-- Characterization of the odd component `checkerboardGrading D 1 ⊓ sl (Fin 2) D`. -/
theorem mem_checkerboardGrading_one_and_sl_iff {M : Matrix (Fin 2) (Fin 2) D} :
    M ∈ Superalgebra.checkerboardGrading D 1 ∧ M ∈ LieAlgebra.SpecialLinear.sl (Fin 2) D ↔
      ∃ b c : D, M = offDiagMat b c := by
  refine ⟨fun ⟨h1, _⟩ ↦ ⟨M 0 1, M 1 0, Matrix.ext fun i j ↦ ?_⟩, ?_⟩
  · have h00 := h1 0 0 (by decide); have h11 := h1 1 1 (by decide)
    fin_cases i <;> fin_cases j <;> simp [h00, h11]
  · rintro ⟨b, c, rfl⟩; exact ⟨offDiagMat_mem_checkerboardGrading_one b c, offDiagMat_mem_sl b c⟩

variable (D)

/-- The even commutator polynomial $y_0 y_1 - y_1 y_0$. -/
def commutatorYY : FreeAlgebra D (ℕ ⊕ ℕ) := yVar D 0 * yVar D 1 - yVar D 1 * yVar D 0
/-- The odd triple polynomial $z_0 z_1 z_2 - z_2 z_1 z_0$. -/
def tripleZZZ : FreeAlgebra D (ℕ ⊕ ℕ) :=
  zVar D 0 * zVar D 1 * zVar D 2 - zVar D 2 * zVar D 1 * zVar D 0
/-- The mixed anticommutator polynomial $y_0 z_0 + z_0 y_0$. -/
def antiCommYZ : FreeAlgebra D (ℕ ⊕ ℕ) := yVar D 0 * zVar D 0 + zVar D 0 * yVar D 0
/-- Definitional unfolding of `GradedPair.commutatorYY`. -/
theorem commutatorYY_def : commutatorYY D = yVar D 0 * yVar D 1 - yVar D 1 * yVar D 0 := rfl
/-- Definitional unfolding of `GradedPair.tripleZZZ`. -/
theorem tripleZZZ_def :
    tripleZZZ D = zVar D 0 * zVar D 1 * zVar D 2 - zVar D 2 * zVar D 1 * zVar D 0 := rfl
/-- Definitional unfolding of `GradedPair.antiCommYZ`. -/
theorem antiCommYZ_def : antiCommYZ D = yVar D 0 * zVar D 0 + zVar D 0 * yVar D 0 := rfl
/-- The basic generating set `{commutatorYY D, tripleZZZ D, antiCommYZ D}`. -/
def basisGenerators : Set (FreeAlgebra D (ℕ ⊕ ℕ)) := {commutatorYY D, tripleZZZ D, antiCommYZ D}
/-- The graded weak $T$-ideal `basisIdeal D` generated by `basisGenerators D`. -/
def basisIdeal : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
  gradedWeakTIdealSpan D (basisGenerators D)
/-- Definitional unfolding of `GradedPair.basisIdeal`. -/
theorem basisIdeal_def : basisIdeal D = gradedWeakTIdealSpan D (basisGenerators D) := rfl

/-- `commutatorYY D` is homogeneous of parity `0`. -/
theorem commutatorYY_mem_freeGrading : commutatorYY D ∈ freeGrading D 0 :=
  (freeGrading D 0).sub_mem
    (zero_add (0 : ZMod 2) ▸
      SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D 0) (yVar_mem_freeGrading D 1))
    (zero_add (0 : ZMod 2) ▸
      SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D 1) (yVar_mem_freeGrading D 0))

/-- `tripleZZZ D` is homogeneous of parity `1`. -/
theorem tripleZZZ_mem_freeGrading : tripleZZZ D ∈ freeGrading D 1 := by
  have h111 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
  exact (freeGrading D 1).sub_mem
    (h111 ▸ SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (zVar_mem_freeGrading D 0) (zVar_mem_freeGrading D 1))
      (zVar_mem_freeGrading D 2))
    (h111 ▸ SetLike.GradedMul.mul_mem
      (SetLike.GradedMul.mul_mem (zVar_mem_freeGrading D 2) (zVar_mem_freeGrading D 1))
      (zVar_mem_freeGrading D 0))

/-- `antiCommYZ D` is homogeneous of parity `1`. -/
theorem antiCommYZ_mem_freeGrading : antiCommYZ D ∈ freeGrading D 1 :=
  (freeGrading D 1).add_mem
    (zero_add (1 : ZMod 2) ▸
      SetLike.GradedMul.mul_mem (yVar_mem_freeGrading D 0) (zVar_mem_freeGrading D 0))
    (add_zero (1 : ZMod 2) ▸
      SetLike.GradedMul.mul_mem (zVar_mem_freeGrading D 0) (yVar_mem_freeGrading D 0))

/-- Every generator in `basisGenerators D` is homogeneous for `freeGrading D`. -/
theorem isHomogeneous_basisGenerators :
    ∀ f ∈ basisGenerators D, SetLike.IsHomogeneousElem (freeGrading D) f := by
  rintro _ (rfl | rfl | rfl)
  · exact ⟨0, commutatorYY_mem_freeGrading D⟩
  · exact ⟨1, tripleZZZ_mem_freeGrading D⟩
  · exact ⟨1, antiCommYZ_mem_freeGrading D⟩

/-- `[y₀, y₁]` is a weak graded identity of `(M₂(D), sl₂(D))`. -/
theorem commutatorYY_mem_weakId_sl2 : commutatorYY D ∈
    weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  rw [mem_weakId_iff]; intro v hv
  obtain ⟨a0, ha0⟩ := mem_checkerboardGrading_zero_and_sl_iff.mp (hv.1 0)
  obtain ⟨a1, ha1⟩ := mem_checkerboardGrading_zero_and_sl_iff.mp (hv.1 1)
  simp only [commutatorYY, map_sub, map_mul, lift_yVar, ha0, ha1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- `z₀ z₁ z₂ - z₂ z₁ z₀` is a weak graded identity of `(M₂(D), sl₂(D))`. -/
theorem tripleZZZ_mem_weakId_sl2 : tripleZZZ D ∈
    weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  rw [mem_weakId_iff]; intro v hv
  obtain ⟨b0, c0, h0⟩ := mem_checkerboardGrading_one_and_sl_iff.mp (hv.2 0)
  obtain ⟨b1, c1, h1⟩ := mem_checkerboardGrading_one_and_sl_iff.mp (hv.2 1)
  obtain ⟨b2, c2, h2⟩ := mem_checkerboardGrading_one_and_sl_iff.mp (hv.2 2)
  simp only [tripleZZZ, map_sub, map_mul, lift_zVar, h0, h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- `y₀ z₀ + z₀ y₀` is a weak graded identity of `(M₂(D), sl₂(D))`. -/
theorem antiCommYZ_mem_weakId_sl2 : antiCommYZ D ∈
    weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  rw [mem_weakId_iff]; intro v hv
  obtain ⟨a0, ha0⟩ := mem_checkerboardGrading_zero_and_sl_iff.mp (hv.1 0)
  obtain ⟨b0, c0, hb0⟩ := mem_checkerboardGrading_one_and_sl_iff.mp (hv.2 0)
  simp only [antiCommYZ, map_add, map_mul, lift_yVar, lift_zVar, ha0, hb0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- Over every commutative ring `D`, `basisIdeal D ≤ weakId D (checkerboardGrading D) (sl 2 D)`.
-/
theorem basisIdeal_le_weakId_sl2 : basisIdeal D ≤
    weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  refine (gradedWeakTIdealSpan_le_iff (isGradedWeakTIdeal_weakId _ _)).mpr ?_
  rintro _ (rfl | rfl | rfl)
  · exact commutatorYY_mem_weakId_sl2 D
  · exact tripleZZZ_mem_weakId_sl2 D
  · exact antiCommYZ_mem_weakId_sl2 D

/-- General-index even commutator `yᵢ yⱼ - yⱼ yᵢ` lies in `basisIdeal D`. -/
theorem yVar_commutator_mem_basisIdeal (i j : ℕ) :
    yVar D i * yVar D j - yVar D j * yVar D i ∈ basisIdeal D := by
  let u := Sum.elim (fun n : ℕ ↦ if n = 0 then yVar D i else yVar D j) (zVar D)
  have hu : IsGradedWeakValuation (freeGrading D) (freeLieSubalgebra D) u :=
    ⟨fun n ↦ by
      dsimp [u]; split_ifs <;> exact ⟨yVar_mem_freeGrading D _, yVar_mem_freeLieSubalgebra D _⟩,
     fun n ↦ ⟨zVar_mem_freeGrading D n, zVar_mem_freeLieSubalgebra D n⟩⟩
  let φ := liftGradedPairHom (freeGrading D) (freeLieSubalgebra D) u hu
  have hφ : φ (commutatorYY D) = yVar D i * yVar D j - yVar D j * yVar D i := by
    simp [φ, u, commutatorYY]
  exact hφ ▸ apply_mem_gradedWeakTIdealSpan (by simp [basisGenerators]) φ

/-- General-index odd triple relation `zᵢ zⱼ zₖ - zₖ zⱼ zᵢ` lies in `basisIdeal D`. -/
theorem zVar_triple_mem_basisIdeal (i j k : ℕ) :
    zVar D i * zVar D j * zVar D k - zVar D k * zVar D j * zVar D i ∈ basisIdeal D := by
  let u := Sum.elim (yVar D)
    (fun n : ℕ ↦ if n = 0 then zVar D i else if n = 1 then zVar D j else zVar D k)
  have hu : IsGradedWeakValuation (freeGrading D) (freeLieSubalgebra D) u :=
    ⟨fun n ↦ ⟨yVar_mem_freeGrading D n, yVar_mem_freeLieSubalgebra D n⟩,
     fun n ↦ by
       dsimp [u]; split_ifs <;> exact ⟨zVar_mem_freeGrading D _, zVar_mem_freeLieSubalgebra D _⟩⟩
  let φ := liftGradedPairHom (freeGrading D) (freeLieSubalgebra D) u hu
  have hφ : φ (tripleZZZ D) = zVar D i * zVar D j * zVar D k - zVar D k * zVar D j * zVar D i := by
    simp [φ, u, tripleZZZ]
  exact hφ ▸ apply_mem_gradedWeakTIdealSpan (by simp [basisGenerators]) φ

/-- General-index anticommutator `yᵢ zⱼ + zⱼ yᵢ` lies in `basisIdeal D`. -/
theorem yVar_zVar_antiComm_mem_basisIdeal (i j : ℕ) :
    yVar D i * zVar D j + zVar D j * yVar D i ∈ basisIdeal D := by
  let u : ℕ ⊕ ℕ → FreeAlgebra D (ℕ ⊕ ℕ) := Sum.elim (fun _ ↦ yVar D i) (fun _ ↦ zVar D j)
  have hu : IsGradedWeakValuation (freeGrading D) (freeLieSubalgebra D) u :=
    ⟨fun _ ↦ ⟨yVar_mem_freeGrading D i, yVar_mem_freeLieSubalgebra D i⟩,
     fun _ ↦ ⟨zVar_mem_freeGrading D j, zVar_mem_freeLieSubalgebra D j⟩⟩
  let φ := liftGradedPairHom (freeGrading D) (freeLieSubalgebra D) u hu
  have hφ : φ (antiCommYZ D) = yVar D i * zVar D j + zVar D j * yVar D i := by
    simp [φ, u, antiCommYZ]
  exact hφ ▸ apply_mem_gradedWeakTIdealSpan (by simp [basisGenerators]) φ

/-- Over any nontrivial commutative ring `D`, `y₀ ∉ weakId D (checkerboardGrading D) (sl 2 D)`.
-/
theorem yVar_zero_notMem_weakId_sl2 [Nontrivial D] : yVar D 0 ∉
    weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) := by
  rw [mem_weakId_iff]; intro hsat
  let v : ℕ ⊕ ℕ → Matrix (Fin 2) (Fin 2) D :=
    Sum.elim (fun i ↦ if i = 0 then diagSlMat 1 else 0) (fun _ ↦ 0)
  have hv : IsGradedWeakValuation (Superalgebra.checkerboardGrading D)
      (LieAlgebra.SpecialLinear.sl (Fin 2) D) v := by
    refine ⟨fun i ↦ ?_, fun _ ↦ ⟨Submodule.zero_mem _, LieSubalgebra.zero_mem _⟩⟩
    by_cases hi : i = 0
    · simp only [v, Sum.elim_inl, hi, ↓reduceIte]
      exact ⟨diagSlMat_mem_checkerboardGrading_zero 1, diagSlMat_mem_sl 1⟩
    · simp only [v, Sum.elim_inl, hi, ↓reduceIte]
      exact ⟨Submodule.zero_mem _, LieSubalgebra.zero_mem _⟩
  have h00 : (FreeAlgebra.lift D v (yVar D 0)) 0 0 = 0 := congrFun (congrFun (hsat v hv) 0) 0
  simp [v] at h00

end MatrixSlTwo

end GradedPair

end Papers.arxiv_2402_13982
