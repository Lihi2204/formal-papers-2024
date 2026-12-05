module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.MotzkinGeneratingFunctions
public import Papers.arxiv_2406_16417.PyramidBijections
public import Papers.arxiv_2406_16417.StackedAnimals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Directed Animal, Pyramid, and Stacked Animal Generating Functions

Formalization of Section 2 (`\label{sec:generating_functions}`) and the minimal-dimer
expectation asymptotic of Florian Schager and Michael Wallner, *A Bijection between Stacked
Directed Polyominoes and Motzkin Paths with Alternative Catastrophes* (`arXiv:2406.16417v2`),
proved under standard Lean axioms.

## Source correspondence

- `arXiv_v2.tex` lines 405–418 (`\label{thm:gf_directed_animals}`,
  `\label{eq:gf_pyramids}`): generating functions `Q(z)` of strict half-pyramids, `P(z, u)` of
  strict pyramids with `u` marking `rightWidth`, and `P(z, 1)` of directed animals.
- `arXiv_v2.tex` lines 420–430: trivariate generating function
  `S(z, u, t)` of stacked pyramids / stacked directed animals with `u` marking `stackedRightWidth`
  and `t` marking the number of minimal dimers.
- `arXiv_v2.tex` lines 432–466 (`\label{eq:Qs}`, `\label{eq:Ps}`,
  `\label{eq:S}`): identities `Q(z) = z E_M(z)`, `F(z, u) = E_M(z) / (1 - u z E_M(z))`,
  `S(z, 1, 1) = z E_M(z) / (1 - z M_M(z)) = z E_cat(z)`, and radical equation for `S(z)`.
- `arXiv_v2.tex` line 631 (citing Bousquet-Mélou and Rechnitzer,
  *LatticeAnimals*, Proposition 2): minimal-dimer generating function `G_min(z) = ∂_t S(z, 1, 1)`
  and asymptotic expectation ratio `E[K_n] / n → 3 / 28`.

## Formalization notes

- Line 428 (`thm_gf_stacked_literal_false`): the univariate formula writes `(1 - z)(1 - 3z)` in the
  numerator instead of `(1 - 2z)(1 - 3z)`, giving `[z^1] = 1 ≠ 0` in the cleared equation.
- Line 464 (`stackedPyramidSeries_eq_X_mul_meanderTotalSeries_false`): the final equality claims
  `S(z, 1, 1) = z M_M(z)` instead of `z E_M(z) / (1 - z M_M(z)) = z E_cat(z)`, giving
  `[z^3] S = 6 ≠ 5 = [z^3] (z M_M(z))`.
-/

public section

namespace Papers.arxiv_2406_16417

open Filter Asymptotics
open scoped PowerSeries Topology Asymptotics

/-! ### 1. Strict half-pyramids, strict pyramids, and `thm:gf_directed_animals` -/

/-- Generating series `Q(z)` of strict half-pyramids (`StrictHalfPyramid n`) by number of
dimers. -/
noncomputable def halfPyramidSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (StrictHalfPyramid n) : R)

/-- Unfolding formula for `halfPyramidSeries`. -/
theorem halfPyramidSeries_def (R : Type*) [CommSemiring R] :
    halfPyramidSeries R = PowerSeries.mk fun n ↦ (Fintype.card (StrictHalfPyramid n) : R) := by
  rfl

@[simp] theorem coeff_halfPyramidSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (halfPyramidSeries R) = (Fintype.card (StrictHalfPyramid n) : R) := by
  simp [halfPyramidSeries_def]

private theorem isEmpty_strictHalfPyramid_zero : IsEmpty (StrictHalfPyramid 0) :=
  ⟨fun Q ↦ IsEmpty.false Q.1⟩

/-- Identity `Q(z) = z E_M(z)` relating strict half-pyramids and classical Motzkin excursions. -/
theorem halfPyramidSeries_eq_X_mul_excursionSeries (R : Type*) [CommSemiring R] :
    halfPyramidSeries R = PowerSeries.X * excursionSeries R motzkinStepSet := by
  ext n
  cases n with
  | zero =>
    have := isEmpty_strictHalfPyramid_zero
    simp
  | succ m =>
    rw [coeff_halfPyramidSeries, PowerSeries.coeff_succ_X_mul, coeff_excursionSeries,
      Fintype.card_congr (strictHalfPyramidEquivMotzkinExcursion m)]

/-- Equation `Q(z) = z M(z)` (`\label{eq:Qs}`) expressing strict half-pyramids via `motzkinSeries`.
-/
theorem halfPyramidSeries_eq_X_mul_motzkinSeries (R : Type*) [CommSemiring R] :
    halfPyramidSeries R = PowerSeries.X * PowerSeries.motzkinSeries R := by
  rw [halfPyramidSeries_eq_X_mul_excursionSeries, excursionSeries_motzkin]

/-- Radical formula `2z Q(z) = 1 - z - √(1 - 2z - 3z²)` for strict half-pyramids. -/
theorem two_mul_X_mul_halfPyramidSeries (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * halfPyramidSeries R =
      1 - PowerSeries.X - PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  rw [halfPyramidSeries_eq_X_mul_motzkinSeries]
  exact two_mul_X_mul_motzkinSmallBranch R

/-- Bivariate generating series `F(z, u) ∈ R[u]⟦z⟧` of horizontal-catastrophe Motzkin excursions,
with `z` marking length and `u` marking `horizCatCount`. -/
noncomputable def horizCatBivarSeries (R : Type*) [CommSemiring R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ w : { w : MotzkinCatExcursion n // w.HasOnlyHorizCat },
      (Polynomial.X : Polynomial R) ^ horizCatCount w.1

/-- Unfolding formula for `horizCatBivarSeries`. -/
theorem horizCatBivarSeries_def (R : Type*) [CommSemiring R] :
    horizCatBivarSeries R = PowerSeries.mk fun n ↦
      ∑ w : { w : MotzkinCatExcursion n // w.HasOnlyHorizCat },
        (Polynomial.X : Polynomial R) ^ horizCatCount w.1 := by rfl

@[simp] theorem coeff_horizCatBivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (horizCatBivarSeries R) =
      ∑ w : { w : MotzkinCatExcursion n // w.HasOnlyHorizCat },
        (Polynomial.X : Polynomial R) ^ horizCatCount w.1 := by
  simp [horizCatBivarSeries_def]

/-- Bivariate generating series `P(z, u) ∈ R[u]⟦z⟧` of strict pyramids (`StrictPyramid n`),
with `z` marking number of dimers and `u` marking `rightWidth`. -/
noncomputable def pyramidRightWidthBivarSeries (R : Type*) [CommSemiring R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P : StrictPyramid n, (Polynomial.X : Polynomial R) ^ rightWidth P.1

/-- Unfolding formula for `pyramidRightWidthBivarSeries`. -/
theorem pyramidRightWidthBivarSeries_def (R : Type*) [CommSemiring R] :
    pyramidRightWidthBivarSeries R = PowerSeries.mk fun n ↦
      ∑ P : StrictPyramid n, (Polynomial.X : Polynomial R) ^ rightWidth P.1 := by rfl

@[simp] theorem coeff_pyramidRightWidthBivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (pyramidRightWidthBivarSeries R) =
      ∑ P : StrictPyramid n, (Polynomial.X : Polynomial R) ^ rightWidth P.1 := by
  simp [pyramidRightWidthBivarSeries_def]

/-- Shift relation `P(z, u) = z F(z, u)` from `strictPyramidEquivHorizCatExcursion`. -/
theorem pyramidRightWidthBivarSeries_eq_X_mul_horizCatBivarSeries (R : Type*) [CommSemiring R] :
    pyramidRightWidthBivarSeries R = PowerSeries.X * horizCatBivarSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_pyramidRightWidthBivarSeries, PowerSeries.coeff_succ_X_mul, coeff_horizCatBivarSeries]
    refine Fintype.sum_equiv (strictPyramidEquivHorizCatExcursion m)
      (fun P ↦ (Polynomial.X : Polynomial R) ^ rightWidth P.1)
      (fun w ↦ (Polynomial.X : Polynomial R) ^ horizCatCount w.1) fun P ↦ ?_
    rw [horizCatCount_strictPyramidEquivHorizCatExcursion m P]

private theorem horizCatCount_horizCatExcursionDecompEquiv_symm_inl (m : ℕ)
    (e : Excursion motzkinStepSet (m + 1)) :
    horizCatCount ((horizCatExcursionDecompEquiv m).symm (Sum.inl e)).1 = 0 := by
  let W := { w : MotzkinCatExcursion (m + 1) // w.HasOnlyHorizCat }
  let Z := { w : W // horizCatCount w.1 = 0 }
  have hno_iff : ∀ w : W, horizCatCount w.1 = 0 ↔ w.1.HasNoCat := by
    intro w
    refine ⟨fun hz ↦ (CatMeander.hasNoCat_iff _).mpr fun i ↦ ?_, horizCatCount_eq_zero_of_hasNoCat⟩
    have hro := (CatMeander.hasOnlyHorizCat_iff _).mp w.2 i
    cases hst : w.1.step i with
    | reg s hs => exact CatStep.isReg_reg s hs
    | cat s =>
      rw [hst, CatStep.isRegOrHorizCat_cat] at hro
      subst hro
      have hflt : (Finset.univ.filter fun j : Fin (m + 1) ↦ w.1.step j = .cat 0).card = 0 := by
        simpa [horizCatCount_def] using hz
      have hi : i ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ w.1.step j = .cat 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hst⟩
      rw [Finset.card_eq_zero] at hflt
      exact False.elim (by simp [hflt] at hi)
  let eZW : Z ≃ Excursion motzkinStepSet (m + 1) :=
    { toFun := fun z ↦ (excursionEquivMeanderAtZero motzkinStepSet (m + 1)).symm
        (hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0 ⟨z.1.1, (hno_iff z.1).mp z.2⟩)
      invFun := fun x ↦ ⟨excursionToHorizCatExcursion (m + 1) x, by
        rw [excursionToHorizCatExcursion_val]
        exact horizCatCount_eq_zero_of_hasNoCat
          ((hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0).symm _).2⟩
      left_inv := fun z ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        rw [excursionToHorizCatExcursion_val, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      right_inv := fun x ↦ by
        dsimp only
        have heq : (⟨(excursionToHorizCatExcursion (m + 1) x).1,
            (hno_iff (excursionToHorizCatExcursion (m + 1) x)).mp
              (horizCatCount_eq_zero_of_hasNoCat (by
                rw [excursionToHorizCatExcursion_val]
                exact ((hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0).symm _).2))⟩ :
            { v : CatMeander motzkinStepSet (m + 1) 0 0 // v.HasNoCat }) =
            (hasNoCatEquivMeanderAt motzkinStepSet (m + 1) 0).symm
              (excursionEquivMeanderAtZero motzkinStepSet (m + 1) x) :=
          Subtype.ext (excursionToHorizCatExcursion_val (m + 1) x)
        rw [heq, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  have hcard : Fintype.card Z = Fintype.card (Excursion motzkinStepSet (m + 1)) :=
    Fintype.card_congr eZW
  have hg_exists : ∀ z : Z, ∃ x : Excursion motzkinStepSet (m + 1),
      horizCatExcursionDecompEquiv m z.1 = Sum.inl x := fun z ↦ by
    cases h : horizCatExcursionDecompEquiv m z.1 with
    | inl x => exact ⟨x, rfl⟩
    | inr p =>
      rcases p with ⟨k, x, w'⟩
      have hz : z.1 = (horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, x, w'⟩) :=
        (Equiv.eq_symm_apply _).mpr h
      have hcnt : horizCatCount z.1.1 = 0 := z.2
      rw [hz, horizCatExcursionDecompEquiv_symm_inr, horizCatCount_appendCast,
        horizCatCount_snoc] at hcnt
      simp at hcnt
  let g : Z → Excursion motzkinStepSet (m + 1) := fun z ↦ Classical.choose (hg_exists z)
  have hg_spec : ∀ z : Z, horizCatExcursionDecompEquiv m z.1 = Sum.inl (g z) :=
    fun z ↦ Classical.choose_spec (hg_exists z)
  have hg_inj : Function.Injective g := fun z₁ z₂ hgz ↦ by
    apply Subtype.ext
    apply (horizCatExcursionDecompEquiv m).injective
    rw [hg_spec z₁, hg_spec z₂, hgz]
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩
  obtain ⟨z, rfl⟩ := hbij.2 e
  have hz_eq : (horizCatExcursionDecompEquiv m).symm (Sum.inl (g z)) = z.1 :=
    (Equiv.symm_apply_eq _).mpr (hg_spec z).symm
  rw [hz_eq]
  exact z.2

/-- Semiring decomposition `F(z, u) = E_M(z) + u Q(z) F(z, u)` for horizontal-catastrophe Motzkin
excursions. -/
theorem horizCatBivarSeries_eq (R : Type*) [CommSemiring R] :
    horizCatBivarSeries R = (excursionSeries R motzkinStepSet).map Polynomial.C +
      PowerSeries.C (Polynomial.X : Polynomial R) * (halfPyramidSeries R).map Polynomial.C *
        horizCatBivarSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    have hcard0 : Fintype.card { w : MotzkinCatExcursion 0 // w.HasOnlyHorizCat } = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨.nil 0, CatMeander.hasOnlyHorizCat_nil 0⟩, fun ⟨w, _⟩ ↦ by cases w; rfl⟩
    have he0 : Fintype.card (Excursion motzkinStepSet 0) = 1 := by
      rw [card_excursion_motzkin, Nat.motzkin_zero]
    have hw0 : ∀ w : { w : MotzkinCatExcursion 0 // w.HasOnlyHorizCat },
        horizCatCount w.1 = 0 := fun ⟨w, _⟩ ↦ by cases w; simp
    have h0Q : PowerSeries.coeff 0 (halfPyramidSeries R) = 0 := by
      have := isEmpty_strictHalfPyramid_zero
      simp
    simp only [coeff_horizCatBivarSeries, map_add, PowerSeries.coeff_map, coeff_excursionSeries,
      he0, Nat.cast_one, map_one, mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0Q, map_zero, zero_mul, mul_zero,
      add_zero]
    simp [hw0, hcard0]
  | succ m =>
    have hsum : PowerSeries.coeff (m + 1) (horizCatBivarSeries R) =
        (Fintype.card (Excursion motzkinStepSet (m + 1)) : Polynomial R) +
          ∑ k : Fin (m + 1), (Fintype.card (Excursion motzkinStepSet k.1) : Polynomial R) *
            ((Polynomial.X : Polynomial R) *
              PowerSeries.coeff (m - k.1) (horizCatBivarSeries R)) := by
      rw [coeff_horizCatBivarSeries,
        ← Fintype.sum_equiv (horizCatExcursionDecompEquiv m).symm _ _ (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp [horizCatCount_horizCatExcursionDecompEquiv_symm_inl]
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        have hcount : ∀ (e : Excursion motzkinStepSet k.1)
            (w' : { u : MotzkinCatExcursion (m - k.1) // u.HasOnlyHorizCat }),
            horizCatCount ((horizCatExcursionDecompEquiv m).symm (Sum.inr ⟨k, e, w'⟩)).1 =
              1 + horizCatCount w'.1 := fun e w' ↦ by
          rw [horizCatExcursionDecompEquiv_symm_inr, horizCatCount_appendCast, horizCatCount_snoc,
            horizCatCount_eq_zero_of_hasNoCat
              ((hasNoCatEquivMeanderAt motzkinStepSet k.1 0).symm _).2]
          simp
        simp only [hcount, pow_add, pow_one, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, coeff_horizCatBivarSeries]
        ring
    rw [hsum, map_add, PowerSeries.coeff_map, coeff_excursionSeries,
      show ((Fintype.card (Excursion motzkinStepSet (m + 1)) : ℕ) : Polynomial R) =
        Polynomial.C (Fintype.card (Excursion motzkinStepSet (m + 1)) : R) by simp]
    refine congrArg (_ + ·) ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    have h0Q : PowerSeries.coeff 0 (halfPyramidSeries R) = 0 := by
      have := isEmpty_strictHalfPyramid_zero
      simp
    simp only [PowerSeries.coeff_map, h0Q, map_zero, zero_mul, add_zero]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ (Polynomial.X : Polynomial R) *
      (Polynomial.C (PowerSeries.coeff (k + 1) (halfPyramidSeries R)) *
        PowerSeries.coeff (m + 1 - (k + 1)) (horizCatBivarSeries R))) (m + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_halfPyramidSeries, Fintype.card_congr (strictHalfPyramidEquivMotzkinExcursion k.1),
      Nat.succ_sub_succ_eq_sub, show ((Fintype.card (Excursion motzkinStepSet k.1) : ℕ) :
        Polynomial R) = Polynomial.C (Fintype.card (Excursion motzkinStepSet k.1) : R) by simp]
    ring

/-- Cleared bivariate identity `(1 - u Q(z)) F(z, u) = E_M(z)` (`\label{eq:Ps}`). -/
theorem one_sub_u_halfPyramid_mul_horizCatBivarSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (Polynomial.X : Polynomial R) * (halfPyramidSeries R).map Polynomial.C) *
        horizCatBivarSeries R =
      (excursionSeries R motzkinStepSet).map Polynomial.C := by
  linear_combination horizCatBivarSeries_eq R

/-- Cleared bivariate generating equation `(1 - u Q(z)) P(z, u) = Q(z)` (`\label{eq:gf_pyramids}`)
for strict pyramids. -/
theorem one_sub_u_halfPyramid_mul_pyramidRightWidthBivarSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (Polynomial.X : Polynomial R) * (halfPyramidSeries R).map Polynomial.C) *
        pyramidRightWidthBivarSeries R =
      (halfPyramidSeries R).map Polynomial.C := by
  rw [pyramidRightWidthBivarSeries_eq_X_mul_horizCatBivarSeries, ← mul_assoc,
    mul_comm _ PowerSeries.X, mul_assoc PowerSeries.X,
    one_sub_u_halfPyramid_mul_horizCatBivarSeries,
    halfPyramidSeries_eq_X_mul_excursionSeries, map_mul, PowerSeries.map_X]

/-- Univariate generating series `P(z, 1)` of strict pyramids (`StrictPyramid n`) by number of
dimers. -/
noncomputable def pyramidTotalSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (StrictPyramid n) : R)

/-- Unfolding formula for `pyramidTotalSeries`. -/
theorem pyramidTotalSeries_def (R : Type*) [CommSemiring R] :
    pyramidTotalSeries R = PowerSeries.mk fun n ↦ (Fintype.card (StrictPyramid n) : R) := by rfl

@[simp] theorem coeff_pyramidTotalSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (pyramidTotalSeries R) = (Fintype.card (StrictPyramid n) : R) := by
  simp [pyramidTotalSeries_def]

/-- Univariate generating series of rooted directed square-lattice animals
(`RootedDirectedAnimal n`) by size. -/
noncomputable def directedAnimalSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (RootedDirectedAnimal n) : R)

/-- Unfolding formula for `directedAnimalSeries`. -/
theorem directedAnimalSeries_def (R : Type*) [CommSemiring R] :
    directedAnimalSeries R =
      PowerSeries.mk fun n ↦ (Fintype.card (RootedDirectedAnimal n) : R) := by
  rfl

@[simp] theorem coeff_directedAnimalSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (directedAnimalSeries R) =
      (Fintype.card (RootedDirectedAnimal n) : R) := by
  simp [directedAnimalSeries_def]

/-- Equality `directedAnimalSeries R = pyramidTotalSeries R` from Viennot's bijection
`directedAnimalPyramidEquiv`. -/
theorem directedAnimalSeries_eq_pyramidTotalSeries (R : Type*) [CommSemiring R] :
    directedAnimalSeries R = pyramidTotalSeries R := by
  ext n
  rw [coeff_directedAnimalSeries, coeff_pyramidTotalSeries,
    Fintype.card_congr (directedAnimalPyramidEquiv n)]

/-- Translation-equivalence classes of directed animals of size `n` are equinumerous with strict
pyramids of `n` dimers. -/
theorem nat_card_directedAnimalClass_eq_card_strictPyramid (n : ℕ) :
    Nat.card (DirectedAnimalClass n) = Fintype.card (StrictPyramid n) := by
  rw [Nat.card_congr ((directedAnimalClassEquiv n).trans (directedAnimalPyramidEquiv n)),
    Nat.card_eq_fintype_card]

/-- Evaluating `u = 1` in `P(z, u)` recovers `P(z, 1)`. -/
theorem pyramidTotalSeries_eq_map_eval_one (R : Type*) [CommSemiring R] :
    (pyramidRightWidthBivarSeries R).map (Polynomial.evalRingHom 1) = pyramidTotalSeries R := by
  ext n
  simp [map_sum]

/-- Relation `(1 - Q(z)) P(z, 1) = Q(z)` between strict pyramids and strict half-pyramids. -/
theorem one_sub_halfPyramidSeries_mul_pyramidTotalSeries (R : Type*) [CommRing R] :
    (1 - halfPyramidSeries R) * pyramidTotalSeries R = halfPyramidSeries R := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : R)))
    (one_sub_u_halfPyramid_mul_pyramidRightWidthBivarSeries R)
  have hQ : ((halfPyramidSeries R).map (Polynomial.C : R →+* Polynomial R)).map
      (Polynomial.evalRingHom (1 : R)) = halfPyramidSeries R := by
    ext n
    simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hX : (PowerSeries.C (Polynomial.X : Polynomial R)).map (Polynomial.evalRingHom (1 : R)) =
      1 := by
    ext n; cases n <;> simp
  rwa [map_mul, map_sub, map_one, map_mul, hX, one_mul, hQ,
    pyramidTotalSeries_eq_map_eval_one] at h

/-- Polynomial identity `(1 - 3z)(2 P(z, 1) + 1)^2 = 1 + z` over any commutative ring `R`. -/
theorem thm_gf_directed_animals_pyramidTotal_sq (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X) * (2 * pyramidTotalSeries R + 1) ^ 2 = 1 + PowerSeries.X := by
  let z : R⟦X⟧ := PowerSeries.X
  let Q : R⟦X⟧ := halfPyramidSeries R
  let P : R⟦X⟧ := pyramidTotalSeries R
  have hQP : (1 - Q) * P = Q := one_sub_halfPyramidSeries_mul_pyramidTotalSeries R
  have h1Q : (1 - Q) * (2 * P + 1) = 1 + Q := by linear_combination 2 * hQP
  have hQquad : z * Q ^ 2 + (z - 1) * Q + z = 0 := by
    dsimp [Q, z]
    rw [halfPyramidSeries_eq_X_mul_motzkinSeries]
    exact motzkinSmallBranch_quadratic_eq R
  have hunit : IsUnit ((1 - Q) ^ 2) := (PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have := isEmpty_strictHalfPyramid_zero
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_halfPyramidSeries]
    simp)).pow 2
  refine hunit.mul_left_cancel ?_
  calc
    (1 - Q) ^ 2 * ((1 - 3 * z) * (2 * P + 1) ^ 2)
      = (1 - 3 * z) * ((1 - Q) * (2 * P + 1)) ^ 2 := by ring
    _ = (1 - 3 * z) * (1 + Q) ^ 2 := by rw [h1Q]
    _ = (1 - Q) ^ 2 * (1 + z) := by linear_combination -4 * hQquad

/-- Radical identity `(1 - 3z)(2 P(z, 1) + 1) = √(1 - 2z - 3z²)` for directed animals
(`\label{thm:gf_directed_animals}`). -/
theorem one_sub_three_X_mul_two_mul_pyramidTotal_add_one (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    (1 - 3 * PowerSeries.X) * (2 * pyramidTotalSeries R + 1) =
      PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
  · have hcP : PowerSeries.constantCoeff (pyramidTotalSeries R) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pyramidTotalSeries]
      simp
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.constantCoeff_X, hcP]
    norm_num
  · calc
      ((1 - 3 * PowerSeries.X) * (2 * pyramidTotalSeries R + 1)) ^ 2
        = (1 - 3 * PowerSeries.X) *
            ((1 - 3 * PowerSeries.X) * (2 * pyramidTotalSeries R + 1) ^ 2) := by ring
      _ = (1 - 3 * PowerSeries.X) * (1 + PowerSeries.X) := by
          rw [thm_gf_directed_animals_pyramidTotal_sq]
      _ = PowerSeries.motzkinDiscriminant R := by
          rw [PowerSeries.motzkinDiscriminant_def]; ring

/-- Cleared radical identity `2(1 - 3z) P(z, 1) = √(1 - 2z - 3z²) - (1 - 3z)`
(`\label{thm:gf_directed_animals}`). -/
theorem two_mul_one_sub_three_X_mul_pyramidTotalSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    2 * (1 - 3 * PowerSeries.X) * pyramidTotalSeries R =
      PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) - (1 - 3 * PowerSeries.X) := by
  linear_combination one_sub_three_X_mul_two_mul_pyramidTotal_add_one R

/-! ### 2. Trivariate generating function `S(z, u, t)` of stacked pyramids -/

private noncomputable def evalDerivOne {A : Type*} [CommSemiring A] (f : (Polynomial A)⟦X⟧) :
    A⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.eval 1 (Polynomial.derivative (PowerSeries.coeff n f))

private theorem evalDerivOne_add {A : Type*} [CommSemiring A] (f g : (Polynomial A)⟦X⟧) :
    evalDerivOne (f + g) = evalDerivOne f + evalDerivOne g := by
  refine PowerSeries.ext fun n ↦ ?_; simp [evalDerivOne]

private theorem evalDerivOne_sub {A : Type*} [CommRing A] (f g : (Polynomial A)⟦X⟧) :
    evalDerivOne (f - g) = evalDerivOne f - evalDerivOne g := by
  refine PowerSeries.ext fun n ↦ ?_; simp [evalDerivOne]

private theorem evalDerivOne_neg {A : Type*} [CommRing A] (f : (Polynomial A)⟦X⟧) :
    evalDerivOne (-f) = -evalDerivOne f := by
  refine PowerSeries.ext fun n ↦ ?_; simp [evalDerivOne]

private theorem evalDerivOne_mul {A : Type*} [CommSemiring A] (f g : (Polynomial A)⟦X⟧) :
    evalDerivOne (f * g) =
      evalDerivOne f * g.map (Polynomial.evalRingHom 1) +
        f.map (Polynomial.evalRingHom 1) * evalDerivOne g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [evalDerivOne, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, Polynomial.coe_evalRingHom, map_sum, Polynomial.derivative_mul]
  rw [show ∀ s : Finset (ℕ × ℕ), ∀ h : ℕ × ℕ → Polynomial A,
      (∑ i ∈ s, h i).eval 1 = ∑ i ∈ s, (h i).eval 1 from fun _ _ ↦
    map_sum (Polynomial.evalRingHom 1) _ _]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul]

private theorem evalDerivOne_sq {A : Type*} [CommSemiring A] (f : (Polynomial A)⟦X⟧) :
    evalDerivOne (f ^ 2) = 2 * f.map (Polynomial.evalRingHom 1) * evalDerivOne f := by
  rw [sq, evalDerivOne_mul, two_mul]; ring

private theorem evalDerivOne_C {A : Type*} [CommSemiring A] (p : Polynomial A) :
    evalDerivOne (PowerSeries.C p) = PowerSeries.C (Polynomial.eval 1 p.derivative) := by
  refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp [evalDerivOne]

private theorem evalDerivOne_one {A : Type*} [CommSemiring A] :
    evalDerivOne (1 : (Polynomial A)⟦X⟧) = 0 := by
  rw [← map_one (PowerSeries.C (R := Polynomial A)), evalDerivOne_C]
  simp

private theorem evalDerivOne_C_X {A : Type*} [CommSemiring A] :
    evalDerivOne (PowerSeries.C (Polynomial.X : Polynomial A)) = 1 := by
  rw [evalDerivOne_C]; simp

private theorem evalDerivOne_map_C {A : Type*} [CommSemiring A] (f : A⟦X⟧) :
    evalDerivOne (f.map (Polynomial.C : A →+* Polynomial A)) = 0 := by
  refine PowerSeries.ext fun n ↦ ?_; simp [evalDerivOne]

private theorem eval_one_map_C_ringHom {R : Type*} [CommSemiring R] :
    (Polynomial.evalRingHom (1 : Polynomial R)).comp
        (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R)) =
      (Polynomial.C : R →+* Polynomial R).comp (Polynomial.evalRingHom (1 : R)) := by
  apply Polynomial.ringHom_ext
  · intro r; simp
  · simp

/-- Trivariate generating series `S(z, u, t) ∈ R[t][u]⟦z⟧` of stacked pyramids (`StackedPyramid n`),
with `z` marking number of dimers, outer `u = Polynomial.X` marking `stackedRightWidth`, and
inner `t = Polynomial.C Polynomial.X` marking the number of minimal dimers. -/
noncomputable def stackedPyramidTrivarSeries (R : Type*) [CommSemiring R] :
    (Polynomial (Polynomial R))⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n,
    (Polynomial.C ((Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card)) *
      (Polynomial.X : Polynomial (Polynomial R)) ^ stackedRightWidth H.1.1

/-- Unfolding formula for `stackedPyramidTrivarSeries`. -/
theorem stackedPyramidTrivarSeries_def (R : Type*) [CommSemiring R] :
    stackedPyramidTrivarSeries R = PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n,
      (Polynomial.C ((Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card)) *
        (Polynomial.X : Polynomial (Polynomial R)) ^ stackedRightWidth H.1.1 := by rfl

@[simp] theorem coeff_stackedPyramidTrivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedPyramidTrivarSeries R) = ∑ H : StackedPyramid n,
      (Polynomial.C ((Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card)) *
        (Polynomial.X : Polynomial (Polynomial R)) ^ stackedRightWidth H.1.1 := by
  simp [stackedPyramidTrivarSeries_def]

/-- Bivariate generating series `S(z, 1, t) ∈ R[t]⟦z⟧` of stacked pyramids with `t` marking the
number of minimal dimers. -/
noncomputable def stackedPyramidMinDimersBivarSeries (R : Type*) [CommSemiring R] :
    (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ H : StackedPyramid n, (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card

/-- Unfolding formula for `stackedPyramidMinDimersBivarSeries`. -/
theorem stackedPyramidMinDimersBivarSeries_def (R : Type*) [CommSemiring R] :
    stackedPyramidMinDimersBivarSeries R = PowerSeries.mk fun n ↦
      ∑ H : StackedPyramid n, (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card := by rfl

@[simp] theorem coeff_stackedPyramidMinDimersBivarSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedPyramidMinDimersBivarSeries R) =
      ∑ H : StackedPyramid n, (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card := by
  simp [stackedPyramidMinDimersBivarSeries_def]

/-- Bivariate derivative series `∂_u S(z, 1, t) ∈ R[t]⟦z⟧`, weighting each stacked pyramid by
`stackedRightWidth H * t ^ (minimalDimers H).card`. -/
noncomputable def stackedRightWidthSumSeries (R : Type*) [CommSemiring R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n,
    ((stackedRightWidth H.1.1 : ℕ) : Polynomial R) *
      (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card

/-- Unfolding formula for `stackedRightWidthSumSeries`. -/
theorem stackedRightWidthSumSeries_def (R : Type*) [CommSemiring R] :
    stackedRightWidthSumSeries R = PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n,
      ((stackedRightWidth H.1.1 : ℕ) : Polynomial R) *
        (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card := by rfl

@[simp] theorem coeff_stackedRightWidthSumSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedRightWidthSumSeries R) = ∑ H : StackedPyramid n,
      ((stackedRightWidth H.1.1 : ℕ) : Polynomial R) *
        (Polynomial.X : Polynomial R) ^ (minimalDimers H.1.1).card := by
  simp [stackedRightWidthSumSeries_def]

private theorem stackedPyramidTrivarSeries_eval_u_one (R : Type*) [CommSemiring R] :
    (stackedPyramidTrivarSeries R).map (Polynomial.evalRingHom (1 : Polynomial R)) =
      stackedPyramidMinDimersBivarSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [PowerSeries.coeff_map, coeff_stackedPyramidTrivarSeries,
    coeff_stackedPyramidMinDimersBivarSeries, Polynomial.coe_evalRingHom, map_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    mul_one]

private theorem evalDerivOne_stackedPyramidTrivarSeries (R : Type*) [CommSemiring R] :
    evalDerivOne (stackedPyramidTrivarSeries R) = stackedRightWidthSumSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [evalDerivOne, PowerSeries.coeff_mk, coeff_stackedPyramidTrivarSeries,
    coeff_stackedRightWidthSumSeries, map_sum]
  rw [show ∀ s : Finset (StackedPyramid n), ∀ f : StackedPyramid n → Polynomial (Polynomial R),
      (∑ H ∈ s, f H).eval 1 = ∑ H ∈ s, (f H).eval 1 from fun _ _ ↦
    map_sum (Polynomial.evalRingHom 1) _ _]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, mul_comm]

/-- Recursive semiring factorization `S(z, u, t) = t P(z, u) (1 + ∂_u S(z, 1, t))` from
`stackedPyramidDecompEquiv`. -/
theorem stackedPyramidTrivarSeries_decomp_eq (R : Type*) [CommSemiring R] :
    stackedPyramidTrivarSeries R =
      PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R)) *
        (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C) *
        (1 + (stackedRightWidthSumSeries R).map Polynomial.C) := by
  refine PowerSeries.ext fun n ↦ ?_
  let t : (Polynomial (Polynomial R))⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
  let P_u : (Polynomial (Polynomial R))⟦X⟧ :=
    (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C)
  let G₂ : (Polynomial (Polynomial R))⟦X⟧ := (stackedRightWidthSumSeries R).map Polynomial.C
  have hLHS : PowerSeries.coeff n (stackedPyramidTrivarSeries R) =
      (∑ P : StrictPyramid n,
        Polynomial.C (Polynomial.X : Polynomial R) *
          (Polynomial.X : Polynomial (Polynomial R)) ^ rightWidth P.1) +
        ∑ m : Fin n,
          (∑ Pk : StrictPyramid m.1,
            (Polynomial.X : Polynomial (Polynomial R)) ^ rightWidth Pk.1) *
            (Polynomial.C (Polynomial.X : Polynomial R) *
              Polynomial.C (PowerSeries.coeff (n - m.1) (stackedRightWidthSumSeries R))) := by
    rw [coeff_stackedPyramidTrivarSeries,
      ← Fintype.sum_equiv (stackedPyramidDecompEquiv n).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [card_minimalDimers_stackedPyramidDecompEquiv_symm_inl,
        stackedRightWidth_stackedPyramidDecompEquiv_symm_inl, pow_one]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fintype.sum_sigma, Finset.sum_mul]
      refine Finset.sum_congr rfl fun Pk _ ↦ ?_
      rw [Fintype.sum_sigma]
      simp only [card_minimalDimers_stackedPyramidDecompEquiv_symm_inr,
        stackedRightWidth_stackedPyramidDecompEquiv_symm_inr, pow_succ', map_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [coeff_stackedRightWidthSumSeries, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      simp only [map_mul, map_natCast]
      ring
  have h0G : PowerSeries.coeff 0 (stackedRightWidthSumSeries R) = 0 := by
    rw [coeff_stackedRightWidthSumSeries, Fintype.sum_empty]
  have hRHS : PowerSeries.coeff n (t * P_u * (1 + G₂)) =
      Polynomial.C (Polynomial.X : Polynomial R) * PowerSeries.coeff n P_u +
        ∑ m : Fin n,
          Polynomial.C (Polynomial.X : Polynomial R) *
            (PowerSeries.coeff m.1 P_u *
              Polynomial.C (PowerSeries.coeff (n - m.1) (stackedRightWidthSumSeries R))) := by
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_C_mul, mul_assoc t P_u G₂,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [G₂, PowerSeries.coeff_map, Nat.sub_self, h0G, map_zero, mul_zero, add_zero]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦
      Polynomial.C (Polynomial.X : Polynomial R) *
        (PowerSeries.coeff m P_u *
          Polynomial.C (PowerSeries.coeff (n - m) (stackedRightWidthSumSeries R)))) n]
  have hP_u : ∀ k, PowerSeries.coeff k P_u =
      ∑ P : StrictPyramid k, (Polynomial.X : Polynomial (Polynomial R)) ^ rightWidth P.1 :=
    fun k ↦ by
    simp only [P_u, PowerSeries.coeff_map, coeff_pyramidRightWidthBivarSeries, map_sum, map_pow,
      Polynomial.coe_mapRingHom, Polynomial.map_X]
  rw [hLHS, hRHS]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ ↦ by rw [hP_u]; ring)
  rw [hP_u, Finset.mul_sum]

private theorem evalDerivOne_pyramidRightWidthBivarSeries (R : Type*) [CommRing R] :
    evalDerivOne ((pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C)) =
      ((pyramidTotalSeries R).map Polynomial.C) ^ 2 := by
  let Q₁ : (Polynomial R)⟦X⟧ := (halfPyramidSeries R).map Polynomial.C
  let Q₂ : (Polynomial (Polynomial R))⟦X⟧ := Q₁.map Polynomial.C
  let P₁ : (Polynomial R)⟦X⟧ := (pyramidTotalSeries R).map Polynomial.C
  let P₂ : (Polynomial (Polynomial R))⟦X⟧ :=
    (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C)
  let u₂ : (Polynomial (Polynomial R))⟦X⟧ := PowerSeries.C Polynomial.X
  have hQ₂_map : Q₂ = ((halfPyramidSeries R).map Polynomial.C).map
      (Polynomial.mapRingHom Polynomial.C) := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [Q₂, Q₁, PowerSeries.coeff_map, Polynomial.coe_mapRingHom, Polynomial.map_C]
  have hP₂_eval : P₂.map (Polynomial.evalRingHom (1 : Polynomial R)) = P₁ := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [P₂, P₁, PowerSeries.coeff_map]
    rw [← RingHom.comp_apply, eval_one_map_C_ringHom, RingHom.comp_apply,
      ← PowerSeries.coeff_map, pyramidTotalSeries_eq_map_eval_one]
  have hQ₂_eval : Q₂.map (Polynomial.evalRingHom (1 : Polynomial R)) = Q₁ := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [Q₂, Q₁, PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have heq : (1 - u₂ * Q₂) * P₂ = Q₂ := by
    have h := congrArg (PowerSeries.map (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R)))
      (one_sub_u_halfPyramid_mul_pyramidRightWidthBivarSeries R)
    simpa [map_sub, map_mul, map_one, ← hQ₂_map] using h
  have hd := congrArg evalDerivOne heq
  rw [evalDerivOne_mul, evalDerivOne_sub, evalDerivOne_one, zero_sub, evalDerivOne_mul,
    evalDerivOne_C_X, one_mul, evalDerivOne_map_C, mul_zero, add_zero,
    map_sub, map_one, map_mul, hP₂_eval, hQ₂_eval] at hd
  have hu₂_eval : u₂.map (Polynomial.evalRingHom (1 : Polynomial R)) = 1 := by
    refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp [u₂]
  rw [hu₂_eval, one_mul] at hd
  have hQP₁ : (1 - Q₁) * P₁ = Q₁ := by
    have h := congrArg (PowerSeries.map (Polynomial.C : R →+* Polynomial R))
      (one_sub_halfPyramidSeries_mul_pyramidTotalSeries R)
    simpa [map_sub, map_mul, map_one] using h
  have hunit : IsUnit (1 - Q₁) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have := isEmpty_strictHalfPyramid_zero
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Q₁])
  refine hunit.mul_left_cancel ?_
  calc
    (1 - Q₁) * evalDerivOne P₂ = Q₁ * P₁ := by linear_combination hd
    _ = ((1 - Q₁) * P₁) * P₁ := by rw [hQP₁]
    _ = (1 - Q₁) * P₁ ^ 2 := by ring

/-- First form of the trivariate generating function (`arXiv_v2.tex` line 423):
`(1 - t P(z, 1)^2) S(z, u, t) = t P(z, u)`. -/
theorem one_sub_t_pyramidTotal_sq_mul_stackedPyramidTrivarSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R)) *
        ((pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)) ^ 2) *
        stackedPyramidTrivarSeries R =
      PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R)) *
        (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C) := by
  let t₁ : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
  let P₁ : (Polynomial R)⟦X⟧ := (pyramidTotalSeries R).map Polynomial.C
  let G₁ : (Polynomial R)⟦X⟧ := stackedRightWidthSumSeries R
  let t₂ : (Polynomial (Polynomial R))⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
  let P₂ : (Polynomial (Polynomial R))⟦X⟧ :=
    (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C)
  let G₂ : (Polynomial (Polynomial R))⟦X⟧ := G₁.map Polynomial.C
  have ht₂_eval : t₂.map (Polynomial.evalRingHom (1 : Polynomial R)) = t₁ := by
    refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp [t₂, t₁]
  have hG₂_eval : G₂.map (Polynomial.evalRingHom (1 : Polynomial R)) = G₁ := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [G₂, PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hd := congrArg evalDerivOne (stackedPyramidTrivarSeries_decomp_eq R)
  rw [evalDerivOne_stackedPyramidTrivarSeries, evalDerivOne_mul, evalDerivOne_mul,
    evalDerivOne_add, evalDerivOne_one, zero_add, evalDerivOne_map_C, mul_zero, add_zero,
    evalDerivOne_pyramidRightWidthBivarSeries,
    show evalDerivOne t₂ = 0 by rw [evalDerivOne_C]; simp, zero_mul, zero_add,
    map_add, map_one, ht₂_eval, hG₂_eval] at hd
  have hG₁ : (1 - t₁ * P₁ ^ 2) * (1 + G₁) = 1 := by
    change G₁ = t₁ * P₁ ^ 2 * (1 + G₁) at hd
    linear_combination hd
  have hG₂ : (1 - t₂ * ((pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)) ^ 2) *
      (1 + G₂) = 1 := by
    have h := congrArg (PowerSeries.map (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)))
      hG₁
    have hP_map : P₁.map (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)) =
        (pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C) := by
      refine PowerSeries.ext fun n ↦ ?_
      simp only [P₁, PowerSeries.coeff_map, RingHom.comp_apply]
    simpa [map_sub, map_add, map_mul, map_one, map_pow, t₁, t₂, G₂, hP_map] using h
  calc
    (1 - t₂ * ((pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)) ^ 2) *
        stackedPyramidTrivarSeries R
      = (1 - t₂ * ((pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)) ^ 2) *
          (t₂ * P₂ * (1 + G₂)) := by rw [stackedPyramidTrivarSeries_decomp_eq]
    _ = t₂ * P₂ * ((1 - t₂ * ((pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)) ^ 2) *
          (1 + G₂)) := by ring
    _ = t₂ * P₂ := by rw [hG₂, mul_one]

/-- Second form of the trivariate generating function (`arXiv_v2.tex` line 424):
`(1 - u Q(z)) ((1 - Q(z))^2 - t Q(z)^2) S(z, u, t) = t Q(z) (1 - Q(z))^2`. -/
theorem cleared_stackedPyramidTrivarSeries_eq (R : Type*) [CommRing R] :
    let Q₂ : (Polynomial (Polynomial R))⟦X⟧ :=
      (halfPyramidSeries R).map (Polynomial.C.comp Polynomial.C)
    let u₂ : (Polynomial (Polynomial R))⟦X⟧ := PowerSeries.C Polynomial.X
    let t₂ : (Polynomial (Polynomial R))⟦X⟧ := PowerSeries.C (Polynomial.C Polynomial.X)
    (1 - u₂ * Q₂) * ((1 - Q₂) ^ 2 - t₂ * Q₂ ^ 2) * stackedPyramidTrivarSeries R =
      t₂ * Q₂ * (1 - Q₂) ^ 2 := by
  intro Q₂ u₂ t₂
  let P₁ : (Polynomial (Polynomial R))⟦X⟧ :=
    (pyramidTotalSeries R).map (Polynomial.C.comp Polynomial.C)
  let P₂ : (Polynomial (Polynomial R))⟦X⟧ :=
    (pyramidRightWidthBivarSeries R).map (Polynomial.mapRingHom Polynomial.C)
  have hQ₂_map : Q₂ = ((halfPyramidSeries R).map Polynomial.C).map
      (Polynomial.mapRingHom Polynomial.C) := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [Q₂, PowerSeries.coeff_map, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C]
  have hQP₂ : (1 - u₂ * Q₂) * P₂ = Q₂ := by
    have h := congrArg (PowerSeries.map (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R)))
      (one_sub_u_halfPyramid_mul_pyramidRightWidthBivarSeries R)
    simpa [map_sub, map_mul, map_one, ← hQ₂_map] using h
  have hQP₁ : (1 - Q₂) * P₁ = Q₂ := by
    have h := congrArg (PowerSeries.map (Polynomial.C.comp (Polynomial.C : R →+* Polynomial R)))
      (one_sub_halfPyramidSeries_mul_pyramidTotalSeries R)
    simpa [map_sub, map_mul, map_one] using h
  have hfac : (1 - Q₂) ^ 2 * (1 - t₂ * P₁ ^ 2) = (1 - Q₂) ^ 2 - t₂ * Q₂ ^ 2 := by
    calc
      (1 - Q₂) ^ 2 * (1 - t₂ * P₁ ^ 2) = (1 - Q₂) ^ 2 - t₂ * ((1 - Q₂) * P₁) ^ 2 := by ring
      _ = (1 - Q₂) ^ 2 - t₂ * Q₂ ^ 2 := by rw [hQP₁]
  calc
    (1 - u₂ * Q₂) * ((1 - Q₂) ^ 2 - t₂ * Q₂ ^ 2) * stackedPyramidTrivarSeries R
      = (1 - u₂ * Q₂) * (1 - Q₂) ^ 2 * ((1 - t₂ * P₁ ^ 2) * stackedPyramidTrivarSeries R) := by
          rw [← hfac]; ring
    _ = (1 - u₂ * Q₂) * (1 - Q₂) ^ 2 * (t₂ * P₂) := by
          rw [one_sub_t_pyramidTotal_sq_mul_stackedPyramidTrivarSeries]
    _ = t₂ * ((1 - u₂ * Q₂) * P₂) * (1 - Q₂) ^ 2 := by ring
    _ = t₂ * Q₂ * (1 - Q₂) ^ 2 := by rw [hQP₂]

/-- Bivariate specialization at `u = 1`: `((1 - Q)^2 - t Q^2) S(z, 1, t) = t Q (1 - Q)`. -/
theorem stackedPyramidMinDimersBivarSeries_eq (R : Type*) [CommRing R] :
    let Q₁ : (Polynomial R)⟦X⟧ := (halfPyramidSeries R).map Polynomial.C
    let t₁ : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
    ((1 - Q₁) ^ 2 - t₁ * Q₁ ^ 2) * stackedPyramidMinDimersBivarSeries R = t₁ * Q₁ * (1 - Q₁) := by
  intro Q₁ t₁
  have hev := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : Polynomial R)))
    (cleared_stackedPyramidTrivarSeries_eq R)
  have hQ : ((halfPyramidSeries R).map (Polynomial.C.comp (Polynomial.C : R →+* Polynomial R))).map
      (Polynomial.evalRingHom (1 : Polynomial R)) = Q₁ := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [Q₁, PowerSeries.coeff_map, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
  have hu : (PowerSeries.C (Polynomial.X : Polynomial (Polynomial R))).map
      (Polynomial.evalRingHom (1 : Polynomial R)) = 1 := by
    refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp
  have ht : (PowerSeries.C (Polynomial.C (Polynomial.X : Polynomial R))).map
      (Polynomial.evalRingHom (1 : Polynomial R)) = t₁ := by
    refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp [t₁]
  simp only [map_mul, map_sub, map_pow, map_one, hQ, hu, ht, one_mul,
    stackedPyramidTrivarSeries_eval_u_one] at hev
  have hunit : IsUnit (1 - Q₁) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have := isEmpty_strictHalfPyramid_zero
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Q₁])
  refine hunit.mul_left_cancel ?_
  linear_combination hev

/-! ### 3. Theorem 20 (`\label{eq:S}`), Motzkin excursions with catastrophes, and `OEIS A059712` -/

/-- Univariate generating series `S(z) = S(z, 1, 1)` of stacked pyramids (`StackedPyramid n`). -/
noncomputable def stackedPyramidSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (StackedPyramid n) : R)

/-- Unfolding formula for `stackedPyramidSeries`. -/
theorem stackedPyramidSeries_def (R : Type*) [CommSemiring R] :
    stackedPyramidSeries R = PowerSeries.mk fun n ↦ (Fintype.card (StackedPyramid n) : R) := by rfl

@[simp] theorem coeff_stackedPyramidSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedPyramidSeries R) = (Fintype.card (StackedPyramid n) : R) := by
  simp [stackedPyramidSeries_def]

/-- Univariate generating series of stacked directed animals (`StackedDirectedAnimal n`). -/
noncomputable def stackedAnimalSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Fintype.card (StackedDirectedAnimal n) : R)

/-- Unfolding formula for `stackedAnimalSeries`. -/
theorem stackedAnimalSeries_def (R : Type*) [CommSemiring R] :
    stackedAnimalSeries R = PowerSeries.mk fun n ↦ (Fintype.card (StackedDirectedAnimal n) : R) :=
  by rfl

@[simp] theorem coeff_stackedAnimalSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedAnimalSeries R) = (Fintype.card (StackedDirectedAnimal n) : R) := by
  simp [stackedAnimalSeries_def]

/-- Equality `stackedAnimalSeries R = stackedPyramidSeries R` from
`stackedDirectedAnimalEquivStackedPyramid`. -/
theorem stackedAnimalSeries_eq_stackedPyramidSeries (R : Type*) [CommSemiring R] :
    stackedAnimalSeries R = stackedPyramidSeries R := by
  ext n
  rw [coeff_stackedAnimalSeries, coeff_stackedPyramidSeries,
    Fintype.card_congr (stackedDirectedAnimalEquivStackedPyramid n)]

private theorem stackedPyramidMinDimersBivarSeries_eval_one (R : Type*) [CommSemiring R] :
    (stackedPyramidMinDimersBivarSeries R).map (Polynomial.evalRingHom 1) =
      stackedPyramidSeries R := by
  ext n; simp [map_sum]

/-- Equation `\label{eq:S}` in cleared form: `(1 - 2 Q(z)) S(z) = Q(z)(1 - Q(z))`. -/
theorem one_sub_two_halfPyramid_mul_stackedPyramidSeries (R : Type*) [CommRing R] :
    (1 - 2 * halfPyramidSeries R) * stackedPyramidSeries R =
      halfPyramidSeries R * (1 - halfPyramidSeries R) := by
  have hev := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : R)))
    (stackedPyramidMinDimersBivarSeries_eq R)
  have hQ : ((halfPyramidSeries R).map (Polynomial.C : R →+* Polynomial R)).map
      (Polynomial.evalRingHom (1 : R)) = halfPyramidSeries R := by
    ext n
    simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have ht : (PowerSeries.C (Polynomial.X : Polynomial R)).map
      (Polynomial.evalRingHom (1 : R)) = 1 := by
    ext n; cases n <;> simp
  simp only [map_mul, map_sub, map_pow, map_one, hQ, ht, one_mul,
    stackedPyramidMinDimersBivarSeries_eval_one] at hev
  linear_combination hev

private theorem stackedPyramidSeries_eq_X_mul_catExcursionSeries_ring (R : Type*) [CommRing R] :
    stackedPyramidSeries R = PowerSeries.X * catExcursionSeries R motzkinStepSet := by
  let z : R⟦X⟧ := PowerSeries.X
  let M : R⟦X⟧ := PowerSeries.motzkinSeries R
  let Q : R⟦X⟧ := halfPyramidSeries R
  let A : R⟦X⟧ := 1 + (z * M - 4) * z
  have hQ_eq : Q = z * M := halfPyramidSeries_eq_X_mul_motzkinSeries R
  have hM : z ^ 2 * M ^ 2 + z * M + 1 = M := PowerSeries.motzkinSeries_eq R
  have hE : A * (z * catExcursionSeries R motzkinStepSet) = Q * (1 - 3 * z) := by
    rw [hQ_eq]
    dsimp [A, z, M]
    rw [← mul_assoc]
    exact ex_motzkin_excursions_u₁_eq R
  have hS : (1 - 2 * Q) * stackedPyramidSeries R = Q * (1 - Q) :=
    one_sub_two_halfPyramid_mul_stackedPyramidSeries R
  have halg : A * (Q * (1 - Q)) = (1 - 2 * Q) * (Q * (1 - 3 * z)) := by
    dsimp [A]; rw [hQ_eq]; linear_combination -z * M * z * hM
  have hunitA : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [A, z])
  have hunit2Q : IsUnit (1 - 2 * Q) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have := isEmpty_strictHalfPyramid_zero
    have hcQ : PowerSeries.constantCoeff Q = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_halfPyramidSeries]
      simp
    rw [map_sub, map_one, map_mul, hcQ, mul_zero, sub_zero]
    exact isUnit_one)
  refine hunit2Q.mul_left_cancel (hunitA.mul_left_cancel ?_)
  calc
    A * ((1 - 2 * Q) * stackedPyramidSeries R) = A * (Q * (1 - Q)) := by rw [hS]
    _ = (1 - 2 * Q) * (Q * (1 - 3 * z)) := halg
    _ = (1 - 2 * Q) * (A * (z * catExcursionSeries R motzkinStepSet)) := by rw [← hE]
    _ = A * ((1 - 2 * Q) * (z * catExcursionSeries R motzkinStepSet)) := by ring

/-- Cardinality identity (`arXiv_v2.tex` Theorem 20): stacked pyramids of size `n + 1` are
equinumerous with Motzkin excursions with alternative catastrophes of length `n`. -/
theorem card_stackedPyramid_succ_eq_card_motzkinCatExcursion (n : ℕ) :
    Fintype.card (StackedPyramid (n + 1)) = Fintype.card (MotzkinCatExcursion n) := by
  have h := congrArg (PowerSeries.coeff (n + 1))
    (stackedPyramidSeries_eq_X_mul_catExcursionSeries_ring ℤ)
  rw [coeff_stackedPyramidSeries, PowerSeries.coeff_succ_X_mul, coeff_catExcursionSeries] at h
  exact Int.ofNat.inj h

/-- Stacked directed animals of size `n + 1` are equinumerous with Motzkin excursions with
alternative catastrophes of length `n`. -/
theorem card_stackedDirectedAnimal_succ_eq_card_motzkinCatExcursion (n : ℕ) :
    Fintype.card (StackedDirectedAnimal (n + 1)) = Fintype.card (MotzkinCatExcursion n) := by
  rw [Fintype.card_congr (stackedDirectedAnimalEquivStackedPyramid (n + 1)),
    card_stackedPyramid_succ_eq_card_motzkinCatExcursion]

/-- Generating series identity `S(z) = z E_cat(z)` over any commutative semiring `R`. -/
theorem stackedPyramidSeries_eq_X_mul_catExcursionSeries (R : Type*) [CommSemiring R] :
    stackedPyramidSeries R = PowerSeries.X * catExcursionSeries R motzkinStepSet := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_stackedPyramidSeries, PowerSeries.coeff_succ_X_mul, coeff_catExcursionSeries,
      card_stackedPyramid_succ_eq_card_motzkinCatExcursion]

/-- Generating series identity for stacked directed animals: `S_anim(z) = z E_cat(z)`. -/
theorem stackedAnimalSeries_eq_X_mul_catExcursionSeries (R : Type*) [CommSemiring R] :
    stackedAnimalSeries R = PowerSeries.X * catExcursionSeries R motzkinStepSet := by
  rw [stackedAnimalSeries_eq_stackedPyramidSeries, stackedPyramidSeries_eq_X_mul_catExcursionSeries]

/-- Corrected cleared radical equation for `S(z)` (`arXiv_v2.tex` line 428):
`2z (2 - 7z) S(z) = (1 - 2z)(1 - 3z) - (1 - 4z) √(1 - 2z - 3z²)`. -/
theorem two_mul_X_mul_two_sub_seven_X_mul_stackedPyramidSeries (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries R =
      (1 - 2 * PowerSeries.X) * (1 - 3 * PowerSeries.X) -
        (1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  rw [stackedPyramidSeries_eq_X_mul_catExcursionSeries,
    show 2 * PowerSeries.X * (2 - 7 * PowerSeries.X) *
        (PowerSeries.X * catExcursionSeries R motzkinStepSet) =
      2 * PowerSeries.X ^ 2 * (2 - 7 * PowerSeries.X) * catExcursionSeries R motzkinStepSet by ring]
  exact ex_motzkin_excursions_radical_eq R

/-- Initial counts of stacked pyramids (`n = 0..8`, `0, 1, 2, 6, 19, 63, 213, 729, 2513`,
`OEIS A059712` shifted by `1`). -/
theorem card_stackedPyramid_initial :
    Fintype.card (StackedPyramid 0) = 0 ∧
      Fintype.card (StackedPyramid 1) = 1 ∧
      Fintype.card (StackedPyramid 2) = 2 ∧
      Fintype.card (StackedPyramid 3) = 6 ∧
      Fintype.card (StackedPyramid 4) = 19 ∧
      Fintype.card (StackedPyramid 5) = 63 ∧
      Fintype.card (StackedPyramid 6) = 213 ∧
      Fintype.card (StackedPyramid 7) = 729 ∧
      Fintype.card (StackedPyramid 8) = 2513 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := card_motzkinCatExcursion_initial
  refine ⟨Fintype.card_eq_zero, ?_⟩
  simp only [card_stackedPyramid_succ_eq_card_motzkinCatExcursion]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Relation `(1 - z M_M(z)) S(z) = z E_M(z)` connecting `S(z)` and Motzkin meanders/excursions
(`arXiv_v2.tex` line 464, before the erroneous last step). -/
theorem one_sub_X_mul_meanderTotalSeries_mul_stackedPyramidSeries (R : Type*) [CommRing R] :
    (1 - PowerSeries.X * meanderTotalSeries R motzkinStepSet) * stackedPyramidSeries R =
      PowerSeries.X * excursionSeries R motzkinStepSet := by
  rw [stackedPyramidSeries_eq_X_mul_catExcursionSeries, catExcursionSeries_eq,
    ← singleCatEndSeries_eq]
  calc
    (1 - singleCatEndSeries R motzkinStepSet) *
        (PowerSeries.X * (catEndSeries R motzkinStepSet * excursionSeries R motzkinStepSet))
      = PowerSeries.X *
          (((1 - singleCatEndSeries R motzkinStepSet) * catEndSeries R motzkinStepSet) *
            excursionSeries R motzkinStepSet) := by ring
    _ = PowerSeries.X * excursionSeries R motzkinStepSet := by
        rw [one_sub_singleCatEndSeries_mul_catEndSeries, one_mul]

/-! ### 4. Minimal-dimer generating function and expectation limit `E[K_n] / n → 3 / 28` -/

/-- Generating series `G_min(z) = ∑_n (∑ H : StackedPyramid n, (minimalDimers H).card) z^n` of
total minimal-dimer counts across stacked pyramids of size `n`. -/
noncomputable def stackedMinDimersSumSeries (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n, ((minimalDimers H.1.1).card : R)

/-- Unfolding formula for `stackedMinDimersSumSeries`. -/
theorem stackedMinDimersSumSeries_def (R : Type*) [CommSemiring R] :
    stackedMinDimersSumSeries R =
      PowerSeries.mk fun n ↦ ∑ H : StackedPyramid n, ((minimalDimers H.1.1).card : R) := by rfl

@[simp] theorem coeff_stackedMinDimersSumSeries (R : Type*) [CommSemiring R] (n : ℕ) :
    PowerSeries.coeff n (stackedMinDimersSumSeries R) =
      ∑ H : StackedPyramid n, ((minimalDimers H.1.1).card : R) := by
  simp [stackedMinDimersSumSeries_def]

/-- Expected number `E[K_n]` of minimal dimers in a uniformly random `StackedPyramid n`. -/
noncomputable def expectedMinimalDimers (n : ℕ) : ℝ :=
  (∑ H : StackedPyramid n, ((minimalDimers H.1.1).card : ℝ)) /
    (Fintype.card (StackedPyramid n) : ℝ)

/-- Unfolding formula for `expectedMinimalDimers`. -/
theorem expectedMinimalDimers_def (n : ℕ) :
    expectedMinimalDimers n =
      (∑ H : StackedPyramid n, ((minimalDimers H.1.1).card : ℝ)) /
        (Fintype.card (StackedPyramid n) : ℝ) := by rfl

private theorem evalDerivOne_stackedPyramidMinDimersBivarSeries (R : Type*) [CommSemiring R] :
    evalDerivOne (stackedPyramidMinDimersBivarSeries R) = stackedMinDimersSumSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [evalDerivOne, PowerSeries.coeff_mk, coeff_stackedPyramidMinDimersBivarSeries,
    coeff_stackedMinDimersSumSeries, map_sum]
  rw [show ∀ s : Finset (StackedPyramid n), ∀ f : StackedPyramid n → Polynomial R,
      (∑ H ∈ s, f H).eval 1 = ∑ H ∈ s, (f H).eval 1 from fun _ _ ↦
    map_sum (Polynomial.evalRingHom 1) _ _]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one]

/-- Generating function equation `(1 - 2 Q(z))^2 G_min(z) = Q(z) (1 - Q(z))^3` for total
minimal-dimer counts (`arXiv_v2.tex` line 631, citing Bousquet-Mélou and Rechnitzer
*LatticeAnimals* Proposition 2). -/
theorem one_sub_two_halfPyramid_sq_mul_stackedMinDimersSumSeries (R : Type*) [CommRing R] :
    (1 - 2 * halfPyramidSeries R) ^ 2 * stackedMinDimersSumSeries R =
      halfPyramidSeries R * (1 - halfPyramidSeries R) ^ 3 := by
  let Q₁ : (Polynomial R)⟦X⟧ := (halfPyramidSeries R).map Polynomial.C
  let t₁ : (Polynomial R)⟦X⟧ := PowerSeries.C Polynomial.X
  have hQ₁_eval : Q₁.map (Polynomial.evalRingHom 1) = halfPyramidSeries R := by
    refine PowerSeries.ext fun n ↦ ?_
    simp only [Q₁, PowerSeries.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have ht₁_eval : t₁.map (Polynomial.evalRingHom 1) = 1 := by
    refine PowerSeries.ext fun n ↦ ?_; cases n <;> simp [t₁]
  have h1Q : evalDerivOne (1 - Q₁) = 0 := by
    rw [evalDerivOne_sub, evalDerivOne_one, evalDerivOne_map_C, sub_zero]
  have htQ2 : evalDerivOne (t₁ * Q₁ ^ 2) = halfPyramidSeries R ^ 2 := by
    rw [evalDerivOne_mul, evalDerivOne_C_X, evalDerivOne_sq, evalDerivOne_map_C,
      mul_zero, mul_zero, add_zero, one_mul, map_pow, hQ₁_eval]
  have htQ : evalDerivOne (t₁ * Q₁) = halfPyramidSeries R := by
    rw [evalDerivOne_mul, evalDerivOne_C_X, evalDerivOne_map_C, mul_zero, add_zero,
      one_mul, hQ₁_eval]
  have hLHS_map : ((1 - Q₁) ^ 2 - t₁ * Q₁ ^ 2).map (Polynomial.evalRingHom 1) =
      (1 - halfPyramidSeries R) ^ 2 - halfPyramidSeries R ^ 2 := by
    simp only [map_sub, map_pow, map_mul, map_one, hQ₁_eval, ht₁_eval, one_mul]
  have h1Q_map : (1 - Q₁).map (Polynomial.evalRingHom 1) = 1 - halfPyramidSeries R := by
    simp only [map_sub, map_one, hQ₁_eval]
  have hd := congrArg evalDerivOne (stackedPyramidMinDimersBivarSeries_eq R)
  rw [evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_sub, evalDerivOne_sq, h1Q, mul_zero,
    zero_sub, htQ2, htQ, mul_zero, add_zero, evalDerivOne_stackedPyramidMinDimersBivarSeries,
    hLHS_map, h1Q_map, stackedPyramidMinDimersBivarSeries_eval_one] at hd
  have hS := one_sub_two_halfPyramid_mul_stackedPyramidSeries R
  linear_combination (1 - 2 * halfPyramidSeries R) * hd + halfPyramidSeries R ^ 2 * hS

/-- Factorization `(1 - 2 Q(z)) (1 - 2z + √Δ) = 2 - 7z` connecting `(1 - 2 Q(z))` to the
dominant pole `(2 - 7z)`. -/
theorem one_sub_two_halfPyramid_mul_one_sub_two_X_add_posSqrt (R : Type*) [CommRing R]
    [Invertible (2 : R)] :
    (1 - 2 * halfPyramidSeries R) *
        (1 - 2 * PowerSeries.X + PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)) =
      2 - 7 * PowerSeries.X := by
  let z : R⟦X⟧ := PowerSeries.X
  let Q : R⟦X⟧ := halfPyramidSeries R
  let S : R⟦X⟧ := PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)
  have hQ := two_mul_X_mul_halfPyramidSeries R
  have hSsq : S ^ 2 = 1 - 2 * z - 3 * z ^ 2 := by
    rw [PowerSeries.posSqrt_sq (PowerSeries.constantCoeff_motzkinDiscriminant (R := R)),
      PowerSeries.motzkinDiscriminant_def]
  have hpow : (PowerSeries.X ^ 1 : R⟦X⟧) * ((1 - 2 * Q) * (1 - 2 * z + S)) =
      (PowerSeries.X ^ 1 : R⟦X⟧) * (2 - 7 * z) := by
    simp only [pow_one]
    calc
      z * ((1 - 2 * Q) * (1 - 2 * z + S))
        = (z - 2 * z * Q) * (1 - 2 * z + S) := by ring
      _ = -(1 - 2 * z - S) * (1 - 2 * z + S) := by
          congr 1; linear_combination -hQ
      _ = -((1 - 2 * z) ^ 2 - S ^ 2) := by ring
      _ = z * (2 - 7 * z) := by rw [hSsq]; ring
  exact eq_of_X_pow_mul_eq (m := 1) hpow

/-- Simple-pole factorization `(1 - (7 / 2) z) S(z) = z H_E(z)` over `ℝ`. -/
theorem one_sub_seven_halves_X_mul_stackedPyramidSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) * stackedPyramidSeries ℝ =
      PowerSeries.X * catExcursionNumSeries := by
  rw [stackedPyramidSeries_eq_X_mul_catExcursionSeries, mul_left_comm,
    one_sub_seven_halves_X_mul_catExcursionSeries]

/-- Analytic numerator `H_min(z)` of `G_min(z)` after clearing the double pole `(1 - (7 / 2) z)^2`.
-/
noncomputable def minDimersNumSeries : ℝ⟦X⟧ :=
  PowerSeries.C (1 / 4 : ℝ) *
    ((1 - 2 * PowerSeries.X + PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) ^ 2 *
      halfPyramidSeries ℝ * (1 - halfPyramidSeries ℝ) ^ 3)

/-- Unfolding formula for `minDimersNumSeries`. -/
theorem minDimersNumSeries_def :
    minDimersNumSeries = PowerSeries.C (1 / 4 : ℝ) *
      ((1 - 2 * PowerSeries.X + PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) ^ 2 *
        halfPyramidSeries ℝ * (1 - halfPyramidSeries ℝ) ^ 3) := by rfl

/-- Double-pole factorization `(1 - (7 / 2) z)^2 G_min(z) = H_min(z)` over `ℝ`. -/
theorem one_sub_seven_halves_X_sq_mul_stackedMinDimersSumSeries :
    (1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X) ^ 2 * stackedMinDimersSumSeries ℝ =
      minDimersNumSeries := by
  have hC : 1 - PowerSeries.C (7 / 2 : ℝ) * PowerSeries.X =
      PowerSeries.C (1 / 2 : ℝ) * (2 - 7 * PowerSeries.X) := by
    have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
    have h7 : (7 : ℝ⟦X⟧) = PowerSeries.C 7 := (map_ofNat (PowerSeries.C (R := ℝ)) 7).symm
    rw [mul_sub, h2, ← map_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, ← mul_assoc,
      h7, ← map_mul, show (1 / 2 : ℝ) * 7 = 7 / 2 by norm_num]
  have h14 : PowerSeries.C (1 / 2 : ℝ) ^ 2 = PowerSeries.C (1 / 4 : ℝ) := by
    rw [← map_pow]; congr 1; norm_num
  rw [hC, mul_pow, h14, ← one_sub_two_halfPyramid_mul_one_sub_two_X_add_posSqrt ℝ, mul_pow]
  calc
    PowerSeries.C (1 / 4 : ℝ) * ((1 - 2 * halfPyramidSeries ℝ) ^ 2 *
          (1 - 2 * PowerSeries.X + PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) ^ 2) *
        stackedMinDimersSumSeries ℝ
      = PowerSeries.C (1 / 4 : ℝ) *
          ((1 - 2 * PowerSeries.X + PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) ^ 2 *
            ((1 - 2 * halfPyramidSeries ℝ) ^ 2 * stackedMinDimersSumSeries ℝ)) := by ring
    _ = minDimersNumSeries := by
        rw [one_sub_two_halfPyramid_sq_mul_stackedMinDimersSumSeries, minDimersNumSeries_def]
        ring

private theorem onOpenDisc_halfPyramidSeries : (halfPyramidSeries ℝ).OnOpenDisc (1 / 3) := by
  rw [halfPyramidSeries_eq_X_mul_motzkinSeries]
  exact PowerSeries.onOpenDisc_X.mul onOpenDisc_motzkinSeries

private theorem evalAt_two_sevenths_halfPyramidSeries :
    (halfPyramidSeries ℝ).evalAt (2 / 7 : ℝ) = 1 / 2 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  rw [halfPyramidSeries_eq_X_mul_motzkinSeries,
    PowerSeries.onOpenDisc_X.evalAt_mul onOpenDisc_motzkinSeries hb,
    PowerSeries.evalAt_X, evalAt_two_sevenths_motzkinSeries]
  norm_num

private theorem onOpenDisc_minDimersNumSeries : minDimersNumSeries.OnOpenDisc (1 / 3) := by
  rw [minDimersNumSeries_def]
  have h12X : (1 - 2 * PowerSeries.X : ℝ⟦X⟧).OnOpenDisc (1 / 3) := by
    rw [show (2 : ℝ⟦X⟧) = PowerSeries.C 2 from (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm]
    exact PowerSeries.onOpenDisc_one.sub ((PowerSeries.onOpenDisc_C 2).mul PowerSeries.onOpenDisc_X)
  exact (PowerSeries.onOpenDisc_C (1 / 4 : ℝ)).mul
    ((((h12X.add onOpenDisc_posSqrt_motzkinDiscriminant).pow 2).mul
        onOpenDisc_halfPyramidSeries).mul
      ((PowerSeries.onOpenDisc_one.sub onOpenDisc_halfPyramidSeries).pow 3))

private theorem evalAt_two_sevenths_minDimersNumSeries :
    minDimersNumSeries.evalAt (2 / 7 : ℝ) = 9 / 784 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  have h2 : (2 : ℝ⟦X⟧) = PowerSeries.C 2 := (map_ofNat (PowerSeries.C (R := ℝ)) 2).symm
  have h12X_disc : (1 - 2 * PowerSeries.X : ℝ⟦X⟧).OnOpenDisc (1 / 3) := by
    rw [h2]
    exact PowerSeries.onOpenDisc_one.sub ((PowerSeries.onOpenDisc_C 2).mul PowerSeries.onOpenDisc_X)
  have h12X_eval : (1 - 2 * PowerSeries.X : ℝ⟦X⟧).evalAt (2 / 7 : ℝ) = 3 / 7 := by
    rw [h2, evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one
        ((PowerSeries.onOpenDisc_C 2).mul PowerSeries.onOpenDisc_X) hb,
      (PowerSeries.onOpenDisc_C 2).evalAt_mul PowerSeries.onOpenDisc_X hb,
      PowerSeries.evalAt_one, PowerSeries.evalAt_C, PowerSeries.evalAt_X]
    norm_num
  have hP_disc := h12X_disc.add onOpenDisc_posSqrt_motzkinDiscriminant
  have h1Q_disc := PowerSeries.onOpenDisc_one.sub onOpenDisc_halfPyramidSeries
  have h1Q_eval : (1 - halfPyramidSeries ℝ).evalAt (2 / 7 : ℝ) = 1 / 2 := by
    rw [evalAt_sub_onOpenDisc PowerSeries.onOpenDisc_one onOpenDisc_halfPyramidSeries hb,
      PowerSeries.evalAt_one, evalAt_two_sevenths_halfPyramidSeries]
    norm_num
  rw [minDimersNumSeries_def, (PowerSeries.onOpenDisc_C (1 / 4 : ℝ)).evalAt_mul
      (((hP_disc.pow 2).mul onOpenDisc_halfPyramidSeries).mul (h1Q_disc.pow 3)) hb,
    ((hP_disc.pow 2).mul onOpenDisc_halfPyramidSeries).evalAt_mul (h1Q_disc.pow 3) hb,
    (hP_disc.pow 2).evalAt_mul onOpenDisc_halfPyramidSeries hb,
    evalAt_pow_onOpenDisc hP_disc 2 hb,
    h12X_disc.evalAt_add onOpenDisc_posSqrt_motzkinDiscriminant hb,
    evalAt_pow_onOpenDisc h1Q_disc 3 hb, PowerSeries.evalAt_C, h12X_eval,
    evalAt_two_sevenths_posSqrt_motzkinDiscriminant, evalAt_two_sevenths_halfPyramidSeries,
    h1Q_eval]
  norm_num

private theorem onOpenDisc_X_mul_catExcursionNumSeries :
    (PowerSeries.X * catExcursionNumSeries).OnOpenDisc (1 / 3) :=
  PowerSeries.onOpenDisc_X.mul onOpenDisc_catExcursionNumSeries

private theorem evalAt_two_sevenths_X_mul_catExcursionNumSeries :
    (PowerSeries.X * catExcursionNumSeries).evalAt (2 / 7 : ℝ) = 3 / 28 := by
  have hb : ‖(2 / 7 : ℝ)‖ < 1 / 3 := by norm_num
  rw [PowerSeries.onOpenDisc_X.evalAt_mul onOpenDisc_catExcursionNumSeries hb,
    PowerSeries.evalAt_X, evalAt_two_sevenths_catExcursionNumSeries]
  norm_num

/-- Asymptotic coefficient equivalence for total minimal-dimer counts:
`[z^n] G_min(z) ~ (9 / 784) * n * (7 / 2)^n`. -/
theorem isEquivalent_coeff_stackedMinDimersSumSeries :
    (fun n : ℕ ↦ PowerSeries.coeff n (stackedMinDimersSumSeries ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (9 / 784 : ℝ) * (n : ℝ) * (7 / 2 : ℝ) ^ n) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have heq := isEquivalent_coeff_double_pole onOpenDisc_minDimersNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_minDimersNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_sq_mul_stackedMinDimersSumSeries)
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [evalAt_two_sevenths_minDimersNumSeries, ← inv_pow, hrho_inv]

/-- Normalized expectation limit (`arXiv_v2.tex` line 631, Bousquet-Mélou and Rechnitzer
*LatticeAnimals*, Proposition 2): `E[K_n] / n → 3 / 28` as `n → ∞`. -/
theorem tendsto_expectedMinimalDimers_div_nat :
    Filter.Tendsto (fun n : ℕ ↦ expectedMinimalDimers n / (n : ℝ))
      Filter.atTop (nhds (3 / 28 : ℝ)) := by
  have hrho_inv : ((2 / 7 : ℝ)⁻¹) = 7 / 2 := by norm_num
  have hlim := tendsto_coeff_succ_div_coeff_succ_div_succ_double_simple_pole
    onOpenDisc_X_mul_catExcursionNumSeries onOpenDisc_minDimersNumSeries
    (by norm_num : (0 : ℝ) < 2 / 7) (by norm_num : (2 / 7 : ℝ) < 1 / 3)
    (by rw [evalAt_two_sevenths_X_mul_catExcursionNumSeries]; norm_num)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_mul_stackedPyramidSeries)
    (by simpa [hrho_inv] using one_sub_seven_halves_X_sq_mul_stackedMinDimersSumSeries)
  rw [evalAt_two_sevenths_minDimersNumSeries,
    evalAt_two_sevenths_X_mul_catExcursionNumSeries] at hlim
  norm_num at hlim
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun n ↦ by
    simp only [expectedMinimalDimers_def, Nat.cast_add, Nat.cast_one])

/-- Asymptotic equivalence `E[K_n] ~ (3 / 28) n` for minimal dimers in stacked pyramids. -/
theorem isEquivalent_expectedMinimalDimers :
    expectedMinimalDimers ~[Filter.atTop] (fun n : ℕ ↦ (3 / 28 : ℝ) * (n : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := tendsto_expectedMinimalDimers_div_nat.div_const (3 / 28 : ℝ)
    rw [div_self (by norm_num)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n _
    simp only [Pi.div_apply]
    ring
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn)

/-! ### 5. Source discrepancy counterexamples (`arXiv_v2.tex` lines 428 and 464) -/

private theorem coeff_one_sqrt_motzkinDiscriminant_int {sqrtΔ : ℤ⟦X⟧}
    (hsq : sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ)
    (hc0 : PowerSeries.constantCoeff sqrtΔ = 1) :
    PowerSeries.coeff 1 sqrtΔ = -1 := by
  have h1 := congrArg (PowerSeries.coeff 1) hsq
  have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [sq, PowerSeries.coeff_mul, hant, Finset.sum_insert (by decide), Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0, one_mul, mul_one,
    PowerSeries.coeff_one_motzkinDiscriminant] at h1
  dsimp only at h1
  omega

/-- Counterexample (`arXiv_v2.tex` line 428): replacing `(1 - 2z)(1 - 3z)` by
`(1 - z)(1 - 3z)` in the cleared univariate formula for `S(z)` produces `[z^1] = 1 ≠ 0` for every
formal square root `√Δ` of `1 - 2z - 3z²` with constant term `1`. -/
theorem thm_gf_stacked_literal_false :
    (∃ sqrtΔ : ℤ⟦X⟧,
      sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ ∧ PowerSeries.constantCoeff sqrtΔ = 1) ∧
      ∀ sqrtΔ : ℤ⟦X⟧,
        sqrtΔ ^ 2 = PowerSeries.motzkinDiscriminant ℤ →
        PowerSeries.constantCoeff sqrtΔ = 1 →
        2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℤ ≠
          (1 - PowerSeries.X) * (1 - 3 * PowerSeries.X) - (1 - 4 * PowerSeries.X) * sqrtΔ := by
  refine ⟨⟨1 - PowerSeries.X - 2 * PowerSeries.X ^ 2 * PowerSeries.motzkinSeries ℤ,
    PowerSeries.sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries ℤ, by simp⟩,
    fun sqrtΔ hsq hc0 heq ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) heq
  have hcS0 : PowerSeries.constantCoeff (stackedPyramidSeries ℤ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stackedPyramidSeries,
      card_stackedPyramid_initial.1, Nat.cast_zero]
  have hLHS : PowerSeries.coeff 1
      (2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℤ) = 0 := by
    rw [show 2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℤ =
        PowerSeries.X * (2 * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℤ) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      hcS0, mul_zero]
  have h4 : (4 : ℤ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℤ)) 4).symm
  have h3 : (3 : ℤ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℤ)) 3).symm
  have hpoly : (1 - PowerSeries.X : ℤ⟦X⟧) * (1 - 3 * PowerSeries.X) =
      1 - PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 := by
    rw [← h4, ← h3]; ring
  have hRHS1 :
      PowerSeries.coeff 1 ((1 - PowerSeries.X : ℤ⟦X⟧) * (1 - 3 * PowerSeries.X)) = -4 := by
    rw [hpoly, map_add, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul]
    simp
  have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  have hRHS2 : PowerSeries.coeff 1 ((1 - 4 * PowerSeries.X) * sqrtΔ) = -5 := by
    rw [PowerSeries.coeff_mul, hant, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc4_0 : PowerSeries.coeff 0 (1 - 4 * PowerSeries.X : ℤ⟦X⟧) = 1 := by simp
    have hc4_1 : PowerSeries.coeff 1 (1 - 4 * PowerSeries.X : ℤ⟦X⟧) = -4 := by
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_sub, h4,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    rw [hc4_0, hc4_1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc0,
      coeff_one_sqrt_motzkinDiscriminant_int hsq hc0]
    norm_num
  rw [map_sub, hLHS, hRHS1, hRHS2] at h1
  omega

/-- Real `PowerSeries.posSqrt` corollary of `thm_gf_stacked_literal_false` for both
`stackedPyramidSeries` and `stackedAnimalSeries` (`arXiv_v2.tex` line 428). -/
theorem thm_gf_stacked_literal_false_real :
    2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℝ ≠
      (1 - PowerSeries.X) * (1 - 3 * PowerSeries.X) -
        (1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) ∧
    2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedAnimalSeries ℝ ≠
      (1 - PowerSeries.X) * (1 - 3 * PowerSeries.X) -
        (1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) := by
  have hbase : 2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℝ ≠
      (1 - PowerSeries.X) * (1 - 3 * PowerSeries.X) -
        (1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ) := by
    intro heq
    have h1 := congrArg (PowerSeries.coeff 1) heq
    have hcS0 : PowerSeries.constantCoeff (stackedPyramidSeries ℝ) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stackedPyramidSeries,
        card_stackedPyramid_initial.1, Nat.cast_zero]
    have hLHS : PowerSeries.coeff 1
        (2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℝ) = 0 := by
      rw [show 2 * PowerSeries.X * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℝ =
          PowerSeries.X * (2 * (2 - 7 * PowerSeries.X) * stackedPyramidSeries ℝ) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        hcS0, mul_zero]
    have h4 : (4 : ℝ⟦X⟧) = PowerSeries.C 4 := (map_ofNat (PowerSeries.C (R := ℝ)) 4).symm
    have h3 : (3 : ℝ⟦X⟧) = PowerSeries.C 3 := (map_ofNat (PowerSeries.C (R := ℝ)) 3).symm
    have hpoly : (1 - PowerSeries.X : ℝ⟦X⟧) * (1 - 3 * PowerSeries.X) =
        1 - PowerSeries.C 4 * PowerSeries.X + PowerSeries.C 3 * PowerSeries.X ^ 2 := by
      rw [← h4, ← h3]; ring
    have hRHS1 :
        PowerSeries.coeff 1 ((1 - PowerSeries.X : ℝ⟦X⟧) * (1 - 3 * PowerSeries.X)) = -4 := by
      rw [hpoly, map_add, map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide),
        zero_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, PowerSeries.coeff_C_mul]
      simp
    have hsqrt1 : PowerSeries.coeff 1 (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) =
        -1 := by
      rw [PowerSeries.coeff_one_posSqrt, PowerSeries.coeff_one_motzkinDiscriminant]
      norm_num
    have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    have hRHS2 : PowerSeries.coeff 1
        ((1 - 4 * PowerSeries.X) * PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant ℝ)) =
        -5 := by
      rw [PowerSeries.coeff_mul, hant, Finset.sum_insert (by decide), Finset.sum_singleton]
      have hc4_0 : PowerSeries.coeff 0 (1 - 4 * PowerSeries.X : ℝ⟦X⟧) = 1 := by simp
      have hc4_1 : PowerSeries.coeff 1 (1 - 4 * PowerSeries.X : ℝ⟦X⟧) = -4 := by
        rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by decide), zero_sub, h4,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
      rw [hc4_0, hc4_1, PowerSeries.coeff_zero_posSqrt, hsqrt1]
      norm_num
    rw [map_sub, hLHS, hRHS1, hRHS2] at h1
    norm_num at h1
  exact ⟨hbase, by rwa [stackedAnimalSeries_eq_stackedPyramidSeries]⟩

/-- Counterexample (`arXiv_v2.tex` line 464): `S(z) ≠ z M_M(z)` over any nontrivial
commutative ring `R`, failing at `[z^3]` (`6 ≠ 5`). -/
theorem stackedPyramidSeries_eq_X_mul_meanderTotalSeries_false (R : Type*) [CommRing R]
    [Nontrivial R] :
    PowerSeries.coeff 3 (stackedPyramidSeries R) = 6 ∧
      PowerSeries.coeff 3 (PowerSeries.X * meanderTotalSeries R motzkinStepSet) = 5 ∧
      stackedPyramidSeries R ≠ PowerSeries.X * meanderTotalSeries R motzkinStepSet ∧
      stackedAnimalSeries R ≠ PowerSeries.X * meanderTotalSeries R motzkinStepSet := by
  have hc3S : PowerSeries.coeff 3 (stackedPyramidSeries R) = 6 := by
    rw [coeff_stackedPyramidSeries, card_stackedPyramid_initial.2.2.2.1]; norm_num
  have hc3M : PowerSeries.coeff 3 (PowerSeries.X * meanderTotalSeries R motzkinStepSet) = 5 := by
    rw [PowerSeries.coeff_succ_X_mul, (meanderTotalSeries_motzkin_initial_coeffs R).2.2.1]
  refine ⟨hc3S, hc3M, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h := congrArg (PowerSeries.coeff 3) heq
    rw [hc3S, hc3M] at h
    exact one_ne_zero (by linear_combination h : (1 : R) = 0)
  · rw [stackedAnimalSeries_eq_stackedPyramidSeries] at heq
    have h := congrArg (PowerSeries.coeff 3) heq
    rw [hc3S, hc3M] at h
    exact one_ne_zero (by linear_combination h : (1 : R) = 0)

/-- Natural-number counterexample (`arXiv_v2.tex` line 464): `[z^3] S = 6 ≠ 5 = [z^3] (z M_M)`
for both `stackedPyramidSeries ℕ` and `stackedAnimalSeries ℕ`. -/
theorem stackedPyramidSeries_nat_ne_X_mul_meanderTotalSeries :
    PowerSeries.coeff 3 (stackedPyramidSeries ℕ) = 6 ∧
      PowerSeries.coeff 3 (PowerSeries.X * meanderTotalSeries ℕ motzkinStepSet) = 5 ∧
      stackedPyramidSeries ℕ ≠ PowerSeries.X * meanderTotalSeries ℕ motzkinStepSet ∧
      stackedAnimalSeries ℕ ≠ PowerSeries.X * meanderTotalSeries ℕ motzkinStepSet := by
  have hc3S : PowerSeries.coeff 3 (stackedPyramidSeries ℕ) = 6 := by
    rw [coeff_stackedPyramidSeries, card_stackedPyramid_initial.2.2.2.1]
    simp
  have hc3M : PowerSeries.coeff 3 (PowerSeries.X * meanderTotalSeries ℕ motzkinStepSet) = 5 := by
    rw [PowerSeries.coeff_succ_X_mul, (meanderTotalSeries_motzkin_initial_coeffs ℕ).2.2.1]
  refine ⟨hc3S, hc3M, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h := congrArg (PowerSeries.coeff 3) heq; rw [hc3S, hc3M] at h; omega
  · rw [stackedAnimalSeries_eq_stackedPyramidSeries] at heq
    have h := congrArg (PowerSeries.coeff 3) heq; rw [hc3S, hc3M] at h; omega

end Papers.arxiv_2406_16417
