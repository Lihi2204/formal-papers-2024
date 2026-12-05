module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Algebra.Polynomial.GammaPositivity
public import PaperLib.Algebra.Polynomial.GammaUnimodality
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2406_18932.ExtendedAbExpansion
public import Papers.arxiv_2406_18932.MatroidFlatLabeling
public import Papers.arxiv_2406_18932.PosetPalindromicity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Evaluation Theorem, Coarse Flag Series, and Combinatorial $\gamma$-Positivity

This module proves the main evaluation identities and $\gamma$-positivity theorems of
`arXiv:2406.18932` under standard Lean axioms:

1. **Theorem 2.6** (`abEval_neg_X_extPsi`, `abEval_neg_X_extPsiIota`): for every finite graded
   bounded poset `P` (without any $R$-labeling hypothesis, establishing the remark following
   Theorem 2.6),
   $\mathrm{ex}\Psi_P(-x, 1, x) = (1 - x)^n H_P(x)$ and
   $\mathrm{ex}\widetilde{\Psi}_P(-x, 1, x) = (1 - x)^n \underline{H}_P(x)$.
2. **Corollary 2.8** (`cfHPNum`, `cfHPNum_eval_neg_X_X`, `cfHP`, `eval₂_denom_cfHP_ne_zero`,
   `cfHP_eval_neg_X_X`): the coarse flag Hilbert--Poincaré series
   $\mathrm{cfHP}_P(y, t) = (1 - t)^{-n} \mathrm{ex}\widetilde{\Psi}_P(y, 1, t)$ in
   `RatFunc (RatFunc ℚ)` has nonvanishing denominator under $(y, t) \mapsto (-x, x)$ and
   specializes to $\underline{H}_P(x)$.
3. **Theorems 1.1 and 1.2** (`chowPoly_eq_sum_gamma`, `augChowPoly_eq_sum_gamma`, and their
   matroid specializations `chowPoly_matroidFlat_eq_sum_gamma`,
   `augChowPoly_matroidFlat_eq_sum_gamma`): combinatorial $\gamma$-expansions over maximal chains
   with isolated descent sets.
4. **Corollary 1.3 and Remark 1.4**: $\gamma$-positivity, nonnegativity, palindromicity,
   self-reciprocity, unimodality, and the Lefschetz property for Chow and augmented Chow
   polynomials of graded posets admitting an $R$-labeling and of lattices of flats of finite
   matroids.

## Main declarations

- `Papers.«arxiv-2406.18932».abEval_neg_X_extPsi`,
  `Papers.«arxiv-2406.18932».abEval_neg_X_extPsiIota`: **Theorem 2.6** and its general-poset
  remark.
- `Papers.«arxiv-2406.18932».cfHPNum`, `Papers.«arxiv-2406.18932».cfHPNum_eval_neg_X_X`,
  `Papers.«arxiv-2406.18932».negXRatFuncHom`, `Papers.«arxiv-2406.18932».cfHP`,
  `Papers.«arxiv-2406.18932».eval₂_denom_cfHP_ne_zero`,
  `Papers.«arxiv-2406.18932».cfHP_eval_neg_X_X`: **Corollary 2.8**.
- `Papers.«arxiv-2406.18932».chowPoly_eq_sum_gamma`,
  `Papers.«arxiv-2406.18932».augChowPoly_eq_sum_gamma`,
  `Papers.«arxiv-2406.18932».chowPoly_matroidFlat_eq_sum_gamma`,
  `Papers.«arxiv-2406.18932».augChowPoly_matroidFlat_eq_sum_gamma`: **Theorems 1.1 and 1.2**
  and **Remark 1.4**.
- `Papers.«arxiv-2406.18932».isGammaPositiveAt_chowPoly`,
  `Papers.«arxiv-2406.18932».isGammaPositiveAt_augChowPoly`,
  `Papers.«arxiv-2406.18932».isSelfReciprocal_chowPoly`,
  `Papers.«arxiv-2406.18932».isSelfReciprocal_augChowPoly`,
  `Papers.«arxiv-2406.18932».isUnimodalFin_chowPoly`,
  `Papers.«arxiv-2406.18932».isUnimodalFin_augChowPoly`,
  `Papers.«arxiv-2406.18932».isLefschetzAt_chowPoly`,
  `Papers.«arxiv-2406.18932».isLefschetzAt_augChowPoly`: **Corollary 1.3** and **Remark 1.4**
  (with matroid specializations `*_matroidFlat`).

## Source correspondence

In `24-06_Stu.tex`:

- Theorem 1.1 (`\label{thm:main1}`, lines 202--210): `chowPoly_eq_sum_gamma`,
  `chowPoly_matroidFlat_eq_sum_gamma`.
- Theorem 1.2 (`\label{thm:main2}`, lines 212--220): `augChowPoly_eq_sum_gamma`,
  `augChowPoly_matroidFlat_eq_sum_gamma`.
- Corollary 1.3 & Remark 1.4 (lines 222--236): `isGammaPositiveAt_*`, `coeff_*_nonneg`,
  `isPalindromicAt_*`, `isSelfReciprocal_*`, `isUnimodalFin_*`, `isLefschetzAt_*`.
- Theorem 2.6 (`\label{thm:main3}`, lines 428--436) & Remark (lines 530--535):
  `abEval_neg_X_extPsi`, `abEval_neg_X_extPsiIota`.
- Corollary 2.8 (`\label{cor:coarsflagHP}`, lines 537--557): `cfHPNum`, `cfHPNum_eval_neg_X_X`,
  `cfHP`, `eval₂_denom_cfHP_ne_zero`, `cfHP_eval_neg_X_X`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. General Helpers and Theorem 2.6 -/

section EvaluationTheorem

private lemma map_abEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (y a b : R) (f : AbAlgebra) :
    φ (abEval y a b f) = abEval (φ y) (φ a) (φ b) f := by
  induction f using FreeAlgebra.induction with
  | grade0 p =>
    rw [abEval_algebraMap, abEval_algebraMap, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  | grade1 c =>
    cases c
    · rw [← varA_def, abEval_varA, abEval_varA]
    · rw [← varB_def, abEval_varB, abEval_varB]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

private lemma reflect_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, reflect_add, ih]

private lemma reflect_succ_of_natDegree_le {p : ℤ[X]} {d : ℕ} (hdeg : p.natDegree ≤ d) :
    Polynomial.reflect (d + 1) p = X * Polynomial.reflect d p := by
  have h1 : (1 : ℤ[X]).natDegree ≤ 1 := by simp
  have hmul := reflect_mul (1 : ℤ[X]) p h1 hdeg
  rw [one_mul, Nat.add_comm] at hmul
  have href1 : Polynomial.reflect 1 (1 : ℤ[X]) = X := by
    rw [show (1 : ℤ[X]) = X ^ 0 by simp, reflect_monomial, revAt_le (Nat.zero_le 1)]
    simp
  rwa [href1] at hmul

private lemma card_sub_one_le_totalRank {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (C : TopChain P) : C.1.card - 1 ≤ totalRank P := by
  have hsub : C.rankSet ⊆ Finset.range (totalRank P) := fun k hk ↦
    Finset.mem_range.mpr (C.mem_rankSet_lt hk)
  simpa [TopChain.card_rankSet] using Finset.card_le_card hsub

private lemma abEval_neg_X_chain_term {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] (C : TopChain P) :
    abEval (-X : ℤ[X]) 1 X (C.chainPoin • C.wtChain) =
      (1 - X) ^ totalRank P *
        Polynomial.reflect (totalRank P) (X ^ relRank C.minElem * C.chainReducedChi) := by
  have hle : C.1.card - 1 ≤ totalRank P := card_sub_one_le_totalRank C
  rw [abEval_neg_X_smul, TopChain.abEval_wtChain, ← C.one_sub_X_pow_mul_reflect_chainReducedChi,
    C.reflect_X_pow_mul_chainReducedChi]
  have hpow : (1 - X : ℤ[X]) ^ (C.1.card - 1) * (1 - X) ^ (totalRank P - (C.1.card - 1)) =
      (1 - X) ^ totalRank P := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  calc
    (1 - X) ^ (C.1.card - 1) *
        Polynomial.reflect (totalRank P - relRank C.minElem - (C.1.card - 1)) C.chainReducedChi *
        (X ^ (C.1.card - 1) * (1 - X) ^ (totalRank P - (C.1.card - 1)))
      = ((1 - X) ^ (C.1.card - 1) * (1 - X) ^ (totalRank P - (C.1.card - 1))) *
          (X ^ (C.1.card - 1) *
            Polynomial.reflect (totalRank P - relRank C.minElem - (C.1.card - 1))
              C.chainReducedChi) := by ring
    _ = (1 - X) ^ totalRank P *
          (X ^ (C.1.card - 1) *
            Polynomial.reflect (totalRank P - relRank C.minElem - (C.1.card - 1))
              C.chainReducedChi) := by rw [hpow]

/-- Evaluation of the Poincaré-extended `ab`-index at $(y, a, b) = (-x, 1, x)$: for every
finite graded bounded poset `P` (without any $R$-labeling hypothesis),
$\mathrm{ex}\Psi_P(-x, 1, x) = (1 - x)^n \cdot H_P(x)$. -/
theorem abEval_neg_X_extPsi {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    abEval (-X : ℤ[X]) 1 X (extPsi P) = (1 - X) ^ totalRank P * augChowPoly P := by
  by_cases hr0 : totalRank P = 0
  · simp [hr0]
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr0
    let _ : Fintype (TopChain P) := Fintype.ofFinite _
    rw [extPsi_eq_sum, map_sum]
    simp_rw [abEval_neg_X_chain_term]
    rw [← Finset.mul_sum, ← reflect_sum, ← augChowPoly_eq_sum hr1, reflect_augChowPoly]

/-- Evaluation of the $\iota$-reduced Poincaré-extended `ab`-index at $(y, a, b) = (-x, 1, x)$:
for every finite graded bounded poset `P` (without any $R$-labeling hypothesis),
$\mathrm{ex}\widetilde{\Psi}_P(-x, 1, x) = (1 - x)^n \cdot \underline{H}_P(x)$. -/
theorem abEval_neg_X_extPsiIota {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    abEval (-X : ℤ[X]) 1 X (extPsiIota P) = (1 - X) ^ totalRank P * chowPoly P := by
  classical
  by_cases hr0 : totalRank P = 0
  · simp [hr0]
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr0
    let _ : Fintype (TopChain P) := Fintype.ofFinite _
    have hne : (⊥ : P) ≠ ⊤ := fun h ↦ by
      rw [← relRank_top, ← h, relRank_bot] at hr0
      exact hr0 rfl
    have hmul :
        X * abEval (-X : ℤ[X]) 1 X (extPsiIota P) =
          X * ((1 - X) ^ totalRank P * chowPoly P) := by
      have hB : X * abEval (-X : ℤ[X]) 1 X (extPsiIota P) =
          abEval (-X : ℤ[X]) 1 X (varB * extPsiIota P) := by
        rw [map_mul, abEval_varB]
      rw [hB, varB_mul_extPsiIota_eq hr1, map_sum]
      have hterm : ∀ C ∈ (Finset.univ.filter fun C : TopChain P ↦ C.minElem = ⊥),
          abEval (-X : ℤ[X]) 1 X (C.chainPoin • C.wtChain) =
            X * ((1 - X) ^ totalRank P *
              Polynomial.reflect (totalRank P - 1) C.chainReducedChi) := by
        intro C hC
        have hbot : C.minElem = ⊥ := (Finset.mem_filter.mp hC).2
        have hcard : 2 ≤ C.1.card := by
          have hpair : ({⊥, ⊤} : Finset P) ⊆ C.1 :=
            Finset.insert_subset_iff.mpr
              ⟨hbot ▸ C.minElem_mem, Finset.singleton_subset_iff.mpr C.2.2⟩
          simpa [Finset.card_pair hne] using Finset.card_le_card hpair
        have hdeg : C.chainReducedChi.natDegree ≤ totalRank P - 1 := by
          have hd := C.natDegree_chainReducedChi_le
          rw [hbot, relRank_bot, tsub_zero] at hd
          omega
        have href :
            Polynomial.reflect (totalRank P) C.chainReducedChi =
              X * Polynomial.reflect (totalRank P - 1) C.chainReducedChi := by
          conv_lhs => rw [show totalRank P = (totalRank P - 1) + 1 by omega]
          exact reflect_succ_of_natDegree_le hdeg
        rw [abEval_neg_X_chain_term, hbot, relRank_bot, pow_zero, one_mul, href]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, ← reflect_sum,
        ← chowPoly_eq_sum hr1, reflect_chowPoly]
    exact mul_left_cancel₀ Polynomial.X_ne_zero hmul

end EvaluationTheorem

/-! ### 2. Coarse Flag Hilbert--Poincaré Series (`Corollary 2.8`) -/

section CoarseFlagHP

/-- The numerator polynomial $\mathrm{ex}\widetilde{\Psi}_P(y, 1, t) \in (\mathbb{Z}[y])[t]$
of the coarse flag Hilbert--Poincaré series, with inner indeterminate `C X` for $y$ and outer
indeterminate `X` for $t$. -/
noncomputable def cfHPNum (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (ℤ[X])[X] :=
  abEval (Polynomial.C Polynomial.X : (ℤ[X])[X]) 1 (Polynomial.X : (ℤ[X])[X]) (extPsiIota P)

/-- Unfolding equation for `cfHPNum`. -/
theorem cfHPNum_def (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P] :
    cfHPNum P =
      abEval (Polynomial.C Polynomial.X : (ℤ[X])[X]) 1 (Polynomial.X : (ℤ[X])[X])
        (extPsiIota P) := by
  rw [cfHPNum]

/-- Specializing $y \mapsto -x$ and $t \mapsto x$ evaluates `cfHPNum P` to
$(1 - x)^n \cdot \underline{H}_P(x)$. -/
theorem cfHPNum_eval_neg_X_X {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    (cfHPNum P).eval₂ (Polynomial.eval₂RingHom Polynomial.C (-X : ℤ[X])) (X : ℤ[X]) =
      (1 - X) ^ totalRank P * chowPoly P := by
  let φ : (ℤ[X])[X] →+* ℤ[X] :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C (-X : ℤ[X])) (X : ℤ[X])
  change φ (cfHPNum P) = _
  rw [cfHPNum_def, map_abEval]
  have h1 : φ (Polynomial.C Polynomial.X) = -X := by simp [φ]
  have h2 : φ 1 = 1 := map_one φ
  have h3 : φ Polynomial.X = X := by simp [φ]
  rw [h1, h2, h3, abEval_neg_X_extPsiIota]

private noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

private lemma intPolyToRatFunc_apply (p : ℤ[X]) :
    intPolyToRatFunc p = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := rfl

private lemma intPolyToRatFunc_X : intPolyToRatFunc (X : ℤ[X]) = (RatFunc.X : RatFunc ℚ) := by
  rw [intPolyToRatFunc_apply, Polynomial.map_X, RatFunc.algebraMap_X]

private lemma negX_polyHom_injective :
    Function.Injective
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (-X : ℚ[X]))) := by
  refine (RatFunc.algebraMap_injective ℚ).comp ?_
  intro p q hpq
  have hinv : ∀ r : ℚ[X],
      (Polynomial.eval₂RingHom Polynomial.C (-X : ℚ[X]))
        ((Polynomial.eval₂RingHom Polynomial.C (-X : ℚ[X])) r) = r := fun r ↦ by
    change (r.comp (-X)).comp (-X) = r
    rw [Polynomial.comp_assoc]
    simp
  have h := congrArg (Polynomial.eval₂RingHom Polynomial.C (-X : ℚ[X])) hpq
  rwa [hinv p, hinv q] at h

/-- The ring automorphism of `RatFunc ℚ` sending $y \mapsto -x$ (fixing $\mathbb{Q}$). -/
noncomputable def negXRatFuncHom : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom
    ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.eval₂RingHom Polynomial.C (-X : ℚ[X])))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ negX_polyHom_injective)

/-- `negXRatFuncHom` maps `RatFunc.X` to `-RatFunc.X`. -/
@[simp]
theorem negXRatFuncHom_X : negXRatFuncHom (RatFunc.X : RatFunc ℚ) = -RatFunc.X := by
  rw [negXRatFuncHom, RatFunc.liftRingHom_X]
  simp [RatFunc.algebraMap_X]

/-- `negXRatFuncHom` fixes constants `RatFunc.C q`. -/
theorem negXRatFuncHom_C (q : ℚ) : negXRatFuncHom (RatFunc.C q) = RatFunc.C q := by
  rw [negXRatFuncHom, RatFunc.liftRingHom_C]
  simp [RatFunc.algebraMap_C]

/-- The coarse flag Hilbert--Poincaré series
$\mathrm{cfHP}_P(y, t) = (1 - t)^{-n} \mathrm{ex}\widetilde{\Psi}_P(y, 1, t)$
in `RatFunc (RatFunc ℚ)`, with coefficient variable $y = \mathrm{C}(\mathrm{X})$ and outer
variable $t = \mathrm{X}$. -/
noncomputable def cfHP (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : RatFunc (RatFunc ℚ) :=
  abEval (RatFunc.C (RatFunc.X : RatFunc ℚ)) 1 (RatFunc.X : RatFunc (RatFunc ℚ)) (extPsiIota P) /
    (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ totalRank P

/-- Unfolding equation for `cfHP`. -/
theorem cfHP_def (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P] [GradeOrder ℕ P] :
    cfHP P =
      abEval (RatFunc.C (RatFunc.X : RatFunc ℚ)) 1 (RatFunc.X : RatFunc (RatFunc ℚ))
          (extPsiIota P) /
        (1 - (RatFunc.X : RatFunc (RatFunc ℚ))) ^ totalRank P := by
  rw [cfHP]

private lemma cfHP_eq_div (P : Type*) [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    cfHP P =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
          (abEval (Polynomial.C (RatFunc.X : RatFunc ℚ)) 1 (Polynomial.X : (RatFunc ℚ)[X])
            (extPsiIota P)) /
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
          ((1 - (Polynomial.X : (RatFunc ℚ)[X])) ^ totalRank P) := by
  rw [cfHP_def, map_abEval, RatFunc.algebraMap_C, map_one, RatFunc.algebraMap_X,
    map_pow, map_sub, map_one, RatFunc.algebraMap_X]

private lemma one_sub_ratFuncX_ne_zero : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
  intro h
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X) = 0 := by
    simpa [RatFunc.algebraMap_X] using h
  have h2 : (1 - Polynomial.X : ℚ[X]) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa using h1)
  exact Polynomial.one_sub_X_ne_zero h2

/-- The reduced denominator of `cfHP P` does not vanish under $(y, t) \mapsto (-x, x)$. -/
theorem eval₂_denom_cfHP_ne_zero {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    (cfHP P).denom.eval₂ negXRatFuncHom (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have hdvd : (cfHP P).denom ∣ (1 - (Polynomial.X : (RatFunc ℚ)[X])) ^ totalRank P := by
    rw [cfHP_eq_div]
    exact RatFunc.denom_div_dvd _ _
  rcases hdvd with ⟨q, hq⟩
  intro hzero
  have hD : ((1 - (Polynomial.X : (RatFunc ℚ)[X])) ^ totalRank P).eval₂ negXRatFuncHom
      (RatFunc.X : RatFunc ℚ) = 0 := by
    rw [hq, Polynomial.eval₂_mul, hzero, zero_mul]
  have hDeval : ((1 - (Polynomial.X : (RatFunc ℚ)[X])) ^ totalRank P).eval₂ negXRatFuncHom
      (RatFunc.X : RatFunc ℚ) = (1 - (RatFunc.X : RatFunc ℚ)) ^ totalRank P := by
    rw [eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]
  rw [hDeval] at hD
  exact pow_ne_zero (totalRank P) one_sub_ratFuncX_ne_zero hD

/-- Evaluating the coarse flag Hilbert--Poincaré series `cfHP P : RatFunc (RatFunc ℚ)` at
$(y, t) = (-x, x)$ yields the Chow polynomial `chowPoly P` (embedded in `RatFunc ℚ`). -/
theorem cfHP_eval_neg_X_X {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] :
    RatFunc.eval negXRatFuncHom (RatFunc.X : RatFunc ℚ) (cfHP P) =
      algebraMap ℚ[X] (RatFunc ℚ) ((chowPoly P).map (Int.castRingHom ℚ)) := by
  set N : (RatFunc ℚ)[X] :=
    abEval (Polynomial.C (RatFunc.X : RatFunc ℚ)) 1 (Polynomial.X : (RatFunc ℚ)[X])
      (extPsiIota P)
  set D : (RatFunc ℚ)[X] := (1 - (Polynomial.X : (RatFunc ℚ)[X])) ^ totalRank P
  have hD_ne : D ≠ 0 := pow_ne_zero _ Polynomial.one_sub_X_ne_zero
  have hnum_denom : (cfHP P).num * D = N * (cfHP P).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hD_ne).mpr (cfHP_eq_div P)
  have hev := congrArg (Polynomial.eval₂RingHom negXRatFuncHom (RatFunc.X : RatFunc ℚ)) hnum_denom
  simp only [map_mul, Polynomial.coe_eval₂RingHom] at hev
  have hDeval : D.eval₂ negXRatFuncHom (RatFunc.X : RatFunc ℚ) =
      (1 - (RatFunc.X : RatFunc ℚ)) ^ totalRank P := by
    dsimp only [D]
    rw [eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]
  have hDval_ne : D.eval₂ negXRatFuncHom (RatFunc.X : RatFunc ℚ) ≠ 0 := by
    rw [hDeval]
    exact pow_ne_zero _ one_sub_ratFuncX_ne_zero
  have hNeval : N.eval₂ negXRatFuncHom (RatFunc.X : RatFunc ℚ) =
      (1 - (RatFunc.X : RatFunc ℚ)) ^ totalRank P *
        intPolyToRatFunc (chowPoly P) := by
    let ψ : (RatFunc ℚ)[X] →+* RatFunc ℚ :=
      Polynomial.eval₂RingHom negXRatFuncHom (RatFunc.X : RatFunc ℚ)
    change ψ N = _
    dsimp only [N]
    rw [map_abEval]
    have h1 : ψ (Polynomial.C (RatFunc.X : RatFunc ℚ)) = -RatFunc.X := by simp [ψ]
    have h2 : ψ 1 = 1 := map_one ψ
    have h3 : ψ (Polynomial.X : (RatFunc ℚ)[X]) = RatFunc.X := by simp [ψ]
    rw [h1, h2, h3]
    have hcomp : abEval (-RatFunc.X : RatFunc ℚ) 1 (RatFunc.X : RatFunc ℚ) (extPsiIota P) =
        intPolyToRatFunc (abEval (-X : ℤ[X]) 1 X (extPsiIota P)) := by
      rw [map_abEval, map_neg, map_one, intPolyToRatFunc_X]
    rw [hcomp, abEval_neg_X_extPsiIota, map_mul, map_pow, map_sub, map_one, intPolyToRatFunc_X]
  rw [RatFunc.eval, div_eq_iff (eval₂_denom_cfHP_ne_zero (P := P))]
  apply mul_right_cancel₀ hDval_ne
  rw [mul_assoc, mul_comm ((cfHP P).denom.eval₂ _ _), ← mul_assoc, hev, hNeval, hDeval]
  rw [intPolyToRatFunc_apply]
  ring

end CoarseFlagHP

/-! ### 3. Combinatorial $\gamma$-Expansions (`Theorems 1.1 and 1.2`) -/

section GammaExpansions

private lemma hasAdjTrue_map_range'_eq_false_iff (f : ℕ → Bool) :
    ∀ (m a : ℕ),
      hasAdjTrue ((List.range' a m).map f) = false ↔
        ∀ i, i + 1 < m → f (a + i) = true → f (a + i + 1) = false
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, a => by
    have hstep : List.range' a (m + 2) = a :: (a + 1) :: List.range' (a + 2) m := rfl
    have hstep1 : List.range' (a + 1) (m + 1) = (a + 1) :: List.range' (a + 2) m := rfl
    rw [hstep, List.map_cons, List.map_cons]
    have ih := hasAdjTrue_map_range'_eq_false_iff f (m + 1) (a + 1)
    rw [hstep1, List.map_cons] at ih
    cases h0 : f a with
    | false =>
      rw [hasAdjTrue_false_cons, ih]
      refine ⟨fun h i hi hfi ↦ ?_, fun h i hi hfi ↦ ?_⟩
      · cases i with
        | zero => simp [h0] at hfi
        | succ j =>
          have hj := h j (by omega) (by rwa [show a + 1 + j = a + (j + 1) by omega])
          rwa [show a + 1 + j + 1 = a + (j + 1) + 1 by omega] at hj
      · have hj := h (i + 1) (by omega) (by rwa [show a + (i + 1) = a + 1 + i by omega])
        rwa [show a + (i + 1) + 1 = a + 1 + i + 1 by omega] at hj
    | true =>
      cases h1 : f (a + 1) with
      | false =>
        rw [hasAdjTrue_true_false]
        rw [h1] at ih
        rw [ih]
        refine ⟨fun h i hi hfi ↦ ?_, fun h i hi hfi ↦ ?_⟩
        · cases i with
          | zero => simpa using h1
          | succ j =>
            have hj := h j (by omega) (by rwa [show a + 1 + j = a + (j + 1) by omega])
            rwa [show a + 1 + j + 1 = a + (j + 1) + 1 by omega] at hj
        · have hj := h (i + 1) (by omega) (by rwa [show a + (i + 1) = a + 1 + i by omega])
          rwa [show a + (i + 1) + 1 = a + 1 + i + 1 by omega] at hj
      | true =>
        rw [hasAdjTrue_true_true]
        simp only [Bool.true_eq_false, false_iff, not_forall]
        refine ⟨0, by omega, by simpa using h0, by simpa using h1⟩

private def desBoolList {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) : List Bool :=
  (List.range (totalRank P - 1)).map fun i ↦ decide (i + 1 ∈ F.desSet lam)

private lemma desBoolList_length {P : Type*} [PartialOrder P] [BoundedOrder P] [GradeOrder ℕ P]
    (F : MaxChain P) (lam : EdgeLabeling P) :
    (desBoolList F lam).length = totalRank P - 1 := by
  simp [desBoolList]

private lemma count_true_map_range_decide (m : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ m) :
    ((List.range m).map fun i ↦ decide (i + 1 ∈ S)).count true = S.card := by
  have h1 : ((List.range m).map fun i ↦ decide (i + 1 ∈ S)).count true =
      ((Finset.range m).filter fun i ↦ i + 1 ∈ S).card := by
    clear hS
    induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.count_append, List.map_singleton,
        List.count_singleton, Finset.range_add_one, Finset.filter_insert]
      by_cases hr : r + 1 ∈ S
      · have hnot : r ∉ (Finset.range r).filter fun i ↦ i + 1 ∈ S := by simp
        simp [hr, ih, Finset.card_insert_of_notMem hnot]
      · simp [hr, ih]
  rw [h1]
  refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Nat.succ.inj h) fun k hk ↦ ?_
  obtain ⟨hk1, hkm⟩ := hS k hk
  refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
  rwa [Nat.sub_add_cancel hk1]

private lemma desBoolList_count_true {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) :
    (desBoolList F lam).count true = F.des lam := by
  rw [desBoolList, MaxChain.des_def]
  exact count_true_map_range_decide (totalRank P - 1) (F.desSet lam) fun _ hk ↦
    MaxChain.mem_desSet_le hk

private lemma hasAdjTrue_desBoolList_eq_false_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) :
    hasAdjTrue (desBoolList F lam) = false ↔ IsIsolatedDes (F.desSet lam) := by
  rw [desBoolList, List.range_eq_range', hasAdjTrue_map_range'_eq_false_iff, isIsolatedDes_def]
  constructor
  · intro h k hk
    obtain ⟨hk1, hkle⟩ := MaxChain.mem_desSet_le hk
    by_cases hlt : k < totalRank P - 1
    · have hfalse := h (k - 1) (by omega) (by simpa [Nat.sub_add_cancel hk1] using hk)
      simpa [Nat.sub_add_cancel hk1] using hfalse
    · intro hsucc
      have hle2 := (MaxChain.mem_desSet_le hsucc).2
      omega
  · intro hiso i hi hfi
    have hmem : i + 1 ∈ F.desSet lam := by simpa using hfi
    have hnot : i + 1 + 1 ∉ F.desSet lam := hiso (i + 1) hmem
    simpa [Nat.zero_add] using hnot

private lemma desBoolList_head_ne_true_iff {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] (F : MaxChain P) (lam : EdgeLabeling P) :
    (desBoolList F lam).head? ≠ some true ↔ 1 ∉ F.desSet lam := by
  dsimp only [desBoolList]
  cases hm : totalRank P - 1 with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.head?_nil, ne_eq, reduceCtorEq,
      not_false_eq_true, true_iff]
    intro h1
    have := MaxChain.mem_desSet_lt h1
    omega
  | succ r =>
    rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
    simp

/-- For any maximal chain `F` with isolated descent set, `2 * F.des lam ≤ totalRank P`. -/
theorem des_mul_two_le_of_isIsolatedDes {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] {F : MaxChain P} {lam : EdgeLabeling P}
    (hiso : IsIsolatedDes (F.desSet lam)) :
    2 * F.des lam ≤ totalRank P := by
  by_cases hr0 : totalRank P = 0
  · have hemp : F.desSet lam = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := MaxChain.mem_desSet_lt hk; omega
    simp [MaxChain.des_def, hemp]
  · have h := two_mul_count_true_le_of_not_hasAdjTrue (false :: desBoolList F lam) (by simp)
      (by rw [hasAdjTrue_false_cons, hasAdjTrue_desBoolList_eq_false_iff]; exact hiso)
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      List.length_cons, desBoolList_count_true, desBoolList_length] at h
    omega

/-- For any maximal chain `F` with isolated descent set not containing `1`,
`2 * F.des lam ≤ totalRank P - 1`. -/
theorem des_mul_two_le_sub_one_of_isIsolatedDes {P : Type*} [PartialOrder P] [BoundedOrder P]
    [GradeOrder ℕ P] {F : MaxChain P} {lam : EdgeLabeling P}
    (hiso : IsIsolatedDes (F.desSet lam)) (h1 : 1 ∉ F.desSet lam) :
    2 * F.des lam ≤ totalRank P - 1 := by
  have h := two_mul_count_true_le_of_not_hasAdjTrue (desBoolList F lam)
    ((desBoolList_head_ne_true_iff F lam).mpr h1)
    ((hasAdjTrue_desBoolList_eq_false_iff F lam).mpr hiso)
  rwa [desBoolList_count_true, desBoolList_length] at h

/-- Combinatorial $\gamma$-expansion of the augmented Chow polynomial: for every finite graded
bounded poset `P` admitting an $R$-labeling `lam`, $H_P(x) = \sum_{\mathcal{F}}
x^{\mathrm{des}(\mathcal{F})} (1 + x)^{n - 2\,\mathrm{des}(\mathcal{F})}$ summed over maximal
chains with isolated descent set. -/
theorem augChowPoly_eq_sum_gamma {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    [Fintype (MaxChain P)]
    [DecidablePred (fun F : MaxChain P ↦ IsIsolatedDes (F.desSet lam))] :
    augChowPoly P =
      ∑ F : MaxChain P with IsIsolatedDes (F.desSet lam),
        X ^ F.des lam * (1 + X) ^ (totalRank P - 2 * F.des lam) := by
  by_cases hr0 : totalRank P = 0
  · rw [augChowPoly_of_totalRank_zero hr0]
    obtain ⟨F₀', _, _⟩ := isRLabeling_def.mp hlam (bot_le : (⊥ : P) ≤ ⊤)
    let F₀ : MaxChain P := F₀'
    have huniq : ∀ F : MaxChain P, F = F₀ := fun F ↦
      IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ by
        have hi0 : i = 0 := by change i < totalRank P + 1 at hi; omega
        subst hi0; exact F.apply_zero.trans F₀.apply_zero.symm)
    have hemp : F₀.desSet lam = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := MaxChain.mem_desSet_lt hk; omega
    have hiso0 : IsIsolatedDes (F₀.desSet lam) := by simp [isIsolatedDes_def, hemp]
    rw [Finset.sum_eq_single F₀]
    · simp [MaxChain.des_def, hemp, hr0]
    · intro F _ hne; exact absurd (huniq F) hne
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hiso0⟩) hnot
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr0
    apply mul_left_cancel₀ (pow_ne_zero (totalRank P) Polynomial.one_sub_X_ne_zero)
    rw [← abEval_neg_X_extPsi, extPsi_eq_omegaSub_abIndex hlam, abIndex_eq_sum_statMon_empty hlam,
      map_sum, map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [statMon_empty_eq_varA_mul F lam hr1, ← abWord_cons_false]
    change abEval (-X : ℤ[X]) 1 X (omegaSub (abWord (false :: desBoolList F lam))) = _
    rw [abEval_neg_X_omegaSub_abWord (by simp)]
    simp only [hasAdjTrue_false_cons, List.length_cons, List.count_cons, beq_iff_eq,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero, desBoolList_length, desBoolList_count_true,
      show totalRank P - 1 + 1 = totalRank P by omega]
    by_cases hiso : IsIsolatedDes (F.desSet lam)
    · have hfa : hasAdjTrue (desBoolList F lam) = false :=
        (hasAdjTrue_desBoolList_eq_false_iff F lam).mpr hiso
      simp only [hfa, Bool.false_eq_true, ↓reduceIte, hiso]
      ring
    · have htr : hasAdjTrue (desBoolList F lam) = true :=
        Bool.eq_true_of_not_eq_false fun hf ↦
          hiso ((hasAdjTrue_desBoolList_eq_false_iff F lam).mp hf)
      simp only [htr, ↓reduceIte, hiso]

/-- Combinatorial $\gamma$-expansion of the Chow polynomial: for every finite graded bounded
poset `P` admitting an $R$-labeling `lam`, $\underline{H}_P(x) = \sum_{\mathcal{F}}
x^{\mathrm{des}(\mathcal{F})} (1 + x)^{n - 1 - 2\,\mathrm{des}(\mathcal{F})}$ summed over
maximal chains with isolated descent set not containing `1`. -/
theorem chowPoly_eq_sum_gamma {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam)
    [Fintype (MaxChain P)]
    [DecidablePred (fun F : MaxChain P ↦ IsIsolatedDes (F.desSet lam) ∧ 1 ∉ F.desSet lam)] :
    chowPoly P =
      ∑ F : MaxChain P with IsIsolatedDes (F.desSet lam) ∧ 1 ∉ F.desSet lam,
        X ^ F.des lam * (1 + X) ^ (totalRank P - 1 - 2 * F.des lam) := by
  by_cases hr0 : totalRank P = 0
  · rw [chowPoly_of_totalRank_zero hr0]
    obtain ⟨F₀', _, _⟩ := isRLabeling_def.mp hlam (bot_le : (⊥ : P) ≤ ⊤)
    let F₀ : MaxChain P := F₀'
    have huniq : ∀ F : MaxChain P, F = F₀ := fun F ↦
      IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ by
        have hi0 : i = 0 := by change i < totalRank P + 1 at hi; omega
        subst hi0; exact F.apply_zero.trans F₀.apply_zero.symm)
    have hemp : F₀.desSet lam = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := MaxChain.mem_desSet_lt hk; omega
    have hcond : IsIsolatedDes (F₀.desSet lam) ∧ 1 ∉ F₀.desSet lam := by
      simp [isIsolatedDes_def, hemp]
    rw [Finset.sum_eq_single F₀]
    · simp [MaxChain.des_def, hemp, hr0]
    · intro F _ hne; exact absurd (huniq F) hne
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ F₀, hcond⟩) hnot
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr0
    apply mul_left_cancel₀ (pow_ne_zero (totalRank P) Polynomial.one_sub_X_ne_zero)
    rw [← abEval_neg_X_extPsiIota, extPsiIota_def, extPsi_eq_omegaSub_abIndex hlam,
      abIndex_eq_sum_statMon_empty hlam, map_sum, map_sum, map_sum, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [statMon_empty_eq_varA_mul F lam hr1]
    change abEval (-X : ℤ[X]) 1 X (iotaLin (omegaSub (varA * abWord (desBoolList F lam)))) = _
    rw [abEval_neg_X_iotaLin_omegaSub_varA_mul_abWord, desBoolList_length, desBoolList_count_true,
      show totalRank P - 1 + 1 = totalRank P by omega]
    by_cases hcond : IsIsolatedDes (F.desSet lam) ∧ 1 ∉ F.desSet lam
    · have hcond' : (desBoolList F lam).head? ≠ some true ∧
          hasAdjTrue (desBoolList F lam) = false :=
        ⟨(desBoolList_head_ne_true_iff F lam).mpr hcond.2,
         (hasAdjTrue_desBoolList_eq_false_iff F lam).mpr hcond.1⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      ring
    · have hcond' : ¬ ((desBoolList F lam).head? ≠ some true ∧
          hasAdjTrue (desBoolList F lam) = false) := fun h ↦
        hcond ⟨(hasAdjTrue_desBoolList_eq_false_iff F lam).mp h.2,
          (desBoolList_head_ne_true_iff F lam).mp h.1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond',
        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

/-- Combinatorial $\gamma$-expansion of the augmented Chow polynomial of `M.Flat` via Stanley's
$R$-labeling for any finite matroid `M`. -/
theorem augChowPoly_matroidFlat_eq_sum_gamma {α : Type*} (M : Matroid α) [M.Finite]
    [Fintype (MaxChain M.Flat)]
    [DecidablePred
      (fun F : MaxChain M.Flat ↦ IsIsolatedDes (F.desSet (stanleyMatroidLabeling M)))] :
    augChowPoly M.Flat =
      ∑ F : MaxChain M.Flat with IsIsolatedDes (F.desSet (stanleyMatroidLabeling M)),
        X ^ F.des (stanleyMatroidLabeling M) *
          (1 + X) ^ (M.rank - 2 * F.des (stanleyMatroidLabeling M)) := by
  simpa [totalRank_matroidFlat] using
    augChowPoly_eq_sum_gamma (stanleyMatroidLabeling_isRLabeling M)

/-- Combinatorial $\gamma$-expansion of the Chow polynomial of `M.Flat` via Stanley's
$R$-labeling for any finite matroid `M`. -/
theorem chowPoly_matroidFlat_eq_sum_gamma {α : Type*} (M : Matroid α) [M.Finite]
    [Fintype (MaxChain M.Flat)]
    [DecidablePred (fun F : MaxChain M.Flat ↦
      IsIsolatedDes (F.desSet (stanleyMatroidLabeling M)) ∧
        1 ∉ F.desSet (stanleyMatroidLabeling M))] :
    chowPoly M.Flat =
      ∑ F : MaxChain M.Flat with
          IsIsolatedDes (F.desSet (stanleyMatroidLabeling M)) ∧
            1 ∉ F.desSet (stanleyMatroidLabeling M),
        X ^ F.des (stanleyMatroidLabeling M) *
          (1 + X) ^ (M.rank - 1 - 2 * F.des (stanleyMatroidLabeling M)) := by
  simpa [totalRank_matroidFlat] using
    chowPoly_eq_sum_gamma (stanleyMatroidLabeling_isRLabeling M)

end GammaExpansions

/-! ### 4. Corollary 1.3 and Remark 1.4: $\gamma$-Positivity, Palindromicity, and Unimodality -/

section GammaPositivityAndConsequences

private lemma isGammaPositiveAt_sum_gammaBasis {ι : Type*} (s : Finset ι) (d : ℕ)
    (k : ι → ℕ) (hk : ∀ x ∈ s, 2 * k x ≤ d) :
    (∑ x ∈ s, (X : ℤ[X]) ^ k x * (1 + X) ^ (d - 2 * k x)).IsGammaPositiveAt d := by
  classical
  let γ : ℕ → ℤ := fun j ↦ ((s.filter fun x ↦ k x = j).card : ℤ)
  rw [isGammaPositiveAt_iff]
  refine ⟨γ, fun j _ ↦ Nat.cast_nonneg _, ?_⟩
  rw [gammaExpand_def]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.range (d / 2 + 1)) (g := k)
    (f := fun x ↦ (X : ℤ[X]) ^ k x * (1 + X) ^ (d - 2 * k x))
    (fun x hx ↦ Finset.mem_range.mpr (by have := hk x hx; omega))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ x ∈ s.filter (fun x ↦ k x = j), (X : ℤ[X]) ^ k x * (1 + X) ^ (d - 2 * k x) =
        ∑ _x ∈ s.filter (fun x ↦ k x = j), (X : ℤ[X]) ^ j * (1 + X) ^ (d - 2 * j) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, gammaBasis_def, C_eq_natCast]

private lemma intervalPoin_eval_zero {P : Type*} [PartialOrder P] [Finite P] [GradeOrder ℕ P]
    {u v : P} (huv : u ≤ v) :
    (intervalPoin u v).eval 0 = 1 := by
  classical
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  rw [intervalPoin_eq_sum]
  change (Polynomial.evalRingHom 0) _ = 1
  rw [map_sum, Finset.sum_eq_single u]
  · simp [posetMu_self]
  · intro x hx hne
    have hlt : u < x := lt_of_le_of_ne (Finset.mem_Icc.mp hx).1 hne.symm
    have hpos : grade ℕ x - grade ℕ u ≠ 0 := by
      have := grade_strictMono (𝕆 := ℕ) hlt; omega
    simp [zero_pow hpos]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, huv⟩) hnot

/-- Constant term of `augChowPoly P` is `1` for every finite graded bounded poset `P`. -/
theorem coeff_zero_augChowPoly_eq_one {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (augChowPoly P).coeff 0 = 1 := by
  classical
  let _ : Fintype (TopChain P) := Fintype.ofFinite _
  have hev := congrArg (Polynomial.evalRingHom (0 : ℤ)) (abEval_neg_X_extPsi (P := P))
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_zero,
    one_pow, one_mul, coeff_zero_eq_eval_zero] at hev ⊢
  rw [← hev]
  change (Polynomial.evalRingHom (0 : ℤ)) (abEval (-X : ℤ[X]) 1 X (extPsi P)) = 1
  rw [map_abEval]
  have h0 : (Polynomial.evalRingHom (0 : ℤ)) (-X : ℤ[X]) = 0 := by simp
  have h1 : (Polynomial.evalRingHom (0 : ℤ)) (1 : ℤ[X]) = 1 := by simp
  have hX : (Polynomial.evalRingHom (0 : ℤ)) (X : ℤ[X]) = 0 := by simp
  rw [h0, h1, hX, extPsi_eq_sum, map_sum]
  let C₀ : TopChain P := ⟨{⊤}, by simp⟩
  have hC₀_min : C₀.minElem = ⊤ := (TopChain.minElem_eq_top_iff C₀).mpr rfl
  rw [Finset.sum_eq_single C₀]
  · rw [TopChain.chainPoin_of_minElem_eq_top hC₀_min, one_smul, TopChain.abEval_wtChain]
    simp [C₀]
  · intro C _ hne
    have hcard : C.1.card - 1 ≠ 0 := by
      intro hz
      have hpos : 1 ≤ C.1.card := Finset.card_pos.mpr ⟨⊤, C.2.2⟩
      have h1c : C.1.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1c
      have htop : (⊤ : P) = x := Finset.mem_singleton.mp (hx ▸ C.2.2)
      exact hne (TopChain.ext (hx.trans (htop ▸ rfl)))
    rw [abEval_smul, TopChain.abEval_wtChain, zero_pow hcard, zero_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ C₀) hnot

/-- Constant term of `chowPoly P` is `1` for every finite graded bounded poset `P`. -/
theorem coeff_zero_chowPoly_eq_one {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (chowPoly P).coeff 0 = 1 := by
  classical
  by_cases hr0 : totalRank P = 0
  · simp [hr0]
  · have hr1 : 1 ≤ totalRank P := Nat.pos_of_ne_zero hr0
    let _ : Fintype (TopChain P) := Fintype.ofFinite _
    have hbot_lt : (⊥ : P) < ⊤ := lt_of_le_of_ne bot_le fun h ↦ by
      rw [← relRank_top, ← h, relRank_bot] at hr0; exact hr0 rfl
    have hcoeff1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1)
      (congrArg (X * ·) (abEval_neg_X_extPsiIota (P := P)))
    have hlhs : (X * ((1 - X) ^ totalRank P * chowPoly P)).coeff 1 = (chowPoly P).coeff 0 := by
      rw [coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
        sub_zero, one_pow, one_mul, coeff_zero_eq_eval_zero]
    rw [hlhs] at hcoeff1
    rw [← hcoeff1]
    have hB : X * abEval (-X : ℤ[X]) 1 X (extPsiIota P) =
        abEval (-X : ℤ[X]) 1 X (varB * extPsiIota P) := by
      rw [map_mul, abEval_varB]
    rw [hB, varB_mul_extPsiIota_eq hr1, map_sum, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    let C₀ : TopChain P := ⟨{⊤}, by simp⟩
    have hC₀_min : C₀.minElem = ⊤ := (TopChain.minElem_eq_top_iff C₀).mpr rfl
    let C₁ : TopChain P := TopChain.insertBelow (⊥ : P) C₀ (hC₀_min ▸ hbot_lt)
    have hC₁_min : C₁.minElem = ⊥ := TopChain.minElem_insertBelow _ _ _
    have hC₁_val : C₁.1 = ({⊥, ⊤} : Finset P) := TopChain.coe_insertBelow _ _ _
    have hC₁_card : C₁.1.card = 2 := by
      rw [hC₁_val]
      exact Finset.card_pair hbot_lt.ne
    rw [Finset.sum_eq_single C₁]
    · rw [abEval_neg_X_smul, TopChain.abEval_wtChain, hC₁_card,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one,
        show C₁.chainPoin.comp (-X) * (X * (1 - X) ^ (totalRank P - 1)) =
          X * (C₁.chainPoin.comp (-X) * (1 - X) ^ (totalRank P - 1)) by ring,
        coeff_X_mul, coeff_zero_eq_eval_zero, eval_mul, eval_comp, eval_pow, eval_sub, eval_one,
        eval_neg, eval_X, neg_zero, sub_zero, one_pow, mul_one,
        TopChain.chainPoin_insertBelow, hC₀_min, TopChain.chainPoin_of_minElem_eq_top hC₀_min,
        mul_one]
      exact intervalPoin_eval_zero (bot_le : (⊥ : P) ≤ ⊤)
    · intro C hC hne
      have hbot : C.minElem = ⊥ := (Finset.mem_filter.mp hC).2
      have hsub : ({⊥, ⊤} : Finset P) ⊆ C.1 :=
        Finset.insert_subset_iff.mpr ⟨hbot ▸ C.minElem_mem, Finset.singleton_subset_iff.mpr C.2.2⟩
      have hne_set : ({⊥, ⊤} : Finset P) ≠ C.1 := fun heq ↦
        hne (TopChain.ext (heq.symm.trans hC₁_val.symm))
      have hss : ({⊥, ⊤} : Finset P) ⊂ C.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩
      have hcard3 : 3 ≤ C.1.card := by
        have := Finset.card_lt_card hss
        rw [Finset.card_pair hbot_lt.ne] at this
        omega
      rw [abEval_neg_X_smul, TopChain.abEval_wtChain,
        show C.1.card - 1 = (C.1.card - 3) + 2 by omega, pow_add,
        show C.chainPoin.comp (-X) *
            (X ^ (C.1.card - 3) * X ^ 2 * (1 - X) ^ (totalRank P - ((C.1.card - 3) + 2))) =
          X * (X * (C.chainPoin.comp (-X) *
            (X ^ (C.1.card - 3) * (1 - X) ^ (totalRank P - ((C.1.card - 3) + 2))))) by ring,
        coeff_X_mul, coeff_X_mul_zero]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ C₁, hC₁_min⟩) hnot

/-- Leading coefficient `(chowPoly P).coeff (totalRank P - 1) = 1` for every finite graded
bounded poset `P`. -/
theorem coeff_top_chowPoly_eq_one {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (chowPoly P).coeff (totalRank P - 1) = 1 := by
  have h := coeff_chowPoly_symm P (Nat.zero_le (totalRank P - 1))
  simpa [coeff_zero_chowPoly_eq_one] using h

/-- Leading coefficient `(augChowPoly P).coeff (totalRank P) = 1` for every finite graded bounded
poset `P`. -/
theorem coeff_top_augChowPoly_eq_one {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (augChowPoly P).coeff (totalRank P) = 1 := by
  have h := coeff_augChowPoly_symm P (Nat.zero_le (totalRank P))
  simpa [coeff_zero_augChowPoly_eq_one] using h

/-- A polynomial `p : ℤ[X]` is palindromic at degree `d` if `p.natDegree ≤ d` and
`Polynomial.reflect d p = p`. -/
def IsPalindromicAt (p : ℤ[X]) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ Polynomial.reflect d p = p

/-- A polynomial `p : ℤ[X]` satisfies the Lefschetz property at degree `d` if it is
palindromic at degree `d` and its coefficient sequence on `0, ..., d` is unimodal. -/
def IsLefschetzAt (p : ℤ[X]) (d : ℕ) : Prop :=
  IsPalindromicAt p d ∧ IsUnimodalFin (fun i : Fin (d + 1) ↦ p.coeff i.1)

/-- Palindromicity of `chowPoly P` at degree `totalRank P - 1` for every finite graded bounded
poset `P`. -/
theorem isPalindromicAt_chowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : IsPalindromicAt (chowPoly P) (totalRank P - 1) :=
  ⟨natDegree_chowPoly_le, reflect_chowPoly P⟩

/-- Palindromicity of `augChowPoly P` at degree `totalRank P` for every finite graded bounded
poset `P`. -/
theorem isPalindromicAt_augChowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : IsPalindromicAt (augChowPoly P) (totalRank P) :=
  ⟨natDegree_augChowPoly_le, reflect_augChowPoly P⟩

/-- Self-reciprocity of `chowPoly P` for every finite graded bounded poset `P`. -/
theorem isSelfReciprocal_chowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (chowPoly P).IsSelfReciprocal := by
  have hd : (chowPoly P).natDegree = totalRank P - 1 :=
    le_antisymm natDegree_chowPoly_le
      (Polynomial.le_natDegree_of_ne_zero (by simp [coeff_top_chowPoly_eq_one]))
  change (chowPoly P).reverse = chowPoly P
  rw [Polynomial.reverse, hd, reflect_chowPoly P]

/-- Self-reciprocity of `augChowPoly P` for every finite graded bounded poset `P`. -/
theorem isSelfReciprocal_augChowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] : (augChowPoly P).IsSelfReciprocal := by
  have hd : (augChowPoly P).natDegree = totalRank P :=
    le_antisymm natDegree_augChowPoly_le
      (Polynomial.le_natDegree_of_ne_zero (by simp [coeff_top_augChowPoly_eq_one]))
  change (augChowPoly P).reverse = augChowPoly P
  rw [Polynomial.reverse, hd, reflect_augChowPoly P]

/-- `chowPoly P` is $\gamma$-positive at degree `totalRank P - 1` whenever `P` admits an
$R$-labeling. -/
theorem isGammaPositiveAt_chowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    (chowPoly P).IsGammaPositiveAt (totalRank P - 1) := by
  classical
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [chowPoly_eq_sum_gamma hlam]
  refine isGammaPositiveAt_sum_gammaBasis _ (totalRank P - 1) (fun F : MaxChain P ↦ F.des lam)
    fun F hF ↦ ?_
  obtain ⟨_, hiso, h1⟩ := Finset.mem_filter.mp hF
  exact des_mul_two_le_sub_one_of_isIsolatedDes hiso h1

/-- `augChowPoly P` is $\gamma$-positive at degree `totalRank P` whenever `P` admits an
$R$-labeling. -/
theorem isGammaPositiveAt_augChowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    (augChowPoly P).IsGammaPositiveAt (totalRank P) := by
  classical
  let _ : Fintype (MaxChain P) := Fintype.ofFinite _
  rw [augChowPoly_eq_sum_gamma hlam]
  exact isGammaPositiveAt_sum_gammaBasis _ (totalRank P) (fun F : MaxChain P ↦ F.des lam)
    fun F hF ↦ des_mul_two_le_of_isIsolatedDes (Finset.mem_filter.mp hF).2

/-- Nonnegativity of all coefficients of `chowPoly P` when `P` admits an $R$-labeling. -/
theorem coeff_chowPoly_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) (i : ℕ) :
    0 ≤ (chowPoly P).coeff i :=
  (isGammaPositiveAt_chowPoly hlam).coeff_nonneg i

/-- Nonnegativity of all coefficients of `augChowPoly P` when `P` admits an $R$-labeling. -/
theorem coeff_augChowPoly_nonneg {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) (i : ℕ) :
    0 ≤ (augChowPoly P).coeff i :=
  (isGammaPositiveAt_augChowPoly hlam).coeff_nonneg i

/-- Unimodality of the coefficient sequence of `chowPoly P` when `P` admits an $R$-labeling. -/
theorem isUnimodalFin_chowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    IsUnimodalFin (fun i : Fin (totalRank P - 1 + 1) ↦ (chowPoly P).coeff i.1) :=
  (isGammaPositiveAt_chowPoly hlam).isUnimodalFin_coeff

/-- Unimodality of the coefficient sequence of `augChowPoly P` when `P` admits an
$R$-labeling. -/
theorem isUnimodalFin_augChowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    IsUnimodalFin (fun i : Fin (totalRank P + 1) ↦ (augChowPoly P).coeff i.1) :=
  (isGammaPositiveAt_augChowPoly hlam).isUnimodalFin_coeff

/-- `chowPoly P` satisfies the Lefschetz property at degree `totalRank P - 1` when `P` admits an
$R$-labeling. -/
theorem isLefschetzAt_chowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    IsLefschetzAt (chowPoly P) (totalRank P - 1) :=
  ⟨isPalindromicAt_chowPoly, isUnimodalFin_chowPoly hlam⟩

/-- `augChowPoly P` satisfies the Lefschetz property at degree `totalRank P` when `P` admits an
$R$-labeling. -/
theorem isLefschetzAt_augChowPoly {P : Type*} [PartialOrder P] [BoundedOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) :
    IsLefschetzAt (augChowPoly P) (totalRank P) :=
  ⟨isPalindromicAt_augChowPoly, isUnimodalFin_augChowPoly hlam⟩

/-- For any finite matroid `M`, `chowPoly M.Flat` is $\gamma$-positive at degree `M.rank - 1`. -/
theorem isGammaPositiveAt_chowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    (chowPoly M.Flat).IsGammaPositiveAt (M.rank - 1) := by
  simpa [totalRank_matroidFlat] using
    isGammaPositiveAt_chowPoly (stanleyMatroidLabeling_isRLabeling M)

/-- For any finite matroid `M`, `augChowPoly M.Flat` is $\gamma$-positive at degree `M.rank`. -/
theorem isGammaPositiveAt_augChowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    (augChowPoly M.Flat).IsGammaPositiveAt M.rank := by
  simpa [totalRank_matroidFlat] using
    isGammaPositiveAt_augChowPoly (stanleyMatroidLabeling_isRLabeling M)

/-- Nonnegativity of all coefficients of `chowPoly M.Flat` for any finite matroid `M`. -/
theorem coeff_chowPoly_matroidFlat_nonneg {α : Type*} (M : Matroid α) [M.Finite] (i : ℕ) :
    0 ≤ (chowPoly M.Flat).coeff i :=
  (isGammaPositiveAt_chowPoly_matroidFlat M).coeff_nonneg i

/-- Nonnegativity of all coefficients of `augChowPoly M.Flat` for any finite matroid `M`. -/
theorem coeff_augChowPoly_matroidFlat_nonneg {α : Type*} (M : Matroid α) [M.Finite] (i : ℕ) :
    0 ≤ (augChowPoly M.Flat).coeff i :=
  (isGammaPositiveAt_augChowPoly_matroidFlat M).coeff_nonneg i

/-- Palindromicity of `chowPoly M.Flat` at degree `M.rank - 1` for any finite matroid `M`. -/
theorem isPalindromicAt_chowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsPalindromicAt (chowPoly M.Flat) (M.rank - 1) := by
  simpa [totalRank_matroidFlat] using isPalindromicAt_chowPoly (P := M.Flat)

/-- Palindromicity of `augChowPoly M.Flat` at degree `M.rank` for any finite matroid `M`. -/
theorem isPalindromicAt_augChowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsPalindromicAt (augChowPoly M.Flat) M.rank := by
  simpa [totalRank_matroidFlat] using isPalindromicAt_augChowPoly (P := M.Flat)

/-- Self-reciprocity of `chowPoly M.Flat` for any finite matroid `M`. -/
theorem isSelfReciprocal_chowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    (chowPoly M.Flat).IsSelfReciprocal :=
  isSelfReciprocal_chowPoly (P := M.Flat)

/-- Self-reciprocity of `augChowPoly M.Flat` for any finite matroid `M`. -/
theorem isSelfReciprocal_augChowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    (augChowPoly M.Flat).IsSelfReciprocal :=
  isSelfReciprocal_augChowPoly (P := M.Flat)

/-- Unimodality of `chowPoly M.Flat` for any finite matroid `M`. -/
theorem isUnimodalFin_chowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.rank - 1 + 1) ↦ (chowPoly M.Flat).coeff i.1) :=
  (isGammaPositiveAt_chowPoly_matroidFlat M).isUnimodalFin_coeff

/-- Unimodality of `augChowPoly M.Flat` for any finite matroid `M`. -/
theorem isUnimodalFin_augChowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ (augChowPoly M.Flat).coeff i.1) :=
  (isGammaPositiveAt_augChowPoly_matroidFlat M).isUnimodalFin_coeff

/-- `chowPoly M.Flat` satisfies the Lefschetz property at degree `M.rank - 1` for any finite
matroid `M`. -/
theorem isLefschetzAt_chowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsLefschetzAt (chowPoly M.Flat) (M.rank - 1) :=
  ⟨isPalindromicAt_chowPoly_matroidFlat M, isUnimodalFin_chowPoly_matroidFlat M⟩

/-- `augChowPoly M.Flat` satisfies the Lefschetz property at degree `M.rank` for any finite
matroid `M`. -/
theorem isLefschetzAt_augChowPoly_matroidFlat {α : Type*} (M : Matroid α) [M.Finite] :
    IsLefschetzAt (augChowPoly M.Flat) M.rank :=
  ⟨isPalindromicAt_augChowPoly_matroidFlat M, isUnimodalFin_augChowPoly_matroidFlat M⟩

end GammaPositivityAndConsequences

end Papers.arxiv_2406_18932
