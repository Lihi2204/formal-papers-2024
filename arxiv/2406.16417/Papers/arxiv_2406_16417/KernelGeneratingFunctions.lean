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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_2406_16417.CatastrophePaths
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Kernel Method for Meanders, Excursions, and Catastrophes

Formalization of Theorems 5 (`thm:gf_meanders_excursions`, Eqs. `eq:gf_meanders` and
`eq:gf_excursions`) and 16 (`thm:gf_catastrophes`) of Florian Schager and Michael Wallner,
*A Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
Catastrophes* (`arXiv:2406.16417v2`, Sections 1.2 and 2): the formal bivariate kernel equation
in `R[u]⟦z⟧`, Puiseux root splitting into `c` small and `d` large roots over
`TauCeti.puiseuxField K`, small-root vanishing of the meander numerator via Hasse derivatives,
explicit rational/product formulas and algebraicity for `M(z, u)`, `E(z)`, `M(z, 1)`, `D(z)`,
`C(z, u)`, and `E_cat(z)`, and specialization to `K = ℂ`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

private theorem coeff_finset_sum' {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem withTop_add_pos {a b : WithTop ℚ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  cases a with
  | top => simp
  | coe qa =>
    cases b with
    | top => simp
    | coe qb =>
      exact WithTop.coe_lt_coe.mpr (by
        have := WithTop.coe_lt_coe.mp ha; have := WithTop.coe_le_coe.mp hb; linarith)

private theorem addVal_sum_ge {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → TauCeti.puiseuxField K) {q : WithTop ℚ}
    (h : ∀ i ∈ s, q ≤ TauCeti.puiseuxField.addVal K (f i)) :
    q ≤ TauCeti.puiseuxField.addVal K (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [AddValuation.map_zero]
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact (le_min (h a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))).trans (AddValuation.map_add _ _ _)

private theorem addVal_sum_pos {K ι : Type*} [Field K] (s : Finset ι)
    (f : ι → TauCeti.puiseuxField K)
    (h : ∀ i ∈ s, (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K (f i)) :
    (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [AddValuation.map_zero]
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact (lt_min (h a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))).trans_le (AddValuation.map_add _ _ _)

private theorem algebraMap_poly_self_eq {A : Type*} [CommRing A] (p : Polynomial A) :
    algebraMap (Polynomial A) (PowerSeries A) p = p := rfl

/-! ### 1. Simple step sets, shifted characteristic polynomial, and formal kernel equation -/

/-- Minimum negative step depth `c = -min S` of a step set `S` (`0` if `S` is empty). -/
def minStepDepth (S : Finset ℤ) : ℕ :=
  if h : S.Nonempty then (-S.min' h).toNat else 0
theorem minStepDepth_def (S : Finset ℤ) :
    minStepDepth S = if h : S.Nonempty then (-S.min' h).toNat else 0 := by rfl

/-- Maximum positive step height `d = max S` of a step set `S` (`0` if `S` is empty). -/
def maxStepHeight (S : Finset ℤ) : ℕ :=
  if h : S.Nonempty then (S.max' h).toNat else 0
theorem maxStepHeight_def (S : Finset ℤ) :
    maxStepHeight S = if h : S.Nonempty then (S.max' h).toNat else 0 := by rfl

theorem one_le_minStepDepth {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) : 1 ≤ minStepDepth S := by
  obtain ⟨s, hs, _⟩ := hmin; have hS : S.Nonempty := ⟨s, hs⟩
  rw [minStepDepth_def, dite_eq_left hS]; have := S.min'_le s hs; omega

theorem neg_minStepDepth_mem {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) :
    -(minStepDepth S : ℤ) ∈ S := by
  obtain ⟨s, hs, _⟩ := hmin; have hS : S.Nonempty := ⟨s, hs⟩; have := S.min'_le s hs
  rw [minStepDepth_def, dite_eq_left hS]
  have hmem := S.min'_mem hS; rwa [show -(((-S.min' hS).toNat : ℤ)) = S.min' hS by omega]

theorem neg_minStepDepth_le {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) {s : ℤ} (hs : s ∈ S) :
    -(minStepDepth S : ℤ) ≤ s := by
  obtain ⟨t, ht, _⟩ := hmin; have hS : S.Nonempty := ⟨t, ht⟩
  have := S.min'_le t ht; have := S.min'_le s hs; rw [minStepDepth_def, dite_eq_left hS]; omega

theorem one_le_maxStepHeight {S : Finset ℤ} (hmax : ∃ s ∈ S, 0 < s) :
    1 ≤ maxStepHeight S := by
  obtain ⟨s, hs, _⟩ := hmax; have hS : S.Nonempty := ⟨s, hs⟩
  rw [maxStepHeight_def, dite_eq_left hS]; have := S.le_max' s hs; omega

theorem maxStepHeight_mem {S : Finset ℤ} (hmax : ∃ s ∈ S, 0 < s) :
    (maxStepHeight S : ℤ) ∈ S := by
  obtain ⟨s, hs, _⟩ := hmax; have hS : S.Nonempty := ⟨s, hs⟩; have := S.le_max' s hs
  rw [maxStepHeight_def, dite_eq_left hS]
  have hmem := S.max'_mem hS; rwa [show ((S.max' hS).toNat : ℤ) = S.max' hS by omega]

theorem le_maxStepHeight {S : Finset ℤ} (hmax : ∃ s ∈ S, 0 < s) {s : ℤ} (hs : s ∈ S) :
    s ≤ (maxStepHeight S : ℤ) := by
  obtain ⟨t, ht, _⟩ := hmax; have hS : S.Nonempty := ⟨t, ht⟩
  have := S.le_max' t ht; have := S.le_max' s hs; rw [maxStepHeight_def, dite_eq_left hS]; omega

/-- Shifted characteristic polynomial `u^c P(u) = ∑_{s ∈ S} u^{s + c}` in `R[u]`. -/
noncomputable def shiftedCharPoly (R : Type*) [CommSemiring R] (S : Finset ℤ) (c : ℕ) :
    Polynomial R :=
  ∑ s ∈ S, Polynomial.X ^ (s + (c : ℤ)).toNat
theorem shiftedCharPoly_def (R : Type*) [CommSemiring R] (S : Finset ℤ) (c : ℕ) :
    shiftedCharPoly R S c = ∑ s ∈ S, Polynomial.X ^ (s + (c : ℤ)).toNat := by rfl

@[simp] theorem coeff_shiftedCharPoly {R : Type*} [CommSemiring R] {S : Finset ℤ} {c : ℕ}
    (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) (m : ℕ) :
    (shiftedCharPoly R S c).coeff m = if (m : ℤ) - c ∈ S then 1 else 0 := by
  classical
  rw [shiftedCharPoly_def, coeff_finset_sum']; simp only [Polynomial.coeff_X_pow]
  have hsub : (∑ s ∈ S, if m = (s + (c : ℤ)).toNat then (1 : R) else 0) =
      ∑ s ∈ S, if s = (m : ℤ) - c then (1 : R) else 0 :=
    Finset.sum_congr rfl fun s hs ↦ by
      have := hc s hs; simp only [show m = (s + (c : ℤ)).toNat ↔ s = (m : ℤ) - c by omega]
  rw [hsub, Finset.sum_ite_eq']

theorem natDegree_shiftedCharPoly {R : Type*} [CommSemiring R] [Nontrivial R] {S : Finset ℤ}
    (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    (shiftedCharPoly R S (minStepDepth S)).natDegree = minStepDepth S + maxStepHeight S := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_shiftedCharPoly (fun _ ↦ neg_minStepDepth_le hmin)]
    exact ite_eq_right fun h ↦ by have := le_maxStepHeight hmax h; omega
  · rw [coeff_shiftedCharPoly (fun _ ↦ neg_minStepDepth_le hmin),
      ite_eq_left (by simpa using maxStepHeight_mem hmax)]
    exact one_ne_zero

theorem leadingCoeff_shiftedCharPoly {R : Type*} [CommSemiring R] [Nontrivial R] {S : Finset ℤ}
    (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    (shiftedCharPoly R S (minStepDepth S)).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_shiftedCharPoly hmin hmax,
    coeff_shiftedCharPoly (fun _ ↦ neg_minStepDepth_le hmin),
    ite_eq_left (by simpa using maxStepHeight_mem hmax)]

/-- Formal kernel factor `u^c - z (u^c P(u))` in `R[u]⟦z⟧`. -/
noncomputable def kernelPowerSeries (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    PowerSeries (Polynomial R) :=
  PowerSeries.C (Polynomial.X ^ c) - PowerSeries.X * PowerSeries.C (shiftedCharPoly R S c)
theorem kernelPowerSeries_def (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    kernelPowerSeries R S c =
      PowerSeries.C (Polynomial.X ^ c) - PowerSeries.X * PowerSeries.C (shiftedCharPoly R S c) := by
  rfl

/-- Cleared numerator series `(u^c - z u^c P(u)) * M(z, u)` in `R[u]⟦z⟧`. -/
noncomputable def meanderNumeratorSeries (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    PowerSeries (Polynomial R) :=
  kernelPowerSeries R S c * meanderBivarSeries R S
theorem meanderNumeratorSeries_def (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    meanderNumeratorSeries R S c = kernelPowerSeries R S c * meanderBivarSeries R S := by rfl

theorem kernelPowerSeries_mul_meanderBivarSeries (R : Type*) [CommRing R] (S : Finset ℤ)
    (c : ℕ) :
    kernelPowerSeries R S c * meanderBivarSeries R S = meanderNumeratorSeries R S c := by rfl

@[simp] theorem coeff_zero_meanderNumeratorSeries (R : Type*) [CommRing R] (S : Finset ℤ)
    (c : ℕ) : PowerSeries.coeff 0 (meanderNumeratorSeries R S c) = Polynomial.X ^ c := by
  rw [meanderNumeratorSeries_def, kernelPowerSeries_def, PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul, map_sub, PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X, zero_mul,
    sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_meanderBivarSeries]
  have hm0 : meanderPoly R S 0 = 1 := by ext k; simp [card_meanderAt_zero, Polynomial.coeff_one]
  rw [hm0, mul_one]

theorem coeff_succ_meanderNumeratorSeries (R : Type*) [CommRing R] (S : Finset ℤ) (c n : ℕ) :
    PowerSeries.coeff (n + 1) (meanderNumeratorSeries R S c) =
      Polynomial.X ^ c * meanderPoly R S (n + 1) - shiftedCharPoly R S c * meanderPoly R S n := by
  rw [meanderNumeratorSeries_def, kernelPowerSeries_def, sub_mul, map_sub, PowerSeries.coeff_C_mul,
    mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, coeff_meanderBivarSeries,
    coeff_meanderBivarSeries]

theorem coeff_coeff_succ_meanderNumeratorSeries_eq_zero {R : Type*} [CommRing R] {S : Finset ℤ}
    {c : ℕ} (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) (n : ℕ) {m : ℕ} (hm : c ≤ m) :
    (PowerSeries.coeff (n + 1) (meanderNumeratorSeries R S c)).coeff m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [coeff_succ_meanderNumeratorSeries, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul,
    coeff_meanderPoly, card_meanderAt_succ, Nat.cast_sum, shiftedCharPoly_def, Finset.sum_mul,
    coeff_finset_sum', Finset.sum_filter]
  have hsum : (∑ s ∈ S, (Polynomial.X ^ (s + (c : ℤ)).toNat * meanderPoly R S n).coeff (k + c)) =
      ∑ s ∈ S, if s ≤ (k : ℤ) then (Fintype.card (MeanderAt S n ((k : ℤ) - s).toNat) : R)
      else 0 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsc := hc s hs; have hle : (s + (c : ℤ)).toNat ≤ k + c ↔ s ≤ (k : ℤ) := by omega
    rw [Polynomial.coeff_X_pow_mul']
    by_cases h1 : (s + (c : ℤ)).toNat ≤ k + c
    · rw [ite_eq_left h1, ite_eq_left (hle.mp h1), coeff_meanderPoly]
      exact congrArg (fun t ↦ (Fintype.card (MeanderAt S n t) : R)) (by omega)
    · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 (hle.mpr h2)]
  rw [hsum, sub_self]

theorem coeff_zero_coeff_succ_meanderNumeratorSeries {R : Type*} [CommRing R] {S : Finset ℤ}
    {c : ℕ} (hc1 : 1 ≤ c) (hcm : -(c : ℤ) ∈ S) (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) (n : ℕ) :
    (PowerSeries.coeff (n + 1) (meanderNumeratorSeries R S c)).coeff 0 =
      -(Fintype.card (Excursion S n) : R) := by
  rw [coeff_succ_meanderNumeratorSeries, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
    Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_mul,
    zero_sub, coeff_shiftedCharPoly hc 0, ite_eq_left (by simpa using hcm), one_mul,
    coeff_meanderPoly, Fintype.card_congr (excursionEquivMeanderAtZero S n)]

/-- Polynomial in `(R⟦z⟧)[u]` representing the cleared meander numerator `N(z, u)`. -/
noncomputable def meanderNumeratorPoly (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    Polynomial (PowerSeries R) :=
  Polynomial.X ^ c + ∑ i ∈ Finset.range c,
    Polynomial.monomial i (PowerSeries.mk fun n ↦
      (PowerSeries.coeff n (meanderNumeratorSeries R S c)).coeff i)
theorem meanderNumeratorPoly_def (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    meanderNumeratorPoly R S c = Polynomial.X ^ c + ∑ i ∈ Finset.range c,
      Polynomial.monomial i (PowerSeries.mk fun n ↦
        (PowerSeries.coeff n (meanderNumeratorSeries R S c)).coeff i) := by rfl

theorem monic_meanderNumeratorPoly (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    (meanderNumeratorPoly R S c).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [meanderNumeratorPoly_def]
    refine (Polynomial.monic_X_pow (R := PowerSeries R) c).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe c)).mpr
      fun i hi ↦ (Polynomial.degree_monomial_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))

theorem natDegree_meanderNumeratorPoly (R : Type*) [CommRing R] [Nontrivial R] (S : Finset ℤ)
    (c : ℕ) : (meanderNumeratorPoly R S c).natDegree = c := by
  have hcof : ∀ m, c ≤ m → (meanderNumeratorPoly R S c).coeff m = if m = c then 1 else 0 := by
    intro m _; rw [meanderNumeratorPoly_def, Polynomial.coeff_add,
      Polynomial.coeff_X_pow (R := PowerSeries R), coeff_finset_sum',
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right (by rw [Finset.mem_range] at hi; omega)]),
      add_zero]
  exact le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [hcof m (by omega), ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcof c le_rfl, ite_eq_left rfl]; exact one_ne_zero))

@[simp] theorem coeff_zero_meanderNumeratorPoly {R : Type*} [CommRing R] {S : Finset ℤ}
    {c : ℕ} (hc1 : 1 ≤ c) (hcm : -(c : ℤ) ∈ S) (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) :
    (meanderNumeratorPoly R S c).coeff 0 = -PowerSeries.X * excursionSeries R S := by
  rw [meanderNumeratorPoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right (by omega), zero_add, coeff_finset_sum']
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range.mpr hc1, ↓reduceIte]
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_mk, coeff_zero_meanderNumeratorSeries, Polynomial.coeff_X_pow,
      ite_eq_right (by omega), neg_mul, map_neg, PowerSeries.coeff_zero_X_mul, neg_zero]
  | succ m =>
    rw [PowerSeries.coeff_mk, coeff_zero_coeff_succ_meanderNumeratorSeries hc1 hcm hc m, neg_mul,
      map_neg, PowerSeries.coeff_succ_X_mul, coeff_excursionSeries]

/-- Canonical embedding `(R⟦z⟧)[u] →+* (R[u])⟦z⟧`. -/
noncomputable def seriesOfPolyPowerSeries (R : Type*) [CommRing R] :
    Polynomial (PowerSeries R) →+* PowerSeries (Polynomial R) :=
  Polynomial.eval₂RingHom (PowerSeries.map Polynomial.C) (PowerSeries.C Polynomial.X)
theorem seriesOfPolyPowerSeries_def (R : Type*) [CommRing R] (P : Polynomial (PowerSeries R)) :
    seriesOfPolyPowerSeries R P =
      P.eval₂ (PowerSeries.map Polynomial.C) (PowerSeries.C Polynomial.X) := by rfl

@[simp] theorem coeff_coeff_seriesOfPolyPowerSeries (R : Type*) [CommRing R]
    (P : Polynomial (PowerSeries R)) (n i : ℕ) :
    (PowerSeries.coeff n (seriesOfPolyPowerSeries R P)).coeff i = (P.coeff i).coeff n := by
  classical
  rw [seriesOfPolyPowerSeries_def, Polynomial.eval₂_eq_sum_range, map_sum, coeff_finset_sum']
  have hterm : ∀ j, (PowerSeries.coeff n (PowerSeries.map (Polynomial.C (R := R)) (P.coeff j) *
      PowerSeries.C Polynomial.X ^ j)).coeff i =
      if j = i then (P.coeff j).coeff n else 0 := fun j ↦ by
    rw [← map_pow PowerSeries.C, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    by_cases hij : j = i
    · subst hij; simp
    · rw [ite_eq_right hij, Polynomial.coeff_mul_X_pow']
      split_ifs with hji
      · simp [Polynomial.coeff_C, show i - j ≠ 0 by omega]
      · rfl
  simp_rw [hterm]; rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ Finset.range (P.natDegree + 1)
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [Finset.mem_range] at hi; omega), map_zero]

theorem seriesOfPolyPowerSeries_injective (R : Type*) [CommRing R] :
    Function.Injective (seriesOfPolyPowerSeries R) := fun _ _ hPQ ↦ by
  ext i n; simpa using congrArg (fun S ↦ (PowerSeries.coeff n S).coeff i) hPQ

theorem seriesOfPolyPowerSeries_meanderNumeratorPoly {R : Type*} [CommRing R] {S : Finset ℤ}
    {c : ℕ} (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) :
    seriesOfPolyPowerSeries R (meanderNumeratorPoly R S c) = meanderNumeratorSeries R S c := by
  ext n i
  rw [coeff_coeff_seriesOfPolyPowerSeries, meanderNumeratorPoly_def, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, coeff_finset_sum']
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  cases n with
  | zero => rw [coeff_zero_meanderNumeratorSeries, Polynomial.coeff_X_pow]; split_ifs <;> simp_all
  | succ m =>
    by_cases hic : i < c
    · rw [ite_eq_right (by omega), zero_add, ite_eq_left hic, PowerSeries.coeff_mk]
    · rw [ite_eq_right hic, coeff_coeff_succ_meanderNumeratorSeries_eq_zero hc m
        (Nat.le_of_not_lt hic), add_zero]
      by_cases hci : i = c <;> simp [hci]

/-! ### 2. Puiseux embedding, kernel polynomial, and small/large root counts -/

/-- Embedding `K⟦z⟧ →+* TauCeti.puiseuxField K` sending `z` to `t^1`. -/
noncomputable def puiseuxOfPowerSeries (K : Type*) [Field K] :
    PowerSeries K →+* TauCeti.puiseuxField K :=
  (TauCeti.puiseuxField.levelEmbedding K 1).toRingHom.comp (HahnSeries.ofPowerSeries ℤ K)
theorem puiseuxOfPowerSeries_def (K : Type*) [Field K] (f : PowerSeries K) :
    puiseuxOfPowerSeries K f =
      TauCeti.puiseuxField.levelEmbedding K 1 (HahnSeries.ofPowerSeries ℤ K f) := by rfl

theorem puiseuxOfPowerSeries_injective (K : Type*) [Field K] :
    Function.Injective (puiseuxOfPowerSeries K) :=
  (TauCeti.puiseuxField.levelEmbedding K 1).toRingHom.injective.comp
    HahnSeries.ofPowerSeries_injective

@[simp] theorem puiseuxOfPowerSeries_X (K : Type*) [Field K] :
    puiseuxOfPowerSeries K PowerSeries.X = TauCeti.puiseuxField.single K 1 1 := by
  rw [puiseuxOfPowerSeries_def, HahnSeries.ofPowerSeries_X]
  exact TauCeti.puiseuxField.levelEmbedding_single_self 1

@[simp] theorem puiseuxOfPowerSeries_C (K : Type*) [Field K] (a : K) :
    puiseuxOfPowerSeries K (PowerSeries.C a) = algebraMap K (TauCeti.puiseuxField K) a := by
  rw [puiseuxOfPowerSeries_def, ← PowerSeries.algebraMap_eq, ← HahnSeries.algebraMap_apply']
  exact AlgHom.commutes (TauCeti.puiseuxField.levelEmbedding K 1) a

/-- Kernel polynomial `u^c - z (u^c P(u))` in `(K⟦z⟧)[u]`. -/
noncomputable def kernelSeriesPoly (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    Polynomial (PowerSeries R) :=
  Polynomial.X ^ c - Polynomial.C PowerSeries.X * (shiftedCharPoly R S c).map PowerSeries.C
theorem kernelSeriesPoly_def (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    kernelSeriesPoly R S c =
      Polynomial.X ^ c - Polynomial.C PowerSeries.X * (shiftedCharPoly R S c).map PowerSeries.C :=
  by rfl

theorem seriesOfPolyPowerSeries_kernelSeriesPoly (R : Type*) [CommRing R] (S : Finset ℤ) (c : ℕ) :
    seriesOfPolyPowerSeries R (kernelSeriesPoly R S c) = kernelPowerSeries R S c := by
  rw [kernelSeriesPoly_def, kernelPowerSeries_def, map_sub, map_pow, map_mul]
  have hX : seriesOfPolyPowerSeries R Polynomial.X = PowerSeries.C Polynomial.X := by
    simp [seriesOfPolyPowerSeries_def]
  have hC : seriesOfPolyPowerSeries R (Polynomial.C PowerSeries.X) = PowerSeries.X := by
    simp [seriesOfPolyPowerSeries_def]
  have hP : seriesOfPolyPowerSeries R ((shiftedCharPoly R S c).map PowerSeries.C) =
      PowerSeries.C (shiftedCharPoly R S c) := by
    rw [shiftedCharPoly_def, Polynomial.map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Polynomial.map_pow, Polynomial.map_X, map_pow, hX, ← map_pow PowerSeries.C]
  rw [hX, hC, hP, ← map_pow PowerSeries.C]

/-- Cleared kernel polynomial `u^c - z (u^c P(u))` over `TauCeti.puiseuxField K`. -/
noncomputable def kernelPoly (K : Type*) [Field K] (S : Finset ℤ) (c : ℕ) :
    Polynomial (TauCeti.puiseuxField K) :=
  (kernelSeriesPoly K S c).map (puiseuxOfPowerSeries K)

theorem kernelPoly_def (K : Type*) [Field K] (S : Finset ℤ) (c : ℕ) :
    kernelPoly K S c = Polynomial.X ^ c - Polynomial.C (TauCeti.puiseuxField.single K 1 1) *
        (shiftedCharPoly K S c).map (algebraMap K (TauCeti.puiseuxField K)) := by
  rw [kernelPoly, kernelSeriesPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, puiseuxOfPowerSeries_X, Polynomial.map_map,
    show (puiseuxOfPowerSeries K).comp PowerSeries.C = algebraMap K (TauCeti.puiseuxField K) from
      RingHom.ext (puiseuxOfPowerSeries_C K)]

@[simp] theorem coeff_kernelPoly {K : Type*} [Field K] {S : Finset ℤ} {c : ℕ}
    (hc : ∀ s ∈ S, -(c : ℤ) ≤ s) (k : ℕ) :
    (kernelPoly K S c).coeff k = (if k = c then 1 else 0) -
      TauCeti.puiseuxField.single K 1 1 * if (k : ℤ) - c ∈ S then 1 else 0 := by
  rw [kernelPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, coeff_shiftedCharPoly hc k]; split_ifs <;> simp

theorem natDegree_kernelPoly {K : Type*} [Field K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0)
    (hmax : ∃ s ∈ S, 0 < s) :
    (kernelPoly K S (minStepDepth S)).natDegree = minStepDepth S + maxStepHeight S := by
  set c := minStepDepth S; set d := maxStepHeight S; have hd := one_le_maxStepHeight hmax
  have hc : ∀ s ∈ S, -(c : ℤ) ≤ s := fun _ ↦ neg_minStepDepth_le hmin
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  · rw [coeff_kernelPoly hc k]
    have hnot : ¬ (k : ℤ) - c ∈ S := fun h ↦ by have := le_maxStepHeight hmax h; omega
    rw [ite_eq_right (by omega), ite_eq_right hnot, mul_zero, sub_zero]
  · rw [coeff_kernelPoly hc (c + d), ite_eq_right (by omega),
      ite_eq_left (by push_cast; simpa [c, d] using maxStepHeight_mem hmax),
      mul_one, zero_sub, neg_ne_zero]
    simp [TauCeti.puiseuxField.single_eq_zero_iff]

theorem leadingCoeff_kernelPoly {K : Type*} [Field K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0)
    (hmax : ∃ s ∈ S, 0 < s) :
    (kernelPoly K S (minStepDepth S)).leadingCoeff = -TauCeti.puiseuxField.single K 1 1 := by
  set c := minStepDepth S; set d := maxStepHeight S; have hd := one_le_maxStepHeight hmax
  rw [Polynomial.leadingCoeff, natDegree_kernelPoly hmin hmax,
    coeff_kernelPoly (fun _ ↦ neg_minStepDepth_le hmin) (c + d), ite_eq_right (by omega),
    ite_eq_left (by push_cast; simpa [c, d] using maxStepHeight_mem hmax), mul_one, zero_sub]

theorem kernelPoly_ne_zero {K : Type*} [Field K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0)
    (hmax : ∃ s ∈ S, 0 < s) : kernelPoly K S (minStepDepth S) ≠ 0 := fun h ↦ by
  have hlc := leadingCoeff_kernelPoly (K := K) hmin hmax
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  exact (neg_ne_zero.mpr (by simp [TauCeti.puiseuxField.single_eq_zero_iff])) hlc.symm

theorem eval_zero_kernelPoly {K : Type*} [Field K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) :
    (kernelPoly K S (minStepDepth S)).eval 0 = -TauCeti.puiseuxField.single K 1 1 := by
  have hc1 := one_le_minStepDepth hmin
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_kernelPoly (fun _ ↦ neg_minStepDepth_le hmin) 0,
    ite_eq_right (by omega), ite_eq_left (by simpa using neg_minStepDepth_mem hmin), mul_one,
    zero_sub]

/-- Small roots of the kernel polynomial (positive Puiseux valuation, `u_j(z) → 0`). -/
noncomputable def smallKernelRoots (K : Type*) [Field K] (S : Finset ℤ) (c : ℕ) :
    Multiset (TauCeti.puiseuxField K) := by
  classical
  exact (kernelPoly K S c).roots.filter fun α ↦
    (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K α

/-- Large roots of the kernel polynomial (negative Puiseux valuation, `v_ℓ(z) → ∞`). -/
noncomputable def largeKernelRoots (K : Type*) [Field K] (S : Finset ℤ) (c : ℕ) :
    Multiset (TauCeti.puiseuxField K) := by
  classical
  exact (kernelPoly K S c).roots.filter fun α ↦
    TauCeti.puiseuxField.addVal K α < (0 : WithTop ℚ)

@[simp] theorem mem_smallKernelRoots {K : Type*} [Field K] {S : Finset ℤ} {c : ℕ}
    {α : TauCeti.puiseuxField K} : α ∈ smallKernelRoots K S c ↔
      α ∈ (kernelPoly K S c).roots ∧ (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K α := by
  classical simp [smallKernelRoots]

@[simp] theorem mem_largeKernelRoots {K : Type*} [Field K] {S : Finset ℤ} {c : ℕ}
    {α : TauCeti.puiseuxField K} : α ∈ largeKernelRoots K S c ↔
      α ∈ (kernelPoly K S c).roots ∧ TauCeti.puiseuxField.addVal K α < (0 : WithTop ℚ) := by
  classical simp [largeKernelRoots]

theorem smallKernelRoots_le {K : Type*} [Field K] (S : Finset ℤ) (c : ℕ) :
    smallKernelRoots K S c ≤ (kernelPoly K S c).roots := by
  classical exact Multiset.filter_le _ _

theorem roots_kernelPoly_ne_zero {K : Type*} [Field K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0)
    {α : TauCeti.puiseuxField K} (hα : α ∈ (kernelPoly K S (minStepDepth S)).roots) : α ≠ 0 := by
  rintro rfl; have hroot := (Polynomial.mem_roots'.mp hα).2
  rw [Polynomial.IsRoot.def, eval_zero_kernelPoly hmin, neg_eq_zero,
    TauCeti.puiseuxField.single_eq_zero_iff] at hroot
  exact one_ne_zero hroot

private theorem addVal_root_kernelPoly_ne_zero {K : Type*} [Field K] {S : Finset ℤ}
    {α : TauCeti.puiseuxField K} (hα : α ∈ (kernelPoly K S (minStepDepth S)).roots) :
    TauCeti.puiseuxField.addVal K α ≠ 0 := by
  intro hv; set c := minStepDepth S
  have hroot := (Polynomial.mem_roots'.mp hα).2
  rw [Polynomial.IsRoot.def, kernelPoly_def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at hroot
  have hsum : (0 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K
      ((shiftedCharPoly K S c).map (algebraMap K (TauCeti.puiseuxField K)) |>.eval α) := by
    rw [shiftedCharPoly_def, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    exact addVal_sum_ge S _ fun s _ ↦ by simp [AddValuation.map_pow, hv]
  have hrhs : (1 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K (α ^ c) := by
    rw [hroot, AddValuation.map_mul, TauCeti.puiseuxField.addVal_single 1 one_ne_zero]
    simpa using add_le_add_right hsum (1 : WithTop ℚ)
  rw [AddValuation.map_pow, hv, nsmul_zero] at hrhs; exact absurd hrhs (by decide)

theorem kernelPoly_roots_eq_small_add_large (K : Type*) [Field K] {S : Finset ℤ} :
    (kernelPoly K S (minStepDepth S)).roots =
      smallKernelRoots K S (minStepDepth S) + largeKernelRoots K S (minStepDepth S) := by
  classical
  ext α; rw [Multiset.count_add, smallKernelRoots, largeKernelRoots, Multiset.count_filter,
    Multiset.count_filter]
  by_cases hmem : α ∈ (kernelPoly K S (minStepDepth S)).roots
  · have hne := addVal_root_kernelPoly_ne_zero hmem
    rcases lt_trichotomy (TauCeti.puiseuxField.addVal K α) 0 with h | h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, zero_add]
    · exact absurd h hne
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero]
  · simp [Multiset.count_eq_zero.mpr hmem]

private theorem addVal_prod_X_sub_C {K : Type*} [Field K] (s : Multiset (TauCeti.puiseuxField K))
    (hs : ∀ α ∈ s, (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K α) (k : ℕ) :
    (k = s.card → TauCeti.puiseuxField.addVal K
      ((s.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod.coeff k) = 0) ∧
    (k ≠ s.card → (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K
      ((s.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod.coeff k)) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Polynomial.coeff_one]
    exact ⟨fun hk ↦ by rw [ite_eq_left hk, AddValuation.map_one],
      fun hk ↦ by rw [ite_eq_right hk, AddValuation.map_zero]; exact WithTop.coe_lt_top 0⟩
  | @cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have iht := ih (fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set P := (t.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
    have hnonneg : ∀ j, (0 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K (P.coeff j) := fun j ↦
      if hj : j = t.card then le_of_eq ((iht j).1 hj).symm else ((iht j).2 hj).le
    cases k with
    | zero =>
      refine ⟨fun hk ↦ by omega, fun _ ↦ ?_⟩
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub, AddValuation.map_neg, AddValuation.map_mul]
      exact withTop_add_pos ha (hnonneg 0)
    | succ m =>
      simp only [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have hm : m = t.card := Nat.succ.inj hk; rw [sub_eq_add_neg]
        rw [AddValuation.map_add_eq_of_lt_left (v := TauCeti.puiseuxField.addVal K) ?_,
          (iht m).1 hm]
        rw [(iht m).1 hm, AddValuation.map_neg, AddValuation.map_mul]
        exact withTop_add_pos ha (hnonneg (m + 1))
      · rw [sub_eq_add_neg]
        refine (lt_min ((iht m).2 fun h ↦ hk (congrArg Nat.succ h)) ?_).trans_le
          (AddValuation.map_add _ _ _)
        rw [AddValuation.map_neg, AddValuation.map_mul]; exact withTop_add_pos ha (hnonneg (m + 1))

private theorem addVal_prod_one_sub_C_mul_X {K : Type*} [Field K]
    (s : Multiset (TauCeti.puiseuxField K))
    (hs : ∀ β ∈ s, TauCeti.puiseuxField.addVal K β < (0 : WithTop ℚ)) (k : ℕ) :
    (k = 0 → TauCeti.puiseuxField.addVal K ((s.map (fun β ↦
      (1 : Polynomial _) - Polynomial.C β⁻¹ * Polynomial.X)).prod.coeff k) = 0) ∧
    (0 < k → (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K ((s.map (fun β ↦
      (1 : Polynomial _) - Polynomial.C β⁻¹ * Polynomial.X)).prod.coeff k)) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    exact ⟨fun hk ↦ by rw [ite_eq_left hk, AddValuation.map_one],
      fun hk ↦ by rw [ite_eq_right hk.ne', AddValuation.map_zero]; exact WithTop.coe_lt_top 0⟩
  | @cons b t ih =>
    have hb0 := hs b (Multiset.mem_cons_self b t)
    have hbinv : (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K b⁻¹ := by
      have hne : b ≠ 0 := fun h ↦ by simp [h] at hb0
      have h1 : TauCeti.puiseuxField.addVal K b⁻¹ + TauCeti.puiseuxField.addVal K b = 0 := by
        rw [← AddValuation.map_mul, inv_mul_cancel₀ hne, AddValuation.map_one]
      obtain ⟨q, hqb⟩ := WithTop.ne_top_iff_exists.mp hb0.ne_top
      cases hvbi : TauCeti.puiseuxField.addVal K b⁻¹ with
      | top => simp
      | coe r =>
        rw [← hqb, hvbi, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h1
        rw [← hqb, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hb0
        exact WithTop.coe_lt_coe.mpr (by linarith)
    have iht := ih (fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ))
    rw [Multiset.map_cons, Multiset.prod_cons]
    set Q := (t.map (fun β ↦ (1 : Polynomial _) - Polynomial.C β⁻¹ * Polynomial.X)).prod
    have hnonneg : ∀ j, (0 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K (Q.coeff j) := fun j ↦
      if hj : j = 0 then le_of_eq ((iht j).1 hj).symm
      else ((iht j).2 (Nat.pos_of_ne_zero hj)).le
    cases k with
    | zero => refine ⟨fun _ ↦ by simp [sub_mul, mul_assoc, (iht 0).1 rfl], fun h ↦ by omega⟩
    | succ m =>
      refine ⟨fun h ↦ by omega, fun hk ↦ ?_⟩
      simp only [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
      rw [sub_eq_add_neg]
      refine (lt_min ((iht (m + 1)).2 hk) ?_).trans_le (AddValuation.map_add _ _ _)
      rw [AddValuation.map_neg, AddValuation.map_mul]; exact withTop_add_pos hbinv (hnonneg m)

private theorem addVal_mul_poly_coeff {K : Type*} [Field K]
    (A B : Polynomial (TauCeti.puiseuxField K)) (m : ℕ)
    (hA0 : TauCeti.puiseuxField.addVal K (A.coeff m) = 0)
    (hA : ∀ i, i ≠ m → (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K (A.coeff i))
    (hB0 : TauCeti.puiseuxField.addVal K (B.coeff 0) = 0)
    (hB : ∀ j, 0 < j → (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K (B.coeff j)) :
    (TauCeti.puiseuxField.addVal K ((A * B).coeff m) = 0) ∧
      (∀ k, k ≠ m → (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K ((A * B).coeff k)) := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, add_comm]
    rw [AddValuation.map_add_eq_of_lt_left (v := TauCeti.puiseuxField.addVal K) ?_,
      AddValuation.map_mul, hA0, hB0, add_zero]
    rw [AddValuation.map_mul, hA0, hB0, add_zero]
    refine addVal_sum_pos _ _ fun p hp ↦ ?_
    rw [Finset.mem_range] at hp; rw [AddValuation.map_mul]
    exact withTop_add_pos (hA p (by omega)) (hB (m - p) (by omega)).le
  · rw [Polynomial.coeff_mul]
    refine addVal_sum_pos _ _ fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [AddValuation.map_mul]
    by_cases hp1 : p.1 = m
    · rw [hp1, hA0, zero_add]; exact hB p.2 (by omega)
    · exact withTop_add_pos (hA p.1 hp1) (if hp2 : p.2 = 0 then (hB0 ▸ hp2 ▸ le_rfl)
        else (hB p.2 (Nat.pos_of_ne_zero hp2)).le)

theorem card_smallKernelRoots_and_largeKernelRoots {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    (smallKernelRoots K S (minStepDepth S)).card = minStepDepth S ∧
      (largeKernelRoots K S (minStepDepth S)).card = maxStepHeight S := by
  set c := minStepDepth S; set d := maxStepHeight S; set K_p := kernelPoly K S c
  have hsp : K_p.Splits := IsAlgClosed.splits K_p; have hfac := hsp.eq_prod_roots
  rw [kernelPoly_roots_eq_small_add_large K, Multiset.map_add, Multiset.prod_add] at hfac
  set sm := smallKernelRoots K S c; set lg := largeKernelRoots K S c
  set A := (sm.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
  set B := (lg.map (fun β ↦ (1 : Polynomial _) - Polynomial.C β⁻¹ * Polynomial.X)).prod
  have hlg_ne : ∀ β ∈ lg, β ≠ 0 := fun β hβ ↦
    roots_kernelPoly_ne_zero hmin (mem_largeKernelRoots.mp hβ).1
  have hlg_eq : (lg.map (fun β ↦ Polynomial.X - Polynomial.C β)).prod =
      Polynomial.C (lg.map (fun β ↦ -β)).prod * B := by
    have hmap : lg.map (fun β ↦ Polynomial.X - Polynomial.C β) =
        lg.map (fun β ↦ Polynomial.C (-β) *
          ((1 : Polynomial _) - Polynomial.C β⁻¹ * Polynomial.X)) :=
      Multiset.map_congr rfl fun β hβ ↦ by
        have hmul : Polynomial.C (-β) * Polynomial.C β⁻¹ = -1 := by
          rw [← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ (hlg_ne β hβ), map_neg, map_one]
        rw [mul_sub, mul_one, ← mul_assoc, hmul, Polynomial.C_neg]; ring
    rw [hmap, Multiset.prod_map_mul]
    congr 1
    change (lg.map (Polynomial.C ∘ fun β ↦ -β)).prod = _
    rw [← Multiset.map_map, ← map_multiset_prod]
  set L := K_p.leadingCoeff * (lg.map (fun β ↦ -β)).prod
  have hK : K_p = Polynomial.C L * (A * B) := by
    rw [hfac, hlg_eq]; dsimp [L]; rw [Polynomial.C_mul]; ring
  have hAB := addVal_mul_poly_coeff A B sm.card
    ((addVal_prod_X_sub_C sm (fun α hα ↦ (mem_smallKernelRoots.mp hα).2) sm.card).1 rfl)
    (fun i hi ↦ (addVal_prod_X_sub_C sm (fun α hα ↦ (mem_smallKernelRoots.mp hα).2) i).2 hi)
    ((addVal_prod_one_sub_C_mul_X lg (fun β hβ ↦ (mem_largeKernelRoots.mp hβ).2) 0).1 rfl)
    (fun j hj ↦ (addVal_prod_one_sub_C_mul_X lg (fun β hβ ↦ (mem_largeKernelRoots.mp hβ).2) j).2
      hj)
  have hc_eq : sm.card = c := by
    by_contra hne
    have hvc : TauCeti.puiseuxField.addVal K (K_p.coeff c) = 0 := by
      rw [coeff_kernelPoly (fun _ ↦ neg_minStepDepth_le hmin) c, ite_eq_left rfl]
      split_ifs with h0
      · rw [mul_one, sub_eq_add_neg,
          AddValuation.map_add_eq_of_lt_left (v := TauCeti.puiseuxField.addVal K),
          AddValuation.map_one]
        rw [AddValuation.map_neg, TauCeti.puiseuxField.addVal_single 1 one_ne_zero,
          AddValuation.map_one]; exact WithTop.coe_lt_coe.mpr zero_lt_one
      · simp [AddValuation.map_one]
    have hvc' : TauCeti.puiseuxField.addVal K (K_p.coeff c) =
        TauCeti.puiseuxField.addVal K L + TauCeti.puiseuxField.addVal K ((A * B).coeff c) := by
      rw [hK, Polynomial.coeff_C_mul, AddValuation.map_mul]
    have hL_neg : TauCeti.puiseuxField.addVal K L < 0 := by
      have hpos := hAB.2 c (Ne.symm hne); rw [hvc] at hvc'
      cases hvL : TauCeti.puiseuxField.addVal K L with
      | top => simp [hvL] at hvc'
      | coe qL =>
        cases hvAB : TauCeti.puiseuxField.addVal K ((A * B).coeff c) with
        | top => simp [hvL, hvAB] at hvc'
        | coe qAB =>
          rw [hvL, hvAB, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hvc'
          rw [hvAB, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
          exact WithTop.coe_lt_coe.mpr (by linarith)
    have hsm_neg : TauCeti.puiseuxField.addVal K (K_p.coeff sm.card) < 0 := by
      rw [hK, Polynomial.coeff_C_mul, AddValuation.map_mul, hAB.1, add_zero]; exact hL_neg
    have hsm_nonneg : (0 : WithTop ℚ) ≤ TauCeti.puiseuxField.addVal K (K_p.coeff sm.card) := by
      rw [coeff_kernelPoly (fun _ ↦ neg_minStepDepth_le hmin) sm.card, ite_eq_right hne, zero_sub,
        AddValuation.map_neg, AddValuation.map_mul,
        TauCeti.puiseuxField.addVal_single 1 one_ne_zero]
      split_ifs <;> simp [AddValuation.map_one, AddValuation.map_zero]
    exact absurd hsm_neg (not_lt.mpr hsm_nonneg)
  have htot : sm.card + lg.card = c + d := by
    rw [← Multiset.card_add, ← kernelPoly_roots_eq_small_add_large K,
      ← hsp.natDegree_eq_card_roots, natDegree_kernelPoly hmin hmax]
  exact ⟨hc_eq, by omega⟩

/-! ### 3. Small-root vanishing of the meander numerator via Hasse derivatives -/

/-- `u`-Hasse derivative `D_u^(k)` applied coefficientwise in `z` on `R[u]⟦z⟧`. -/
noncomputable def hasseDerivU {R : Type*} [Semiring R] (k : ℕ)
    (g : PowerSeries (Polynomial R)) : PowerSeries (Polynomial R) :=
  PowerSeries.mk fun n ↦ (PowerSeries.coeff n g).hasseDeriv k
theorem hasseDerivU_def {R : Type*} [Semiring R] (k : ℕ) (g : PowerSeries (Polynomial R)) :
    hasseDerivU k g = PowerSeries.mk fun n ↦ (PowerSeries.coeff n g).hasseDeriv k := by rfl

@[simp] theorem coeff_hasseDerivU {R : Type*} [Semiring R] (k : ℕ)
    (g : PowerSeries (Polynomial R)) (n : ℕ) :
    PowerSeries.coeff n (hasseDerivU k g) = (PowerSeries.coeff n g).hasseDeriv k := by
  simp [hasseDerivU_def]

theorem hasseDerivU_mul {R : Type*} [CommSemiring R] (k : ℕ)
    (g₁ g₂ : PowerSeries (Polynomial R)) :
    hasseDerivU k (g₁ * g₂) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        hasseDerivU ij.1 g₁ * hasseDerivU ij.2 g₂ := by
  ext n; simp only [coeff_hasseDerivU, PowerSeries.coeff_mul, map_sum, Polynomial.hasseDeriv_mul]
  rw [Finset.sum_comm]

theorem hasseDerivU_seriesOfPolyPowerSeries (R : Type*) [CommRing R] (k : ℕ)
    (P : Polynomial (PowerSeries R)) :
    hasseDerivU k (seriesOfPolyPowerSeries R P) =
      seriesOfPolyPowerSeries R (P.hasseDeriv k) := by
  ext n i
  rw [coeff_hasseDerivU, Polynomial.hasseDeriv_coeff, coeff_coeff_seriesOfPolyPowerSeries,
    coeff_coeff_seriesOfPolyPowerSeries, Polynomial.hasseDeriv_coeff,
    ← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul]

private theorem sum_range_antidiagonal_eq_sum_sq {A : Type*} [AddCommMonoid A] (N : ℕ)
    (f : ℕ → ℕ → A) (hf : ∀ i j, N < i + j → f i j = 0) :
    (∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, f p.1 p.2) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), f i j := by
  rw [Finset.sum_sigma' (Finset.range (N + 1)) Finset.HasAntidiagonal.antidiagonal
    (fun _ p ↦ f p.1 p.2)]
  have hbij : ∑ x ∈ (Finset.range (N + 1)).sigma Finset.HasAntidiagonal.antidiagonal,
      f x.2.1 x.2.2 =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ N), f p.1 p.2 := by
    refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ × ℕ) _ ↦ x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_filter, Finset.mem_product] at hx ⊢
      omega
    · rintro ⟨k₁, p₁⟩ hx₁ ⟨k₂, p₂⟩ hx₂ h
      dsimp at h; subst h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      exact congrArg (fun k ↦ (⟨k, p₁⟩ : Σ _ : ℕ, ℕ × ℕ)) (by omega)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨⟨p.1 + p.2, p⟩, by simp [Nat.lt_succ_of_le hp.2], rfl⟩
  rw [hbij, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with h
    · rfl
    · exact (hf i j (not_le.mp h)).symm

private noncomputable def evalBivarTrunc {K : Type*} [CommSemiring K] (r : ℕ+)
    (f : PowerSeries K) (N : ℕ) (g : PowerSeries (Polynomial K)) : PowerSeries K :=
  ∑ n ∈ Finset.range (N + 1), PowerSeries.X ^ ((r : ℕ) * n) *
    Polynomial.aeval f (PowerSeries.coeff n g)

private theorem coeff_evalBivarTrunc_of_le {K : Type*} [CommSemiring K] (r : ℕ+)
    (f : PowerSeries K) {M N : ℕ} (hMN : M ≤ N) (g : PowerSeries (Polynomial K)) :
    PowerSeries.coeff M (evalBivarTrunc r f N g) =
      PowerSeries.coeff M (evalBivarTrunc r f M g) := by
  simp only [evalBivarTrunc, map_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot ↦ ?_).symm
  rw [Finset.mem_range] at hnot; rw [PowerSeries.coeff_X_pow_mul', ite_eq_right]
  have := Nat.le_mul_of_pos_left n r.pos; omega

/-- Algebraic specialization `(z, u) ↦ (X^r, f(X))` from `K[u]⟦z⟧` into `K⟦X⟧`. -/
noncomputable def evalBivar {K : Type*} [CommSemiring K] (r : ℕ+) (f : PowerSeries K) :
    PowerSeries (Polynomial K) →+* PowerSeries K where
  toFun g := PowerSeries.mk fun N ↦ PowerSeries.coeff N (evalBivarTrunc r f N g)
  map_zero' := by ext N; simp [evalBivarTrunc]
  map_one' := by
    ext N; simp only [PowerSeries.coeff_mk, evalBivarTrunc, map_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  map_add' g₁ g₂ := by
    ext N
    simp only [PowerSeries.coeff_mk, evalBivarTrunc, map_add, mul_add, Finset.sum_add_distrib]
  map_mul' g₁ g₂ := by
    ext N
    set T : PowerSeries (Polynomial K) → ℕ → PowerSeries K := fun g n ↦
      PowerSeries.X ^ ((r : ℕ) * n) * Polynomial.aeval f (PowerSeries.coeff n g)
    have hT0 : ∀ i j, N < i + j → PowerSeries.coeff N (T g₁ i * T g₂ j) = 0 := fun i j hij ↦ by
      have hmul : T g₁ i * T g₂ j = PowerSeries.X ^ ((r : ℕ) * (i + j)) *
          (Polynomial.aeval f (g₁.coeff i) * Polynomial.aeval f (g₂.coeff j)) := by
        dsimp [T]; rw [mul_add, pow_add]; ring
      rw [hmul, PowerSeries.coeff_X_pow_mul', ite_eq_right]
      have := Nat.le_mul_of_pos_left (i + j) r.pos; omega
    have hTmul : ∀ k, T (g₁ * g₂) k =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, T g₁ p.1 * T g₂ p.2 := fun k ↦ by
      dsimp [T]; rw [PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [map_mul, ← hp, mul_add, pow_add]; ring
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    calc PowerSeries.coeff N (evalBivarTrunc r f N (g₁ * g₂))
        = ∑ k ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            PowerSeries.coeff N (T g₁ p.1 * T g₂ p.2) := by
          simp only [evalBivarTrunc, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show PowerSeries.X ^ ((r : ℕ) * k) * Polynomial.aeval f ((g₁ * g₂).coeff k) =
            T (g₁ * g₂) k from rfl, hTmul, map_sum]
      _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            PowerSeries.coeff N (T g₁ i * T g₂ j) :=
          sum_range_antidiagonal_eq_sum_sq N (fun i j ↦ PowerSeries.coeff N (T g₁ i * T g₂ j)) hT0
      _ = PowerSeries.coeff N (evalBivarTrunc r f N g₁ * evalBivarTrunc r f N g₂) := by
          simp only [evalBivarTrunc, Finset.sum_mul_sum, map_sum, T]
      _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N,
            PowerSeries.coeff q.1 (evalBivarTrunc r f q.1 g₁) *
              PowerSeries.coeff q.2 (evalBivarTrunc r f q.2 g₂) := by
          rw [PowerSeries.coeff_mul]; refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
          rw [coeff_evalBivarTrunc_of_le r f (by omega : q.1 ≤ N) g₁,
            coeff_evalBivarTrunc_of_le r f (by omega : q.2 ≤ N) g₂]

private theorem levelEmbedding_ofPowerSeries_subst_X_pow {K : Type*} [Field K] (r : ℕ+)
    (g : PowerSeries K) :
    TauCeti.puiseuxField.levelEmbedding K r
        (HahnSeries.ofPowerSeries ℤ K (g.subst (PowerSeries.X ^ (r : ℕ)))) =
      puiseuxOfPowerSeries K g := by
  have hsub : HahnSeries.ofPowerSeries ℤ K (g.subst (PowerSeries.X ^ (r : ℕ))) =
      LaurentSeries.expand K r (HahnSeries.ofPowerSeries ℤ K g) := by
    ext k; rw [PowerSeries.coeff_coe]
    by_cases hk : (r : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hk; rw [LaurentSeries.coeff_expand_mul, PowerSeries.coeff_coe]
      by_cases hj : j < 0
      · have hrj : (r : ℤ) * j < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast r.pos) hj
        rw [ite_eq_left hj, ite_eq_left hrj]
      · have hrj : ¬ (r : ℤ) * j < 0 :=
          not_lt.mpr (mul_nonneg (by exact_mod_cast r.pos.le) (not_lt.mp hj))
        rw [ite_eq_right hj, ite_eq_right hrj, Int.natAbs_mul, Int.natAbs_natCast,
          PowerSeries.coeff_subst_X_pow r.ne_zero, ite_eq_left (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ r.pos, Algebra.algebraMap_self, RingHom.id_apply]
    · rw [LaurentSeries.coeff_expand_of_not_dvd r _ hk]
      split_ifs with hkn
      · rfl
      · rw [PowerSeries.coeff_subst_X_pow r.ne_zero, ite_eq_right]
        rintro ⟨q, hq⟩; exact hk ⟨q, by omega⟩
  rw [hsub, TauCeti.puiseuxField.levelEmbedding_expand_self,
    TauCeti.puiseuxField.algebraMap_laurentSeries_apply, puiseuxOfPowerSeries_def]

theorem levelEmbedding_ofPowerSeries_evalBivar_seriesOfPolyPowerSeries {K : Type*} [Field K]
    (r : ℕ+) (f : PowerSeries K) (P : Polynomial (PowerSeries K)) :
    TauCeti.puiseuxField.levelEmbedding K r
        (HahnSeries.ofPowerSeries ℤ K (evalBivar r f (seriesOfPolyPowerSeries K P))) =
      (P.map (puiseuxOfPowerSeries K)).eval
        (TauCeti.puiseuxField.levelEmbedding K r (HahnSeries.ofPowerSeries ℤ K f)) := by
  let subHom : PowerSeries K →+* PowerSeries K :=
    (PowerSeries.substAlgHom (R := K) (S := K) (τ := Unit)
      (PowerSeries.HasSubst.X_pow r.ne_zero)).toRingHom
  have hsubHom (g : PowerSeries K) : subHom g = g.subst (PowerSeries.X ^ (r : ℕ)) := by
    simp [subHom, PowerSeries.coe_substAlgHom]
  have hφψ : (evalBivar r f).comp (seriesOfPolyPowerSeries K) =
      (Polynomial.evalRingHom f).comp (Polynomial.mapRingHom subHom) := by
    refine Polynomial.ringHom_ext (fun g ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, seriesOfPolyPowerSeries_def,
        Polynomial.eval₂_C, hsubHom]
      change evalBivar r f (g.map Polynomial.C) = g.subst (PowerSeries.X ^ (r : ℕ))
      ext N; rw [evalBivar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        evalBivarTrunc, map_sum, PowerSeries.coeff_subst_X_pow r.ne_zero, Algebra.algebraMap_self,
        RingHom.id_apply]
      have hterm : ∀ n, PowerSeries.coeff N (PowerSeries.X ^ ((r : ℕ) * n) *
            Polynomial.aeval f (PowerSeries.coeff n (g.map Polynomial.C))) =
          if (r : ℕ) * n = N then PowerSeries.coeff n g else 0 := fun n ↦ by
        rw [PowerSeries.coeff_map, Polynomial.aeval_C, PowerSeries.algebraMap_eq,
          PowerSeries.coeff_X_pow_mul']
        by_cases h : (r : ℕ) * n = N
        · simp [h]
        · rw [ite_eq_right h, PowerSeries.coeff_C]
          split_ifs <;> first | exfalso; omega | rfl
      simp_rw [hterm]
      by_cases hdvd : (r : ℕ) ∣ N
      · obtain ⟨k, rfl⟩ := hdvd
        rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ r.pos,
          Finset.sum_eq_single k]
        · rw [ite_eq_left rfl]
        · intro n _ hn; exact ite_eq_right fun h ↦ hn (Nat.eq_of_mul_eq_mul_left r.pos h)
        · intro hnot; have := Nat.le_mul_of_pos_left k r.pos
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hdvd]
        exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right fun h ↦ hdvd ⟨n, h.symm⟩
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, seriesOfPolyPowerSeries_def,
        Polynomial.eval₂_X]
      change evalBivar r f (PowerSeries.C Polynomial.X) = f
      ext N; rw [evalBivar, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
        evalBivarTrunc, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [PowerSeries.coeff_C, hb]
      · simp
  have hP := congrArg (fun h : Polynomial (PowerSeries K) →+* PowerSeries K ↦ h P) hφψ
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom] at hP
  rw [hP]
  change ((TauCeti.puiseuxField.levelEmbedding K r).toRingHom.comp
    (HahnSeries.ofPowerSeries ℤ K)) ((P.map subHom).eval f) = _
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.eval_map]
  exact congrArg (fun φ ↦ Polynomial.eval₂ φ _ P) (RingHom.ext fun g ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, hsubHom]
    exact levelEmbedding_ofPowerSeries_subst_X_pow r g)

private theorem exists_level_powerSeries_of_pos_addVal {K : Type*} [Field K]
    {α : TauCeti.puiseuxField K} (hα : (0 : WithTop ℚ) < TauCeti.puiseuxField.addVal K α) :
    ∃ (r : ℕ+) (f : PowerSeries K),
      α = TauCeti.puiseuxField.levelEmbedding K r (HahnSeries.ofPowerSeries ℤ K f) := by
  obtain ⟨r, y, hy⟩ := TauCeti.puiseuxField.exists_mem_range_levelEmbedding α
  change TauCeti.puiseuxField.levelEmbedding K r y = α at hy
  have hord : ((1 : ℤ) : WithTop ℤ) ≤ y.orderTop := by
    rw [← TauCeti.puiseuxField.div_le_addVal_levelEmbedding_iff r y (1 : ℤ), hy]
    cases hv : TauCeti.puiseuxField.addVal K α with
    | top => exact le_top
    | coe q =>
      rw [← hy, TauCeti.puiseuxField.addVal_levelEmbedding] at hv
      cases hoy : y.orderTop with
      | top => simp [hoy] at hv
      | coe m =>
        rw [← hy, TauCeti.puiseuxField.addVal_levelEmbedding, hoy, WithTop.map_coe,
          ← WithTop.coe_zero, WithTop.coe_lt_coe] at hα
        rw [hoy, WithTop.map_coe, WithTop.coe_eq_coe] at hv
        have hm : (1 : ℤ) ≤ m := by
          have hm0 : (0 : ℤ) < m :=
            Int.cast_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp hα)
          omega
        rw [← hv, WithTop.coe_le_coe]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have hy_eq : HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun n ↦ y.coeff (n : ℤ)) = y := by
    ext i; cases i with
    | ofNat n => simp [PowerSeries.coeff_coe]
    | negSucc n =>
      rw [PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero n)]
      exact (HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (by omega : Int.negSucc n < 1)).trans_le hord)).symm
  exact ⟨r, PowerSeries.mk fun n ↦ y.coeff (n : ℤ), by rw [hy_eq, hy]⟩

theorem rootMultiplicity_kernelPoly_le_meanderNumeratorPoly {K : Type*} [Field K]
    {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s)
    {α : TauCeti.puiseuxField K} (hα : α ∈ smallKernelRoots K S (minStepDepth S)) :
    (kernelPoly K S (minStepDepth S)).rootMultiplicity α ≤
      ((meanderNumeratorPoly K S (minStepDepth S)).map
        (puiseuxOfPowerSeries K)).rootMultiplicity α := by
  set c := minStepDepth S; have hc : ∀ s ∈ S, -(c : ℤ) ≤ s := fun _ ↦ neg_minStepDepth_le hmin
  obtain ⟨r, f, rfl⟩ := exists_level_powerSeries_of_pos_addVal (mem_smallKernelRoots.mp hα).2
  set m := (kernelPoly K S c).rootMultiplicity
    (TauCeti.puiseuxField.levelEmbedding K r (HahnSeries.ofPowerSeries ℤ K f))
  rw [Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero
    ((monic_meanderNumeratorPoly K S c).map _).ne_zero]
  intro k hk
  have hK : ∀ i < m, ((kernelPoly K S c).hasseDeriv i).eval
      (TauCeti.puiseuxField.levelEmbedding K r (HahnSeries.ofPowerSeries ℤ K f)) = 0 :=
    (Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero
      (kernelPoly_ne_zero hmin hmax)).mp le_rfl
  have hK' : ∀ i < m, evalBivar r f (hasseDerivU i (kernelPowerSeries K S c)) = 0 := fun i hi ↦ by
    have he := hK i hi
    rw [kernelPoly, Polynomial.hasseDeriv_map,
      ← levelEmbedding_ofPowerSeries_evalBivar_seriesOfPolyPowerSeries,
      ← hasseDerivU_seriesOfPolyPowerSeries, seriesOfPolyPowerSeries_kernelSeriesPoly] at he
    exact (TauCeti.puiseuxField.levelEmbedding K r).toRingHom.injective.comp
      HahnSeries.ofPowerSeries_injective (by simpa using he)
  have hev : evalBivar r f (hasseDerivU k (meanderNumeratorSeries K S c)) = 0 := by
    rw [meanderNumeratorSeries_def, hasseDerivU_mul, map_sum]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [map_mul, hK' ij.1 (by omega), zero_mul]
  rw [← seriesOfPolyPowerSeries_meanderNumeratorPoly hc, hasseDerivU_seriesOfPolyPowerSeries] at hev
  rw [Polynomial.hasseDeriv_map, ← levelEmbedding_ofPowerSeries_evalBivar_seriesOfPolyPowerSeries,
    hev, map_zero, map_zero]

theorem meanderNumeratorPoly_map_eq_prod_smallKernelRoots {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    (meanderNumeratorPoly K S (minStepDepth S)).map (puiseuxOfPowerSeries K) =
      ((smallKernelRoots K S (minStepDepth S)).map
        fun α ↦ Polynomial.X - Polynomial.C α).prod := by
  classical
  set c := minStepDepth S; set N := (meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)
  set P := ((smallKernelRoots K S c).map fun α ↦ Polynomial.X - Polynomial.C α).prod
  have hNmon : N.Monic := (monic_meanderNumeratorPoly K S c).map _
  have hPmon : P.Monic := Polynomial.monic_multisetProd_X_sub_C _
  have hle : smallKernelRoots K S c ≤ N.roots := by
    rw [Multiset.le_iff_count]; intro α; rw [Polynomial.count_roots]
    by_cases hmem : α ∈ smallKernelRoots K S c
    · have h1 := Multiset.count_le_of_le α (smallKernelRoots_le S c)
      rw [Polynomial.count_roots] at h1
      exact h1.trans (rootMultiplicity_kernelPoly_le_meanderNumeratorPoly hmin hmax hmem)
    · simp [Multiset.count_eq_zero.mpr hmem]
  have hdvd : P ∣ N := (Multiset.prod_X_sub_C_dvd_iff_le_roots hNmon.ne_zero _).mpr hle
  have hdeg : N.natDegree ≤ P.natDegree := by
    rw [(monic_meanderNumeratorPoly K S c).natDegree_map, natDegree_meanderNumeratorPoly,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
      (card_smallKernelRoots_and_largeKernelRoots hmin hmax).1]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon hNmon hdvd hdeg

/-! ### 4. Generating functions and algebraicity (Theorems 5 and 16) -/

/-- Bivariate meander generating function `M(z, u)` in `RatFunc (TauCeti.puiseuxField K)`. -/
noncomputable def meanderRatFunc (K : Type*) [Field K] (S : Finset ℤ) :
    RatFunc (TauCeti.puiseuxField K) :=
  algebraMap (Polynomial (TauCeti.puiseuxField K)) _
      ((meanderNumeratorPoly K S (minStepDepth S)).map (puiseuxOfPowerSeries K)) /
    algebraMap (Polynomial (TauCeti.puiseuxField K)) _ (kernelPoly K S (minStepDepth S))

/-- Bivariate catastrophe meander GF `C(z, u)` in `RatFunc (TauCeti.puiseuxField K)`. -/
noncomputable def catMeanderRatFunc (K : Type*) [Field K] (S : Finset ℤ) :
    RatFunc (TauCeti.puiseuxField K) :=
  algebraMap (Polynomial (TauCeti.puiseuxField K)) _
      (Polynomial.C (puiseuxOfPowerSeries K (catEndSeries K S))) *
    meanderRatFunc K S

theorem kernelPoly_eq_prod_small_mul_large {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    kernelPoly K S (minStepDepth S) =
      Polynomial.C (-TauCeti.puiseuxField.single K 1 1) *
        ((smallKernelRoots K S (minStepDepth S)).map
          fun α ↦ Polynomial.X - Polynomial.C α).prod *
        ((largeKernelRoots K S (minStepDepth S)).map
          fun β ↦ Polynomial.X - Polynomial.C β).prod := by
  have hfac := (IsAlgClosed.splits (kernelPoly K S (minStepDepth S))).eq_prod_roots
  rw [leadingCoeff_kernelPoly hmin hmax, kernelPoly_roots_eq_small_add_large K,
    Multiset.map_add, Multiset.prod_add] at hfac
  rw [hfac, Polynomial.C_neg]; ring

private theorem isAlgebraic_kernelRoot {K : Type*} [Field K] {S : Finset ℤ}
    {α : TauCeti.puiseuxField K} (hα : α ∈ (kernelPoly K S (minStepDepth S)).roots) :
    let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
      ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
    IsAlgebraic (Polynomial K) α := by
  let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
    ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
  set c := minStepDepth S
  let Q : Polynomial (Polynomial K) :=
    Polynomial.X ^ c - Polynomial.C Polynomial.X * (shiftedCharPoly K S c).map Polynomial.C
  have hQne : Q ≠ 0 := fun hQ ↦ by
    have hcoeff := congrArg (fun p : Polynomial (Polynomial K) ↦ (p.coeff c).coeff 0) hQ
    simp [Q, Polynomial.coeff_X_pow] at hcoeff
  have hQmap : Q.map ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))) =
      kernelPoly K S c := by
    rw [kernelPoly_def]
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C, RingHom.comp_apply, Polynomial.map_map]
    rw [show (algebraMap (Polynomial K) (PowerSeries K)) Polynomial.X = PowerSeries.X from
      Polynomial.coe_X, puiseuxOfPowerSeries_X]
    congr 2
    exact congrArg (fun φ ↦ (shiftedCharPoly K S c).map φ) (RingHom.ext fun r ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_poly_self_eq, Polynomial.coe_C,
        puiseuxOfPowerSeries_C])
  refine ⟨Q, hQne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  change (Q.map ((puiseuxOfPowerSeries K).comp
    (algebraMap (Polynomial K) (PowerSeries K)))).eval α = 0
  rw [hQmap]; exact (Polynomial.mem_roots'.mp hα).2

private theorem powerSeries_isAlgebraic_of_puiseux {K : Type*} [Field K] {f : PowerSeries K}
    (halg : let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
      ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
      IsAlgebraic (Polynomial K) (puiseuxOfPowerSeries K f)) :
    IsAlgebraic (Polynomial K) f := by
  let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
    ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
  obtain ⟨P, hPne, hPe⟩ := halg; refine ⟨P, hPne, puiseuxOfPowerSeries_injective K ?_⟩
  rw [map_zero, ← hPe, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]; rfl

private theorem isAlgebraic_map_C_of_isAlgebraic {K : Type*} [Field K] {f : PowerSeries K}
    (hf : IsAlgebraic (Polynomial K) f) :
    IsAlgebraic (Polynomial (Polynomial K)) (f.map (Polynomial.C (R := K))) := by
  refine hf.ringHom_of_comp_eq (f := Polynomial.mapRingHom (Polynomial.C (R := K)))
    (g := PowerSeries.map (Polynomial.C (R := K)))
    (Polynomial.map_injective _ Polynomial.C_injective) (Polynomial.ringHom_ext (fun p ↦ ?_) ?_)
  · simp only [RingHom.comp_apply, algebraMap_poly_self_eq]; ext n; simp
  · simp [PowerSeries.algebraMap_apply']

private theorem map_eval_seriesOfPolyPowerSeries {R : Type*} [CommRing R] (u₀ : R)
    (P : Polynomial (PowerSeries R)) :
    (seriesOfPolyPowerSeries R P).map (Polynomial.evalRingHom u₀) = P.eval (PowerSeries.C u₀) := by
  set φ : Polynomial (PowerSeries R) →+* PowerSeries R :=
    (PowerSeries.map (Polynomial.evalRingHom u₀)).comp (seriesOfPolyPowerSeries R)
  set ψ : Polynomial (PowerSeries R) →+* PowerSeries R := Polynomial.evalRingHom (PowerSeries.C u₀)
  change φ P = ψ P
  have h : φ = ψ := Polynomial.ringHom_ext (fun f ↦ by
    ext n; simp [φ, ψ, seriesOfPolyPowerSeries_def]) (by
    ext n; simp [φ, ψ, seriesOfPolyPowerSeries_def])
  exact congrArg (fun f ↦ f P) h

private theorem isAlgebraic_of_mul_algebraMap_eq {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] {a : A} (ha : a ≠ 0) {M N : B}
    (hMN : algebraMap A B a * M = N) (hN : IsAlgebraic A N) : IsAlgebraic A M := by
  obtain ⟨P, hPne, hPe⟩ := hN; set d := P.natDegree
  refine ⟨∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (P.coeff j * a ^ j), ?_, ?_⟩
  · intro h0; have hc := congrArg (fun q : Polynomial A ↦ q.coeff d) h0
    simp only [coeff_finset_sum', Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range.mpr (Nat.lt_succ_self d), ↓reduceIte,
      Polynomial.coeff_zero] at hc
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPne) (pow_ne_zero d ha) hc
  · simp only [map_sum, Polynomial.aeval_monomial, map_mul, map_pow, mul_assoc]
    have hpow : ∀ j, algebraMap A B a ^ j * M ^ j = (algebraMap A B a * M) ^ j := fun j ↦ by
      rw [mul_pow]
    simp_rw [hpow, hMN, ← Polynomial.aeval_monomial, ← map_sum]
    have hsum : ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (P.coeff j) = P := by
      ext i; simp only [coeff_finset_sum', Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq', Finset.mem_range]
      by_cases hi : i < d + 1
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp hi)]
    rw [hsum, hPe]

private theorem isAlgebraic_meander_bundle {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {S : Finset ℤ} (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    IsAlgebraic (Polynomial K) (excursionSeries K S) ∧
      IsAlgebraic (Polynomial K) (meanderTotalSeries K S) ∧
      IsAlgebraic (Polynomial (Polynomial K)) (meanderBivarSeries K S) := by
  let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
    ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
  set c := minStepDepth S; have hc1 := one_le_minStepDepth hmin
  have hcm := neg_minStepDepth_mem hmin
  have hc : ∀ s ∈ S, -(c : ℤ) ≤ s := fun _ ↦ neg_minStepDepth_le hmin
  have hz_alg : IsAlgebraic (Polynomial K) (TauCeti.puiseuxField.single K 1 1) := by
    rw [← puiseuxOfPowerSeries_X, ← Polynomial.coe_X]
    exact isAlgebraic_algebraMap (Polynomial.X : Polynomial K)
  have hN_coeff_alg : ∀ n, IsAlgebraic (Polynomial K)
      (((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).coeff n) := by
    intro n; rw [meanderNumeratorPoly_map_eq_prod_smallKernelRoots hmin hmax]
    set A := Subalgebra.algebraicClosure (Polynomial K) (TauCeti.puiseuxField K)
    suffices ∀ m : Multiset (TauCeti.puiseuxField K), (∀ α ∈ m, α ∈ A) → ∀ i,
        ((m.map fun α ↦ Polynomial.X - Polynomial.C α).prod).coeff i ∈ A from
      this _ (fun α hα ↦ isAlgebraic_kernelRoot (mem_smallKernelRoots.mp hα).1) n
    intro m hm; induction m using Multiset.induction_on with
    | empty =>
      intro i; rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
      split_ifs; exacts [A.one_mem, A.zero_mem]
    | @cons a t ih =>
      intro i; rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
      refine A.sum_mem fun p _ ↦ A.mul_mem ?_
        (ih (fun α hα ↦ hm α (Multiset.mem_cons_of_mem hα)) p.2)
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      exact A.sub_mem (by split_ifs; exacts [A.one_mem, A.zero_mem])
        (by split_ifs; exacts [hm a (Multiset.mem_cons_self a t), A.zero_mem])
  have hE_puiseux : IsAlgebraic (Polynomial K) (puiseuxOfPowerSeries K (excursionSeries K S)) := by
    have heq : -TauCeti.puiseuxField.single K 1 1 *
        puiseuxOfPowerSeries K (excursionSeries K S) =
        ((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).coeff 0 := by
      rw [Polynomial.coeff_map, coeff_zero_meanderNumeratorPoly hc1 hcm hc, neg_mul, neg_mul,
        map_neg, map_mul, puiseuxOfPowerSeries_X]
    rw [show puiseuxOfPowerSeries K (excursionSeries K S) =
      (-TauCeti.puiseuxField.single K 1 1)⁻¹ *
        ((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).coeff 0 by
      rw [← heq, inv_mul_cancel_left₀ (neg_ne_zero.mpr (by simp))]]
    exact hz_alg.neg.inv.mul (hN_coeff_alg 0)
  have hM1_puiseux : IsAlgebraic (Polynomial K)
      (puiseuxOfPowerSeries K (meanderTotalSeries K S)) := by
    have hkern : (kernelPowerSeries K S c).map (Polynomial.evalRingHom 1) * meanderTotalSeries K S =
        (meanderNumeratorSeries K S c).map (Polynomial.evalRingHom 1) := by
      rw [meanderTotalSeries_eq_map_eval_one, ← map_mul, kernelPowerSeries_mul_meanderBivarSeries]
    have hden : puiseuxOfPowerSeries K ((kernelPowerSeries K S c).map (Polynomial.evalRingHom 1)) =
        (kernelPoly K S c).eval 1 := by
      rw [← seriesOfPolyPowerSeries_kernelSeriesPoly, map_eval_seriesOfPolyPowerSeries,
        kernelPoly, Polynomial.eval_map, Polynomial.eval, map_one PowerSeries.C,
        Polynomial.hom_eval₂ _ (RingHom.id _) (puiseuxOfPowerSeries K) 1, RingHom.comp_id, map_one]
    have hnum : puiseuxOfPowerSeries K
        ((meanderNumeratorSeries K S c).map (Polynomial.evalRingHom 1)) =
        ((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).eval 1 := by
      rw [← seriesOfPolyPowerSeries_meanderNumeratorPoly hc, map_eval_seriesOfPolyPowerSeries,
        Polynomial.eval_map, Polynomial.eval, map_one PowerSeries.C,
        Polynomial.hom_eval₂ _ (RingHom.id _) (puiseuxOfPowerSeries K) 1, RingHom.comp_id, map_one]
    have hden_ne : (kernelPoly K S c).eval 1 ≠ 0 := fun h0 ↦ by
      have hv : TauCeti.puiseuxField.addVal K ((kernelPoly K S c).eval 1) = 0 := by
        rw [kernelPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
          Polynomial.eval_mul, Polynomial.eval_C, sub_eq_add_neg,
          AddValuation.map_add_eq_of_lt_left (v := TauCeti.puiseuxField.addVal K),
          AddValuation.map_one]
        rw [AddValuation.map_one, AddValuation.map_neg, AddValuation.map_mul,
          TauCeti.puiseuxField.addVal_single 1 one_ne_zero, shiftedCharPoly_def,
          Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum]
        exact withTop_add_pos (WithTop.coe_lt_coe.mpr zero_lt_one)
          (addVal_sum_ge S _ fun _ _ ↦ by simp [AddValuation.map_one])
      rw [h0, AddValuation.map_zero] at hv; exact absurd hv (by decide)
    have hM1eq : puiseuxOfPowerSeries K (meanderTotalSeries K S) =
        ((kernelPoly K S c).eval 1)⁻¹ *
          ((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).eval 1 := by
      have hm := congrArg (puiseuxOfPowerSeries K) hkern
      rw [map_mul, hden, hnum] at hm; rw [← hm, inv_mul_cancel_left₀ hden_ne]
    have hden_alg : IsAlgebraic (Polynomial K) ((kernelPoly K S c).eval 1) := by
      rw [Polynomial.eval_eq_sum_range, ← Subalgebra.mem_algebraicClosure]
      refine Subalgebra.sum_mem _ fun i _ ↦ ?_
      rw [coeff_kernelPoly hc i, one_pow, mul_one]
      have h01 : ∀ b : Prop, ∀ [Decidable b], (if b then (1 : TauCeti.puiseuxField K) else 0) ∈
          Subalgebra.algebraicClosure (Polynomial K) (TauCeti.puiseuxField K) := fun b _ ↦ by
        split_ifs; exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
      exact Subalgebra.sub_mem _ (h01 _) (Subalgebra.mul_mem _ hz_alg (h01 _))
    have hnum_alg : IsAlgebraic (Polynomial K)
        (((meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K)).eval 1) := by
      rw [Polynomial.eval_eq_sum_range, ← Subalgebra.mem_algebraicClosure]
      refine Subalgebra.sum_mem _ fun i _ ↦ ?_
      rw [one_pow, mul_one, Subalgebra.mem_algebraicClosure]; exact hN_coeff_alg i
    rw [hM1eq]; exact hden_alg.inv.mul hnum_alg
  have hN_series_alg : IsAlgebraic (Polynomial (Polynomial K)) (meanderNumeratorSeries K S c) := by
    rw [← seriesOfPolyPowerSeries_meanderNumeratorPoly hc, seriesOfPolyPowerSeries_def,
      Polynomial.eval₂_eq_sum_range, ← Subalgebra.mem_algebraicClosure]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_
      (Subalgebra.pow_mem _ (by
        rw [show PowerSeries.C (Polynomial.X : Polynomial K) =
          algebraMap (Polynomial (Polynomial K)) (PowerSeries (Polynomial K))
            (Polynomial.C Polynomial.X) by simp [algebraMap_poly_self_eq]]
        exact isAlgebraic_algebraMap _) i)
    rw [Subalgebra.mem_algebraicClosure]
    exact isAlgebraic_map_C_of_isAlgebraic
      (powerSeries_isAlgebraic_of_puiseux (by simpa using hN_coeff_alg i))
  have hMbiv_alg : IsAlgebraic (Polynomial (Polynomial K)) (meanderBivarSeries K S) := by
    let k₀ : Polynomial (Polynomial K) :=
      Polynomial.C (Polynomial.X ^ c) - Polynomial.C (shiftedCharPoly K S c) * Polynomial.X
    have hk0 : k₀ ≠ 0 := fun h ↦ by
      have hc0 := congrArg (fun q : Polynomial (Polynomial K) ↦ (q.coeff 0).coeff c) h
      simp only [k₀, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_mul_X_zero,
        ↓reduceIte, sub_zero, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc0
      exact one_ne_zero hc0
    have hka : algebraMap (Polynomial (Polynomial K)) (PowerSeries (Polynomial K)) k₀ =
        kernelPowerSeries K S c := by
      rw [algebraMap_poly_self_eq]; dsimp [k₀]
      rw [Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, kernelPowerSeries_def, mul_comm PowerSeries.X]
    exact isAlgebraic_of_mul_algebraMap_eq hk0
      (hka ▸ kernelPowerSeries_mul_meanderBivarSeries K S c) hN_series_alg
  exact ⟨powerSeries_isAlgebraic_of_puiseux hE_puiseux,
    powerSeries_isAlgebraic_of_puiseux hM1_puiseux, hMbiv_alg⟩

/-- **Theorem 5 (`thm:gf_meanders_excursions`, Eqs. `eq:gf_meanders` and `eq:gf_excursions`)**:
bivariate rational-function formulas in `RatFunc (TauCeti.puiseuxField K)`, excursion product
formulas, and algebraicity of `E(z)`, `M(z, 1)`, and `M(z, u)` for any simple step set `S`. -/
theorem gf_meanders_excursions (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (S : Finset ℤ) (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    let c := minStepDepth S
    let d := maxStepHeight S
    let z := TauCeti.puiseuxField.single K 1 1
    let sm := smallKernelRoots K S c
    let lg := largeKernelRoots K S c
    (sm.card = c ∧ lg.card = d) ∧
    (kernelPowerSeries K S c * meanderBivarSeries K S = meanderNumeratorSeries K S c ∧
      (meanderNumeratorPoly K S c).map (puiseuxOfPowerSeries K) =
        (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod) ∧
    (meanderRatFunc K S =
        algebraMap _ _ (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod /
          algebraMap _ _ (kernelPoly K S c) ∧
      meanderRatFunc K S = -(1 / RatFunc.C z) *
        (lg.map fun β ↦ (RatFunc.X - RatFunc.C β)⁻¹).prod) ∧
    (puiseuxOfPowerSeries K (excursionSeries K S) = (-1 : TauCeti.puiseuxField K) ^ (c - 1) / z *
        sm.prod ∧
      puiseuxOfPowerSeries K (excursionSeries K S) = (-1 : TauCeti.puiseuxField K) ^ (d - 1) / z *
        (lg.map Inv.inv).prod) ∧
    (IsAlgebraic (Polynomial K) (excursionSeries K S) ∧
      IsAlgebraic (Polynomial K) (meanderTotalSeries K S) ∧
      IsAlgebraic (Polynomial (Polynomial K)) (meanderBivarSeries K S)) := by
  intro c d z sm lg
  have hcards := card_smallKernelRoots_and_largeKernelRoots (K := K) hmin hmax
  have hnum := meanderNumeratorPoly_map_eq_prod_smallKernelRoots (K := K) hmin hmax
  have hkern : kernelPoly K S c = Polynomial.C (-z) *
      (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod *
      (lg.map fun β ↦ Polynomial.X - Polynomial.C β).prod :=
    kernelPoly_eq_prod_small_mul_large hmin hmax
  have hrat1 : meanderRatFunc K S =
      algebraMap _ _ (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod /
        algebraMap _ _ (kernelPoly K S c) := by rw [meanderRatFunc, hnum]
  have hrat2 : meanderRatFunc K S = -(1 / RatFunc.C z) *
      (lg.map fun β ↦ (RatFunc.X - RatFunc.C β)⁻¹).prod := by
    rw [hrat1, hkern]
    set A := algebraMap (Polynomial (TauCeti.puiseuxField K)) (RatFunc (TauCeti.puiseuxField K))
      (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod
    set B := algebraMap (Polynomial (TauCeti.puiseuxField K)) (RatFunc (TauCeti.puiseuxField K))
      (lg.map fun β ↦ Polynomial.X - Polynomial.C β).prod
    have hAne : A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective
      (Polynomial (TauCeti.puiseuxField K)) (RatFunc (TauCeti.puiseuxField K)))).mpr
      (Polynomial.monic_multisetProd_X_sub_C _).ne_zero
    have hBprod : B⁻¹ = (lg.map fun β ↦ (RatFunc.X - RatFunc.C β)⁻¹).prod := by
      have hB' : B = (lg.map fun β ↦ RatFunc.X - RatFunc.C β).prod := by
        dsimp [B]; rw [map_multiset_prod, Multiset.map_map]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ ?_)
        rw [Function.comp_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hB']; clear hAne hrat1 hkern hnum hcards hB'
      induction lg using Multiset.induction_on with
      | empty => simp
      | @cons b t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, ih, Multiset.map_cons,
          Multiset.prod_cons, mul_comm]
    rw [map_mul, map_mul, Polynomial.C_neg, map_neg, RatFunc.algebraMap_C]
    calc A / (-RatFunc.C z * A * B)
        = (A / A) * (-(1 / RatFunc.C z) * B⁻¹) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = -(1 / RatFunc.C z) * (lg.map fun β ↦ (RatFunc.X - RatFunc.C β)⁻¹).prod := by
          rw [div_self hAne, one_mul, hBprod]
  have hc1 := one_le_minStepDepth hmin; have hd1 := one_le_maxStepHeight hmax
  have hcm := neg_minStepDepth_mem hmin
  have hc : ∀ s ∈ S, -(c : ℤ) ≤ s := fun _ ↦ neg_minStepDepth_le hmin
  have hzne : z ≠ 0 := by simp [z]
  have hsm_eval : ∀ (m : Multiset (TauCeti.puiseuxField K)),
      ((m.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval 0 =
        (-1 : TauCeti.puiseuxField K) ^ m.card * m.prod := fun m ↦ by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      simp only [Multiset.map_cons, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
      rw [ih]; ring
  have hexc1 : puiseuxOfPowerSeries K (excursionSeries K S) =
      (-1 : TauCeti.puiseuxField K) ^ (c - 1) / z * sm.prod := by
    have h0 := congrArg (fun p ↦ p.eval (0 : TauCeti.puiseuxField K)) hnum
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      coeff_zero_meanderNumeratorPoly hc1 hcm hc, neg_mul, map_neg, map_mul,
      puiseuxOfPowerSeries_X, hsm_eval sm, hcards.1] at h0
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    have hpow : (-1 : TauCeti.puiseuxField K) ^ c = -((-1 : TauCeti.puiseuxField K) ^ (c - 1)) := by
      rw [hk, show k.succ - 1 = k from Nat.succ_sub_one k, pow_succ]; ring
    rw [hpow] at h0
    have h1 : z * puiseuxOfPowerSeries K (excursionSeries K S) =
        (-1 : TauCeti.puiseuxField K) ^ (c - 1) * sm.prod := by linear_combination -h0
    rw [div_mul_eq_mul_div, ← h1]; field_simp [hzne]
  have hexc2 : puiseuxOfPowerSeries K (excursionSeries K S) =
      (-1 : TauCeti.puiseuxField K) ^ (d - 1) / z * (lg.map Inv.inv).prod := by
    have h0 := congrArg (fun p ↦ p.eval (0 : TauCeti.puiseuxField K)) hkern
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_kernelPoly hc 0, ite_eq_right (by omega),
      ite_eq_left (by simpa using hcm), zero_sub, mul_one, hsm_eval sm, hsm_eval lg,
      hcards.1, hcards.2] at h0
    have hprod1 : (-1 : TauCeti.puiseuxField K) ^ (c + d) * sm.prod * lg.prod = 1 := by
      have h0' : -z * ((-1 : TauCeti.puiseuxField K) ^ (c + d) * sm.prod * lg.prod) = -z * 1 := by
        rw [pow_add]; ring_nf at h0 ⊢; exact h0.symm
      exact mul_left_cancel₀ (neg_ne_zero.mpr hzne) h0'
    have hlg_ne' : lg.prod ≠ 0 := Multiset.prod_ne_zero fun h0' ↦
      roots_kernelPoly_ne_zero hmin (mem_largeKernelRoots.mp h0').1 rfl
    have hinv : (lg.map Inv.inv).prod = lg.prod⁻¹ := by
      clear h0 hprod1 hlg_ne'
      induction lg using Multiset.induction_on with
      | empty => simp
      | @cons b t ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, mul_inv,
          ih, mul_comm]
    have hsq : (-1 : TauCeti.puiseuxField K) ^ (c + d) * (-1 : TauCeti.puiseuxField K) ^ (c + d) =
        1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsm_eq : sm.prod = (-1 : TauCeti.puiseuxField K) ^ (c + d) * (lg.map Inv.inv).prod := by
      rw [hinv]
      calc sm.prod = (1 : TauCeti.puiseuxField K) * sm.prod * (lg.prod * lg.prod⁻¹) := by
            rw [mul_inv_cancel₀ hlg_ne', mul_one, one_mul]
        _ = ((-1) ^ (c + d) * (-1) ^ (c + d)) * sm.prod * (lg.prod * lg.prod⁻¹) := by rw [hsq]
        _ = (-1) ^ (c + d) * ((-1) ^ (c + d) * sm.prod * lg.prod) * lg.prod⁻¹ := by ring
        _ = (-1) ^ (c + d) * lg.prod⁻¹ := by rw [hprod1, mul_one]
    have hsign : (-1 : TauCeti.puiseuxField K) ^ (c - 1) * (-1 : TauCeti.puiseuxField K) ^ (c + d) =
        (-1 : TauCeti.puiseuxField K) ^ (d - 1) := by
      rw [← pow_add, show c - 1 + (c + d) = 2 * c + (d - 1) by omega, pow_add, pow_mul]; norm_num
    rw [hexc1, hsm_eq]
    calc (-1 : TauCeti.puiseuxField K) ^ (c - 1) / z * ((-1) ^ (c + d) * (lg.map Inv.inv).prod)
        = ((-1) ^ (c - 1) * (-1) ^ (c + d)) / z * (lg.map Inv.inv).prod := by ring
      _ = (-1) ^ (d - 1) / z * (lg.map Inv.inv).prod := by rw [hsign]
  exact ⟨hcards, ⟨rfl, hnum⟩, ⟨hrat1, hrat2⟩, ⟨hexc1, hexc2⟩, isAlgebraic_meander_bundle hmin hmax⟩

theorem one_sub_puiseux_singleCatEndSeries_ne_zero (K : Type*) [Field K] (S : Finset ℤ) :
    1 - puiseuxOfPowerSeries K (singleCatEndSeries K S) ≠ 0 := fun h0 ↦ by
  have hm := congrArg (puiseuxOfPowerSeries K) (one_sub_singleCatEndSeries_mul_catEndSeries K S)
  rw [map_mul, map_sub, map_one, h0, zero_mul] at hm; exact one_ne_zero hm.symm

/-- **Theorem 16 (`thm:gf_catastrophes`)**: rational/product formulas in
`RatFunc (TauCeti.puiseuxField K)` and `TauCeti.puiseuxField K`, and algebraicity of `D(z)`,
`E_cat(z)`, and `C(z, u)` for meanders and excursions with catastrophes. -/
theorem gf_catastrophes (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (S : Finset ℤ) (hmin : ∃ s ∈ S, s < 0) (hmax : ∃ s ∈ S, 0 < s) :
    let c := minStepDepth S
    let z := TauCeti.puiseuxField.single K 1 1
    let sm := smallKernelRoots K S c
    let Qp := puiseuxOfPowerSeries K (singleCatEndSeries K S)
    (1 - Qp ≠ 0 ∧ puiseuxOfPowerSeries K (catEndSeries K S) = (1 - Qp)⁻¹) ∧
    (catMeanderRatFunc K S = (1 - RatFunc.C Qp)⁻¹ *
      (algebraMap _ _ (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod /
        algebraMap _ _ (kernelPoly K S c))) ∧
    (puiseuxOfPowerSeries K (catExcursionSeries K S) =
      (1 - Qp)⁻¹ * ((-1 : TauCeti.puiseuxField K) ^ (c - 1) / z * sm.prod)) ∧
    (IsAlgebraic (Polynomial K) (catEndSeries K S) ∧
      IsAlgebraic (Polynomial K) (catExcursionSeries K S) ∧
      IsAlgebraic (Polynomial (Polynomial K)) (catMeanderBivarSeries K S)) := by
  intro c z sm Qp
  have hgf := gf_meanders_excursions K S hmin hmax
  have hQne := one_sub_puiseux_singleCatEndSeries_ne_zero K S
  have hD : puiseuxOfPowerSeries K (catEndSeries K S) = (1 - Qp)⁻¹ := by
    have hmul := congrArg (puiseuxOfPowerSeries K) (one_sub_singleCatEndSeries_mul_catEndSeries K S)
    rw [map_mul, map_sub, map_one] at hmul; exact eq_inv_of_mul_eq_one_right hmul
  have hC : catMeanderRatFunc K S = (1 - RatFunc.C Qp)⁻¹ *
      (algebraMap _ _ (sm.map fun α ↦ Polynomial.X - Polynomial.C α).prod /
        algebraMap _ _ (kernelPoly K S c)) := by
    rw [catMeanderRatFunc, hD, hgf.2.2.1.1, RatFunc.algebraMap_C, map_inv₀, map_sub, map_one]
  have hE : puiseuxOfPowerSeries K (catExcursionSeries K S) =
      (1 - Qp)⁻¹ * ((-1 : TauCeti.puiseuxField K) ^ (c - 1) / z * sm.prod) := by
    rw [catExcursionSeries_eq, map_mul, hD, hgf.2.2.2.1.1]
  have hD_alg : IsAlgebraic (Polynomial K) (catEndSeries K S) := by
    let _ : Algebra (Polynomial K) (TauCeti.puiseuxField K) :=
      ((puiseuxOfPowerSeries K).comp (algebraMap (Polynomial K) (PowerSeries K))).toAlgebra
    refine powerSeries_isAlgebraic_of_puiseux ?_; rw [hD]
    have hQ_alg : IsAlgebraic (Polynomial K) (singleCatEndSeries K S) := by
      rw [singleCatEndSeries_eq, ← Polynomial.coe_X]
      exact (isAlgebraic_algebraMap Polynomial.X).mul hgf.2.2.2.2.2.1
    have hQp : IsAlgebraic (Polynomial K) Qp := by
      obtain ⟨P, hPne, hPe⟩ := hQ_alg; refine ⟨P, hPne, ?_⟩
      have hmap := congrArg (puiseuxOfPowerSeries K) hPe
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at hmap; exact hmap
    exact (isAlgebraic_one.sub hQp).inv
  have hC_alg : IsAlgebraic (Polynomial (Polynomial K)) (catMeanderBivarSeries K S) := by
    rw [catMeanderBivarSeries_eq]
    exact (isAlgebraic_map_C_of_isAlgebraic hD_alg).mul hgf.2.2.2.2.2.2
  have hE_alg : IsAlgebraic (Polynomial K) (catExcursionSeries K S) := by
    rw [catExcursionSeries_eq]; exact hD_alg.mul hgf.2.2.2.2.1
  exact ⟨⟨hQne, hD⟩, hC, hE, ⟨hD_alg, hE_alg, hC_alg⟩⟩

/-- Specialization of Theorem 5 (`thm:gf_meanders_excursions`) to `K = ℂ`. -/
theorem gf_meanders_excursions_complex (S : Finset ℤ) (hmin : ∃ s ∈ S, s < 0)
    (hmax : ∃ s ∈ S, 0 < s) :
    (smallKernelRoots ℂ S (minStepDepth S)).card = minStepDepth S ∧
      (largeKernelRoots ℂ S (minStepDepth S)).card = maxStepHeight S ∧
      IsAlgebraic (Polynomial ℂ) (excursionSeries ℂ S) ∧
      IsAlgebraic (Polynomial ℂ) (meanderTotalSeries ℂ S) ∧
      IsAlgebraic (Polynomial (Polynomial ℂ)) (meanderBivarSeries ℂ S) :=
  let h := gf_meanders_excursions ℂ S hmin hmax
  ⟨h.1.1, h.1.2, h.2.2.2.2⟩

/-- Specialization of Theorem 16 (`thm:gf_catastrophes`) to `K = ℂ`. -/
theorem gf_catastrophes_complex (S : Finset ℤ) (hmin : ∃ s ∈ S, s < 0)
    (hmax : ∃ s ∈ S, 0 < s) :
    IsAlgebraic (Polynomial ℂ) (catEndSeries ℂ S) ∧
      IsAlgebraic (Polynomial ℂ) (catExcursionSeries ℂ S) ∧
      IsAlgebraic (Polynomial (Polynomial ℂ)) (catMeanderBivarSeries ℂ S) :=
  (gf_catastrophes ℂ S hmin hmax).2.2.2

end Papers.arxiv_2406_16417
