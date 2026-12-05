module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_ccc_2024_18.Defs
public import PaperLib.Combinatorics.Krawtchouk.RealPoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Krawtchouk Polynomial Bounds (Section 1.2 & Section 6)

Formalizes the Section 1.2 and Section 6 upper and lower bounds on shifted and standard binary
Krawtchouk polynomials from Derksen, Ivanov, Lee, and Viola (LIPIcs CCC 2024,
`doi:10.4230/LIPIcs.CCC.2024.18`): Fact 37, Lemma 39, Lemma 36 (with a counterexample to its
"only if" remark), Corollary 16, Proposition 17, Corollary 18, Fact 42, Lemma 41 (with
counterexamples for `2 * l > n`, `2 * i ≥ n`, and equality), Claim 40 (with counterexamples for
`2 * i ≥ n` and `2 * l > n`), and Claim 15 (with a counterexample when `2 * k > n`). All results
are proved from standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset Polynomial
open scoped BigOperators

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma krawtchoukBar_eq (n k : ℕ) (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

private lemma normKrawtchoukBar_eq (n k : ℕ) (x : Fin n → Bool) :
    normKrawtchoukBar n k x = krawtchoukBar n k x / (n.choose k : ℝ) := rfl

private lemma binEntropy2_eq (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

/-! ### Part 1: Elementary Symmetric Identities & Real-Rooted Truncation (Fact 37) -/

/-- The monic polynomial $\sum_{k=0}^n (-1)^k \binom{n}{k} s_k X^{n-k}$ associated with `s`. -/
noncomputable def attainablePoly (n : ℕ) (s : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * s k) * Polynomial.X ^ (n - k)

/-- An $(n+1)$-tuple `s : ℕ → ℝ` is attainable if $s_0 = 1$ and `attainablePoly n s` splits
completely into real linear factors (`roots.card = n`). -/
def IsAttainable (n : ℕ) (s : ℕ → ℝ) : Prop :=
  s 0 = 1 ∧ (attainablePoly n s).roots.card = n

private lemma sum_powersetCard_one {α : Type*} (s : Finset α) (y : α → ℝ) :
    ∑ T ∈ s.powersetCard 1, ∏ i ∈ T, y i = ∑ i ∈ s, y i := by
  rw [Finset.powersetCard_one, Finset.sum_map]; simp

private lemma sum_powersetCard_self {n : ℕ} (y : Fin n → ℝ) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard n, ∏ i ∈ S, y i = ∏ i : Fin n, y i := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using Finset.powersetCard_self (univ : Finset (Fin n))
  rw [h, Finset.sum_singleton]

private lemma elemSymm_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s)
    (y : α → ℝ) (k : ℕ) :
    ∑ T ∈ (insert a s).powersetCard (k + 1), ∏ i ∈ T, y i =
      (∑ T ∈ s.powersetCard (k + 1), ∏ i ∈ T, y i) +
        y a * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, y i := by
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun T hT ↦
        Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hT).1 h)
    · intro T₁ h₁ T₂ h₂ heq
      have h1 : a ∉ T₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp h₁).1 h)
      have h2 : a ∉ T₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp h₂).1 h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun S ↦ S.erase a) heq
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a U))

private lemma sq_sum_eq_sum_sq_add_two_mul_powersetCard_two {α : Type*} (s : Finset α)
    (y : α → ℝ) :
    (∑ i ∈ s, y i) ^ 2 =
      (∑ i ∈ s, y i ^ 2) + 2 * ∑ T ∈ s.powersetCard 2, ∏ i ∈ T, y i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : (∅ : Finset α).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, elemSymm_insert a s ha y 1,
      sum_powersetCard_one]
    linear_combination ih

private lemma prod_X_sub_C_eq_sum_powersetCard {α : Type*} (s : Finset α) (y : α → ℝ) :
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (y i)) =
      ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C ((-1 : ℝ) ^ k * ∑ T ∈ s.powersetCard k, ∏ i ∈ T, y i) *
          Polynomial.X ^ (s.card - k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
    set m := s.card
    set e : ℕ → ℝ := fun k ↦ ∑ T ∈ s.powersetCard k, ∏ i ∈ T, y i
    set f : ℕ → ℝ := fun k ↦ ∑ T ∈ (insert a s).powersetCard k, ∏ i ∈ T, y i
    have hmul :
        (Polynomial.X - Polynomial.C (y a)) *
            ∑ k ∈ Finset.range (m + 1),
              Polynomial.C ((-1 : ℝ) ^ k * e k) * Polynomial.X ^ (m - k) =
          (∑ k ∈ Finset.range (m + 1),
              Polynomial.C ((-1 : ℝ) ^ k * e k) * Polynomial.X ^ (m + 1 - k)) +
            ∑ k ∈ Finset.range (m + 1),
              Polynomial.C ((-1 : ℝ) ^ (k + 1) * (y a * e k)) * Polynomial.X ^ (m - k) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show m + 1 - k = (m - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ]; ring
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; simp only [C_mul, C_neg, C_1]; ring
    rw [hmul, Finset.sum_range_succ' (fun k ↦ Polynomial.C ((-1 : ℝ) ^ k * f k) *
        Polynomial.X ^ (m + 1 - k)),
      Finset.sum_range_succ' (fun k ↦ Polynomial.C ((-1 : ℝ) ^ k * e k) *
        Polynomial.X ^ (m + 1 - k)),
      Finset.sum_range_succ (fun k ↦ Polynomial.C ((-1 : ℝ) ^ (k + 1) * (y a * e k)) *
        Polynomial.X ^ (m - k)),
      Finset.sum_range_succ (fun k ↦ Polynomial.C ((-1 : ℝ) ^ (k + 1) * f (k + 1)) *
        Polynomial.X ^ (m + 1 - (k + 1)))]
    have hmid :
        ∑ k ∈ Finset.range m, Polynomial.C ((-1 : ℝ) ^ (k + 1) * f (k + 1)) *
          Polynomial.X ^ (m + 1 - (k + 1)) =
        (∑ k ∈ Finset.range m, Polynomial.C ((-1 : ℝ) ^ (k + 1) * e (k + 1)) *
          Polynomial.X ^ (m + 1 - (k + 1))) +
        ∑ k ∈ Finset.range m, Polynomial.C ((-1 : ℝ) ^ (k + 1) * (y a * e k)) *
          Polynomial.X ^ (m - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + 1 - (k + 1) = m - k by omega]
      dsimp only [f, e]; rw [elemSymm_insert a s ha y k, mul_add, C_add, add_mul]
    have hempty : s.powersetCard (m + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [hmid]; dsimp only [f, e]; rw [elemSymm_insert a s ha y m]
    simp [hempty]; ring

private lemma coeff_attainablePoly {n : ℕ} (s : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    (attainablePoly n s).coeff (n - k) = (-1 : ℝ) ^ k * (n.choose k : ℝ) * s k := by
  rw [attainablePoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j hj hjk
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [show n - k ≠ n - j by omega]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

private lemma natDegree_attainablePoly (n : ℕ) {s : ℕ → ℝ} (h0 : s 0 = 1) :
    (attainablePoly n s).natDegree = n := by
  have hle : (attainablePoly n s).natDegree ≤ n :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (Nat.sub_le n k)))
  have hc : (attainablePoly n s).coeff n = 1 := by
    simpa [h0] using coeff_attainablePoly s (Nat.zero_le n)
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)

private lemma monic_attainablePoly (n : ℕ) {s : ℕ → ℝ} (h0 : s 0 = 1) :
    (attainablePoly n s).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_attainablePoly n h0]
  simpa [h0] using coeff_attainablePoly s (Nat.zero_le n)

/-- Equivalence between `IsAttainable n s` and realizability by normalized elementary symmetric
polynomials of an `n`-tuple `y : Fin n → ℝ`. -/
theorem isAttainable_iff_exists_tuple {n : ℕ} {s : ℕ → ℝ} :
    IsAttainable n s ↔
      ∃ y : Fin n → ℝ, ∀ k ≤ n,
        (n.choose k : ℝ) * s k =
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i := by
  constructor
  · rintro ⟨h0, hroots⟩
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (monic_attainablePoly n h0) (by rw [hroots, natDegree_attainablePoly n h0])
    let l : List ℝ := (attainablePoly n s).roots.toList
    have hlen : l.length = n := by simp [l, Multiset.length_toList, hroots]
    let y : Fin n → ℝ := fun i ↦ l.get (i.cast hlen.symm)
    refine ⟨y, fun k hk ↦ ?_⟩
    have hprod : ∏ i : Fin n, (Polynomial.X - Polynomial.C (y i)) = attainablePoly n s := by
      rw [← hfac]
      have hlist : (List.ofFn (fun i : Fin n ↦ Polynomial.X - Polynomial.C (y i))).prod =
          (l.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
        congr 1; exact List.ext_get (by simp [hlen]) fun j _ _ ↦ by simp [y]
      rw [← Fin.prod_ofFn, hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [prod_X_sub_C_eq_sum_powersetCard] at hprod
    have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff (n - k)) hprod
    rw [coeff_attainablePoly s hk, Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at hcoeff
    · simp only [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one] at hcoeff
      exact mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
        (by rw [← mul_assoc]; exact hcoeff.symm)
    · intro j hj hjk
      have hjn : j ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.mem_range.mp hj
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show n - k ≠ n - j by omega]
    · intro h
      exact absurd (by simpa [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_of_le hk) h
  · rintro ⟨y, hy⟩
    refine ⟨by simpa using hy 0 (Nat.zero_le n), ?_⟩
    have hpoly : attainablePoly n s = ∏ i : Fin n, (Polynomial.X - Polynomial.C (y i)) := by
      rw [prod_X_sub_C_eq_sum_powersetCard]; simp only [Finset.card_univ, Fintype.card_fin]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [mul_assoc, hy k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hpoly, Polynomial.roots_prod _ _
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (y i)).ne_zero]
    simp [Polynomial.roots_X_sub_C]

private lemma derivative_attainablePoly {n : ℕ} (hn : 1 ≤ n) (s : ℕ → ℝ) :
    (attainablePoly n s).derivative = Polynomial.C (n : ℝ) * attainablePoly (n - 1) s := by
  rw [attainablePoly, attainablePoly, map_sum, Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self,
    pow_zero, mul_one, Polynomial.derivative_C, add_zero, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, show n - k - 1 = n - 1 - k by omega]
  have hch : (n.choose k * (n - k) : ℕ) = n * (n - 1).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn.le
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - 1)
    have hfac1 : n.factorial = n * (n - 1).factorial := by
      cases n with | zero => omega | succ m => exact Nat.factorial_succ m
    have hfac2 : (n - k).factorial = (n - k) * (n - 1 - k).factorial := by
      rw [show n - k = (n - 1 - k) + 1 by omega, Nat.factorial_succ]
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - 1 - k))) ?_
    calc (n.choose k * (n - k)) * (k.factorial * (n - 1 - k).factorial)
        = n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by ring
      _ = n.factorial := by rw [← hfac2, h1]
      _ = n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by rw [hfac1, ← h2]
      _ = (n * (n - 1).choose k) * (k.factorial * (n - 1 - k).factorial) := by ring
  have hchR : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
    exact_mod_cast hch
  simp only [← mul_assoc, ← C_mul]
  congr 2; linear_combination (-1 : ℝ) ^ k * s k * hchR

private lemma rootMultiplicity_sub_one_le_derivative {P : Polynomial ℝ} (hP' : P.derivative ≠ 0)
    (a : ℝ) : P.rootMultiplicity a - 1 ≤ P.derivative.rootMultiplicity a := by
  set k := P.rootMultiplicity a
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd P a
    have hk1 : (Polynomial.X - Polynomial.C a) ^ k =
        (Polynomial.X - Polynomial.C a) ^ (k - 1) * (Polynomial.X - Polynomial.C a) := by
      rw [← pow_succ, Nat.sub_add_cancel hkpos]
    refine (Polynomial.le_rootMultiplicity_iff hP').mpr
      ⟨Polynomial.C (k : ℝ) * Q + (Polynomial.X - Polynomial.C a) * Q.derivative, ?_⟩
    conv_lhs => rw [hQ]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, hk1]
    ring

private lemma roots_card_derivative_of_real_rooted {P : Polynomial ℝ} (hmon : P.Monic)
    (hn : 1 ≤ P.natDegree) (hroots : P.roots.card = P.natDegree) :
    P.derivative.roots.card = P.natDegree - 1 := by
  set n := P.natDegree
  have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  have hcoeff : P.derivative.coeff (n - 1) = (n : ℝ) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn,
      show P.coeff n = P.leadingCoeff from rfl, hmon.leadingCoeff, one_mul, hn_eq]
  have hP'ne : P.derivative ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact Nat.cast_ne_zero.mpr (by omega) hcoeff.symm
  have hP'deg : P.derivative.natDegree = n - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_derivative_le P)
      (by rw [hcoeff]; exact Nat.cast_ne_zero.mpr (by omega))
  have hupper : P.derivative.roots.card ≤ n - 1 := by
    rw [← hP'deg]; exact Polynomial.card_roots' P.derivative
  let S : Finset ℝ := P.roots.toFinset
  set m := S.card
  have hmpos : 1 ≤ m := by
    have hne : P.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hroots; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact Finset.one_le_card.mpr ⟨a, Multiset.mem_toFinset.mpr ha⟩
  let r : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  have hrolle : ∀ j : Fin (m - 1),
      ∃ c ∈ Set.Ioo (r ⟨j.1, by omega⟩) (r ⟨j.1 + 1, by omega⟩), P.derivative.eval c = 0 := by
    intro j
    have hlt := r.strictMono (show (⟨j.1, by omega⟩ : Fin m) < ⟨j.1 + 1, by omega⟩ by
      simp [Fin.lt_def])
    have hev : ∀ k : Fin m, P.eval (r k) = 0 := fun k ↦
      (Polynomial.mem_roots hmon.ne_zero).mp (Multiset.mem_toFinset.mp (S.orderEmbOfFin_mem rfl k))
    obtain ⟨c, hcIoo, hderiv⟩ := exists_deriv_eq_zero hlt P.continuous.continuousOn
      ((hev ⟨j.1, by omega⟩).trans (hev ⟨j.1 + 1, by omega⟩).symm)
    exact ⟨c, hcIoo, by rwa [Polynomial.deriv] at hderiv⟩
  choose c hcIoo hcroot using hrolle
  let C : Finset ℝ := Finset.univ.image c
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ heq; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h2 := r.monotone (show (⟨j₁.1 + 1, by omega⟩ : Fin m) ≤ ⟨j₂.1, by omega⟩ by
        simp [Fin.le_def]; omega)
      linarith [(hcIoo j₁).2, (hcIoo j₂).1]
    · have h2 := r.monotone (show (⟨j₂.1 + 1, by omega⟩ : Fin m) ≤ ⟨j₁.1, by omega⟩ by
        simp [Fin.le_def]; omega)
      linarith [(hcIoo j₂).2, (hcIoo j₁).1]
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]; intro x hxS hxC
    rcases Finset.mem_image.mp hxC with ⟨j, _, rfl⟩
    have hmem : c j ∈ Set.range r := by rw [S.range_orderEmbOfFin rfl]; exact hxS
    rcases hmem with ⟨i, hi⟩
    have h1 : r ⟨j.1, by omega⟩ < r i := by rw [hi]; exact (hcIoo j).1
    have h2 : r i < r ⟨j.1 + 1, by omega⟩ := by rw [hi]; exact (hcIoo j).2
    have hi1 : j.1 < i.1 := r.strictMono.lt_iff_lt.mp h1
    have hi2 : i.1 < j.1 + 1 := r.strictMono.lt_iff_lt.mp h2
    omega
  have hsum_all : ∑ a ∈ S ∪ C, Multiset.count a P.derivative.roots ≤ P.derivative.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq P.derivative.roots]
    calc ∑ a ∈ S ∪ C, Multiset.count a P.derivative.roots
        = ∑ a ∈ (S ∪ C) ∩ P.derivative.roots.toFinset, Multiset.count a P.derivative.roots := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun a ha hnot ↦
            Multiset.count_eq_zero.mpr fun h ↦
              hnot (Finset.mem_inter.mpr ⟨ha, Multiset.mem_toFinset.mpr h⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsumS : n - m ≤ ∑ a ∈ S, Multiset.count a P.derivative.roots := by
    have hPsum : ∑ a ∈ S, P.rootMultiplicity a = n := by
      rw [← hroots, ← Multiset.toFinset_sum_count_eq P.roots]
      exact Finset.sum_congr rfl fun a _ ↦ (Polynomial.count_roots P).symm
    have hsub : (∑ a ∈ S, (P.rootMultiplicity a - 1)) + m = ∑ a ∈ S, P.rootMultiplicity a := by
      rw [show m = ∑ _a ∈ S, (1 : ℕ) by simp [m], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ Nat.sub_add_cancel <| by
        rw [← Polynomial.count_roots P]
        exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp ha)
    have hleS : ∑ a ∈ S, (P.rootMultiplicity a - 1) ≤
        ∑ a ∈ S, Multiset.count a P.derivative.roots :=
      Finset.sum_le_sum fun a _ ↦ by
        rw [Polynomial.count_roots]; exact rootMultiplicity_sub_one_le_derivative hP'ne a
    omega
  have hsumC : m - 1 ≤ ∑ a ∈ C, Multiset.count a P.derivative.roots := by
    have hCcard : C.card = m - 1 := by
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    calc m - 1 = ∑ _a ∈ C, (1 : ℕ) := by simp [hCcard]
      _ ≤ ∑ a ∈ C, Multiset.count a P.derivative.roots := Finset.sum_le_sum fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
          exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hP'ne).mpr (hcroot j))
  rw [Finset.sum_union hdisj] at hsum_all
  have hmn : m ≤ n := by rw [← hroots]; exact Multiset.toFinset_card_le P.roots
  omega

/-- **Fact 37 (Truncation)**: If `(s 0, ..., s n)` is attainable and `1 ≤ l ≤ n`, then
`(s 0, ..., s l)` is attainable. -/
theorem attainable_truncate {n l : ℕ} {s : ℕ → ℝ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (h : IsAttainable n s) : IsAttainable l s := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hln with rfl | hlt
    · exact h
    · refine ih (Nat.le_of_lt_succ hlt) ⟨h.1, ?_⟩
      have hdeg := natDegree_attainablePoly (m + 1) h.1
      have hderiv := roots_card_derivative_of_real_rooted (monic_attainablePoly (m + 1) h.1)
        (by omega) (by rw [h.2, hdeg])
      rwa [hdeg, Nat.add_sub_cancel, derivative_attainablePoly (by omega), Nat.add_sub_cancel,
        Polynomial.roots_C_mul _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))] at hderiv

/-! ### Part 2: Lemma 39, Lemma 36, and Corollary 16 -/

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∏ i ∈ s, f i ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma choose_two_cast {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hn] at hcast
  exact hcast

/-- **Lemma 39**: For an attainable tuple `s` and `1 ≤ l ≤ n`,
$|s_l|^{2/l} \le (l - 1)(s_1^2 - s_2) + s_1^2$. -/
theorem attainable_bound {n l : ℕ} {s : ℕ → ℝ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (h : IsAttainable n s) :
    |s l| ^ (2 / (l : ℝ)) ≤ ((l : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2 := by
  rcases eq_or_lt_of_le hl1 with rfl | hl2
  · simp [sq_abs]
  · obtain ⟨y, hy⟩ := isAttainable_iff_exists_tuple.mp (attainable_truncate hl1 hln h)
    have hlpos : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsl : s l = ∏ i : Fin l, y i := by
      have := hy l le_rfl; rwa [Nat.choose_self, Nat.cast_one, one_mul,
        sum_powersetCard_self] at this
    have hs1 : (l : ℝ) * s 1 = ∑ i : Fin l, y i := by
      have := hy 1 hl1; rwa [Nat.choose_one_right, sum_powersetCard_one] at this
    have hs2 := hy 2 hl2
    have hch2 := choose_two_cast hl1
    have hnewton := sq_sum_eq_sum_sq_add_two_mul_powersetCard_two (univ : Finset (Fin l)) y
    have hsum_sq :
        (∑ i : Fin l, y i ^ 2) / (l : ℝ) = ((l : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2 := by
      rw [← hs1] at hnewton
      have hsq : ∑ i : Fin l, y i ^ 2 = ((l : ℝ) * s 1) ^ 2 - (l : ℝ) * ((l : ℝ) - 1) * s 2 := by
        linear_combination -hnewton + 2 * hs2 - hch2 * s 2
      rw [hsq]; field_simp [hlpos]; ring
    have hamgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin l))
      (fun _ ↦ (l : ℝ)⁻¹) (fun i ↦ y i ^ 2) (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg l))
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hlpos])
      (fun i _ ↦ sq_nonneg (y i))
    rw [prod_rpow_eq _ _ _ (fun i _ ↦ sq_nonneg (y i)), Finset.prod_pow, ← hsl, ← sq_abs,
      ← Real.rpow_natCast |s l| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, ← div_eq_mul_inv,
      ← Finset.mul_sum, ← div_eq_inv_mul, hsum_sq] at hamgm
    exact hamgm

/-- **Lemma 39 (power form)**: For an attainable tuple `s` and `1 ≤ l ≤ n`,
$|s_l|^2 \le ((l - 1)(s_1^2 - s_2) + s_1^2)^l$. -/
theorem attainable_bound_sq {n l : ℕ} {s : ℕ → ℝ} (hl1 : 1 ≤ l) (hln : l ≤ n)
    (h : IsAttainable n s) :
    |s l| ^ 2 ≤ (((l : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2) ^ l := by
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) (attainable_bound hl1 hln h) l
  rwa [← Real.rpow_natCast _ l, ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (l : ℝ) ≠ 0), Real.rpow_two] at hpow

/-- **Lemma 36** (`2 ≤ n`): Upper bound on elementary symmetric polynomials of real tuples. -/
theorem elemSymm_abs_le {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n) (y : Fin n → ℝ) :
    |∑ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ i ∈ S, y i| ≤
      (n.choose l : ℝ) *
        ((((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / (n : ℝ)) +
          (1 - ((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
          ((l : ℝ) / 2) := by
  let s : ℕ → ℝ := fun k ↦
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i) / (n.choose k : ℝ)
  have hatt : IsAttainable n s := isAttainable_iff_exists_tuple.mpr ⟨y, fun k hk ↦ by
    have hch : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    simp [s, mul_div_cancel₀ _ hch]⟩
  have hbd := attainable_bound_sq hl1 hln hatt
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hs1 : s 1 = (∑ i : Fin n, y i) / (n : ℝ) := by
    simp only [s, Nat.choose_one_right, sum_powersetCard_one]
  have hnewton := sq_sum_eq_sum_sq_add_two_mul_powersetCard_two (univ : Finset (Fin n)) y
  have hs2 : s 2 = ((∑ i : Fin n, y i) ^ 2 - ∑ i : Fin n, y i ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have hch2 := choose_two_cast (by omega : 1 ≤ n)
    have hch2ne : ((n.choose 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
    simp only [s]; field_simp [hch2ne, hn0, hn1]
    linear_combination (n.choose 2 : ℝ) * (-hnewton) -
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard 2, ∏ i ∈ T, y i) * hch2
  set B := (((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / (n : ℝ)) +
    (1 - ((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)
  have hbase : ((l : ℝ) - 1) * (s 1 ^ 2 - s 2) + s 1 ^ 2 = B := by
    dsimp only [B]; rw [hs1, hs2]; field_simp [hn0, hn1]; ring
  rw [hbase] at hbd
  have hBnn : 0 ≤ B := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    have h1 : 0 ≤ ((l : ℝ) - 1) / ((n : ℝ) - 1) :=
      div_nonneg (by linarith [show (1 : ℝ) ≤ l by exact_mod_cast hl1]) hn1_pos.le
    have h2 : ((l : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 :=
      (div_le_one hn1_pos).mpr (sub_le_sub_right (by exact_mod_cast hln) 1)
    exact add_nonneg
      (mul_nonneg h1 (div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg n)))
      (mul_nonneg (sub_nonneg.mpr h2) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hsl_abs : |s l| ≤ B ^ ((l : ℝ) / 2) := by
    have hsqrt := Real.sqrt_le_sqrt hbd
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast B l,
      ← Real.rpow_mul hBnn, show (l : ℝ) * (1 / 2) = (l : ℝ) / 2 by ring] at hsqrt
    exact hsqrt
  have hch_pos : 0 < (n.choose l : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have hsl_eq : |∑ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ i ∈ S, y i| =
      (n.choose l : ℝ) * |s l| := by
    simp only [s, abs_div, abs_of_pos hch_pos, mul_div_cancel₀ _ hch_pos.ne']
  rw [hsl_eq]; exact mul_le_mul_of_nonneg_left hsl_abs hch_pos.le

/-- **Lemma 36** (`n = 1, l = 1`): Base case of the elementary symmetric bound for a 1-tuple. -/
theorem elemSymm_abs_le_one (y : Fin 1 → ℝ) :
    |∑ S ∈ (univ : Finset (Fin 1)).powersetCard 1, ∏ i ∈ S, y i| ≤
      (Nat.choose 1 1 : ℝ) * ((∑ i : Fin 1, y i) ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [sum_powersetCard_one]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, le_refl]

/-- **Lemma 36** (sufficient equality condition): Equality holds if `y` is constant or `l = 1`. -/
theorem elemSymm_abs_eq_of_const_or_one {n l : ℕ} (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (y : Fin n → ℝ) (h : (∀ i j : Fin n, y i = y j) ∨ l = 1) :
    |∑ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ i ∈ S, y i| =
      (n.choose l : ℝ) *
        ((((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / (n : ℝ)) +
          (1 - ((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
          ((l : ℝ) / 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases h with hconst | rfl
  · let c : ℝ := y ⟨0, by omega⟩
    have hy : ∀ i : Fin n, y i = c := fun i ↦ hconst i ⟨0, by omega⟩
    simp_rw [hy]
    have hprod : ∑ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ _i ∈ S, c =
        (n.choose l : ℝ) * c ^ l := by
      have ht : ∀ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ _i ∈ S, c = c ^ l :=
        fun S hS ↦ by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hprod, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    congr 1
    have hbase :
        (((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ _i : Fin n, c ^ 2) / (n : ℝ)) +
          (1 - ((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ _i : Fin n, c) ^ 2 / (n : ℝ) ^ 2) =
          c ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnpos.ne']; ring
    rw [hbase, ← sq_abs, ← Real.rpow_natCast |c| 2, ← Real.rpow_mul (abs_nonneg _),
      Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  · simp only [Nat.cast_one, sub_self, zero_div, zero_mul, sub_zero, zero_add, one_mul,
      Nat.choose_one_right, sum_powersetCard_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hnpos,
      mul_div_cancel₀ _ hnpos.ne']

/-- Counterexample to the "only if" remark in Lemma 36: at `n = 2, l = 2, y = ![1, -1]`,
equality holds even though `y 0 ≠ y 1` and `l ≠ 1`. -/
theorem not_elemSymm_equality_only_if :
    ∃ (n l : ℕ) (y : Fin n → ℝ), 2 ≤ n ∧ 1 ≤ l ∧ l ≤ n ∧
      |∑ S ∈ (univ : Finset (Fin n)).powersetCard l, ∏ i ∈ S, y i| =
        (n.choose l : ℝ) *
          ((((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i ^ 2) / (n : ℝ)) +
            (1 - ((l : ℝ) - 1) / ((n : ℝ) - 1)) * ((∑ i : Fin n, y i) ^ 2 / (n : ℝ) ^ 2)) ^
            ((l : ℝ) / 2) ∧
      (∃ i j : Fin n, y i ≠ y j) ∧ l ≠ 1 := by
  refine ⟨2, 2, ![1, -1], le_rfl, by omega, le_rfl, ?_, ⟨0, 1, by norm_num⟩, by omega⟩
  rw [sum_powersetCard_self]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]
  norm_num

/-- **Corollary 16** (normalized): For every `1 ≤ k ≤ n` and `x : Fin n → Bool`,
$|N\bar{K}(k, 1^\top x)| \le (k / n + (1^\top x)^2 / n^2)^{k / 2}$. -/
theorem abs_normKrawtchoukBar_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    |normKrawtchoukBar n k x| ≤
      ((k : ℝ) / (n : ℝ) + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((k : ℝ) / 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · obtain rfl : k = 1 := by omega
    rw [normKrawtchoukBar_eq, krawtchoukBar_eq]
    simp only [Nat.choose_self, Nat.cast_one, div_one, one_pow, chi_eq_prod_signVal,
      sum_powersetCard_one]
    change |signSum x| ≤ (1 + (signSum x) ^ 2) ^ ((1 : ℝ) / 2)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  · let y : Fin n → ℝ := fun i ↦ signVal (x i)
    have hkraw : krawtchoukBar n k x =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, y i :=
      Finset.sum_congr rfl fun S _ ↦ chi_eq_prod_signVal S x
    have hlem := elemSymm_abs_le hn2 hk1 hkn y
    have hysq : ∑ i : Fin n, y i ^ 2 = (n : ℝ) := by
      simp [show ∀ i : Fin n, y i ^ 2 = 1 from fun i ↦ by cases x i <;> simp [y, signVal]]
    rw [← hkraw, hysq, show ∑ i : Fin n, y i = signSum x from rfl, div_self hnpos.ne', mul_one]
      at hlem
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    have hf_nn : 0 ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) :=
      div_nonneg (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]) hn1_pos.le
    have hf_le1 : ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 :=
      (div_le_one hn1_pos).mpr (sub_le_sub_right (by exact_mod_cast hkn) 1)
    have hf_le : ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hn1_pos hnpos]
      nlinarith [show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast hkn]
    have hbase_nn : 0 ≤ ((k : ℝ) - 1) / ((n : ℝ) - 1) +
        (1 - ((k : ℝ) - 1) / ((n : ℝ) - 1)) * ((signSum x) ^ 2 / (n : ℝ) ^ 2) :=
      add_nonneg hf_nn (mul_nonneg (sub_nonneg.mpr hf_le1) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hbase_le :
        ((k : ℝ) - 1) / ((n : ℝ) - 1) +
          (1 - ((k : ℝ) - 1) / ((n : ℝ) - 1)) * ((signSum x) ^ 2 / (n : ℝ) ^ 2) ≤
        (k : ℝ) / (n : ℝ) + (signSum x) ^ 2 / (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show 1 - ((k : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 by linarith)
        (div_nonneg (sq_nonneg (signSum x)) (sq_nonneg (n : ℝ)))
      linarith
    have hpow := Real.rpow_le_rpow hbase_nn hbase_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    rw [normKrawtchoukBar_eq]
    rw [abs_div, abs_of_pos hch_pos, div_le_iff₀ hch_pos, mul_comm]
    exact hlem.trans (mul_le_mul_of_nonneg_left hpow hch_pos.le)

/-- **Corollary 16** (unnormalized): For every `1 ≤ k ≤ n` and `x : Fin n → Bool`,
$|\bar{K}(k, 1^\top x)| \le \binom{n}{k} (k / n + (1^\top x)^2 / n^2)^{k / 2}$. -/
theorem abs_krawtchoukBar_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    |krawtchoukBar n k x| ≤
      (n.choose k : ℝ) *
        ((k : ℝ) / (n : ℝ) + (signSum x) ^ 2 / (n : ℝ) ^ 2) ^ ((k : ℝ) / 2) := by
  have hch_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h := abs_normKrawtchoukBar_le hk1 hkn x
  rw [normKrawtchoukBar_eq] at h
  rw [abs_div, abs_of_pos hch_pos, div_le_iff₀ hch_pos] at h
  linarith

/-! ### Part 3: Entropy Bounds on Krawtchouk Polynomials (Proposition 17 & Corollary 18) -/

private lemma binEntropy2_le_one (p : ℝ) : binEntropy2 p ≤ 1 :=
  (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

private lemma two_rpow_neg_mul_binEntropy2 {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (2 : ℝ) ^ (-((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ)))) =
      ((m : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) / (n : ℝ)) ^ (n - m) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
  · simp [binEntropy2_eq, Real.binEntropy_zero]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · simp [binEntropy2_eq, div_self hnpos.ne', Real.binEntropy_one]
    · have hp : 0 < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hmpos) hnpos
      have h1p : 0 < 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hmn
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp :
          Real.log 2 * -((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ))) =
            (m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)) +
              ((n - m : ℕ) : ℝ) * Real.log (1 - (m : ℝ) / (n : ℝ)) := by
        rw [binEntropy2_eq]
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog]
        rw [Nat.cast_sub hm]; field_simp [hlog2, hnpos.ne']; ring
      rw [hexp, Real.exp_add, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos hp m), Real.exp_log (pow_pos h1p (n - m))]

private lemma complex_krawtchouk_genFun {n : ℕ} (x : Fin n → Bool) (z : ℂ) :
    (1 + z) ^ (n - hammingWeight x) * (1 - z) ^ hammingWeight x =
      ∑ l ∈ Finset.range (n + 1), (krawtchoukBar n l x : ℂ) * z ^ l := by
  have hw : hammingWeight x ≤ n := by
    calc hammingWeight x ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hgen := Krawtchouk.genFun_eq_sum (1 : ℂ) 1 1 z hw
  rw [Krawtchouk.genFun_def] at hgen
  simp only [one_mul, mul_one] at hgen
  rw [hgen]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hkbar : krawtchoukBar n l x = Krawtchouk.coeff (1 : ℝ) 1 1 l (hammingWeight x) n := by
    rw [krawtchoukBar_eq_choose_mul_realEval, Krawtchouk.realEval_eq_coeff hw, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'), one_mul]
  have hmap := Krawtchouk.map_coeff Complex.ofRealHom 1 1 1 l (hammingWeight x) n
  simp only [map_one] at hmap
  rw [hkbar, mul_comm]
  exact (congrArg (· * z ^ l) hmap).symm

private lemma integral_circle_pow (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I m, sub_self, zero_div]

private lemma intervalIntegral_sum_range {m : ℕ} (f : ℕ → ℝ → ℂ)
    (hf : ∀ i < m, Continuous (f i)) :
    ∫ θ in (0 : ℝ)..1, ∑ i ∈ Finset.range m, f i θ =
      ∑ i ∈ Finset.range m, ∫ θ in (0 : ℝ)..1, f i θ := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    have hcont : Continuous (fun θ ↦ ∑ i ∈ Finset.range k, f i θ) := by
      have : ∀ i ∈ Finset.range k, Continuous (f i) :=
        fun i hi ↦ hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
      fun_prop
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable 0 1)
      ((hf k (Nat.lt_succ_self k)).intervalIntegrable 0 1),
      ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]

/-- **Proposition 17**: For `0 < n`, `k ≤ n`, and `x : Fin n → Bool`,
$|\bar{K}(k, 1^\top x)| \le 2^{\frac{n}{2}(1 + H(k/n) - H(\mathrm{wt}(x)/n))}$. -/
theorem abs_krawtchoukBar_le_binEntropy2 {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (x : Fin n → Bool) :
    |krawtchoukBar n k x| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) *
        (1 + binEntropy2 ((k : ℝ) / (n : ℝ)) - binEntropy2 ((hammingWeight x : ℝ) / (n : ℝ)))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set w := hammingWeight x
  have hw : w ≤ n := by
    calc w ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · rw [krawtchoukBar_eq_choose_mul_realEval, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Krawtchouk.realEval_zero, abs_one, Nat.cast_zero, zero_div,
      show binEntropy2 0 = 0 by simp [binEntropy2_eq, Real.binEntropy_zero], add_zero]
    exact Real.one_le_rpow (by norm_num)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (binEntropy2_le_one _)))
  · rcases eq_or_lt_of_le hkn with rfl | hklt
    · rw [krawtchoukBar_eq_choose_mul_realEval, Nat.choose_self, Nat.cast_one, one_mul,
        Krawtchouk.realEval_symm le_rfl hw, Krawtchouk.realEval_at_nat_len hw, abs_pow, abs_neg,
        abs_one, one_pow, div_self hnpos.ne',
        show binEntropy2 1 = 0 by simp [binEntropy2_eq, Real.binEntropy_one], add_zero]
      exact Real.one_le_rpow (by norm_num)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (binEntropy2_le_one _)))
    · set β : ℝ := (k : ℝ) / (n : ℝ)
      set α : ℝ := (w : ℝ) / (n : ℝ)
      have hβ0 : 0 < β := div_pos (Nat.cast_pos.mpr hkpos) hnpos
      have hβ1 : 0 < 1 - β := by rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hklt
      set r : ℝ := Real.sqrt (β / (1 - β))
      have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos hβ0 hβ1)
      have hr2 : r ^ 2 = β / (1 - β) := Real.sq_sqrt (div_nonneg hβ0.le hβ1.le)
      let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
      let p : ℝ → ℂ := fun θ ↦ (1 + z θ) ^ (n - w) * (1 - z θ) ^ w / (z θ) ^ k
      have hz_norm : ∀ θ : ℝ, ‖z θ‖ = r := fun θ ↦ by
        simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        rw [Complex.norm_exp, show (2 * Real.pi * Complex.I * (θ : ℂ)).re = 0 by simp,
          Real.exp_zero, mul_one]
      have hint : ∫ θ in (0 : ℝ)..1, p θ = (krawtchoukBar n k x : ℂ) := by
        have hpeq : ∀ θ : ℝ, p θ = ∑ l ∈ Finset.range (n + 1),
            ((krawtchoukBar n l x : ℂ) * ((r : ℂ) ^ l / (r : ℂ) ^ k)) *
              Complex.exp (2 * Real.pi * Complex.I * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          intro θ; dsimp only [p]; rw [complex_krawtchouk_genFun x (z θ), Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hpow : (z θ) ^ l / (z θ) ^ k = ((r : ℂ) ^ l / (r : ℂ) ^ k) *
              Complex.exp (2 * Real.pi * Complex.I * (((l : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            simp only [z, mul_pow, ← Complex.exp_nat_mul]
            rw [mul_div_mul_comm, ← Complex.exp_sub]; congr 2; push_cast; ring
          rw [mul_div_assoc, hpow, ← mul_assoc]
        simp_rw [hpeq]
        rw [intervalIntegral_sum_range _ fun l _ ↦ by fun_prop, Finset.sum_eq_single k]
        · rw [intervalIntegral.integral_const_mul, sub_self, integral_circle_pow]
          simp [div_self (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hrpos.ne'))]
        · intro l _ hlk
          rw [intervalIntegral.integral_const_mul, integral_circle_pow]
          simp [show (l : ℤ) - (k : ℤ) ≠ 0 by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) h
      set M : ℝ := (2 : ℝ) ^ (((n : ℝ) / 2) * (1 + binEntropy2 β - binEntropy2 α))
      have hM_nn : 0 ≤ M := Real.rpow_nonneg (by norm_num) _
      have hbound : ∀ θ : ℝ, ‖p θ‖ ≤ M := by
        intro θ
        set a : ℝ := ‖1 + z θ‖ ^ 2
        set b : ℝ := ‖1 - z θ‖ ^ 2
        have hpar : a + b = 2 / (1 - β) := by
          have h1 : a = 1 + 2 * (z θ).re + ‖z θ‖ ^ 2 := by
            dsimp only [a]; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm,
              Complex.normSq_apply]; simp; ring
          have h2 : b = 1 - 2 * (z θ).re + ‖z θ‖ ^ 2 := by
            dsimp only [b]; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm,
              Complex.normSq_apply]; simp; ring
          rw [h1, h2, hz_norm θ, hr2]; field_simp [hβ1.ne']; ring
        have hprod_le : a ^ (n - w) * b ^ w ≤ (1 - α) ^ (n - w) * α ^ w * (a + b) ^ n := by
          rcases eq_or_lt_of_le (Nat.zero_le w) with hw0 | hwpos
          · rw [← hw0]; simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, zero_div, sub_zero,
              one_pow, mul_one, one_mul, α, ← hw0]
            exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg ‖1 - z θ‖]) n
          · rcases eq_or_lt_of_le hw with hwn | hwlt
            · rw [hwn]; simp only [Nat.sub_self, pow_zero, div_self hnpos.ne', sub_self, one_pow,
                one_mul, α, hwn]
              exact pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg ‖1 + z θ‖]) n
            · have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hwpos) hnpos
              have hα1 : 0 < 1 - α := by rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hwlt
              have ham := Real.geom_mean_le_arith_mean2_weighted hα1.le hα0.le
                (div_nonneg (sq_nonneg ‖1 + z θ‖) hα1.le)
                (div_nonneg (sq_nonneg ‖1 - z θ‖) hα0.le) (sub_add_cancel 1 α)
              rw [mul_div_cancel₀ _ hα1.ne', mul_div_cancel₀ _ hα0.ne'] at ham
              have hpow := pow_le_pow_left₀ (by positivity) ham n
              rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 - α)) n, ← Real.rpow_natCast (_ ^ α) n,
                ← Real.rpow_mul (div_nonneg (sq_nonneg ‖1 + z θ‖) hα1.le),
                ← Real.rpow_mul (div_nonneg (sq_nonneg ‖1 - z θ‖) hα0.le),
                show (1 - α) * (n : ℝ) = ((n - w : ℕ) : ℝ) by
                  rw [Nat.cast_sub hw]; dsimp only [α]; field_simp [hnpos.ne'],
                show α * (n : ℝ) = (w : ℝ) by dsimp only [α]; field_simp [hnpos.ne'],
                Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, div_mul_div_comm,
                div_le_iff₀ (mul_pos (pow_pos hα1 _) (pow_pos hα0 _))] at hpow
              linarith
        have hp_sq : ‖p θ‖ ^ 2 = a ^ (n - w) * b ^ w / (r ^ 2) ^ k := by
          dsimp only [p, a, b]
          rw [norm_div, norm_mul, norm_pow, norm_pow, norm_pow, hz_norm θ, div_pow, mul_pow,
            ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (n - w) 2, mul_comm w 2, mul_comm k 2,
            pow_mul, pow_mul, pow_mul]
        have hM_sq : M ^ 2 =
            (2 : ℝ) ^ n * ((1 - α) ^ (n - w) * α ^ w) / ((1 - β) ^ (n - k) * β ^ k) := by
          dsimp only [M]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
            show ((n : ℝ) / 2) * (1 + binEntropy2 β - binEntropy2 α) * 2 =
              (n : ℝ) + (-((n : ℝ) * binEntropy2 α)) - (-((n : ℝ) * binEntropy2 β)) by ring,
            Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
            two_rpow_neg_mul_binEntropy2 hn hw, two_rpow_neg_mul_binEntropy2 hn hkn,
            mul_comm (α ^ w), mul_comm (β ^ k)]
        have hsq_le : ‖p θ‖ ^ 2 ≤ M ^ 2 := by
          rw [hp_sq, hM_sq]
          calc a ^ (n - w) * b ^ w / (r ^ 2) ^ k
              ≤ (1 - α) ^ (n - w) * α ^ w * (a + b) ^ n / (r ^ 2) ^ k :=
                div_le_div_of_nonneg_right hprod_le (by positivity)
            _ = (2 : ℝ) ^ n * ((1 - α) ^ (n - w) * α ^ w) / ((1 - β) ^ (n - k) * β ^ k) := by
                rw [hpar, hr2, div_pow, div_pow,
                  show (1 - β) ^ n = (1 - β) ^ (n - k) * (1 - β) ^ k by
                    rw [← pow_add, Nat.sub_add_cancel hkn]]
                field_simp [hβ0.ne', hβ1.ne']
                rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hβ1.ne']
        nlinarith [norm_nonneg (p θ), hM_nn]
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := p) (C := M) (fun θ _ ↦ hbound θ)
      rw [hint, Complex.norm_real, Real.norm_eq_abs] at hnorm_int
      simpa using hnorm_int

/-- **Proposition 17** (`log₂` form): When $\bar{K}(k, 1^\top x) \ne 0$,
$\log_2 |\bar{K}(k, 1^\top x)| \le \frac{n}{2}(1 + H(k/n) - H(\mathrm{wt}(x)/n))$. -/
theorem logb_abs_krawtchoukBar_le_binEntropy2 {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (x : Fin n → Bool) (hne : krawtchoukBar n k x ≠ 0) :
    Real.logb 2 |krawtchoukBar n k x| ≤
      ((n : ℝ) / 2) *
        (1 + binEntropy2 ((k : ℝ) / (n : ℝ)) - binEntropy2 ((hammingWeight x : ℝ) / (n : ℝ))) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (abs_pos.mpr hne)
    (abs_krawtchoukBar_le_binEntropy2 hn hkn x)
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

/-- Quadratic lower bound on base-2 binary entropy near `1 / 2`: for `|γ| ≤ 1 / 2`,
$H(1/2 + \gamma) \ge 1 - 4\gamma^2$. -/
theorem binEntropy2_half_add_ge {γ : ℝ} (hγ : |γ| ≤ 1 / 2) :
    1 - 4 * γ ^ 2 ≤ binEntropy2 (1 / 2 + γ) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Real.log 2 * (1 - 4 * t ^ 2) ≤ Real.binEntropy (1 / 2 + t) by
    rw [binEntropy2_eq]
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), mul_comm]
    rcases le_total 0 γ with h0 | h0
    · exact hnonneg γ h0 (le_of_abs_le hγ)
    · rw [← Real.binEntropy_one_sub, show 1 - (1 / 2 + γ) = 1 / 2 + (-γ) by ring,
        show 1 - 4 * γ ^ 2 = 1 - 4 * (-γ) ^ 2 by ring]
      exact hnonneg (-γ) (neg_nonneg.mpr h0) (by linarith [neg_le_of_abs_le hγ])
  intro t ht0 ht12
  let g : ℝ → ℝ := fun u ↦ Real.binEntropy (1 / 2 + u) - Real.log 2 * (1 - 4 * u ^ 2)
  let gp : ℝ → ℝ := fun u ↦ Real.log (1 / 2 - u) - Real.log (1 / 2 + u) + 8 * Real.log 2 * u
  rw [← sub_nonneg]; change 0 ≤ g t
  have hg0 : g 0 = 0 := by simp [g]
  have hg12 : g (1 / 2) = 0 := by dsimp only [g]; norm_num [Real.binEntropy_one]
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · rw [hg0]
  rcases eq_or_lt_of_le ht12 with rfl | ht12'
  · rw [hg12]
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hgp_deriv : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g (gp u) u := by
    intro u hu
    have hbin : HasDerivAt (fun x : ℝ ↦ Real.binEntropy (1 / 2 + x))
        ((Real.log (1 - (1 / 2 + u)) - Real.log (1 / 2 + u)) * 1) u :=
      (Real.hasDerivAt_binEntropy (by linarith [hu.1] : 1 / 2 + u ≠ 0)
        (by linarith [hu.2] : 1 / 2 + u ≠ 1)).comp u ((hasDerivAt_id u).const_add (1 / 2))
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.log 2 * (1 - 4 * x ^ 2)) (-(8 * Real.log 2 * u)) u := by
      convert (((hasDerivAt_pow 2 u).const_mul 4).const_sub 1).const_mul (Real.log 2) using 1
      simp; ring
    convert hbin.sub h3 using 1
    dsimp only [gp]; rw [show 1 - (1 / 2 + u) = 1 / 2 - u by ring]; ring
  have hgp_deriv2 : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt gp (8 * Real.log 2 - 4 / (1 - 4 * u ^ 2)) u := by
    intro u hu
    have h1 : 1 / 2 - u ≠ 0 := by linarith [hu.2]
    have h2 : 1 / 2 + u ≠ 0 := by linarith [hu.1]
    have hd1 : HasDerivAt (fun x ↦ Real.log (1 / 2 - x)) (-(1 / 2 - u)⁻¹) u := by
      convert ((hasDerivAt_id' u).const_sub (1 / 2 : ℝ)).log h1 using 1; ring
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 / 2 + x)) ((1 / 2 + u)⁻¹) u := by
      convert ((hasDerivAt_id' u).const_add (1 / 2 : ℝ)).log h2 using 1; ring
    have hd3 : HasDerivAt (fun x ↦ 8 * Real.log 2 * x) (8 * Real.log 2) u := by
      simpa using (hasDerivAt_id u).const_mul (8 * Real.log 2)
    convert (hd1.sub hd2).add hd3 using 1
    have h1' : 1 - 2 * u ≠ 0 := by linarith [hu.2]
    have h2' : 1 + 2 * u ≠ 0 := by linarith [hu.1]
    rw [show 1 / 2 - u = (1 - 2 * u) / 2 by ring, show 1 / 2 + u = (1 + 2 * u) / 2 by ring,
      show 1 - 4 * u ^ 2 = (1 - 2 * u) * (1 + 2 * u) by ring]
    field_simp [h1', h2']; ring
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set t₀ : ℝ := Real.sqrt ((1 - 1 / (2 * Real.log 2)) / 4)
  have hfrac_lt1 : 1 / (2 * Real.log 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h4t0 : 4 * t₀ ^ 2 = 1 - 1 / (2 * Real.log 2) := by rw [Real.sq_sqrt (by linarith)]; ring
  have ht0_pos : 0 < t₀ := Real.sqrt_pos.mpr (by linarith)
  have ht0_lt : t₀ < 1 / 2 := by
    have : 0 < 1 / (2 * Real.log 2) := by positivity
    nlinarith [ht0_pos]
  have hsimp8 : 8 * Real.log 2 * (1 / (2 * Real.log 2)) = 4 := by
    field_simp [(by linarith : Real.log 2 ≠ 0)]; ring
  have hgp_mono : MonotoneOn gp (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
      (fun u hu ↦ (hgp_deriv2 u ⟨by linarith [hu.1],
        by linarith [hu.2]⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hgp_deriv2 u ⟨by linarith [hu.1],
          by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hgp_deriv2 u ⟨by linarith [hu.1], by linarith [hu.2]⟩).deriv, sub_nonneg,
      div_le_iff₀ (by nlinarith [hu.1, hu.2, ht0_lt] : 0 < 1 - 4 * u ^ 2)]
    have := mul_le_mul_of_nonneg_left
      (show 1 / (2 * Real.log 2) ≤ 1 - 4 * u ^ 2 by nlinarith [hu.1, hu.2])
      (by linarith : (0 : ℝ) ≤ 8 * Real.log 2)
    linarith
  have hgp_anti : AntitoneOn gp (Set.Ico t₀ (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico t₀ (1 / 2))
      (fun u hu ↦ (hgp_deriv2 u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ico] at hu
        exact (hgp_deriv2 u ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Ico] at hu
    rw [(hgp_deriv2 u ⟨by linarith [hu.1], hu.2⟩).deriv, sub_nonpos,
      le_div_iff₀ (by nlinarith [hu.1, hu.2, ht0_pos] : 0 < 1 - 4 * u ^ 2)]
    have := mul_le_mul_of_nonneg_left
      (show 1 - 4 * u ^ 2 ≤ 1 / (2 * Real.log 2) by nlinarith [hu.1, ht0_pos])
      (by linarith : (0 : ℝ) ≤ 8 * Real.log 2)
    linarith
  have hg_mono : MonotoneOn g (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hg_cont.continuousOn
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact (hgp_deriv u ⟨by linarith [hu.1],
          by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hgp_deriv u ⟨by linarith [hu.1], by linarith [hu.2]⟩).deriv, ← show gp 0 = 0 by simp [gp]]
    exact hgp_mono ⟨le_rfl, ht0_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
  rcases le_or_gt t t₀ with htt0 | ht0t
  · rw [← hg0]; exact hg_mono ⟨le_rfl, ht0_pos.le⟩ ⟨ht0, htt0⟩ ht0
  · by_contra hneg; push Not at hneg
    have hgt0 : 0 ≤ g t₀ := by
      rw [← hg0]; exact hg_mono ⟨le_rfl, ht0_pos.le⟩ ⟨ht0_pos.le, le_rfl⟩ ht0_pos.le
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_slope g ht0t hg_cont.continuousOn
      (fun u hu ↦ (hgp_deriv u ⟨by linarith [hu.1],
        by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_slope g ht12' hg_cont.continuousOn
      (fun u hu ↦ (hgp_deriv u ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt)
    have h1 : gp c₁ < 0 := by
      rw [← (hgp_deriv c₁ ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩).deriv, hdc₁]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have h2 : 0 < gp c₂ := by
      rw [← (hgp_deriv c₂ ⟨by linarith [hc₂.1], hc₂.2⟩).deriv, hdc₂, hg12]
      exact div_pos (by linarith) (by linarith)
    have := hgp_anti ⟨hc₁.1.le, by linarith [hc₁.2]⟩ ⟨by linarith [hc₂.1], hc₂.2⟩
      (by linarith [hc₁.2, hc₂.1])
    linarith

/-- **Corollary 18**: For `0 < n`, `k ≤ n`, and `x : Fin n → Bool`,
$|\bar{K}(k, 1^\top x)| \le 2^{\frac{n}{2}(H(k/n) + (1^\top x)^2 / n^2)}$. -/
theorem abs_krawtchoukBar_le_binEntropy2_sq {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (x : Fin n → Bool) :
    |krawtchoukBar n k x| ≤
      (2 : ℝ) ^ (((n : ℝ) / 2) *
        (binEntropy2 ((k : ℝ) / (n : ℝ)) + (signSum x) ^ 2 / (n : ℝ) ^ 2)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : hammingWeight x ≤ n := by
    calc hammingWeight x ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  set γ : ℝ := (hammingWeight x : ℝ) / (n : ℝ) - 1 / 2
  have hγ_abs : |γ| ≤ 1 / 2 := by
    rw [abs_le]; dsimp only [γ]
    have h0 : (0 : ℝ) ≤ (hammingWeight x : ℝ) / (n : ℝ) := by positivity
    have h1 : (hammingWeight x : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hw)
    constructor <;> linarith
  have hH := binEntropy2_half_add_ge hγ_abs
  rw [show 1 / 2 + γ = (hammingWeight x : ℝ) / (n : ℝ) by dsimp only [γ]; ring] at hH
  have h4γ : 4 * γ ^ 2 = (signSum x) ^ 2 / (n : ℝ) ^ 2 := by
    rw [signSum_eq_sub_two_mul_hammingWeight]; dsimp only [γ]; field_simp [hnpos.ne']; ring
  refine (abs_krawtchoukBar_le_binEntropy2 hn hkn x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Part 4: Lower Bounds on Krawtchouk Polynomials (Fact 42, Lemma 41, Claim 40, Claim 15) -/

/-- Standard (non-shifted) binary Krawtchouk polynomial
$K(l, t) = \binom{n}{l} \mathcal{K}_l^{(n)}(t)$. -/
@[expose]
noncomputable def krawtchoukStd (n l t : ℕ) : ℝ :=
  (n.choose l : ℝ) * Krawtchouk.realEval n l (t : ℝ)

/-- **Fact 42**: Symmetry $\binom{n}{t} K(l, t) = \binom{n}{l} K(t, l)$ for $l, t \le n$. -/
theorem choose_mul_krawtchouk_symm {n l t : ℕ} (hl : l ≤ n) (ht : t ≤ n) :
    (n.choose t : ℝ) * ((n.choose l : ℝ) * Krawtchouk.realEval n l (t : ℝ)) =
      (n.choose l : ℝ) * ((n.choose t : ℝ) * Krawtchouk.realEval n t (l : ℝ)) := by
  rw [Krawtchouk.realEval_symm hl ht]; ring

private lemma krawtchoukStd_three_term {n i l : ℕ} (hi : i ≤ n) (hl : l + 1 ≤ n) :
    ((n : ℝ) - 2 * (i : ℝ)) * krawtchoukStd n i l =
      ((n : ℝ) - (l : ℝ)) * krawtchoukStd n i (l + 1) +
        (l : ℝ) * krawtchoukStd n i (l - 1) := by
  unfold krawtchoukStd
  rw [Krawtchouk.realEval_symm hi (by omega), Krawtchouk.realEval_symm hi hl,
    Krawtchouk.realEval_symm hi (by omega)]
  linear_combination (n.choose i : ℝ) * Krawtchouk.realEval_three_term_recurrence hl (i : ℝ)

private lemma krasikov_step_algebra {n l a sm sl : ℝ}
    (ha0 : 0 < a) (han : a ≤ n) (hl0 : 0 ≤ l) (h2l : 2 * l ≤ n) (hln : l < n)
    (hsm0 : 0 ≤ sm) (hsl0 : 0 ≤ sl)
    (hsm : sm ^ 2 = a ^ 2 - 4 * (l - 1) * (n - l + 1))
    (hsl : sl ^ 2 = a ^ 2 - 4 * l * (n - l)) :
    4 * l * (n - l + 1) ≤ (a - sl) * (a + sm) := by
  have hnl : 0 < n - l := by linarith
  have hX0 : 0 ≤ 2 * (n - l) * n - a ^ 2 := by nlinarith
  have hkey : (2 * (n - l) * n - a ^ 2) ^ 2 - (a * sl) ^ 2 =
      4 * (n - l) ^ 2 * (n ^ 2 - a ^ 2) := by linear_combination -a ^ 2 * hsl
  have hXge : a * sl ≤ 2 * (n - l) * n - a ^ 2 := by
    have : 0 ≤ 4 * (n - l) ^ 2 * (n ^ 2 - a ^ 2) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have hfac : (n - l) ^ 2 * sm ^ 2 - (a + (n - l + 1) * sl) ^ 2 =
      2 * (n - l + 1) * (2 * (n - l) * n - a ^ 2 - a * sl) := by
    linear_combination (n - l) ^ 2 * hsm - (n - l + 1) ^ 2 * hsl
  have hlin : a + (n - l + 1) * sl ≤ (n - l) * sm := by
    have hnn : 0 ≤ 2 * (n - l + 1) * (2 * (n - l) * n - a ^ 2 - a * sl) := by nlinarith
    have h2 : 0 ≤ (n - l) * sm := by nlinarith
    nlinarith
  have hcross : (n - l + 1) * (a + sl) ≤ (n - l) * (a + sm) := by linarith
  have hasl : 0 ≤ a - sl := by
    have h4 : 0 ≤ 4 * l * (n - l) := by positivity
    nlinarith
  have hdiff : (a - sl) * (a + sl) = 4 * l * (n - l) := by linear_combination -hsl
  refine le_of_mul_le_mul_left ?_ hnl
  calc (n - l) * (4 * l * (n - l + 1))
      = (a - sl) * ((n - l + 1) * (a + sl)) := by linear_combination -(n - l + 1) * hdiff
    _ ≤ (a - sl) * ((n - l) * (a + sm)) := mul_le_mul_of_nonneg_left hcross hasl
    _ = (n - l) * ((a - sl) * (a + sm)) := by ring

/-- **Lemma 41** (Krasikov, Theorem 8): Positivity and ratio lower bound for `krawtchoukStd n i l`
when `2 * i < n`, `2 * l ≤ n`, `l < n`, and $(n - 2i)^2 \ge 4 l (n - l)$. -/
theorem krawtchoukStd_pos_and_ratio_ge {n i l : ℕ} (hi : 2 * i < n) (hl2 : 2 * l ≤ n)
    (hln : l < n) (hdisc : 4 * (l : ℝ) * ((n : ℝ) - (l : ℝ)) ≤ ((n : ℝ) - 2 * (i : ℝ)) ^ 2) :
    0 < krawtchoukStd n i l ∧
      (((n : ℝ) - 2 * (i : ℝ)) +
          Real.sqrt (((n : ℝ) - 2 * (i : ℝ)) ^ 2 - 4 * (l : ℝ) * ((n : ℝ) - (l : ℝ)))) /
        (2 * ((n : ℝ) - (l : ℝ))) ≤
        krawtchoukStd n i (l + 1) / krawtchoukStd n i l ∧
      ((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ)) ≤
        (((n : ℝ) - 2 * (i : ℝ)) +
          Real.sqrt (((n : ℝ) - 2 * (i : ℝ)) ^ 2 - 4 * (l : ℝ) * ((n : ℝ) - (l : ℝ)))) /
        (2 * ((n : ℝ) - (l : ℝ))) := by
  set a : ℝ := (n : ℝ) - 2 * (i : ℝ)
  have ha_pos : 0 < a := by linarith [show 2 * (i : ℝ) < (n : ℝ) by exact_mod_cast hi]
  have ha_le : a ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  suffices hmain : ∀ m : ℕ, 2 * m ≤ n → m < n →
      4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ a ^ 2 →
      0 < krawtchoukStd n i m ∧
        (a + Real.sqrt (a ^ 2 - 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)))) /
          (2 * ((n : ℝ) - (m : ℝ))) ≤
        krawtchoukStd n i (m + 1) / krawtchoukStd n i m by
    obtain ⟨h1, h2⟩ := hmain l hl2 hln hdisc
    have hnl_pos : 0 < (n : ℝ) - (l : ℝ) := by
      linarith [show (l : ℝ) < (n : ℝ) by exact_mod_cast hln]
    refine ⟨h1, h2, ?_⟩
    calc a / (2 * (n : ℝ))
        ≤ a / (2 * ((n : ℝ) - (l : ℝ))) :=
          div_le_div_of_nonneg_left ha_pos.le (by linarith)
            (by linarith [Nat.cast_nonneg (α := ℝ) l])
      _ ≤ _ := div_le_div_of_nonneg_right
          (by linarith [Real.sqrt_nonneg (a ^ 2 - 4 * (l : ℝ) * ((n : ℝ) - (l : ℝ)))]) (by linarith)
  intro m
  induction m with
  | zero =>
    intro _ hm _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0pos : 0 < krawtchoukStd n i 0 := by
      unfold krawtchoukStd; rw [Nat.cast_zero, Krawtchouk.realEval_at_zero (by omega), mul_one]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hrec := krawtchoukStd_three_term (by omega : i ≤ n) (by omega : 0 + 1 ≤ n)
    simp only [Nat.cast_zero, sub_zero, zero_mul, add_zero] at hrec
    have hrat : krawtchoukStd n i 1 / krawtchoukStd n i 0 = a / (n : ℝ) :=
      (div_eq_div_iff h0pos.ne' hn_pos.ne').mpr (by linarith)
    refine ⟨h0pos, ?_⟩
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, Real.sqrt_sq ha_pos.le, hrat]
    rw [show (a + a) / (2 * (n : ℝ)) = a / (n : ℝ) by field_simp [hn_pos.ne']; ring]
  | succ m ih =>
    intro hm2 hmn hdm
    set l' := m + 1
    have hprev_disc : 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ a ^ 2 := by
      have hle : (2 * (m + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2
      have : 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ 4 * (l' : ℝ) * ((n : ℝ) - (l' : ℝ)) := by
        push_cast [l']; nlinarith
      linarith
    obtain ⟨hm_pos, hm_rat⟩ := ih (by omega) (by omega) hprev_disc
    set sm := Real.sqrt (a ^ 2 - 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)))
    set sl := Real.sqrt (a ^ 2 - 4 * (l' : ℝ) * ((n : ℝ) - (l' : ℝ)))
    have hnm_pos : 0 < (n : ℝ) - (m : ℝ) := by
      linarith [show (m : ℝ) < (n : ℝ) by exact_mod_cast (show m < n by omega)]
    have hnl_pos : 0 < (n : ℝ) - (l' : ℝ) := by
      linarith [show (l' : ℝ) < (n : ℝ) by exact_mod_cast hmn]
    set Bm := (a + sm) / (2 * ((n : ℝ) - (m : ℝ)))
    have hBm_pos : 0 < Bm :=
      div_pos (by linarith [Real.sqrt_nonneg (a ^ 2 - 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)))])
        (by linarith)
    have hl_pos : 0 < krawtchoukStd n i l' := by
      have := mul_pos (lt_of_lt_of_le hBm_pos hm_rat) hm_pos
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
    refine ⟨hl_pos, ?_⟩
    have hrec := krawtchoukStd_three_term (by omega : i ≤ n) (by omega : l' + 1 ≤ n)
    have hrec_div :
        krawtchoukStd n i (l' + 1) / krawtchoukStd n i l' =
          (a - (l' : ℝ) / (krawtchoukStd n i l' / krawtchoukStd n i m)) / ((n : ℝ) - (l' : ℝ)) := by
      rw [Nat.add_sub_cancel] at hrec; field_simp [hl_pos.ne', hm_pos.ne', hnl_pos.ne']; linarith
    have hprod_ineq : 4 * (l' : ℝ) * ((n : ℝ) - (l' : ℝ) + 1) ≤ (a - sl) * (a + sm) :=
      krasikov_step_algebra ha_pos ha_le (Nat.cast_nonneg l') (by exact_mod_cast hm2)
        (by exact_mod_cast hmn) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (by
          rw [Real.sq_sqrt (sub_nonneg.mpr hprev_disc)]
          have hm_eq : (l' : ℝ) = (m : ℝ) + 1 := by push_cast [l']; ring
          rw [hm_eq]; ring)
        (Real.sq_sqrt (sub_nonneg.mpr hdm))
    have hdiv_bound : (l' : ℝ) / Bm ≤ (a - sl) / 2 := by
      dsimp only [Bm]
      have hnm_eq : (n : ℝ) - (m : ℝ) = (n : ℝ) - (l' : ℝ) + 1 := by
        have hm_eq : (l' : ℝ) = (m : ℝ) + 1 := by push_cast [l']; ring
        linarith
      rw [hnm_eq, div_div_eq_mul_div,
        div_le_div_iff₀ (by linarith [Real.sqrt_nonneg (a ^ 2 - 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)))])
          (by norm_num)]
      linarith
    have hdiv_le := div_le_div_of_nonneg_left (Nat.cast_nonneg l') hBm_pos hm_rat
    rw [hrec_div]
    calc (a + sl) / (2 * ((n : ℝ) - (l' : ℝ)))
        = (a - (a - sl) / 2) / ((n : ℝ) - (l' : ℝ)) := by field_simp [hnl_pos.ne']; ring
      _ ≤ (a - (l' : ℝ) / Bm) / ((n : ℝ) - (l' : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hnl_pos.le
      _ ≤ (a - (l' : ℝ) / (krawtchoukStd n i l' / krawtchoukStd n i m)) / ((n : ℝ) - (l' : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hnl_pos.le

/-- Counterexample showing Lemma 41 fails without `2 * l ≤ n`: at `n = 4, i = 0, l = 3`,
the ratio is `1 < 3 = (4 + 2) / (2 * 1)`. -/
theorem not_krawtchouk_ratio_gt_of_gt_half :
    4 * (3 : ℝ) * ((4 : ℝ) - 3) ≤ ((4 : ℝ) - 2 * (0 : ℝ)) ^ 2 ∧
      krawtchoukStd 4 0 4 / krawtchoukStd 4 0 3 <
        (((4 : ℝ) - 2 * (0 : ℝ)) +
          Real.sqrt (((4 : ℝ) - 2 * (0 : ℝ)) ^ 2 - 4 * (3 : ℝ) * ((4 : ℝ) - 3))) /
          (2 * ((4 : ℝ) - 3)) := by
  refine ⟨by norm_num, ?_⟩
  unfold krawtchoukStd
  rw [Krawtchouk.realEval_zero, Krawtchouk.realEval_zero,
    show ((4 : ℝ) - 2 * 0) ^ 2 - 4 * 3 * (4 - 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Counterexample showing Lemma 41 cannot be made strict even when all hypotheses (`2 * i < n`,
`2 * l ≤ n`, `l < n`, and nonnegative discriminant) hold: at `n = 2, i = 0, l = 1` and at
`n = 4, i = 0, l = 0`, equality holds with both sides equal to `1`. -/
theorem not_krawtchouk_ratio_strict_gt :
    (4 * (1 : ℝ) * ((2 : ℝ) - 1) ≤ ((2 : ℝ) - 2 * (0 : ℝ)) ^ 2 ∧
      (((2 : ℝ) - 2 * (0 : ℝ)) +
          Real.sqrt (((2 : ℝ) - 2 * (0 : ℝ)) ^ 2 - 4 * (1 : ℝ) * ((2 : ℝ) - 1))) /
        (2 * ((2 : ℝ) - 1)) =
        krawtchoukStd 2 0 2 / krawtchoukStd 2 0 1) ∧
    (4 * (0 : ℝ) * ((4 : ℝ) - 0) ≤ ((4 : ℝ) - 2 * (0 : ℝ)) ^ 2 ∧
      (((4 : ℝ) - 2 * (0 : ℝ)) +
          Real.sqrt (((4 : ℝ) - 2 * (0 : ℝ)) ^ 2 - 4 * (0 : ℝ) * ((4 : ℝ) - 0))) /
        (2 * ((4 : ℝ) - 0)) =
        krawtchoukStd 4 0 1 / krawtchoukStd 4 0 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · unfold krawtchoukStd
    rw [Krawtchouk.realEval_zero, Krawtchouk.realEval_zero]
    norm_num
  · unfold krawtchoukStd
    rw [Krawtchouk.realEval_zero, Krawtchouk.realEval_zero,
      show ((4 : ℝ) - 2 * 0) ^ 2 - 4 * 0 * (4 - 0) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-- Counterexample showing `2 * i < n` is necessary in Lemma 41 and Claim 40: at
`n = 3, i = 3, l = 1`, we have `2 * l ≤ n`, `l < n`, and nonnegative discriminant, yet
`krawtchoukStd 3 3 1 = -1 < 0`, the ratio is `-1 < -0.5`, and Claim 40 gives `-1 < -0.5`. -/
theorem not_krawtchouk_ratio_of_i_gt_half :
    4 * (1 : ℝ) * ((3 : ℝ) - 1) ≤ ((3 : ℝ) - 2 * (3 : ℝ)) ^ 2 ∧
      krawtchoukStd 3 3 1 = -1 ∧
      krawtchoukStd 3 3 1 < 0 ∧
      krawtchoukStd 3 3 2 / krawtchoukStd 3 3 1 <
        (((3 : ℝ) - 2 * (3 : ℝ)) +
          Real.sqrt (((3 : ℝ) - 2 * (3 : ℝ)) ^ 2 - 4 * (1 : ℝ) * ((3 : ℝ) - 1))) /
          (2 * ((3 : ℝ) - 1)) ∧
      krawtchoukStd 3 3 1 <
        (Nat.choose 3 3 : ℝ) * (((3 : ℝ) - 2 * (3 : ℝ)) / (2 * (3 : ℝ))) ^ 1 := by
  have hk1 : krawtchoukStd 3 3 1 = -1 := by
    unfold krawtchoukStd
    rw [Krawtchouk.realEval_symm (by omega) (by omega), Krawtchouk.realEval_one (by norm_num)]
    norm_num
  have hk2 : krawtchoukStd 3 3 2 = 1 := by
    unfold krawtchoukStd
    have hrec := Krawtchouk.realEval_three_term_recurrence (n := 3) (k := 1) (by omega) (3 : ℝ)
    rw [Krawtchouk.realEval_one (by norm_num), Krawtchouk.realEval_zero] at hrec
    rw [Krawtchouk.realEval_symm (by omega) (by omega)]
    norm_num [Nat.choose_self] at hrec ⊢
    linarith
  refine ⟨by norm_num, hk1, ?_, ?_, ?_⟩
  · rw [hk1]; norm_num
  · rw [hk1, hk2,
      show ((3 : ℝ) - 2 * 3) ^ 2 - 4 * 1 * (3 - 1) = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hk1]; norm_num

/-- **Claim 40**: For `2 * l ≤ n`, `2 * i < n`, and $(n - 2i)^2 \ge 4 l (n - l)$,
$K(i, l) \ge \binom{n}{i} \left(\frac{n - 2i}{2n}\right)^l$. -/
theorem krawtchoukStd_lower_bound {n i l : ℕ} (hl2 : 2 * l ≤ n) (hi : 2 * i < n)
    (hdisc : 4 * (l : ℝ) * ((n : ℝ) - (l : ℝ)) ≤ ((n : ℝ) - 2 * (i : ℝ)) ^ 2) :
    (n.choose i : ℝ) * (((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ))) ^ l ≤
      krawtchoukStd n i l := by
  induction l with
  | zero =>
    unfold krawtchoukStd
    rw [pow_zero, mul_one, Nat.cast_zero, Krawtchouk.realEval_at_zero (by omega), mul_one]
  | succ m ih =>
    have hdisc_m : 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ ((n : ℝ) - 2 * (i : ℝ)) ^ 2 := by
      have hle : (2 * (m + 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl2
      have : 4 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤
          4 * ((m + 1 : ℕ) : ℝ) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by push_cast; nlinarith
      linarith
    obtain ⟨hpos, hrat1, hrat2⟩ := krawtchoukStd_pos_and_ratio_ge hi (by omega) (by omega) hdisc_m
    have hstep := (le_div_iff₀ hpos).mp (hrat2.trans hrat1)
    have hbase_nn : 0 ≤ ((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ)) :=
      div_nonneg (by linarith [show 2 * (i : ℝ) < (n : ℝ) by exact_mod_cast hi]) (by positivity)
    calc (n.choose i : ℝ) * (((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ))) ^ (m + 1)
        = (((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ))) *
            ((n.choose i : ℝ) * (((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ))) ^ m) := by
          rw [pow_succ]; ring
      _ ≤ (((n : ℝ) - 2 * (i : ℝ)) / (2 * (n : ℝ))) * krawtchoukStd n i m :=
          mul_le_mul_of_nonneg_left (ih (by omega) hdisc_m) hbase_nn
      _ ≤ krawtchoukStd n i (m + 1) := hstep

/-- Counterexample showing `2 * l ≤ n` is necessary in Claim 40 (`krawtchoukStd_lower_bound`):
at `n = 4, i = 1, l = 4`, we have `2 * i < n` and nonnegative discriminant, yet
`krawtchoukStd 4 1 4 = -4 < (4.choose 1) * ((4 - 2) / 8) ^ 4`. -/
theorem not_claim40_of_l_gt_half :
    4 * (4 : ℝ) * ((4 : ℝ) - 4) ≤ ((4 : ℝ) - 2 * (1 : ℝ)) ^ 2 ∧
      krawtchoukStd 4 1 4 = -4 ∧
      krawtchoukStd 4 1 4 <
        (Nat.choose 4 1 : ℝ) * (((4 : ℝ) - 2 * (1 : ℝ)) / (2 * (4 : ℝ))) ^ 4 := by
  have hkraw : krawtchoukStd 4 1 4 = -4 := by
    unfold krawtchoukStd
    rw [Krawtchouk.realEval_one (by norm_num)]
    norm_num [Nat.choose_one_right]
  refine ⟨by norm_num, hkraw, ?_⟩
  rw [hkraw]
  norm_num [Nat.choose_one_right]

/-- **Claim 15** (normalized): For `2 * k ≤ n`, `x : Fin n → Bool`, and
$1^\top x \ge 2\sqrt{k(n-k)}$, we have $N\bar{K}(k, 1^\top x) \ge (1^\top x / (2n))^k$. -/
theorem normKrawtchoukBar_ge {n k : ℕ} (hk2 : 2 * k ≤ n) (x : Fin n → Bool)
    (ht : 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ signSum x) :
    (signSum x / (2 * (n : ℝ))) ^ k ≤ normKrawtchoukBar n k x := by
  have hpos : 0 < signSum x ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inr rfl
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
        have : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
        linarith
      exact Or.inl <|
        lt_of_lt_of_le (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hk_pos hnk_pos))) ht
  rcases hpos with hsign_pos | rfl
  · set i := hammingWeight x
    have hi_le : i ≤ n := by
      calc i ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    have hsign : signSum x = (n : ℝ) - 2 * (i : ℝ) := signSum_eq_sub_two_mul_hammingWeight x
    have hi : 2 * i < n := by exact_mod_cast (by linarith : (2 * i : ℝ) < (n : ℝ))
    have hdisc : 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ ((n : ℝ) - 2 * (i : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg k)
          (by linarith [show (k : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : k ≤ n)])
      have hsq := pow_le_pow_left₀ (by positivity) ht 2
      rw [mul_pow, Real.sq_sqrt hnn, hsign] at hsq; linarith
    have hchi_pos : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi_le)
    have hchk_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnorm_eq : normKrawtchoukBar n k x = krawtchoukStd n i k / (n.choose i : ℝ) := by
      rw [normKrawtchoukBar_eq]; unfold krawtchoukStd
      rw [krawtchoukBar_eq_choose_mul_realEval, mul_div_cancel_left₀ _ hchk_pos.ne',
        Krawtchouk.realEval_symm (by omega) hi_le, mul_div_cancel_left₀ _ hchi_pos.ne']
    rw [hnorm_eq, le_div_iff₀ hchi_pos, mul_comm, hsign]
    exact krawtchoukStd_lower_bound hk2 hi hdisc
  · rw [normKrawtchoukBar_eq]
    rw [pow_zero, krawtchoukBar_eq_choose_mul_realEval, Nat.choose_zero_right, Nat.cast_one,
      one_mul, div_one, Krawtchouk.realEval_zero]

/-- **Claim 15** (unnormalized): Under the same hypotheses,
$\bar{K}(k, 1^\top x) \ge \binom{n}{k} (1^\top x / (2n))^k$. -/
theorem krawtchoukBar_ge {n k : ℕ} (hk2 : 2 * k ≤ n) (x : Fin n → Bool)
    (ht : 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ signSum x) :
    (n.choose k : ℝ) * (signSum x / (2 * (n : ℝ))) ^ k ≤ krawtchoukBar n k x := by
  have hchk_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := normKrawtchoukBar_ge hk2 x ht
  rw [normKrawtchoukBar_eq] at h
  rw [le_div_iff₀ hchk_pos] at h
  linarith

/-- Counterexample showing Claim 15 fails when `2 * k > n`: at `n = 2, k = 2, x = ![false, true]`,
`signSum x = 0 ≥ 2 √(2 * 0)`, yet `normKrawtchoukBar 2 2 x = -1 < 0`. -/
theorem not_claim15_of_gt_half :
    let x : Fin 2 → Bool := ![false, true]
    2 * Real.sqrt ((2 : ℝ) * ((2 : ℝ) - 2)) ≤ signSum x ∧
      normKrawtchoukBar 2 2 x < (signSum x / (2 * (2 : ℝ))) ^ 2 := by
  intro x
  have hsign : signSum x = 0 := by simp [signSum_eq, x, Fin.sum_univ_two, signVal]
  have hkraw : krawtchoukBar 2 2 x = -1 := by
    rw [krawtchoukBar_eq]
    simp_rw [chi_eq_prod_signVal]
    rw [sum_powersetCard_self]
    simp [Fin.prod_univ_two, x, signVal]
  refine ⟨by rw [hsign]; norm_num, ?_⟩
  rw [normKrawtchoukBar_eq, hkraw, hsign]; norm_num

end Papers.lipics_ccc_2024_18
