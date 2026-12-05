module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Power-Sum Interpolation and Canonical RREF Representatives

This module provides the deterministic algebraic subroutines shared by `NEXP ⊆ PDQMA`,
`NEXP ⊆ DQMA`, and `DQP/qpoly = ALL`:

1. **Deterministic Bertrand prime finder**: `nextPrime M` returns a prime `p ∈ [M, 2 * M]` for
   `M ≥ 2`.
2. **Exact closed-form finite-field interpolation over `ZMod p`**: using the power-sum identity
   `∑ x : ZMod p, x^k = 0` (`1 ≤ k < p - 1`), any function on a punctured grid `F^r × F*` extends
   uniquely to `t_r = 0` via `g̃(t', 0) = - ∑_{s ≠ 0} g(t', s)`, and its multivariate monomial
   coefficients `coeffMulti` decide total degree `≤ d` exactly.
3. **Canonical RREF representatives for `B \ A`**: for any `w ∈ F^N` and direction list `dirs`,
   `rrefBasis dirs` produces a canonical reduced row-echelon basis `U` of `span(dirs)`, and
   `canonRep U w z` partitions `F^N \ A` into exact fibers `B(e_z) \ A` of size `(p - 1) * p^r`
   containing the full 3D affine cube `(z + v₀) + span(v₁, v₂, v₃)`.

## Main results

* `Papers.arxiv_2403_02543.nextPrime_spec`: `nextPrime M` is prime with `M ≤ nextPrime M ≤ 2 * M`.
* `Papers.arxiv_2403_02543.eval_zero_eq_neg_sum_units`: univariate degree-`≤ p - 2` extrapolation.
* `Papers.arxiv_2403_02543.isLowDegOnPunctured_iff`: exact equivalence between the closed-form
  `coeffMulti` check on `extFromUnits` and extending to an `MvPolynomial` of total degree `≤ d`.
* `Papers.arxiv_2403_02543.extFromUnits_eq_of_mvPoly`: exact recovery at `t_r = 0` on low-degree
  functions.
* `Papers.arxiv_2403_02543.existsUnique_pointOfCoords`: bijective parametrization of `B(e) \ A`.
* `Papers.arxiv_2403_02543.canonRep_affine_cube_eq`: any 3D affine cube in `z + span(U)` stays
  inside a single fiber `B(e) \ A`.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset
open scoped BigOperators

/-! ### Part 1: Deterministic Bertrand Prime Finder -/

/-- Trial-division primality test suitable for unary inputs `n`. -/
@[expose] def isPrimeNat (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || decide (n % d ≠ 0)

theorem isPrimeNat_eq_true_iff (n : ℕ) : isPrimeNat n = true ↔ n.Prime := by
  simp only [isPrimeNat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨hn2, hall⟩
    rw [Nat.prime_def_lt]
    refine ⟨hn2, fun m hm hdiv => ?_⟩
    rcases hall m hm with hlt | hne
    · have hm0 : m ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdiv; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdiv) hne
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · refine Or.inr fun hmod => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- Smallest prime `≥ M` found by scanning `[M, 2 * M]`. -/
@[expose] def nextPrime (M : ℕ) : ℕ :=
  M + ((List.range (M + 1)).find? fun k => isPrimeNat (M + k)).getD 0

theorem nextPrime_spec {M : ℕ} (hM : 2 ≤ M) :
    (nextPrime M).Prime ∧ M ≤ nextPrime M ∧ nextPrime M ≤ 2 * M := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hex : ∃ k ∈ List.range (M + 1), isPrimeNat (M + k) = true :=
    ⟨p - M, List.mem_range.mpr (by omega), (isPrimeNat_eq_true_iff _).mpr (by
      have : M + (p - M) = p := by omega
      rwa [this])⟩
  obtain ⟨k, hk_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hk_mem : k ∈ List.range (M + 1) := List.mem_of_find?_eq_some hk_find
  have hk_prime : isPrimeNat (M + k) = true := by simpa using List.find?_some hk_find
  rw [List.mem_range] at hk_mem
  simp only [nextPrime, hk_find, Option.getD_some]
  exact ⟨(isPrimeNat_eq_true_iff _).mp hk_prime, by omega, by omega⟩

/-! ### Part 2: Closed-Form Finite-Field Power-Sum Interpolation over `ZMod p` -/

theorem sum_pow_units_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p - 1) :
    (∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne : g ^ k ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsub_ne : (g : ZMod p) ^ k - 1 ≠ 0 := by
    intro h0
    apply hgk_ne
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val, sub_eq_zero] using h0
  set S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k
  have hmul : (g : ZMod p) ^ k * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hrew : ∀ u : (ZMod p)ˣ, (g : ZMod p) ^ k * (u : ZMod p) ^ k =
      ((g * u : (ZMod p)ˣ) : ZMod p) ^ k := by
      intro u; rw [Units.val_mul, mul_pow]
    simp_rw [hrew]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  have hzero : ((g : ZMod p) ^ k - 1) * S = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hsub_ne

private theorem sum_units_eq_sum_erase_zero {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) :
    (∑ u : (ZMod p)ˣ, f (u : ZMod p)) = ∑ x ∈ Finset.univ.erase (0 : ZMod p), f x := by
  refine Finset.sum_bij (fun u _ => (u : ZMod p))
    (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ h => Units.ext h)
    (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

theorem sum_pow_zmod_eq_zero {p : ℕ} [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p - 1) :
    (∑ x : ZMod p, x ^ k) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
    ← sum_units_eq_sum_erase_zero]
  exact sum_pow_units_zmod hk1 hk2

theorem sum_pow_units_zero {p : ℕ} [Fact p.Prime] :
    (∑ _x ∈ Finset.univ.erase (0 : ZMod p), (1 : ZMod p)) = -1 := by
  have hp : p.Prime := Fact.out
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, zero_sub,
    Nat.cast_one]

theorem sum_pow_units_sub_one {p : ℕ} [Fact p.Prime] :
    (∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1)) = -1 := by
  have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = (1 : ZMod p) := fun x hx =>
    ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hx).1
  rw [Finset.sum_congr rfl h1]
  exact sum_pow_units_zero

/-- For any univariate polynomial `P` of degree `≤ p - 2` over `ZMod p`,
`P.eval 0 = - ∑_{x ≠ 0} P.eval x`. -/
theorem eval_zero_eq_neg_sum_units {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p))
    (hdeg : P.natDegree ≤ p - 2) :
    P.eval 0 = - ∑ x ∈ Finset.univ.erase (0 : ZMod p), P.eval x := by
  have hp : p.Prime := Fact.out
  have h2 : 2 ≤ p := hp.two_le
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (P.natDegree + 1)) :
      (∑ x ∈ Finset.univ.erase (0 : ZMod p), P.coeff k * x ^ k) =
        if k = 0 then -(P.coeff 0) else 0 := by
    rw [← Finset.mul_sum]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, ↓reduceIte, sum_pow_units_zero, mul_neg, mul_one]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk2 : k < p - 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [← sum_units_eq_sum_erase_zero, sum_pow_units_zmod hk1 hk2, mul_zero,
        ite_eq_right_of_eq_false _ _ (eq_false hk0)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0mem : 0 ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h0mem), neg_neg]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb0; simp [zero_pow hb0]
  · intro h0; exfalso; exact h0 h0mem

/-- Closed-form univariate monomial coefficients of `h : ZMod p → ZMod p`. -/
@[expose] noncomputable def coeff1D (p : ℕ) [Fact p.Prime] (h : ZMod p → ZMod p) (j : Fin p) :
    ZMod p :=
  if j.val = 0 then h 0
  else if j.val = p - 1 then - ∑ x : ZMod p, h x
  else - ∑ x : ZMod p, h x * x ^ (p - 1 - j.val)

theorem coeff1D_eq (p : ℕ) [Fact p.Prime] (h : ZMod p → ZMod p) (j : Fin p) :
    coeff1D p h j =
      if j.val = 0 then h 0
      else if j.val = p - 1 then - ∑ x : ZMod p, h x
      else - ∑ x : ZMod p, h x * x ^ (p - 1 - j.val) := rfl

theorem coeff1D_add {p : ℕ} [Fact p.Prime] (h₁ h₂ : ZMod p → ZMod p) (j : Fin p) :
    coeff1D p (fun x => h₁ x + h₂ x) j = coeff1D p h₁ j + coeff1D p h₂ j := by
  unfold coeff1D
  split_ifs
  · rfl
  · rw [Finset.sum_add_distrib, neg_add]
  · simp_rw [add_mul, Finset.sum_add_distrib, neg_add]

theorem coeff1D_smul {p : ℕ} [Fact p.Prime] (c : ZMod p) (h : ZMod p → ZMod p) (j : Fin p) :
    coeff1D p (fun x => c * h x) j = c * coeff1D p h j := by
  unfold coeff1D
  split_ifs
  · rfl
  · rw [← Finset.mul_sum, mul_neg]
  · simp_rw [mul_assoc, ← Finset.mul_sum, mul_neg]

theorem coeff1D_sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (h : ι → ZMod p → ZMod p) (j : Fin p) :
    coeff1D p (fun x => ∑ i ∈ s, h i x) j = ∑ i ∈ s, coeff1D p (h i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [coeff1D]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [coeff1D_add, ih]

theorem coeff1D_pow {p : ℕ} [Fact p.Prime] (m j : Fin p) :
    coeff1D p (fun x => x ^ m.val) j = if j = m then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have h2 : 2 ≤ p := hp.two_le
  unfold coeff1D
  by_cases hj0 : j.val = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj0)]
    by_cases hm0 : m.val = 0
    · have hjm : j = m := Fin.ext (hj0.trans hm0.symm)
      simp [hm0, hjm]
    · have hne : j ≠ m := fun h => hm0 (by rw [← h, hj0])
      simp [zero_pow hm0, hne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj0)]
    by_cases hjp : j.val = p - 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjp)]
      by_cases hm0 : m.val = 0
      · have hne : j ≠ m := fun h => by have := congrArg Fin.val h; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
        simp [hm0]
      · by_cases hmp : m.val = p - 1
        · have hjm : j = m := Fin.ext (hjp.trans hmp.symm)
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjm), hmp,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega),
            zero_add, sum_pow_units_sub_one, neg_neg]
        · have hne : j ≠ m := fun h => hmp (by rw [← h, hjp])
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            sum_pow_zmod_eq_zero (by omega) (by omega), neg_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjp)]
      have hpos : p - 1 - j.val ≠ 0 := by omega
      have hsum : (∑ x : ZMod p, x ^ m.val * x ^ (p - 1 - j.val)) =
          ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (m.val + (p - 1 - j.val)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
          zero_pow hpos, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun x _ => (pow_add x _ _).symm
      rw [hsum]
      by_cases hjm : j = m
      · subst hjm
        have hexp : j.val + (p - 1 - j.val) = p - 1 := by omega
        rw [hexp, sum_pow_units_sub_one, neg_neg, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hjm)]
        have hne_val : j.val ≠ m.val := fun h => hjm (Fin.ext h)
        by_cases hlt : m.val < j.val
        · rw [← sum_units_eq_sum_erase_zero, sum_pow_units_zmod (by omega) (by omega), neg_zero]
        · have hgt : j.val < m.val := by omega
          have hexp : m.val + (p - 1 - j.val) = (p - 1) + (m.val - j.val) := by omega
          have hred : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
              x ^ (m.val + (p - 1 - j.val)) = x ^ (m.val - j.val) := fun x hx => by
            rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hx).1, one_mul]
          rw [Finset.sum_congr rfl hred, ← sum_units_eq_sum_erase_zero,
            sum_pow_units_zmod (by omega) (by omega), neg_zero]

theorem coeff1D_eval_eq {p : ℕ} [Fact p.Prime] (c : Fin p → ZMod p) (j : Fin p) :
    coeff1D p (fun x => ∑ m : Fin p, c m * x ^ m.val) j = c j := by
  rw [coeff1D_sum]
  have hterm : ∀ m : Fin p, coeff1D p (fun x => c m * x ^ m.val) j = if j = m then c m else 0 :=
    fun m => by rw [coeff1D_smul, coeff1D_pow]; split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem eval_eq_sum_coeff1D {p : ℕ} [Fact p.Prime] (h : ZMod p → ZMod p) (x : ZMod p) :
    h x = ∑ j : Fin p, coeff1D p h j * x ^ j.val := by
  let evalF : (Fin p → ZMod p) → (ZMod p → ZMod p) :=
    fun c y => ∑ j : Fin p, c j * y ^ j.val
  have hinj : Function.Injective evalF := fun c₁ c₂ heq => funext fun j => by
    have h1 := coeff1D_eval_eq c₁ j
    have h2 := coeff1D_eval_eq c₂ j
    have h3 : evalF c₁ = evalF c₂ := heq
    dsimp only [evalF] at h3
    rw [← h1, h3, h2]
  have hcard : Fintype.card (Fin p → ZMod p) = Fintype.card (ZMod p → ZMod p) := by
    simp [ZMod.card]
  have hsurj : Function.Surjective evalF :=
    (Fintype.bijective_iff_injective_and_card evalF).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨c, rfl⟩ := hsurj h
  have hc : ∀ j, coeff1D p (evalF c) j = c j := coeff1D_eval_eq c
  simp_rw [hc]
  rfl

/-- Recursive axis-by-axis multivariate monomial coefficients over `ZMod p`. -/
@[expose] noncomputable def coeffMulti (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, ((Fin k → ZMod p) → ZMod p) → (Fin k → Fin p) → ZMod p
  | 0, g, _ => g Fin.elim0
  | k + 1, g, α =>
      coeff1D p (fun x0 => coeffMulti p k (fun rest => g (Fin.cons x0 rest)) (Fin.tail α)) (α 0)

@[simp]
theorem coeffMulti_zero (p : ℕ) [Fact p.Prime] (g : (Fin 0 → ZMod p) → ZMod p)
    (α : Fin 0 → Fin p) : coeffMulti p 0 g α = g Fin.elim0 := rfl

theorem coeffMulti_succ (p : ℕ) [Fact p.Prime] {k : ℕ} (g : (Fin (k + 1) → ZMod p) → ZMod p)
    (α : Fin (k + 1) → Fin p) :
    coeffMulti p (k + 1) g α =
      coeff1D p (fun x0 => coeffMulti p k (fun rest => g (Fin.cons x0 rest)) (Fin.tail α))
        (α 0) := rfl

theorem coeffMulti_add {p : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ} (g₁ g₂ : (Fin k → ZMod p) → ZMod p) (α : Fin k → Fin p),
      coeffMulti p k (fun x => g₁ x + g₂ x) α = coeffMulti p k g₁ α + coeffMulti p k g₂ α
  | 0, _, _, _ => rfl
  | k + 1, g₁, g₂, α => by
      simp only [coeffMulti, coeffMulti_add (k := k), coeff1D_add]

theorem coeffMulti_smul {p : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ} (c : ZMod p) (g : (Fin k → ZMod p) → ZMod p) (α : Fin k → Fin p),
      coeffMulti p k (fun x => c * g x) α = c * coeffMulti p k g α
  | 0, _, _, _ => rfl
  | k + 1, c, g, α => by
      simp only [coeffMulti, coeffMulti_smul (k := k), coeff1D_smul]

theorem coeffMulti_sum {ι : Type*} {p : ℕ} [Fact p.Prime] {k : ℕ} (s : Finset ι)
    (g : ι → (Fin k → ZMod p) → ZMod p) (α : Fin k → Fin p) :
    coeffMulti p k (fun x => ∑ i ∈ s, g i x) α = ∑ i ∈ s, coeffMulti p k (g i) α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ (k : ℕ) (α : Fin k → Fin p), coeffMulti p k (fun _ => 0) α = 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro α; simp [coeffMulti, ih, coeff1D]
    simpa using h0 k α
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [coeffMulti_add, ih]

theorem coeffMulti_monomial {p : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ} (β α : Fin k → Fin p),
      coeffMulti p k (fun x => ∏ i : Fin k, (x i) ^ (β i).val) α = if α = β then 1 else 0
  | 0, β, α => by
      have h : α = β := Subsingleton.elim α β
      simp [coeffMulti, h]
  | k + 1, β, α => by
      simp only [coeffMulti, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hinner : ∀ x0 : ZMod p,
          coeffMulti p k (fun rest => x0 ^ (β 0).val * ∏ i : Fin k, rest i ^ (β i.succ).val)
            (Fin.tail α) =
          (if Fin.tail α = Fin.tail β then (1 : ZMod p) else 0) * x0 ^ (β 0).val := fun x0 => by
        have htail_fn : (fun rest : Fin k → ZMod p =>
            x0 ^ (β 0).val * ∏ i : Fin k, rest i ^ (β i.succ).val) =
            fun rest => x0 ^ (β 0).val * ∏ i : Fin k, rest i ^ (Fin.tail β i).val := rfl
        rw [htail_fn, coeffMulti_smul, coeffMulti_monomial (k := k) (Fin.tail β) (Fin.tail α),
          mul_comm]
      simp_rw [hinner]
      rw [coeff1D_smul, coeff1D_pow]
      by_cases htail : Fin.tail α = Fin.tail β
      · by_cases h0 : α 0 = β 0
        · have heq : α = β := by
            funext i
            refine Fin.cases h0 (fun j => congrFun htail j) i
          rw [ite_eq_left_of_eq_true _ _ (eq_true htail),
            ite_eq_left_of_eq_true _ _ (eq_true h0),
            ite_eq_left_of_eq_true _ _ (eq_true heq), mul_one]
        · have hne : α ≠ β := fun h => h0 (congrFun h 0)
          rw [ite_eq_left_of_eq_true _ _ (eq_true htail),
            ite_eq_right_of_eq_false _ _ (eq_false h0),
            ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · have hne : α ≠ β := fun h => htail (congrArg Fin.tail h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false htail),
          ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]

theorem eval_eq_sum_coeffMulti {p : ℕ} [Fact p.Prime] {k : ℕ}
    (g : (Fin k → ZMod p) → ZMod p) (x : Fin k → ZMod p) :
    g x = ∑ α : Fin k → Fin p, coeffMulti p k g α * ∏ i : Fin k, (x i) ^ (α i).val := by
  let evalM : ((Fin k → Fin p) → ZMod p) → ((Fin k → ZMod p) → ZMod p) :=
    fun c y => ∑ α : Fin k → Fin p, c α * ∏ i : Fin k, (y i) ^ (α i).val
  have hleft (c : (Fin k → Fin p) → ZMod p) (α : Fin k → Fin p) :
      coeffMulti p k (evalM c) α = c α := by
    dsimp only [evalM]
    rw [coeffMulti_sum]
    have hterm : ∀ β : Fin k → Fin p,
        coeffMulti p k (fun y => c β * ∏ i : Fin k, (y i) ^ (β i).val) α =
          if α = β then c β else 0 := fun β => by
      rw [coeffMulti_smul, coeffMulti_monomial]; split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hinj : Function.Injective evalM := fun c₁ c₂ heq => funext fun α => by
    rw [← hleft c₁ α, heq, hleft c₂ α]
  have hcard : Fintype.card ((Fin k → Fin p) → ZMod p) =
      Fintype.card ((Fin k → ZMod p) → ZMod p) := by
    simp [ZMod.card]
  have hsurj := (Fintype.bijective_iff_injective_and_card evalM).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨c, rfl⟩ := hsurj g
  simp_rw [hleft]
  rfl

theorem coeffMulti_eq_zero_of_mvPoly {p : ℕ} [Fact p.Prime] {k d : ℕ} (hd : d < p)
    (Q : MvPolynomial (Fin k) (ZMod p)) (hQ : Q.totalDegree ≤ d) :
    ∀ α : Fin k → Fin p, d < (∑ i : Fin k, (α i).val) →
      coeffMulti p k (fun x => MvPolynomial.eval x Q) α = 0 := by
  intro α hα
  have hev : (fun x => MvPolynomial.eval x Q) =
      fun x => ∑ m ∈ Q.support, Q.coeff m * ∏ i : Fin k, (x i) ^ (m i) := by
    funext x
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hev, coeffMulti_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_sum : (∑ i : Fin k, m i) ≤ d := by
    have hle := MvPolynomial.le_totalDegree hm
    have hfs : (m.sum fun _ e => e) = ∑ i : Fin k, m i :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  have hm_lt (i : Fin k) : m i < p := by
    have : m i ≤ ∑ j : Fin k, m j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let β : Fin k → Fin p := fun i => ⟨m i, hm_lt i⟩
  have hne : α ≠ β := fun heq => by
    have : (∑ i : Fin k, (α i).val) = ∑ i : Fin k, m i := by
      refine Finset.sum_congr rfl fun i _ => congrArg Fin.val (congrFun heq i)
    omega
  have hβ : (fun x : Fin k → ZMod p => ∏ i : Fin k, (x i) ^ (m i)) =
      fun x => ∏ i : Fin k, (x i) ^ (β i).val :=
    funext fun _ => Finset.prod_congr rfl fun _ _ => rfl
  rw [coeffMulti_smul, hβ, coeffMulti_monomial (β := β) (α := α),
    ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]

private theorem totalDegree_prod_X_pow_le {k : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]
    (s : Finset (Fin k)) (e : Fin k → ℕ) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ e i).totalDegree ≤ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.totalDegree_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have ha' : ((MvPolynomial.X a : MvPolynomial (Fin k) R) ^ e a).totalDegree ≤ e a :=
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
    exact Nat.add_le_add ha' ih

/-- Extend a function on the punctured grid `F^r × F*` to `t_r = 0` via `- ∑_{s ≠ 0} g(t', s)`. -/
@[expose] noncomputable def extFromUnits (p : ℕ) [Fact p.Prime] (r : ℕ)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) (t : Fin (r + 1) → ZMod p) : ZMod p :=
  if t (Fin.last r) = 0 then
    - ∑ s ∈ Finset.univ.erase (0 : ZMod p), g (Fin.snoc (Fin.init t) s)
  else g t

theorem extFromUnits_apply (p : ℕ) [Fact p.Prime] (r : ℕ)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) (t : Fin (r + 1) → ZMod p) :
    extFromUnits p r g t =
      if t (Fin.last r) = 0 then
        - ∑ s ∈ Finset.univ.erase (0 : ZMod p), g (Fin.snoc (Fin.init t) s)
      else g t := rfl

/-- Low-degree predicate on the punctured grid `F^r × F*` via closed-form `coeffMulti`. -/
@[expose] def IsLowDegOnPunctured (p : ℕ) [Fact p.Prime] (r d : ℕ)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) : Prop :=
  ∀ α : Fin (r + 1) → Fin p, d < (∑ i : Fin (r + 1), (α i).val) →
    coeffMulti p (r + 1) (extFromUnits p r g) α = 0

theorem isLowDegOnPunctured_eq_iff (p : ℕ) [Fact p.Prime] (r d : ℕ)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) :
    IsLowDegOnPunctured p r d g ↔
      ∀ α : Fin (r + 1) → Fin p, d < (∑ i : Fin (r + 1), (α i).val) →
        coeffMulti p (r + 1) (extFromUnits p r g) α = 0 := Iff.rfl

/-- Exact equivalence between `IsLowDegOnPunctured` and agreeing on `{t | t_r ≠ 0}` with an
`(r + 1)`-variate polynomial `Q` of total degree `≤ d` (which also equals `extFromUnits` at `0`). -/
theorem isLowDegOnPunctured_iff {p : ℕ} [Fact p.Prime] {r d : ℕ} (hd : d + 1 < p)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) :
    IsLowDegOnPunctured p r d g ↔
      ∃ Q : MvPolynomial (Fin (r + 1)) (ZMod p),
        Q.totalDegree ≤ d ∧
        ∀ t : Fin (r + 1) → ZMod p, MvPolynomial.eval t Q = extFromUnits p r g t := by
  constructor
  · intro hlow
    let S : Finset (Fin (r + 1) → Fin p) :=
      Finset.univ.filter fun α => (∑ i : Fin (r + 1), (α i).val) ≤ d
    let Q : MvPolynomial (Fin (r + 1)) (ZMod p) :=
      ∑ α ∈ S,
        MvPolynomial.C (coeffMulti p (r + 1) (extFromUnits p r g) α) *
          ∏ i : Fin (r + 1), (MvPolynomial.X i) ^ (α i).val
    refine ⟨Q, ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun α hα => ?_
      have hαd : (∑ i : Fin (r + 1), (α i).val) ≤ d := (Finset.mem_filter.mp hα).2
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_prod_X_pow_le Finset.univ (fun i => (α i).val)).trans hαd
    · intro t
      rw [eval_eq_sum_coeffMulti (extFromUnits p r g) t]
      dsimp only [Q]
      rw [map_sum]
      have hterm (α : Fin (r + 1) → Fin p) :
          MvPolynomial.eval t (MvPolynomial.C (coeffMulti p (r + 1) (extFromUnits p r g) α) *
            ∏ i : Fin (r + 1), (MvPolynomial.X i) ^ (α i).val) =
          coeffMulti p (r + 1) (extFromUnits p r g) α * ∏ i : Fin (r + 1), (t i) ^ (α i).val := by
        simp [map_mul, map_prod, map_pow]
      simp_rw [hterm]
      refine Finset.sum_subset (Finset.subset_univ S) fun α _ hnot => ?_
      have hgt : d < ∑ i : Fin (r + 1), (α i).val := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      rw [hlow α hgt, zero_mul]
  · rintro ⟨Q, hQdeg, hQev⟩
    have hfun : extFromUnits p r g = fun t => MvPolynomial.eval t Q := funext fun t => (hQev t).symm
    rw [IsLowDegOnPunctured, hfun]
    exact coeffMulti_eq_zero_of_mvPoly (by omega) Q hQdeg

/-- Completeness direction: if `g` agrees on `{t | t_r ≠ 0}` with a total-degree-`≤ d` polynomial
`Q` (`d + 1 < p`), then `extFromUnits p r g` equals `Q.eval` EVERYWHERE (including `t_r = 0`). -/
theorem extFromUnits_eq_of_mvPoly {p : ℕ} [Fact p.Prime] {r d : ℕ} (hd : d + 1 < p)
    (g : (Fin (r + 1) → ZMod p) → ZMod p) (Q : MvPolynomial (Fin (r + 1)) (ZMod p))
    (hQdeg : Q.totalDegree ≤ d)
    (hagree : ∀ t : Fin (r + 1) → ZMod p, t (Fin.last r) ≠ 0 → g t = MvPolynomial.eval t Q) :
    ∀ t : Fin (r + 1) → ZMod p, extFromUnits p r g t = MvPolynomial.eval t Q := by
  intro t
  unfold extFromUnits
  by_cases h0 : t (Fin.last r) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    let φ : Fin (r + 1) → Polynomial (ZMod p) := fun i =>
      if i = Fin.last r then Polynomial.X else Polynomial.C (t i)
    let P : Polynomial (ZMod p) := MvPolynomial.eval₂Hom Polynomial.C φ Q
    have hP_ev_all : ∀ (Q' : MvPolynomial (Fin (r + 1)) (ZMod p)) (s : ZMod p),
        (MvPolynomial.eval₂Hom Polynomial.C φ Q').eval s =
          MvPolynomial.eval (Fin.snoc (Fin.init t) s) Q' := by
      intro Q' s
      induction Q' using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
      | mul_X q i ih =>
        rw [map_mul, Polynomial.eval_mul, ih, map_mul, MvPolynomial.eval₂Hom_X',
          MvPolynomial.eval_X]
        congr 1
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [φ]
        · have hne : j.castSucc ≠ Fin.last r := Fin.castSucc_ne_last j
          simp [φ, hne, Fin.init]
    have hP_ev (s : ZMod p) : P.eval s = MvPolynomial.eval (Fin.snoc (Fin.init t) s) Q :=
      hP_ev_all Q s
    have hP_deg : P.natDegree ≤ p - 2 := by
      have hle : P.natDegree ≤ Q.totalDegree := by
        dsimp only [P]
        conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        have hterm (i : Fin (r + 1)) : (φ i ^ m i).natDegree ≤ m i := by
          dsimp only [φ]
          split_ifs
          · rw [Polynomial.natDegree_X_pow]
          · rw [← Polynomial.C_pow, Polynomial.natDegree_C]; exact Nat.zero_le _
        calc ∑ i ∈ m.support,
              (MvPolynomial.eval₂Hom Polynomial.C φ (MvPolynomial.X i ^ m i)).natDegree
            ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
              simp only [map_pow, MvPolynomial.eval₂Hom_X']; exact hterm i
          _ = m.sum fun _ e => e := rfl
          _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
      omega
    have hsnoc0 : Fin.snoc (Fin.init t) 0 = t := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [h0]
      · simp [Fin.init]
    have hsum : (∑ s ∈ Finset.univ.erase (0 : ZMod p), g (Fin.snoc (Fin.init t) s)) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), P.eval s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hP_ev, hagree _ (by simpa using (Finset.mem_erase.mp hs).1)]
    rw [hsum, ← eval_zero_eq_neg_sum_units P hP_deg, hP_ev, hsnoc0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact hagree t h0

/-! ### Part 3: Canonical RREF Representatives for `B \ A` -/

/-- Reduce vector `v` by an RREF basis `U : List (Fin N × (Fin N → F))`. -/
@[expose] def reduceByBasis {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (v : Fin N → F) : Fin N → F :=
  U.foldl (fun acc p => acc - acc p.1 • p.2) v

theorem reduceByBasis_eq {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (v : Fin N → F) :
    reduceByBasis U v = U.foldl (fun acc p => acc - acc p.1 • p.2) v := rfl

/-- First nonzero coordinate of `v : Fin N → F`, if any. -/
@[expose] def firstNonzero {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin N → F) :
    Option (Fin N) :=
  (List.finRange N).find? fun j => decide (v j ≠ 0)

theorem firstNonzero_eq {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin N → F) :
    firstNonzero v = (List.finRange N).find? fun j => decide (v j ≠ 0) := rfl

theorem firstNonzero_eq_none_iff {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] (v : Fin N → F) :
    firstNonzero v = none ↔ v = 0 := by
  simp only [firstNonzero, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq,
    not_not]
  exact ⟨fun h => funext h, fun h j => by rw [h]; rfl⟩

theorem firstNonzero_spec {N : ℕ} {F : Type*} [Zero F] [DecidableEq F] {v : Fin N → F} {j : Fin N}
    (h : firstNonzero v = some j) :
    v j ≠ 0 ∧ ∀ i : Fin N, i < j → v i = 0 := by
  have h1 : v j ≠ 0 := by simpa using List.find?_some h
  refine ⟨h1, fun i hij => ?_⟩
  obtain ⟨_, k, hk, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp h
  have hkN : k < N := by simpa using hk
  have hkj : k = j.val := by
    have := List.getElem_finRange hk
    exact congrArg Fin.val (this.symm.trans hget)
  have hik : i.val < k := by rw [hkj]; exact hij
  have hf := hprev i.val hik
  have hget_i : (List.finRange N)[i.val]'(by simp) = i := List.getElem_finRange (by simp)
  rw [hget_i] at hf
  simpa using hf

/-- Insert one vector `v` into an RREF basis `U`, maintaining RREF invariants. -/
@[expose] def insertRREF {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (U : List (Fin N × (Fin N → F))) (v : Fin N → F) : List (Fin N × (Fin N → F)) :=
  let y := reduceByBasis U v
  match firstNonzero y with
  | none => U
  | some j =>
      let u := (y j)⁻¹ • y
      (U.map fun p => (p.1, p.2 - p.2 j • u)) ++ [(j, u)]

theorem insertRREF_eq {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (U : List (Fin N × (Fin N → F))) (v : Fin N → F) :
    insertRREF U v =
      let y := reduceByBasis U v
      match firstNonzero y with
      | none => U
      | some j =>
          let u := (y j)⁻¹ • y
          (U.map fun p => (p.1, p.2 - p.2 j • u)) ++ [(j, u)] := rfl

/-- Canonical RREF basis of a list of direction vectors `dirs`. -/
@[expose] def rrefBasis {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (dirs : List (Fin N → F)) : List (Fin N × (Fin N → F)) :=
  dirs.foldl insertRREF []

theorem rrefBasis_eq {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (dirs : List (Fin N → F)) :
    rrefBasis dirs = dirs.foldl insertRREF [] := rfl

/-- RREF invariant: distinct pivot columns, unit diagonal on pivot columns, and `0` elsewhere
among pivot columns. -/
@[expose] def IsRREF {N : ℕ} {F : Type*} [Field F] (U : List (Fin N × (Fin N → F))) : Prop :=
  (U.map Prod.fst).Nodup ∧
    ∀ i : Fin U.length, ∀ k : Fin U.length,
      (U[i]).2 (U[k]).1 = if i = k then 1 else 0

private theorem reduceByBasis_eq_sub_sum {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (hU : IsRREF U) (v : Fin N → F) :
    reduceByBasis U v = v - ∑ i : Fin U.length, v (U[i]).1 • (U[i]).2 := by
  have haux : ∀ (L : List (Fin N × (Fin N → F))), IsRREF L → ∀ (v : Fin N → F),
      L.foldl (fun acc p => acc - acc p.1 • p.2) v =
        v - ∑ i : Fin L.length, v (L[i]).1 • (L[i]).2 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ v; simp
    | append_singleton L p ih =>
      intro hLp v
      have hlen : (L ++ [p]).length = L.length + 1 := by simp
      have hL_rref : IsRREF L := by
        refine ⟨?_, fun i k => ?_⟩
        · have := hLp.1
          simp only [List.map_append, List.map_singleton, List.nodup_append] at this
          exact this.1
        · have hi' : i.val < (L ++ [p]).length := by omega
          have hk' : k.val < (L ++ [p]).length := by omega
          have h := hLp.2 ⟨i.val, hi'⟩ ⟨k.val, hk'⟩
          have hgi : (L ++ [p])[i.val]'hi' = L[i.val]'i.isLt := List.getElem_append_left i.isLt
          have hgk : (L ++ [p])[k.val]'hk' = L[k.val]'k.isLt := List.getElem_append_left k.isLt
          change ((L ++ [p])[i.val]'hi').2 ((L ++ [p])[k.val]'hk').1 = _ at h
          rw [hgi, hgk] at h
          simpa [Fin.ext_iff] using h
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hL_rref v]
      have hp_zero (i : Fin L.length) : (L[i]).2 p.1 = 0 := by
        have hi' : i.val < (L ++ [p]).length := by have := i.isLt; omega
        have hlast : L.length < (L ++ [p]).length := by omega
        have h := hLp.2 ⟨i.val, hi'⟩ ⟨L.length, hlast⟩
        have hne : (⟨i.val, hi'⟩ : Fin (L ++ [p]).length) ≠ ⟨L.length, hlast⟩ :=
          Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt)
        have hgi : (L ++ [p])[i.val]'hi' = L[i.val]'i.isLt := List.getElem_append_left i.isLt
        have hgp : (L ++ [p])[L.length]'hlast = p := by
          simp [List.getElem_append_right le_rfl]
        change ((L ++ [p])[i.val]'hi').2 ((L ++ [p])[L.length]'hlast).1 = _ at h
        rw [hgi, hgp, ite_eq_right_of_eq_false _ _ (eq_false hne)] at h
        exact h
      have hvp : (v - ∑ i : Fin L.length, v (L[i]).1 • (L[i]).2) p.1 = v p.1 := by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hp_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
      rw [hvp, sub_sub]
      congr 1
      let eqv : Fin (L ++ [p]).length ≃ Fin (L.length + 1) := finCongr hlen
      have hsum_eq : (∑ i : Fin (L ++ [p]).length, v ((L ++ [p])[i]).1 • ((L ++ [p])[i]).2) =
          ∑ i : Fin (L.length + 1),
            v ((L ++ [p])[i.val]'(by omega)).1 • ((L ++ [p])[i.val]'(by omega)).2 :=
        Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum_eq, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hgi : (L ++ [p])[i.val]'(by omega) = L[i.val]'i.isLt := List.getElem_append_left i.isLt
        simp only [Fin.val_castSucc, hgi]; rfl
      · have hgp : (L ++ [p])[L.length]'(by omega) = p := by
          simp [List.getElem_append_right le_rfl]
        simp only [Fin.val_last, hgp]
  exact haux U hU v

theorem reduceByBasis_linear_add {N : ℕ} {F : Type*} [Field F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (v₁ v₂ : Fin N → F) :
    reduceByBasis U (v₁ + v₂) = reduceByBasis U v₁ + reduceByBasis U v₂ := by
  rw [reduceByBasis_eq_sub_sum U hU, reduceByBasis_eq_sub_sum U hU, reduceByBasis_eq_sub_sum U hU]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  ring

theorem reduceByBasis_linear_smul {N : ℕ} {F : Type*} [Field F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (c : F) (v : Fin N → F) :
    reduceByBasis U (c • v) = c • reduceByBasis U v := by
  rw [reduceByBasis_eq_sub_sum U hU, reduceByBasis_eq_sub_sum U hU]
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem reduceByBasis_pivot_zero {N : ℕ} {F : Type*} [Field F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (v : Fin N → F) (k : Fin U.length) :
    reduceByBasis U v (U[k]).1 = 0 := by
  rw [reduceByBasis_eq_sub_sum U hU]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hU.2, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]

theorem isRREF_insertRREF {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (v : Fin N → F) :
    IsRREF (insertRREF U v) := by
  unfold insertRREF
  dsimp only
  cases hfn : firstNonzero (reduceByBasis U v) with
  | none => exact hU
  | some j =>
    set y := reduceByBasis U v
    have hyj : y j ≠ 0 := (firstNonzero_spec hfn).1
    have hj_not_mem : j ∉ U.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      exact hyj (reduceByBasis_pivot_zero hU v ⟨k, hk⟩)
    set u : Fin N → F := (y j)⁻¹ • y
    have huj : u j = 1 := by simp [u, inv_mul_cancel₀ hyj]
    have hu_piv (k : Fin U.length) : u (U[k]).1 = 0 := by
      simp only [u, y, Pi.smul_apply, smul_eq_mul, reduceByBasis_pivot_zero hU v k, mul_zero]
    set U' := U.map fun p => (p.1, p.2 - p.2 j • u)
    have hU'len : U'.length = U.length := List.length_map _
    have hlen : (U' ++ [(j, u)]).length = U.length + 1 := by simp [U']
    constructor
    · have hmap : (U' ++ [(j, u)]).map Prod.fst = U.map Prod.fst ++ [j] := by
        simp [U', Function.comp_def]
      rw [hmap, List.nodup_append]
      exact ⟨hU.1, List.nodup_singleton j, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; intro h; exact hj_not_mem (h ▸ ha)⟩
    · intro i k
      have hget_l (idx : Fin (U' ++ [(j, u)]).length) (hidx : idx.val < U.length) :
          (U' ++ [(j, u)])[idx] =
            ((U[idx.val]'hidx).1, (U[idx.val]'hidx).2 - (U[idx.val]'hidx).2 j • u) := by
        change (U' ++ [(j, u)])[idx.val]'idx.isLt = _
        rw [List.getElem_append_left (by omega : idx.val < U'.length)]
        simp [U']
      have hget_r (idx : Fin (U' ++ [(j, u)]).length) (hidx : ¬ idx.val < U.length) :
          (U' ++ [(j, u)])[idx] = (j, u) := by
        have heq : idx.val = U'.length := by have := idx.isLt; omega
        change (U' ++ [(j, u)])[idx.val]'idx.isLt = _
        simp [heq]
      by_cases hi : i.val < U.length
      · rw [hget_l i hi]
        by_cases hk : k.val < U.length
        · rw [hget_l k hk]
          have hu0 : u (U[k.val]'hk).1 = 0 := hu_piv ⟨k.val, hk⟩
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0, mul_zero, sub_zero]
          have h := hU.2 ⟨i.val, hi⟩ ⟨k.val, hk⟩
          simpa [Fin.ext_iff] using h
        · have hne : i ≠ k := Fin.ne_of_val_ne (by omega)
          rw [hget_r k hk, ite_eq_right_of_eq_false _ _ (eq_false hne)]
          simp [huj]
      · rw [hget_r i hi]
        by_cases hk : k.val < U.length
        · have hne : i ≠ k := Fin.ne_of_val_ne (by omega)
          rw [hget_l k hk, ite_eq_right_of_eq_false _ _ (eq_false hne)]
          exact hu_piv ⟨k.val, hk⟩
        · have hi1 : i.val < U.length + 1 := hlen ▸ i.isLt
          have hk1 : k.val < U.length + 1 := hlen ▸ k.isLt
          have heq : i = k := Fin.ext (by omega)
          rw [hget_r k hk, ite_eq_left_of_eq_true _ _ (eq_true heq)]
          exact huj

theorem isRREF_rrefBasis {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (dirs : List (Fin N → F)) : IsRREF (rrefBasis dirs) := by
  unfold rrefBasis
  have haux : ∀ (U : List (Fin N × (Fin N → F))), IsRREF U →
      ∀ (ds : List (Fin N → F)), IsRREF (ds.foldl insertRREF U) := by
    intro U hU ds
    induction ds generalizing U with
    | nil => exact hU
    | cons d ds ih => exact ih _ (isRREF_insertRREF hU d)
  exact haux [] ⟨by simp, fun i => Fin.elim0 i⟩ dirs

/-- Span of the basis rows of `U`: all `∑ i, c i • (U[i]).2`. -/
@[expose] def InBasisSpan {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (v : Fin N → F) : Prop :=
  ∃ c : Fin U.length → F, v = ∑ i : Fin U.length, c i • (U[i]).2

theorem inBasisSpan_iff_reduce_zero {N : ℕ} {F : Type*} [Field F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (v : Fin N → F) :
    InBasisSpan U v ↔ reduceByBasis U v = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [reduceByBasis_eq_sub_sum U hU]
    have hcoeff (i : Fin U.length) : (∑ k : Fin U.length, c k • (U[k]).2) (U[i]).1 = c i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hU.2, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcoeff, sub_self]
  · intro h0
    rw [reduceByBasis_eq_sub_sum U hU, sub_eq_zero] at h0
    exact ⟨fun i => v (U[i]).1, h0⟩

theorem inBasisSpan_insertRREF_of_mem {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (_hU : IsRREF U) (v x : Fin N → F)
    (hx : InBasisSpan U x) : InBasisSpan (insertRREF U v) x := by
  unfold insertRREF
  dsimp only
  cases hfn : firstNonzero (reduceByBasis U v) with
  | none => exact hx
  | some j =>
    obtain ⟨c, rfl⟩ := hx
    set y := reduceByBasis U v
    set u : Fin N → F := (y j)⁻¹ • y
    set U' := U.map fun p => (p.1, p.2 - p.2 j • u)
    have hU'len : U'.length = U.length := List.length_map _
    have hlen : (U' ++ [(j, u)]).length = U.length + 1 := by simp [U']
    let c' : Fin (U' ++ [(j, u)]).length → F := fun i =>
      if h : i.val < U.length then c ⟨i.val, h⟩
      else ∑ k : Fin U.length, c k * (U[k]).2 j
    refine ⟨c', ?_⟩
    let eqv : Fin (U' ++ [(j, u)]).length ≃ Fin (U.length + 1) := finCongr hlen
    have hsum_eq : (∑ i : Fin (U' ++ [(j, u)]).length, c' i • ((U' ++ [(j, u)])[i]).2) =
        ∑ i : Fin (U.length + 1),
          (if h : i.val < U.length then c ⟨i.val, h⟩
            else ∑ k : Fin U.length, c k * (U[k]).2 j) •
            ((U' ++ [(j, u)])[i.val]'(by omega)).2 :=
      Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    rw [hsum_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last]
    have hright : ((U' ++ [(j, u)])[U.length]'(by omega)).2 = u := by
      simp [List.getElem_append_right (by omega : U'.length ≤ U.length), hU'len]
    rw [hright]
    have hleft (i : Fin U.length) :
        ((U' ++ [(j, u)])[i.val]'(by omega)).2 = (U[i]).2 - (U[i]).2 j • u := by
      rw [List.getElem_append_left (by omega)]
      simp [U']
    simp_rw [hleft, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
    simp

theorem inBasisSpan_insertRREF_self {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (v : Fin N → F) :
    InBasisSpan (insertRREF U v) v := by
  have hy_decomp : v = (∑ i : Fin U.length, v (U[i]).1 • (U[i]).2) + reduceByBasis U v := by
    rw [reduceByBasis_eq_sub_sum U hU]; abel
  have hbase : InBasisSpan (insertRREF U v) (∑ i : Fin U.length, v (U[i]).1 • (U[i]).2) :=
    inBasisSpan_insertRREF_of_mem hU v _ ⟨fun i => v (U[i]).1, rfl⟩
  have hW : IsRREF (insertRREF U v) := isRREF_insertRREF hU v
  have hrem : InBasisSpan (insertRREF U v) (reduceByBasis U v) := by
    unfold insertRREF
    dsimp only
    cases hfn : firstNonzero (reduceByBasis U v) with
    | none =>
      have hy0 : reduceByBasis U v = 0 := (firstNonzero_eq_none_iff _).mp hfn
      rw [hy0]; exact ⟨fun _ => 0, by simp⟩
    | some j =>
      set y := reduceByBasis U v
      have hyj : y j ≠ 0 := (firstNonzero_spec hfn).1
      set u : Fin N → F := (y j)⁻¹ • y
      set U' := U.map fun p => (p.1, p.2 - p.2 j • u)
      have hU'len : U'.length = U.length := List.length_map _
      refine ⟨fun i => if i.val = U.length then y j else 0, ?_⟩
      have hidx : U.length < (U' ++ [(j, u)]).length := by simp [U']
      symm
      rw [Finset.sum_eq_single ⟨U.length, hidx⟩]
      · have hget : ((U' ++ [(j, u)])[U.length]'hidx).2 = u := by
          simp [List.getElem_append_right (by omega : U'.length ≤ U.length), hU'len]
        change (if U.length = U.length then y j else 0) • ((U' ++ [(j, u)])[U.length]'hidx).2 = y
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hget]
        simp [u, smul_smul, mul_inv_cancel₀ hyj]
      · intro i _ hne
        have : i.val ≠ U.length := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [inBasisSpan_iff_reduce_zero hW] at hbase hrem ⊢
  conv_lhs => arg 2; rw [hy_decomp]
  rw [reduceByBasis_linear_add hW, hbase, hrem, add_zero]

theorem mem_inBasisSpan_rrefBasis {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (dirs : List (Fin N → F)) : ∀ v ∈ dirs, InBasisSpan (rrefBasis dirs) v := by
  unfold rrefBasis
  have haux : ∀ (U : List (Fin N × (Fin N → F))), IsRREF U → ∀ (ds : List (Fin N → F)),
      (∀ x, InBasisSpan U x → InBasisSpan (ds.foldl insertRREF U) x) ∧
        ∀ v ∈ ds, InBasisSpan (ds.foldl insertRREF U) v := by
    intro U hU ds
    induction ds generalizing U with
    | nil => exact ⟨fun _ hx => hx, by simp⟩
    | cons d ds ih =>
      have ⟨hmono, hmem⟩ := ih (insertRREF U d) (isRREF_insertRREF hU d)
      refine ⟨fun x hx => hmono x (inBasisSpan_insertRREF_of_mem hU d x hx), fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hmono v (inBasisSpan_insertRREF_self hU v)
      · exact hmem v hv'
  exact (haux [] ⟨by simp, fun i => Fin.elim0 i⟩ dirs).2

theorem rrefBasis_length_le {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (dirs : List (Fin N → F)) : (rrefBasis dirs).length ≤ dirs.length := by
  unfold rrefBasis
  have haux (U : List (Fin N × (Fin N → F))) (ds : List (Fin N → F)) :
      (ds.foldl insertRREF U).length ≤ U.length + ds.length := by
    induction ds generalizing U with
    | nil => simp
    | cons d ds ih =>
      have hstep : (insertRREF U d).length ≤ U.length + 1 := by
        unfold insertRREF
        dsimp only
        cases firstNonzero (reduceByBasis U d) <;> simp
      have := ih (insertRREF U d)
      simp only [List.foldl_cons, List.length_cons]
      omega
  simpa using haux [] dirs

/-- Canonical representative of `z ∈ F^N` modulo `w + span(U)` and nonzero scalar scaling:
returns `(false, 0)` iff `z ∈ w + span(U)`, and `(true, e_z)` otherwise where `e_z` has
leading nonzero entry `1` and vanishes on all pivot columns of `U`. -/
@[expose] def canonRep {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (U : List (Fin N × (Fin N → F))) (w z : Fin N → F) : Bool × (Fin N → F) :=
  let y := reduceByBasis U (z - w)
  match firstNonzero y with
  | none => (false, 0)
  | some j => (true, (y j)⁻¹ • y)

theorem canonRep_eq {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (U : List (Fin N × (Fin N → F))) (w z : Fin N → F) :
    canonRep U w z =
      let y := reduceByBasis U (z - w)
      match firstNonzero y with
      | none => (false, 0)
      | some j => (true, (y j)⁻¹ • y) := rfl

/-- Point in `B(e_z)` with coordinates `t : Fin (U.length + 1) → F`. -/
@[expose] def pointOfCoords {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (w e : Fin N → F) (t : Fin (U.length + 1) → F) :
    Fin N → F :=
  w + (∑ i : Fin U.length, t i.castSucc • (U[i]).2) + t (Fin.last U.length) • e

theorem pointOfCoords_eq {N : ℕ} {F : Type*} [Field F]
    (U : List (Fin N × (Fin N → F))) (w e : Fin N → F) (t : Fin (U.length + 1) → F) :
    pointOfCoords U w e t =
      w + (∑ i : Fin U.length, t i.castSucc • (U[i]).2) + t (Fin.last U.length) • e := rfl

/-- Exact coordinate extraction for any `z'` in the fiber `canonRep U w z' = (true, e)`. -/
theorem canonRep_pointOfCoords {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (w z : Fin N → F)
    {e : Fin N → F} (hz : canonRep U w z = (true, e))
    (t : Fin (U.length + 1) → F) (ht : t (Fin.last U.length) ≠ 0) :
    canonRep U w (pointOfCoords U w e t) = (true, e) := by
  unfold canonRep at hz ⊢
  dsimp only at hz ⊢
  cases hfn : firstNonzero (reduceByBasis U (z - w)) with
  | none => simp [hfn] at hz
  | some j =>
    simp only [hfn, Prod.mk.injEq, true_and] at hz
    set yz := reduceByBasis U (z - w)
    have hyzj : yz j ≠ 0 := (firstNonzero_spec hfn).1
    have he_eq : e = (yz j)⁻¹ • yz := hz.symm
    have hred_span : reduceByBasis U (∑ i : Fin U.length, t i.castSucc • (U[i]).2) = 0 :=
      (inBasisSpan_iff_reduce_zero hU _).mp ⟨fun i => t i.castSucc, rfl⟩
    have hred_e : reduceByBasis U e = e := by
      have h0 : ∀ i : Fin U.length, yz (U[i]).1 = 0 := reduceByBasis_pivot_zero hU (z - w)
      have hyz_id : reduceByBasis U yz = yz := by
        rw [reduceByBasis_eq_sub_sum U hU yz]
        simp_rw [h0]
        simp
      rw [he_eq, reduceByBasis_linear_smul hU, hyz_id]
    have hdiff : pointOfCoords U w e t - w =
        (∑ i : Fin U.length, t i.castSucc • (U[i]).2) + t (Fin.last U.length) • e := by
      unfold pointOfCoords; abel
    have hred : reduceByBasis U (pointOfCoords U w e t - w) = t (Fin.last U.length) • e := by
      rw [hdiff, reduceByBasis_linear_add hU, hred_span, zero_add,
        reduceByBasis_linear_smul hU, hred_e]
    rw [hred]
    have hej : e j = 1 := by simp [he_eq, inv_mul_cancel₀ hyzj]
    have hfn' : firstNonzero (t (Fin.last U.length) • e) = some j := by
      have hspec := firstNonzero_spec hfn
      have hnonzero : (t (Fin.last U.length) • e) j ≠ 0 := by simp [hej, ht]
      have hprev : ∀ i : Fin N, i < j → (t (Fin.last U.length) • e) i = 0 := fun i hij => by
        simp [he_eq, hspec.2 i hij]
      cases hfn2 : firstNonzero (t (Fin.last U.length) • e) with
      | none =>
        have := (firstNonzero_eq_none_iff _).mp hfn2
        exact absurd (congrFun this j) hnonzero
      | some j' =>
        have hspec2 := firstNonzero_spec hfn2
        congr 1
        rcases lt_trichotomy j' j with hlt | heq | hgt
        · exact absurd (hprev j' hlt) hspec2.1
        · exact heq
        · exact absurd (hspec2.2 j hgt) hnonzero
    rw [hfn']
    simp [hej, smul_smul, inv_mul_cancel₀ ht]

/-- Every point `z'` with `canonRep U w z' = (true, e)` has unique coordinates `t` with
`t_r ≠ 0`. -/
theorem existsUnique_pointOfCoords {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (w z : Fin N → F)
    {e : Fin N → F} (hz : canonRep U w z = (true, e))
    {z' : Fin N → F} (hz' : canonRep U w z' = (true, e)) :
    ∃! t : Fin (U.length + 1) → F, t (Fin.last U.length) ≠ 0 ∧ pointOfCoords U w e t = z' := by
  unfold canonRep at hz hz'
  dsimp only at hz hz'
  cases hfn : firstNonzero (reduceByBasis U (z - w)) with
  | none => simp [hfn] at hz
  | some j =>
    simp only [hfn, Prod.mk.injEq, true_and] at hz
    have hyj : reduceByBasis U (z - w) j ≠ 0 := (firstNonzero_spec hfn).1
    have he_eq : e = (reduceByBasis U (z - w) j)⁻¹ • reduceByBasis U (z - w) := hz.symm
    have hej : e j = 1 := by simp [he_eq, inv_mul_cancel₀ hyj]
    have he_piv (i : Fin U.length) : e (U[i]).1 = 0 := by
      simp only [he_eq, Pi.smul_apply, smul_eq_mul, reduceByBasis_pivot_zero hU (z - w) i,
        mul_zero]
    cases hfn' : firstNonzero (reduceByBasis U (z' - w)) with
    | none => simp [hfn'] at hz'
    | some j' =>
      simp only [hfn', Prod.mk.injEq, true_and] at hz'
      have hyj' : reduceByBasis U (z' - w) j' ≠ 0 := (firstNonzero_spec hfn').1
      have hred_eq : reduceByBasis U (z' - w) = reduceByBasis U (z' - w) j' • e := by
        rw [← hz', smul_smul, mul_inv_cancel₀ hyj', one_smul]
      let t₀ : Fin (U.length + 1) → F :=
        Fin.snoc (fun i : Fin U.length => (z' - w) (U[i]).1) (reduceByBasis U (z' - w) j')
      refine ⟨t₀, ⟨by simpa [t₀, Fin.snoc_last] using hyj', ?_⟩, ?_⟩
      · unfold pointOfCoords
        simp only [t₀, Fin.snoc_castSucc, Fin.snoc_last, ← hred_eq]
        rw [reduceByBasis_eq_sub_sum U hU (z' - w)]
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rintro t ⟨_, hpt⟩
        have hdiff : z' - w =
            (∑ i : Fin U.length, t i.castSucc • (U[i]).2) + t (Fin.last U.length) • e := by
          rw [← hpt]; unfold pointOfCoords; abel
        funext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · have hred_t : reduceByBasis U (z' - w) = t (Fin.last U.length) • e := by
            have hspan : reduceByBasis U (∑ i : Fin U.length, t i.castSucc • (U[i]).2) = 0 :=
              (inBasisSpan_iff_reduce_zero hU _).mp ⟨fun i => t i.castSucc, rfl⟩
            have hrede : reduceByBasis U e = e := by
              have h0 : ∀ i : Fin U.length, reduceByBasis U (z - w) (U[i]).1 = 0 :=
                reduceByBasis_pivot_zero hU (z - w)
              have hyz_id : reduceByBasis U (reduceByBasis U (z - w)) =
                reduceByBasis U (z - w) := by
                rw [reduceByBasis_eq_sub_sum U hU (reduceByBasis U (z - w))]
                simp_rw [h0]
                simp
              rw [he_eq, reduceByBasis_linear_smul hU, hyz_id]
            rw [hdiff, reduceByBasis_linear_add hU, hspan, zero_add,
              reduceByBasis_linear_smul hU, hrede]
          have hj_eq := congrFun (hred_t.symm.trans hred_eq) j
          simp only [Pi.smul_apply, smul_eq_mul, hej, mul_one] at hj_eq
          simpa [t₀, Fin.snoc_last] using hj_eq
        · have hi_eq := congrFun hdiff (U[i]).1
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hU.2,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            he_piv i, add_zero] at hi_eq
          simpa [t₀, Fin.snoc_castSucc] using hi_eq.symm

/-- Any 3D affine cube `(z + v₀) + span(v₁, v₂, v₃)` with `v₀, v₁, v₂, v₃ ∈ span(U)` and
`canonRep U w z = (true, e)` lies completely inside the fiber `B(e) \ A`. -/
theorem canonRep_affine_cube_eq {N : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {U : List (Fin N × (Fin N → F))} (hU : IsRREF U) (w z : Fin N → F)
    {e : Fin N → F} (hz : canonRep U w z = (true, e))
    {v₀ v₁ v₂ v₃ : Fin N → F}
    (hv₀ : InBasisSpan U v₀) (hv₁ : InBasisSpan U v₁)
    (hv₂ : InBasisSpan U v₂) (hv₃ : InBasisSpan U v₃) (a b c : F) :
    canonRep U w (z + v₀ + a • v₁ + b • v₂ + c • v₃) = (true, e) := by
  have hred0 : reduceByBasis U (v₀ + a • v₁ + b • v₂ + c • v₃) = 0 := by
    rw [reduceByBasis_linear_add hU, reduceByBasis_linear_add hU, reduceByBasis_linear_add hU,
      reduceByBasis_linear_smul hU, reduceByBasis_linear_smul hU, reduceByBasis_linear_smul hU,
      (inBasisSpan_iff_reduce_zero hU v₀).mp hv₀,
      (inBasisSpan_iff_reduce_zero hU v₁).mp hv₁,
      (inBasisSpan_iff_reduce_zero hU v₂).mp hv₂,
      (inBasisSpan_iff_reduce_zero hU v₃).mp hv₃]
    simp
  have hdiff : z + v₀ + a • v₁ + b • v₂ + c • v₃ - w =
      (z - w) + (v₀ + a • v₁ + b • v₂ + c • v₃) := by abel
  unfold canonRep at hz ⊢
  dsimp only at hz ⊢
  rw [hdiff, reduceByBasis_linear_add hU, hred0, add_zero]
  exact hz

end Papers.arxiv_2403_02543
