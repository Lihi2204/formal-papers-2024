module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Sengupta, "Nilpotent polynomials over
   $\mathbb{Z}$", arXiv:2401.01435, https://arxiv.org/abs/2401.01435. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2401_01435.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nilpotent Polynomials over `ℤ`: Section 2 Main Tools

Formalization of Section 2 (`The Main Tools`) of Sayak Sengupta's *Nilpotent polynomials over
$\mathbb{Z}$* (`arXiv:2401.01435v4`) under standard Lean axioms, together with sign conjugation
(`negConj`), scaling reductions, and non-integrality criteria used in the classifications of
$N_2, N_3, N_4$ and in Section 4.

## Main declarations

* `ConsecutiveStepAt`: condition for `k` consecutive `+1` steps from `r` followed by a break at
  `r + k`.
* `consecutiveStepCount_le_stepBound`: if $r > 0$, $r \ne 1$, and `u ∈ N_{r, m}` satisfies
  `ConsecutiveStepAt u r k`, then $k \le C_r$.
* `nodalPoly`, `int_coeff_of_lagrange_eq_eval`, `not_exists_int_poly_of_lagrange`: if `r` has
  pairwise distinct first `n` integer nodes, `p : ℚ[X]` has `degree p < n`, and `q : ℤ[X]` agrees
  with `p` on those `n` nodes, then `p` lies in the image of `ℤ[X] →+* ℚ[X]`.
* `primeDivisors_eval_rat_subset`, `no_int_poly_eval_rat_of_prime_dvd`: if `f : ℤ[X]` evaluates at
  `a / b` to `c / d` with `b ≠ 0`, `d ≠ 0`, and `IsCoprime c d`, then every prime dividing `d`
  divides `b`.
* `negConj`, `negConj_mem_nilpotentIndexDegSet_iff`, `negConj_bijOn_nilpotentIndexDegSet`:
  $v(x) = -u(-x)$ gives a bijection between $N_{r, i}^d$ and $N_{-r, i}^d$.
* `exists_scaleDiv_of_dvd_eval_zero`, `scaleDiv_mem_nilpotentIndexSet`,
  `scaleDiv_of_consecutiveStepAt`: scaling reduction $v(x) = u(ax)/a$ whenever $a \mid u(0)$.

## Source correspondence

* Section 2, `Lemma 2.1` (`Eq. (2.3)`, `main.tex:215-231`): `ConsecutiveStepAt`,
  `exists_consecutiveStepAt_of_nilpotent`, `consecutiveStepCount_le_stepBound`.
* Section 2, `Lemma 2.2` (`main.tex:235-244`): `nodalPoly`, `int_coeff_of_lagrange_eq_eval`,
  `not_exists_int_poly_of_lagrange`, `counterexample_lagrange_non_distinct`.
* Section 2, `Fact 2.3` (`main.tex:249-255`): `primeDivisors_eval_rat_subset`,
  `no_int_poly_eval_rat_of_prime_dvd`, `counterexample_primeDivisors_eval_rat`.
* Section 2, `Fact 2.4` (`main.tex:259-267`): `negConj`, `negConj_involutive`,
  `negConj_mem_nilpotentIndexDegSet_iff`, `negConj_bijOn_nilpotentIndexDegSet`,
  `negConj_mem_nilpotentIndexSet_iff`, `negConj_mem_nilpotentSet_iff`.

## Formalization Notes

* `Lemma 2.2` (`main.tex:235-237`) requires pairwise distinctness of `r₀, …, r_{n-1}`
  (`counterexample_lagrange_non_distinct`).
* `Fact 2.3` (`main.tex:249-251`) writes $P(b) \not\supset P(d)$, whereas both its proof and its
  applications establish $P(d) \subseteq P(b)$ for `b ≠ 0, d ≠ 0`
  (`counterexample_primeDivisors_eval_rat`).
See `Papers/arxiv_2401_01435/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2401_01435

open Polynomial

section Lemma21

/-- Predicate for `k` consecutive `+1` steps from `r : ℤ` under `u : ℤ[X]`:
`u(r + i) = r + i + 1` for all `i < k`, and `u(r + k) ≠ r + k + 1`. -/
def ConsecutiveStepAt (u : ℤ[X]) (r : ℤ) (k : ℕ) : Prop :=
  (∀ i : ℕ, i < k → u.eval (r + i) = r + i + 1) ∧ u.eval (r + k) ≠ r + k + 1

lemma consecutiveStepAt_def (u : ℤ[X]) (r : ℤ) (k : ℕ) :
    ConsecutiveStepAt u r k ↔
      (∀ i : ℕ, i < k → u.eval (r + i) = r + i + 1) ∧ u.eval (r + k) ≠ r + k + 1 :=
  Iff.rfl

/-- Under `ConsecutiveStepAt u r k`, the `i`-th iterate of `u` at `r` equals `r + i`
for every `i ≤ k`. -/
lemma iterate_eval_eq_add_of_le {u : ℤ[X]} {r : ℤ} {k : ℕ} (hk : ConsecutiveStepAt u r k)
    {i : ℕ} (hi : i ≤ k) :
    (fun x ↦ u.eval x)^[i] r = r + i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hi), hk.1 j hi]
    push_cast
    ring

/-- Under `ConsecutiveStepAt u r k` and `r > 0`, `u^[i](r) ≠ 0` for all `i ≤ k`,
so `k < nilpotencyIndex u r` whenever `u ∈ nilpotentSet r`. -/
lemma lt_nilpotencyIndex_of_consecutiveStepAt {u : ℤ[X]} {r : ℤ} (hr : 0 < r)
    {k : ℕ} (hk : ConsecutiveStepAt u r k) (hu : u ∈ nilpotentSet r) :
    k < nilpotencyIndex u r := by
  rw [mem_nilpotentSet_iff] at hu
  by_contra hle
  push Not at hle
  have hm0 : (fun x ↦ u.eval x)^[nilpotencyIndex u r] r = 0 :=
    iterate_eval_nilpotencyIndex hu
  rw [iterate_eval_eq_add_of_le hk hle] at hm0
  omega

/-- Every polynomial `u ∈ nilpotentSet r` with `r > 0` admits a `k : ℕ` satisfying
`ConsecutiveStepAt u r k`. -/
lemma exists_consecutiveStepAt_of_nilpotent {u : ℤ[X]} {r : ℤ} (hr : 0 < r)
    (hu : u ∈ nilpotentSet r) :
    ∃ k : ℕ, ConsecutiveStepAt u r k := by
  rw [mem_nilpotentSet_iff, isNilpotentAt_iff] at hu
  by_contra hnone
  push Not at hnone
  have h_all : ∀ n : ℕ, u.eval (r + n) = r + n + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra hne
      apply hnone n
      exact ⟨fun i hi ↦ ih i hi, hne⟩
  have h_iter : ∀ n : ℕ, (fun x ↦ u.eval x)^[n] r = r + n := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, h_all j]
      push_cast
      ring
  obtain ⟨m, _, hm⟩ := hu
  rw [h_iter m] at hm
  omega

/-- If `u(r + i) = r + i + 1` for all `i < k`, then `(∏ i ∈ Finset.range k, (X - C (r + i)))`
divides `u - (X + 1)`. -/
lemma prod_X_sub_C_dvd_sub_X_add_one {u : ℤ[X]} {r : ℤ} {k : ℕ}
    (hk : ∀ i : ℕ, i < k → u.eval (r + i) = r + i + 1) :
    (∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))) ∣ (u - (X + 1)) := by
  have hind : ∀ m : ℕ, m ≤ k →
      (∏ i ∈ Finset.range m, (X - C (r + (i : ℤ)))) ∣ (u - (X + 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ]
      obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hm)
      have hroot : (u - (X + 1)).eval (r + (j : ℤ)) = 0 := by
        simp [hk j hm]
      rw [hq, eval_mul, mul_eq_zero] at hroot
      rcases hroot with hprod | hq0
      · exfalso
        rw [eval_prod, Finset.prod_eq_zero_iff] at hprod
        obtain ⟨i, hi_mem, hi0⟩ := hprod
        rw [Finset.mem_range] at hi_mem
        simp only [eval_sub, eval_X, eval_C] at hi0
        omega
      · obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0
        exact ⟨q', by rw [hq, hq']; ring⟩
  exact hind k le_rfl

/-- Factorization of `u` satisfying `ConsecutiveStepAt u r k`:
`u = (X + 1) + (∏ i ∈ range k, (X - C (r + i))) * g` with `g.eval (r + k) ≠ 0`, so
`iterDiff u r k = 1 + k! * g(r + k)` and `|iterDiff u r k| ≥ k! - 1`. -/
lemma eq_add_prod_mul_of_consecutiveStepAt {u : ℤ[X]} {r : ℤ} {k : ℕ}
    (hk : ConsecutiveStepAt u r k) :
    ∃ g : ℤ[X],
      u = (X + 1) + (∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))) * g ∧
      g.eval (r + k) ≠ 0 ∧
      iterDiff u r k = 1 + (k.factorial : ℤ) * g.eval (r + k) ∧
      ((k.factorial : ℤ) - 1) ≤ |iterDiff u r k| := by
  obtain ⟨g, hg⟩ := prod_X_sub_C_dvd_sub_X_add_one hk.1
  have hu : u = (X + 1) + (∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))) * g := by
    rw [← hg]
    ring
  have hprod_eval :
      (∏ i ∈ Finset.range k, (X - C (r + (i : ℤ)))).eval (r + k) = (k.factorial : ℤ) := by
    rw [eval_prod]
    have hshift : ∀ m : ℕ,
        ∏ i ∈ Finset.range m, ((X - C (r + (i : ℤ))).eval (r + m)) = (m.factorial : ℤ) := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ']
        have hhead :
            (∏ i ∈ Finset.range j, (X - C (r + ((i + 1 : ℕ) : ℤ))).eval (r + ((j + 1 : ℕ) : ℤ))) =
              (∏ i ∈ Finset.range j, (X - C (r + (i : ℤ))).eval (r + j)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [eval_sub, eval_X, eval_C]
          push_cast
          ring
        rw [hhead, ih]
        simp only [eval_sub, eval_X, eval_C, Nat.cast_zero, add_zero, add_sub_cancel_left]
        rw [Nat.factorial_succ]
        push_cast
        ring
    exact hshift k
  have heval_rk : u.eval (r + k) = (r + k + 1) + (k.factorial : ℤ) * g.eval (r + k) := by
    conv_lhs => rw [hu]
    simp only [eval_add, eval_X, eval_one, eval_mul, hprod_eval]
  have hg0 : g.eval (r + k) ≠ 0 := by
    intro h0
    apply hk.2
    rw [heval_rk, h0]
    ring
  have hid : iterDiff u r k = 1 + (k.factorial : ℤ) * g.eval (r + k) := by
    rw [iterDiff_def, Function.iterate_succ_apply',
      iterate_eval_eq_add_of_le hk le_rfl, heval_rk]
    ring
  have habs_g : 1 ≤ |g.eval (r + k)| := Int.one_le_abs hg0
  have htri : ((k.factorial : ℤ) - 1) ≤ |1 + (k.factorial : ℤ) * g.eval (r + k)| := by
    have hfac_mul : (k.factorial : ℤ) ≤ |(k.factorial : ℤ) * g.eval (r + k)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) habs_g
    have h1 := abs_sub_abs_le_abs_sub ((k.factorial : ℤ) * g.eval (r + k)) (-1 : ℤ)
    have h2 : (k.factorial : ℤ) * g.eval (r + k) - (-1 : ℤ) =
        1 + (k.factorial : ℤ) * g.eval (r + k) := by ring
    rw [h2, abs_neg, abs_one] at h1
    linarith
  exact ⟨g, hu, hg0, hid, by rw [hid]; exact htri⟩

/-- For any integer `r > 0` with `r ≠ 1`, if `u ∈ nilpotentIndexSet r m` satisfies
`ConsecutiveStepAt u r k`, then `k ≤ nilpotentStepBound r`. -/
theorem consecutiveStepCount_le_stepBound {r : ℤ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) {m : ℕ}
    {u : ℤ[X]} (hu : u ∈ nilpotentIndexSet r m) {k : ℕ} (hk : ConsecutiveStepAt u r k) :
    k ≤ nilpotentStepBound r := by
  have hr2 : 2 ≤ r := by omega
  obtain ⟨hu_nil, hu_idx⟩ := mem_nilpotentIndexSet_iff.mp hu
  have hkm : k < m := by
    rw [← hu_idx]
    exact lt_nilpotencyIndex_of_consecutiveStepAt hr_pos hk (mem_nilpotentSet_iff.mpr hu_nil)
  have hm_zero : (fun x ↦ u.eval x)^[m] r = 0 := by
    rw [← hu_idx]
    exact iterate_eval_nilpotencyIndex hu_nil
  have hdvd : iterDiff u r k ∣ (r + k) := by
    have h := iterDiff_dvd_iterate hkm.le hm_zero
    rwa [iterate_eval_eq_add_of_le hk le_rfl] at h
  obtain ⟨g, _, _, _, hge⟩ := eq_add_prod_mul_of_consecutiveStepAt hk
  have hid_ne : iterDiff u r k ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have hid_le : |iterDiff u r k| ≤ |r + k| := by
    have hd : (iterDiff u r k).natAbs ∣ (r + k).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hnat : (iterDiff u r k).natAbs ≤ (r + k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) hd
    simpa only [← Int.natCast_natAbs] using Int.ofNat_le.mpr hnat
  rw [abs_of_pos (by omega : 0 < r + k)] at hid_le
  have hbound : ((k.factorial : ℤ) - k - 1) ≤ r := by linarith
  exact le_nilpotentStepBound hr_pos.le hbound

end Lemma21

section Lemma22

/-- Monic nodal polynomial `(X - r₀) ⋯ (X - r_{n-1})`. -/
noncomputable def nodalPoly (R : Type*) [CommRing R] {n : ℕ} (r : Fin n → R) : R[X] :=
  ∏ i : Fin n, (X - C (r i))

lemma monic_nodalPoly (R : Type*) [CommRing R] {n : ℕ} (r : Fin n → R) :
    (nodalPoly R r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

lemma nodalPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (r : Fin n → R) :
    (nodalPoly R r).map φ = nodalPoly S (fun i ↦ φ (r i)) := by
  simp [nodalPoly, Polynomial.map_prod]

lemma natDegree_nodalPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (r : Fin n → R) :
    (nodalPoly R r).natDegree = n := by
  rw [nodalPoly, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp

private lemma prod_dvd_of_eval_eq {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {r : Fin n → R} (hr : Pairwise (fun i j ↦ r i ≠ r j)) {h : R[X]}
    (heval : ∀ i : Fin n, h.eval (r i) = 0) :
    nodalPoly R r ∣ h := by
  classical
  have hs : ∀ S : Finset (Fin n), (∏ i ∈ S, (X - C (r i))) ∣ h := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      obtain ⟨q, hq⟩ := ih
      have ha_eval := heval a
      rw [hq, eval_mul, mul_eq_zero] at ha_eval
      rcases ha_eval with hprod | hq0
      · exfalso
        rw [eval_prod, Finset.prod_eq_zero_iff] at hprod
        obtain ⟨b, hb_mem, hb0⟩ := hprod
        simp only [eval_sub, eval_X, eval_C] at hb0
        have hab : a ≠ b := fun h_eq ↦ has (h_eq ▸ hb_mem)
        exact hr hab (sub_eq_zero.mp hb0)
      · obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0
        exact ⟨q', by rw [hq, hq']; ring⟩
  exact hs Finset.univ

private lemma isIntCoeff_of_high_coeff_int {f m q : ℚ[X]}
    (hm_monic : m.Monic)
    (hm_int : ∀ j : ℕ, ∃ z : ℤ, (z : ℚ) = m.coeff j)
    (h_high : ∀ j : ℕ, m.natDegree ≤ j → ∃ z : ℤ, (z : ℚ) = q.coeff j)
    (h_eq : m * f = q) :
    ∃ f₀ : ℤ[X], f₀.map (Int.castRingHom ℚ) = f := by
  classical
  have h_coeff : ∀ j : ℕ, ∃ z : ℤ, (z : ℚ) = f.coeff j := by
    by_contra hnot
    let S := (Finset.range (f.natDegree + 1)).filter
      fun k : ℕ ↦ ¬ ∃ z : ℤ, (z : ℚ) = f.coeff k
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnot
      intro j
      by_cases hj : j ≤ f.natDegree
      · by_contra hbad
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbad⟩
        rw [hempty] at hj_mem
        simp at hj_mem
      · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hj)]⟩
    let l := S.max' hSne
    have hl_mem : l ∈ S := Finset.max'_mem S hSne
    have hl_bad : ¬ ∃ z : ℤ, (z : ℚ) = f.coeff l := (Finset.mem_filter.mp hl_mem).2
    have h_gt_int : ∀ j : ℕ, l < j → ∃ z : ℤ, (z : ℚ) = f.coeff j := by
      intro j hj
      by_cases hj_le : j ≤ f.natDegree
      · by_contra hj_bad
        have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_bad⟩
        have hle := Finset.le_max' S j hj_mem
        omega
      · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hj_le)]⟩
    let d := m.natDegree
    have h_sum := congrArg (fun p : ℚ[X] ↦ p.coeff (d + l)) h_eq
    rw [coeff_mul] at h_sum
    have hsplit :
        (∑ x ∈ Finset.antidiagonal (d + l), m.coeff x.1 * f.coeff x.2) =
          m.coeff d * f.coeff l +
          ∑ x ∈ (Finset.antidiagonal (d + l)).erase (d, l), m.coeff x.1 * f.coeff x.2 := by
      have hmem : (d, l) ∈ Finset.antidiagonal (d + l) := Finset.mem_antidiagonal.mpr rfl
      rw [← Finset.add_sum_erase _ _ hmem]
    have h_rest_int : ∃ z : ℤ, (z : ℚ) =
        ∑ x ∈ (Finset.antidiagonal (d + l)).erase (d, l), m.coeff x.1 * f.coeff x.2 := by
      have h_term : ∀ x ∈ (Finset.antidiagonal (d + l)).erase (d, l),
          ∃ z : ℤ, (z : ℚ) = m.coeff x.1 * f.coeff x.2 := by
        intro x hx
        have hx_ne : x ≠ (d, l) := (Finset.mem_erase.mp hx).1
        have hx_sum : x.1 + x.2 = d + l := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        rcases lt_trichotomy x.2 l with hlt | heq | hgt
        · have hx1 : d < x.1 := by omega
          have hm0 : m.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt hx1
          exact ⟨0, by simp [hm0]⟩
        · exfalso
          apply hx_ne
          ext <;> omega
        · obtain ⟨zm, hzm⟩ := hm_int x.1
          obtain ⟨zf, hzf⟩ := h_gt_int x.2 hgt
          exact ⟨zm * zf, by push_cast; rw [hzm, hzf]⟩
      have h_fin_sum : ∀ T : Finset (ℕ × ℕ),
          (∀ x ∈ T, ∃ z : ℤ, (z : ℚ) = m.coeff x.1 * f.coeff x.2) →
          ∃ z : ℤ, (z : ℚ) = ∑ x ∈ T, m.coeff x.1 * f.coeff x.2 := by
        intro T hT
        induction T using Finset.induction with
        | empty => exact ⟨0, by simp⟩
        | @insert a s has ih =>
          rw [Finset.sum_insert has]
          obtain ⟨za, hza⟩ := hT a (Finset.mem_insert_self a s)
          obtain ⟨zs, hzs⟩ := ih fun y hy ↦ hT y (Finset.mem_insert_of_mem hy)
          exact ⟨za + zs, by push_cast; rw [hza, hzs]⟩
      exact h_fin_sum _ h_term
    obtain ⟨zq, hzq⟩ := h_high (d + l) (Nat.le_add_right d l)
    obtain ⟨zr, hzr⟩ := h_rest_int
    have hlead : m.coeff d = 1 := hm_monic.leadingCoeff
    rw [hsplit, hlead, one_mul] at h_sum
    apply hl_bad
    refine ⟨zq - zr, ?_⟩
    push_cast
    linarith
  let c : ℕ → ℤ := fun x ↦ Classical.choose (h_coeff x)
  refine ⟨∑ k ∈ Finset.range (f.natDegree + 1), C (c k) * X ^ k, ?_⟩
  ext k
  rw [Polynomial.map_sum]
  have hterm : ∀ x : ℕ,
      (map (Int.castRingHom ℚ) (C (c x) * X ^ x)).coeff k =
        if k = x then (c x : ℚ) else 0 := by
    intro x
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eq_intCast,
      coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  have hmap_sum :
      (∑ i ∈ Finset.range (f.natDegree + 1),
        map (Int.castRingHom ℚ) (C (c i) * X ^ i)).coeff k =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        if k = i then (c i : ℚ) else 0 := by
    induction Finset.range (f.natDegree + 1) using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, coeff_add, ih, Finset.sum_insert has, hterm a]
  rw [hmap_sum]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      exact Classical.choose_spec (h_coeff k)
    · intro b _ hbk; simp [hbk.symm]
    · intro hk'; exact False.elim (hk' (Finset.mem_range.mpr hk))
  · have h_sum0 :
        (∑ x ∈ Finset.range (f.natDegree + 1),
          if k = x then (c x : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      simp [show k ≠ x by omega]
    rw [h_sum0]
    have hgt : f.natDegree < k := by omega
    exact (coeff_eq_zero_of_natDegree_lt hgt).symm

/-- Let `r : Fin (n + 1) → ℤ` have pairwise distinct first `n` entries `r₀, …, r_{n-1}`, let
`p : ℚ[X]` satisfy `p.degree < n` and `p.eval (r i) = r (i + 1)` for all `i < n`, and suppose
there exists `q : ℤ[X]` with `q.eval (r i) = r (i + 1)` for all `i < n`. Then `p` has integer
coefficients (there exists `p₀ : ℤ[X]` whose image in `ℚ[X]` is `p`). -/
theorem int_coeff_of_lagrange_eq_eval {n : ℕ} {r : Fin (n + 1) → ℤ}
    (hr : Pairwise (fun i j : Fin n ↦ r i.castSucc ≠ r j.castSucc))
    {p : ℚ[X]} (hp_deg : p.degree < n)
    (hp_eval : ∀ i : Fin n, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ))
    {q : ℤ[X]} (hq_eval : ∀ i : Fin n, q.eval (r i.castSucc) = r i.succ) :
    ∃ p₀ : ℤ[X], p₀.map (Int.castRingHom ℚ) = p := by
  let r' : Fin n → ℚ := fun i ↦ (r i.castSucc : ℚ)
  have hr' : Pairwise (fun i j : Fin n ↦ r' i ≠ r' j) := fun i j hij ↦ by
    intro heq
    apply hr hij
    exact Int.cast_injective heq
  let qQ : ℚ[X] := q.map (Int.castRingHom ℚ)
  have hdvd : nodalPoly ℚ r' ∣ (qQ - p) := by
    apply prod_dvd_of_eval_eq hr'
    intro i
    simp only [eval_sub, qQ, r', eval_map]
    have hq_rat : eval₂ (Int.castRingHom ℚ) (r i.castSucc : ℚ) q = (r i.succ : ℚ) := by
      have h1 : eval₂ (Int.castRingHom ℚ) (Int.castRingHom ℚ (r i.castSucc)) q =
          Int.castRingHom ℚ (q.eval (r i.castSucc)) := by
        simp
      rw [eq_intCast] at h1
      rw [hq_eval i] at h1
      exact h1
    rw [hq_rat, hp_eval i, sub_self]
  obtain ⟨f, hf⟩ := hdvd
  let m₀ : ℤ[X] := nodalPoly ℤ (fun i : Fin n ↦ r i.castSucc)
  have hm_map : m₀.map (Int.castRingHom ℚ) = nodalPoly ℚ r' := by
    simpa [m₀, r'] using nodalPoly_map (Int.castRingHom ℚ) (fun i : Fin n ↦ r i.castSucc)
  have hm_deg : (nodalPoly ℚ r').natDegree = n := natDegree_nodalPoly ℚ r'
  have hf_int : ∃ f₀ : ℤ[X], f₀.map (Int.castRingHom ℚ) = f := by
    refine isIntCoeff_of_high_coeff_int (monic_nodalPoly ℚ r') ?_ ?_ hf.symm
    · intro j
      refine ⟨m₀.coeff j, ?_⟩
      rw [← hm_map, coeff_map, eq_intCast]
    · intro j hj
      rw [hm_deg] at hj
      have hp_zero : p.coeff j = 0 := by
        apply coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le hp_deg (WithBot.coe_le_coe.mpr hj)
      refine ⟨q.coeff j, ?_⟩
      simp [qQ, hp_zero]
  obtain ⟨f₀, hf₀⟩ := hf_int
  refine ⟨q - m₀ * f₀, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_mul, hm_map, hf₀]
  rw [← hf]
  ring

/-- If the Lagrange interpolation polynomial
`Lagrange.interpolate Finset.univ (fun i : Fin n ↦ (r i.castSucc : ℚ)) (fun i ↦ (r i.succ : ℚ))`
on pairwise distinct integer nodes `r₀, …, r_{n-1}` does not lie in `ℤ[X]`, then no integer
polynomial `q : ℤ[X]` satisfies `q(rᵢ) = r_{i+1}` for all `i < n`. -/
theorem not_exists_int_poly_of_lagrange {n : ℕ} {r : Fin (n + 1) → ℤ}
    (hr : Pairwise (fun i j : Fin n ↦ r i.castSucc ≠ r j.castSucc))
    (h_not_int : ¬ ∃ p₀ : ℤ[X], p₀.map (Int.castRingHom ℚ) =
      Lagrange.interpolate Finset.univ (fun i : Fin n ↦ (r i.castSucc : ℚ))
        (fun i : Fin n ↦ (r i.succ : ℚ))) :
    ¬ ∃ q : ℤ[X], ∀ i : Fin n, q.eval (r i.castSucc) = r i.succ := by
  rintro ⟨q, hq⟩
  apply h_not_int
  let v : Fin n → ℚ := fun i ↦ (r i.castSucc : ℚ)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    by_contra hne
    apply hr hne
    exact Int.cast_injective hij
  have hdeg : (Lagrange.interpolate Finset.univ v (fun i : Fin n ↦ (r i.succ : ℚ))).degree < n := by
    simpa using Lagrange.degree_interpolate_lt (fun i : Fin n ↦ (r i.succ : ℚ)) hv
  have heval : ∀ i : Fin n,
      (Lagrange.interpolate Finset.univ v (fun j : Fin n ↦ (r j.succ : ℚ))).eval (v i) =
        (r i.succ : ℚ) :=
    fun i ↦ Lagrange.eval_interpolate_at_node _ hv (Finset.mem_univ i)
  exact int_coeff_of_lagrange_eq_eval hr hdeg heval hq

/-- Counterexample showing pairwise distinctness of `r₀, …, r_{n-1}` is required in
`int_coeff_of_lagrange_eq_eval`: for `n = 2`, `r = ![0, 0, 0]`, `p = (1 / 2) * X`, and `q = 0`,
`p.degree < 2` and `q.eval (rᵢ) = p.eval (rᵢ) = r_{i+1}` for all `i < 2`, yet `p ∉ ℤ[X]`. -/
theorem counterexample_lagrange_non_distinct :
    ∃ (r : Fin 3 → ℤ) (p : ℚ[X]) (q : ℤ[X]),
      p.degree < (2 : ℕ) ∧
      (∀ i : Fin 2, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ)) ∧
      (∀ i : Fin 2, q.eval (r i.castSucc) = r i.succ) ∧
      ¬ ∃ p₀ : ℤ[X], p₀.map (Int.castRingHom ℚ) = p := by
  refine ⟨![0, 0, 0], C (1 / 2 : ℚ) * X, 0, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ?_)
    have hdeg1 : (C (1 / 2 : ℚ) * X : ℚ[X]).natDegree ≤ 1 := by simp
    exact Nat.lt_succ_of_le hdeg1
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · rintro ⟨p₀, hp₀⟩
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hp₀
    simp only [coeff_map, eq_intCast, coeff_C_mul, coeff_X_one, mul_one] at hc
    have hmul : (p₀.coeff 1 : ℚ) * 2 = 1 := by linarith
    have hmulZ : p₀.coeff 1 * 2 = 1 := by exact_mod_cast hmul
    omega

end Lemma22

section Fact23

/-- Set $P(n)$ of prime natural numbers dividing an integer `n : ℤ`. -/
def primeDivisors (n : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (p : ℤ) ∣ n}

lemma primeDivisors_def (n : ℤ) :
    primeDivisors n = {p : ℕ | p.Prime ∧ (p : ℤ) ∣ n} :=
  rfl

@[simp, grind =]
lemma mem_primeDivisors_iff {n : ℤ} {p : ℕ} :
    p ∈ primeDivisors n ↔ p.Prime ∧ (p : ℤ) ∣ n :=
  Iff.rfl

/-- If `f : ℤ[X]` satisfies `(f.map (Int.castRingHom ℚ)).eval (a / b) = c / d` with `b ≠ 0`,
`d ≠ 0`, and `IsCoprime c d`, then every prime `p` dividing `d` divides `b`
(equivalently `primeDivisors d ⊆ primeDivisors b`). -/
theorem primeDivisors_eval_rat_subset {f : ℤ[X]} {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hcop : IsCoprime c d)
    (heval : (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) = (c : ℚ) / (d : ℚ)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → (p : ℤ) ∣ b := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let N : ℤ := ∑ i ∈ Finset.range (f.natDegree + 1),
    f.coeff i * a ^ i * b ^ (f.natDegree - i)
  have h_eval_sum : (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        (f.coeff i : ℚ) * ((a : ℚ) / (b : ℚ)) ^ i := by
    rw [eval_map, eval₂_eq_sum_range]
    simp
  have h_sum_eq : (b : ℚ) ^ f.natDegree *
      (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) = (N : ℚ) := by
    rw [h_eval_sum, Finset.mul_sum]
    simp only [N, Int.cast_sum, Int.cast_mul, Int.cast_pow]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp hi
    have hpow : (b : ℚ) ^ f.natDegree = (b : ℚ) ^ i * (b : ℚ) ^ (f.natDegree - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [div_pow, hpow]
    field_simp
  rw [heval] at h_sum_eq
  have h_rat_eq : ((b : ℤ) ^ f.natDegree * c : ℚ) = (N * d : ℚ) := by
    calc ((b : ℤ) ^ f.natDegree * c : ℚ)
        = ((b : ℚ) ^ f.natDegree * ((c : ℚ) / (d : ℚ))) * (d : ℚ) := by
          field_simp
      _ = (N : ℚ) * (d : ℚ) := by rw [h_sum_eq]
  have h_int_eq : (b : ℤ) ^ f.natDegree * c = N * d := by
    exact_mod_cast h_rat_eq
  intro p hp hpd
  have hp_dvd_prod : (p : ℤ) ∣ (b : ℤ) ^ f.natDegree * c := by
    rw [h_int_eq]
    exact dvd_mul_of_dvd_right hpd N
  have hp_not_dvd_c : ¬ ((p : ℤ) ∣ c) := by
    intro hpc
    have hp_dvd_one : (p : ℤ) ∣ 1 := by
      obtain ⟨u, v, huv⟩ := hcop
      have : (p : ℤ) ∣ u * c + v * d := dvd_add (dvd_mul_of_dvd_right hpc u)
        (dvd_mul_of_dvd_right hpd v)
      rwa [huv] at this
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hp_dvd_one)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hp_dvd_prod with hpb_pow | hpc
  · exact hpZ.dvd_of_dvd_pow hpb_pow
  · exact absurd hpc hp_not_dvd_c

/-- Set-inclusion form $P(d) \subseteq P(b)$ of `primeDivisors_eval_rat_subset`. -/
theorem primeDivisors_subset_of_eval_rat {f : ℤ[X]} {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hcop : IsCoprime c d)
    (heval : (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) = (c : ℚ) / (d : ℚ)) :
    primeDivisors d ⊆ primeDivisors b :=
  fun p ⟨hp, hpd⟩ ↦ ⟨hp, primeDivisors_eval_rat_subset hb hd hcop heval p hp hpd⟩

/-- If `(f.map (Int.castRingHom ℚ)).eval (a / b) = c / d` with `b ≠ 0`, `d ≠ 0`, `IsCoprime c d`,
and some prime `p ∣ d` fails to divide `b`, then no integer polynomial `f : ℤ[X]` exists. -/
theorem no_int_poly_eval_rat_of_prime_dvd {a b c d : ℤ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hcop : IsCoprime c d) {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ d) (hpb : ¬ (p : ℤ) ∣ b) :
    ¬ ∃ f : ℤ[X], (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) = (c : ℚ) / (d : ℚ) := by
  rintro ⟨f, hf⟩
  exact hpb (primeDivisors_eval_rat_subset hb hd hcop hf p hp hpd)

/-- Counterexample refuting the literal printed non-containment $P(b) \not\supset P(d)$: for
`f = X`, `a = 2`, `b = 6`, `c = 1`, `d = 3`, we have `b ≠ 0`, `d ≠ 0`, `IsCoprime c d`, and
`f(2 / 6) = 1 / 3`, while `primeDivisors d = {3} ⊂ {2, 3} = primeDivisors b` (so both
`primeDivisors d ⊆ primeDivisors b` and `primeDivisors d ⊂ primeDivisors b` hold). -/
theorem counterexample_primeDivisors_eval_rat :
    ∃ (f : ℤ[X]) (a b c d : ℤ),
      b ≠ 0 ∧ d ≠ 0 ∧ IsCoprime c d ∧
      (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / (b : ℚ)) = (c : ℚ) / (d : ℚ) ∧
      primeDivisors d ⊂ primeDivisors b := by
  refine ⟨X, 2, 6, 1, 3, by decide, by decide, by decide, by norm_num, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p ⟨hp, hp3⟩
    exact ⟨hp, dvd_trans hp3 ⟨2, by ring⟩⟩
  · intro hsub
    have h2 : 2 ∈ primeDivisors 6 := ⟨Nat.prime_two, ⟨3, by ring⟩⟩
    have h23 : (2 : ℤ) ∣ 3 := (hsub h2).2
    omega

end Fact23

section Fact24

/-- Sign-conjugation involution $v(x) := -u(-x)$ on `ℤ[X]`. -/
noncomputable def negConj (u : ℤ[X]) : ℤ[X] :=
  -(u.comp (-X))

lemma negConj_def (u : ℤ[X]) :
    negConj u = -(u.comp (-X)) :=
  rfl

@[simp, grind =]
lemma eval_negConj (u : ℤ[X]) (x : ℤ) :
    (negConj u).eval x = -(u.eval (-x)) := by
  simp [negConj, eval_comp]

@[simp]
lemma negConj_involutive (u : ℤ[X]) :
    negConj (negConj u) = u := by
  simp [negConj, comp_assoc]

@[simp]
lemma natDegree_negConj (u : ℤ[X]) :
    (negConj u).natDegree = u.natDegree := by
  rw [negConj, natDegree_neg, natDegree_comp]
  have hdeg : (-X : ℤ[X]).natDegree = 1 := by simp
  rw [hdeg, mul_one]

lemma iterate_eval_negConj (u : ℤ[X]) (n : ℕ) (x : ℤ) :
    (fun y ↦ (negConj u).eval y)^[n] (-x) = -((fun y ↦ u.eval y)^[n] x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eval_negConj, neg_neg]

/-- For any `u : ℤ[X]`, `r : ℤ`, and `i : ℕ`,
`u ∈ nilpotentIndexSet r i ↔ negConj u ∈ nilpotentIndexSet (-r) i`. -/
lemma negConj_mem_nilpotentIndexSet_iff (u : ℤ[X]) (r : ℤ) (i : ℕ) :
    u ∈ nilpotentIndexSet r i ↔ negConj u ∈ nilpotentIndexSet (-r) i := by
  constructor <;> rintro ⟨h_nil, hi⟩
  · have hi_pos : 0 < i := hi ▸ nilpotencyIndex_pos h_nil
    have hu' : u ∈ nilpotentIndexSet r i := ⟨h_nil, hi⟩
    rw [mem_nilpotentIndexSet_iff_pos hi_pos] at hu' ⊢
    refine ⟨?_, ?_⟩
    · rw [iterate_eval_negConj, hu'.1, neg_zero]
    · intro k hk0 hki
      rw [iterate_eval_negConj, neg_ne_zero]
      exact hu'.2 k hk0 hki
  · have hi_pos : 0 < i := hi ▸ nilpotencyIndex_pos h_nil
    have hu' : negConj u ∈ nilpotentIndexSet (-r) i := ⟨h_nil, hi⟩
    rw [mem_nilpotentIndexSet_iff_pos hi_pos] at hu' ⊢
    refine ⟨?_, ?_⟩
    · have h0 := hu'.1
      rw [iterate_eval_negConj, neg_eq_zero] at h0
      exact h0
    · intro k hk0 hki h0
      apply hu'.2 k hk0 hki
      rw [iterate_eval_negConj, h0, neg_zero]

/-- For any `u : ℤ[X]`, `i d : ℕ`, and `r : ℤ`,
`u ∈ nilpotentIndexDegSet r i d ↔ negConj u ∈ nilpotentIndexDegSet (-r) i d`. -/
theorem negConj_mem_nilpotentIndexDegSet_iff (u : ℤ[X]) (r : ℤ) (i d : ℕ) :
    u ∈ nilpotentIndexDegSet r i d ↔ negConj u ∈ nilpotentIndexDegSet (-r) i d := by
  simp only [mem_nilpotentIndexDegSet_iff, natDegree_negConj]
  exact and_congr_left fun _ ↦ negConj_mem_nilpotentIndexSet_iff u r i

/-- `negConj` restricts to a bijection between `nilpotentIndexDegSet r i d` and
`nilpotentIndexDegSet (-r) i d`. -/
theorem negConj_bijOn_nilpotentIndexDegSet (r : ℤ) (i d : ℕ) :
    Set.BijOn negConj (nilpotentIndexDegSet r i d) (nilpotentIndexDegSet (-r) i d) := by
  refine ⟨fun u hu ↦ (negConj_mem_nilpotentIndexDegSet_iff u r i d).mp hu, ?_, ?_⟩
  · intro u₁ _ u₂ _ heq
    have h := congrArg negConj heq
    simpa only [negConj_involutive] using h
  · intro v hv
    refine ⟨negConj v, ?_, negConj_involutive v⟩
    simpa only [neg_neg] using (negConj_mem_nilpotentIndexDegSet_iff v (-r) i d).mp hv

lemma negConj_mem_nilpotentSet_iff (u : ℤ[X]) (r : ℤ) :
    u ∈ nilpotentSet r ↔ negConj u ∈ nilpotentSet (-r) := by
  simp only [mem_nilpotentSet_iff, isNilpotentAt_iff, iterate_eval_negConj, neg_eq_zero]

end Fact24

section ScalingReduction

/-- If `a : ℤ` divides `u.eval 0`, then `C a` divides `u.comp (C a * X)` in `ℤ[X]`,
giving the integer reduction polynomial `v(x) = u(ax) / a`. -/
lemma exists_scaleDiv_of_dvd_eval_zero (u : ℤ[X]) {a : ℤ} (ha : a ∣ u.eval 0) :
    ∃ v : ℤ[X], C a * v = u.comp (C a * X) := by
  obtain ⟨c0, hc0⟩ := ha
  refine ⟨C c0 + ∑ i ∈ Finset.range u.natDegree,
      C (u.coeff (i + 1) * a ^ i) * X ^ (i + 1), ?_⟩
  have hcomp : u.comp (C a * X) =
      C (u.eval 0) + ∑ i ∈ Finset.range u.natDegree,
        C (u.coeff (i + 1) * a ^ (i + 1)) * X ^ (i + 1) := by
    rw [comp, eval₂_eq_sum_range, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, mul_pow, ← C_pow, ← coeff_zero_eq_eval_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [C_mul, C_pow]
    ring
  rw [hcomp, mul_add, ← C_mul, ← hc0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc C a * (C (u.coeff (i + 1) * a ^ i) * X ^ (i + 1))
      = C (u.coeff (i + 1) * (a * a ^ i)) * X ^ (i + 1) := by simp; ring
    _ = C (u.coeff (i + 1) * a ^ (i + 1)) * X ^ (i + 1) := by
      rw [← pow_succ']

/-- Orbit commutation for the scaling reduction `C a * v = u.comp (C a * X)`:
`u^[n](a * x) = a * v^[n](x)`. -/
lemma iterate_eval_scaleDiv {u v : ℤ[X]} {a : ℤ} (hv : C a * v = u.comp (C a * X))
    (n : ℕ) (x : ℤ) :
    (fun y ↦ u.eval y)^[n] (a * x) = a * (fun y ↦ v.eval y)^[n] x := by
  have hstep : ∀ y : ℤ, u.eval (a * y) = a * v.eval y := by
    intro y
    have h := congrArg (fun p : ℤ[X] ↦ p.eval y) hv
    simpa [eval_comp] using h.symm
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]

/-- If `C a * v = u.comp (C a * X)` (`a ≠ 0`), `u ∈ N_{r, m}`, and `u^[k](r) = a * b` with
`k < m`, then `v ∈ N_{b, m - k}`. -/
lemma scaleDiv_mem_nilpotentIndexSet {u v : ℤ[X]} {a b r : ℤ} (ha : a ≠ 0)
    (hv : C a * v = u.comp (C a * X)) {k m : ℕ} (hkm : k < m)
    (hu : u ∈ nilpotentIndexSet r m) (h_step : (fun y ↦ u.eval y)^[k] r = a * b) :
    v ∈ nilpotentIndexSet b (m - k) := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le k) hkm
  have hsub_pos : 0 < m - k := Nat.sub_pos_of_lt hkm
  rw [mem_nilpotentIndexSet_iff_pos hm_pos] at hu
  rw [mem_nilpotentIndexSet_iff_pos hsub_pos]
  refine ⟨?_, ?_⟩
  · have h_zero := hu.1
    rw [← Nat.sub_add_cancel hkm.le, Function.iterate_add_apply, h_step,
      iterate_eval_scaleDiv hv] at h_zero
    exact (mul_eq_zero.mp h_zero).resolve_left ha
  · intro j hj0 hj_lt h_vj0
    apply hu.2 (j + k) (by omega) (by omega)
    rw [Function.iterate_add_apply, h_step, iterate_eval_scaleDiv hv, h_vj0, mul_zero]

/-- If `u ∈ N_{r, m}`, `r > 0`, and `ConsecutiveStepAt u r k`, then `iterDiff u r k` is non-zero
and divides both `r + k` and `u.eval 0`. -/
lemma abs_iterDiff_dvd_eval_zero {u : ℤ[X]} {r : ℤ} (hr : 0 < r) {m k : ℕ}
    (hu : u ∈ nilpotentIndexSet r m) (hk : ConsecutiveStepAt u r k) :
    iterDiff u r k ≠ 0 ∧ iterDiff u r k ∣ (r + k) ∧ iterDiff u r k ∣ u.eval 0 := by
  have hkm : k < m := by
    rw [← hu.2]
    exact lt_nilpotencyIndex_of_consecutiveStepAt hr hk hu.1
  have hm_zero : (fun x ↦ u.eval x)^[m] r = 0 := by
    rw [← hu.2]
    exact iterate_eval_nilpotencyIndex hu.1
  have hdvd_rk : iterDiff u r k ∣ (r + k) := by
    have h := iterDiff_dvd_iterate hkm.le hm_zero
    rwa [iterate_eval_eq_add_of_le hk le_rfl] at h
  have hne0 : iterDiff u r k ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd_rk
    omega
  have hdvd_urk : iterDiff u r k ∣ u.eval (r + k) := by
    have heq : u.eval (r + k) = (r + k) + iterDiff u r k := by
      rw [iterDiff_def, Function.iterate_succ_apply', iterate_eval_eq_add_of_le hk le_rfl]
      ring
    rw [heq]
    exact dvd_add hdvd_rk dvd_rfl
  have hdvd_diff : (r + k) ∣ (u.eval (r + k) - u.eval 0) := by
    simpa only [sub_zero] using u.sub_dvd_eval_sub (r + k) 0
  have hdvd_u0 : iterDiff u r k ∣ u.eval 0 := by
    have hsub := dvd_trans hdvd_rk hdvd_diff
    have heq : u.eval 0 = u.eval (r + k) - (u.eval (r + k) - u.eval 0) := by ring
    rw [heq]
    exact dvd_sub hdvd_urk hsub
  exact ⟨hne0, hdvd_rk, hdvd_u0⟩

end ScalingReduction

section ClassificationHelpers

/-- An integer polynomial reaching a non-zero 2-cycle `(a, b)` after `j` non-zero steps
cannot be nilpotent at `r`. -/
lemma not_nilpotent_of_cycle2 {u : ℤ[X]} {r a b : ℤ} {j : ℕ}
    (hj : ∀ i : ℕ, i < j → (fun x ↦ u.eval x)^[i] r ≠ 0)
    (hreach : (fun x ↦ u.eval x)^[j] r = a)
    (ha : u.eval a = b) (hb : u.eval b = a) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    u ∉ nilpotentSet r := by
  have hcyc : ∀ k : ℕ,
      (fun x ↦ u.eval x)^[j + k] r = a ∨ (fun x ↦ u.eval x)^[j + k] r = b := by
    intro k
    induction k with
    | zero => exact Or.inl (by simpa using hreach)
    | succ t ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      rcases ih with ha' | hb'
      · exact Or.inr (by rw [ha', ha])
      · exact Or.inl (by rw [hb', hb])
  rintro ⟨m, _, hm⟩
  rcases Nat.lt_or_ge m j with hlt | hge
  · exact hj m hlt hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    rcases hcyc k with ha' | hb' <;> omega

/-- Two-point polynomial remainder over `ℤ[X]` at distinct integers `a ≠ b`. -/
lemma poly_eq_add_mul2 {u f : ℤ[X]} {a b : ℤ} (hab : a ≠ b)
    (ha : u.eval a = f.eval a) (hb : u.eval b = f.eval b) :
    ∃ p : ℤ[X], u = f + p * (X - C a) * (X - C b) := by
  have hda : (X - C a) ∣ (u - f) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, ha, sub_self]
  obtain ⟨q, hq⟩ := hda
  have hqb : q.eval b = 0 := by
    have he := congrArg (fun g : ℤ[X] ↦ g.eval b) hq
    simp only [eval_sub, eval_mul, eval_X, eval_C, hb, sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hab.symm)
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hqb
  refine ⟨p, ?_⟩
  have heq : u = f + (X - C a) * q := by rw [← hq]; ring
  rw [heq, hp]
  ring

/-- Three-point polynomial remainder over `ℤ[X]` at pairwise distinct integers `a, b, c`. -/
lemma poly_eq_add_mul3 {u f : ℤ[X]} {a b c : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u.eval a = f.eval a) (hb : u.eval b = f.eval b) (hc : u.eval c = f.eval c) :
    ∃ p : ℤ[X], u = f + p * (X - C a) * (X - C b) * (X - C c) := by
  obtain ⟨q, hq⟩ := poly_eq_add_mul2 hab ha hb
  have hqc : q.eval c = 0 := by
    have he := congrArg (fun g : ℤ[X] ↦ g.eval c) hq
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, hc] at he
    have hmul : q.eval c * ((c - a) * (c - b)) = 0 := by linarith
    have hnz : (c - a) * (c - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)
    exact (mul_eq_zero.mp hmul).resolve_right hnz
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hqc
  refine ⟨p, ?_⟩
  rw [hq, hp]
  ring

/-- Four-point polynomial remainder over `ℤ[X]` at pairwise distinct integers `a, b, c, d`. -/
lemma poly_eq_add_mul4 {u f : ℤ[X]} {a b c d : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : u.eval a = f.eval a) (hb : u.eval b = f.eval b)
    (hc : u.eval c = f.eval c) (hd : u.eval d = f.eval d) :
    ∃ p : ℤ[X], u = f + p * (X - C a) * (X - C b) * (X - C c) * (X - C d) := by
  obtain ⟨q, hq⟩ := poly_eq_add_mul3 hab hac hbc ha hb hc
  have hqd : q.eval d = 0 := by
    have he := congrArg (fun g : ℤ[X] ↦ g.eval d) hq
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, hd] at he
    have hmul : q.eval d * ((d - a) * (d - b) * (d - c)) = 0 := by linarith
    have hnz : (d - a) * (d - b) * (d - c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr had.symm) (sub_ne_zero.mpr hbd.symm))
        (sub_ne_zero.mpr hcd.symm)
    exact (mul_eq_zero.mp hmul).resolve_right hnz
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hqd
  refine ⟨p, ?_⟩
  rw [hq, hp]
  ring

/-- If `a ∣ u(b)` and `a ∣ b`, then `a ∣ u(0)`. -/
lemma dvd_eval_zero_of_dvd_eval {u : ℤ[X]} {a b : ℤ} (h : a ∣ u.eval b) (hb : a ∣ b) :
    a ∣ u.eval 0 := by
  have hd : b ∣ u.eval b - u.eval 0 := by
    simpa only [sub_zero] using u.sub_dvd_eval_sub b 0
  have hd2 : a ∣ u.eval b - u.eval 0 := dvd_trans hb hd
  have heq : u.eval 0 = u.eval b - (u.eval b - u.eval 0) := by ring
  rw [heq]
  exact dvd_sub h hd2

/-- Rational evaluation identity for `C a * v = u.comp (C a * X)` (`a ≠ 0`). -/
lemma scaleDiv_eval_rat {u v : ℤ[X]} {a : ℤ} (ha : a ≠ 0)
    (hv : C a * v = u.comp (C a * X)) (x : ℤ) :
    (v.map (Int.castRingHom ℚ)).eval ((x : ℚ) / (a : ℚ)) = ((u.eval x : ℤ) : ℚ) / (a : ℚ) := by
  have he := congrArg (fun p : ℤ[X] ↦ eval₂ (Int.castRingHom ℚ) ((x : ℚ) / (a : ℚ)) p) hv
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  simp only [eval₂_mul, eval₂_C, eval₂_comp, eval₂_X] at he
  rw [eq_intCast, mul_div_cancel₀ _ haQ] at he
  have heval : eval₂ (Int.castRingHom ℚ) (x : ℚ) u = ((u.eval x : ℤ) : ℚ) := by simp
  rw [heval] at he
  rw [eval_map]
  exact (eq_div_iff haQ).mpr (by linarith)

/-- Explicit Lagrange non-integrality criterion: if `p : ℚ[X]` of degree `< n` interpolates `r`
on pairwise distinct `r₀, …, r_{n-1}` and `p.coeff k` is non-integral, no `q : ℤ[X]` interpolates
`r`. -/
lemma not_exists_int_poly_of_explicit_lagrange {n : ℕ}
    {r : Fin (n + 1) → ℤ}
    (hr : Pairwise (fun i j : Fin n ↦ r i.castSucc ≠ r j.castSucc))
    {p : ℚ[X]} (hp_deg : p.degree < n)
    (hp_eval : ∀ i : Fin n, p.eval (r i.castSucc : ℚ) = (r i.succ : ℚ))
    {k : ℕ} (hk : ¬ ∃ z : ℤ, (z : ℚ) = p.coeff k) :
    ¬ ∃ q : ℤ[X], ∀ i : Fin n, q.eval (r i.castSucc) = r i.succ := by
  rintro ⟨q, hq⟩
  obtain ⟨p₀, hp₀⟩ := int_coeff_of_lagrange_eq_eval hr hp_deg hp_eval hq
  apply hk
  refine ⟨p₀.coeff k, ?_⟩
  have hcoeff := congrArg (fun f : ℚ[X] ↦ f.coeff k) hp₀
  simpa using hcoeff

/-- Affine polynomial family contradiction at a rational evaluation point `x`. -/
lemma not_exists_int_poly_of_affine_rat {v f₀ g₀ : ℤ[X]} {x c : ℚ}
    (hv : ∃ p : ℤ[X], v = f₀ + p * g₀)
    (hfrac : (v.map (Int.castRingHom ℚ)).eval x = c)
    (hg : (g₀.map (Int.castRingHom ℚ)).eval x ≠ 0)
    (hnot : ¬ ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).eval x =
      (c - (f₀.map (Int.castRingHom ℚ)).eval x) / (g₀.map (Int.castRingHom ℚ)).eval x) :
    False := by
  obtain ⟨p, rfl⟩ := hv
  apply hnot
  refine ⟨p, ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at hfrac
  rw [eq_div_iff hg]
  linarith

/-- Characterization of nilpotency index `2` from two step evaluations. -/
lemma index_two_of_eval {u : ℤ[X]} {r a : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = 0) (ha : a ≠ 0) :
    nilpotencyIndex u r = 2 := by
  rw [nilpotencyIndex_eq_iff (by decide : 0 < 2)]
  refine ⟨?_, fun k hk0 hk2 ↦ ?_⟩
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, h1, h2]
  · have hk1 : k = 1 := by omega
    subst hk1; rw [Function.iterate_one, h1]; exact ha

/-- Characterization of nilpotency index `3` from three step evaluations. -/
lemma index_three_of_eval {u : ℤ[X]} {r a b : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = b) (h3 : u.eval b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    nilpotencyIndex u r = 3 := by
  rw [nilpotencyIndex_eq_iff (by decide : 0 < 3)]
  refine ⟨?_, fun k hk0 hk3 ↦ ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, h1, h2, h3]
  · rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · rw [Function.iterate_one, h1]; exact ha
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        h1, h2]
      exact hb

/-- Characterization of nilpotency index `4` from four step evaluations. -/
lemma index_four_of_eval {u : ℤ[X]} {r a b c : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = b) (h3 : u.eval b = c) (h4 : u.eval c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    nilpotencyIndex u r = 4 := by
  rw [nilpotencyIndex_eq_iff (by decide : 0 < 4)]
  refine ⟨?_, fun k hk0 hk4 ↦ ?_⟩
  · rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
      show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      h1, h2, h3, h4]
  · rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl
    · rw [Function.iterate_one, h1]; exact ha
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        h1, h2]
      exact hb
    · rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        h1, h2, h3]
      exact hc

/-- Associated finite orbit list `[r, 0]` for index `1`. -/
lemma finiteOrbitSeq_one_of_eval {u : ℤ[X]} {r : ℤ} (h1 : u.eval r = 0) :
    finiteOrbitSeq u r 1 = [r, 0] := by
  simp [finiteOrbitSeq_def, List.ofFn_succ, h1]

/-- Associated finite orbit list `[r, a, 0]` for index `2`. -/
lemma finiteOrbitSeq_two_of_eval {u : ℤ[X]} {r a : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = 0) :
    finiteOrbitSeq u r 2 = [r, a, 0] := by
  simp [finiteOrbitSeq_def, List.ofFn_succ, h1, h2]

/-- Associated finite orbit list `[r, a, b, 0]` for index `3`. -/
lemma finiteOrbitSeq_three_of_eval {u : ℤ[X]} {r a b : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = b) (h3 : u.eval b = 0) :
    finiteOrbitSeq u r 3 = [r, a, b, 0] := by
  simp [finiteOrbitSeq_def, List.ofFn_succ, h1, h2, h3]

/-- Associated finite orbit list `[r, a, b, c, 0]` for index `4`. -/
lemma finiteOrbitSeq_four_of_eval {u : ℤ[X]} {r a b c : ℤ}
    (h1 : u.eval r = a) (h2 : u.eval a = b) (h3 : u.eval b = c) (h4 : u.eval c = 0) :
    finiteOrbitSeq u r 4 = [r, a, b, c, 0] := by
  simp [finiteOrbitSeq_def, List.ofFn_succ, h1, h2, h3, h4]

private lemma eq_or_neg_of_natAbs_eq {t : ℤ} {n : ℕ} (h : t.natAbs = n) :
    t = (n : ℤ) ∨ t = -(n : ℤ) := by
  rcases Int.natAbs_eq t with hp | hm
  · exact Or.inl (hp.trans (congrArg Nat.cast h))
  · exact Or.inr (hm.trans (congrArg (fun k : ℕ ↦ -(k : ℤ)) h))

private lemma natAbs_dvd_and_pos_of_dvd {t : ℤ} {n : ℕ} (hn0 : 0 < n) (h : t ∣ (n : ℤ)) :
    0 < t.natAbs ∧ t.natAbs ∣ n ∧ t.natAbs ≤ n := by
  have hd : t.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr h
  have hpos : t.natAbs ≠ 0 := by
    intro hz
    rw [Int.natAbs_eq_zero.mp hz, zero_dvd_iff] at h
    exact absurd h (Nat.cast_ne_zero.mpr hn0.ne')
  exact ⟨Nat.pos_of_ne_zero hpos, hd, Nat.le_of_dvd hn0 hd⟩

/-- Exhaustive integer divisors of `2`. -/
lemma dvd_two_cases {t : ℤ} (h : t ∣ 2) :
    t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
  obtain ⟨hpos, _, hle⟩ := natAbs_dvd_and_pos_of_dvd (by decide : 0 < 2) h
  rcases show t.natAbs = 1 ∨ t.natAbs = 2 by omega with h1 | h2
  · exact (eq_or_neg_of_natAbs_eq h1).imp id Or.inl
  · exact Or.inr (Or.inr (eq_or_neg_of_natAbs_eq h2))

/-- Exhaustive integer divisors of `3`. -/
lemma dvd_three_cases {t : ℤ} (h : t ∣ 3) :
    t = 1 ∨ t = -1 ∨ t = 3 ∨ t = -3 := by
  obtain ⟨hpos, hn, hle⟩ := natAbs_dvd_and_pos_of_dvd (by decide : 0 < 3) h
  rcases show t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 3 by omega with h1 | h2 | h3
  · exact (eq_or_neg_of_natAbs_eq h1).imp id Or.inl
  · rw [h2] at hn; norm_num at hn
  · exact Or.inr (Or.inr (eq_or_neg_of_natAbs_eq h3))

/-- Exhaustive integer divisors of `4`. -/
lemma dvd_four_cases {t : ℤ} (h : t ∣ 4) :
    t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 ∨ t = 4 ∨ t = -4 := by
  obtain ⟨hpos, hn, hle⟩ := natAbs_dvd_and_pos_of_dvd (by decide : 0 < 4) h
  rcases show t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 3 ∨ t.natAbs = 4 by omega with
      h1 | h2 | h3 | h4
  · exact (eq_or_neg_of_natAbs_eq h1).imp id Or.inl
  · exact Or.inr (Or.inr ((eq_or_neg_of_natAbs_eq h2).imp id Or.inl))
  · rw [h3] at hn; norm_num at hn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_or_neg_of_natAbs_eq h4))))

/-- Exhaustive integer divisors of `5`. -/
lemma dvd_five_cases {t : ℤ} (h : t ∣ 5) :
    t = 1 ∨ t = -1 ∨ t = 5 ∨ t = -5 := by
  obtain ⟨hpos, hn, hle⟩ := natAbs_dvd_and_pos_of_dvd (by decide : 0 < 5) h
  rcases show t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 3 ∨
      t.natAbs = 4 ∨ t.natAbs = 5 by omega with h1 | h2 | h3 | h4 | h5
  · exact (eq_or_neg_of_natAbs_eq h1).imp id Or.inl
  · rw [h2] at hn; norm_num at hn
  · rw [h3] at hn; norm_num at hn
  · rw [h4] at hn; norm_num at hn
  · exact Or.inr (Or.inr (eq_or_neg_of_natAbs_eq h5))

/-- Exhaustive integer divisors of `6`. -/
lemma dvd_six_cases {t : ℤ} (h : t ∣ 6) :
    t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 ∨ t = 3 ∨ t = -3 ∨ t = 6 ∨ t = -6 := by
  obtain ⟨hpos, hn, hle⟩ := natAbs_dvd_and_pos_of_dvd (by decide : 0 < 6) h
  rcases show t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 3 ∨
      t.natAbs = 4 ∨ t.natAbs = 5 ∨ t.natAbs = 6 by omega with
      h1 | h2 | h3 | h4 | h5 | h6
  · exact (eq_or_neg_of_natAbs_eq h1).imp id Or.inl
  · exact Or.inr (Or.inr ((eq_or_neg_of_natAbs_eq h2).imp id Or.inl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((eq_or_neg_of_natAbs_eq h3).imp id Or.inl))))
  · rw [h4] at hn; norm_num at hn
  · rw [h5] at hn; norm_num at hn
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_or_neg_of_natAbs_eq h6))))))

/-- Scaling reduction along `ConsecutiveStepAt u r k` for `r > 0`: given `a = iterDiff u r k ≠ 0`,
constructs `v(x) = u(ax)/a` in `nilpotentIndexSet ((r + k) / a) (m - k)` with `a ∣ (r + k)`. -/
lemma scaleDiv_of_consecutiveStepAt {u : ℤ[X]} {r : ℤ} {m k : ℕ}
    (hr : 0 < r) (hu : u ∈ nilpotentIndexSet r m) (hk : ConsecutiveStepAt u r k)
    (a : ℤ) (ha : a ≠ 0) (ha_eq : a = iterDiff u r k) (hk_lt : k < m) :
    ∃ v : ℤ[X], C a * v = u.comp (C a * X) ∧
      v ∈ nilpotentIndexSet ((r + k) / a) (m - k) ∧ a ∣ (r + k) := by
  obtain ⟨_, hdvd_rk, hdvd_u0⟩ := abs_iterDiff_dvd_eval_zero hr hu hk
  rw [← ha_eq] at hdvd_rk hdvd_u0
  obtain ⟨v, hv⟩ := exists_scaleDiv_of_dvd_eval_zero u hdvd_u0
  obtain ⟨b, hab⟩ := hdvd_rk
  have hdiv : (r + (k : ℤ)) / a = b := by
    rw [hab, mul_comm, Int.mul_ediv_cancel _ ha]
  have hitk : (fun x ↦ u.eval x)^[k] r = a * b := by
    rw [iterate_eval_eq_add_of_le hk le_rfl, hab]
  have hv_mem := scaleDiv_mem_nilpotentIndexSet ha hv hk_lt hu hitk
  rw [← hdiv] at hv_mem
  exact ⟨v, hv, hv_mem, hab ▸ dvd_mul_right a b⟩

end ClassificationHelpers

end Papers.arxiv_2401_01435
