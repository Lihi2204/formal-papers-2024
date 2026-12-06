module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.MainTheoremPrep
public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Unconditional Finiteness of Fixed-Index Thue Solutions

This module proves that for any `F : SplitRecurrenceFamily d` ($d \ge 4$) and **every** fixed
$n \in \mathbb{N}$ (without assuming $f_n(X, 1)$ is irreducible over $\mathbb{Q}$), the Thue
equation
$$f_n(x, y) = (x - G_1(n)y)\cdots(x - G_d(n)y) - y^d = \pm 1$$
has only finitely many solutions $(x, y) \in \mathbb{Z}^2$ (`finite_thueSplitEval_solutions`):

1. **Irreducible factor of degree $\ge 3$**: by Gauss's lemma, $P_n(X) = f_n(X, 1)$ has a monic
   factor $Q \in \mathbb{Z}[X]$ of degree $m \ge 3$ irreducible over $\mathbb{Q}$. Every solution
   $(x, y)$ of $f_n(x, y) = \pm 1$ solves $F_Q(x, y) = \pm 1$, which has finitely many integer
   solutions by Siegel's identity and `NumberField.Units.finite_unitEquation_solutions` in the
   splitting field of $Q$.
2. **Two distinct monic irreducible factors of degree $\le 2$**: Bézout's identity
   $U q_1 + V q_2 = 1$ in $\mathbb{Q}[X]$ forces $|y| \le C_U + C_V$ and $|x| \le R|y|$.
3. **Single repeated factor $P_n = Q^s$ ($s \ge 2$, $\deg Q \in \{1, 2\}$)**: impossible since
   $Q(G_i(n))^s = -1$ forces $Q(G_i(n)) = -1$ for all $d \ge 4$ indices $i$, giving a repeated
   root $r$ of $Q + 1$ with $(Q + 1)'(r) = 0$; for $\deg Q = 1$ this contradicts $(Q+1)' = 1$,
   and for $\deg Q = 2$ this forces $Q = (X - r)^2 - 1 = (X - r - 1)(X - r + 1)$, contradicting
   irreducibility of $Q$ over $\mathbb{Q}$.
-/

@[expose] public section

open Filter NumberField Polynomial
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

section HomogenizedEval

/-- Degree-`m` homogeneous evaluation $\sum_{i=0}^{m} q_i x^i y^{m-i}$ of a polynomial
`Q : ℤ[X]`. -/
def homEval (Q : ℤ[X]) (m : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), Q.coeff i * x ^ i * y ^ (m - i)

theorem homEval_zero_right {Q : ℤ[X]} {m : ℕ} (hmon : Q.Monic) (hdeg : Q.natDegree = m)
    (x : ℤ) : homEval Q m x 0 = x ^ m := by
  unfold homEval
  rw [Finset.sum_eq_single m]
  · simp [← hdeg, hmon.leadingCoeff]
  · intro i hi hne
    have hlt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hsub : m - i ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

theorem homEval_coe_field (K : Type*) [Field K] [CharZero K] {Q : ℤ[X]} {m : ℕ}
    (hm : Q.natDegree ≤ m) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    ((homEval Q m x y : ℤ) : K) =
      (y : K) ^ m * (Q.map (Int.castRingHom K)).eval ((x : K) / (y : K)) := by
  have hyK : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hdegK : (Q.map (Int.castRingHom K)).natDegree < m + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hm)
  rw [Polynomial.eval_eq_sum_range' hdegK, Finset.mul_sum]
  unfold homEval
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_map, eq_intCast, div_pow, pow_sub₀ _ hyK him]
  field_simp [hyK]

theorem homEval_mul {Q R : ℤ[X]} {m₁ m₂ : ℕ} (hQ : Q.natDegree ≤ m₁) (hR : R.natDegree ≤ m₂)
    (x y : ℤ) :
    homEval (Q * R) (m₁ + m₂) x y = homEval Q m₁ x y * homEval R m₂ x y := by
  have hQR : (Q * R).natDegree ≤ m₁ + m₂ :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hQ hR)
  by_cases hy : y = 0
  · subst hy
    unfold homEval
    rw [Finset.sum_eq_single (m₁ + m₂), Finset.sum_eq_single m₁, Finset.sum_eq_single m₂]
    · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (m₁, m₂)]
      · ring
      · intro pq hpq hne
        have hpq_sum : pq.1 + pq.2 = m₁ + m₂ := Finset.mem_antidiagonal.mp hpq
        have hor : m₁ < pq.1 ∨ m₂ < pq.2 := by
          by_contra! hle
          apply hne
          ext <;> dsimp <;> omega
        rcases hor with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h1)]; ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR h2)]; ring
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : m₁ + m₂ = m₁ + m₂)) hmem
    · intro i hi hne
      have hlt : i < m₂ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      simp [zero_pow (by omega : m₂ - i ≠ 0)]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m₂)) hm
    · intro i hi hne
      have hlt : i < m₁ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      simp [zero_pow (by omega : m₁ - i ≠ 0)]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m₁)) hm
    · intro i hi hne
      have hlt : i < m₁ + m₂ :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      simp [zero_pow (by omega : m₁ + m₂ - i ≠ 0)]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (m₁ + m₂))) hm
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [homEval_coe_field ℚ hQR x hy, homEval_coe_field ℚ hQ x hy, homEval_coe_field ℚ hR x hy,
      Polynomial.map_mul, Polynomial.eval_mul, pow_add]
    ring

theorem homEval_homogeneity (Q : ℤ[X]) (m : ℕ) (x y y₀ : ℤ) :
    y₀ ^ m * homEval Q m x y =
      ∑ i ∈ Finset.range (m + 1), Q.coeff i * (x * y₀) ^ i * (y * y₀) ^ (m - i) := by
  unfold homEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : y₀ ^ m = y₀ ^ i * y₀ ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_of_le him]
  rw [mul_pow, mul_pow, hpow]
  ring

theorem homEval_cross_eq (Q : ℤ[X]) (m : ℕ) {x y x₀ y₀ : ℤ} (h : x * y₀ = x₀ * y) :
    y₀ ^ m * homEval Q m x y = y ^ m * homEval Q m x₀ y₀ := by
  rw [homEval_homogeneity Q m x y y₀, homEval_homogeneity Q m x₀ y₀ y, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm y y₀]

theorem homEval_thueSplitUnivar {d : ℕ} (hd : 4 ≤ d) (G : Fin d → ℕ → ℤ) (n : ℕ) (x y : ℤ) :
    homEval (thueSplitUnivar d G n) d x y = thueSplitEval d G n x y := by
  by_cases hy : y = 0
  · subst hy
    rw [homEval_zero_right (thueSplitUnivar_monic (by omega) G n)
      (natDegree_thueSplitUnivar d G n), thueSplitEval_def]
    simp [zero_pow (by omega : d ≠ 0)]
  · apply Int.cast_injective (α := ℚ)
    have hdeg : (thueSplitUnivar d G n).natDegree ≤ d :=
      (natDegree_thueSplitUnivar d G n).le
    rw [homEval_coe_field ℚ hdeg x hy, thueSplitUnivar_def, thueSplitEval_def]
    have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one,
      mul_sub, mul_one]
    have hprod_ev : ((∏ i : Fin d, (X - C (G i n))).map (Int.castRingHom ℚ)).eval
        ((x : ℚ) / (y : ℚ)) =
        ∏ i : Fin d, ((x : ℚ) / (y : ℚ) - (G i n : ℚ)) := by
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    have hprod_mul : (y : ℚ) ^ d * ∏ i : Fin d, ((x : ℚ) / (y : ℚ) - (G i n : ℚ)) =
        ∏ i : Fin d, ((x : ℚ) - (G i n : ℚ) * (y : ℚ)) := by
      have hpow_prod : (y : ℚ) ^ d = ∏ _i : Fin d, (y : ℚ) := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_sub, mul_div_cancel₀ _ hyQ, mul_comm (y : ℚ)]
    rw [hprod_ev, hprod_mul]
    push_cast
    rfl

end HomogenizedEval

section GaussLift

/-- Lift any monic factor `q : ℚ[X]` of `P.map (Int.castRingHom ℚ)` (for monic `P : ℤ[X]`) to a
monic factor `Q : ℤ[X]` of `P` with `Q.map (Int.castRingHom ℚ) = q`. -/
theorem exists_monic_int_factor_of_monic_rat_dvd {P : ℤ[X]} (hP : P.Monic) {q : ℚ[X]}
    (hq : q.Monic) (hdvd : q ∣ P.map (Int.castRingHom ℚ)) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q ∣ P ∧ Q.map (Int.castRingHom ℚ) = q := by
  let N : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ ↦ (q.coeff i).pos
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let q₀ : ℤ[X] := ∑ i ∈ q.support, Polynomial.monomial i (((N : ℚ) * q.coeff i).num)
  have hq₀_map : q₀.map (Int.castRingHom ℚ) = C (N : ℚ) * q := by
    ext i
    dsimp [q₀]
    rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply (R := ℤ) i, map_sum,
      Polynomial.coeff_C_mul]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · have hden_dvd : (q.coeff i).den ∣ N := Finset.dvd_prod_of_mem _ hi
      obtain ⟨k, hk⟩ := hden_dvd
      have hmul_int : (N : ℚ) * q.coeff i = ((k : ℤ) * (q.coeff i).num : ℤ) := by
        calc (N : ℚ) * q.coeff i
            = ((q.coeff i).den : ℚ) * (k : ℚ) * ((q.coeff i).num / ((q.coeff i).den : ℚ)) := by
              rw [hk, Nat.cast_mul, Rat.num_div_den]
          _ = ((k : ℤ) * (q.coeff i).num : ℤ) := by
              have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).pos.ne'
              push_cast
              field_simp [hden_ne]
      have hnum : ((N : ℚ) * q.coeff i).num = (k : ℤ) * (q.coeff i).num := by
        rw [hmul_int, Rat.num_intCast]
      rw [hnum, hmul_int]
      simp
    · have h0 : q.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq₀_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hN_ne) hq.ne_zero hq₀_map.symm
  let Q₁ : ℤ[X] := q₀.primPart
  have hQ₁_prim : Q₁.IsPrimitive := Polynomial.isPrimitive_primPart q₀
  have hq₀_eq : q₀ = C q₀.content * Q₁ := Polynomial.eq_C_content_mul_primPart q₀
  have hcont_ne : q₀.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hq₀_ne
  have hcontQ : (q₀.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
  have hQ₁_map : Q₁.map (Int.castRingHom ℚ) = C ((q₀.content : ℚ)⁻¹ * (N : ℚ)) * q := by
    rw [Polynomial.C_mul, mul_assoc, ← hq₀_map]
    conv_rhs => arg 2; rw [hq₀_eq]
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hcontQ, Polynomial.C_1, one_mul]
  have hQ₁_map_dvd : Q₁.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    refine dvd_trans ?_ hdvd
    refine ⟨C ((N : ℚ)⁻¹ * (q₀.content : ℚ)), ?_⟩
    rw [hQ₁_map, mul_comm (C ((q₀.content : ℚ)⁻¹ * (N : ℚ))), mul_assoc, ← Polynomial.C_mul]
    have hone : (q₀.content : ℚ)⁻¹ * (N : ℚ) * ((N : ℚ)⁻¹ * (q₀.content : ℚ)) = 1 := by
      field_simp [hcontQ, hN_ne]
    rw [hone, Polynomial.C_1, mul_one]
  have hQ₁_dvd_P : Q₁ ∣ P :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (p := Q₁) (q := P) hQ₁_prim).mpr
      hQ₁_map_dvd
  obtain ⟨R₁, hR₁⟩ := hQ₁_dvd_P
  have hlc_mul : Q₁.leadingCoeff * R₁.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hR₁
    rw [hP.leadingCoeff, Polynomial.leadingCoeff_mul] at h1
    exact h1.symm
  have hlc_sq : Q₁.leadingCoeff * Q₁.leadingCoeff = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc_mul with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  let Q : ℤ[X] := C Q₁.leadingCoeff * Q₁
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlc_sq
  have hQ_dvd : Q ∣ P := by
    refine ⟨C Q₁.leadingCoeff * R₁, ?_⟩
    calc P = Q₁ * R₁ := hR₁
      _ = (C Q₁.leadingCoeff * C Q₁.leadingCoeff) * (Q₁ * R₁) := by
          rw [← Polynomial.C_mul, hlc_sq, Polynomial.C_1, one_mul]
      _ = (C Q₁.leadingCoeff * Q₁) * (C Q₁.leadingCoeff * R₁) := by ring
  have hQ_map : Q.map (Int.castRingHom ℚ) = q := by
    have hmap1 : Q.map (Int.castRingHom ℚ) =
        C ((Q₁.leadingCoeff : ℚ) * ((q₀.content : ℚ)⁻¹ * (N : ℚ))) * q := by
      dsimp [Q]
      rw [Polynomial.map_mul, Polynomial.map_C, hQ₁_map, ← mul_assoc, ← Polynomial.C_mul]
      rfl
    have hlc1 : (Q₁.leadingCoeff : ℚ) * ((q₀.content : ℚ)⁻¹ * (N : ℚ)) = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hmap1
      rw [(hQ_monic.map (Int.castRingHom ℚ)).leadingCoeff,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq.leadingCoeff, mul_one] at h1
      exact h1.symm
    rw [hmap1, hlc1, Polynomial.C_1, one_mul]
  exact ⟨Q, hQ_monic, hQ_dvd, hQ_map⟩

end GaussLift

section IrreducibleFactorCase

/-- Thue finiteness for any monic polynomial `Q : ℤ[X]` of degree $m \ge 3$ irreducible over
$\mathbb{Q}$, proved via Siegel's identity and `NumberField.Units.finite_unitEquation_solutions`
in the splitting field of $Q$. -/
theorem finite_homEval_solutions_of_monic_irreducible {Q : ℤ[X]} (hmonic : Q.Monic)
    (hdeg : 3 ≤ Q.natDegree) (hirr : Irreducible (Q.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | |homEval Q Q.natDegree p.1 p.2| = 1}.Finite := by
  classical
  let m : ℕ := Q.natDegree
  let qQ : ℚ[X] := Q.map (Int.castRingHom ℚ)
  let L := qQ.SplittingField
  have : NumberField L := ⟨⟩
  have hmonic_Q : qQ.Monic := hmonic.map (Int.castRingHom ℚ)
  have hmonic_L : (qQ.map (algebraMap ℚ L)).Monic := hmonic_Q.map _
  have hsplits_L : (qQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits qQ
  have hsep_L : (qQ.map (algebraMap ℚ L)).Separable := hirr.separable.map
  have hnodup : (qQ.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hsep_L
  have hcard : (qQ.map (algebraMap ℚ L)).roots.card = m := by
    rw [← hsplits_L.natDegree_eq_card_roots, natDegree_map, hmonic.natDegree_map]
  let eRoots : Fin m ≃ (qQ.map (algebraMap ℚ L)).roots.toFinset :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard])).symm
  let rL : Fin m → L := fun i ↦ (eRoots i).1
  have hrL_inj : Function.Injective rL := fun i j h ↦ eRoots.injective (Subtype.ext h)
  have hrL_root : ∀ i : Fin m, Polynomial.aeval (rL i) qQ = 0 := by
    intro i
    have hm := Multiset.mem_toFinset.mp (eRoots i).2
    have hr := (Polynomial.mem_roots hmonic_L.ne_zero).mp hm
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
  have hrL_int : ∀ i : Fin m, IsIntegral ℤ (rL i) := by
    intro i
    refine ⟨Q, hmonic, ?_⟩
    have h1 : Polynomial.aeval (rL i) (Q.map (Int.castRingHom ℚ)) = 0 := hrL_root i
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  have hprod_L : ∀ x y : ℤ,
      ∏ i : Fin m, ((x : L) - rL i * (y : L)) = (homEval Q m x y : L) := by
    intro x y
    by_cases hy0 : y = 0
    · subst hy0
      rw [homEval_zero_right hmonic rfl x]
      simp [m]
    · have hyL : (y : L) ≠ 0 := Int.cast_ne_zero.mpr hy0
      have hpoly := hsplits_L.eq_prod_roots_of_monic hmonic_L
      have hprod_roots : ((qQ.map (algebraMap ℚ L)).roots.map fun r ↦ X - C r).prod =
          ∏ i : Fin m, (X - C (rL i)) := by
        have hval : (Polynomial.map (algebraMap ℚ L) qQ).roots.toFinset.val =
            (Polynomial.map (algebraMap ℚ L) qQ).roots := by
          rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
        rw [← hval, ← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort]
        exact (Fintype.prod_equiv eRoots (fun i ↦ X - C (rL i))
          (fun r : (qQ.map (algebraMap ℚ L)).roots.toFinset ↦ X - C r.1)
          (fun _ ↦ rfl)).symm
      rw [hprod_roots] at hpoly
      have hev := congrArg (fun p : L[X] ↦ p.eval ((x : L) / (y : L))) hpoly
      rw [Polynomial.eval_prod] at hev
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
      have hmul : (y : L) ^ m * ∏ i : Fin m, ((x : L) / (y : L) - rL i) =
          ∏ i : Fin m, ((x : L) - rL i * (y : L)) := by
        have hpow_prod : (y : L) ^ m = ∏ _i : Fin m, (y : L) := by simp
        rw [hpow_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        field_simp [hyL]
      have hlhs : (y : L) ^ m * (qQ.map (algebraMap ℚ L)).eval ((x : L) / (y : L)) =
          (homEval Q m x y : L) := by
        have hcomp : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
          RingHom.ext_int _ _
        have hmapQ : qQ.map (algebraMap ℚ L) = Q.map (Int.castRingHom L) := by
          dsimp [qQ]
          rw [Polynomial.map_map, hcomp]
        rw [hmapQ, ← homEval_coe_field L (le_refl m) x hy0]
      rw [← hmul, ← hev, hlhs]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : rL i0 ≠ rL i1 := fun h ↦
    absurd (congrArg Fin.val (hrL_inj h)) (by dsimp [i0, i1]; omega)
  have h02 : rL i0 ≠ rL i2 := fun h ↦
    absurd (congrArg Fin.val (hrL_inj h)) (by dsimp [i0, i2]; omega)
  have h12 : rL i1 ≠ rL i2 := fun h ↦
    absurd (congrArg Fin.val (hrL_inj h)) (by dsimp [i1, i2]; omega)
  let A : L := (rL i1 - rL i2) / (rL i0 - rL i2)
  let B : L := (rL i0 - rL i1) / (rL i0 - rL i2)
  have hA : A ≠ 0 := div_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h02)
  have hB : B ≠ 0 := div_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hUE := NumberField.Units.finite_unitEquation_solutions hA hB
  let solSet := {p : ℤ × ℤ | |homEval Q m p.1 p.2| = 1}
  have hunit_of_sol : ∀ p ∈ solSet, ∀ i : Fin m,
      ∃ u : (𝓞 L)ˣ, ((u : 𝓞 L) : L) = (p.1 : L) - rL i * (p.2 : L) := by
    intro p hp i
    have hp' : |homEval Q m p.1 p.2| = 1 := hp
    let factorO : Fin m → 𝓞 L := fun k ↦
      ⟨(p.1 : L) - rL k * (p.2 : L),
        (isIntegral_intCast p.1).sub ((hrL_int k).mul (isIntegral_intCast p.2))⟩
    let βO : 𝓞 L := factorO i
    let prodOther : 𝓞 L := ∏ k ∈ Finset.univ.erase i, factorO k
    have hprod_O : βO * prodOther = (homEval Q m p.1 p.2 : 𝓞 L) := by
      ext
      calc ((βO * prodOther : 𝓞 L) : L)
          = algebraMap (𝓞 L) L (∏ k ∈ Finset.univ, factorO k) := by
            dsimp only [βO, prodOther]
            rw [Finset.mul_prod_erase Finset.univ factorO (Finset.mem_univ i)]
        _ = ∏ k ∈ Finset.univ, algebraMap (𝓞 L) L (factorO k) :=
            map_prod (algebraMap (𝓞 L) L) factorO Finset.univ
        _ = ∏ k ∈ Finset.univ, ((p.1 : L) - rL k * (p.2 : L)) := rfl
        _ = (homEval Q m p.1 p.2 : L) := hprod_L p.1 p.2
    have hunit : IsUnit βO := by
      refine IsUnit.of_mul_eq_one (prodOther * (homEval Q m p.1 p.2 : 𝓞 L)) ?_
      rw [← mul_assoc, hprod_O, ← sq]
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hp' with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    exact ⟨hunit.unit, rfl⟩
  let toPair : solSet → (𝓞 L)ˣ × (𝓞 L)ˣ := fun p ↦
    let u0 := Classical.choose (hunit_of_sol p.1 p.2 i0)
    let u1 := Classical.choose (hunit_of_sol p.1 p.2 i1)
    let u2 := Classical.choose (hunit_of_sol p.1 p.2 i2)
    (u0 / u1, u2 / u1)
  have hcoe_div : ∀ u v : (𝓞 L)ˣ,
      (((u / v : (𝓞 L)ˣ) : 𝓞 L) : L) = ((u : 𝓞 L) : L) / ((v : 𝓞 L) : L) := by
    intro u v
    have hinv : (((v⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = (((v : 𝓞 L) : L))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h1 : (((v⁻¹ * v : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := by simp
      simp only [Units.val_mul] at h1
      exact h1
    rw [div_eq_mul_inv, Units.val_mul]
    change ((u : 𝓞 L) : L) * (((v⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = ((u : 𝓞 L) : L) / ((v : 𝓞 L) : L)
    rw [hinv, div_eq_mul_inv]
  have htoPair_mem : ∀ p : solSet, toPair p ∈
      {q : (𝓞 L)ˣ × (𝓞 L)ˣ | A * (q.1 : L) + B * (q.2 : L) = 1} := by
    intro p
    dsimp [toPair, A, B]
    have hu0 := Classical.choose_spec (hunit_of_sol p.1 p.2 i0)
    have hu1 := Classical.choose_spec (hunit_of_sol p.1 p.2 i1)
    have hu2 := Classical.choose_spec (hunit_of_sol p.1 p.2 i2)
    change ((rL i1 - rL i2) / (rL i0 - rL i2)) *
        (((Classical.choose (hunit_of_sol p.1 p.2 i0) /
          Classical.choose (hunit_of_sol p.1 p.2 i1) : (𝓞 L)ˣ) : 𝓞 L) : L) +
      ((rL i0 - rL i1) / (rL i0 - rL i2)) *
        (((Classical.choose (hunit_of_sol p.1 p.2 i2) /
          Classical.choose (hunit_of_sol p.1 p.2 i1) : (𝓞 L)ˣ) : 𝓞 L) : L) = 1
    rw [hcoe_div, hcoe_div, hu0, hu1, hu2]
    have hu1_ne : (p.1.1 : L) - rL i1 * (p.1.2 : L) ≠ 0 := by
      rw [← hu1]
      intro h0
      apply Units.ne_zero (Classical.choose (hunit_of_sol p.1 p.2 i1))
      exact Subtype.ext h0
    have hr02_ne : rL i0 - rL i2 ≠ 0 := sub_ne_zero.mpr h02
    field_simp [hu1_ne, hr02_ne]
    ring
  have hfiber_fin : ∀ q : (𝓞 L)ˣ × (𝓞 L)ˣ, {p : solSet | toPair p = q}.Finite := by
    intro q
    by_cases hne : ∃ p₀ : solSet, toPair p₀ = q ∧ p₀.1.2 ≠ 0
    · obtain ⟨p₀, hp₀_q, hy₀_ne⟩ := hne
      refine Set.Finite.subset ((Set.toFinite
        ({(1, 0), (-1, 0), p₀.1, (-p₀.1.1, -p₀.1.2)} : Set (ℤ × ℤ))).preimage
        Subtype.val_injective.injOn) ?_
      rintro p (hp_q : toPair p = q)
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hy_ne : p.1.2 = 0
      · have hsol : |homEval Q m p.1.1 p.1.2| = 1 := p.2
        rw [hy_ne, homEval_zero_right hmonic rfl] at hsol
        rw [abs_pow] at hsol
        have hx1 : |p.1.1| = 1 := by
          by_contra hne1
          rcases eq_or_ne |p.1.1| 0 with h0 | hpos0
          · rw [h0, zero_pow (by omega : m ≠ 0)] at hsol; norm_num at hsol
          · have h2 : 2 ≤ |p.1.1| :=
              lt_of_le_of_ne (Int.one_le_abs (abs_ne_zero.mp hpos0)) (Ne.symm hne1)
            have hpow : (2 : ℤ) ^ 3 ≤ |p.1.1| ^ m :=
              (pow_le_pow_right₀ (by norm_num) hdeg).trans (pow_le_pow_left₀ (by norm_num) h2 m)
            linarith [hpow]
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx1 with hx | hx
        · left; exact Prod.ext hx hy_ne
        · right; left; exact Prod.ext hx hy_ne
      · have hfst : ((toPair p).1 : L) = ((toPair p₀).1 : L) := by rw [hp_q, hp₀_q]
        change (((Classical.choose (hunit_of_sol p.1 p.2 i0) /
          Classical.choose (hunit_of_sol p.1 p.2 i1) : (𝓞 L)ˣ) : 𝓞 L) : L) =
          (((Classical.choose (hunit_of_sol p₀.1 p₀.2 i0) /
            Classical.choose (hunit_of_sol p₀.1 p₀.2 i1) : (𝓞 L)ˣ) : 𝓞 L) : L) at hfst
        rw [hcoe_div, hcoe_div,
          Classical.choose_spec (hunit_of_sol p.1 p.2 i0),
          Classical.choose_spec (hunit_of_sol p.1 p.2 i1),
          Classical.choose_spec (hunit_of_sol p₀.1 p₀.2 i0),
          Classical.choose_spec (hunit_of_sol p₀.1 p₀.2 i1)] at hfst
        have hd1 : (p.1.1 : L) - rL i1 * (p.1.2 : L) ≠ 0 := by
          rw [← Classical.choose_spec (hunit_of_sol p.1 p.2 i1)]
          intro h0
          apply Units.ne_zero (Classical.choose (hunit_of_sol p.1 p.2 i1))
          exact Subtype.ext h0
        have hd2 : (p₀.1.1 : L) - rL i1 * (p₀.1.2 : L) ≠ 0 := by
          rw [← Classical.choose_spec (hunit_of_sol p₀.1 p₀.2 i1)]
          intro h0
          apply Units.ne_zero (Classical.choose (hunit_of_sol p₀.1 p₀.2 i1))
          exact Subtype.ext h0
        rw [div_eq_div_iff hd1 hd2] at hfst
        have hcross : (rL i0 - rL i1) *
            ((p.1.1 : L) * (p₀.1.2 : L) - (p₀.1.1 : L) * (p.1.2 : L)) = 0 := by
          calc (rL i0 - rL i1) *
                ((p.1.1 : L) * (p₀.1.2 : L) - (p₀.1.1 : L) * (p.1.2 : L))
              = ((p.1.1 : L) - rL i0 * (p.1.2 : L)) * ((p₀.1.1 : L) - rL i1 * (p₀.1.2 : L)) -
                ((p₀.1.1 : L) - rL i0 * (p₀.1.2 : L)) * ((p.1.1 : L) - rL i1 * (p.1.2 : L)) := by
                  ring
            _ = 0 := sub_eq_zero.mpr hfst
        have hdetZ : p.1.1 * p₀.1.2 = p₀.1.1 * p.1.2 := by
          have h0 := (mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr h01)
          have h0Z : ((p.1.1 * p₀.1.2 - p₀.1.1 * p.1.2 : ℤ) : L) = ((0 : ℤ) : L) := by
            push_cast; exact h0
          exact sub_eq_zero.mp (Int.cast_injective h0Z)
        have hhom := homEval_cross_eq Q m hdetZ
        have habs_hom := congrArg abs hhom
        have hp_sol : |homEval Q m p.1.1 p.1.2| = 1 := p.2
        have hp₀_sol : |homEval Q m p₀.1.1 p₀.1.2| = 1 := p₀.2
        rw [abs_mul, abs_mul, hp_sol, hp₀_sol, mul_one, mul_one, abs_pow, abs_pow] at habs_hom
        have hy_abs_eq : |p.1.2| = |p₀.1.2| := by
          by_contra hne_abs
          rcases lt_or_gt_of_ne hne_abs with hlt | hgt
          · exact (pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega : m ≠ 0)).ne habs_hom.symm
          · exact (pow_lt_pow_left₀ hgt (abs_nonneg _) (by omega : m ≠ 0)).ne habs_hom
        rcases abs_eq_abs.mp hy_abs_eq with hy_eq | hy_neg
        · have hx_eq : p.1.1 = p₀.1.1 := mul_right_cancel₀ hy₀_ne (hdetZ.trans (by rw [hy_eq]))
          right; right; left; exact Prod.ext hx_eq hy_eq
        · have hx_neg : p.1.1 = -p₀.1.1 := mul_right_cancel₀ hy₀_ne (by
            calc p.1.1 * p₀.1.2 = p₀.1.1 * p.1.2 := hdetZ
              _ = (-p₀.1.1) * p₀.1.2 := by rw [hy_neg]; ring)
          right; right; right; exact Prod.ext hx_neg hy_neg
    · push Not at hne
      refine Set.Finite.subset ((Set.toFinite
        ({(1, 0), (-1, 0)} : Set (ℤ × ℤ))).preimage Subtype.val_injective.injOn) ?_
      rintro p (hp_q : toPair p = q)
      have hy_ne : p.1.2 = 0 := hne p hp_q
      have hsol : |homEval Q m p.1.1 p.1.2| = 1 := p.2
      rw [hy_ne, homEval_zero_right hmonic rfl, abs_pow] at hsol
      have hx1 : |p.1.1| = 1 := by
        by_contra hne1
        rcases eq_or_ne |p.1.1| 0 with h0 | hpos0
        · rw [h0, zero_pow (by omega : m ≠ 0)] at hsol; norm_num at hsol
        · have h2 : 2 ≤ |p.1.1| :=
            lt_of_le_of_ne (Int.one_le_abs (abs_ne_zero.mp hpos0)) (Ne.symm hne1)
          have hpow : (2 : ℤ) ^ 3 ≤ |p.1.1| ^ m :=
            (pow_le_pow_right₀ (by norm_num) hdeg).trans (pow_le_pow_left₀ (by norm_num) h2 m)
          linarith [hpow]
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hx1 with hx | hx
      · left; exact Prod.ext hx hy_ne
      · right; exact Prod.ext hx hy_ne
  have hsub_fin : (Set.univ : Set solSet).Finite := by
    have himg : toPair '' Set.univ ⊆
        {q : (𝓞 L)ˣ × (𝓞 L)ˣ | A * (q.1 : L) + B * (q.2 : L) = 1} := by
      intro q hq
      rcases hq with ⟨p, _, rfl⟩
      exact htoPair_mem p
    refine Set.Finite.subset ((hUE.subset himg).biUnion (fun q _ ↦ hfiber_fin q)) ?_
    intro p _
    exact Set.mem_biUnion ⟨p, trivial, rfl⟩ rfl
  exact (hsub_fin.image Subtype.val).subset (fun p hp ↦ ⟨⟨p, hp⟩, trivial, rfl⟩)

/-- If $P_n(X) = f_n(X, 1)$ has a monic divisor $Q \in \mathbb{Z}[X]$ with $\deg Q \ge 3$ and
$Q$ irreducible over $\mathbb{Q}$, then $f_n(x, y) = \pm 1$ has only finitely many integer
solutions. -/
theorem finite_solutions_of_monic_irreducible_factor {d : ℕ} (hd : 4 ≤ d) (G : Fin d → ℕ → ℤ)
    (n : ℕ) {Q : ℤ[X]} (hmon : Q.Monic) (hdeg : 3 ≤ Q.natDegree)
    (hirr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hdvd : Q ∣ thueSplitUnivar d G n) :
    {p : ℤ × ℤ | |thueSplitEval d G n p.1 p.2| = 1}.Finite := by
  obtain ⟨R, hR⟩ := hdvd
  have hP_mon : (thueSplitUnivar d G n).Monic := thueSplitUnivar_monic (by omega) G n
  have hP_deg : (thueSplitUnivar d G n).natDegree = d := natDegree_thueSplitUnivar d G n
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact hP_mon.ne_zero hR
  have hdeg_add : d = Q.natDegree + R.natDegree := by
    rw [← hP_deg, hR, Polynomial.natDegree_mul hmon.ne_zero hR_ne]
  refine (finite_homEval_solutions_of_monic_irreducible hmon hdeg hirr).subset fun p hp ↦ ?_
  change |thueSplitEval d G n p.1 p.2| = 1 at hp
  change |homEval Q Q.natDegree p.1 p.2| = 1
  rw [← homEval_thueSplitUnivar hd G n, hR, hdeg_add,
    homEval_mul (le_refl _) (le_refl _), abs_mul] at hp
  exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) hp

end IrreducibleFactorCase

section TwoCoprimeFactorsCase

/-- If $P_n(X) = f_n(X, 1)$ has two monic factors $Q_1, Q_2 \in \mathbb{Z}[X]$ of positive degree
that are coprime in $\mathbb{Q}[X]$, then $f_n(x, y) = \pm 1$ has only finitely many integer
solutions (via Bézout's identity $U q_1 + V q_2 = 1$). -/
theorem finite_solutions_of_two_coprime_monic_factors {d : ℕ} (hd : 4 ≤ d) (G : Fin d → ℕ → ℤ)
    (n : ℕ) {Q₁ Q₂ : ℤ[X]} (hmon1 : Q₁.Monic) (hmon2 : Q₂.Monic)
    (hdeg1 : 1 ≤ Q₁.natDegree) (hdeg2 : 1 ≤ Q₂.natDegree)
    (hdvd1 : Q₁ ∣ thueSplitUnivar d G n) (hdvd2 : Q₂ ∣ thueSplitUnivar d G n)
    (hcop : IsCoprime (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ))) :
    {p : ℤ × ℤ | |thueSplitEval d G n p.1 p.2| = 1}.Finite := by
  let q₁ : ℚ[X] := Q₁.map (Int.castRingHom ℚ)
  let q₂ : ℚ[X] := Q₂.map (Int.castRingHom ℚ)
  have hq₁_mon : q₁.Monic := hmon1.map (Int.castRingHom ℚ)
  have hq₂_mon : q₂.Monic := hmon2.map (Int.castRingHom ℚ)
  have hq₁_deg : q₁.natDegree = Q₁.natDegree := hmon1.natDegree_map _
  have hq₂_deg : q₂.natDegree = Q₂.natDegree := hmon2.natDegree_map _
  obtain ⟨U, V, hbez⟩ := hcop
  let m₁ : ℕ := Q₁.natDegree
  let m₂ : ℕ := Q₂.natDegree
  let R : ℚ := 1 + ∑ i ∈ Finset.range m₁, |q₁.coeff i|
  have hR_ge1 : (1 : ℚ) ≤ R := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range m₁, |q₁.coeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [R]; linarith
  let CU : ℚ := ∑ i ∈ Finset.range (U.natDegree + 1), |U.coeff i| * R ^ i
  let CV : ℚ := ∑ i ∈ Finset.range (V.natDegree + 1), |V.coeff i| * R ^ i
  have hCU_nn : 0 ≤ CU := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCV_nn : 0 ≤ CV := Finset.sum_nonneg fun _ _ ↦ by positivity
  let B : ℤ := (Nat.ceil ((R + 1) * (CU + CV + 1)) : ℤ)
  have hB_ge : (R + 1) * (CU + CV + 1) ≤ (B : ℚ) := by
    dsimp [B]; exact_mod_cast Nat.le_ceil ((R + 1) * (CU + CV + 1))
  have hB_ge1 : (1 : ℤ) ≤ B := by
    have h1 : (1 : ℚ) ≤ (B : ℚ) := by nlinarith
    exact_mod_cast h1
  have hP_mon : (thueSplitUnivar d G n).Monic := thueSplitUnivar_monic (by omega) G n
  have hP_deg : (thueSplitUnivar d G n).natDegree = d := natDegree_thueSplitUnivar d G n
  have hhom_fac : ∀ {Q : ℤ[X]} (hmon : Q.Monic) (hdvd : Q ∣ thueSplitUnivar d G n)
      {x y : ℤ}, |thueSplitEval d G n x y| = 1 → |homEval Q Q.natDegree x y| = 1 := by
    intro Q hmon hdvd x y hsol
    obtain ⟨R₀, hR₀⟩ := hdvd
    have hR₀_ne : R₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hR₀; exact hP_mon.ne_zero hR₀
    have hdeg_add : d = Q.natDegree + R₀.natDegree := by
      rw [← hP_deg, hR₀, Polynomial.natDegree_mul hmon.ne_zero hR₀_ne]
    rw [← homEval_thueSplitUnivar hd G n, hR₀, hdeg_add,
      homEval_mul (le_refl _) (le_refl _), abs_mul] at hsol
    exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) hsol
  refine Set.Finite.subset ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).finite_toSet) ?_
  rintro ⟨x, y⟩ (hsol : |thueSplitEval d G n x y| = 1)
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  by_cases hy0 : y = 0
  · subst hy0
    rw [thueSplitEval_def] at hsol
    simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      zero_pow (by omega : d ≠ 0), abs_pow] at hsol
    have hx1 : |x| = 1 := by
      by_contra hne1
      rcases eq_or_ne |x| 0 with h0 | hpos0
      · rw [h0, zero_pow (by omega : d ≠ 0)] at hsol; norm_num at hsol
      · have h2 : 2 ≤ |x| := lt_of_le_of_ne (Int.one_le_abs (abs_ne_zero.mp hpos0)) (Ne.symm hne1)
        have hpow : (2 : ℤ) ^ 4 ≤ |x| ^ d :=
          (pow_le_pow_right₀ (by norm_num) hd).trans (pow_le_pow_left₀ (by norm_num) h2 d)
        omega
    have hx_le : |x| ≤ B := by linarith
    constructor <;> constructor <;> linarith [neg_abs_le x, le_abs_self x]
  · have hq1_sol : |homEval Q₁ m₁ x y| = 1 := hhom_fac hmon1 hdvd1 hsol
    have hq2_sol : |homEval Q₂ m₂ x y| = 1 := hhom_fac hmon2 hdvd2 hsol
    let t : ℚ := (x : ℚ) / (y : ℚ)
    have hyQ : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    have hy_ge1 : (1 : ℚ) ≤ |(y : ℚ)| := by
      exact_mod_cast Int.one_le_abs hy0
    have hy_pos : (0 : ℚ) < |(y : ℚ)| := by linarith
    have hev1_abs : |(y : ℚ)| ^ m₁ * |q₁.eval t| = 1 := by
      have h1 : (((homEval Q₁ m₁ x y : ℤ) : ℚ)) = (y : ℚ) ^ m₁ * q₁.eval t :=
        homEval_coe_field ℚ (le_refl m₁) x hy0
      have h2 : |((homEval Q₁ m₁ x y : ℤ) : ℚ)| = 1 := by exact_mod_cast hq1_sol
      rw [h1, abs_mul, abs_pow] at h2
      exact h2
    have hev2_abs : |(y : ℚ)| ^ m₂ * |q₂.eval t| = 1 := by
      have h1 : (((homEval Q₂ m₂ x y : ℤ) : ℚ)) = (y : ℚ) ^ m₂ * q₂.eval t :=
        homEval_coe_field ℚ (le_refl m₂) x hy0
      have h2 : |((homEval Q₂ m₂ x y : ℤ) : ℚ)| = 1 := by exact_mod_cast hq2_sol
      rw [h1, abs_mul, abs_pow] at h2
      exact h2
    have hq1_le : |q₁.eval t| ≤ |(y : ℚ)|⁻¹ := by
      have hy_pow : |(y : ℚ)| ≤ |(y : ℚ)| ^ m₁ :=
        le_self_pow₀ hy_ge1 (by omega : m₁ ≠ 0)
      have h1 : |q₁.eval t| = (|(y : ℚ)| ^ m₁)⁻¹ :=
        eq_inv_of_mul_eq_one_right hev1_abs
      rw [h1]
      exact inv_anti₀ hy_pos hy_pow
    have hq2_le : |q₂.eval t| ≤ |(y : ℚ)|⁻¹ := by
      have hy_pow : |(y : ℚ)| ≤ |(y : ℚ)| ^ m₂ :=
        le_self_pow₀ hy_ge1 (by omega : m₂ ≠ 0)
      have h1 : |q₂.eval t| = (|(y : ℚ)| ^ m₂)⁻¹ :=
        eq_inv_of_mul_eq_one_right hev2_abs
      rw [h1]
      exact inv_anti₀ hy_pos hy_pow
    have hq1_le1 : |q₁.eval t| ≤ 1 := hq1_le.trans (inv_le_one_of_one_le₀ hy_ge1)
    have ht_le_R : |t| ≤ R := by
      by_contra hgt
      push Not at hgt
      have ht_gt1 : (1 : ℚ) < |t| := lt_of_le_of_lt hR_ge1 hgt
      have ht_pos : (0 : ℚ) < |t| := by linarith
      have hev_split : q₁.eval t = t ^ m₁ + ∑ i ∈ Finset.range m₁, q₁.coeff i * t ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
          hq₁_mon.leadingCoeff, one_mul, hq₁_deg, add_comm]
      have hsum_le : |∑ i ∈ Finset.range m₁, q₁.coeff i * t ^ i| ≤
          (∑ i ∈ Finset.range m₁, |q₁.coeff i|) * |t| ^ (m₁ - 1) := by
        calc |∑ i ∈ Finset.range m₁, q₁.coeff i * t ^ i|
            ≤ ∑ i ∈ Finset.range m₁, |q₁.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range m₁, |q₁.coeff i| * |t| ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_pow]
          _ ≤ ∑ i ∈ Finset.range m₁, |q₁.coeff i| * |t| ^ (m₁ - 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hle : i ≤ m₁ - 1 := by
                have := Finset.mem_range.mp hi; omega
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ ht_gt1.le hle) (abs_nonneg _)
          _ = (∑ i ∈ Finset.range m₁, |q₁.coeff i|) * |t| ^ (m₁ - 1) :=
              (Finset.sum_mul _ _ _).symm
      have htri : |t| ^ m₁ - |∑ i ∈ Finset.range m₁, q₁.coeff i * t ^ i| ≤ |q₁.eval t| := by
        have h := abs_sub_abs_le_abs_sub (t ^ m₁) (-(∑ i ∈ Finset.range m₁, q₁.coeff i * t ^ i))
        rw [abs_neg, sub_neg_eq_add, ← hev_split, abs_pow] at h
        exact h
      have hpow_split : |t| ^ m₁ = |t| ^ (m₁ - 1) * |t| := by
        conv_lhs => rw [show m₁ = (m₁ - 1) + 1 by omega, pow_succ]
      have hpow_ge1 : (1 : ℚ) ≤ |t| ^ (m₁ - 1) := one_le_pow₀ ht_gt1.le
      have hgt1 : (1 : ℚ) < |q₁.eval t| := by
        have hdiff : (1 : ℚ) < |t| - ∑ i ∈ Finset.range m₁, |q₁.coeff i| := by
          dsimp [R] at hgt; linarith
        nlinarith
      linarith
    have hU_le : |U.eval t| ≤ CU := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self U.natDegree)]
      calc |∑ i ∈ Finset.range (U.natDegree + 1), U.coeff i * t ^ i|
          ≤ ∑ i ∈ Finset.range (U.natDegree + 1), |U.coeff i * t ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range (U.natDegree + 1), |U.coeff i| * |t| ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ CU := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) ht_le_R i) (abs_nonneg _)
    have hV_le : |V.eval t| ≤ CV := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self V.natDegree)]
      calc |∑ i ∈ Finset.range (V.natDegree + 1), V.coeff i * t ^ i|
          ≤ ∑ i ∈ Finset.range (V.natDegree + 1), |V.coeff i * t ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range (V.natDegree + 1), |V.coeff i| * |t| ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ CV := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) ht_le_R i) (abs_nonneg _)
    have hbez_ev : (1 : ℚ) ≤ |U.eval t| * |q₁.eval t| + |V.eval t| * |q₂.eval t| := by
      have h1 := congrArg (fun p : ℚ[X] ↦ |p.eval t|) hbez
      simp only [Polynomial.eval_one, abs_one, Polynomial.eval_add, Polynomial.eval_mul] at h1
      calc (1 : ℚ) = |U.eval t * q₁.eval t + V.eval t * q₂.eval t| := h1.symm
        _ ≤ |U.eval t * q₁.eval t| + |V.eval t * q₂.eval t| := abs_add_le _ _
        _ = |U.eval t| * |q₁.eval t| + |V.eval t| * |q₂.eval t| := by rw [abs_mul, abs_mul]
    have hprod_le : |U.eval t| * |q₁.eval t| + |V.eval t| * |q₂.eval t| ≤
        (CU + CV) * |(y : ℚ)|⁻¹ := by
      have h1 : |U.eval t| * |q₁.eval t| ≤ CU * |(y : ℚ)|⁻¹ :=
        mul_le_mul hU_le hq1_le (abs_nonneg _) hCU_nn
      have h2 : |V.eval t| * |q₂.eval t| ≤ CV * |(y : ℚ)|⁻¹ :=
        mul_le_mul hV_le hq2_le (abs_nonneg _) hCV_nn
      linarith
    have hy_bound : |(y : ℚ)| ≤ CU + CV := by
      have h1 : (1 : ℚ) ≤ (CU + CV) / |(y : ℚ)| := by
        rw [div_eq_mul_inv]; linarith
      rwa [le_div_iff₀ hy_pos, one_mul] at h1
    have hx_bound : |(x : ℚ)| ≤ R * (CU + CV) := by
      have hx_eq : |(x : ℚ)| = |t| * |(y : ℚ)| := by
        dsimp [t]
        rw [abs_div, div_mul_cancel₀ _ hy_pos.ne']
      rw [hx_eq]
      exact mul_le_mul ht_le_R hy_bound (abs_nonneg _) (by positivity)
    have hy_leB : |y| ≤ B := by
      have h1 : |(y : ℚ)| ≤ (B : ℚ) := by nlinarith
      exact_mod_cast h1
    have hx_leB : |x| ≤ B := by
      have h1 : |(x : ℚ)| ≤ (B : ℚ) := by nlinarith
      exact_mod_cast h1
    constructor <;> constructor <;>
      linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]

end TwoCoprimeFactorsCase

section SmallIndexMain

/-- **Unconditional fixed-index Thue finiteness**: for every `F : SplitRecurrenceFamily d`
($d \ge 4$) and **every** fixed $n \in \mathbb{N}$ (without any irreducibility assumption on
$f_n(X, 1)$), the Thue equation $f_n(x, y) = \pm 1$ has only finitely many integer solutions
$(x, y) \in \mathbb{Z}^2$. -/
theorem SplitRecurrenceFamily.finite_thueSplitEval_solutions {d : ℕ} (F : SplitRecurrenceFamily d)
    (n : ℕ) :
    {p : ℤ × ℤ | |thueSplitEval d F.G n p.1 p.2| = 1}.Finite := by
  classical
  have hd := F.hd
  let P : ℤ[X] := thueSplitUnivar d F.G n
  have hP_mon : P.Monic := thueSplitUnivar_monic (by omega) F.G n
  have hP_deg : P.natDegree = d := natDegree_thueSplitUnivar d F.G n
  let P_Q : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPQ_mon : P_Q.Monic := hP_mon.map (Int.castRingHom ℚ)
  have hPQ_deg : P_Q.natDegree = d := (hP_mon.natDegree_map _).trans hP_deg
  let facs : Multiset ℚ[X] := UniqueFactorizationMonoid.factors P_Q
  have hfacs_prod : Associated facs.prod P_Q :=
    UniqueFactorizationMonoid.factors_prod hPQ_mon.ne_zero
  have hfacs_irr : ∀ u ∈ facs, Irreducible u :=
    fun u hu ↦ UniqueFactorizationMonoid.irreducible_of_factor u hu
  let normFac : ℚ[X] → ℚ[X] := fun u ↦ C u.leadingCoeff⁻¹ * u
  have assoc_eq_monic : ∀ {p q : ℚ[X]}, Associated p q → p.Monic → q.Monic → p = q := by
    intro p q hassoc hp hq
    rcases hassoc with ⟨w, rfl⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit w.isUnit
    have hlc := hq.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul] at hlc
    have hw0 : (↑w : ℚ[X]).coeff 0 = 1 := by rw [← hdeg0]; exact hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hw0, Polynomial.C_1, mul_one]
  have hnorm_mon : ∀ u ∈ facs, (normFac u).Monic := by
    intro u hu
    have hu_ne : u ≠ 0 := (hfacs_irr u hu).ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hu_ne)]
  have hnorm_irr : ∀ u ∈ facs, Irreducible (normFac u) := by
    intro u hu
    have hu_ne : u ≠ 0 := (hfacs_irr u hu).ne_zero
    have hunit : IsUnit (C u.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hu_ne)).isUnit
    exact ((associated_unit_mul_left u (C u.leadingCoeff⁻¹) hunit).irreducible_iff).mpr
      (hfacs_irr u hu)
  have hnorm_dvd : ∀ u ∈ facs, normFac u ∣ P_Q := by
    intro u hu
    have hu_dvd : u ∣ P_Q := (Multiset.dvd_prod hu).trans hfacs_prod.dvd
    have hunit : IsUnit (C u.leadingCoeff⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hfacs_irr u hu).ne_zero)).isUnit
    exact ((associated_unit_mul_left u (C u.leadingCoeff⁻¹) hunit).dvd_iff_dvd_left).mpr hu_dvd
  have hnorm_deg_pos : ∀ u ∈ facs, 1 ≤ (normFac u).natDegree := by
    intro u hu
    by_contra h0
    have hdeg0 : (normFac u).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hlc := (hnorm_mon u hu).leadingCoeff
    rw [hC, Polynomial.leadingCoeff_C] at hlc
    have hirr1 := hnorm_irr u hu
    rw [hC, hlc, Polynomial.C_1] at hirr1
    exact not_irreducible_one hirr1
  by_cases hcase1 : ∃ u ∈ facs, 3 ≤ (normFac u).natDegree
  · obtain ⟨u, hu, hdeg3⟩ := hcase1
    obtain ⟨Q, hQ_mon, hQ_dvd, hQ_map⟩ :=
      exists_monic_int_factor_of_monic_rat_dvd hP_mon (hnorm_mon u hu) (hnorm_dvd u hu)
    have hQ_deg : 3 ≤ Q.natDegree := by
      have h1 := hQ_mon.natDegree_map (Int.castRingHom ℚ)
      rw [hQ_map] at h1
      omega
    have hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)) := by
      rw [hQ_map]; exact hnorm_irr u hu
    exact finite_solutions_of_monic_irreducible_factor hd F.G n hQ_mon hQ_deg hQ_irr hQ_dvd
  · push Not at hcase1
    by_cases hcase2 : ∃ u₁ ∈ facs, ∃ u₂ ∈ facs, normFac u₁ ≠ normFac u₂
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := hcase2
      have hcop : IsCoprime (normFac u₁) (normFac u₂) := by
        rw [(hnorm_irr u₁ hu₁).coprime_iff_not_dvd]
        intro hdvd
        have hassoc : Associated (normFac u₁) (normFac u₂) :=
          (hnorm_irr u₁ hu₁).associated_of_dvd (hnorm_irr u₂ hu₂) hdvd
        exact hne12 (assoc_eq_monic hassoc (hnorm_mon u₁ hu₁) (hnorm_mon u₂ hu₂))
      obtain ⟨Q₁, hQ₁_mon, hQ₁_dvd, hQ₁_map⟩ :=
        exists_monic_int_factor_of_monic_rat_dvd hP_mon (hnorm_mon u₁ hu₁) (hnorm_dvd u₁ hu₁)
      obtain ⟨Q₂, hQ₂_mon, hQ₂_dvd, hQ₂_map⟩ :=
        exists_monic_int_factor_of_monic_rat_dvd hP_mon (hnorm_mon u₂ hu₂) (hnorm_dvd u₂ hu₂)
      have hQ₁_deg : 1 ≤ Q₁.natDegree := by
        have h1 := hQ₁_mon.natDegree_map (Int.castRingHom ℚ)
        rw [hQ₁_map] at h1
        have := hnorm_deg_pos u₁ hu₁; omega
      have hQ₂_deg : 1 ≤ Q₂.natDegree := by
        have h1 := hQ₂_mon.natDegree_map (Int.castRingHom ℚ)
        rw [hQ₂_map] at h1
        have := hnorm_deg_pos u₂ hu₂; omega
      have hcop' : IsCoprime (Q₁.map (Int.castRingHom ℚ)) (Q₂.map (Int.castRingHom ℚ)) := by
        rw [hQ₁_map, hQ₂_map]; exact hcop
      exact finite_solutions_of_two_coprime_monic_factors hd F.G n hQ₁_mon hQ₂_mon
        hQ₁_deg hQ₂_deg hQ₁_dvd hQ₂_dvd hcop'
    · -- Case 3: all irreducible factors of `P_Q` are associates of one `q` of degree 1 or 2
      exfalso
      push Not at hcase2
      have hfacs_ne : facs ≠ 0 := by
        intro h0
        rw [h0, Multiset.prod_zero] at hfacs_prod
        have hdeg0 := assoc_eq_monic hfacs_prod monic_one hPQ_mon
        have := congrArg Polynomial.natDegree hdeg0
        rw [Polynomial.natDegree_one, hPQ_deg] at this
        omega
      obtain ⟨u₀, hu₀⟩ := Multiset.exists_mem_of_ne_zero hfacs_ne
      let q : ℚ[X] := normFac u₀
      have hq_mon : q.Monic := hnorm_mon u₀ hu₀
      have hq_irr : Irreducible q := hnorm_irr u₀ hu₀
      have hq_deg1 : 1 ≤ q.natDegree := hnorm_deg_pos u₀ hu₀
      have hq_deg2 : q.natDegree ≤ 2 := by
        dsimp [q]; have := hcase1 u₀ hu₀; omega
      have hpow_eq : P_Q = q ^ facs.card := by
        have hassoc_pow : Associated facs.prod (q ^ facs.card) := by
          have h1 : facs.map normFac = Multiset.replicate facs.card q := by
            rw [Multiset.eq_replicate]
            refine ⟨by simp, fun y hy ↦ ?_⟩
            rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
            exact hcase2 u hu u₀ hu₀
          have hassoc_map_gen : ∀ s : Multiset ℚ[X], (∀ a ∈ s, a ≠ 0) →
              Associated s.prod (s.map normFac).prod := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | @cons a s ih =>
              rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
              have ha_ne : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
              have hunit_a : IsUnit (C a.leadingCoeff⁻¹) :=
                isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ha_ne)).isUnit
              have ha_assoc : Associated a (normFac a) :=
                (associated_unit_mul_left a (C a.leadingCoeff⁻¹) hunit_a).symm
              exact ha_assoc.mul_mul (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
          have hassoc_map : Associated facs.prod (facs.map normFac).prod :=
            hassoc_map_gen facs fun a ha ↦ (hfacs_irr a ha).ne_zero
          rw [h1, Multiset.prod_replicate] at hassoc_map
          exact hassoc_map
        exact assoc_eq_monic (hfacs_prod.symm.trans hassoc_pow) hPQ_mon (hq_mon.pow facs.card)
      have hq_dvd_PQ : q ∣ P_Q := by
        rw [hpow_eq]; exact dvd_pow_self q (Multiset.card_pos.mpr hfacs_ne).ne'
      obtain ⟨Q, hQ_mon, _, hQ_map⟩ :=
        exists_monic_int_factor_of_monic_rat_dvd hP_mon hq_mon hq_dvd_PQ
      let s : ℕ := facs.card
      have hs_pos : 0 < s := Multiset.card_pos.mpr hfacs_ne
      have hQ_deg1 : 1 ≤ Q.natDegree := by
        have h1 := hQ_mon.natDegree_map (Int.castRingHom ℚ)
        rw [hQ_map] at h1; omega
      have hQ_deg2 : Q.natDegree ≤ 2 := by
        have h1 := hQ_mon.natDegree_map (Int.castRingHom ℚ)
        rw [hQ_map] at h1; omega
      have hP_eq_pow : P = Q ^ s := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [Polynomial.map_pow, hQ_map]
        exact hpow_eq
      have hs_ge2 : 2 ≤ s := by
        have hdeg_eq : d = s * Q.natDegree := by
          rw [← hP_deg, hP_eq_pow, hQ_mon.natDegree_pow]
        nlinarith
      have hprod_eq : Q ^ s + 1 = ∏ i : Fin d, (X - C (F.G i n)) := by
        rw [← hP_eq_pow]
        dsimp [P]
        rw [thueSplitUnivar_def]
        ring
      have hQ_eval_neg1 : ∀ i : Fin d, Q.eval (F.G i n) = -1 := by
        intro i
        have hev := congrArg (fun f : ℤ[X] ↦ f.eval (F.G i n)) hprod_eq
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one,
          Polynomial.eval_prod] at hev
        have hzero : ∏ k : Fin d, (X - C (F.G k n)).eval (F.G i n) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        rw [hzero] at hev
        have hpow_neg1 : (Q.eval (F.G i n)) ^ s = -1 := by linarith
        have habs1 : |Q.eval (F.G i n)| = 1 := by
          have habs_pow : |Q.eval (F.G i n)| ^ s = 1 := by
            rw [← abs_pow, hpow_neg1]; norm_num
          by_contra hne1
          rcases eq_or_ne |Q.eval (F.G i n)| 0 with h0 | hpos0
          · rw [h0, zero_pow hs_pos.ne'] at habs_pow; norm_num at habs_pow
          · have h2 : 2 ≤ |Q.eval (F.G i n)| :=
              lt_of_le_of_ne (Int.one_le_abs (abs_ne_zero.mp hpos0)) (Ne.symm hne1)
            have hpow_ge : (2 : ℤ) ^ 2 ≤ |Q.eval (F.G i n)| ^ s :=
              (pow_le_pow_right₀ (by norm_num) hs_ge2).trans
                (pow_le_pow_left₀ (by norm_num) h2 s)
            linarith [hpow_ge]
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs1 with h1 | hm1
        · rw [h1, one_pow] at hpow_neg1; norm_num at hpow_neg1
        · exact hm1
      have hs_odd : Odd s := by
        let i₀ : Fin d := ⟨0, by omega⟩
        have hev := congrArg (fun f : ℤ[X] ↦ f.eval (F.G i₀ n)) hprod_eq
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_prod,
          hQ_eval_neg1 i₀] at hev
        have hzero : ∏ k : Fin d, (X - C (F.G k n)).eval (F.G i₀ n) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
        rw [hzero] at hev
        rcases Nat.even_or_odd s with heven | hodd
        · rw [heven.neg_one_pow] at hev; norm_num at hev
        · exact hodd
      have hs_ge3 : 3 ≤ s := by
        rcases hs_odd with ⟨k, hk⟩; omega
      have hQ1_deg_gt : (1 : ℤ[X]).degree < Q.degree :=
        Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_one]; omega)
      have hQ1_mon : (Q + 1).Monic := hQ_mon.add_of_left hQ1_deg_gt
      have hQ1_deg : (Q + 1).natDegree = Q.natDegree :=
        Polynomial.natDegree_add_eq_left_of_degree_lt hQ1_deg_gt
      have hQ1_ne : Q + 1 ≠ 0 := hQ1_mon.ne_zero
      -- Pigeonhole on the `d ≥ 4` sequences `F.G i n` into `(Q + 1).roots` (card ≤ 2)
      have hcard_lt : Fintype.card ((Q + 1).roots.toFinset) < Fintype.card (Fin d) := by
        rw [Fintype.card_coe]
        calc ((Q + 1).roots.toFinset).card
            ≤ (Q + 1).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Q + 1).natDegree := Polynomial.card_roots' _
          _ ≤ 2 := by rw [hQ1_deg]; exact hQ_deg2
          _ < 4 := by norm_num
          _ ≤ d := hd
          _ = Fintype.card (Fin d) := (Fintype.card_fin d).symm
      let toRoot : Fin d → (Q + 1).roots.toFinset := fun i ↦
        ⟨F.G i n, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ1_ne).mpr (by
          rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_one, hQ_eval_neg1 i]; ring))⟩
      obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt toRoot hcard_lt
      have hG_eq : F.G i₁ n = F.G i₂ n := congrArg Subtype.val hi_eq
      let r : ℤ := F.G i₁ n
      -- `(X - C r) ^ 2` divides `∏ k : Fin d, (X - C (F.G k n)) = Q ^ s + 1`
      have hsq_dvd : (X - C r) ^ 2 ∣ Q ^ s + 1 := by
        rw [hprod_eq, sq]
        have hsplit1 := Finset.mul_prod_erase Finset.univ (fun k : Fin d ↦ X - C (F.G k n))
          (Finset.mem_univ i₁)
        have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
          Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩
        have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase i₁)
          (fun k : Fin d ↦ X - C (F.G k n)) hi₂_mem
        rw [← hsplit1, ← hsplit2, ← mul_assoc]
        have h2_eq : X - C (F.G i₂ n) = X - C r := by rw [← hG_eq]
        rw [h2_eq]
        exact dvd_mul_right _ _
      obtain ⟨W, hW⟩ := hsq_dvd
      have hderiv_eq : (Q ^ s + 1).derivative =
          (X - C r) * (2 * W + (X - C r) * W.derivative) := by
        rw [hW, Polynomial.derivative_mul, Polynomial.derivative_pow]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one, Nat.cast_ofNat, Polynomial.C_ofNat, Nat.reduceSub, pow_one]
        ring
      have hderiv_lhs : (Q ^ s + 1).derivative = C (s : ℤ) * Q ^ (s - 1) * Q.derivative := by
        rw [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_one,
          add_zero]
      have hderiv_r : Q.derivative.eval r = 0 := by
        have hev := congrArg (fun f : ℤ[X] ↦ f.eval r) (hderiv_lhs.symm.trans hderiv_eq)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul] at hev
        have hQr : Q.eval r = -1 := hQ_eval_neg1 i₁
        rw [hQr] at hev
        have hs_ne : (s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_ne : (-1 : ℤ) ^ (s - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hs_ne hpow_ne)
      have hQ1_deriv_r : (Q + 1).derivative.eval r = 0 := by
        rw [Polynomial.derivative_add, Polynomial.derivative_one, add_zero]; exact hderiv_r
      by_cases hdeg_eq1 : Q.natDegree = 1
      · have hQ1_deg1 : (Q + 1).natDegree = 1 := hQ1_deg.trans hdeg_eq1
        have hQ1_lin : Q + 1 = X + C ((Q + 1).coeff 0) := by
          have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := Q + 1) (by omega)
          have h1 : (Q + 1).coeff 1 = 1 := by
            rw [← hQ1_deg1, Polynomial.coeff_natDegree, hQ1_mon.leadingCoeff]
          rw [h1, Polynomial.C_1, one_mul] at h
          exact h
        have hderiv1 : (Q + 1).derivative = 1 := by
          rw [hQ1_lin, Polynomial.derivative_add, Polynomial.derivative_X,
            Polynomial.derivative_C, add_zero]
        rw [hderiv1, Polynomial.eval_one] at hQ1_deriv_r
        norm_num at hQ1_deriv_r
      · have hdeg_eq2 : Q.natDegree = 2 := by omega
        have hQ1_deg2 : (Q + 1).natDegree = 2 := hQ1_deg.trans hdeg_eq2
        have hQ1_r : (Q + 1).eval r = 0 := by
          rw [Polynomial.eval_add, Polynomial.eval_one, hQ_eval_neg1 i₁]; ring
        obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_r
        have hH_r : H.eval r = 0 := by
          have hd1 := congrArg Polynomial.derivative hH
          rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul] at hd1
          have hev := congrArg (fun f : ℤ[X] ↦ f.eval r) hd1
          simp only [hQ1_deriv_r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
          exact hev.symm
        obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hH_r
        have hQ1_sq_mul : Q + 1 = (X - C r) ^ 2 * U := by
          rw [hH, hU, sq]; ring
        have hU_ne : U ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hQ1_sq_mul; exact hQ1_ne hQ1_sq_mul
        have hX_mon : ((X - C r) ^ 2 : ℤ[X]).Monic := (Polynomial.monic_X_sub_C r).pow 2
        have hU_deg0 : U.natDegree = 0 := by
          have h1 := congrArg Polynomial.natDegree hQ1_sq_mul
          rw [hQ1_deg2, Polynomial.natDegree_mul hX_mon.ne_zero hU_ne,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h1
          omega
        have hU_eq1 : U = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hU_deg0] at hQ1_sq_mul ⊢
          have hlc := congrArg Polynomial.leadingCoeff hQ1_sq_mul
          rw [hQ1_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hX_mon.leadingCoeff,
            Polynomial.leadingCoeff_C, one_mul] at hlc
          rw [← hlc, Polynomial.C_1]
        rw [hU_eq1, mul_one] at hQ1_sq_mul
        have hQ_fac : Q = (X - C r - 1) * (X - C r + 1) := by
          have h1 : Q = (X - C r) ^ 2 - 1 := eq_sub_of_add_eq hQ1_sq_mul
          rw [h1]; ring
        have hq_fac : q = (X - C (r : ℚ) - 1) * (X - C (r : ℚ) + 1) := by
          rw [← hQ_map, hQ_fac, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
          rfl
        have hnot_unit1 : ¬IsUnit (X - C (r : ℚ) - 1) := by
          intro hu
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have h1 : (X - C (r : ℚ) - 1).natDegree = 1 := by
            have heq : X - C (r : ℚ) - 1 = X + C (-(r : ℚ) - 1) := by
              simp only [map_sub, map_neg, Polynomial.C_1]; ring
            rw [heq, Polynomial.natDegree_X_add_C]
          omega
        have hnot_unit2 : ¬IsUnit (X - C (r : ℚ) + 1) := by
          intro hu
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have h1 : (X - C (r : ℚ) + 1).natDegree = 1 := by
            have heq : X - C (r : ℚ) + 1 = X + C (-(r : ℚ) + 1) := by
              simp only [map_add, map_neg, Polynomial.C_1]; ring
            rw [heq, Polynomial.natDegree_X_add_C]
          omega
        exact (hq_irr.isUnit_or_isUnit hq_fac).elim hnot_unit1 hnot_unit2

end SmallIndexMain

end Papers.arxiv_2406_01111
