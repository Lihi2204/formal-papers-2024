module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07034.QuadraticFieldParams
public import Papers.arxiv_2408_07034.VsemirnovDecomp

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Vsemirnov Cyclotomic Product Identities and Jacobsthal Pairings

This module establishes the cyclotomic product identities, Vandermonde-diagonal determinant
cancellations, and elementary Jacobsthal-sum product evaluations needed in Sections 3–5 of
Liu, Sun, and Wang (`arXiv:2408.07034`):

1. **Half-interval even products (`[V1, Cor 2 (4.6)]`) and `d_{00}⁻¹` for `p ≡ 3 (mod 4)`**:
   `prod_Icc_one_add_vsemirnovZeta_even`, `vsemirnov_cor_4_6`, and
   `vsemirnovDiag_zero_inv_mod_four_eq_three`.
2. **Determinant cancellation**: `vsemirnovV_sq_mul_det_vsemirnovD` and
   `vsemirnovV_sq_mul_vsemirnovD_sq`.
3. **Vsemirnov's `f₁`, `f₂` and Section 5 factorization**: `vsemirnovF1`, `vsemirnovF2`,
   `vsemirnovF2_ne_zero`, and `prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2`.
4. **Jacobsthal counting and `∏_{1 ≤ a < b ≤ p - 1} (t_a + t_b)`**: exact norm-square and phase
   evaluations for all odd primes `p`.
5. **Main normalization identities**: `vsemirnov_eq_4_10` (`p ≡ 1 (mod 4)`) and
   `vsemirnov_mod_four_eq_three_prod_eq` (`p ≡ 3 (mod 4)`).

## Main declarations

* `Papers.arxiv_2408_07034.prod_Icc_one_add_vsemirnovZeta_even`,
  `Papers.arxiv_2408_07034.vsemirnov_cor_4_6`,
  `Papers.arxiv_2408_07034.vsemirnovDiag_zero_inv_mod_four_eq_three`
* `Papers.arxiv_2408_07034.vsemirnovV_sq_mul_det_vsemirnovD`,
  `Papers.arxiv_2408_07034.vsemirnovV_sq_mul_vsemirnovD_sq`
* `Papers.arxiv_2408_07034.vsemirnovF1`, `Papers.arxiv_2408_07034.vsemirnovF2`,
  `Papers.arxiv_2408_07034.vsemirnovF2_ne_zero`,
  `Papers.arxiv_2408_07034.prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2`
* `Papers.arxiv_2408_07034.vsemirnov_eq_4_10`,
  `Papers.arxiv_2408_07034.vsemirnov_mod_four_eq_three_prod_eq`

## Source correspondence

* Section 4–5 (`\cite[Cor 2 (4.6), (4.10)]{V1}`, `\cite{V3}`): `vsemirnov_cor_4_6`,
  `vsemirnovF1`, `vsemirnovF2`, `prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2`,
  `vsemirnov_eq_4_10`, `vsemirnov_mod_four_eq_three_prod_eq`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset

/-! ### 0. Internal Cyclotomic and Finset Helpers -/

private lemma prod_Icc_split_even_neg_even {M : Type*} [CommMonoid M] {p : ℕ}
    (hp_odd : Odd p) (f : ℕ → M) :
    ∏ r ∈ Finset.Icc 1 (p - 1), f r =
      (∏ s ∈ Finset.Icc 1 ((p - 1) / 2), f (2 * s)) *
        ∏ r ∈ Finset.Icc 1 ((p - 1) / 2), f (p - 2 * r) := by
  let S₁ := (Finset.Icc 1 ((p - 1) / 2)).image (fun s ↦ 2 * s)
  let S₂ := (Finset.Icc 1 ((p - 1) / 2)).image (fun r ↦ p - 2 * r)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_image.mp hx1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨r, hr, hsr⟩
    rw [Finset.mem_Icc] at hs hr; omega
  have hunion : Finset.Icc 1 (p - 1) = S₁ ∪ S₂ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S₁, S₂]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, by rintro (⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega⟩
    rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, ⟨by omega, by omega⟩, rfl⟩
    · exact Or.inr ⟨(p - (2 * k + 1)) / 2, ⟨by omega, by omega⟩, by omega⟩
  rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ hab ↦ by omega),
    Finset.prod_image (fun a ha b hb hab ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]

private lemma sum_Icc_one_nat (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) / 2 := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
  have h := Finset.sum_range_id (n + 1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)] at h
  simpa [Nat.add_sub_cancel, mul_comm] using h

@[to_additive]
private lemma prod_fin_eq_prod_Icc {n : ℕ} {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin n, f (i.val + 1)) = ∏ k ∈ Finset.Icc 1 n, f k := by
  have himg : Finset.Icc 1 n = Finset.univ.image (fun i : Fin n ↦ i.val + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨k - 1, by omega⟩, by simp; omega⟩,
      by rintro ⟨i, rfl⟩; exact ⟨Nat.succ_pos _, i.isLt⟩⟩
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj hab)]

private lemma vsemirnovZeta_zpow_eq_of_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : a ≡ b [ZMOD p]) : vsemirnovZeta p ^ a = vsemirnovZeta p ^ b := by
  have h1 : vsemirnovZeta p ^ (a - b) = 1 :=
    (vsemirnovZeta_zpow_eq_one_iff _).mpr (Int.modEq_iff_dvd.mp hab.symm)
  rwa [zpow_sub₀ (vsemirnovZeta_ne_zero p),
    div_eq_one_iff_eq (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))] at h1

private lemma vsemirnovZeta_pow_sub_of_le {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k ≤ p) :
    vsemirnovZeta p ^ (p - k) = vsemirnovZeta p ^ (-(k : ℤ)) := by
  rw [← zpow_natCast]
  refine vsemirnovZeta_zpow_eq_of_modEq (p := p) (Int.modEq_iff_dvd.mpr ?_)
  rw [show (-(k : ℤ)) - ((p - k : ℕ) : ℤ) = -(p : ℤ) by omega]
  exact dvd_neg.mpr dvd_rfl

private lemma legendreSym_sq_one_of_pos_le {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) : (legendreSym p k : ℂ) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  exact_mod_cast legendreSym.sq_one p (by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk1 (by omega))

private lemma legendreSym_two_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (legendreSym p 2 : ℂ) ^ 2 = 1 := by
  have := (Fact.out : p.Prime).two_le
  simpa using legendreSym_sq_one_of_pos_le (p := p) (k := 2) (by decide) (by omega)

private lemma legendreSym_neg_one_sq {p : ℕ} [Fact p.Prime] :
    (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
  exact_mod_cast legendreSym.sq_one p (by simp)

private lemma legendreSym_nat_sub {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a ≤ p) :
    legendreSym p ((p - a : ℕ) : ℤ) = legendreSym p (-1) * legendreSym p a := by
  have hm : ((p - a : ℕ) : ℤ) ≡ (-1) * (a : ℤ) [ZMOD p] := by
    rw [Nat.cast_sub ha]; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  rw [legendreSym.mod, Int.ModEq.eq hm, ← legendreSym.mod, legendreSym.mul]

private lemma vsemirnovZeta_pow_eq_cos_sin (p k : ℕ) :
    vsemirnovZeta p ^ k = (Real.cos (2 * Real.pi * k / p) : ℂ) +
        Complex.I * (Real.sin (2 * Real.pi * k / p) : ℂ) ∧
      vsemirnovZeta p ^ (-(k : ℤ)) = (Real.cos (2 * Real.pi * k / p) : ℂ) -
        Complex.I * (Real.sin (2 * Real.pi * k / p) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * k / p
  have hp : vsemirnovZeta p ^ k = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [vsemirnovZeta_pow]; congr 1; push_cast [θ]; ring
  have hn : vsemirnovZeta p ^ (-(k : ℤ)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [vsemirnovZeta_zpow]; congr 1; push_cast [θ]; ring
  rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; exact ⟨by ring, by ring⟩

private lemma vsemirnovZeta_pow_add_zpow_neg (p k : ℕ) :
    vsemirnovZeta p ^ k + vsemirnovZeta p ^ (-(k : ℤ)) =
      2 * (Real.cos (2 * Real.pi * k / p) : ℂ) := by
  have h := vsemirnovZeta_pow_eq_cos_sin p k; rw [h.1, h.2]; ring

private lemma vsemirnovZeta_pow_sub_zpow_neg (p k : ℕ) :
    vsemirnovZeta p ^ k - vsemirnovZeta p ^ (-(k : ℤ)) =
      2 * Complex.I * (Real.sin (2 * Real.pi * k / p) : ℂ) := by
  have h := vsemirnovZeta_pow_eq_cos_sin p k; rw [h.1, h.2]; ring

private lemma vsemirnovZeta_pow_mul_neg (p m : ℕ) :
    vsemirnovZeta p ^ m * vsemirnovZeta p ^ (-(m : ℤ)) = 1 := by
  rw [← zpow_natCast, ← zpow_add₀ (vsemirnovZeta_ne_zero p), add_neg_cancel, zpow_zero]

private lemma vsemirnovZeta_two_mul_factors (p k : ℕ) :
    (1 + vsemirnovZeta p ^ (2 * k) =
        vsemirnovZeta p ^ k * (2 * (Real.cos (2 * Real.pi * k / p) : ℂ))) ∧
      (1 + vsemirnovZeta p ^ (-2 * (k : ℤ)) =
        vsemirnovZeta p ^ (-(k : ℤ)) * (2 * (Real.cos (2 * Real.pi * k / p) : ℂ))) ∧
      (1 - vsemirnovZeta p ^ (2 * k) =
        (-Complex.I) * vsemirnovZeta p ^ k * (2 * (Real.sin (2 * Real.pi * k / p) : ℂ))) ∧
      (1 - vsemirnovZeta p ^ (-2 * (k : ℤ)) =
        Complex.I * vsemirnovZeta p ^ (-(k : ℤ)) *
          (2 * (Real.sin (2 * Real.pi * k / p) : ℂ))) := by
  obtain ⟨hp, hn⟩ := vsemirnovZeta_pow_eq_cos_sin p k
  have hsq : vsemirnovZeta p ^ (2 * k) = vsemirnovZeta p ^ k * vsemirnovZeta p ^ k := by
    rw [two_mul, pow_add]
  have hnsq : vsemirnovZeta p ^ (-2 * (k : ℤ)) =
      vsemirnovZeta p ^ (-(k : ℤ)) * vsemirnovZeta p ^ (-(k : ℤ)) := by
    rw [show -2 * (k : ℤ) = -(k : ℤ) + -(k : ℤ) by ring, zpow_add₀ (vsemirnovZeta_ne_zero p)]
  have hmul := vsemirnovZeta_pow_mul_neg p k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsq, ← hmul, ← mul_add, hp, hn]; ring
  · rw [hnsq, ← hmul, mul_comm (vsemirnovZeta p ^ k), ← mul_add, hp, hn]; ring
  · rw [hsq, ← hmul, ← mul_sub, hp, hn]; ring
  · rw [hnsq, ← hmul, mul_comm (vsemirnovZeta p ^ k), ← mul_sub, hp, hn]; ring

@[to_additive]
private lemma prod_filter_pred_eq_prod_filter {m : ℕ} {M : Type*} [CommMonoid M]
    (P : Fin m → Fin m → Prop) [DecidableRel P] (f : Fin m → Fin m → M) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (P i), f i j) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ P q.1 q.2), f q.1 q.2 := by
  simp_rw [Finset.prod_filter]
  exact (Fintype.prod_prod_type
    (fun q : Fin m × Fin m ↦ if P q.1 q.2 then f q.1 q.2 else 1)).symm

@[to_additive]
private lemma prod_Ioi_eq_prod_filter {m : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin m → Fin m → M) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), f q.1 q.2 := by
  simp_rw [show ∀ i : Fin m, Finset.Ioi i = Finset.univ.filter (fun j ↦ i < j) from
    fun i ↦ by ext; simp]
  exact prod_filter_pred_eq_prod_filter (· < ·) f

private lemma prod_square_split {m : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin m → Fin m → M) :
    (∏ i : Fin m, ∏ j : Fin m, f i j) =
      (∏ i : Fin m, f i i) *
        (∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), f q.1 q.2) *
        (∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2), f q.2 q.1) := by
  let Sdiag := Finset.univ.image (fun i : Fin m ↦ (i, i))
  let Slt := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)
  let Sgt := Slt.image Prod.swap
  have hd1 : Disjoint Sdiag Slt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at h2; exact lt_irrefl i h2
  have hd2 : Disjoint (Sdiag ∪ Slt) Sgt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
    simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
      rw [Prod.swap, Prod.mk.injEq] at hi; rw [← hi.2, ← hi.1] at hr; exact lt_irrefl i hr
    · simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at h1; exact lt_asymm hr h1
  have hu : (Finset.univ : Finset (Fin m × Fin m)) = (Sdiag ∪ Slt) ∪ Sgt := by
    ext q; simp only [Sdiag, Slt, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl ⟨q.1, Prod.ext rfl h⟩)
    · exact Or.inr ⟨(q.2, q.1), h, rfl⟩
  conv_lhs =>
    rw [← Fintype.prod_prod_type', hu, Finset.prod_union hd2, Finset.prod_union hd1,
      Finset.prod_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
      Finset.prod_image (fun a _ b _ h ↦ Prod.swap_injective h)]
  rfl

@[to_additive]
private lemma prod_Ioi_succ_image {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin (n + 1) → M) (i : Fin n) :
    ∏ j ∈ Finset.Ioi i.succ, f j = ∏ k ∈ Finset.Ioi i, f k.succ := by
  have himg : Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
    ext j; simp only [Finset.mem_Ioi, Finset.mem_image]
    refine ⟨fun hj ↦ ?_, by rintro ⟨k, hk, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hk⟩
    have hj' := Fin.lt_def.mp hj; simp only [Fin.val_succ] at hj'
    exact ⟨⟨j.val - 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), Fin.ext (by simp; omega)⟩
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ Fin.succ_injective _ hab]

@[to_additive sum_Ioi_add_eq_nsmul_sum]
private lemma prod_Ioi_mul_eq_prod_pow {m : ℕ} {M : Type*} [CommMonoid M] (a : Fin m → M) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a i * a j)) = (∏ i : Fin m, a i) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · have hIoi0 : Finset.Ioi (0 : Fin (m' + 1 + 1)) = Finset.univ.image Fin.succ := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hj ↦ ⟨⟨j.val - 1, by omega⟩,
            Fin.ext (by simp only [Fin.val_succ]; have := Fin.pos_iff_ne_zero.mpr hj.ne'; omega)⟩,
          by rintro ⟨k, rfl⟩; exact Fin.succ_pos k⟩
      have h0 : ∏ j ∈ Finset.Ioi (0 : Fin (m' + 1 + 1)), (a 0 * a j) =
          a 0 ^ (m' + 1) * ∏ k : Fin (m' + 1), a k.succ := by
        rw [hIoi0, Finset.prod_image fun x _ y _ h ↦ Fin.succ_injective _ h,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htail : (∏ i : Fin (m' + 1), ∏ j ∈ Finset.Ioi i.succ, (a i.succ * a j)) =
          ∏ i : Fin (m' + 1), ∏ k ∈ Finset.Ioi i, (a i.succ * a k.succ) :=
        Finset.prod_congr rfl fun i _ ↦ prod_Ioi_succ_image (fun j ↦ a i.succ * a j) i
      rw [Fin.prod_univ_succ (fun i ↦ ∏ j ∈ Finset.Ioi i, (a i * a j)), h0, htail,
        ih (fun k ↦ a k.succ), Fin.prod_univ_succ a]
      simp only [Nat.add_sub_cancel]
      set P := ∏ k : Fin (m' + 1), a k.succ
      rw [mul_assoc, ← pow_succ' P m', ← mul_pow]

private lemma card_filter_lt_fin (m : ℕ) :
    (Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)).card = m * (m - 1) / 2 := by
  have h1 : (Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)).card =
      ∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, 1 := by
    rw [Finset.card_eq_sum_ones, ← sum_Ioi_eq_sum_filter (fun _ _ ↦ (1 : ℕ))]
  have h2 := sum_Ioi_add_eq_nsmul_sum (fun _ : Fin m ↦ (1 : ℕ))
  have h3 : ∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, (1 + 1 : ℕ) =
      2 * ∑ i : Fin m, ∑ _j ∈ Finset.Ioi i, (1 : ℕ) := by simp only [Finset.mul_sum]; rfl
  rw [h3, ← h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm (m - 1) m] at h2
  rw [← h2, Nat.mul_div_cancel_left _ (by decide)]

/-! ### 1. Half-Interval Even Products and `d_{00}⁻¹` for `p ≡ 3 (mod 4)` -/

private lemma prod_Icc_one_add_two_mul_cos_factor (p n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (2 * i)) =
      vsemirnovZeta p ^ (n * (n + 1) / 2) *
        ((∏ i ∈ Finset.Icc 1 n, (2 * Real.cos (2 * Real.pi * i / p)) : ℝ) : ℂ) := by
  have hc : ∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (2 * i)) = ∏ i ∈ Finset.Icc 1 n,
      (vsemirnovZeta p ^ i * ((2 * Real.cos (2 * Real.pi * i / p) : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [(vsemirnovZeta_two_mul_factors p i).1]; push_cast; rfl
  rw [hc, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_pow_eq_pow_sum,
    sum_Icc_one_nat]

private lemma prod_Icc_two_mul_cos_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ i ∈ Finset.Icc 1 ((p - 1) / 2), (2 * Real.cos (2 * Real.pi * i / p)) =
      (legendreSym p 2 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd_val : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  let n : ℕ := (p - 1) / 2
  set P : ℝ := ∏ i ∈ Finset.Icc 1 n, (2 * Real.cos (2 * Real.pi * i / p))
  have hprod1 := prod_Icc_one_add_two_mul_cos_factor p n
  have hprod2 : ∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (p - 2 * i)) =
      vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * (P : ℂ) := by
    have hc : ∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (p - 2 * i)) = ∏ i ∈ Finset.Icc 1 n,
        (vsemirnovZeta p ^ (-(i : ℤ)) * ((2 * Real.cos (2 * Real.pi * i / p) : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; rw [vsemirnovZeta_pow_sub_of_le (by omega),
          show -((2 * i : ℕ) : ℤ) = -2 * (i : ℤ) by push_cast; ring,
          (vsemirnovZeta_two_mul_factors p i).2.1]; push_cast; rfl
    rw [hc, Finset.prod_mul_distrib, ← Complex.ofReal_prod]; congr 1
    simp_rw [zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_Icc_one_nat,
      ← zpow_natCast, ← zpow_neg]
  have hP2 : P ^ 2 = 1 := by
    have hsplit := prod_Icc_split_even_neg_even hp_odd (fun r ↦ (1 + vsemirnovZeta p ^ r))
    rw [prod_Icc_one_add_vsemirnovZeta hp2] at hsplit
    change 1 = (∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (2 * i))) *
      ∏ i ∈ Finset.Icc 1 n, (1 + vsemirnovZeta p ^ (p - 2 * i)) at hsplit
    rw [hprod1, hprod2] at hsplit
    exact_mod_cast (show (P : ℂ) ^ 2 = 1 by
      calc (P : ℂ) ^ 2 = (vsemirnovZeta p ^ (n * (n + 1) / 2) *
            vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) * (P : ℂ) ^ 2 := by
            rw [vsemirnovZeta_pow_mul_neg, one_mul]
        _ = 1 := by rw [hsplit]; ring)
  let s : ℕ → ℝ := fun i ↦ if 4 * i < p then 1 else -1
  have hs_pos : ∀ i ∈ Finset.Icc 1 n, 0 < s i * (2 * Real.cos (2 * Real.pi * i / p)) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi.1
    by_cases h4 : 4 * i < p
    · have h4r : (4 * i : ℝ) < p := by exact_mod_cast h4
      have hlo : -(Real.pi / 2) < 2 * Real.pi * i / p := by
        linarith [Real.pi_pos, show (0 : ℝ) < 2 * Real.pi * i / p by positivity]
      have hhi : 2 * Real.pi * i / p < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hp_pos zero_lt_two]; nlinarith [Real.pi_pos]
      simp only [s, h4, ↓reduceIte, one_mul]; linarith [Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩]
    · have h4gt : (p : ℝ) < 4 * i := by exact_mod_cast (by omega : p < 4 * i)
      have h2le : (2 * i : ℝ) < p := by exact_mod_cast (by omega : 2 * i < p)
      have hlo : Real.pi / 2 < 2 * Real.pi * i / p := by
        rw [div_lt_div_iff₀ zero_lt_two hp_pos]; nlinarith [Real.pi_pos]
      have hhi : 2 * Real.pi * i / p < Real.pi + Real.pi / 2 := by
        linarith [Real.pi_pos, (div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos] :
          2 * Real.pi * i < Real.pi * p)]
      simp only [s, h4, ↓reduceIte]; nlinarith [Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi]
  have hS_eval : ∏ i ∈ Finset.Icc 1 n, s i = (-1 : ℝ) ^ (n - (p - 1) / 4) := by
    have hu : Finset.Icc 1 n = Finset.Icc 1 ((p - 1) / 4) ∪ Finset.Icc ((p - 1) / 4 + 1) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 ((p - 1) / 4)) (Finset.Icc ((p - 1) / 4 + 1) n) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have h2 : ∏ i ∈ Finset.Icc ((p - 1) / 4 + 1) n, s i =
        ∏ _i ∈ Finset.Icc ((p - 1) / 4 + 1) n, (-1 : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; simp [s, show ¬ 4 * i < p by omega]
    rw [hu, Finset.prod_union hd, Finset.prod_eq_one (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; simp [s, show 4 * i < p by omega]),
      one_mul, h2, Finset.prod_const, Nat.card_Icc]; congr 1; omega
  have hS_pos : 0 < (∏ i ∈ Finset.Icc 1 n, s i) * P := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_pos hs_pos
  have hS_sq : (∏ i ∈ Finset.Icc 1 n, s i) ^ 2 = 1 := by
    rw [hS_eval, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hP_eq_S : P = ∏ i ∈ Finset.Icc 1 n, s i := by
    have hsq : ((∏ i ∈ Finset.Icc 1 n, s i) * P) ^ 2 = 1 := by rw [mul_pow, hS_sq, hP2, one_mul]
    have h1 := congrArg ((∏ i ∈ Finset.Icc 1 n, s i) * ·)
      ((sq_eq_one_iff.mp hsq).resolve_right (by linarith))
    rwa [← mul_assoc, ← sq, hS_sq, one_mul, mul_one] at h1
  have hleg2 : (legendreSym p 2 : ℝ) = (-1 : ℝ) ^ (n - (p - 1) / 4) := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]; dsimp only [n]
    rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
    · rw [Even.neg_one_pow (α := ℝ) ⟨(p - 1) / 8, by omega⟩]; simp [hodd_val, h]
    · rw [Odd.neg_one_pow (α := ℝ) ⟨(p - 3) / 8, by omega⟩]; simp [hodd_val, h]
    · rw [Odd.neg_one_pow (α := ℝ) ⟨(p - 5) / 8, by omega⟩]; simp [hodd_val, h]
    · rw [Even.neg_one_pow (α := ℝ) ⟨(p - 7) / 8 + 1, by omega⟩]; simp [hodd_val, h]
  rw [hP_eq_S, hS_eval, hleg2]

/-- **Half-interval even product (`[V1, Cor 2 (4.6)]`)**:
`∏ i ∈ Icc 1 ((p - 1) / 2), (1 + ζ ^ (2 * i)) = (2 / p) * ζ ^ (n * (n + 1) / 2)`. -/
theorem prod_Icc_one_add_vsemirnovZeta_even {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ i ∈ Finset.Icc 1 ((p - 1) / 2), (1 + vsemirnovZeta p ^ (2 * i)) =
      (legendreSym p 2 : ℂ) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) := by
  rw [prod_Icc_one_add_two_mul_cos_factor, prod_Icc_two_mul_cos_eq_legendreSym hp2, mul_comm]
  push_cast; rfl

/-- **Corollary 2 (4.6) of Vsemirnov (`[V1]`)** in terms of `vsemirnovX`:
`∏ i : Fin n, (1 + x_i^2)⁻¹ * x_i^2 = (2 / p) * ζ ^ (-(n * (n + 1) / 2))`. -/
theorem vsemirnov_cor_4_6 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∏ i : Fin ((p - 1) / 2), (1 + vsemirnovX p i ^ 2)⁻¹ * vsemirnovX p i ^ 2) =
      (legendreSym p 2 : ℂ) *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) := by
  have hterm (i : Fin ((p - 1) / 2)) :
      (1 + vsemirnovX p i ^ 2)⁻¹ * vsemirnovX p i ^ 2 =
        (1 + vsemirnovZeta p ^ (2 * (i.val + 1)))⁻¹ := by
    rw [vsemirnovX_sq hp2 i]
    have hz := pow_ne_zero (2 * (i.val + 1)) (vsemirnovZeta_ne_zero p)
    have hinv : vsemirnovZeta p ^ (-2 * ((i.val + 1 : ℕ) : ℤ)) =
        (vsemirnovZeta p ^ (2 * (i.val + 1)))⁻¹ := by
      rw [← zpow_natCast (vsemirnovZeta p) (2 * (i.val + 1)), ← zpow_neg]; congr 1
    rw [hinv, ← mul_inv]; congr 1; field_simp [hz]; ring
  simp_rw [hterm]
  rw [prod_fin_eq_prod_Icc (fun k ↦ (1 + vsemirnovZeta p ^ (2 * k))⁻¹),
    Finset.prod_inv_distrib, prod_Icc_one_add_vsemirnovZeta_even hp2, mul_inv]
  have hleg_inv : ((legendreSym p 2 : ℂ))⁻¹ = (legendreSym p 2 : ℂ) :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, legendreSym_two_sq hp2])
  rw [hleg_inv, ← zpow_natCast, ← zpow_neg]

private lemma prod_Icc_one_sub_two_mul_sin_factor (p n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k)) =
      (-Complex.I) ^ n * vsemirnovZeta p ^ (n * (n + 1) / 2) *
        ((∏ k ∈ Finset.Icc 1 n, (2 * Real.sin (2 * Real.pi * k / p)) : ℝ) : ℂ) := by
  have hc : ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k)) = ∏ k ∈ Finset.Icc 1 n,
      ((-Complex.I) * vsemirnovZeta p ^ k * ((2 * Real.sin (2 * Real.pi * k / p) : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [(vsemirnovZeta_two_mul_factors p k).2.2.1]; push_cast; rfl
  rw [hc, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, ← Complex.ofReal_prod, Finset.prod_pow_eq_pow_sum, sum_Icc_one_nat]

private lemma prod_Icc_two_mul_sin_eq_sqrt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (2 * Real.sin (2 * Real.pi * k / p)) =
      Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let n : ℕ := (p - 1) / 2
  set P : ℝ := ∏ k ∈ Finset.Icc 1 n, (2 * Real.sin (2 * Real.pi * k / p))
  have hprod1 := prod_Icc_one_sub_two_mul_sin_factor p n
  have hprod2 : ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k)) =
      Complex.I ^ n * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) * (P : ℂ) := by
    have hc : ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k)) = ∏ k ∈ Finset.Icc 1 n,
        (Complex.I * vsemirnovZeta p ^ (-(k : ℤ)) *
          ((2 * Real.sin (2 * Real.pi * k / p) : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [vsemirnovZeta_pow_sub_of_le (by omega),
          show -((2 * k : ℕ) : ℤ) = -2 * (k : ℤ) by push_cast; ring,
          (vsemirnovZeta_two_mul_factors p k).2.2.2]; push_cast; rfl
    rw [hc, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel, ← Complex.ofReal_prod]; congr 2
    simp_rw [zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_Icc_one_nat,
      ← zpow_natCast, ← zpow_neg]
  have hP2 : P ^ 2 = (p : ℝ) := by
    have hsplit := prod_Icc_split_even_neg_even hp_odd (fun r ↦ (1 - vsemirnovZeta p ^ r))
    rw [prod_Icc_one_sub_vsemirnovZeta] at hsplit
    change (p : ℂ) = (∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k))) *
      ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k)) at hsplit
    rw [hprod1, hprod2] at hsplit
    have hI : (-Complex.I) ^ n * Complex.I ^ n = 1 := by
      rw [← mul_pow, show (-Complex.I) * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
        one_pow]
    exact_mod_cast (show (P : ℂ) ^ 2 = (p : ℂ) by
      calc (P : ℂ) ^ 2 = ((-Complex.I) ^ n * Complex.I ^ n) *
            (vsemirnovZeta p ^ (n * (n + 1) / 2) *
              vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) * (P : ℂ) ^ 2 := by
            rw [hI, vsemirnovZeta_pow_mul_neg, one_mul, one_mul]
        _ = (p : ℂ) := by rw [hsplit]; ring)
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have h2k_lt : (2 * k : ℝ) < p := by exact_mod_cast (by omega : 2 * k < p)
    have hlo : 0 < 2 * Real.pi * k / p := by positivity
    have hhi : 2 * Real.pi * k / p < Real.pi :=
      (div_lt_iff₀ hp_pos).mpr (by nlinarith [Real.pi_pos])
    exact mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi hlo hhi).le
  exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg p) hP_nonneg).mpr hP2.symm).symm

private lemma vsemirnovDiag_zero_inv_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovDiag p 0)⁻¹ = (-Complex.I) ^ ((p - 1) / 2) *
      vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) * (Real.sqrt p : ℂ) := by
  let n : ℕ := (p - 1) / 2
  have herase : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Finset.mem_image, and_true, true_and]
    exact ⟨fun h0 ↦ ⟨⟨k.val - 1, by omega⟩,
        Fin.ext (by simp only [Fin.val_succ]; have := Fin.pos_iff_ne_zero.mpr h0; omega)⟩,
      by rintro ⟨i, rfl⟩; exact Fin.succ_ne_zero i⟩
  have hdiag : (vsemirnovDiag p 0)⁻¹ = ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k)) := by
    rw [vsemirnovDiag_apply, Finset.prod_inv_distrib, inv_inv, herase,
      Finset.prod_image fun a _ b _ h ↦ Fin.succ_injective _ h]
    simpa [Fin.val_succ] using
      prod_fin_eq_prod_Icc (n := n) (fun k ↦ 1 - vsemirnovZeta p ^ (2 * k))
  rw [hdiag, prod_Icc_one_sub_two_mul_sin_factor, prod_Icc_two_mul_sin_eq_sqrt hp2]

/-- Exact inverse of `vsemirnovDiag p 0` when `p ≡ 3 (mod 4)`:
`d_{00}⁻¹ = (-I)^n * ζ^{n*(n+1)/2} * √p`. -/
theorem vsemirnovDiag_zero_inv_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (vsemirnovDiag p 0)⁻¹ = (-Complex.I) ^ ((p - 1) / 2) *
      vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) * (Real.sqrt p : ℂ) :=
  vsemirnovDiag_zero_inv_eq (by omega)

/-! ### 2. Cancellation `(det V)^2 * (det D)^2 = (det V)^{-2}` -/

private lemma prod_erase_eq_neg_one_pow_mul_prod_Ioi_sq {m : ℕ} (a : Fin m → ℂ) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      (-1 : ℂ) ^ (m * (m - 1) / 2) *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a j - a i)) ^ 2 := by
  let S := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2)
  let Sne := Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 ≠ q.2)
  let Sswap := S.image Prod.swap
  have hdisj : Disjoint S Sswap := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hr; exact lt_asymm hr h1
  have hunion : Sne = S ∪ Sswap := by
    ext q; simp only [Sne, S, Sswap, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (ne_iff_lt_or_gt.mp h).imp id (fun hgt ↦ ⟨(q.2, q.1), hgt, rfl⟩),
      fun h ↦ h.elim ne_of_lt (by rintro ⟨r, hr, rfl⟩; exact ne_of_gt hr)⟩
  have hSne : (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      ∏ q ∈ Sne, (a q.1 - a q.2) := by
    have h : ∀ i : Fin m, Finset.univ.erase i = Finset.univ.filter (fun j ↦ i ≠ j) :=
      fun i ↦ by ext j; simp [ne_comm]
    simp_rw [h]; exact prod_filter_pred_eq_prod_filter (· ≠ ·) (fun i j ↦ a i - a j)
  have hswap : ∏ q ∈ Sswap, (a q.1 - a q.2) = ∏ q ∈ S, (a q.2 - a q.1) := by
    rw [Finset.prod_image fun x _ y _ h ↦ Prod.swap_injective h]; rfl
  have hneg : ∏ q ∈ S, (a q.1 - a q.2) = (-1 : ℂ) ^ S.card * ∏ q ∈ S, (a q.2 - a q.1) := by
    rw [Finset.prod_congr rfl (fun q _ ↦ show a q.1 - a q.2 = (-1 : ℂ) * (a q.2 - a q.1) by ring),
      Finset.prod_mul_distrib, Finset.prod_const]
  rw [hSne, hunion, Finset.prod_union hdisj, hswap, hneg]
  dsimp only [S]; rw [card_filter_lt_fin, ← prod_Ioi_eq_prod_filter (fun i j ↦ a j - a i)]; ring

/-- Product identity `(det V)^2 * det D = (-1)^{n*(n+1)/2}` for any odd prime `p`. -/
theorem vsemirnovV_sq_mul_det_vsemirnovD {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovV p).det ^ 2 * (vsemirnovD p).det =
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2) := by
  let n : ℕ := (p - 1) / 2
  have hV_ne : (vsemirnovV p).det ≠ 0 := vsemirnovV_det_ne_zero hp2
  have hD_det : (vsemirnovD p).det =
      (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.erase i,
        (vsemirnovZeta p ^ (2 * i.val) - vsemirnovZeta p ^ (2 * j.val)))⁻¹ := by
    rw [vsemirnovD_def, Matrix.det_diagonal]
    simp_rw [vsemirnovDiag_apply, Finset.prod_inv_distrib]; rfl
  have hprod := prod_erase_eq_neg_one_pow_mul_prod_Ioi_sq
    (fun i : Fin (n + 1) ↦ vsemirnovZeta p ^ (2 * i.val))
  rw [← vsemirnovV_det p, Nat.add_sub_cancel, mul_comm (n + 1) n] at hprod
  rw [hD_det, hprod, mul_inv]
  have hpow2 : ((-1 : ℂ) ^ (n * (n + 1) / 2))⁻¹ = (-1 : ℂ) ^ (n * (n + 1) / 2) :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
  rw [hpow2]; field_simp [pow_ne_zero 2 hV_ne]; dsimp only [n]

/-- Product identity `(det V)^2 * (det D)^2 = ((det V)^2)⁻¹` for any odd prime `p`. -/
theorem vsemirnovV_sq_mul_vsemirnovD_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 = ((vsemirnovV p).det ^ 2)⁻¹ := by
  have hsq := congrArg (· ^ 2) (vsemirnovV_sq_mul_det_vsemirnovD hp2)
  have h1 : ((-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h1] at hsq
  exact eq_inv_of_mul_eq_one_right (by linear_combination hsq)

/-! ### 3. Vsemirnov's `f₁`, `f₂` and Section 5 Product Factorization -/

/-- Vsemirnov's half-interval difference product `f₁ = ∏_{1 ≤ i < j ≤ n} (x_j⁻¹ - x_i⁻¹)`. -/
noncomputable def vsemirnovF1 (p : ℕ) [Fact p.Prime] : ℂ :=
  ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, ((vsemirnovX p j)⁻¹ - (vsemirnovX p i)⁻¹)

/-- Defining formula for `vsemirnovF1`. -/
theorem vsemirnovF1_def (p : ℕ) [Fact p.Prime] : vsemirnovF1 p =
    ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, ((vsemirnovX p j)⁻¹ - (vsemirnovX p i)⁻¹) := by
  rfl

/-- Vsemirnov's half-interval sum-product `f₂ = ∏_{1 ≤ i < j ≤ n} (1 + x_j⁻¹ x_i⁻¹)`. -/
noncomputable def vsemirnovF2 (p : ℕ) [Fact p.Prime] : ℂ :=
  ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (1 + (vsemirnovX p j)⁻¹ * (vsemirnovX p i)⁻¹)

/-- Defining formula for `vsemirnovF2`. -/
theorem vsemirnovF2_def (p : ℕ) [Fact p.Prime] : vsemirnovF2 p =
    ∏ i : Fin ((p - 1) / 2),
      ∏ j ∈ Finset.Ioi i, (1 + (vsemirnovX p j)⁻¹ * (vsemirnovX p i)⁻¹) := by
  rfl

/-- For an odd prime `p`, `vsemirnovF2 p ≠ 0`. -/
theorem vsemirnovF2_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    vsemirnovF2 p ≠ 0 := by
  rw [vsemirnovF2_def, Finset.prod_ne_zero_iff]; intro i _
  rw [Finset.prod_ne_zero_iff]; intro j _ h0
  have hxi := vsemirnovX_ne_zero hp2 i; have hxj := vsemirnovX_ne_zero hp2 j
  apply one_add_vsemirnovX_mul_ne_zero hp2 i j
  have hid : vsemirnovX p i * vsemirnovX p j *
      (1 + (vsemirnovX p j)⁻¹ * (vsemirnovX p i)⁻¹) = 1 + vsemirnovX p i * vsemirnovX p j := by
    field_simp [hxi, hxj]; ring
  rw [← hid, h0, mul_zero]

/-- **Section 5 factorization identity (`LiuSunWang.tex` Section 5)**:
`(∏_{i < j} (x_i - x_j)^2) * (∏_{i, j} (1 + x_i x_j)⁻¹) * (∏_i x_i^2) =
  f₁^2 * f₂⁻² * (2 / p) * ζ^{-n(n+1)/2}`. -/
theorem prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2),
          (1 + vsemirnovX p i * vsemirnovX p j)⁻¹) *
        (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) =
      vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
        ((legendreSym p 2 : ℂ) *
          vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ))) := by
  let n : ℕ := (p - 1) / 2
  let Slt := Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)
  set P : ℂ := ∏ q ∈ Slt, (vsemirnovX p q.1 * vsemirnovX p q.2)
  have hP2_ne : P ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun q _ ↦
    mul_ne_zero (vsemirnovX_ne_zero hp2 q.1) (vsemirnovX_ne_zero hp2 q.2))
  have hdiff : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2) =
      P ^ 2 * vsemirnovF1 p ^ 2 := by
    rw [prod_Ioi_eq_prod_filter, vsemirnovF1_def, prod_Ioi_eq_prod_filter, Finset.prod_pow,
      ← mul_pow]; congr 1; dsimp only [P]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ ↦ by
      have h1 := vsemirnovX_ne_zero hp2 q.1; have h2 := vsemirnovX_ne_zero hp2 q.2
      field_simp [h1, h2]
  have hsum : (∏ i : Fin n, ∏ j : Fin n, (1 + vsemirnovX p i * vsemirnovX p j)⁻¹) =
      (∏ i : Fin n, (1 + vsemirnovX p i ^ 2)⁻¹) * ((P ^ 2)⁻¹ * (vsemirnovF2 p ^ 2)⁻¹) := by
    have hlt : (∏ q ∈ Slt, (1 + vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹) =
        P⁻¹ * (vsemirnovF2 p)⁻¹ := by
      rw [vsemirnovF2_def, prod_Ioi_eq_prod_filter, ← Finset.prod_inv_distrib,
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun q _ ↦ by
        have h1 := vsemirnovX_ne_zero hp2 q.1; have h2 := vsemirnovX_ne_zero hp2 q.2
        rw [← mul_inv]; congr 1; field_simp [h1, h2]; ring
    have hdiag : (∏ i : Fin n, (1 + vsemirnovX p i * vsemirnovX p i)⁻¹) =
        ∏ i : Fin n, (1 + vsemirnovX p i ^ 2)⁻¹ :=
      Finset.prod_congr rfl fun i _ ↦ by rw [sq]
    have hgt : (∏ q ∈ Slt, (1 + vsemirnovX p q.2 * vsemirnovX p q.1)⁻¹) =
        ∏ q ∈ Slt, (1 + vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹ :=
      Finset.prod_congr rfl fun q _ ↦ by rw [mul_comm]
    rw [prod_square_split, hdiag, hgt, hlt, sq P, sq (vsemirnovF2 p), mul_inv, mul_inv]; ring
  rw [hdiff, hsum]
  calc P ^ 2 * vsemirnovF1 p ^ 2 *
        ((∏ i : Fin n, (1 + vsemirnovX p i ^ 2)⁻¹) * ((P ^ 2)⁻¹ * (vsemirnovF2 p ^ 2)⁻¹)) *
        (∏ i : Fin n, vsemirnovX p i ^ 2)
      = (P ^ 2 * (P ^ 2)⁻¹) * (vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) *
          (∏ i : Fin n, (1 + vsemirnovX p i ^ 2)⁻¹ * vsemirnovX p i ^ 2) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = _ := by rw [mul_inv_cancel₀ hP2_ne, one_mul, vsemirnov_cor_4_6 hp2]

/-! ### 4. Jacobsthal Counting and `∏_{1 ≤ a < b ≤ p - 1} (t_a + t_b)` -/

private noncomputable def vsemirnovT (p : ℕ) [Fact p.Prime] (r : ℕ) : ℂ :=
  (legendreSym p (r : ℤ) : ℂ) * vsemirnovZeta p ^ r

private lemma norm_vsemirnovZeta_pow {p : ℕ} (r : ℕ) : ‖vsemirnovZeta p ^ r‖ = 1 := by
  rw [vsemirnovZeta_pow, show 2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ) =
      ((2 * Real.pi * r / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma zmod_val_pos {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])

private lemma quadraticChar_eq_one_or_neg_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    quadraticChar (ZMod p) x = 1 ∨ quadraticChar (ZMod p) x = -1 := by
  rcases quadraticChar_isQuadratic (ZMod p) x with h | h | h
  · exact absurd (quadraticChar_eq_zero_iff.mp h) hx
  · exact Or.inl h
  · exact Or.inr h

private lemma jacobsthal_sum_add_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ∑ b : ZMod p, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hshift : ∑ b : ZMod p, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b =
      ∑ u : ZMod p, quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u - d) :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ fun b ↦ by simp
  have hmul_sub (u : ZMod p) : quadraticChar (ZMod p) u * quadraticChar (ZMod p) (u - d) =
      quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (u * (d - u)) := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  rw [hshift]; simp_rw [hmul_sub, ← Finset.mul_sum]
  rw [TauCeti.sum_quadraticChar_mul_sub hF d, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  rcases quadraticChar_eq_one_or_neg_one (p := p) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
    rw [h] <;> norm_num

private lemma jacobsthal_diff_counts {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ZMod p} (hd : d ≠ 0) :
    ((Finset.univ.erase (0 : ZMod p)).erase (-d) |>.filter
        (fun b ↦ quadraticChar (ZMod p) (b + d) = quadraticChar (ZMod p) b)).card =
        (p - 1) / 2 - 1 ∧
      ((Finset.univ.erase (0 : ZMod p)).erase (-d) |>.filter
        (fun b ↦ quadraticChar (ZMod p) (b + d) ≠ quadraticChar (ZMod p) b)).card =
        (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let Sd : Finset (ZMod p) := (Finset.univ.erase 0).erase (-d)
  let Asame := Sd.filter (fun b ↦ quadraticChar (ZMod p) (b + d) = quadraticChar (ZMod p) b)
  let Bopp := Sd.filter (fun b ↦ quadraticChar (ZMod p) (b + d) ≠ quadraticChar (ZMod p) b)
  have hSd_card : Sd.card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hd, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hdisj : Disjoint Asame Bopp := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : Sd = Asame ∪ Bopp := by
    ext b; simp only [Asame, Bopp, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : Asame.card + Bopp.card = p - 2 := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hSd_card] at h; exact h.symm
  have hvals (b : ZMod p) (hb : b ∈ Sd) :
      (quadraticChar (ZMod p) (b + d) = 1 ∨ quadraticChar (ZMod p) (b + d) = -1) ∧
      (quadraticChar (ZMod p) b = 1 ∨ quadraticChar (ZMod p) b = -1) := by
    rw [Finset.mem_erase, Finset.mem_erase] at hb
    exact ⟨quadraticChar_eq_one_or_neg_one fun h0 ↦ hb.1 (eq_neg_of_add_eq_zero_left h0),
      quadraticChar_eq_one_or_neg_one hb.2.1⟩
  have hAsame_sum : ∑ b ∈ Asame, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b =
      (Asame.card : ℤ) := by
    have h1 : ∀ b ∈ Asame, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b = 1 :=
      fun b hb ↦ by
        have hb' := Finset.mem_filter.mp hb
        rcases (hvals b hb'.1).2 with h | h <;> rw [hb'.2, h] <;> norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hBopp_sum : ∑ b ∈ Bopp, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b =
      -(Bopp.card : ℤ) := by
    have h1 : ∀ b ∈ Bopp, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b = -1 :=
      fun b hb ↦ by
        have hb' := Finset.mem_filter.mp hb
        rcases (hvals b hb'.1).1 with h1 | h1 <;> rcases (hvals b hb'.1).2 with h2 | h2 <;>
          first | exact absurd (h1.trans h2.symm) hb'.2 | (rw [h1, h2]; norm_num)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hsum_all : ∑ b : ZMod p, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b =
      ∑ b ∈ Sd, quadraticChar (ZMod p) (b + d) * quadraticChar (ZMod p) b := by
    rw [← Finset.sum_subset (Finset.subset_univ Sd)]; intro b _ hb
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hbd0 : b + d = 0 := by_contra fun hne ↦
        hb (Finset.mem_erase.mpr ⟨fun heq ↦ hne (add_eq_zero_iff_eq_neg.mpr heq),
          Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ _⟩⟩)
      simp [hbd0]
  have hdiff : (Asame.card : ℤ) - (Bopp.card : ℤ) = -1 := by
    have hs := jacobsthal_sum_add_eq_neg_one hp2 hd
    rw [hsum_all, hunion, Finset.sum_union hdisj, hAsame_sum, hBopp_sum] at hs; linarith
  change Asame.card = (p - 1) / 2 - 1 ∧ Bopp.card = (p - 1) / 2
  exact ⟨by omega, by omega⟩

private lemma zmod_natCast_ne_zero {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    (k : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk1 (by omega)

private lemma norm_legendreSym_eq_one {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) : ‖(legendreSym p (k : ℤ) : ℂ)‖ = 1 := by
  have h1 : ‖(legendreSym p (k : ℤ) : ℂ)‖ ^ 2 = 1 := by
    rw [← Complex.norm_pow, legendreSym_sq_one_of_pos_le hk1 hk2, norm_one]
  exact (sq_eq_one_iff.mp h1).resolve_right
    (by linarith [norm_nonneg (legendreSym p (k : ℤ) : ℂ)])

private lemma norm_vsemirnovT_add {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) (hb1 : 1 ≤ b) (hb2 : b ≤ p - 1) :
    let d := ((a : ZMod p) - (b : ZMod p)).val
    ‖vsemirnovT p a + vsemirnovT p b‖ =
      if quadraticChar (ZMod p) (a : ZMod p) = quadraticChar (ZMod p) (b : ZMod p) then
        ‖1 + vsemirnovZeta p ^ d‖
      else ‖1 - vsemirnovZeta p ^ d‖ := by
  intro d; have hp : p.Prime := Fact.out
  have hcb := legendreSym_sq_one_of_pos_le (p := p) hb1 hb2
  have hz_b : vsemirnovZeta p ^ b ≠ 0 := pow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have hmod : ((a : ℤ) - b) ≡ (d : ℤ) [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast [d]; rw [ZMod.natCast_zmod_val]
  have hzeta : vsemirnovZeta p ^ a * (vsemirnovZeta p ^ b)⁻¹ = vsemirnovZeta p ^ d := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      ← sub_eq_add_neg, vsemirnovZeta_zpow_eq_of_modEq hmod, zpow_natCast]
  have hfac : vsemirnovT p a + vsemirnovT p b =
      (legendreSym p (b : ℤ) : ℂ) * vsemirnovZeta p ^ b *
        (1 + (legendreSym p (a : ℤ) : ℂ) * (legendreSym p (b : ℤ) : ℂ) *
          vsemirnovZeta p ^ d) := by
    simp only [vsemirnovT]; rw [← hzeta]
    have hmul : vsemirnovZeta p ^ a * (vsemirnovZeta p ^ b)⁻¹ * vsemirnovZeta p ^ b =
        vsemirnovZeta p ^ a := by rw [mul_assoc, inv_mul_cancel₀ hz_b, mul_one]
    calc (legendreSym p (a : ℤ) : ℂ) * vsemirnovZeta p ^ a +
          (legendreSym p (b : ℤ) : ℂ) * vsemirnovZeta p ^ b
        = (legendreSym p (a : ℤ) : ℂ) * (legendreSym p (b : ℤ) : ℂ) ^ 2 *
            (vsemirnovZeta p ^ a * (vsemirnovZeta p ^ b)⁻¹ * vsemirnovZeta p ^ b) +
            (legendreSym p (b : ℤ) : ℂ) * vsemirnovZeta p ^ b := by rw [hcb, mul_one, hmul]
      _ = _ := by ring
  have hnorm_b : ‖(legendreSym p (b : ℤ) : ℂ) * vsemirnovZeta p ^ b‖ = 1 := by
    rw [norm_mul, norm_legendreSym_eq_one hb1 hb2, norm_vsemirnovZeta_pow, mul_one]
  rw [hfac, norm_mul, hnorm_b, one_mul]
  have hleg (k : ℕ) : legendreSym p (k : ℤ) = quadraticChar (ZMod p) (k : ZMod p) := by
    rw [legendreSym]; simp
  have hm_eq : (legendreSym p (a : ℤ) : ℂ) * (legendreSym p (b : ℤ) : ℂ) =
      if quadraticChar (ZMod p) (a : ZMod p) = quadraticChar (ZMod p) (b : ZMod p) then
        1 else -1 := by
    rw [hleg, hleg]
    rcases quadraticChar_eq_one_or_neg_one (zmod_natCast_ne_zero ha1 ha2) with h1 | h1 <;>
      rcases quadraticChar_eq_one_or_neg_one (zmod_natCast_ne_zero hb1 hb2) with h2 | h2 <;>
      simp [h1, h2]
  rw [hm_eq]; split_ifs <;> [rw [one_mul]; rw [neg_one_mul, ← sub_eq_add_neg]]

private lemma norm_prod_vsemirnovT_lt_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖∏ q ∈ (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter (fun q ↦ q.1 < q.2),
        (vsemirnovT p q.1 + vsemirnovT p q.2)‖ ^ 2 = (p : ℝ) ^ ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  let n : ℕ := (p - 1) / 2; let T : Finset ℕ := Finset.Icc 1 (p - 1)
  let Slt := (T ×ˢ T).filter (fun q ↦ q.1 < q.2); let Sgt := Slt.image Prod.swap
  let Sne := (T ×ˢ T).filter (fun q ↦ q.1 ≠ q.2)
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
    simp only [Slt, Finset.mem_filter] at h1 hr; exact Nat.lt_asymm h1.2 hr.2
  have hunion : Sne = Slt ∪ Sgt := by
    ext q; simp only [Sne, Slt, Sgt, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product]
    exact ⟨fun ⟨hq, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hq, h⟩)
        (fun h ↦ Or.inr ⟨(q.2, q.1), ⟨⟨hq.2, hq.1⟩, h⟩, rfl⟩),
      fun h ↦ h.elim (fun ⟨hq, hlt⟩ ↦ ⟨hq, ne_of_lt hlt⟩)
        (by rintro ⟨r, hr, rfl⟩; exact ⟨⟨hr.1.2, hr.1.1⟩, ne_of_gt hr.2⟩)⟩
  have hswap : ∏ q ∈ Sgt, (vsemirnovT p q.1 + vsemirnovT p q.2) =
      ∏ q ∈ Slt, (vsemirnovT p q.1 + vsemirnovT p q.2) := by
    rw [Finset.prod_image fun a _ b _ h ↦ Prod.swap_injective h]
    exact Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
  have hnorm_sq : ‖∏ q ∈ Slt, (vsemirnovT p q.1 + vsemirnovT p q.2)‖ ^ 2 =
      ∏ q ∈ Sne, ‖vsemirnovT p q.1 + vsemirnovT p q.2‖ := by
    rw [← norm_pow, sq]; conv_lhs => arg 1; arg 2; rw [← hswap]
    rw [← Finset.prod_union hdisj, ← hunion, norm_prod]
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hmaps : ∀ q ∈ Sne, ((q.1 : ZMod p) - (q.2 : ZMod p)) ∈ U := fun q hq ↦ by
    simp only [Sne, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ hq.2 ?_, Finset.mem_univ _⟩
    have hv := congrArg ZMod.val (sub_eq_zero.mp h0)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hfib (d : ZMod p) (hd : d ∈ U) :
      (∏ q ∈ Sne.filter (fun q ↦ (q.1 : ZMod p) - (q.2 : ZMod p) = d),
        ‖vsemirnovT p q.1 + vsemirnovT p q.2‖) =
      ‖1 + vsemirnovZeta p ^ d.val‖ ^ (n - 1) * ‖1 - vsemirnovZeta p ^ d.val‖ ^ n := by
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    let Sd := U.erase (-d)
    let Asame := Sd.filter (fun b ↦ quadraticChar (ZMod p) (b + d) = quadraticChar (ZMod p) b)
    let Bopp := Sd.filter (fun b ↦ quadraticChar (ZMod p) (b + d) ≠ quadraticChar (ZMod p) b)
    have hcounts := jacobsthal_diff_counts hp2 hd0
    have hfib_img : Sne.filter (fun q ↦ (q.1 : ZMod p) - (q.2 : ZMod p) = d) =
        Sd.image (fun b : ZMod p ↦ ((b + d).val, b.val)) := by
      ext q; simp only [Finset.mem_filter, Sne, T, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Sd, U, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, _⟩, hsub⟩
        refine ⟨(q.2 : ZMod p), ⟨fun heq ↦ zmod_natCast_ne_zero h1 h2 ?_,
            zmod_natCast_ne_zero h3 h4⟩, Prod.ext ?_ (ZMod.val_natCast_of_lt (by omega))⟩
        · rw [← sub_add_cancel (q.1 : ZMod p) (q.2 : ZMod p), hsub, heq, add_neg_cancel]
        · rw [← hsub, show (q.2 : ZMod p) + ((q.1 : ZMod p) - (q.2 : ZMod p)) = (q.1 : ZMod p) by
              ring, ZMod.val_natCast_of_lt (by omega)]
      · rintro ⟨b, ⟨hnd, hb0⟩, rfl⟩
        have hbd0 : b + d ≠ 0 := fun h0 ↦ hnd (eq_neg_of_add_eq_zero_left h0)
        refine ⟨⟨⟨⟨zmod_val_pos hbd0, Nat.le_pred_of_lt (b + d).val_lt⟩,
            ⟨zmod_val_pos hb0, Nat.le_pred_of_lt b.val_lt⟩⟩, fun heq ↦ hd0 ?_⟩, by simp⟩
        have hv : ((b + d).val : ZMod p) = (b.val : ZMod p) := congrArg Nat.cast heq
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hv; exact add_eq_left.mp hv
    rw [hfib_img, Finset.prod_image fun a _ b _ hab ↦ by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, (Prod.mk.inj hab).2]]
    have hc : ∏ b ∈ Sd, ‖vsemirnovT p (b + d).val + vsemirnovT p b.val‖ =
        ∏ b ∈ Sd, if quadraticChar (ZMod p) (b + d) = quadraticChar (ZMod p) b then
          ‖1 + vsemirnovZeta p ^ d.val‖ else ‖1 - vsemirnovZeta p ^ d.val‖ :=
      Finset.prod_congr rfl fun b hb ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        have hbd0 : b + d ≠ 0 := fun h0 ↦ hb.1 (eq_neg_of_add_eq_zero_left h0)
        simpa [ZMod.natCast_zmod_val] using norm_vsemirnovT_add (p := p) (zmod_val_pos hbd0)
          (Nat.le_pred_of_lt (b + d).val_lt) (zmod_val_pos hb.2.1) (Nat.le_pred_of_lt b.val_lt)
    have hdisj_ab : Disjoint Asame Bopp := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion_ab : Sd = Asame ∪ Bopp := by
      ext b; simp only [Asame, Bopp, Finset.mem_union, Finset.mem_filter]; tauto
    rw [hc, hunion_ab, Finset.prod_union hdisj_ab,
      Finset.prod_congr rfl (fun b hb ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_filter.mp hb).2 h),
      Finset.prod_congr rfl (fun b hb ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.mem_filter.mp hb).2),
      Finset.prod_const, Finset.prod_const, hcounts.1, hcounts.2]
  have hU_img : U = T.image (fun r : ℕ ↦ (r : ZMod p)) := by
    ext d; simp only [U, T, Finset.mem_erase, Finset.mem_univ, ne_eq, Finset.mem_image,
      Finset.mem_Icc, and_true]
    exact ⟨fun hd0 ↦ ⟨d.val, ⟨zmod_val_pos hd0, Nat.le_pred_of_lt d.val_lt⟩,
        ZMod.natCast_zmod_val d⟩,
      fun ⟨r, hr, h⟩ ↦ h ▸ zmod_natCast_ne_zero hr.1 hr.2⟩
  have hU_bij (f : ℕ → ℝ) : ∏ d ∈ U, f d.val = ∏ r ∈ T, f r := by
    rw [hU_img, Finset.prod_image fun a ha b hb hab ↦ by
      dsimp only [T] at ha hb; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv]
    exact Finset.prod_congr rfl fun r hr ↦ by
      dsimp only [T] at hr; rw [Finset.mem_Icc] at hr; rw [ZMod.val_natCast_of_lt (by omega)]
  rw [hnorm_sq, ← Finset.prod_fiberwise_of_maps_to hmaps, Finset.prod_congr rfl hfib,
    Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
    hU_bij (fun r ↦ ‖1 + vsemirnovZeta p ^ r‖), hU_bij (fun r ↦ ‖1 - vsemirnovZeta p ^ r‖),
    ← norm_prod, ← norm_prod, prod_Icc_one_add_vsemirnovZeta hp2, prod_Icc_one_sub_vsemirnovZeta,
    norm_one, one_pow, one_mul]
  dsimp only [n]; simp

private lemma starRingEnd_vsemirnovT {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : r ≤ p) :
    vsemirnovT p (p - r) = (legendreSym p (-1) : ℂ) * starRingEnd ℂ (vsemirnovT p r) := by
  have hζ_conj : starRingEnd ℂ (vsemirnovZeta p ^ r) = vsemirnovZeta p ^ (p - r) := by
    rw [vsemirnovZeta_pow, ← Complex.exp_conj]
    have hc : starRingEnd ℂ (2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ)) =
        2 * Real.pi * Complex.I * ((-(r : ℤ) : ℤ) : ℂ) / (p : ℂ) := by
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hc, ← vsemirnovZeta_zpow, vsemirnovZeta_pow_sub_of_le hr]
  have hcast : starRingEnd ℂ (legendreSym p (r : ℤ) : ℂ) = (legendreSym p (r : ℤ) : ℂ) := by
    rw [show ((legendreSym p (r : ℤ) : ℤ) : ℂ) = (((legendreSym p (r : ℤ) : ℝ)) : ℂ) by
      push_cast; rfl, Complex.conj_ofReal]
  simp only [vsemirnovT, map_mul]
  rw [hcast, hζ_conj, legendreSym_nat_sub hr]; push_cast; ring

private lemma prod_Icc_lt_vsemirnovT_split_diag {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∏ q ∈ (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter (fun q ↦ q.1 < q.2),
        (vsemirnovT p q.1 + vsemirnovT p q.2)) =
      (R : ℂ) * ∏ a ∈ Finset.Icc 1 ((p - 1) / 2), (vsemirnovT p a + vsemirnovT p (p - a)) := by
  have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  let n : ℕ := (p - 1) / 2; let T := Finset.Icc 1 (p - 1)
  let Slt := (T ×ˢ T).filter (fun q ↦ q.1 < q.2)
  let Soff := (T ×ˢ T).filter (fun q ↦ q.1 < q.2 ∧ q.1 + q.2 ≠ p)
  let Sdiag := (Finset.Icc 1 n).image (fun a ↦ (a, p - a))
  let Slt1 := (T ×ˢ T).filter (fun q ↦ q.1 < q.2 ∧ q.1 + q.2 < p)
  let Slt2 := Slt1.image (fun q ↦ (p - q.2, p - q.1))
  have hd_off : Disjoint Soff Sdiag := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_Icc] at ha; simp only [Soff, Finset.mem_filter] at h1; omega
  have hu_off : Slt = Soff ∪ Sdiag := by
    ext q; simp only [Slt, Soff, Sdiag, T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun ⟨hq, hlt⟩ ↦ if heq : q.1 + q.2 = p then
        Or.inr ⟨q.1, ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
      else Or.inl ⟨hq, hlt, heq⟩, by rintro (⟨hq, hlt, _⟩ | ⟨a, ha, rfl⟩) <;> omega⟩
  have hd_12 : Disjoint Slt1 Slt2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
    simp only [Slt1, Finset.mem_filter] at h1 hr; omega
  have hu_12 : Soff = Slt1 ∪ Slt2 := by
    ext q; simp only [Soff, Slt1, Slt2, T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun ⟨hq, hlt, hne⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inl ⟨hq, hlt, h⟩)
        (fun h ↦ Or.inr ⟨(p - q.2, p - q.1), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩),
      by rintro (⟨hq, hlt, h⟩ | ⟨r, hr, rfl⟩) <;> omega⟩
  have hswap : ∏ q ∈ Slt2, (vsemirnovT p q.1 + vsemirnovT p q.2) =
      ∏ q ∈ Slt1, (vsemirnovT p (p - q.2) + vsemirnovT p (p - q.1)) :=
    Finset.prod_image fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Slt1, T, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ha hb
      rw [Prod.mk.injEq] at hab; exact Prod.ext (by omega) (by omega)
  have heven_card : Even Slt1.card := by
    let P1 := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun q ↦ q.1 < q.2)
    let P3 := P1.image (fun q ↦ (q.1, p - q.2))
    have hdp : Disjoint P1 P3 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
      simp only [P1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 hr; omega
    have hup : Slt1 = P1 ∪ P3 := by
      ext q; simp only [Slt1, P1, P3, T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      refine ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hlt, hsum⟩ ↦ if hq2 : q.2 ≤ n then
          Or.inl ⟨⟨⟨h1, by omega⟩, ⟨h3, hq2⟩⟩, hlt⟩
        else Or.inr ⟨(q.1, p - q.2), ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩,
          Prod.ext rfl (by omega)⟩, by rintro (⟨hq, hlt⟩ | ⟨r, hr, rfl⟩) <;> omega⟩
    have hcard_eq : P3.card = P1.card := Finset.card_image_of_injOn fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, P1, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ha hb
      rw [Prod.mk.injEq] at hab; exact Prod.ext hab.1 (by omega)
    have hc := congrArg Finset.card hup
    rw [Finset.card_union_of_disjoint hdp, hcard_eq] at hc; exact ⟨P1.card, hc⟩
  have hneg1 : (legendreSym p (-1) : ℂ) ^ Slt1.card = 1 := by
    obtain ⟨m, hm⟩ := heven_card; rw [hm, ← two_mul, pow_mul, legendreSym_neg_one_sq, one_pow]
  have hcongr : ∏ q ∈ Slt1, ((vsemirnovT p q.1 + vsemirnovT p q.2) *
        (vsemirnovT p (p - q.2) + vsemirnovT p (p - q.1))) =
      ∏ q ∈ Slt1, ((legendreSym p (-1) : ℂ) *
        ((‖vsemirnovT p q.1 + vsemirnovT p q.2‖ ^ 2 : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun q hq ↦ by
      simp only [Slt1, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      rw [starRingEnd_vsemirnovT (by omega), starRingEnd_vsemirnovT (by omega), ← mul_add,
        ← map_add, add_comm (vsemirnovT p q.2) (vsemirnovT p q.1), mul_left_comm,
        Complex.mul_conj', Complex.ofReal_pow]
  have hR_eq : ∏ q ∈ Soff, (vsemirnovT p q.1 + vsemirnovT p q.2) =
      ((∏ q ∈ Slt1, ‖vsemirnovT p q.1 + vsemirnovT p q.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hu_12, Finset.prod_union hd_12, hswap, ← Finset.prod_mul_distrib, hcongr,
      Finset.prod_mul_distrib, Finset.prod_const, hneg1, one_mul, Complex.ofReal_prod]
  refine ⟨∏ q ∈ Slt1, ‖vsemirnovT p q.1 + vsemirnovT p q.2‖ ^ 2,
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  change ∏ q ∈ Slt, (vsemirnovT p q.1 + vsemirnovT p q.2) = _
  rw [hu_off, Finset.prod_union hd_off, hR_eq,
    Finset.prod_image fun a _ b _ hab ↦ (Prod.mk.inj hab).1]

private lemma prod_Icc_vsemirnovT_add_mirror_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    ∏ a ∈ Finset.Icc 1 ((p - 1) / 2), (vsemirnovT p a + vsemirnovT p (p - a)) = 1 := by
  have hp2 : p ≠ 2 := by omega
  let n : ℕ := (p - 1) / 2
  have hneg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
  have hcongr : ∀ a ∈ Finset.Icc 1 n, vsemirnovT p a + vsemirnovT p (p - a) =
      (legendreSym p (a : ℤ) : ℂ) * (2 * (Real.cos (2 * Real.pi * a / p) : ℂ)) := by
    intro a ha; rw [Finset.mem_Icc] at ha
    rw [vsemirnovT, vsemirnovT, vsemirnovZeta_pow_sub_of_le (by omega),
      legendreSym_nat_sub (by omega), hneg1, one_mul, ← mul_add, vsemirnovZeta_pow_add_zpow_neg]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib]
  have h1 : ∏ a ∈ Finset.Icc 1 n, (legendreSym p (a : ℤ) : ℂ) = (-1 : ℂ) ^ ((p - 1) / 4) := by
    exact_mod_cast prod_legendreSym_Icc_mod_four_eq_one hp
  have h2 : ∏ a ∈ Finset.Icc 1 n, (2 * (Real.cos (2 * Real.pi * a / p) : ℂ)) =
      (legendreSym p 2 : ℂ) := by exact_mod_cast prod_Icc_two_mul_cos_eq_legendreSym hp2
  rw [h1, h2, legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hodd_m : p % 2 = 1 := by omega
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with h8 | h8
  · rw [Even.neg_one_pow (α := ℂ) ⟨(p - 1) / 8, by omega⟩]; simp [hodd_m, h8]
  · rw [Odd.neg_one_pow (α := ℂ) ⟨(p - 5) / 8, by omega⟩]; simp [hodd_m, h8]

private lemma prod_Icc_lt_vsemirnovT_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ q ∈ (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter (fun q ↦ q.1 < q.2),
      (vsemirnovT p q.1 + vsemirnovT p q.2) = (p : ℂ) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨R, hR_nonneg, hprod_split⟩ := prod_Icc_lt_vsemirnovT_split_diag hp2
  rw [prod_Icc_vsemirnovT_add_mirror_mod_four_eq_one hp, mul_one] at hprod_split
  have hnorm := norm_prod_vsemirnovT_lt_sq hp2
  rw [hprod_split, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hnorm
  have hR_eq : R = (p : ℝ) ^ ((p - 1) / 4) := by
    have hsq_eq : R ^ 2 = ((p : ℝ) ^ ((p - 1) / 4)) ^ 2 := by
      rw [hnorm, ← pow_mul, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega]
    have hp_nonneg : 0 ≤ (p : ℝ) ^ ((p - 1) / 4) := pow_nonneg (Nat.cast_nonneg p) _
    nlinarith [mul_self_nonneg (R - (p : ℝ) ^ ((p - 1) / 4))]
  rw [hprod_split, hR_eq, Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma prod_Icc_lt_vsemirnovT_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (∏ q ∈ (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter (fun q ↦ q.1 < q.2),
        (vsemirnovT p q.1 + vsemirnovT p q.2)) =
      (Real.sqrt p : ℂ) ^ ((p - 1) / 2 - 1) *
        ∏ a ∈ Finset.Icc 1 ((p - 1) / 2), (vsemirnovT p a + vsemirnovT p (p - a)) ∧
    ∏ a ∈ Finset.Icc 1 ((p - 1) / 2), (vsemirnovT p a + vsemirnovT p (p - a)) ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  let n : ℕ := (p - 1) / 2; have hn_pos : 1 ≤ n := by omega
  obtain ⟨R, hR_nonneg, hprod_split⟩ := prod_Icc_lt_vsemirnovT_split_diag hp2
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  have hdiag_val : ∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a)) =
      Complex.I ^ n * (∏ a ∈ Finset.Icc 1 n, (legendreSym p (a : ℤ) : ℂ)) *
        (Real.sqrt p : ℂ) := by
    have hcongr : ∀ a ∈ Finset.Icc 1 n, vsemirnovT p a + vsemirnovT p (p - a) =
        Complex.I * (legendreSym p (a : ℤ) : ℂ) *
          (2 * (Real.sin (2 * Real.pi * a / p) : ℂ)) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      rw [vsemirnovT, vsemirnovT, vsemirnovZeta_pow_sub_of_le (by omega),
        legendreSym_nat_sub (by omega), hneg1, Int.cast_mul, Int.cast_neg, Int.cast_one]
      rw [show (legendreSym p (a : ℤ) : ℂ) * vsemirnovZeta p ^ a +
            (-1 : ℂ) * (legendreSym p (a : ℤ) : ℂ) * vsemirnovZeta p ^ (-(a : ℤ)) =
          (legendreSym p (a : ℤ) : ℂ) *
            (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (-(a : ℤ))) by ring,
        vsemirnovZeta_pow_sub_zpow_neg]; ring
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      show (∏ a ∈ Finset.Icc 1 n, (2 * (Real.sin (2 * Real.pi * a / p) : ℂ))) =
        (Real.sqrt p : ℂ) by exact_mod_cast prod_Icc_two_mul_sin_eq_sqrt hp2]
  have hnorm_unit : ‖Complex.I ^ n * ∏ a ∈ Finset.Icc 1 n, (legendreSym p (a : ℤ) : ℂ)‖ = 1 := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_prod]
    refine Finset.prod_eq_one fun a ha ↦ ?_; rw [Finset.mem_Icc] at ha
    exact norm_legendreSym_eq_one ha.1 (by omega)
  have hnorm_diag :
      ‖∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a))‖ = Real.sqrt p := by
    rw [hdiag_val, norm_mul, hnorm_unit, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg p)]
  have hdiag_ne : ∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm_diag
    exact (Real.sqrt_pos.mpr hp_pos).ne' hnorm_diag.symm
  have hnorm := norm_prod_vsemirnovT_lt_sq hp2
  rw [hprod_split, norm_mul, hnorm_diag, Complex.norm_real, Real.norm_of_nonneg hR_nonneg,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at hnorm
  have hR_eq : R = (Real.sqrt p) ^ (n - 1) := by
    rw [show (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn_pos]]
      at hnorm
    have hsq : R ^ 2 = ((Real.sqrt p) ^ (n - 1)) ^ 2 := by
      rw [mul_right_cancel₀ hp_pos.ne' hnorm, ← pow_mul, mul_comm (n - 1) 2, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg p)]
    nlinarith [mul_self_nonneg (R - (Real.sqrt p) ^ (n - 1)),
      pow_nonneg (Real.sqrt_nonneg p) (n - 1)]
  rw [hR_eq, Complex.ofReal_pow] at hprod_split; exact ⟨hprod_split, hdiag_ne⟩

/-! ### 5. Main Normalization Identities (`vsemirnov_eq_4_10` and `p ≡ 3 (mod 4)`) -/

private noncomputable def vsemirnovSPlus (p : ℕ) [Fact p.Prime] : ℂ :=
  ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, ((vsemirnovX p j)⁻¹ + (vsemirnovX p i)⁻¹) ^ 2

private lemma vsemirnovV_det_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovV p).det ^ 2 =
      ((vsemirnovDiag p 0) ^ 2)⁻¹ * vsemirnovF1 p ^ 2 * vsemirnovSPlus p := by
  let n : ℕ := (p - 1) / 2
  have h0_set : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.erase 0 := by ext j; simp
  have h0_sq : (∏ j ∈ Finset.Ioi (0 : Fin (n + 1)),
      (vsemirnovZeta p ^ (2 * j.val) - vsemirnovZeta p ^ (2 * (0 : Fin (n + 1)).val))) ^ 2 =
      ((vsemirnovDiag p 0) ^ 2)⁻¹ := by
    have hc : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
          (vsemirnovZeta p ^ (2 * j.val) - vsemirnovZeta p ^ (2 * (0 : Fin (n + 1)).val)) =
        (-1 : ℂ) ^ n * (vsemirnovDiag p 0)⁻¹ := by
      calc _ = ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), ((-1 : ℂ) *
              (vsemirnovZeta p ^ (2 * (0 : Fin (n + 1)).val) - vsemirnovZeta p ^ (2 * j.val))) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            Nat.add_sub_cancel, vsemirnovDiag_apply, Finset.prod_inv_distrib, inv_inv]
    rw [h0_set, hc, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul,
      inv_pow]
  have hx_inv_sq (k : Fin n) :
      ((vsemirnovX p k)⁻¹) ^ 2 = vsemirnovZeta p ^ (2 * (k.val + 1)) := by
    have hleg : (legendreSym p ((k.val : ℤ) + 1) : ℂ) ^ 2 = 1 := by
      simpa using legendreSym_sq_one_of_pos_le (p := p) (k := k.val + 1) (by omega)
        (by have := k.isLt; omega)
    rw [vsemirnovX_inv hp2 k, mul_pow, hleg, one_mul, ← pow_mul, mul_comm]
  have htail : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ,
        (vsemirnovZeta p ^ (2 * j.val) - vsemirnovZeta p ^ (2 * i.succ.val))) ^ 2 =
      vsemirnovF1 p ^ 2 * vsemirnovSPlus p := by
    have hbij : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i.succ,
          (vsemirnovZeta p ^ (2 * j.val) - vsemirnovZeta p ^ (2 * i.succ.val)) =
        ∏ i : Fin n, ∏ k ∈ Finset.Ioi i,
          (((vsemirnovX p k)⁻¹ - (vsemirnovX p i)⁻¹) *
            ((vsemirnovX p k)⁻¹ + (vsemirnovX p i)⁻¹)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [prod_Ioi_succ_image (fun j ↦ vsemirnovZeta p ^ (2 * j.val) -
        vsemirnovZeta p ^ (2 * i.succ.val)) i]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [Fin.val_succ, Fin.val_succ, ← hx_inv_sq, ← hx_inv_sq]; ring
    rw [hbij]; simp_rw [Finset.prod_mul_distrib]; rw [mul_pow]; congr 1
    simp_rw [← Finset.prod_pow]; rfl
  rw [vsemirnovV_det p, Fin.prod_univ_succ, mul_pow, h0_sq, htail, mul_assoc]

private lemma vsemirnovF1_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : vsemirnovF1 p ≠ 0 := by
  have h := pow_ne_zero 2 (vsemirnovV_det_ne_zero hp2)
  rw [vsemirnovV_det_sq_eq hp2] at h
  exact fun h0 ↦ h (by rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul])

private lemma vsemirnovSPlus_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    vsemirnovSPlus p ≠ 0 := by
  have h := pow_ne_zero 2 (vsemirnovV_det_ne_zero hp2)
  rw [vsemirnovV_det_sq_eq hp2] at h; exact fun h0 ↦ h (by rw [h0, mul_zero])

private lemma vsemirnovV_sq_mul_vsemirnovD_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 =
      (vsemirnovDiag p 0) ^ 2 * (vsemirnovF1 p ^ 2)⁻¹ * (vsemirnovSPlus p)⁻¹ := by
  rw [vsemirnovV_sq_mul_vsemirnovD_sq hp2, vsemirnovV_det_sq_eq hp2, mul_inv, mul_inv, inv_inv]

private lemma prod_Ioi_vsemirnovX_sq_mul {p : ℕ} [Fact p.Prime]
    (f g : Fin ((p - 1) / 2) → Fin ((p - 1) / 2) → ℂ)
    (hfg : ∀ i j, f i j = vsemirnovX p i * vsemirnovX p j * g i j) :
    (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, f i j ^ 2) =
      (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) ^ ((p - 1) / 2 - 1) *
        ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, g i j ^ 2 := by
  have hf : ∀ i, ∏ j ∈ Finset.Ioi i, f i j ^ 2 =
      (∏ j ∈ Finset.Ioi i, (vsemirnovX p i ^ 2 * vsemirnovX p j ^ 2)) *
        ∏ j ∈ Finset.Ioi i, g i j ^ 2 := fun i ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hfg i j]; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hf i, Finset.prod_mul_distrib,
    prod_Ioi_mul_eq_prod_pow (fun i ↦ vsemirnovX p i ^ 2)]

private lemma prod_vsemirnovX_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2 =
      vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) := by
  let n : ℕ := (p - 1) / 2
  have hc : ∏ i : Fin n, vsemirnovX p i ^ 2 =
      ∏ i : Fin n, (vsemirnovZeta p ^ (2 * (i.val + 1)))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [vsemirnovX_sq hp2 i, show (-2 * ((i.val + 1 : ℕ) : ℤ)) = -((2 * (i.val + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_neg, zpow_natCast]
  have h2sum : ∑ i : Fin n, 2 * (i.val + 1) = n * (n + 1) := by
    rw [← Finset.mul_sum, sum_fin_eq_sum_Icc (fun k ↦ k), sum_Icc_one_nat]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n; omega
  rw [hc, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, h2sum, ← zpow_natCast, ← zpow_neg]

private lemma prod_vsemirnovX_sq_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) ^ ((p - 1) / 2 - 1) =
      vsemirnovZeta p ^ (-((((p - 1) / 2 - 1) * ((p - 1) / 2 * ((p - 1) / 2 + 1)) : ℕ) : ℤ)) := by
  rw [prod_vsemirnovX_sq hp2, ← zpow_natCast _ ((p - 1) / 2 - 1), ← _root_.zpow_mul]
  congr 1; push_cast; ring

private lemma vsemirnovDiag_zero_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovDiag p 0) ^ 2 =
      (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ)⁻¹ *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) := by
  let n : ℕ := (p - 1) / 2
  have h0 := congrArg (· ^ 2) (vsemirnovDiag_zero_inv_eq hp2)
  have hI : ((-Complex.I) ^ n) ^ 2 = (-1 : ℂ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, show (-Complex.I) ^ 2 = -1 by ring_nf; exact Complex.I_sq]
  have hζ : (vsemirnovZeta p ^ (n * (n + 1) / 2)) ^ 2 = vsemirnovZeta p ^ (n * (n + 1)) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    rw [← pow_mul, mul_comm, show 2 * (n * (n + 1) / 2) = n * (n + 1) by omega]
  have hsqrt : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [inv_pow, mul_pow, mul_pow, hI, hζ, hsqrt] at h0
  have hinv := congrArg (·⁻¹) h0
  have hn1 : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow])
  rw [inv_inv, mul_inv, mul_inv, hn1] at hinv
  rw [hinv, ← zpow_natCast (vsemirnovZeta p), ← zpow_neg]; ring

private lemma prod_Icc_lt_vsemirnovT_eq_split {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∏ q ∈ (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter (fun q ↦ q.1 < q.2),
        (vsemirnovT p q.1 + vsemirnovT p q.2)) =
      (∏ a ∈ Finset.Icc 1 ((p - 1) / 2), (vsemirnovT p a + vsemirnovT p (p - a))) *
        (legendreSym p (-1) : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
        vsemirnovSPlus p *
        ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i,
          (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) ^ 2 := by
  have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  let n : ℕ := (p - 1) / 2
  let T := Finset.Icc 1 (p - 1); let I := Finset.Icc 1 n; let J := Finset.Icc (n + 1) (p - 1)
  let Slt := (T ×ˢ T).filter (fun q ↦ q.1 < q.2)
  let P1 := (I ×ˢ I).filter (fun q ↦ q.1 < q.2)
  let P2 := (J ×ˢ J).filter (fun q ↦ q.1 < q.2); let P3 := I ×ˢ J
  let SltF : Finset (Fin n × Fin n) := Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1 < q.2)
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [P1, P2, I, J, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    omega
  have hd123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [P1, P2, P3, I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have hu : Slt = (P1 ∪ P2) ∪ P3 := by
    ext q; simp only [Slt, P1, P2, P3, T, I, J, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]; omega
  have hT_succ (i : Fin n) : vsemirnovT p (i.val + 1) = (vsemirnovX p i)⁻¹ := by
    rw [vsemirnovT, vsemirnovX_inv hp2 i]; push_cast; rfl
  have hT_mir (i : Fin n) :
      vsemirnovT p (p - (i.val + 1)) = (legendreSym p (-1) : ℂ) * vsemirnovX p i := by
    have hle : i.val + 1 ≤ p := by have := i.isLt; omega
    rw [vsemirnovT, vsemirnovX_apply, vsemirnovZeta_pow_sub_of_le hle, legendreSym_nat_sub hle]
    push_cast; ring
  let X := ∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)
  let S := ∏ q ∈ SltF, ((vsemirnovX p q.2)⁻¹ + (vsemirnovX p q.1)⁻¹)
  let Q := ∏ q ∈ SltF, (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p q.1 * vsemirnovX p q.2)
  let D := ∏ a ∈ I, (vsemirnovT p a + vsemirnovT p (p - a))
  have hP1 : ∏ q ∈ P1, (vsemirnovT p q.1 + vsemirnovT p q.2) = S := by
    have himg : P1 = SltF.image (fun q : Fin n × Fin n ↦ (q.1.val + 1, q.2.val + 1)) := by
      ext q; simp only [P1, I, SltF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hlt⟩ ↦ ⟨(⟨q.1 - 1, by omega⟩, ⟨q.2 - 1, by omega⟩),
          Fin.mk_lt_mk.mpr (by omega), Prod.ext (by simp; omega) (by simp; omega)⟩,
        fun ⟨r, hr, h⟩ ↦ by subst h; have := Fin.lt_def.mp hr; have := r.2.isLt; omega⟩
    rw [himg, Finset.prod_image fun a _ b _ h ↦ by
      rw [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
    exact Finset.prod_congr rfl fun q _ ↦ by rw [hT_succ, hT_succ, add_comm]
  have hP2 : ∏ q ∈ P2, (vsemirnovT p q.1 + vsemirnovT p q.2) =
      (legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) * X * S := by
    have himg : P2 = SltF.image
        (fun q : Fin n × Fin n ↦ (p - (q.2.val + 1), p - (q.1.val + 1))) := by
      ext q; simp only [P2, J, SltF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hlt⟩ ↦
          ⟨(⟨p - q.2 - 1, by omega⟩, ⟨p - q.1 - 1, by omega⟩), Fin.mk_lt_mk.mpr (by omega),
            Prod.ext (by simp; omega) (by simp; omega)⟩,
        fun ⟨r, hr, h⟩ ↦ by
          subst h; have := Fin.lt_def.mp hr; have := r.1.isLt; have := r.2.isLt; omega⟩
    rw [himg, Finset.prod_image fun a _ b _ h ↦ by
      have ha1 := a.1.isLt; have ha2 := a.2.isLt; have hb1 := b.1.isLt; have hb2 := b.2.isLt
      rw [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))]
    have hc : ∏ q ∈ SltF, (vsemirnovT p (p - (q.2.val + 1)) + vsemirnovT p (p - (q.1.val + 1))) =
        ∏ q ∈ SltF, ((legendreSym p (-1) : ℂ) * (vsemirnovX p q.1 * vsemirnovX p q.2) *
          ((vsemirnovX p q.2)⁻¹ + (vsemirnovX p q.1)⁻¹)) :=
      Finset.prod_congr rfl fun q _ ↦ by
        have h1 := vsemirnovX_ne_zero hp2 q.1; have h2 := vsemirnovX_ne_zero hp2 q.2
        rw [hT_mir, hT_mir]; field_simp [h1, h2]; ring
    rw [hc, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      card_filter_lt_fin]
  have hP3 : ∏ q ∈ P3, (vsemirnovT p q.1 + vsemirnovT p q.2) =
      D * (∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹) * Q ^ 2 := by
    have himg : P3 = (Finset.univ : Finset (Fin n × Fin n)).image
        (fun q ↦ (q.1.val + 1, p - (q.2.val + 1))) := by
      ext q; simp only [P3, I, J, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨(⟨q.1 - 1, by omega⟩, ⟨p - q.2 - 1, by omega⟩),
          Prod.ext (by simp; omega) (by simp; omega)⟩,
        fun ⟨r, h⟩ ↦ by subst h; have := r.1.isLt; have := r.2.isLt; omega⟩
    have hoff (i j : Fin n) : vsemirnovT p (i.val + 1) + vsemirnovT p (p - (j.val + 1)) =
        (vsemirnovX p i)⁻¹ *
          (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) := by
      have hi := vsemirnovX_ne_zero hp2 i; rw [hT_succ, hT_mir]; field_simp [hi]
    have hswapQ : (∏ q ∈ SltF, (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p q.2 *
          vsemirnovX p q.1)) = Q := Finset.prod_congr rfl fun q _ ↦ by ring
    have hinv : (∏ q ∈ SltF, (vsemirnovX p q.1)⁻¹) * (∏ q ∈ SltF, (vsemirnovX p q.2)⁻¹) =
        ∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹ := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun q _ ↦ by rw [mul_inv]
    rw [himg, Finset.prod_image fun a _ b _ h ↦ by
      have ha2 := a.2.isLt; have hb2 := b.2.isLt
      rw [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
      Fintype.prod_prod_type, prod_square_split,
      prod_fin_eq_prod_Icc (fun a ↦ vsemirnovT p a + vsemirnovT p (p - a))]
    simp_rw [hoff, Finset.prod_mul_distrib]
    change D * ((∏ q ∈ SltF, (vsemirnovX p q.1)⁻¹) * Q) *
        ((∏ q ∈ SltF, (vsemirnovX p q.2)⁻¹) *
          ∏ q ∈ SltF, (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p q.2 * vsemirnovX p q.1)) = _
    rw [hswapQ, ← hinv]; ring
  have hcancel : X * (∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun q _ ↦ mul_inv_cancel₀
      (mul_ne_zero (vsemirnovX_ne_zero hp2 q.1) (vsemirnovX_ne_zero hp2 q.2))
  have hS2 : S ^ 2 = vsemirnovSPlus p := by
    dsimp only [S, SltF]; rw [← Finset.prod_pow, vsemirnovSPlus, prod_Ioi_eq_prod_filter]
  have hQ2 : Q ^ 2 = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) ^ 2 := by
    dsimp only [Q, SltF]; rw [← Finset.prod_pow, prod_Ioi_eq_prod_filter]
  change ∏ q ∈ Slt, (vsemirnovT p q.1 + vsemirnovT p q.2) = _
  rw [hu, Finset.prod_union hd123, Finset.prod_union hd12, hP1, hP2, hP3]
  calc S * ((legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) * X * S) *
        (D * (∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹) * Q ^ 2)
      = D * (legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) * S ^ 2 * Q ^ 2 *
          (X * (∏ q ∈ SltF, (vsemirnovX p q.1 * vsemirnovX p q.2)⁻¹)) := by ring
    _ = _ := by rw [hcancel, mul_one, hS2, hQ2]

/-- **Vsemirnov's normalization identity (`[V1, (4.10)]`) for `p ≡ 1 (mod 4)`**:
`ζ^{(p-1)^2/8} * p^{(p+3)/4} * (det V)^2 * (det D)^2 * f₁^2 * f₂^{-2} = 1`. -/
theorem vsemirnov_eq_4_10 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * (p : ℂ) ^ ((p + 3) / 4) *
        (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let m : ℕ := (p - 1) / 4; let n : ℕ := (p - 1) / 2
  have hn_eq : n = 2 * m := by omega
  have hp_eq : p = 4 * m + 1 := by omega
  have hn_pos : 1 ≤ n := by have := (Fact.out : p.Prime).two_le; omega
  have hdiag0_sq : (vsemirnovDiag p 0) ^ 2 =
      (p : ℂ)⁻¹ * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by
    have h := vsemirnovDiag_zero_sq_eq hp2
    rw [Even.neg_one_pow ⟨m, by omega⟩, one_mul] at h; exact h
  have hS_ne : vsemirnovSPlus p ≠ 0 := vsemirnovSPlus_ne_zero hp2
  have hf1_ne : vsemirnovF1 p ^ 2 ≠ 0 := pow_ne_zero 2 (vsemirnovF1_ne_zero hp2)
  have hS_f2 : (p : ℂ) ^ m = vsemirnovSPlus p *
      ((∏ i : Fin n, vsemirnovX p i ^ 2) ^ (n - 1) * vsemirnovF2 p ^ 2) := by
    have h1 := prod_Icc_lt_vsemirnovT_eq_split hp2
    have h2 := prod_Icc_lt_vsemirnovT_mod_four_eq_one hp
    have hneg1 : legendreSym p (-1) = 1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp]
    have hc : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) ^ 2) =
        (∏ i : Fin n, vsemirnovX p i ^ 2) ^ (n - 1) * vsemirnovF2 p ^ 2 := by
      have hmul := prod_Ioi_vsemirnovX_sq_mul
        (fun i j ↦ 1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j)
        (fun i j ↦ 1 + (vsemirnovX p j)⁻¹ * (vsemirnovX p i)⁻¹) fun i j ↦ by
          have hi := vsemirnovX_ne_zero hp2 i; have hj := vsemirnovX_ne_zero hp2 j
          rw [hneg1, Int.cast_one, one_mul]; field_simp [hi, hj]; ring
      rwa [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (1 + (vsemirnovX p j)⁻¹ * (vsemirnovX p i)⁻¹) ^ 2) = vsemirnovF2 p ^ 2 by
        rw [vsemirnovF2_def]; simp_rw [← Finset.prod_pow]; rfl] at hmul
    rw [h1, hc, prod_Icc_vsemirnovT_add_mirror_mod_four_eq_one hp, hneg1, Int.cast_one, one_pow,
      one_mul, one_mul] at h2
    exact h2.symm
  have hS_inv : (vsemirnovSPlus p)⁻¹ * (vsemirnovF2 p ^ 2)⁻¹ =
      ((p : ℂ) ^ m)⁻¹ * (∏ i : Fin n, vsemirnovX p i ^ 2) ^ (n - 1) := by
    field_simp [hS_ne, vsemirnovF2_ne_zero hp2, pow_ne_zero m hp_pos]; rw [hS_f2]; ring
  have hζ_one : vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) *
      vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
      vsemirnovZeta p ^ (-(((n - 1) * (n * (n + 1)) : ℕ) : ℤ)) = 1 := by
    have hsq1 : (p - 1) ^ 2 / 8 = 2 * m ^ 2 := by
      rw [show p - 1 = 4 * m by omega, show (4 * m) ^ 2 = 8 * (2 * m ^ 2) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [← zpow_natCast (vsemirnovZeta p) ((p - 1) ^ 2 / 8),
      ← zpow_add₀ (vsemirnovZeta_ne_zero p), ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      vsemirnovZeta_zpow_eq_one_iff]
    refine ⟨-((2 * m ^ 2 : ℕ) : ℤ), ?_⟩
    rw [hsq1]; push_cast; rw [Nat.cast_sub hn_pos, hn_eq, hp_eq]; push_cast; ring
  rw [show (p + 3) / 4 = m + 1 by omega]
  calc vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * (p : ℂ) ^ (m + 1) *
        (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹
      = vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          ((p : ℂ) * (p : ℂ)⁻¹) * (vsemirnovF1 p ^ 2 * (vsemirnovF1 p ^ 2)⁻¹) *
          (p : ℂ) ^ m * ((vsemirnovSPlus p)⁻¹ * (vsemirnovF2 p ^ 2)⁻¹) := by
        rw [mul_assoc _ ((vsemirnovV p).det ^ 2), vsemirnovV_sq_mul_vsemirnovD_sq_eq hp2,
          hdiag0_sq, pow_succ']; ring
    _ = (vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-(((n - 1) * (n * (n + 1)) : ℕ) : ℤ))) *
          ((p : ℂ) ^ m * ((p : ℂ) ^ m)⁻¹) := by
        rw [hS_inv, prod_vsemirnovX_sq_pow hp2, mul_inv_cancel₀ hp_pos, mul_inv_cancel₀ hf1_ne]
        ring
    _ = 1 := by rw [hζ_one, mul_inv_cancel₀ (pow_ne_zero m hp_pos), mul_one]

/-- **Product identity for `p ≡ 3 (mod 4)`** used in Section 4 (`[V1]` / `LiuSunWang.tex`):
`λ^{n+1} * (det V)^2 * (det D)^2 * (∏_i x_i^2) * (∏_{i < j} ((x_i - x_j) / (1 - x_i x_j))^2) = 1`.
-/
theorem vsemirnov_mod_four_eq_three_prod_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    vsemirnovLambda p ^ ((p - 1) / 2 + 1) *
        (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i,
          ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) =
      1 := by
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let m : ℕ := (p - 3) / 4; let n : ℕ := (p - 1) / 2
  have hn_eq : n = 2 * m + 1 := by omega
  have hp_eq : p = 4 * m + 3 := by omega
  have hn_pos : 1 ≤ n := by have := (Fact.out : p.Prime).two_le; omega
  have hlam : vsemirnovLambda p ^ (n + 1) =
      (-1 : ℂ) ^ (m + 1) * (p : ℂ) ^ (m + 1) *
        vsemirnovZeta p ^ (-((2 * (m + 1) ^ 2 : ℕ) : ℤ)) := by
    rw [vsemirnovLambda_of_mod_four_eq_three hp, show (p + 1) / 4 = m + 1 by omega,
      show n + 1 = 2 * (m + 1) by omega, mul_pow, mul_pow, mul_pow,
      pow_mul (-Complex.I) 2 (m + 1),
      show (-Complex.I) ^ 2 = -1 by ring_nf; exact Complex.I_sq,
      pow_mul (legendreSym p 2 : ℂ) 2 (m + 1), legendreSym_two_sq hp2, one_pow, mul_one,
      pow_mul (Real.sqrt p : ℂ) 2 (m + 1), ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast, ← zpow_natCast _ (2 * (m + 1)), ← _root_.zpow_mul,
      show (-((m + 1 : ℕ) : ℤ)) * ((2 * (m + 1) : ℕ) : ℤ) = -((2 * (m + 1) ^ 2 : ℕ) : ℤ) by
        push_cast; ring]
  have hdiag0_sq : (vsemirnovDiag p 0) ^ 2 =
      -(p : ℂ)⁻¹ * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by
    have h := vsemirnovDiag_zero_sq_eq hp2
    rw [Odd.neg_one_pow ⟨m, by omega⟩] at h; rw [h]; ring
  let S_sub : ℂ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - vsemirnovX p i * vsemirnovX p j) ^ 2
  have hS_ne : vsemirnovSPlus p ≠ 0 := vsemirnovSPlus_ne_zero hp2
  have hf1_ne : vsemirnovF1 p ^ 2 ≠ 0 := pow_ne_zero 2 (vsemirnovF1_ne_zero hp2)
  have hS_sub_eq : (p : ℂ) ^ m = (-1 : ℂ) ^ m * vsemirnovSPlus p * S_sub := by
    have h1 := prod_Icc_lt_vsemirnovT_eq_split hp2
    obtain ⟨h2, hdiag_ne⟩ := prod_Icc_lt_vsemirnovT_mod_four_eq_three hp
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
    have hS_eq : S_sub = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) ^ 2 := by
      simp only [S_sub, hneg1, Int.cast_neg, Int.cast_one]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
    have hcancel := mul_right_cancel₀ hdiag_ne (by
      calc ((legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) * vsemirnovSPlus p * S_sub) *
              (∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a)))
          = (∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a))) *
              (legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) * vsemirnovSPlus p *
              (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                (1 + (legendreSym p (-1) : ℂ) * vsemirnovX p i * vsemirnovX p j) ^ 2) := by
            rw [← hS_eq]; ring
        _ = (Real.sqrt p : ℂ) ^ (n - 1) *
              (∏ a ∈ Finset.Icc 1 n, (vsemirnovT p a + vsemirnovT p (p - a))) := h1.symm.trans h2)
    have hp_sqrt : (Real.sqrt p : ℂ) ^ (n - 1) = (p : ℂ) ^ m := by
      rw [show n - 1 = 2 * m by omega, pow_mul, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    have hsign : (legendreSym p (-1) : ℂ) ^ (n * (n - 1) / 2) = (-1 : ℂ) ^ m := by
      rw [hneg1, Int.cast_neg, Int.cast_one, show n * (n - 1) / 2 = (2 * m + 1) * m by
          rw [hn_eq, show 2 * m + 1 - 1 = 2 * m by omega,
            show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
            Nat.mul_div_right _ (by decide)],
        pow_mul, Odd.neg_one_pow ⟨m, rfl⟩]
    rw [hp_sqrt, hsign] at hcancel; exact hcancel.symm
  have hS_sub_ne : S_sub ≠ 0 := fun h0 ↦ pow_ne_zero m hp_pos (by rw [hS_sub_eq, h0, mul_zero])
  have hS_inv : (vsemirnovSPlus p)⁻¹ * S_sub⁻¹ = (-1 : ℂ) ^ m * ((p : ℂ) ^ m)⁻¹ := by
    field_simp [hS_ne, hS_sub_ne, pow_ne_zero m hp_pos]; rw [hS_sub_eq]; ring
  have hratio : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) =
      (∏ i : Fin n, vsemirnovX p i ^ 2) ^ (n - 1) * vsemirnovF1 p ^ 2 * S_sub⁻¹ := by
    have hmul := prod_Ioi_vsemirnovX_sq_mul (fun i j ↦ vsemirnovX p i - vsemirnovX p j)
      (fun i j ↦ (vsemirnovX p j)⁻¹ - (vsemirnovX p i)⁻¹) fun i j ↦ by
        have hi := vsemirnovX_ne_zero hp2 i; have hj := vsemirnovX_ne_zero hp2 j
        field_simp [hi, hj]
    rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((vsemirnovX p j)⁻¹ - (vsemirnovX p i)⁻¹) ^ 2) =
        vsemirnovF1 p ^ 2 by rw [vsemirnovF1_def]; simp_rw [← Finset.prod_pow]; rfl] at hmul
    simp_rw [div_pow, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    change _ * S_sub⁻¹ = _; rw [hmul]
  have hζ_one : vsemirnovZeta p ^ (-((2 * (m + 1) ^ 2 : ℕ) : ℤ)) *
      vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
      vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
      vsemirnovZeta p ^ (-(((n - 1) * (n * (n + 1)) : ℕ) : ℤ)) = 1 := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p), ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      ← zpow_add₀ (vsemirnovZeta_ne_zero p), vsemirnovZeta_zpow_eq_one_iff]
    refine ⟨-((2 * (m + 1) ^ 2 : ℕ) : ℤ), ?_⟩
    push_cast; rw [Nat.cast_sub hn_pos, hn_eq, hp_eq]; push_cast; ring
  have hsign_all : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) * (-1 : ℂ) ^ m = 1 := by
    rw [pow_succ, show ((-1 : ℂ) ^ m * (-1 : ℂ)) * (-1 : ℂ) * (-1 : ℂ) ^ m =
        ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((-1 : ℂ) * (-1 : ℂ)) by ring,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  calc vsemirnovLambda p ^ (n + 1) * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        (∏ i : Fin n, vsemirnovX p i ^ 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2)
      = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ)) * ((p : ℂ) * (p : ℂ)⁻¹) *
          (vsemirnovF1 p ^ 2 * (vsemirnovF1 p ^ 2)⁻¹) *
          (vsemirnovZeta p ^ (-((2 * (m + 1) ^ 2 : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-(((n - 1) * (n * (n + 1)) : ℕ) : ℤ))) *
          (p : ℂ) ^ m * ((vsemirnovSPlus p)⁻¹ * S_sub⁻¹) := by
        rw [hlam, mul_assoc _ ((vsemirnovV p).det ^ 2), vsemirnovV_sq_mul_vsemirnovD_sq_eq hp2,
          hdiag0_sq, hratio, prod_vsemirnovX_sq_pow hp2, prod_vsemirnovX_sq hp2, pow_succ']; ring
    _ = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) * (-1 : ℂ) ^ m) *
          ((p : ℂ) ^ m * ((p : ℂ) ^ m)⁻¹) := by
        rw [hS_inv, mul_inv_cancel₀ hp_pos, mul_inv_cancel₀ hf1_ne, hζ_one]; ring
    _ = 1 := by rw [hsign_all, mul_inv_cancel₀ (pow_ne_zero m hp_pos), mul_one]

end Papers.arxiv_2408_07034
