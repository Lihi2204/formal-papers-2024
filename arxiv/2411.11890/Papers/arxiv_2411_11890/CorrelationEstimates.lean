module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2411_11890.Defs
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shifted Orthogonality Estimate for Cohen–Ramanujan Sums (`arXiv:2411.11890` Lemma 3.2)

This module proves Lemma 3.2 of Chandran–Namboothiri (`arXiv:2411.11890`):
`norm_sum_cohenRamanujanSum_mul_shift_sub_le`, establishing the shifted asymptotic orthogonality
$$
  \left\|\sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) - \delta_{r, k} N c_r^s(h)\right\|
  \le 8\,r^s k^s \log(r^s k^s).
$$
-/

public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib

section Lemma32

private lemma dvd_of_genGcd_pow_eq_one_of_pow_dvd_mul_pow {s r a k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hgcd : Nat.genGcd s a (r ^ s) = 1) (hdvd : r ^ s ∣ a * k ^ s) : r ∣ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact dvd_zero r
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.genGcd_self_pow_right hs hr] at hgcd
    have hr1 : r = 1 := by
      have hle : r ≤ r ^ s := Nat.le_self_pow (by omega) r
      omega
    exact hr1 ▸ one_dvd k
  rw [← Nat.factorization_le_iff_dvd (by omega) hk0]
  intro p
  by_cases hp : p.Prime
  · by_cases hpr : r.factorization p = 0
    · simp [hpr]
    · have hp_dvd_r : p ∣ r := hp.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
      have hps_dvd_rs : p ^ s ∣ r ^ s := pow_dvd_pow_of_dvd hp_dvd_r s
      have hnot_dvd_a : ¬ p ^ s ∣ a := fun hpa ↦
        (Nat.genGcd_eq_one_iff_prime hs).mp hgcd p hp ⟨hpa, hps_dvd_rs⟩
      have ha_lt : a.factorization p < s := by
        by_contra hge
        exact hnot_dvd_a ((hp.pow_dvd_iff_le_factorization ha0).mpr (by omega))
      have hfac_le : (r ^ s).factorization p ≤ (a * k ^ s).factorization p :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero s (by omega))
          (mul_ne_zero ha0 (pow_ne_zero s hk0))).mpr hdvd p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul ha0 (pow_ne_zero s hk0), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac_le
      nlinarith
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma distInt_nat_div_ge {L u : ℕ} (hu1 : 1 ≤ u) (huL : u < L) :
    min (u : ℝ) ((L - u : ℕ) : ℝ) / (L : ℝ) ≤ Real.distInt ((u : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((u : ℝ) / (L : ℝ))
  rw [hm]
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
  have hu_lt1 : (u : ℝ) / (L : ℝ) < 1 := (div_lt_one hL_pos).mpr (Nat.cast_lt.mpr huL)
  rcases le_or_gt m 0 with hm0 | hm1
  · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    have hnonneg : 0 ≤ (u : ℝ) / (L : ℝ) - (m : ℝ) := by
      have : 0 ≤ (u : ℝ) / (L : ℝ) := div_nonneg hu_pos.le hL_pos.le
      linarith
    have hge : (u : ℝ) / (L : ℝ) ≤ |(u : ℝ) / (L : ℝ) - (m : ℝ)| := by
      rw [abs_of_nonneg hnonneg]
      linarith
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hL_pos.le).trans hge
  · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hge : ((L - u : ℕ) : ℝ) / (L : ℝ) ≤ |(u : ℝ) / (L : ℝ) - (m : ℝ)| := by
      have hsub_cast : ((L - u : ℕ) : ℝ) = (L : ℝ) - (u : ℝ) := Nat.cast_sub huL.le
      rw [abs_of_nonpos (by linarith), neg_sub, hsub_cast, sub_div, div_self hL_pos.ne']
      linarith
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hL_pos.le).trans hge

private lemma inv_min_le_inv_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    linarith [inv_nonneg.mpr hb.le]
  · rw [min_eq_right hba]
    linarith [inv_nonneg.mpr ha.le]

private lemma sub_one_mod_eq_of_mod_eq {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hmod : a % d = b % d) : (a - 1) % d = (b - 1) % d := by
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [Nat.mod_one, Nat.mod_one]
  · set x := a - 1
    set y := b - 1
    have hx : x + 1 = a := by omega
    have hy : y + 1 = b := by omega
    rw [← hx, ← hy, Nat.add_mod x 1 d, Nat.add_mod y 1 d,
      Nat.mod_eq_of_lt (show 1 < d by omega)] at hmod
    have hx_lt : x % d < d := Nat.mod_lt x (by omega)
    have hy_lt : y % d < d := Nat.mod_lt y (by omega)
    by_cases hx1 : x % d + 1 < d <;> by_cases hy1 : y % d + 1 < d
    · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hmod
      omega
    · have hy_eq : y % d + 1 = d := by omega
      rw [Nat.mod_eq_of_lt hx1, hy_eq, Nat.mod_self] at hmod
      omega
    · have hx_eq : x % d + 1 = d := by omega
      rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hmod
      omega
    · omega

private lemma fiber_card_le {g r₁ k₁ s u : ℕ} (hg_pos : 0 < g) (hr₁_pos : 0 < r₁)
    (hk₁_pos : 0 < k₁) (hcop₁ : Nat.Coprime r₁ k₁) :
    (((Finset.Icc 1 (g ^ s * r₁ ^ s)) ×ˢ (Finset.Icc 1 (g ^ s * k₁ ^ s))).filter
      (fun p : ℕ × ℕ ↦
        (p.1 * k₁ ^ s + p.2 * r₁ ^ s) % (g ^ s * r₁ ^ s * k₁ ^ s) = u)).card ≤ g ^ s := by
  set L := g ^ s * r₁ ^ s * k₁ ^ s
  let S := ((Finset.Icc 1 (g ^ s * r₁ ^ s)) ×ˢ (Finset.Icc 1 (g ^ s * k₁ ^ s))).filter
    (fun p : ℕ × ℕ ↦ (p.1 * k₁ ^ s + p.2 * r₁ ^ s) % L = u)
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 - 1) / r₁ ^ s) ↑S := by
    intro p₁ hp₁ p₂ hp₂ hquot
    dsimp only at hquot
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc] at hp₁ hp₂
    have hmod_eq : (p₁.1 * k₁ ^ s + p₁.2 * r₁ ^ s) % L =
        (p₂.1 * k₁ ^ s + p₂.2 * r₁ ^ s) % L := hp₁.2.trans hp₂.2.symm
    have hLdvd : (L : ℤ) ∣ ((p₁.1 * k₁ ^ s + p₁.2 * r₁ ^ s : ℕ) : ℤ) -
        ((p₂.1 * k₁ ^ s + p₂.2 * r₁ ^ s : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr hmod_eq).symm)
    have hr₁_dvd_L : ((r₁ ^ s : ℕ) : ℤ) ∣ (L : ℤ) := by
      refine ⟨((g ^ s * k₁ ^ s : ℕ) : ℤ), ?_⟩
      dsimp only [L]; push_cast; ring
    have hr₁_dvd_mul : ((r₁ ^ s : ℕ) : ℤ) ∣ ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * ((k₁ ^ s : ℕ) : ℤ) := by
      have hdvd1 := hr₁_dvd_L.trans hLdvd
      have hdvd2 : ((r₁ ^ s : ℕ) : ℤ) ∣ ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * ((r₁ ^ s : ℕ) : ℤ) :=
        dvd_mul_left _ _
      have heq_diff : ((p₁.1 * k₁ ^ s + p₁.2 * r₁ ^ s : ℕ) : ℤ) -
          ((p₂.1 * k₁ ^ s + p₂.2 * r₁ ^ s : ℕ) : ℤ) =
          ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * ((k₁ ^ s : ℕ) : ℤ) +
            ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * ((r₁ ^ s : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq_diff] at hdvd1
      exact (dvd_add_left hdvd2).mp hdvd1
    have hcop_pow : IsCoprime ((r₁ ^ s : ℕ) : ℤ) ((k₁ ^ s : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hcop₁.pow s s)
    have hr₁_dvd_a : ((r₁ ^ s : ℕ) : ℤ) ∣ (p₁.1 : ℤ) - (p₂.1 : ℤ) :=
      hcop_pow.dvd_of_dvd_mul_right hr₁_dvd_mul
    have hmod_a : p₁.1 % r₁ ^ s = p₂.1 % r₁ ^ s :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hr₁_dvd_a).symm
    have hmod_a1 : (p₁.1 - 1) % r₁ ^ s = (p₂.1 - 1) % r₁ ^ s :=
      sub_one_mod_eq_of_mod_eq hp₁.1.1.1 hp₂.1.1.1 (pow_pos hr₁_pos s) hmod_a
    have ha_sub_eq : p₁.1 - 1 = p₂.1 - 1 := by
      rw [← Nat.div_add_mod (p₁.1 - 1) (r₁ ^ s), ← Nat.div_add_mod (p₂.1 - 1) (r₁ ^ s),
        hquot, hmod_a1]
    have ha_eq : p₁.1 = p₂.1 := by omega
    have hdvd_b : (L : ℤ) ∣ ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * ((r₁ ^ s : ℕ) : ℤ) := by
      have heq_diff : ((p₁.1 * k₁ ^ s + p₁.2 * r₁ ^ s : ℕ) : ℤ) -
          ((p₂.1 * k₁ ^ s + p₂.2 * r₁ ^ s : ℕ) : ℤ) =
          ((p₁.2 : ℤ) - (p₂.2 : ℤ)) * ((r₁ ^ s : ℕ) : ℤ) := by
        rw [ha_eq]; push_cast; ring
      rwa [heq_diff] at hLdvd
    have hL_fac : (L : ℤ) = ((g ^ s * k₁ ^ s : ℕ) : ℤ) * ((r₁ ^ s : ℕ) : ℤ) := by
      dsimp only [L]; push_cast; ring
    rw [hL_fac] at hdvd_b
    have hr₁s_ne : ((r₁ ^ s : ℕ) : ℤ) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (pow_ne_zero s hr₁_pos.ne')
    have hgk_dvd : ((g ^ s * k₁ ^ s : ℕ) : ℤ) ∣ (p₁.2 : ℤ) - (p₂.2 : ℤ) :=
      (mul_dvd_mul_iff_right hr₁s_ne).mp hdvd_b
    have hb_eq : p₁.2 = p₂.2 := by
      obtain ⟨q, hq⟩ := hgk_dvd
      have h1 : (1 : ℤ) ≤ p₁.2 := by exact_mod_cast hp₁.1.2.1
      have h2 : (p₁.2 : ℤ) ≤ (g ^ s * k₁ ^ s : ℕ) := by exact_mod_cast hp₁.1.2.2
      have h3 : (1 : ℤ) ≤ p₂.2 := by exact_mod_cast hp₂.1.2.1
      have h4 : (p₂.2 : ℤ) ≤ (g ^ s * k₁ ^ s : ℕ) := by exact_mod_cast hp₂.1.2.2
      have hpos : (0 : ℤ) < (g ^ s * k₁ ^ s : ℕ) := by
        exact_mod_cast mul_pos (pow_pos hg_pos s) (pow_pos hk₁_pos s)
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    exact Prod.ext ha_eq hb_eq
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ ↦ (p.1 - 1) / r₁ ^ s) ↑S ↑(Finset.range (g ^ s)) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [Finset.mem_coe, Finset.mem_range]
    apply Nat.div_lt_of_lt_mul
    have hcomm : g ^ s * r₁ ^ s = r₁ ^ s * g ^ s := mul_comm _ _
    omega
  calc S.card ≤ (Finset.range (g ^ s)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = g ^ s := Finset.card_range _

/-- **Lemma 3.2**: for $s, r, k \ge 1$, $N \in \mathbb{N}$, and $h \in \mathbb{Z}$,
$\bigl\|\sum_{n=1}^N c_r^s(n)\,c_k^s(n + h) - \delta_{r, k} N c_r^s(h)\bigr\| \le
8 r^s k^s \log(r^s k^s)$. -/
theorem norm_sum_cohenRamanujanSum_mul_shift_sub_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (N : ℕ) (h : ℤ) :
    ‖(∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n : ℤ) + h)) -
      (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0)‖ ≤
      8 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
  by_cases hrk1 : r = 1 ∧ k = 1
  · obtain ⟨rfl, rfl⟩ := hrk1
    simp [Complex.cohenRamanujanSum_one_middle hs]
  · have hs0 : s ≠ 0 := by omega
    have hr0 : r ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    have hrs_pos : 0 < r ^ s := pow_pos (by omega) s
    have hks_pos : 0 < k ^ s := pow_pos (by omega) s
    have hrk_ge2 : 2 ≤ r ^ s * k ^ s := by
      by_contra hlt
      have heq1 : r ^ s * k ^ s = 1 := by nlinarith
      have hrs1 : r ^ s = 1 := Nat.eq_one_of_mul_eq_one_right heq1
      have hks1 : k ^ s = 1 := Nat.eq_one_of_mul_eq_one_left heq1
      have hr1 : r = 1 := by
        have hle : r ≤ r ^ s := Nat.le_self_pow hs0 r
        omega
      have hk1 : k = 1 := by
        have hle : k ≤ k ^ s := Nat.le_self_pow hs0 k
        omega
      exact hrk1 ⟨hr1, hk1⟩
    let Sr := (Finset.Icc 1 (r ^ s)).filter (fun a ↦ Nat.genGcd s a (r ^ s) = 1)
    let Sk := (Finset.Icc 1 (k ^ s)).filter (fun b ↦ Nat.genGcd s b (k ^ s) = 1)
    let P := Sr ×ˢ Sk
    let isDiag : ℕ × ℕ → Prop := fun p ↦ p.1 * k ^ s + p.2 * r ^ s = r ^ s * k ^ s
    have hdecomp :
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s k ((n : ℤ) + h) =
        ∑ p ∈ P,
          CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N,
              CircleMethod.stdExp ((n : ℝ) *
                ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ))) := by
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s k ((n : ℤ) + h) =
          ∑ p ∈ P,
            CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
              CircleMethod.stdExp ((n : ℝ) *
                ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ))) := by
        intro n _
        rw [Complex.cohenRamanujanSum_def, Complex.cohenRamanujanSum_def]
        simp only [show ¬(s = 0 ∨ r = 0) by omega, show ¬(s = 0 ∨ k = 0) by omega, ↓reduceIte,
          Finset.sum_mul]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    have hdiag_iff : ∀ p ∈ P, isDiag p ↔ r = k ∧ p.2 = r ^ s - p.1 := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      have ha_mem := Finset.mem_filter.mp ha
      have hb_mem := Finset.mem_filter.mp hb
      have ha_Icc := Finset.mem_Icc.mp ha_mem.1
      have hb_Icc := Finset.mem_Icc.mp hb_mem.1
      refine ⟨fun hdiag ↦ ?_, fun ⟨hrk, hp2⟩ ↦ ?_⟩
      · have hkdvd : k ^ s ∣ p.2 * r ^ s := by
          refine ⟨r ^ s - p.1, ?_⟩
          have : p.1 * k ^ s + p.2 * r ^ s = r ^ s * k ^ s := hdiag
          zify [ha_Icc.2] at this ⊢
          linarith
        have hrdvd : r ^ s ∣ p.1 * k ^ s := by
          refine ⟨k ^ s - p.2, ?_⟩
          have : p.1 * k ^ s + p.2 * r ^ s = r ^ s * k ^ s := hdiag
          zify [hb_Icc.2] at this ⊢
          linarith
        have hk_dvd_r : k ∣ r :=
          dvd_of_genGcd_pow_eq_one_of_pow_dvd_mul_pow hs hk hb_mem.2 hkdvd
        have hr_dvd_k : r ∣ k :=
          dvd_of_genGcd_pow_eq_one_of_pow_dvd_mul_pow hs hr ha_mem.2 hrdvd
        have hrk : r = k := Nat.dvd_antisymm hr_dvd_k hk_dvd_r
        subst hrk
        have hsum : (p.1 + p.2) * r ^ s = r ^ s * r ^ s := by linarith [show isDiag p from hdiag]
        have hp12 : p.1 + p.2 = r ^ s := Nat.mul_right_cancel hrs_pos hsum
        exact ⟨rfl, by omega⟩
      · subst hrk
        dsimp only [isDiag]
        rw [hp2, ← add_mul, Nat.add_sub_cancel' ha_Icc.2]
    have hdiag_sum :
        (∑ p ∈ P.filter isDiag,
          CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N,
              CircleMethod.stdExp ((n : ℝ) *
                ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)))) =
          if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0 := by
      by_cases hrk : r = k
      · subst hrk
        simp only [↓reduceIte]
        have hbij :
            ∑ p ∈ P.filter isDiag,
              CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((r ^ s : ℕ) : ℝ)) *
                ∑ n ∈ Finset.Icc 1 N,
                  CircleMethod.stdExp ((n : ℝ) *
                    ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((r ^ s : ℕ) : ℝ))) =
            ∑ a ∈ Sr,
              CircleMethod.stdExp ((h : ℝ) * ((r ^ s - a : ℕ) : ℝ) / ((r ^ s : ℕ) : ℝ)) *
                (N : ℂ) := by
          refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
          · intro p hp
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp₁_diag := (hdiag_iff p₁ (Finset.mem_filter.mp hp₁).1).mp
              (Finset.mem_filter.mp hp₁).2
            have hp₂_diag := (hdiag_iff p₂ (Finset.mem_filter.mp hp₂).1).mp
              (Finset.mem_filter.mp hp₂).2
            exact Prod.ext heq (by omega)
          · intro a ha
            have ha_mem := Finset.mem_filter.mp ha
            have ha_Icc := Finset.mem_Icc.mp ha_mem.1
            have ha1 : 1 ≤ a := ha_Icc.1
            have ha_le : a ≤ r ^ s := ha_Icc.2
            have ha_lt : a < r ^ s := by
              refine lt_of_le_of_ne ha_le fun heq ↦ ?_
              have hgcd1 := ha_mem.2
              rw [heq, Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_self] at hgcd1
              have hr2 : 2 ≤ r ^ s := (Nat.le_self_pow hs0 r).trans' (by omega)
              omega
            have hb_mem : r ^ s - a ∈ Sr := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                (Nat.genGcd_sub_pow_right hs ha1 ha_le).trans ha_mem.2⟩
            have hpP : (a, r ^ s - a) ∈ P := Finset.mem_product.mpr ⟨ha, hb_mem⟩
            have hpD : isDiag (a, r ^ s - a) := (hdiag_iff (a, r ^ s - a) hpP).mpr ⟨rfl, rfl⟩
            exact ⟨(a, r ^ s - a), Finset.mem_filter.mpr ⟨hpP, hpD⟩, rfl⟩
          · intro p hp
            have hp_diag := (hdiag_iff p (Finset.mem_filter.mp hp).1).mp
              (Finset.mem_filter.mp hp).2
            have ha_Icc := Finset.mem_Icc.mp
              (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
            rw [hp_diag.2]
            congr 1
            have hone : (p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) +
                ((r ^ s - p.1 : ℕ) : ℝ) / ((r ^ s : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_sub ha_Icc.2, ← add_div, add_sub_cancel,
                div_self (Nat.cast_ne_zero.mpr hrs_pos.ne')]
            rw [hone]
            simp [CircleMethod.stdExp_natCast]
        rw [hbij, ← Finset.sum_mul, mul_comm]
        congr 1
        have hstar : star (Complex.cohenRamanujanSum s r h) = Complex.cohenRamanujanSum s r h :=
          Complex.conj_cohenRamanujanSum s r h
        conv_rhs => rw [← hstar]
        rw [Complex.cohenRamanujanSum_def]
        simp only [show ¬(s = 0 ∨ r = 0) by omega, ↓reduceIte, star_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        rw [CircleMethod.star_stdExp]
        have hper : (h : ℝ) * ((r ^ s - a : ℕ) : ℝ) / ((r ^ s : ℕ) : ℝ) =
            -((h : ℝ) * (a : ℝ) / ((r ^ s : ℕ) : ℝ)) + (h : ℝ) := by
          rw [Nat.cast_sub ha_Icc.2]
          field_simp [Nat.cast_ne_zero.mpr hrs_pos.ne']
          ring
        rw [hper, CircleMethod.stdExp_add_intCast]
      · simp only [hrk, ↓reduceIte]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        exact absurd ((hdiag_iff p (Finset.mem_filter.mp hp).1).mp
          (Finset.mem_filter.mp hp).2).1 hrk
    rw [hdecomp, ← Finset.sum_filter_add_sum_filter_not P isDiag, hdiag_sum, add_sub_cancel_left]
    let g : ℕ := Nat.gcd r k
    let r₁ : ℕ := r / g
    let k₁ : ℕ := k / g
    let L : ℕ := g ^ s * r₁ ^ s * k₁ ^ s
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
    have hgr₁ : g * r₁ = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r k)
    have hgk₁ : g * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right r k)
    have hr₁_pos : 0 < r₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left r k)) hg_pos
    have hk₁_pos : 0 < k₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r k)) hg_pos
    have hcop₁ : Nat.Coprime r₁ k₁ := Nat.coprime_div_gcd_div_gcd hg_pos
    have hL_pos : 0 < L := mul_pos (mul_pos (pow_pos hg_pos s) (pow_pos hr₁_pos s))
      (pow_pos hk₁_pos s)
    have hL_mul : g ^ s * L = r ^ s * k ^ s := by
      dsimp only [L]
      calc g ^ s * (g ^ s * r₁ ^ s * k₁ ^ s) = (g * r₁) ^ s * (g * k₁) ^ s := by
            rw [mul_pow, mul_pow]; ring
        _ = r ^ s * k ^ s := by rw [hgr₁, hgk₁]
    have hL_ge2 : 2 ≤ L := by
      by_contra hL1
      have hLeq1 : L = 1 := by omega
      have hgs1 : g ^ s = 1 :=
        Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_right hLeq1)
      have hr₁s1 : r₁ ^ s = 1 :=
        Nat.eq_one_of_mul_eq_one_left (Nat.eq_one_of_mul_eq_one_right hLeq1)
      have hk₁s1 : k₁ ^ s = 1 := Nat.eq_one_of_mul_eq_one_left hLeq1
      have hg1 : g = 1 := by
        have hle : g ≤ g ^ s := Nat.le_self_pow hs0 g
        omega
      have hr₁1 : r₁ = 1 := by
        have hle : r₁ ≤ r₁ ^ s := Nat.le_self_pow hs0 r₁
        omega
      have hk₁1 : k₁ = 1 := by
        have hle : k₁ ≤ k₁ ^ s := Nat.le_self_pow hs0 k₁
        omega
      have hr1 : r = 1 := by nlinarith
      have hk1 : k = 1 := by nlinarith
      exact hrk1 ⟨hr1, hk1⟩
    let m : ℕ × ℕ → ℕ := fun p ↦ p.1 * k₁ ^ s + p.2 * r₁ ^ s
    let t : ℕ × ℕ → ℕ := fun p ↦ m p % L
    have hα_eq : ∀ p : ℕ × ℕ,
        (p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ) =
          (m p : ℝ) / (L : ℝ) := by
      intro p
      have hrs_fac : ((r ^ s : ℕ) : ℝ) = ((g ^ s : ℕ) : ℝ) * ((r₁ ^ s : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← mul_pow, hgr₁] : r ^ s = g ^ s * r₁ ^ s)
      have hks_fac : ((k ^ s : ℕ) : ℝ) = ((g ^ s : ℕ) : ℝ) * ((k₁ ^ s : ℕ) : ℝ) := by
        exact_mod_cast (by rw [← mul_pow, hgk₁] : k ^ s = g ^ s * k₁ ^ s)
      have hL_cast : (L : ℝ) = ((g ^ s : ℕ) : ℝ) * ((r₁ ^ s : ℕ) : ℝ) * ((k₁ ^ s : ℕ) : ℝ) := by
        dsimp only [L]; push_cast; ring
      dsimp only [m]
      rw [hrs_fac, hks_fac, hL_cast]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (pow_ne_zero s hg_pos.ne'),
        Nat.cast_ne_zero.mpr (pow_ne_zero s hr₁_pos.ne'),
        Nat.cast_ne_zero.mpr (pow_ne_zero s hk₁_pos.ne')]
    have ht_mem : ∀ p ∈ P.filter (fun p ↦ ¬isDiag p), t p ∈ Finset.Icc 1 (L - 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hnot⟩
      rcases Finset.mem_product.mp hpP with ⟨ha, hb⟩
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hb_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have hm_pos : 0 < m p := add_pos (Nat.mul_pos ha_Icc.1 (pow_pos hk₁_pos s))
        (Nat.mul_pos hb_Icc.1 (pow_pos hr₁_pos s))
      have hm_le : m p ≤ 2 * L := by
        have h1 : p.1 * k₁ ^ s ≤ L := by
          have : p.1 ≤ g ^ s * r₁ ^ s := by rw [← mul_pow, hgr₁]; exact ha_Icc.2
          calc p.1 * k₁ ^ s ≤ (g ^ s * r₁ ^ s) * k₁ ^ s := Nat.mul_le_mul_right _ this
            _ = L := rfl
        have h2 : p.2 * r₁ ^ s ≤ L := by
          have : p.2 ≤ g ^ s * k₁ ^ s := by rw [← mul_pow, hgk₁]; exact hb_Icc.2
          calc p.2 * r₁ ^ s ≤ (g ^ s * k₁ ^ s) * r₁ ^ s := Nat.mul_le_mul_right _ this
            _ = L := by dsimp only [L]; ring
        dsimp only [m]
        omega
      have hL_eq_rk : L = r ^ s * k₁ ^ s := by
        dsimp only [L]; rw [← mul_pow, hgr₁]
      have hL_eq_kr : L = k ^ s * r₁ ^ s := by
        calc L = r₁ ^ s * (g * k₁) ^ s := by dsimp only [L]; rw [mul_pow]; ring
          _ = k ^ s * r₁ ^ s := by rw [hgk₁, mul_comm]
      have hnot_dvd : ¬(L ∣ m p) := by
        rintro ⟨q, hq⟩
        have hq1 : q = 1 := by
          have hq_pos : 0 < q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this
            simp at hq
            omega
          have hq_le2 : q ≤ 2 := by
            by_contra hq3
            have : 3 * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
            linarith [show q * L = L * q from mul_comm q L]
          by_cases hq2 : q = 2
          · subst hq2
            have hp1_eq : p.1 = r ^ s := by
              have h1' : p.1 * k₁ ^ s ≤ r ^ s * k₁ ^ s := Nat.mul_le_mul_right _ ha_Icc.2
              have h2' : p.2 * r₁ ^ s ≤ r ^ s * k₁ ^ s := by
                rw [← hL_eq_rk, hL_eq_kr]
                exact Nat.mul_le_mul_right _ hb_Icc.2
              have hsum2 : p.1 * k₁ ^ s + p.2 * r₁ ^ s = (r ^ s * k₁ ^ s) * 2 := by
                simpa [m, hL_eq_rk] using hq
              have heq1' : p.1 * k₁ ^ s = r ^ s * k₁ ^ s := by linarith
              exact Nat.mul_right_cancel (pow_pos hk₁_pos s) heq1'
            have hp2_eq : p.2 = k ^ s := by
              have h1' : p.1 * k₁ ^ s ≤ k ^ s * r₁ ^ s := by
                rw [← hL_eq_kr, hL_eq_rk]
                exact Nat.mul_le_mul_right _ ha_Icc.2
              have h2' : p.2 * r₁ ^ s ≤ k ^ s * r₁ ^ s := Nat.mul_le_mul_right _ hb_Icc.2
              have hsum2 : p.1 * k₁ ^ s + p.2 * r₁ ^ s = (k ^ s * r₁ ^ s) * 2 := by
                simpa [m, hL_eq_kr] using hq
              have heq2' : p.2 * r₁ ^ s = k ^ s * r₁ ^ s := by linarith
              exact Nat.mul_right_cancel (pow_pos hr₁_pos s) heq2'
            have hgcd_r : Nat.genGcd s (r ^ s) (r ^ s) = 1 := hp1_eq ▸ (Finset.mem_filter.mp ha).2
            have hgcd_k : Nat.genGcd s (k ^ s) (k ^ s) = 1 := hp2_eq ▸ (Finset.mem_filter.mp hb).2
            rw [Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_self] at hgcd_r hgcd_k
            rw [hgcd_r, hgcd_k] at hrk_ge2
            omega
          · omega
        subst hq1
        rw [mul_one] at hq
        apply hnot
        dsimp only [isDiag]
        have hmul_g := congrArg (g ^ s * ·) hq
        dsimp only [m] at hmul_g
        rw [mul_add, hL_mul] at hmul_g
        have h1 : g ^ s * (p.1 * k₁ ^ s) = p.1 * k ^ s := by
          rw [← hgk₁, mul_pow]; ring
        have h2 : g ^ s * (p.2 * r₁ ^ s) = p.2 * r ^ s := by
          rw [← hgr₁, mul_pow]; ring
        linarith
      have ht_pos : 1 ≤ t p := Nat.pos_of_ne_zero (fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0))
      have ht_lt : t p < L := Nat.mod_lt _ hL_pos
      exact Finset.mem_Icc.mpr ⟨ht_pos, by omega⟩
    have hterm_bound : ∀ p ∈ P.filter (fun p ↦ ¬isDiag p),
        ‖CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N,
            CircleMethod.stdExp ((n : ℝ) *
              ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)))‖ ≤
          (L : ℝ) * ((t p : ℝ)⁻¹ + ((L - t p : ℕ) : ℝ)⁻¹) := by
      intro p hp
      rw [norm_mul, CircleMethod.norm_stdExp, one_mul, hα_eq p]
      have htIcc := Finset.mem_Icc.mp (ht_mem p hp)
      have ht_lt : t p < L := by omega
      have hdiv_decomp : (m p : ℝ) / (L : ℝ) =
          (((m p / L : ℕ) : ℤ) : ℝ) + (t p : ℝ) / (L : ℝ) := by
        have hmod : (m p : ℝ) = (L : ℝ) * ((m p / L : ℕ) : ℝ) + (t p : ℝ) := by
          exact_mod_cast (Nat.div_add_mod (m p) L).symm
        rw [hmod, Int.cast_natCast]
        field_simp [Nat.cast_ne_zero.mpr hL_pos.ne']
      have hdist_eq : Real.distInt ((m p : ℝ) / (L : ℝ)) = Real.distInt ((t p : ℝ) / (L : ℝ)) := by
        rw [hdiv_decomp, add_comm, Real.distInt_add_intCast]
      have hdist_ge := distInt_nat_div_ge htIcc.1 ht_lt
      have hdist_pos : 0 < Real.distInt ((m p : ℝ) / (L : ℝ)) := by
        rw [hdist_eq]
        have hmin_pos : 0 < min (t p : ℝ) ((L - t p : ℕ) : ℝ) / (L : ℝ) :=
          div_pos (lt_min (Nat.cast_pos.mpr htIcc.1) (Nat.cast_pos.mpr (by omega)))
            (Nat.cast_pos.mpr hL_pos)
        linarith
      have hIoc : ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((n : ℝ) * ((m p : ℝ) / (L : ℝ))) =
          ∑ z ∈ Finset.Ioc (0 : ℤ) (N : ℤ),
            CircleMethod.stdExp ((z : ℝ) * ((m p : ℝ) / (L : ℝ))) := by
        refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
        · exact fun _ _ _ _ heq ↦ Int.ofNat.inj heq
        · intro z hz
          rw [Set.mem_image]
          rw [Finset.mem_coe, Finset.mem_Ioc] at hz
          exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            Int.toNat_of_nonneg (by omega)⟩
        · intro _ _; simp
      rw [hIoc]
      have hcap := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg N)
        ((m p : ℝ) / (L : ℝ))
      rw [sub_zero, Real.expSumCap_of_distInt_pos hdist_pos] at hcap
      have hinv_le : (Real.distInt ((m p : ℝ) / (L : ℝ)))⁻¹ ≤
          (L : ℝ) * ((t p : ℝ)⁻¹ + ((L - t p : ℕ) : ℝ)⁻¹) := by
        rw [hdist_eq]
        have h1 : (Real.distInt ((t p : ℝ) / (L : ℝ)))⁻¹ ≤
            (min (t p : ℝ) ((L - t p : ℕ) : ℝ) / (L : ℝ))⁻¹ :=
          inv_anti₀ (div_pos (lt_min (Nat.cast_pos.mpr htIcc.1)
            (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr hL_pos)) hdist_ge
        rw [inv_div, div_eq_mul_inv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (inv_min_le_inv_add_inv (Nat.cast_pos.mpr htIcc.1) (Nat.cast_pos.mpr (by omega)))
          (Nat.cast_nonneg L))
      exact hcap.trans ((min_le_right _ _).trans hinv_le)
    have hfiber_card : ∀ u ∈ Finset.Icc 1 (L - 1),
        ((P.filter (fun p ↦ ¬isDiag p)).filter (fun p ↦ t p = u)).card ≤ g ^ s := by
      intro u _
      have hsub : (P.filter (fun p ↦ ¬isDiag p)).filter (fun p ↦ t p = u) ⊆
          ((Finset.Icc 1 (g ^ s * r₁ ^ s)) ×ˢ (Finset.Icc 1 (g ^ s * k₁ ^ s))).filter
            (fun p : ℕ × ℕ ↦ (p.1 * k₁ ^ s + p.2 * r₁ ^ s) % (g ^ s * r₁ ^ s * k₁ ^ s) = u) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter] at hp
        rcases Finset.mem_product.mp hp.1.1 with ⟨ha, hb⟩
        have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have hb_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨⟨⟨ha_Icc.1, ?_⟩, ⟨hb_Icc.1, ?_⟩⟩, hp.2⟩
        · have : r ^ s = g ^ s * r₁ ^ s := by rw [← mul_pow, hgr₁]
          omega
        · have : k ^ s = g ^ s * k₁ ^ s := by rw [← mul_pow, hgk₁]
          omega
      exact (Finset.card_le_card hsub).trans (fiber_card_le hg_pos hr₁_pos hk₁_pos hcop₁)
    have hgamma_lt : Real.eulerMascheroniConstant < 1 := by
      have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1
      simpa [Real.eulerMascheroniSeq'] using h
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
      have h2le : (2 : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by exact_mod_cast hrk_ge2
      exact hlog2.le.trans (Real.log_le_log zero_lt_two h2le)
    have hharm_bound :
        ∑ u ∈ Finset.Icc 1 (L - 1), ((u : ℝ)⁻¹ + ((L - u : ℕ) : ℝ)⁻¹) ≤
          8 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by
      have hsymm :
          ∑ u ∈ Finset.Icc 1 (L - 1), (((L - u : ℕ) : ℝ))⁻¹ =
            ∑ u ∈ Finset.Icc 1 (L - 1), ((u : ℝ))⁻¹ := by
        refine Finset.sum_bij (fun u _ ↦ L - u) ?_ ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
        · intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_Icc] at hu₁ hu₂; omega
        · intro v hv; rw [Finset.mem_Icc] at hv
          exact ⟨L - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have hL_le_rk : L - 1 ≤ r ^ s * k ^ s := by
        have hgs1 : 1 ≤ g ^ s := Nat.one_le_pow s g hg_pos
        have hL_le : L ≤ g ^ s * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hsub_harm :
          ∑ u ∈ Finset.Icc 1 (L - 1), ((u : ℝ))⁻¹ ≤
            ∑ u ∈ Finset.Icc 1 (r ^ s * k ^ s), ((u : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hL_le_rk)
          fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
      have hhb := (harmonic_Icc_sub_log_sub_eulerMascheroni_bounds (N := r ^ s * k ^ s)
        (by omega)).2
      have hharm_rk :
          ∑ u ∈ Finset.Icc 1 (r ^ s * k ^ s), ((u : ℝ))⁻¹ ≤
            Real.log ((r ^ s * k ^ s : ℕ) : ℝ) + Real.eulerMascheroniConstant +
              (((r ^ s * k ^ s : ℕ) : ℝ))⁻¹ := by
        linarith [hhb]
      have hinv_rk : (((r ^ s * k ^ s : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
        have h2le : (2 : ℝ) ≤ ((r ^ s * k ^ s : ℕ) : ℝ) := by exact_mod_cast hrk_ge2
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le zero_lt_two h2le
      rw [Finset.sum_add_distrib, hsymm, ← two_mul]
      calc 2 * ∑ u ∈ Finset.Icc 1 (L - 1), ((u : ℝ))⁻¹
          ≤ 2 * ∑ u ∈ Finset.Icc 1 (r ^ s * k ^ s), ((u : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hsub_harm zero_le_two
        _ ≤ 2 * (Real.log ((r ^ s * k ^ s : ℕ) : ℝ) + Real.eulerMascheroniConstant +
              (((r ^ s * k ^ s : ℕ) : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hharm_rk zero_le_two
        _ ≤ 8 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by linarith
    calc ‖∑ p ∈ P.filter (fun p ↦ ¬isDiag p),
            CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N,
                CircleMethod.stdExp ((n : ℝ) *
                  ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)))‖
        ≤ ∑ p ∈ P.filter (fun p ↦ ¬isDiag p),
            ‖CircleMethod.stdExp ((h : ℝ) * (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N,
                CircleMethod.stdExp ((n : ℝ) *
                  ((p.1 : ℝ) / ((r ^ s : ℕ) : ℝ) + (p.2 : ℝ) / ((k ^ s : ℕ) : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ P.filter (fun p ↦ ¬isDiag p),
            (L : ℝ) * ((t p : ℝ)⁻¹ + ((L - t p : ℕ) : ℝ)⁻¹) :=
          Finset.sum_le_sum hterm_bound
      _ = ∑ u ∈ Finset.Icc 1 (L - 1),
            ∑ _p ∈ (P.filter (fun p ↦ ¬isDiag p)).filter (fun p ↦ t p = u),
              (L : ℝ) * ((u : ℝ)⁻¹ + ((L - u : ℕ) : ℝ)⁻¹) := by
          rw [← Finset.sum_fiberwise_of_maps_to ht_mem
            (fun p : ℕ × ℕ ↦ (L : ℝ) * ((t p : ℝ)⁻¹ + ((L - t p : ℕ) : ℝ)⁻¹))]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ u ∈ Finset.Icc 1 (L - 1),
            ((g ^ s : ℕ) : ℝ) * ((L : ℝ) * ((u : ℝ)⁻¹ + ((L - u : ℕ) : ℝ)⁻¹)) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hterm_nonneg : 0 ≤ (L : ℝ) * ((u : ℝ)⁻¹ + ((L - u : ℕ) : ℝ)⁻¹) := by positivity
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfiber_card u hu)) hterm_nonneg
      _ = ((r ^ s * k ^ s : ℕ) : ℝ) *
            ∑ u ∈ Finset.Icc 1 (L - 1), ((u : ℝ)⁻¹ + ((L - u : ℕ) : ℝ)⁻¹) := by
          have hgsL : ((g ^ s : ℕ) : ℝ) * (L : ℝ) = ((r ^ s * k ^ s : ℕ) : ℝ) := by
            exact_mod_cast hL_mul
          rw [← Finset.mul_sum, ← hgsL]
          simp [Finset.mul_sum, mul_assoc]
      _ ≤ ((r ^ s * k ^ s : ℕ) : ℝ) * (8 * Real.log ((r ^ s * k ^ s : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm_bound (Nat.cast_nonneg _)
      _ = 8 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ) := by ring

end Lemma32

end Papers.arxiv_2411_11890
