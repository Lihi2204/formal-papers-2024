module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_03552.MainCondition

/-!
# Classification of Enumerable Polynomials in $\mathbb{Z}[X]$

This module completes Sections 2 and 3 of Anton Shakov, *Polynomials in $\mathbf{Z}[x]$ whose
divisors are enumerated by $SL_2(\mathbf{N}_0)$* (`arXiv:2405.03552v1`), establishing Carl
Schildkraut's degree and leading-coefficient bound, the lower degree bound
`$\deg(f) \ge 2$`, primality of `$|f(1)|, |f(2)|, |f(|f(1)|)|$`, the
monic quadratic classification, and the main classification theorem identifying
`$\{\phi_0, \phi_1, \psi_2, \phi_3\}$` and `$\Phi_0, \Phi_1, \Psi_2, \Phi_3$`.

## Main declarations

* **Degree bounds and primality**:
  `carl_degree_and_lc_of_pos`, `natDegree_le_two_and_natAbs_leadingCoeff_of_isEnumerable`,
  `two_le_natDegree_of_isEnumerable`, `IsEnumerable.natAbs_eval_one_prime`,
  `IsEnumerable.natAbs_eval_two_prime`, `IsEnumerable.natAbs_eval_natAbs_eval_one_prime`,
  `IsEnumerable.natAbs_eval_primes`.
* **Monic quadratic and main classification**:
  `isEnumerable_phiPoly_zero`, `isEnumerable_phiPoly_one`, `isEnumerable_psiPoly_two`,
  `isEnumerable_phiPoly_three`, `isEnumerable_monic_deg_two_iff`,
  `FHatDiv_phiPoly_zero`, `FHatDiv_phiPoly_one`, `FHatDiv_psiPoly_two`, `FHatDiv_phiPoly_three`,
  `bijective_PhiMap_zero`, `bijective_PhiMap_one`, `bijective_PsiMap_two`, `bijective_PhiMap_three`,
  `classification_of_isEnumerable`, `isEnumerable_iff_mem_eight`.

## Source correspondence

* Section 2: `\label{f(1), f(2) prime}`
  (`IsEnumerable.natAbs_eval_one_prime`, `IsEnumerable.natAbs_eval_two_prime`,
  `IsEnumerable.natAbs_eval_natAbs_eval_one_prime`, `IsEnumerable.natAbs_eval_primes`),
  `\label{main}` (`classification_of_isEnumerable`, `FHatDiv_phiPoly_zero`, `FHatDiv_phiPoly_one`,
  `FHatDiv_psiPoly_two`, `FHatDiv_phiPoly_three`).
* Section 3: `$\deg(f) \ge 2$`
  (`two_le_natDegree_of_isEnumerable`), monic quadratic classification
  (`isEnumerable_monic_deg_two_iff`), and `\label{carlslemma}`
  (`natDegree_le_two_and_natAbs_leadingCoeff_of_isEnumerable`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section DegreeBoundsAndPrimality

private theorem exists_forall_eval_gt_of_leadingCoeff_pos {p : ℤ[X]}
    (hdeg : 0 < p.natDegree) (hlc : 0 < p.leadingCoeff) (B : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < p.eval (n : ℤ) := by
  let d := p.natDegree
  let S : ℤ := ∑ i ∈ Finset.range d, |p.coeff i|
  refine ⟨(max (S + |B| + 1) 1).toNat, fun n hn ↦ ?_⟩
  have hn_ge : max (S + |B| + 1) 1 ≤ (n : ℤ) := by omega
  have hn1 : (1 : ℤ) ≤ n := le_trans (le_max_right _ _) hn_ge
  have hnS : S + |B| + 1 ≤ (n : ℤ) := le_trans (le_max_left _ _) hn_ge
  have heval : p.eval (n : ℤ) =
      p.leadingCoeff * (n : ℤ) ^ d + ∑ i ∈ Finset.range d, p.coeff i * (n : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.leadingCoeff]
  have hpow_le : ∀ i ∈ Finset.range d, (n : ℤ) ^ i ≤ (n : ℤ) ^ (d - 1) := fun i hi ↦
    pow_le_pow_right₀ hn1 (by rw [Finset.mem_range] at hi; omega)
  have hsum_ge : -(S * (n : ℤ) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, p.coeff i * (n : ℤ) ^ i := by
    rw [show -(S * (n : ℤ) ^ (d - 1)) = ∑ i ∈ Finset.range d, -(|p.coeff i| * (n : ℤ) ^ (d - 1))
      by rw [Finset.sum_neg_distrib, ← Finset.sum_mul]]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have h1 : -|p.coeff i| ≤ p.coeff i := neg_abs_le _
    have h2 : 0 ≤ (n : ℤ) ^ i := pow_nonneg (by omega) i
    have h3 : |p.coeff i| * (n : ℤ) ^ i ≤ |p.coeff i| * (n : ℤ) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left (hpow_le i hi) (abs_nonneg _)
    have h4 : -|p.coeff i| * (n : ℤ) ^ i ≤ p.coeff i * (n : ℤ) ^ i :=
      mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hd_eq : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_pos : (1 : ℤ) ≤ (n : ℤ) ^ (d - 1) := one_le_pow₀ hn1
  have h1 : (n : ℤ) * (n : ℤ) ^ (d - 1) ≤ p.leadingCoeff * (n : ℤ) ^ d := by
    rw [hd_eq]
    exact le_mul_of_one_le_left (by positivity) (by omega : (1 : ℤ) ≤ p.leadingCoeff)
  have h2 : (S + |B| + 1) * (n : ℤ) ^ (d - 1) ≤ (n : ℤ) * (n : ℤ) ^ (d - 1) :=
    mul_le_mul_of_nonneg_right hnS (by positivity)
  have h3 : B ≤ |B| := le_abs_self B
  have h4 : |B| + 1 ≤ (|B| + 1) * (n : ℤ) ^ (d - 1) :=
    le_mul_of_one_le_right (by positivity) hpow_pos
  linarith

private lemma natDegree_and_lc_of_top_coeff {P : ℤ[X]} {d : ℕ}
    (hc : 0 < P.coeff d) (hhi : ∀ k : ℕ, d < k → P.coeff k = 0) :
    P.natDegree = d ∧ 0 < P.leadingCoeff := by
  have hdeg : P.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hhi) (le_natDegree_of_ne_zero (by omega))
  exact ⟨hdeg, by rw [leadingCoeff, hdeg]; exact hc⟩

/-- **Carl's Lemma** (positive leading coefficient form): if `g : ℤ[X]` is
enumerable with `0 < g.leadingCoeff`, then `g.natDegree ≤ 2`, and `g.natDegree = 2 →
g.leadingCoeff = 1`. -/
theorem carl_degree_and_lc_of_pos {g : ℤ[X]} (hg : IsEnumerable g)
    (hlc : 0 < g.leadingCoeff) :
    g.natDegree ≤ 2 ∧ (g.natDegree = 2 → g.leadingCoeff = 1) := by
  by_contra hbad
  have hcases : 3 ≤ g.natDegree ∨ (g.natDegree = 2 ∧ 2 ≤ g.leadingCoeff) := by omega
  set d := g.natDegree
  have hd2 : 2 ≤ d := by omega
  let P : ℤ[X] := C 2 * g - C 3 * X ^ 2
  have hP : P.natDegree = d ∧ 0 < P.leadingCoeff := by
    refine natDegree_and_lc_of_top_coeff ?_ fun k hk ↦ ?_
    · have hgd : g.coeff d = g.leadingCoeff := rfl
      rcases hcases with hd3 | ⟨hd_eq, hlc2⟩
      · simp [P, hgd, coeff_X_pow, show d ≠ 2 by omega]; omega
      · rw [hd_eq] at hgd ⊢; simp [P, hgd, coeff_X_pow]; omega
    · have hg0 : g.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hk
      simp [P, hg0, coeff_X_pow, show k ≠ 2 by omega]
  let Q : ℤ[X] := (g.comp (-X)) ^ 2 - C 10 * X ^ 2
  have hQ : Q.natDegree = 2 * d ∧ 0 < Q.leadingCoeff := by
    have hcomp_deg : (g.comp (-X)).natDegree = d := by
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
    have hcomp_ne : g.comp (-X) ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hcomp_deg; omega
    have hsq_deg : ((g.comp (-X)) ^ 2).natDegree = 2 * d := by
      rw [natDegree_pow' (by exact pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hcomp_ne)), hcomp_deg]
    have hsq_lc : 0 < ((g.comp (-X)) ^ 2).leadingCoeff := by
      rw [leadingCoeff_pow]
      exact pow_pos (lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hcomp_ne)))) 1 |>.trans_eq (pow_one _)
    refine natDegree_and_lc_of_top_coeff ?_ fun k hk ↦ ?_
    · have htop : ((g.comp (-X)) ^ 2).coeff (2 * d) = ((g.comp (-X)) ^ 2).leadingCoeff := by
        rw [leadingCoeff, hsq_deg]
      simp only [Q, coeff_sub, coeff_C_mul, coeff_X_pow, htop,
        ite_eq_right (show 2 * d ≠ 2 by omega), mul_zero, sub_zero]
      exact hsq_lc
    · have h0 : ((g.comp (-X)) ^ 2).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Q, h0, coeff_X_pow, show k ≠ 2 by omega]
  obtain ⟨N₁, hN₁⟩ := exists_forall_eval_gt_of_leadingCoeff_pos (by omega : 0 < P.natDegree) hP.2 0
  obtain ⟨N₂, hN₂⟩ := exists_forall_eval_gt_of_leadingCoeff_pos (by omega : 0 < Q.natDegree) hQ.2 0
  set a : ℕ := max (max N₁ N₂) 1
  have ha1 : 1 ≤ a := le_max_right (max N₁ N₂) 1
  have haN₁ : N₁ ≤ a := le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 1)
  have haN₂ : N₂ ≤ a := le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 1)
  have hQa : 0 < Q.eval (a : ℤ) := hN₂ a haN₂
  set m : ℕ := (g.eval (-(a : ℤ))).natAbs
  have hm_gt : 3 * a < m := by
    have hQe : Q.eval (a : ℤ) = ((m : ℤ)) ^ 2 - 10 * (a : ℤ) ^ 2 := by simp [Q, m]
    zify; nlinarith
  set n₀ : ℕ := m - a
  have hn₀_gt : 2 * a < n₀ := by omega
  have hPa : 0 < P.eval (n₀ : ℤ) := hN₁ n₀ (by omega)
  have hPe : P.eval (n₀ : ℤ) = 2 * g.eval (n₀ : ℤ) - 3 * (n₀ : ℤ) ^ 2 := by simp [P]
  have hmem : (m, n₀) ∈ divisorPairs g := by
    rw [mem_divisorPairs_iff]
    have hdiff : (m : ℤ) ∣ g.eval (n₀ : ℤ) - g.eval (-(a : ℤ)) := by
      have heq : (n₀ : ℤ) - (-(a : ℤ)) = (m : ℤ) := by omega
      simpa [heq] using sub_dvd_eval_sub (n₀ : ℤ) (-(a : ℤ)) g
    simpa using dvd_add hdiff (Int.natCast_dvd.mpr (dvd_refl (g.eval (-(a : ℤ))).natAbs))
  have hne : (m, n₀) ≠ (1, 0) := fun h ↦ by have := congrArg Prod.snd h; omega
  have hmin := (divisor_pair_bounds_of_isEnumerable hg hmem hne).1
  set q : ℕ := (g.eval (n₀ : ℤ)).natAbs / m
  have hmul_eq : m * q = (g.eval (n₀ : ℤ)).natAbs := by
    simpa [cBar_mk, q] using mul_cBar_fst_eq hmem
  have hg_pos : 0 < g.eval (n₀ : ℤ) := by nlinarith
  have habs_eq : ((g.eval (n₀ : ℤ)).natAbs : ℤ) = g.eval (n₀ : ℤ) := Int.natAbs_of_nonneg hg_pos.le
  have hmn : (m : ℤ) = (n₀ : ℤ) + (a : ℤ) := by omega
  have h2a : 2 * (a : ℤ) < (n₀ : ℤ) := by exact_mod_cast hn₀_gt
  have hmul_z : (m : ℤ) * (q : ℤ) = ((g.eval (n₀ : ℤ)).natAbs : ℤ) := by exact_mod_cast hmul_eq
  have hq_gt : n₀ < q := by zify; nlinarith
  omega

/-- **Carl's Lemma**: every enumerable polynomial `f : ℤ[X]` has
`f.natDegree ≤ 2`, and if `f.natDegree = 2` then `f.leadingCoeff.natAbs = 1`. -/
theorem natDegree_le_two_and_natAbs_leadingCoeff_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f) :
    f.natDegree ≤ 2 ∧ (f.natDegree = 2 → f.leadingCoeff.natAbs = 1) := by
  by_cases hlc : 0 < f.leadingCoeff
  · obtain ⟨hd, hm⟩ := carl_degree_and_lc_of_pos hf hlc
    exact ⟨hd, fun h2 ↦ by rw [hm h2]; rfl⟩
  · have hf_ne : f ≠ 0 := fun h0 ↦ hf.eval_ne_zero 0 (by simp [h0])
    have hneg_lc : 0 < (-f).leadingCoeff := by
      have := leadingCoeff_ne_zero.mpr hf_ne; rw [leadingCoeff_neg]; omega
    obtain ⟨hd, hm⟩ := carl_degree_and_lc_of_pos ((isEnumerable_neg_iff f).mpr hf) hneg_lc
    rw [natDegree_neg] at hd hm
    exact ⟨hd, fun h2 ↦ by
      have h1 := hm h2; rw [leadingCoeff_neg] at h1
      have : f.leadingCoeff = -1 := by omega
      rw [this]; rfl⟩

/-- Every enumerable polynomial `f : ℤ[X]` satisfies `2 ≤ f.natDegree`. -/
theorem two_le_natDegree_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f) :
    2 ≤ f.natDegree := by
  suffices ∀ g : ℤ[X], IsEnumerable g → 0 < g.leadingCoeff → 2 ≤ g.natDegree by
    by_cases hlc : 0 < f.leadingCoeff
    · exact this f hf hlc
    · have hf_ne : f ≠ 0 := fun h0 ↦ hf.eval_ne_zero 0 (by simp [h0])
      have hneg_lc : 0 < (-f).leadingCoeff := by
        have := leadingCoeff_ne_zero.mpr hf_ne; rw [leadingCoeff_neg]; omega
      simpa using this (-f) ((isEnumerable_neg_iff f).mpr hf) hneg_lc
  intro g hg hlc
  obtain ⟨hdeg_le, _⟩ := carl_degree_and_lc_of_pos hg hlc
  have heval : ∀ x : ℤ, g.eval x = g.coeff 0 + g.coeff 1 * x + g.coeff 2 * x ^ 2 := fun x ↦ by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hdeg_le (by decide : 2 < 3))]
    simp [Finset.sum_range_succ]
  have hc0_sq : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := by
    have h0 := hg.natAbs_eval_zero
    rw [heval 0] at h0; simpa using Int.natAbs_eq_iff.mp h0
  by_contra hlt2
  rcases (show g.natDegree = 0 ∨ g.natDegree = 1 by omega) with hd0 | hd1
  · have hc1 : g.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc2 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 := lt_natAbs_eval_of_pos hg le_rfl
    have h0 := hg.natAbs_eval_zero
    rw [Nat.cast_one, heval 1, hc1, hc2] at h1
    rw [heval 0] at h0
    simp at h1 h0; omega
  · have hc2 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1_pos : 1 ≤ g.coeff 1 := by
      have : g.leadingCoeff = g.coeff 1 := by rw [leadingCoeff, hd1]
      omega
    set a : ℕ := (g.coeff 1).toNat
    have ha_cast : (a : ℤ) = g.coeff 1 := Int.toNat_of_nonneg (by omega)
    have ha1 : 1 ≤ a := by omega
    rcases hc0_sq with hc0 | hc0
    · set n := a + 2
      have hev : g.eval (n : ℤ) = (((a + 1) * (a + 1) : ℕ) : ℤ) := by
        rw [heval, hc0, hc2, ← ha_cast]; push_cast [n]; ring
      have hmem : (a + 1, n) ∈ divisorPairs g :=
        mem_divisorPairs_iff.mpr ⟨a + 1, by rw [hev]; push_cast; ring⟩
      have hlt := (divisor_pair_bounds_of_isEnumerable hg hmem (by simp [n])).2
      rw [hev, Int.natAbs_natCast, Nat.mul_div_right _ (by omega)] at hlt; omega
    · rcases eq_or_lt_of_le ha1 with ha_eq1 | ha_gt1
      · exact hg.eval_ne_zero 1 (by rw [Nat.cast_one, heval, hc0, hc2, ← ha_cast, ← ha_eq1]; ring)
      · set n := a ^ 3
        have hn_ge : 8 ≤ n := by have := Nat.pow_le_pow_left ha_gt1 3; omega
        have hsub : 1 ≤ a ^ 2 := by nlinarith
        have hev : g.eval (n : ℤ) = (((a ^ 2 + 1) * (a ^ 2 - 1) : ℕ) : ℤ) := by
          rw [heval, hc0, hc2, ← ha_cast]; zify [hsub, n]; ring
        have hmem : (a ^ 2 + 1, n) ∈ divisorPairs g :=
          mem_divisorPairs_iff.mpr ⟨a ^ 2 - 1, by rw [hev]; zify [hsub]⟩
        have hlt := (divisor_pair_bounds_of_isEnumerable hg hmem
          (by intro h; simp [n] at h; omega)).2
        rw [hev, Int.natAbs_natCast, Nat.mul_div_right _ (by positivity)] at hlt
        have : a ^ 2 + 1 < a ^ 3 := by nlinarith
        omega

/-- For any enumerable polynomial `f` and any `k ≥ 1`, `|f(1)| ≤ |f(k)|`. -/
theorem eval_one_le_eval_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f)
    {k : ℕ} (hk : 1 ≤ k) : (f.eval 1).natAbs ≤ (f.eval (k : ℤ)).natAbs := by
  suffices hmain : ∀ g : ℤ[X], IsEnumerable g → 0 < g.leadingCoeff →
      (g.eval 1).natAbs ≤ (g.eval (k : ℤ)).natAbs by
    by_cases hlc : 0 < f.leadingCoeff
    · exact hmain f hf hlc
    · have hf_ne_poly : f ≠ 0 := fun h0 ↦ hf.eval_ne_zero 0 (by simp [h0])
      have hneg_lc : 0 < (-f).leadingCoeff := by
        have := leadingCoeff_ne_zero.mpr hf_ne_poly; rw [leadingCoeff_neg]; omega
      simpa using hmain (-f) ((isEnumerable_neg_iff f).mpr hf) hneg_lc
  intro g hg hlc
  obtain ⟨hdeg_le, hmonic⟩ := carl_degree_and_lc_of_pos hg hlc
  have hdeg_ge := two_le_natDegree_of_isEnumerable hg
  have hdeg2 : g.natDegree = 2 := by omega
  have heval : ∀ x : ℤ, g.eval x = g.coeff 0 + g.coeff 1 * x + g.coeff 2 * x ^ 2 := fun x ↦ by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hdeg_le (by decide : 2 < 3))]
    simp [Finset.sum_range_succ]
  have hc0_sq : g.coeff 0 = 1 ∨ g.coeff 0 = -1 := by
    have h0 := hg.natAbs_eval_zero
    rw [heval 0] at h0; simpa using Int.natAbs_eq_iff.mp h0
  have hc2 : g.coeff 2 = 1 := by rw [← hdeg2]; exact hmonic hdeg2
  set b : ℤ := g.coeff 1
  set c₀ : ℤ := g.coeff 0
  have hb_nonneg : 0 ≤ b := by
    by_contra hb_neg
    set β : ℕ := (-b).toNat
    have hβ1 : 1 ≤ β := by omega
    have hβ_cast : (β : ℤ) = -b := Int.toNat_of_nonneg (by omega)
    have hevβ : g.eval (β : ℤ) = c₀ := by rw [heval, hc2, hβ_cast]; ring
    have hlt := lt_natAbs_eval_of_pos hg hβ1
    rw [hevβ] at hlt
    rcases hc0_sq with hc | hc <;> (simp [c₀, hc] at hlt; omega)
  have hev1 : g.eval 1 = c₀ + b + 1 := by rw [heval, hc2]; ring
  have hevk : g.eval (k : ℤ) = c₀ + b * (k : ℤ) + (k : ℤ) ^ 2 := by rw [heval, hc2]; ring
  have hg1_nonneg : 0 ≤ g.eval 1 := by rcases hc0_sq with hc | hc <;> linarith [hev1]
  have hgk_ge : g.eval 1 ≤ g.eval (k : ℤ) := by
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  zify
  rw [abs_of_nonneg hg1_nonneg, abs_of_nonneg (le_trans hg1_nonneg hgk_ge)]
  exact hgk_ge

/-- On the interior semigroup $SL_2(\mathbb{N})$, the second coordinate of `FHat f` for an
enumerable polynomial `f` is at least `(f.eval 1).natAbs + 1`. -/
theorem IsEnumerable.interior_FHat_snd_ge {f : ℤ[X]} (hf : IsEnumerable f)
    {A : SpecialLinearNat} (hA : IsInterior A) :
    (f.eval 1).natAbs + 1 ≤ (FHat f A).2 := by
  have hf_ne := hf.eval_ne_zero
  have hf0 := hf.natAbs_eval_zero
  suffices ∀ w : FreeMonoid Bool, IsInterior (freeMonoidEquiv w) →
      (f.eval 1).natAbs + 1 ≤ (FHat f (freeMonoidEquiv w)).2 by
    simpa using this (freeMonoidEquiv.symm A) (by simpa using hA)
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => intro h1; exact False.elim (((isInterior_iff_ne_pow _).mp h1).1 0 (by simp))
  | of_mul b w ih =>
    intro hint
    set B := freeMonoidEquiv w
    cases b
    · have hAB : freeMonoidEquiv (FreeMonoid.of false * w) = genS * B := by simp [B]
      rw [hAB, FHat_genS_mul, sBar_snd]
      by_cases hB : IsInterior B
      · exact le_trans (ih hB) (Nat.le_add_left _ _)
      · rw [isInterior_iff_ne_pow, not_and_or] at hB; push Not at hB
        rcases hB with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact False.elim (((isInterior_iff_ne_pow _).mp hint).1 (k + 1)
            (by rw [hAB, hk, pow_succ']))
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact False.elim (((isInterior_iff_ne_pow _).mp hint).1 1 (by simp [hAB, hk]))
          · rw [hk, FHat_genT_pow hf_ne hf0]
            have := eval_one_le_eval_of_isEnumerable hf hkpos; dsimp; omega
    · have hAB : freeMonoidEquiv (FreeMonoid.of true * w) = genT * B := by simp [B]
      rw [hAB, FHat_genT_mul, tBar_snd]
      by_cases hB : IsInterior B
      · exact le_trans (ih hB) (Nat.le_add_left _ _)
      · rw [isInterior_iff_ne_pow, not_and_or] at hB; push Not at hB
        rcases hB with ⟨k, hk⟩ | ⟨k, hk⟩
        · rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact False.elim (((isInterior_iff_ne_pow _).mp hint).2 1 (by simp [hAB, hk]))
          · rw [hk, FHat_genS_pow]
            have hle := eval_one_le_eval_of_isEnumerable hf hkpos
            dsimp; rw [Nat.div_one]; omega
        · exact False.elim (((isInterior_iff_ne_pow _).mp hint).2 (k + 1)
            (by rw [hAB, hk, pow_succ']))

/-- For any enumerable polynomial `f` and any `n` with `1 ≤ n ≤ (f.eval 1).natAbs`, the integer
value `(f.eval n).natAbs` is prime. -/
theorem IsEnumerable.natAbs_eval_prime_of_le_eval_one {f : ℤ[X]} (hf : IsEnumerable f)
    {n : ℕ} (hn1 : 1 ≤ n) (hn_le : n ≤ (f.eval 1).natAbs) :
    (f.eval (n : ℤ)).natAbs.Prime := by
  have hf_ne := hf.eval_ne_zero
  have hf0 := hf.natAbs_eval_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  rw [Nat.prime_def]
  refine ⟨by have := lt_natAbs_eval_of_pos hf hn1; omega, fun m hm_dvd ↦ ?_⟩
  obtain ⟨A, hA⟩ := hbij.2 ⟨(m, n), mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr hm_dvd)⟩
  have hFA : FHat f A = (m, n) := by simpa using congrArg Subtype.val hA
  have hnot_int : ¬ IsInterior A := fun hint ↦ by
    have hge := hf.interior_FHat_snd_ge hint
    rw [hFA] at hge; dsimp at hge; omega
  rw [isInterior_iff_ne_pow, not_and_or] at hnot_int; push Not at hnot_int
  rcases hnot_int with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [FHat_genS_pow] at hFA; exact Or.inl (congrArg Prod.fst hFA).symm
  · rw [FHat_genT_pow hf_ne hf0] at hFA
    have hk : k = n := congrArg Prod.snd hFA
    subst hk; exact Or.inr (congrArg Prod.fst hFA).symm

/-- For every enumerable polynomial `f`, `|f(1)|` is prime. -/
theorem IsEnumerable.natAbs_eval_one_prime {f : ℤ[X]} (hf : IsEnumerable f) :
    (f.eval 1).natAbs.Prime := by
  have hgt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
  rw [Nat.cast_one] at hgt
  simpa using hf.natAbs_eval_prime_of_le_eval_one (n := 1) le_rfl (by omega)

/-- For every enumerable polynomial `f`, `|f(2)|` is prime. -/
theorem IsEnumerable.natAbs_eval_two_prime {f : ℤ[X]} (hf : IsEnumerable f) :
    (f.eval 2).natAbs.Prime := by
  have hgt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
  rw [Nat.cast_one] at hgt
  simpa using hf.natAbs_eval_prime_of_le_eval_one (n := 2) (by decide) (by omega)

/-- For every enumerable polynomial `f`, `|f(|f(1)|)|` is prime. -/
theorem IsEnumerable.natAbs_eval_natAbs_eval_one_prime {f : ℤ[X]} (hf : IsEnumerable f) :
    (f.eval ((f.eval 1).natAbs : ℤ)).natAbs.Prime := by
  have hgt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
  rw [Nat.cast_one] at hgt
  exact hf.natAbs_eval_prime_of_le_eval_one (by omega) le_rfl

/-- Combined primality of `|f(1)|`, `|f(2)|`, and `|f(|f(1)|)|` for every enumerable polynomial
`f`. -/
theorem IsEnumerable.natAbs_eval_primes {f : ℤ[X]} (hf : IsEnumerable f) :
    (f.eval 1).natAbs.Prime ∧
      (f.eval 2).natAbs.Prime ∧
      (f.eval ((f.eval 1).natAbs : ℤ)).natAbs.Prime :=
  ⟨hf.natAbs_eval_one_prime, hf.natAbs_eval_two_prime, hf.natAbs_eval_natAbs_eval_one_prime⟩

end DegreeBoundsAndPrimality

section ClassificationTheorem

/-- `phiPoly 0` ($X^2 + 1$) is enumerable. -/
theorem isEnumerable_phiPoly_zero : IsEnumerable (phiPoly 0) := by
  rw [isEnumerable_iff_divisor_pair_bounds (phiPoly_nonvanishing_of_nonneg le_rfl)]
  rintro ⟨m, n⟩ hmn hne
  have hmul := mul_cBar_fst_eq hmn
  simp only [cBar_fst, eval_phiPoly, zero_mul, add_zero] at hmul ⊢
  have habs : ((n : ℤ) ^ 2 + 1).natAbs = n ^ 2 + 1 := by
    have : (n : ℤ) ^ 2 + 1 = ((n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [habs] at hmul ⊢
  constructor
  · by_contra hlt
    have h1 : n + 1 ≤ m := by omega
    have h2 : n + 1 ≤ (n ^ 2 + 1) / m := by omega
    have hprod := Nat.mul_le_mul h1 h2
    rw [hmul] at hprod
    have hn0 : n = 0 := by nlinarith
    subst hn0
    have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    exact hne (by simp [hm1])
  · by_contra hge
    have hprod := Nat.mul_le_mul (show m ≤ n by omega) (show (n ^ 2 + 1) / m ≤ n by omega)
    rw [hmul] at hprod
    nlinarith

/-- `phiPoly 1` ($X^2 + X + 1$) is enumerable. -/
theorem isEnumerable_phiPoly_one : IsEnumerable (phiPoly 1) := by
  rw [isEnumerable_iff_divisor_pair_bounds (phiPoly_nonvanishing_of_nonneg (by decide))]
  rintro ⟨m, n⟩ hmn hne
  have hmul := mul_cBar_fst_eq hmn
  simp only [cBar_fst, eval_phiPoly, one_mul] at hmul ⊢
  have habs : ((n : ℤ) ^ 2 + (n : ℤ) + 1).natAbs = n ^ 2 + n + 1 := by
    have : (n : ℤ) ^ 2 + (n : ℤ) + 1 = ((n ^ 2 + n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [habs] at hmul ⊢
  constructor
  · by_contra hlt
    have hprod := Nat.mul_le_mul (show n + 1 ≤ m by omega)
      (show n + 1 ≤ (n ^ 2 + n + 1) / m by omega)
    rw [hmul] at hprod
    have hn0 : n = 0 := by nlinarith
    subst hn0
    have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    exact hne (by simp [hm1])
  · by_contra hge
    have hprod := Nat.mul_le_mul (show m ≤ n by omega) (show (n ^ 2 + n + 1) / m ≤ n by omega)
    rw [hmul] at hprod
    nlinarith

/-- `psiPoly 2` ($X^2 + 2 X - 1$) is enumerable. -/
theorem isEnumerable_psiPoly_two : IsEnumerable (psiPoly 2) := by
  rw [isEnumerable_iff_divisor_pair_bounds (psiPoly_nonvanishing_of_pos (by decide))]
  rintro ⟨m, n⟩ hmn hne
  have hmul := mul_cBar_fst_eq hmn
  simp only [cBar_fst] at hmul ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.cast_zero, eval_psiPoly, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one] at hmul ⊢
    have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hmul
    exact False.elim (hne (by simp [hm1]))
  · have hev_pos := psiPoly_eval_pos_of_pos (show (0 : ℤ) < 2 by decide) hn_pos
    have habs : ((psiPoly 2).eval (n : ℤ)).natAbs = n ^ 2 + 2 * n - 1 := by
      zify [show 1 ≤ n ^ 2 + 2 * n by nlinarith]
      rw [abs_of_pos hev_pos, eval_psiPoly]
    rw [habs] at hmul ⊢
    have hsub1 : 1 ≤ n ^ 2 + 2 * n := by nlinarith
    constructor
    · by_contra hlt
      have hprod := Nat.mul_le_mul (show n + 1 ≤ m by omega)
        (show n + 1 ≤ (n ^ 2 + 2 * n - 1) / m by omega)
      rw [hmul] at hprod
      zify [hsub1] at hprod
      nlinarith
    · by_contra hge
      have hprod := Nat.mul_le_mul (show m ≤ n by omega)
        (show (n ^ 2 + 2 * n - 1) / m ≤ n by omega)
      rw [hmul] at hprod
      zify [hsub1] at hprod
      nlinarith

/-- `phiPoly 3` ($X^2 + 3 X + 1$) is enumerable. -/
theorem isEnumerable_phiPoly_three : IsEnumerable (phiPoly 3) := by
  rw [isEnumerable_iff_divisor_pair_bounds (phiPoly_nonvanishing_of_nonneg (by decide))]
  rintro ⟨m, n⟩ hmn hne
  have hmul := mul_cBar_fst_eq hmn
  simp only [cBar_fst, eval_phiPoly] at hmul ⊢
  have habs : ((n : ℤ) ^ 2 + 3 * (n : ℤ) + 1).natAbs = n ^ 2 + 3 * n + 1 := by
    have : (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1 = ((n ^ 2 + 3 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  rw [habs] at hmul ⊢
  constructor
  · by_contra hlt
    set q := (n ^ 2 + 3 * n + 1) / m
    have h1 : n + 1 ≤ m := by omega
    have h2 : n + 1 ≤ q := by omega
    have hlt_prod : m * q < (n + 1) * (n + 2) := by rw [hmul]; nlinarith
    have hm_eq : m = n + 1 := by
      by_contra hne_m
      have : n + 2 ≤ m := by omega
      have := Nat.mul_le_mul this h2
      nlinarith
    have hq_eq : q = n + 1 := by
      by_contra hne_q
      have : n + 2 ≤ q := by omega
      have := Nat.mul_le_mul h1 this
      nlinarith
    rw [hm_eq, hq_eq] at hmul
    have hn0 : n = 0 := by nlinarith
    subst hn0
    exact hne (by simp [hm_eq])
  · by_contra hge
    have hprod := Nat.mul_le_mul (show m ≤ n by omega)
      (show (n ^ 2 + 3 * n + 1) / m ≤ n by omega)
    rw [hmul] at hprod
    nlinarith

/-- Monic quadratic classification lemma: a monic polynomial `f : ℤ[X]` of degree `2` is enumerable
if and only if `f ∈ {phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3}`. -/
theorem isEnumerable_monic_deg_two_iff {f : ℤ[X]} (hmon : f.Monic) (hdeg : f.natDegree = 2) :
    IsEnumerable f ↔
      f = phiPoly 0 ∨ f = phiPoly 1 ∨ f = psiPoly 2 ∨ f = phiPoly 3 := by
  constructor
  · intro hf
    have hc2 : f.coeff 2 = 1 := by rw [← hdeg]; exact hmon
    have heq_poly : f = C (f.coeff 0) + C (f.coeff 1) * X + X ^ 2 := by
      ext k
      rw [coeff_add, coeff_add, coeff_C, coeff_C_mul]
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · simp [hc2, coeff_X_pow, coeff_X]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [coeff_X_pow, coeff_X]
    have hc0 : f.coeff 0 = 1 ∨ f.coeff 0 = -1 := by
      have h0 := hf.natAbs_eval_zero
      rw [← coeff_zero_eq_eval_zero] at h0
      exact Int.natAbs_eq_iff.mp h0
    set b : ℤ := f.coeff 1
    have hb_nonneg : 0 ≤ b := by
      by_contra hb_neg
      set β : ℕ := (-b).toNat
      have hβ1 : 1 ≤ β := by omega
      have hβ_cast : (β : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      have hevβ : f.eval (β : ℤ) = f.coeff 0 := by
        conv_lhs => rw [heq_poly]
        simp [b, hβ_cast]; ring
      have hlt := lt_natAbs_eval_of_pos hf hβ1
      rw [hevβ] at hlt
      rcases hc0 with hc | hc <;> (simp [hc] at hlt; omega)
    set β : ℕ := b.toNat
    have hβ_cast : (β : ℤ) = b := Int.toNat_of_nonneg hb_nonneg
    rcases hc0 with hc0_1 | hc0_neg1
    · have hf_phi : f = phiPoly (β : ℤ) := by
        conv_lhs => rw [heq_poly]
        rw [hc0_1, ← hβ_cast, phiPoly_def, map_one]
        ring
      rw [hf_phi] at hf ⊢
      rcases Nat.even_or_odd' β with ⟨k, hβk | hβk⟩
      · rw [hβk] at hf ⊢
        have hp1 := hf.natAbs_eval_one_prime
        have hev1 : ((phiPoly ((2 * k : ℕ) : ℤ)).eval 1).natAbs = 2 * (k + 1) := by
          have : (phiPoly ((2 * k : ℕ) : ℤ)).eval 1 = ((2 * (k + 1) : ℕ) : ℤ) := by
            rw [eval_phiPoly]; push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [hev1] at hp1
        have h2 := (Nat.Prime.dvd_iff_eq hp1 (by decide : 2 ≠ 1)).mp (dvd_mul_right 2 (k + 1))
        have hk0 : k = 0 := by omega
        subst hk0; exact Or.inl rfl
      · rw [hβk] at hf ⊢
        rcases k with _ | _ | k
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso
          set m₀ : ℕ := k + 2
          set n₀ : ℕ := m₀ ^ 2 - 1
          have hm₀_sq : 4 ≤ m₀ ^ 2 := by
            have hm2 : 2 ≤ m₀ := by omega
            nlinarith
          have hn₀_pos : 3 ≤ n₀ := by omega
          have hsq : n₀ ^ 2 + (2 * m₀ + 1) * n₀ + 1 = (n₀ + m₀) ^ 2 := by
            have h1 : 1 ≤ m₀ ^ 2 := by omega
            zify [h1, n₀]; ring
          have hev : (phiPoly ((2 * m₀ + 1 : ℕ) : ℤ)).eval (n₀ : ℤ) =
              (((n₀ + m₀) ^ 2 : ℕ) : ℤ) := by
            rw [eval_phiPoly, ← hsq]; push_cast; ring
          have hmem : (n₀ + m₀, n₀) ∈ divisorPairs (phiPoly ((2 * m₀ + 1 : ℕ) : ℤ)) :=
            mem_divisorPairs_iff.mpr ⟨n₀ + m₀, by rw [hev]; push_cast; ring⟩
          have hmin := (divisor_pair_bounds_of_isEnumerable hf hmem
            (by intro h; have := congrArg Prod.snd h; omega)).1
          rw [hev, Int.natAbs_natCast, sq, Nat.mul_div_right _ (by omega)] at hmin
          omega
    · have hf_psi : f = psiPoly (β : ℤ) := by
        conv_lhs => rw [heq_poly]
        rw [hc0_neg1, ← hβ_cast, psiPoly_def, map_neg, map_one]
        ring
      rw [hf_psi] at hf ⊢
      rcases hβ_cases : β with _ | _ | _ | k
      · rw [hβ_cases] at hf; exact False.elim (hf.eval_ne_zero 1 (by simp))
      · exfalso
        rw [hβ_cases] at hf
        have hlt := lt_natAbs_eval_of_pos hf (n := 1) le_rfl
        simp at hlt
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exfalso
        rw [hβ_cases] at hf
        set b₀ : ℕ := k + 3
        set n₀ : ℕ := b₀ - 1
        have hev : (psiPoly (b₀ : ℤ)).eval (n₀ : ℤ) =
            ((b₀ * (2 * b₀ - 3) : ℕ) : ℤ) := by
          rw [eval_psiPoly]
          zify [show 1 ≤ b₀ by omega, show 3 ≤ 2 * b₀ by omega, n₀]
          ring
        have hmem : (b₀, n₀) ∈ divisorPairs (psiPoly (b₀ : ℤ)) :=
          mem_divisorPairs_iff.mpr ⟨(2 * b₀ - 3 : ℕ), by rw [hev]; push_cast; rfl⟩
        have hmin := (divisor_pair_bounds_of_isEnumerable hf hmem
          (by intro h; have := congrArg Prod.fst h; omega)).1
        rw [hev, Int.natAbs_natCast, Nat.mul_div_right _ (by omega)] at hmin
        omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact isEnumerable_phiPoly_zero
    · exact isEnumerable_phiPoly_one
    · exact isEnumerable_psiPoly_two
    · exact isEnumerable_phiPoly_three

/-- Canonical identification $\hat{F}_{\phi_0} = \Phi_0$. -/
theorem FHatDiv_phiPoly_zero
    (hf : ∀ n : ℕ, (phiPoly 0).eval (n : ℤ) ≠ 0 := phiPoly_nonvanishing_of_nonneg le_rfl) :
    FHatDiv (phiPoly 0) hf = PhiMap 0 :=
  equivariantMap_eq_of_apply_one_eq (isEquivariantMap_FHatDiv hf) (isEquivariantMap_phiMap 0)
    (Subtype.ext (by rw [FHatDiv_coe, FHat_one, PhiMap_one]))

/-- Canonical identification $\hat{F}_{\phi_1} = \Phi_1$. -/
theorem FHatDiv_phiPoly_one
    (hf : ∀ n : ℕ, (phiPoly 1).eval (n : ℤ) ≠ 0 := phiPoly_nonvanishing_of_nonneg (by decide)) :
    FHatDiv (phiPoly 1) hf = PhiMap 1 :=
  equivariantMap_eq_of_apply_one_eq (isEquivariantMap_FHatDiv hf) (isEquivariantMap_phiMap 1)
    (Subtype.ext (by rw [FHatDiv_coe, FHat_one, PhiMap_one]))

/-- Canonical identification $\hat{F}_{\psi_2} = \Psi_2$. -/
theorem FHatDiv_psiPoly_two
    (hf : ∀ n : ℕ, (psiPoly 2).eval (n : ℤ) ≠ 0 := psiPoly_nonvanishing_of_pos (by decide)) :
    FHatDiv (psiPoly 2) hf = PsiMap 2 :=
  equivariantMap_eq_of_apply_one_eq (isEquivariantMap_FHatDiv hf)
    (isEquivariantMap_psiMap_of_pos (by decide))
    (Subtype.ext (by rw [FHatDiv_coe, FHat_one, PsiMap_one]))

/-- Canonical identification $\hat{F}_{\phi_3} = \Phi_3$. -/
theorem FHatDiv_phiPoly_three
    (hf : ∀ n : ℕ, (phiPoly 3).eval (n : ℤ) ≠ 0 := phiPoly_nonvanishing_of_nonneg (by decide)) :
    FHatDiv (phiPoly 3) hf = PhiMap 3 :=
  equivariantMap_eq_of_apply_one_eq (isEquivariantMap_FHatDiv hf) (isEquivariantMap_phiMap 3)
    (Subtype.ext (by rw [FHatDiv_coe, FHat_one, PhiMap_one]))

/-- Unbundled formula `FHat (phiPoly 0) A = (PhiMap 0 A : ℕ × ℕ)`. -/
@[simp, grind =]
theorem FHat_phiPoly_zero (A : SpecialLinearNat) :
    FHat (phiPoly 0) A = (PhiMap 0 A : ℕ × ℕ) := by
  simpa using congrArg Subtype.val (congrFun FHatDiv_phiPoly_zero A)

/-- Unbundled formula `FHat (phiPoly 1) A = (PhiMap 1 A : ℕ × ℕ)`. -/
@[simp, grind =]
theorem FHat_phiPoly_one (A : SpecialLinearNat) :
    FHat (phiPoly 1) A = (PhiMap 1 A : ℕ × ℕ) := by
  simpa using congrArg Subtype.val (congrFun FHatDiv_phiPoly_one A)

/-- Unbundled formula `FHat (psiPoly 2) A = (PsiMap 2 A : ℕ × ℕ)`. -/
@[simp, grind =]
theorem FHat_psiPoly_two (A : SpecialLinearNat) :
    FHat (psiPoly 2) A = (PsiMap 2 A : ℕ × ℕ) := by
  simpa using congrArg Subtype.val (congrFun FHatDiv_psiPoly_two A)

/-- Unbundled formula `FHat (phiPoly 3) A = (PhiMap 3 A : ℕ × ℕ)`. -/
@[simp, grind =]
theorem FHat_phiPoly_three (A : SpecialLinearNat) :
    FHat (phiPoly 3) A = (PhiMap 3 A : ℕ × ℕ) := by
  simpa using congrArg Subtype.val (congrFun FHatDiv_phiPoly_three A)

/-- `PhiMap 0` is bijective (`SpecialLinearNat → divisorPairs (phiPoly 0)`). -/
theorem bijective_PhiMap_zero : Function.Bijective (PhiMap 0) := by
  rw [← FHatDiv_phiPoly_zero]
  exact (isEnumerable_iff_bijective_FHatDiv _).mp isEnumerable_phiPoly_zero

/-- `PhiMap 1` is bijective (`SpecialLinearNat → divisorPairs (phiPoly 1)`). -/
theorem bijective_PhiMap_one : Function.Bijective (PhiMap 1) := by
  rw [← FHatDiv_phiPoly_one]
  exact (isEnumerable_iff_bijective_FHatDiv _).mp isEnumerable_phiPoly_one

/-- `PsiMap 2` is bijective (`SpecialLinearNat → divisorPairs (psiPoly 2)`). -/
theorem bijective_PsiMap_two : Function.Bijective (PsiMap 2) := by
  rw [← FHatDiv_psiPoly_two]
  exact (isEnumerable_iff_bijective_FHatDiv _).mp isEnumerable_psiPoly_two

/-- `PhiMap 3` is bijective (`SpecialLinearNat → divisorPairs (phiPoly 3)`). -/
theorem bijective_PhiMap_three : Function.Bijective (PhiMap 3) := by
  rw [← FHatDiv_phiPoly_three]
  exact (isEnumerable_iff_bijective_FHatDiv _).mp isEnumerable_phiPoly_three

/-- **Main Classification Theorem**: if `f : ℤ[X]` is enumerable and has positive
leading coefficient, then `f ∈ {phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3}`, with canonical maps
`FHatDiv (phiPoly 0) _ = PhiMap 0`, `FHatDiv (phiPoly 1) _ = PhiMap 1`,
`FHatDiv (psiPoly 2) _ = PsiMap 2`, and `FHatDiv (phiPoly 3) _ = PhiMap 3`. -/
theorem classification_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f) (hlc : 0 < f.leadingCoeff) :
    (f = phiPoly 0 ∨ f = phiPoly 1 ∨ f = psiPoly 2 ∨ f = phiPoly 3) ∧
      FHatDiv (phiPoly 0) (phiPoly_nonvanishing_of_nonneg le_rfl) = PhiMap 0 ∧
      FHatDiv (phiPoly 1) (phiPoly_nonvanishing_of_nonneg (by decide)) = PhiMap 1 ∧
      FHatDiv (psiPoly 2) (psiPoly_nonvanishing_of_pos (by decide)) = PsiMap 2 ∧
      FHatDiv (phiPoly 3) (phiPoly_nonvanishing_of_nonneg (by decide)) = PhiMap 3 := by
  obtain ⟨hdeg_le, hmon⟩ := carl_degree_and_lc_of_pos hf hlc
  have hdeg_ge := two_le_natDegree_of_isEnumerable hf
  have hdeg2 : f.natDegree = 2 := by omega
  have hmonic : f.Monic := hmon hdeg2
  exact ⟨(isEnumerable_monic_deg_two_iff hmonic hdeg2).mp hf,
    FHatDiv_phiPoly_zero, FHatDiv_phiPoly_one, FHatDiv_psiPoly_two, FHatDiv_phiPoly_three⟩

/-- Full two-sided classification of enumerable polynomials in `ℤ[X]` up to sign: `f` is enumerable
if and only if `f` or `-f` belongs to `{phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3}`. -/
theorem isEnumerable_iff_mem_eight (f : ℤ[X]) :
    IsEnumerable f ↔
      f ∈ ({phiPoly 0, phiPoly 1, psiPoly 2, phiPoly 3,
            -phiPoly 0, -phiPoly 1, -psiPoly 2, -phiPoly 3} : Set ℤ[X]) := by
  constructor
  · intro hf
    by_cases hlc : 0 < f.leadingCoeff
    · rcases (classification_of_isEnumerable hf hlc).1 with rfl | rfl | rfl | rfl <;> simp
    · have hf_ne : f ≠ 0 := fun h0 ↦ hf.eval_ne_zero 0 (by simp [h0])
      have hneg_lc : 0 < (-f).leadingCoeff := by
        have := leadingCoeff_ne_zero.mpr hf_ne; rw [leadingCoeff_neg]; omega
      rcases (classification_of_isEnumerable ((isEnumerable_neg_iff f).mpr hf) hneg_lc).1 with
          h | h | h | h <;>
        (have hf_eq : f = -(-f) := (neg_neg f).symm; rw [hf_eq, h]; simp)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isEnumerable_phiPoly_zero
    · exact isEnumerable_phiPoly_one
    · exact isEnumerable_psiPoly_two
    · exact isEnumerable_phiPoly_three
    · exact (isEnumerable_neg_iff _).mpr isEnumerable_phiPoly_zero
    · exact (isEnumerable_neg_iff _).mpr isEnumerable_phiPoly_one
    · exact (isEnumerable_neg_iff _).mpr isEnumerable_psiPoly_two
    · exact (isEnumerable_neg_iff _).mpr isEnumerable_phiPoly_three

end ClassificationTheorem

end Papers.arxiv_2405_03552
