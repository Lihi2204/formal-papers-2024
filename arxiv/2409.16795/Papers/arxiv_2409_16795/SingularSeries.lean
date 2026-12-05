module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.HuaPrimeBound

/-!
# Local Cubic Gauss Sum Bounds, Hua's Prime-Power Vanishing, and Major-Arc Singular Series

This module proves the fraction-reduced cubic Gauss sum bound
$\|U(q, c)\| / q \le 3 \kappa_1(q / \gcd(|c|, q))$, Hua's vanishing theorem for coprime prime-power
cubic Gauss sums $U^*(p^l, b)$, the local prime-power identity and bound
$\|W(p^l, b)\| / p^{2l} \le \kappa_w(p^l)^2$ when $p \mid w$ and $p \nmid b$, and the global
singular-series estimate $\|\mathscr{S}(a/q, w)\| \le 9 \kappa_w(q)^2$ from Section 5 of Jörg
Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_cubicGaussSum_div_le_kappaWeight_one_reduced`,
  `Papers.«arxiv-2409.16795».norm_cubicGaussSum_div_le_kappaWeight_one`: reduced and general
  fraction-reduced bounds $\|U(q, c)\| / q \le 3 \kappa_1(q / \gcd(|c|, q))$.
- `Papers.«arxiv-2409.16795».coprimeCubicGaussSum_prime_pow_eq_zero`: vanishing of $U^*(p^l, b)$
  for $p \nmid b$ when $p \ne 3, l \ge 2$ or $p = 3, l \ge 3$.
- `Papers.«arxiv-2409.16795».coprimeDiffCubeSum_prime_pow_eq`,
  `Papers.«arxiv-2409.16795».norm_coprimeDiffCubeSum_prime_pow_le`: prime-power decomposition of
  $W(p^l, b)$ and local bound $\|W(p^l, b)\| / p^{2l} \le \kappa_w(p^l)^2$.
- `Papers.«arxiv-2409.16795».norm_majorArcSingularSeries_le_kappaWeight_sq`,
  `Papers.«arxiv-2409.16795».norm_majorArcSingularSeries_le_kappaWeight_sq_nat`: major-arc singular
  series upper bound $\|\mathscr{S}(a/q, w)\| \le 9 \kappa_w(q)^2$.

## Source correspondence

- `expander-accepted-arxiv.tex` (Lemma 5.3, `\label{L310}`,
  `\eqref{332}`, `\eqref{334}`, `\eqref{338}`, lines 734–789):
  `norm_cubicGaussSum_div_le_kappaWeight_one_reduced`, `norm_cubicGaussSum_div_le_kappaWeight_one`,
  `coprimeCubicGaussSum_prime_pow_eq_zero` (Hua `\cite[Lemma 4]{H1}`),
  `coprimeDiffCubeSum_prime_pow_eq`, `norm_coprimeDiffCubeSum_prime_pow_le`,
  `norm_majorArcSingularSeries_le_kappaWeight_sq`,
  `norm_majorArcSingularSeries_le_kappaWeight_sq_nat`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset
open scoped ArithmeticFunction.Moebius

/-! ### Local cubic Gauss sum evaluations and fraction-reduced $\kappa_1$ bound -/

private lemma cubicGaussSum_prime_pow_two_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) :
    cubicGaussSum (p ^ 2) c = (p : ℂ) ∧ cubicGaussSum (p ^ 3) c = (p : ℂ) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h3c : ¬ ((p : ℤ) ∣ 3 * c) := fun hdvd ↦ (hpZ.dvd_mul.mp hdvd).elim
    (fun h3 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (Int.ofNat_dvd.mp h3))) hc
  have hdvd_y : ∀ y : ℕ, (p : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + 0 ↔ p ∣ y := fun y ↦ by
    rw [add_zero, ← Int.ofNat_dvd]
    exact ⟨fun h ↦ hpZ.dvd_of_dvd_pow ((hpZ.dvd_mul.mp h).resolve_left h3c),
      fun h ↦ dvd_mul_of_dvd_right (dvd_pow h two_ne_zero) _⟩
  refine ⟨?_, ?_⟩
  · rw [cubicGaussSum_def, huaCubicSum_step_linear hp le_rfl c 0]
    simp_rw [hdvd_y, mul_ite, mul_zero]; rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfilt : (Finset.Icc (1 : ℕ) p).filter (fun y ↦ p ∣ y) = {p} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hyp⟩, hpy⟩ ↦ Nat.le_antisymm hyp (Nat.le_of_dvd (by omega) hpy),
        fun h ↦ by subst h; exact ⟨⟨hp.one_le, le_rfl⟩, dvd_rfl⟩⟩
    rw [pow_one, hfilt, Finset.sum_singleton, Int.cast_zero, zero_mul, add_zero,
      show (((c : ℝ) * (p : ℝ) ^ 3) / ↑(p ^ (1 + 1))) =
        ((c * (p : ℤ) : ℤ) : ℝ) by push_cast; field_simp, stdExp_intCast, one_mul]
  · rw [cubicGaussSum_def, huaCubicSum_step_linear hp (by norm_num : 1 ≤ 2) c 0]
    simp_rw [hdvd_y, mul_ite, mul_zero]; rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hsum : ∑ y ∈ (Finset.Icc (1 : ℕ) (p ^ 2)).filter (fun y ↦ p ∣ y),
        stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (0 : ℝ) * (y : ℝ)) / ↑(p ^ (2 + 1))) = (p : ℂ) := by
      refine (Finset.sum_nbij' (fun y ↦ y / p) (fun w ↦ p * w) ?_ ?_ ?_ ?_ ?_).trans
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one])
      · intro y hy; rw [Finset.mem_filter, Finset.mem_Icc] at hy; obtain ⟨w, rfl⟩ := hy.2
        rw [sq] at hy; rw [Finset.mem_Icc, Nat.mul_div_cancel_left w hp.pos]
        exact ⟨by nlinarith, Nat.le_of_mul_le_mul_left hy.1.2 hp.pos⟩
      · intro w hw; rw [Finset.mem_Icc] at hw; rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hp.pos hw.1, ?_⟩, dvd_mul_right p w⟩
        rw [sq]; exact Nat.mul_le_mul_left p hw.2
      · intro y hy; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2
      · intro w _; exact Nat.mul_div_cancel_left w hp.pos
      · intro y hy; obtain ⟨w, rfl⟩ := (Finset.mem_filter.mp hy).2
        rw [zero_mul, add_zero,
          show (((c : ℝ) * ((p * w : ℕ) : ℝ) ^ 3) / ↑(p ^ (2 + 1))) =
            ((c * (w : ℤ) ^ 3 : ℤ) : ℝ) by push_cast; field_simp]
        exact stdExp_intCast _
    simp only [Int.cast_zero, zero_mul, add_zero] at hsum ⊢; rw [hsum]; ring

private lemma cubicGaussSum_twentyseven {c : ℤ} (hc : ¬ ((3 : ℤ) ∣ c)) :
    cubicGaussSum 27 c = 9 := by
  rw [cubicGaussSum_def, show (27 : ℕ) = 3 ^ (2 + 1) by norm_num,
    huaCubicSum_step_linear Nat.prime_three (by norm_num : 1 ≤ 2) c 0]
  simp only [Int.cast_zero, zero_mul, add_zero]
  have hcond : ∀ y : ℕ, ((3 : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 := fun y ↦
    ⟨c * (y : ℤ) ^ 2, by push_cast; ring⟩
  simp only [hcond, ↓reduceIte]
  rw [← Finset.sum_mul, show (3 : ℕ) ^ 2 = 3 * 3 by norm_num,
    sum_Icc_mul_split (M := 3) (N := 3) (by norm_num) _]
  have h3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hinner : ∀ u ∈ Finset.Icc (1 : ℕ) 3,
      (∑ v ∈ Finset.range 3,
        stdExp ((c : ℝ) * ((u + 3 * v : ℕ) : ℝ) ^ 3 / ↑((3 : ℕ) ^ (2 + 1)))) =
      stdExp ((c : ℝ) * (u : ℝ) ^ 3 / 27) * (if u = 3 then (3 : ℂ) else 0) := fun u hu ↦ by
    have hterm : ∀ v ∈ Finset.range 3,
        stdExp ((c : ℝ) * ((u + 3 * v : ℕ) : ℝ) ^ 3 / ↑((3 : ℕ) ^ (2 + 1))) =
        stdExp ((c : ℝ) * (u : ℝ) ^ 3 / 27) *
          stdExp (((c * (u : ℤ) ^ 2 : ℤ) : ℝ) * (v : ℝ) / (3 : ℕ)) := fun v _ ↦ by
      rw [show ((c : ℝ) * ((u + 3 * v : ℕ) : ℝ) ^ 3 / ↑((3 : ℕ) ^ (2 + 1))) =
          ((c * ((u + 3 * v : ℕ) : ℤ) ^ 3 : ℤ) : ℝ) / ↑((3 : ℕ) ^ (2 + 1)) by push_cast; ring,
        stdExp_int_div_eq_of_modeq (by positivity)
          (x := c * ((u + 3 * v : ℕ) : ℤ) ^ 3)
          (y := c * (u : ℤ) ^ 3 + c * (u : ℤ) ^ 2 * (v : ℤ) * 9)
          (Int.modEq_iff_dvd.mpr ⟨-(c * (u : ℤ) * (v : ℤ) ^ 2 + c * (v : ℤ) ^ 3), by
            push_cast; ring⟩), ← stdExp_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_range_stdExp_int_div (by norm_num : 0 < 3)]
    rw [Finset.mem_Icc] at hu
    have hdvd_iff : ((3 : ℕ) : ℤ) ∣ c * (u : ℤ) ^ 2 ↔ u = 3 := ⟨fun hdvd ↦ by
      obtain ⟨m, hm⟩ : 3 ∣ u := Int.ofNat_dvd.mp
        (h3Z.dvd_of_dvd_pow ((h3Z.dvd_mul.mp hdvd).resolve_left hc))
      omega, fun h ↦ by subst h; exact ⟨c * 3, by norm_num; ring⟩⟩
    congr 1; by_cases hu3 : u = 3
    · subst hu3; have h1 : (3 : ℤ) ∣ c * 3 ^ 2 := ⟨c * 3, by norm_num; ring⟩
      simp only [h1, ↓reduceIte, Nat.cast_ofNat]
    · have h1 : ¬ ((3 : ℤ) ∣ c * (u : ℤ) ^ 2) := fun h ↦ hu3 (hdvd_iff.mp h)
      simp only [Nat.cast_ofNat, hu3, h1, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner]; simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.Icc (1 : ℕ) 3) 3]
  simp only [Finset.mem_Icc, le_refl, and_true, Nat.one_le_ofNat, ↓reduceIte, Nat.cast_ofNat]
  rw [show (c : ℝ) * 3 ^ 3 / 27 = (c : ℝ) by ring, stdExp_intCast]; norm_num

private lemma cubicGaussSum_prime_pow_add_three {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) :
    cubicGaussSum (p ^ (l + 3)) c = (p : ℂ) ^ 2 * cubicGaussSum (p ^ l) c := by
  by_cases hp3 : p = 3
  · subst hp3
    simpa [cubicGaussSum_def] using
      (huaCubicSum_three_pow_shift_three (by omega : 4 ≤ l + 3) hc 0).trans (by norm_num)
  · simpa [cubicGaussSum_def] using
      huaCubicSum_prime_pow_shift_three hp hp3 (by omega : 4 ≤ l + 3) hc 0

private lemma norm_cubicGaussSum_prime_pow_div_le {p l : ℕ} (hp : p.Prime)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) :
    ‖cubicGaussSum (p ^ l) c‖ / ((p ^ l : ℕ) : ℝ) ≤
      (if p = 3 then (3 : ℝ) else 1) * kappaPrimePow p l 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l) with rfl | rfl | rfl | rfl | hl4
    · simp only [pow_zero, cubicGaussSum_def, huaCubicSum_def, Finset.Icc_self,
        Finset.sum_singleton, Nat.cast_one, Int.cast_zero, zero_mul, add_zero, one_pow, mul_one,
        div_one, stdExp_intCast, kappaPrimePow_def, ↓reduceIte]
      split_ifs <;> norm_num
    · rw [pow_one, cubicGaussSum_def, kappaPrimePow_def]
      simp only [one_ne_zero, hp.not_dvd_one, ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.one_mod,
        Nat.cast_zero, neg_zero, zero_sub]
      calc ‖huaCubicSum p c 0‖ / (p : ℝ)
          ≤ (2 * Real.sqrt p) / (p : ℝ) :=
            div_le_div_of_nonneg_right (norm_huaCubicSum_prime_le hp hc 0) hp_pos.le
        _ = 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
              Real.rpow_sub hp_pos, Real.rpow_one]; ring
        _ ≤ (if p = 3 then (3 : ℝ) else 1) * (2 * (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
            le_mul_of_one_le_left (by positivity) (by split_ifs <;> norm_num)
    · rw [kappaPrimePow_def]
      have hmod : ¬ ((2 : ℕ) % 3 = 1) := by decide
      simp only [OfNat.ofNat_ne_zero, hp.not_dvd_one, hmod, ↓reduceIte,
        show (2 - 1) / 3 = 0 by decide, Nat.cast_zero, neg_zero, zero_sub, Real.rpow_neg_one]
      by_cases hp3 : p = 3
      · subst hp3; simp only [↓reduceIte, Nat.cast_ofNat]
        exact (div_le_div_of_nonneg_right (norm_huaCubicSum_le (3 ^ 2) c 0)
          (by positivity)).trans (by norm_num)
      · simp only [hp3, ↓reduceIte, one_mul]
        rw [(cubicGaussSum_prime_pow_two_three hp hp3 hc).1, Complex.norm_natCast]
        push_cast; field_simp; norm_num
    · rw [kappaPrimePow_def]
      have hmod : ¬ ((3 : ℕ) % 3 = 1) := by decide
      simp only [OfNat.ofNat_ne_zero, hp.not_dvd_one, hmod, ↓reduceIte,
        show (3 - 1) / 3 = 0 by decide, Nat.cast_zero, neg_zero, zero_sub, Real.rpow_neg_one]
      by_cases hp3 : p = 3
      · subst hp3; simp only [↓reduceIte, Nat.cast_ofNat]
        exact (div_le_div_of_nonneg_right (norm_huaCubicSum_le (3 ^ 3) c 0)
          (by positivity)).trans (by norm_num)
      · simp only [hp3, ↓reduceIte, one_mul]
        rw [(cubicGaussSum_prime_pow_two_three hp hp3 hc).2, norm_pow, Complex.norm_natCast]
        push_cast; field_simp; norm_num
    · have hl3 : 1 ≤ l - 3 := by omega
      have hih := ih (l - 3) (by omega)
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      rw [show l = (l - 3) + 3 by omega, cubicGaussSum_prime_pow_add_three hp hl3 hc,
        norm_mul, norm_pow, Complex.norm_natCast,
        kappaPrimePow_add_three_of_not_dvd hp hp.not_dvd_one hl3, pow_add]
      push_cast
      have hdiv_eq : (p : ℝ) ^ 2 * ‖cubicGaussSum (p ^ (l - 3)) c‖ /
          ((p : ℝ) ^ (l - 3) * (p : ℝ) ^ 3) =
          (p : ℝ)⁻¹ * (‖cubicGaussSum (p ^ (l - 3)) c‖ / (p : ℝ) ^ (l - 3)) := by field_simp
      rw [hdiv_eq, ← mul_assoc, mul_comm (if p = 3 then (3 : ℝ) else 1) (p : ℝ)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using hih) (by positivity)

/-- Reduced-fraction cubic Gauss sum bound: for $q \ge 1$ and $c \in \mathbb{Z}$ with
$\gcd(|c|, q) = 1$, $\|U(q, c)\| / q \le 3 \kappa_1(q)$. -/
theorem norm_cubicGaussSum_div_le_kappaWeight_one_reduced {q : ℕ} (hq : 1 ≤ q) {c : ℤ}
    (hc : Nat.Coprime c.natAbs q) :
    ‖cubicGaussSum q c‖ / (q : ℝ) ≤ 3 * kappaWeight 1 q := by
  have hpr_bound : ∀ (p r : ℕ) (c₀ : ℤ), p.Prime → 1 ≤ r → Nat.Coprime c₀.natAbs (p ^ r) →
      ‖cubicGaussSum (p ^ r) c₀‖ / ((p ^ r : ℕ) : ℝ) ≤
        (if 3 ∣ p ^ r then (3 : ℝ) else 1) * kappaWeight 1 (p ^ r) := fun p r c₀ hp hr hc_pr ↦ by
    rw [kappaWeight_prime_pow 1 hp r]
    have hc_p : ¬ ((p : ℤ) ∣ c₀) := fun hdvd ↦ hp.not_dvd_one
      ((hc_pr.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))).gcd_eq_one ▸
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdvd) dvd_rfl)
    split_ifs with h3
    · have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow h3)).symm
      exact (norm_cubicGaussSum_prime_pow_div_le hp hc_p).trans_eq (by simp [hp3])
    · have hp3 : p ≠ 3 := fun h ↦ h3 (h ▸ dvd_pow_self p (by omega : r ≠ 0))
      exact (norm_cubicGaussSum_prime_pow_div_le hp hc_p).trans_eq (by simp [hp3])
  have hg_nonneg : ∀ (m : ℕ), 0 ≤ (if 3 ∣ m then (3 : ℝ) else 1) * kappaWeight 1 m := fun m ↦
    mul_nonneg (by split_ifs <;> norm_num) (kappaWeight_nonneg 1 m)
  have h := prod_prime_pow_le_of_mul
    (f := fun q (c₀ : ℤ) ↦
      if Nat.Coprime c₀.natAbs q then ‖cubicGaussSum q c₀‖ / (q : ℝ) else 0)
    (g := fun q (_ : ℤ) ↦ (if 3 ∣ q then (3 : ℝ) else 1) * kappaWeight 1 q)
    (fun _ _ ↦ by split_ifs <;> positivity) (fun _ ↦ by simp [cubicGaussSum_def, huaCubicSum_def])
    (fun p r c₀ hp hr ↦ by
      by_cases hc_pr : Nat.Coprime c₀.natAbs (p ^ r)
      · have h1 := hpr_bound p r c₀ hp hr hc_pr; split_ifs at h1 ⊢ <;> exact h1
      · have h1 := hg_nonneg (p ^ r); split_ifs at h1 ⊢ <;> exact h1)
    (fun p r q₂ c₀ hp hr hq₂ hcop ↦ by
      have hr0 : r ≠ 0 := Nat.ne_of_gt hr
      refine ⟨c₀ * (q₂ : ℤ) ^ 2, c₀ * ((p ^ r : ℕ) : ℤ) ^ 2, ?_, ?_⟩
      · by_cases hcop_all : Nat.Coprime c₀.natAbs (p ^ r * q₂)
        · have hc_pr := coprime_mul_sq_of_coprime hcop_all hcop
          have hc_q₂ := coprime_mul_sq_of_coprime (mul_comm (p ^ r) q₂ ▸ hcop_all) hcop.symm
          have h1 := hpr_bound p r (c₀ * (q₂ : ℤ) ^ 2) hp hr hc_pr
          split_ifs at h1 ⊢ <;>
            (rw [cubicGaussSum_mul_of_coprime hcop, norm_mul, Nat.cast_mul, mul_div_mul_comm];
             exact mul_le_mul_of_nonneg_right h1 (by positivity))
        · have h1 := hg_nonneg (p ^ r); split_ifs at h1 ⊢ <;> exact mul_nonneg h1 (by positivity)
      · have hconst : (if 3 ∣ p ^ r then (3 : ℝ) else 1) * (if 3 ∣ q₂ then (3 : ℝ) else 1) =
            if 3 ∣ p ^ r * q₂ then (3 : ℝ) else 1 := by
          by_cases hp3 : p = 3
          · subst hp3
            have h3q₂ : ¬ (3 ∣ q₂) := fun h3 ↦
              Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self 3 hr0) h3)
            simp [h3q₂, hr0, dvd_mul_of_dvd_left (dvd_pow_self 3 hr0) q₂]
          · have h3pr : ¬ (3 ∣ p ^ r) := fun h3 ↦ hp3
              ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
                (Nat.prime_three.dvd_of_dvd_pow h3)).symm
            simp only [h3pr, ↓reduceIte, one_mul,
              (Nat.prime_three.coprime_iff_not_dvd.mpr h3pr).dvd_mul_left]
        rw [kappaWeight_mul_of_coprime 1 hcop, ← hconst]; linarith)
    q.primeFactors.card q c hq le_rfl
  have h3_le : (if 3 ∣ q then (3 : ℝ) else 1) ≤ 3 := by split_ifs <;> norm_num
  have h' := h.trans (mul_le_mul_of_nonneg_right h3_le (kappaWeight_nonneg 1 q))
  split_ifs at h'; exact h'

/-- General fraction-reduced cubic Gauss sum bound: for all $q \ge 1$ and $c \in \mathbb{Z}$,
$\|U(q, c)\| / q \le 3 \kappa_1(q / \gcd(|c|, q))$. -/
theorem norm_cubicGaussSum_div_le_kappaWeight_one {q : ℕ} (hq : 1 ≤ q) (c : ℤ) :
    ‖cubicGaussSum q c‖ / (q : ℝ) ≤ 3 * kappaWeight 1 (q / Nat.gcd c.natAbs q) := by
  set g : ℕ := Nat.gcd c.natAbs q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c.natAbs (by omega)
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right c.natAbs q
  set q₁ : ℕ := q / g; set c₁ : ℤ := c / (g : ℤ)
  have hq_eq : q = q₁ * g := (Nat.div_mul_cancel hg_dvd_q).symm
  have hc_eq : c = (g : ℤ) * c₁ :=
    (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left c.natAbs q))).symm
  have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hcop : Nat.Coprime c₁.natAbs q₁ := Nat.eq_of_mul_eq_mul_left hg_pos (by
    have habs : c.natAbs = g * c₁.natAbs := by rw [hc_eq, Int.natAbs_mul, Int.natAbs_natCast]
    calc g * Nat.gcd c₁.natAbs q₁
        = Nat.gcd (g * c₁.natAbs) (g * q₁) := (Nat.gcd_mul_left g c₁.natAbs q₁).symm
      _ = g * 1 := by rw [← habs, mul_comm g q₁, ← hq_eq, mul_one])
  have hscale : cubicGaussSum q c = (g : ℂ) * cubicGaussSum q₁ c₁ := by
    rw [cubicGaussSum_def, huaCubicSum_def, cubicGaussSum_def, huaCubicSum_def, hq_eq,
      sum_Icc_mul_split (by omega), Finset.sum_comm]
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    have hq₁0 : (q₁ : ℝ) ≠ 0 := by positivity
    have hconst : ∀ z ∈ Finset.range g,
        (∑ y ∈ Finset.Icc (1 : ℕ) q₁,
          stdExp (((c : ℝ) * ((y + q₁ * z : ℕ) : ℝ) ^ 3 + (0 : ℝ) * ((y + q₁ * z : ℕ) : ℝ)) /
            ↑(q₁ * g))) =
        ∑ y ∈ Finset.Icc (1 : ℕ) q₁,
          stdExp (((c₁ : ℝ) * (y : ℝ) ^ 3 + (0 : ℝ) * (y : ℝ)) / (q₁ : ℝ)) := fun z _ ↦
      Finset.sum_congr rfl fun y _ ↦ by
        rw [show (((c : ℝ) * ((y + q₁ * z : ℕ) : ℝ) ^ 3 + (0 : ℝ) * ((y + q₁ * z : ℕ) : ℝ)) /
              ↑(q₁ * g)) =
            (((c₁ : ℝ) * (y : ℝ) ^ 3 + (0 : ℝ) * (y : ℝ)) / (q₁ : ℝ)) +
            ((c₁ * (z : ℤ) * (3 * (y : ℤ) ^ 2 + 3 * (y : ℤ) * (q₁ : ℤ) * (z : ℤ) +
              (q₁ : ℤ) ^ 2 * (z : ℤ) ^ 2) : ℤ) : ℝ) by
              rw [hc_eq]; push_cast; field_simp; ring, stdExp_add_intCast]
    simp only [Int.cast_zero, zero_mul, add_zero] at hconst ⊢
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hscale, norm_mul, Complex.norm_natCast, mul_comm (g : ℝ) _, hq_eq, Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (g : ℝ) ≠ 0)]
  exact norm_cubicGaussSum_div_le_kappaWeight_one_reduced hq₁_pos hcop

/-! ### Prime-power vanishing of $U^*(p^l, b)$, local $W(p^l, b)$ bounds, and singular series -/

private lemma cubicGaussSum_eq_coprime_add_dvd {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (b : ℤ) :
    cubicGaussSum (p ^ l) b =
      coprimeCubicGaussSum (p ^ l) b +
        ∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (p ∣ ·),
          stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l)) := by
  rw [cubicGaussSum_def, huaCubicSum_def, coprimeCubicGaussSum_def]
  simp only [Int.cast_zero, zero_mul, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (p ^ l))
    (fun x ↦ Nat.Coprime x (p ^ l)) (fun x ↦ stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l)))]
  congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < l), Nat.coprime_comm,
      hp.coprime_iff_not_dvd, not_not]

private lemma cubicGaussSum_prime_pow_mul_cube_of_three_le {p l : ℕ} (hp : p.Prime) (hl : 3 ≤ l)
    (b : ℤ) :
    cubicGaussSum (p ^ l) (b * (p : ℤ) ^ 3) = (p : ℂ) ^ 3 * cubicGaussSum (p ^ (l - 3)) b := by
  rw [cubicGaussSum_def, huaCubicSum_def, cubicGaussSum_def, huaCubicSum_def]
  simp only [Int.cast_zero, zero_mul, add_zero]
  rw [show l = (l - 3) + 3 by omega, pow_add, sum_Icc_mul_split (pow_pos hp.pos (l - 3)),
    Finset.sum_comm]
  have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp0 : (p : ℝ) ^ (l - 3) ≠ 0 := by positivity
  have hk : ∀ k ∈ Finset.range (p ^ 3),
      (∑ y ∈ Finset.Icc (1 : ℕ) (p ^ (l - 3)),
        stdExp (((b * (p : ℤ) ^ 3 : ℤ) : ℝ) * ((y + p ^ (l - 3) * k : ℕ) : ℝ) ^ 3 /
          ↑(p ^ (l - 3) * p ^ 3))) =
      ∑ y ∈ Finset.Icc (1 : ℕ) (p ^ (l - 3)),
        stdExp ((b : ℝ) * (y : ℝ) ^ 3 / ↑(p ^ (l - 3))) := fun k _ ↦
    Finset.sum_congr rfl fun y _ ↦ by
      have hp30 : (p : ℝ) ^ 3 ≠ 0 := by positivity
      refine stdExp_eq_of_sub_int (b * (3 * (y : ℤ) ^ 2 * (k : ℤ) +
        3 * (y : ℤ) * ((p ^ (l - 3) : ℕ) : ℤ) * (k : ℤ) ^ 2 +
        ((p ^ (l - 3) : ℕ) : ℤ) ^ 2 * (k : ℤ) ^ 3)) ?_
      push_cast; field_simp; ring
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- For a prime $p$ and $b \in \mathbb{Z}$ with $p \nmid b$, the coprime cubic Gauss sum
$U^*(p^l, b)$ vanishes whenever $p \ne 3$ and $l \ge 2$, or $p = 3$ and $l \ge 3$. -/
theorem coprimeCubicGaussSum_prime_pow_eq_zero {p l : ℕ} (hp : p.Prime)
    {b : ℤ} (hb : ¬ ((p : ℤ) ∣ b)) (hl : (p ≠ 3 ∧ 2 ≤ l) ∨ (p = 3 ∧ 3 ≤ l)) :
    coprimeCubicGaussSum (p ^ l) b = 0 := by
  have hl1 : 1 ≤ l := by omega
  have hsplit := cubicGaussSum_eq_coprime_add_dvd hp hl1 b
  have hdvd_eq : (p : ℂ) * ∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (p ∣ ·),
      stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l)) = cubicGaussSum (p ^ l) (b * (p : ℤ) ^ 3) :=
    (cubicGaussSum_div_eq (Nat.one_le_pow l p hp.pos) (dvd_pow_self p (by omega : l ≠ 0)) b).symm
  suffices hgauss_eq : cubicGaussSum (p ^ l) (b * (p : ℤ) ^ 3) =
      (p : ℂ) * cubicGaussSum (p ^ l) b by
    have hsum_eq : ∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (p ∣ ·),
        stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l)) = cubicGaussSum (p ^ l) b :=
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (hdvd_eq.trans hgauss_eq)
    rw [hsum_eq] at hsplit; linear_combination -hsplit
  by_cases hl3 : 3 ≤ l
  · rw [cubicGaussSum_prime_pow_mul_cube_of_three_le hp hl3 b]
    rcases eq_or_ne l 3 with rfl | hl4
    · simp only [Nat.sub_self, pow_zero, cubicGaussSum_def, huaCubicSum_def, Finset.Icc_self,
        Finset.sum_singleton, Nat.cast_one, Int.cast_zero, zero_mul, add_zero]
      rw [show (b : ℝ) * 1 ^ 3 / 1 = (b : ℝ) by ring, stdExp_intCast, mul_one]
      by_cases hp3 : p = 3
      · subst hp3
        have h27 := cubicGaussSum_twentyseven hb
        rw [cubicGaussSum_def, huaCubicSum_def] at h27
        simp only [Int.cast_zero, zero_mul, add_zero] at h27
        rw [show (3 ^ 3 : ℕ) = 27 by norm_num, h27]; norm_num
      · have h3 := (cubicGaussSum_prime_pow_two_three hp hp3 hb).2
        rw [cubicGaussSum_def, huaCubicSum_def] at h3
        simp only [Int.cast_zero, zero_mul, add_zero] at h3
        rw [h3]; ring
    · rw [show l = (l - 3) + 3 by omega,
        cubicGaussSum_prime_pow_add_three hp (by omega : 1 ≤ l - 3) hb,
        show (l - 3) + 3 - 3 = l - 3 by omega]
      ring
  · obtain ⟨hp3, rfl⟩ : p ≠ 3 ∧ l = 2 := by omega
    rw [(cubicGaussSum_prime_pow_two_three hp hp3 hb).1,
      cubicGaussSum_def, huaCubicSum_def]; simp only [Int.cast_zero, zero_mul, add_zero]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : ∀ z ∈ Finset.Icc (1 : ℕ) (p ^ 2),
        stdExp (((b * (p : ℤ) ^ 3 : ℤ) : ℝ) * (z : ℝ) ^ 3 / ↑(p ^ 2)) = 1 := fun z _ ↦ by
      rw [show (((b * (p : ℤ) ^ 3 : ℤ) : ℝ) * (z : ℝ) ^ 3 / ↑(p ^ 2)) =
            ((b * (p : ℤ) * (z : ℤ) ^ 3 : ℤ) : ℝ) by push_cast; field_simp]
      exact stdExp_intCast _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc,
      show p ^ 2 + 1 - 1 = p ^ 2 by omega, nsmul_eq_mul, mul_one]; push_cast; ring

/-- Decomposition of $W(p^l, b)$ for prime $p$ and $l \ge 1$ in terms of the coprime cubic Gauss
sum $U^*(p^l, b)$ and the $p$-divisible sub-sum. -/
theorem coprimeDiffCubeSum_prime_pow_eq {p l : ℕ} (hp : p.Prime) (hl : 1 ≤ l) (b : ℤ) :
    coprimeDiffCubeSum (p ^ l) b =
      (‖coprimeCubicGaussSum (p ^ l) b‖ ^ 2 : ℂ) +
        2 * (((coprimeCubicGaussSum (p ^ l) b *
          star (∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (p ∣ ·),
            stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l)))).re : ℝ) : ℂ) := by
  rw [coprimeDiffCubeSum_def, coprimeCubicGaussSum_def]
  set f : ℕ → ℂ := fun x ↦ stdExp ((b : ℝ) * (x : ℝ) ^ 3 / ↑(p ^ l))
  have hfilt_eq : (Finset.Icc (1 : ℕ) (p ^ l)).filter (Nat.Coprime · (p ^ l)) =
      (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun x ↦ ¬ (p ∣ x)) := by
    ext x; simp [Nat.coprime_pow_right_iff (by omega : 0 < l),
      Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rw [hfilt_eq]
  set U : ℂ := ∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun x ↦ ¬ (p ∣ x)), f x
  set V : ℂ := ∑ x ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (p ∣ ·), f x
  have hUV : U + V = ∑ y ∈ Finset.Icc (1 : ℕ) (p ^ l), f y := by
    dsimp only [U, V]
    have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (p ^ l))
      (fun x ↦ ¬ (p ∣ x)) f
    simpa only [not_not] using h
  have hgcd_iff : ∀ x y : ℕ, Nat.gcd (Nat.gcd x y) (p ^ l) = 1 ↔ ¬ (p ∣ x) ∨ ¬ (p ∣ y) :=
    fun x y ↦ by
      rw [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_pow_right_iff (by omega : 0 < l),
        Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_gcd_iff]; tauto
  have hfilt_y : ∀ x : ℕ,
      (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun y ↦ Nat.gcd (Nat.gcd x y) (p ^ l) = 1) =
      if ¬ (p ∣ x) then Finset.Icc (1 : ℕ) (p ^ l)
      else (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun y ↦ ¬ (p ∣ y)) := fun x ↦ by
    ext y; by_cases hpx : p ∣ x <;> simp [hpx, hgcd_iff]
  have hsum : ∑ x ∈ Finset.Icc (1 : ℕ) (p ^ l),
      ∑ y ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun y ↦ Nat.gcd (Nat.gcd x y) (p ^ l) = 1),
        stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / ↑(p ^ l)) =
      U * star U + U * star V + V * star U := by
    have hterm : ∀ x y : ℕ,
        stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / ↑(p ^ l)) = f x * star (f y) := fun x y ↦ by
      dsimp only [f]; rw [star_stdExp, ← stdExp_add]; congr 1; ring
    have hy_split : ∀ x ∈ Finset.Icc (1 : ℕ) (p ^ l),
        (∑ y ∈ (Finset.Icc (1 : ℕ) (p ^ l)).filter (fun y ↦ Nat.gcd (Nat.gcd x y) (p ^ l) = 1),
          f x * star (f y)) =
        f x * star U + (if ¬ (p ∣ x) then f x * star V else 0) := fun x _ ↦ by
      rw [hfilt_y x]
      by_cases hpx : p ∣ x
      · simp only [hpx, not_true_eq_false, ↓reduceIte, add_zero]
        dsimp only [U]
        rw [star_sum, Finset.mul_sum]
      · simp only [hpx, not_false_eq_true, ↓reduceIte]
        rw [← mul_add, ← star_add, hUV, star_sum, Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl hy_split, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hV_term : (∑ x ∈ Finset.Icc (1 : ℕ) (p ^ l), if ¬ (p ∣ x) then f x * star V else 0) =
        U * star V := by
      dsimp only [U]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    rw [hV_term, ← hUV]; ring
  rw [hsum, norm_sq_eq_mul_star U]
  have hre : 2 * (((U * star V).re : ℝ) : ℂ) = U * star V + V * star U := by
    have h := Complex.add_conj (U * star V)
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at h ⊢
    rw [mul_comm (starRingEnd ℂ U) V] at h
    linear_combination -h
  rw [hre]; ring

/-- Local prime-power bound $\|W(p^l, b)\| / p^{2l} \le \kappa_w(p^l)^2$ when $p$ is prime,
$l \ge 1$, $p \mid w$, and $p \nmid b$. -/
theorem norm_coprimeDiffCubeSum_prime_pow_le {p l w : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (hpw : p ∣ w) {b : ℤ} (hb : ¬ ((p : ℤ) ∣ b)) :
    ‖coprimeDiffCubeSum (p ^ l) b‖ / ((p ^ l : ℕ) : ℝ) ^ 2 ≤ kappaPrimePow p l w ^ 2 := by
  by_cases hvan : (p ≠ 3 ∧ 2 ≤ l) ∨ (p = 3 ∧ 3 ≤ l)
  · rw [coprimeDiffCubeSum_prime_pow_eq hp hl b,
      coprimeCubicGaussSum_prime_pow_eq_zero hp hb hvan]
    simp only [norm_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
      Complex.zero_re, mul_zero, add_zero, zero_div]
    exact sq_nonneg _
  · rcases (by by_cases hp3 : p = 3 <;> omega : l = 1 ∨ (p = 3 ∧ l = 2)) with rfl | ⟨rfl, rfl⟩
    · rw [coprimeDiffCubeSum_prime_pow_eq hp le_rfl b, pow_one]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hV : ∑ x ∈ (Finset.Icc (1 : ℕ) p).filter (p ∣ ·),
          stdExp ((b : ℝ) * (x : ℝ) ^ 3 / p) = 1 := by
        have hfilt : (Finset.Icc (1 : ℕ) p).filter (p ∣ ·) = {p} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          exact ⟨fun ⟨⟨_, hxp⟩, hpx⟩ ↦ Nat.le_antisymm hxp (Nat.le_of_dvd (by omega) hpx),
            fun h ↦ h.symm ▸ ⟨⟨hp.one_le, le_rfl⟩, dvd_rfl⟩⟩
        rw [hfilt, Finset.sum_singleton,
          show (b : ℝ) * (p : ℝ) ^ 3 / p = ((b * (p : ℤ) ^ 2 : ℤ) : ℝ) by
            push_cast; field_simp]
        exact stdExp_intCast _
      have hU_rel : coprimeCubicGaussSum p b = cubicGaussSum p b - 1 := by
        have h1 := cubicGaussSum_eq_coprime_add_dvd hp le_rfl b
        rw [pow_one, hV] at h1; linear_combination -h1
      rw [hV, hU_rel, star_one, mul_one]; set U : ℂ := cubicGaussSum p b
      have hval : (‖U - 1‖ ^ 2 : ℂ) + 2 * (((U - 1).re : ℝ) : ℂ) = ((‖U‖ ^ 2 - 1 : ℝ) : ℂ) := by
        have h2 : 2 * (((U - 1).re : ℝ) : ℂ) = (U - 1) + star (U - 1) := by
          simpa using (Complex.add_conj (U - 1)).symm
        push_cast; rw [norm_sq_eq_mul_star (U - 1), norm_sq_eq_mul_star U, h2, star_sub, star_one]
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      have hU_le : ‖U‖ ^ 2 ≤ 4 * (p : ℝ) := by
        have h := norm_huaCubicSum_prime_le hp hb 0; rw [← cubicGaussSum_def] at h
        calc ‖U‖ ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by gcongr
          _ = 4 * (p : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have habs_le : |‖U‖ ^ 2 - 1| ≤ 4 * (p : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg ‖U‖, show (1 : ℝ) ≤ p by exact_mod_cast hp.pos]
      have hdiv_le : |‖U‖ ^ 2 - 1| / (p : ℝ) ^ 2 ≤ 4 * (p : ℝ)⁻¹ :=
        (div_le_div_of_nonneg_right habs_le (sq_nonneg _)).trans_eq (by field_simp)
      refine hdiv_le.trans ?_
      rw [kappaPrimePow_def]; simp only [one_ne_zero, hpw, ↓reduceIte]
      by_cases hp3 : p = 3
      · subst hp3; norm_num
      · simp only [hp3, ↓reduceIte, mul_pow,
          show ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]]
        norm_num
    · rw [kappaPrimePow_def]
      simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hpw, ↓reduceIte, one_pow]
      rw [show (3 ^ 2 : ℕ) = 9 by norm_num]
      calc ‖coprimeDiffCubeSum 9 b‖ / (9 : ℝ) ^ 2
          ≤ (9 : ℝ) ^ 2 / (9 : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            rw [coprimeDiffCubeSum_def]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ x ∈ Finset.Icc 1 9,
                    ‖∑ y ∈ (Finset.Icc 1 9).filter (fun y ↦ Nat.gcd (Nat.gcd x y) 9 = 1),
                      stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / (9 : ℕ))‖
                ≤ ∑ _x ∈ Finset.Icc 1 9, (9 : ℝ) := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  refine (norm_sum_le _ _).trans ?_
                  refine (Finset.sum_le_sum fun _ _ ↦ by rw [norm_stdExp]).trans ?_
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                  have hle : ((Finset.Icc 1 9).filter
                      (fun y ↦ Nat.gcd (Nat.gcd x y) 9 = 1)).card ≤ 9 := by
                    calc ((Finset.Icc 1 9).filter
                            (fun y ↦ Nat.gcd (Nat.gcd x y) 9 = 1)).card
                        ≤ (Finset.Icc 1 9).card := Finset.card_filter_le _ _
                      _ = 9 := by rw [Nat.card_Icc]
                  exact_mod_cast hle
              _ = (9 : ℝ) ^ 2 := by
                  rw [Finset.sum_const, Nat.card_Icc]; norm_num [sq]
        _ = 1 := by norm_num

private lemma prime_dvd_prod_filter_primeFactors {n p : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hp : p.Prime) (hdvd : p ∣ ∏ r ∈ n.primeFactors.filter P, r ^ n.factorization r) :
    p ∈ n.primeFactors.filter P := by
  suffices ∀ s ⊆ n.primeFactors.filter P,
      p ∣ ∏ r ∈ s, r ^ n.factorization r → p ∈ s from this _ Finset.Subset.rfl hdvd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h0; simp only [Finset.prod_empty] at h0
    exact (hp.ne_one (Nat.dvd_one.mp h0)).elim
  | @insert r s hr ih =>
    intro hsub hprod
    rw [Finset.prod_insert hr] at hprod
    rcases hp.prime.dvd_mul.mp hprod with hpr | hps
    · have hr_mem := hsub (Finset.mem_insert_self r s)
      obtain rfl : p = r := (Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_mem).1)).mp
        (hp.dvd_of_dvd_pow hpr)
      exact Finset.mem_insert_self p s
    · exact Finset.mem_insert_of_mem (ih (Finset.Subset.trans (Finset.subset_insert r s) hsub) hps)

private lemma norm_coprimeDiffCubeSum_div_sq_le {q₀ w : ℕ} (hq₀ : 1 ≤ q₀)
    (hq₀_w : ∀ p ∈ q₀.primeFactors, p ∣ w) {b : ℤ} (hb : Nat.Coprime b.natAbs q₀) :
    ‖coprimeDiffCubeSum q₀ b / (q₀ : ℂ) ^ 2‖ ≤ kappaWeight w q₀ ^ 2 := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpl_bound : ∀ (p l : ℕ) (x : ℤ), p.Prime → 1 ≤ l →
      (∀ q ∈ (p ^ l).primeFactors, q ∣ w) ∧ Nat.Coprime x.natAbs (p ^ l) →
      ‖coprimeDiffCubeSum (p ^ l) x‖ / ((p ^ l : ℕ) : ℝ) ^ 2 ≤ kappaWeight w (p ^ l) ^ 2 :=
    fun p l x hp hl hok1 ↦ by
      rw [kappaWeight_prime_pow w hp l]
      have hx_p : ¬ ((p : ℤ) ∣ x) := fun hdvd ↦
        hp.not_dvd_one ((hok1.2.coprime_dvd_right (dvd_pow_self p (by omega : l ≠ 0))).gcd_eq_one ▸
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdvd) dvd_rfl)
      exact norm_coprimeDiffCubeSum_prime_pow_le hp hl
        (hok1.1 p (Nat.mem_primeFactors.mpr
          ⟨hp, dvd_pow_self p (by omega : l ≠ 0), pow_ne_zero l hp.ne_zero⟩)) hx_p
  have h := prod_prime_pow_le_of_mul
    (f := fun r (x : ℤ) ↦ if (∀ q ∈ r.primeFactors, q ∣ w) ∧ Nat.Coprime x.natAbs r
      then ‖coprimeDiffCubeSum r x‖ / (r : ℝ) ^ 2 else 0)
    (g := fun r (_ : ℤ) ↦ kappaWeight w r ^ 2)
    (fun n x ↦ by split_ifs <;> positivity) (fun x ↦ by simp [coprimeDiffCubeSum_def])
    (fun p l x hp hl ↦ by
      by_cases hok1 : (∀ q ∈ (p ^ l).primeFactors, q ∣ w) ∧ Nat.Coprime x.natAbs (p ^ l)
      · split_ifs; exact hpl_bound p l x hp hl hok1
      · split_ifs; exact sq_nonneg _)
    (fun p l r₂ x hp hl hr₂ hcop ↦ by
      refine ⟨(r₂ : ℤ) ^ 2 * x, ((p ^ l : ℕ) : ℤ) ^ 2 * x, ?_, ?_⟩
      · by_cases hok : (∀ q ∈ (p ^ l * r₂).primeFactors, q ∣ w) ∧
            Nat.Coprime x.natAbs (p ^ l * r₂)
        · have hne0 : p ^ l * r₂ ≠ 0 := (Nat.mul_pos (pow_pos hp.pos l) hr₂).ne'
          have hpf_sub : (p ^ l).primeFactors ⊆ (p ^ l * r₂).primeFactors :=
            Nat.primeFactors_mono (dvd_mul_right _ _) hne0
          have hr₂_sub : r₂.primeFactors ⊆ (p ^ l * r₂).primeFactors :=
            Nat.primeFactors_mono (dvd_mul_left _ _) hne0
          have hok1 : (∀ q ∈ (p ^ l).primeFactors, q ∣ w) ∧
              Nat.Coprime ((r₂ : ℤ) ^ 2 * x).natAbs (p ^ l) := by
            refine ⟨fun q hq ↦ hok.1 q (hpf_sub hq), ?_⟩
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            exact (hcop.symm.pow_left 2).mul_left (hok.2.coprime_dvd_right (dvd_mul_right _ _))
          have hok2 : (∀ q ∈ r₂.primeFactors, q ∣ w) ∧
              Nat.Coprime (((p ^ l : ℕ) : ℤ) ^ 2 * x).natAbs r₂ := by
            refine ⟨fun q hq ↦ hok.1 q (hr₂_sub hq), ?_⟩
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            exact (hcop.pow_left 2).mul_left (hok.2.coprime_dvd_right (dvd_mul_left _ _))
          split_ifs
          rw [coprimeDiffCubeSum_mul_of_coprime hcop, norm_mul,
            Nat.cast_mul, mul_pow, mul_div_mul_comm]
          exact mul_le_mul_of_nonneg_right (hpl_bound p l _ hp hl hok1) (by positivity)
        · split_ifs <;> positivity
      · rw [kappaWeight_mul_of_coprime w hcop, mul_pow])
    q₀.primeFactors.card q₀ b hq₀ le_rfl
  have hcond : (∀ q ∈ q₀.primeFactors, q ∣ w) ∧ Nat.Coprime b.natAbs q₀ := ⟨hq₀_w, hb⟩
  split_ifs at h
  exact h

private lemma norm_sum_moebius_div_sq_le {w₁ : ℕ} (hw₁ : 1 ≤ w₁) :
    ‖∑ d₁ ∈ w₁.divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2‖ ≤ 1 := by
  have hpl_bound : ∀ (p l : ℕ), p.Prime → 1 ≤ l →
      ‖∑ d₁ ∈ (p ^ l).divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2‖ ≤ 1 := fun p l hp hl ↦ by
    have hpl : ∑ d₁ ∈ (p ^ l).divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2 = 1 - 1 / (p : ℂ) ^ 2 := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
      simp only [Function.Embedding.coeFn_mk, pow_zero, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, Nat.cast_one, one_pow, div_one]
      rcases (by omega : l = 1 ∨ 2 ≤ l) with rfl | hl2
      · simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
        rw [ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
      · conv_lhs => rw [show l = (l - 1) + 1 by omega, Finset.sum_range_succ']
        have h0 : ∀ k ∈ Finset.range (l - 1),
            (μ (p ^ (k + 1 + 1)) : ℂ) / ((p ^ (k + 1 + 1) : ℕ) : ℂ) ^ 2 = 0 := fun k _ ↦ by
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsq ↦
            hp.not_isUnit (hsq p ⟨p ^ k, by ring⟩)), Int.cast_zero, zero_div]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add, zero_add, pow_one,
          ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
    have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [hpl, show (1 : ℂ) - 1 / (p : ℂ) ^ 2 = ((1 - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg]
    · have : 0 < 1 / (p : ℝ) ^ 2 := by positivity
      linarith
    · have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ h1_le (sq_nonneg _)
      linarith
  have h := prod_prime_pow_le_of_mul
    (f := fun m (_ : Unit) ↦ ‖∑ d ∈ m.divisors, (μ d : ℂ) / (d : ℂ) ^ 2‖)
    (g := fun _ (_ : Unit) ↦ 1) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ by simp)
    (fun p l _ hp hl ↦ hpl_bound p l hp hl)
    (fun p l m₂ _ hp hl hm₂ hcop ↦ by
      refine ⟨(), (), ?_, by norm_num⟩
      have hfac : ∑ d ∈ (p ^ l * m₂).divisors, (μ d : ℂ) / (d : ℂ) ^ 2 =
          (1 - 1 / (p : ℂ) ^ 2) * ∑ d₂ ∈ m₂.divisors, (μ d₂ : ℂ) / (d₂ : ℂ) ^ 2 := by
        rw [sum_divisors_mul_of_coprime (pow_ne_zero l hp.ne_zero) (by omega) hcop]
        have hpl : ∑ d₁ ∈ (p ^ l).divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2 = 1 - 1 / (p : ℂ) ^ 2 := by
          rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
          simp only [Function.Embedding.coeFn_mk, pow_zero, ArithmeticFunction.moebius_apply_one,
            Int.cast_one, Nat.cast_one, one_pow, div_one]
          rcases (by omega : l = 1 ∨ 2 ≤ l) with rfl | hl2
          · simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
            rw [ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
          · conv_lhs => rw [show l = (l - 1) + 1 by omega, Finset.sum_range_succ']
            have h0 : ∀ k ∈ Finset.range (l - 1),
                (μ (p ^ (k + 1 + 1)) : ℂ) / ((p ^ (k + 1 + 1) : ℕ) : ℂ) ^ 2 = 0 := fun k _ ↦ by
              rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun hsq ↦
                hp.not_isUnit (hsq p ⟨p ^ k, by ring⟩)), Int.cast_zero, zero_div]
            rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, zero_add, zero_add, pow_one,
              ArithmeticFunction.moebius_apply_prime hp]; push_cast; ring
        have hterm : ∀ d₁ ∈ (p ^ l).divisors,
            (∑ d₂ ∈ m₂.divisors, (μ (d₁ * d₂) : ℂ) / ((d₁ * d₂ : ℕ) : ℂ) ^ 2) =
            ((μ d₁ : ℂ) / (d₁ : ℂ) ^ 2) * ∑ d₂ ∈ m₂.divisors, (μ d₂ : ℂ) / (d₂ : ℂ) ^ 2 :=
          fun d₁ hd₁ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
              (hcop.coprime_dvd_left (Nat.mem_divisors.mp hd₁).1
                |>.coprime_dvd_right (Nat.mem_divisors.mp hd₂).1)]
            push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hpl]
      have hp_norm : ‖(1 : ℂ) - 1 / (p : ℂ) ^ 2‖ ≤ 1 := by
        have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
        rw [show (1 : ℂ) - 1 / (p : ℂ) ^ 2 = ((1 - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg]
        · have : 0 < 1 / (p : ℝ) ^ 2 := by positivity
          linarith
        · have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
          have : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ h1_le (sq_nonneg _)
          linarith
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _))
    w₁.primeFactors.card w₁ () hw₁ le_rfl
  simpa using h

/-- For $q, w \ge 1$ and $a \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$,
$\|\mathscr{S}(a/q, w)\| \le 9 \kappa_w(q)^2$. -/
theorem norm_majorArcSingularSeries_le_kappaWeight_sq {q w : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w)
    {a : ℤ} (ha : Nat.Coprime a.natAbs q) :
    ‖majorArcSingularSeries q a w‖ ≤ 9 * kappaWeight w q ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  have hw0 : w ≠ 0 := by omega
  obtain ⟨q₀, hq₀_def⟩ : ∃ x, x = ∏ p ∈ q.primeFactors.filter (· ∣ w), p ^ q.factorization p :=
    ⟨_, rfl⟩
  obtain ⟨q₁, hq₁_def⟩ :
      ∃ x, x = ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p ∣ w), p ^ q.factorization p := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀_def⟩ : ∃ x, x = ∏ p ∈ w.primeFactors.filter (· ∣ q), p ^ w.factorization p :=
    ⟨_, rfl⟩
  obtain ⟨w₁, hw₁_def⟩ :
      ∃ x, x = ∏ p ∈ w.primeFactors.filter (fun p ↦ ¬ p ∣ q), p ^ w.factorization p := ⟨_, rfl⟩
  have hpos : ∀ (n : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → 1 ≤ ∏ p ∈ S, p ^ n.factorization p :=
    fun n S hS ↦ Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (hS p hp).ne_zero)
  have hq₀_pos : 1 ≤ q₀ := hq₀_def ▸ hpos q _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq₁_pos : 1 ≤ q₁ := hq₁_def ▸ hpos q _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hw₀_pos : 1 ≤ w₀ := hw₀_def ▸ hpos w _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hw₁_pos : 1 ≤ w₁ := hw₁_def ▸ hpos w _ fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq_eq : q = q₀ * q₁ := by
    rw [← Nat.prod_factorization_pow_eq_self hq0, Nat.prod_factorization_eq_prod_primeFactors,
      ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· ∣ w), ← hq₀_def, ← hq₁_def]
  have hw_eq : w = w₀ * w₁ := by
    rw [← Nat.prod_factorization_pow_eq_self hw0, Nat.prod_factorization_eq_prod_primeFactors,
      ← Finset.prod_filter_mul_prod_filter_not w.primeFactors (· ∣ q), ← hw₀_def, ← hw₁_def]
  have hcop_q : Nat.Coprime q₀ q₁ := Nat.coprime_of_dvd fun p hp hp₀ hp₁ ↦
    (Finset.mem_filter.mp
      (prime_dvd_prod_filter_primeFactors (fun p ↦ ¬ p ∣ w) hp (hq₁_def ▸ hp₁))).2
      (Finset.mem_filter.mp (prime_dvd_prod_filter_primeFactors (· ∣ w) hp (hq₀_def ▸ hp₀))).2
  have hcop_w : Nat.Coprime w₀ w₁ := Nat.coprime_of_dvd fun p hp hp₀ hp₁ ↦
    (Finset.mem_filter.mp
      (prime_dvd_prod_filter_primeFactors (fun p ↦ ¬ p ∣ q) hp (hw₁_def ▸ hp₁))).2
      (Finset.mem_filter.mp (prime_dvd_prod_filter_primeFactors (· ∣ q) hp (hw₀_def ▸ hp₀))).2
  have hcop_q₁w : Nat.Coprime q₁ w := Nat.coprime_of_dvd fun p hp hpq₁ hpw ↦
    (Finset.mem_filter.mp
      (prime_dvd_prod_filter_primeFactors (fun p ↦ ¬ p ∣ w) hp (hq₁_def ▸ hpq₁))).2 hpw
  have hprimes : ∀ p : ℕ, p.Prime → (p ∣ q₀ ↔ p ∣ w₀) := fun p hp ↦ ⟨
    fun hp₀ ↦ by
      have hm := Finset.mem_filter.mp
        (prime_dvd_prod_filter_primeFactors (· ∣ w) hp (hq₀_def ▸ hp₀))
      rw [hw₀_def]
      exact dvd_trans (dvd_pow_self p (hp.factorization_pos_of_dvd hw0 hm.2).ne')
        (Finset.dvd_prod_of_mem _ (by simp [hp, hw0, hm.2, (Nat.mem_primeFactors.mp hm.1).2.1])),
    fun hw₀' ↦ by
      have hm := Finset.mem_filter.mp
        (prime_dvd_prod_filter_primeFactors (· ∣ q) hp (hw₀_def ▸ hw₀'))
      rw [hq₀_def]
      exact dvd_trans (dvd_pow_self p (hp.factorization_pos_of_dvd hq0 hm.2).ne')
        (Finset.dvd_prod_of_mem _ (by simp [hp, hq0, hm.2, (Nat.mem_primeFactors.mp hm.1).2.1]))⟩
  have hq₀_w : ∀ p ∈ q₀.primeFactors, p ∣ w := fun p hp ↦
    (Finset.mem_filter.mp (prime_dvd_prod_filter_primeFactors (· ∣ w)
      (Nat.prime_of_mem_primeFactors hp) (hq₀_def ▸ (Nat.mem_primeFactors.mp hp).2.1))).2
  have ha_q₀ : Nat.Coprime (a * (q₁ : ℤ) ^ 2).natAbs q₀ := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (ha.coprime_dvd_right (hq_eq ▸ dvd_mul_right q₀ q₁)).mul_left (hcop_q.symm.pow_left 2)
  have ha_q₁ : Nat.Coprime (a * (q₀ : ℤ) ^ 2).natAbs q₁ := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (ha.coprime_dvd_right (hq_eq ▸ dvd_mul_left q₁ q₀)).mul_left (hcop_q.pow_left 2)
  have hkap_q₁ : kappaWeight 1 q₁ = kappaWeight w q₁ := by
    rw [kappaWeight_def, kappaWeight_def]
    simp only [show q₁ ≠ 0 by omega, ↓reduceIte]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp' := Nat.mem_primeFactors.mp hp
    have hpw : ¬ (p ∣ w) := fun hpw ↦
      hp'.1.not_dvd_one (hcop_q₁w.gcd_eq_one ▸ Nat.dvd_gcd hp'.2.1 hpw)
    simp [kappaPrimePow_def, hpw, hp'.1.not_dvd_one]
  have hf2 : ‖((‖cubicGaussSum q₁ (a * (q₀ : ℤ) ^ 2)‖ ^ 2 : ℂ) / (q₁ : ℂ) ^ 2)‖ ≤
      9 * kappaWeight w q₁ ^ 2 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      Complex.norm_natCast, ← div_pow]
    have h := (norm_cubicGaussSum_div_le_kappaWeight_one_reduced hq₁_pos ha_q₁).trans_eq
      (congrArg (3 * ·) hkap_q₁)
    calc (‖cubicGaussSum q₁ (a * (q₀ : ℤ) ^ 2)‖ / (q₁ : ℝ)) ^ 2
        ≤ (3 * kappaWeight w q₁) ^ 2 := by gcongr
      _ = 9 * kappaWeight w q₁ ^ 2 := by ring
  rw [majorArcSingularSeries_factor hq₀_pos hq₁_pos hw₀_pos hw₁_pos hq_eq hw_eq
      hcop_q hcop_w hcop_q₁w hprimes a, norm_mul, norm_mul]
  calc ‖coprimeDiffCubeSum q₀ (a * (q₁ : ℤ) ^ 2) / (q₀ : ℂ) ^ 2‖ *
        ‖((‖cubicGaussSum q₁ (a * (q₀ : ℤ) ^ 2)‖ ^ 2 : ℂ) / (q₁ : ℂ) ^ 2)‖ *
        ‖∑ d₁ ∈ w₁.divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2‖
      ≤ kappaWeight w q₀ ^ 2 * (9 * kappaWeight w q₁ ^ 2) * 1 :=
        mul_le_mul (mul_le_mul (norm_coprimeDiffCubeSum_div_sq_le hq₀_pos hq₀_w ha_q₀)
          hf2 (norm_nonneg _) (sq_nonneg _)) (norm_sum_moebius_div_sq_le hw₁_pos)
          (norm_nonneg _) (by positivity)
    _ = 9 * kappaWeight w q ^ 2 := by
        rw [hq_eq, kappaWeight_mul_of_coprime w hcop_q]; ring

/-- Natural-number specialization of `norm_majorArcSingularSeries_le_kappaWeight_sq`: for
$q, w \ge 1$ and $a \in \mathbb{N}$ coprime to $q$,
$\|\mathscr{S}(a/q, w)\| \le 9 \kappa_w(q)^2$. -/
theorem norm_majorArcSingularSeries_le_kappaWeight_sq_nat {q w a : ℕ} (hq : 1 ≤ q) (hw : 1 ≤ w)
    (ha : Nat.Coprime a q) :
    ‖majorArcSingularSeries q (a : ℤ) w‖ ≤ 9 * kappaWeight w q ^ 2 :=
  norm_majorArcSingularSeries_le_kappaWeight_sq hq hw (by simpa using ha)

end Papers.arxiv_2409_16795
