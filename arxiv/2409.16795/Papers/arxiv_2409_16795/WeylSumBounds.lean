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

public import Papers.arxiv_2409_16795.MajorArcsLocal
public import Papers.arxiv_2409_16795.MinorArcsReduction

/-!
# Global Weyl Sum Bounds: Theorems 1.2 and 1.3

This module combines the major-arc estimate (`norm_cubicDiffWeylSum_majorArcs_le`) and the minor-arc
estimate (`norm_cubicDiffWeylSum_minorArcs_le`) on the Farey dissection of $[0, 1]$ to prove
Theorem 1.2 (`\label{thm31}`) unconditionally for all $P \ge 1$ and $w \ge 1$, and deduces the
pruned primorial-sieved bound of Theorem 1.3 (`\label{thm32}`) unconditionally from Theorem 1.2.
It also provides machine-checked counterexamples (`q = 3` and `q = 9`) to an intermediate inequality
stated in the proof of Theorem 1.3 (line 324).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_le`: Theorem 1.2 (`\label{thm31}`), proving
  $\|F_w(\alpha)\| \ll \sqrt{P}\, P (\log P) \Upsilon_w(\alpha) + P^{1 + \varepsilon}$ uniformly for
  $P \ge 1$, $w \ge 1$, and $\alpha \in [0, 1]$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_primorial_le`: Theorem 1.3 (`\label{thm32}`),
  proving $\|F_\varpi(\alpha)\| \ll \sqrt{P}\, P (\log P) \Xi(\alpha) + P^{1 + \varepsilon}$
  uniformly for $P \ge 1$ and $\alpha \in [0, 1]$.
- `Papers.«arxiv-2409.16795».not_kappaWeight_primorial_le_two_pow_omega_at_three`,
  `Papers.«arxiv-2409.16795».not_kappaWeight_primorial_le_two_pow_omega_at_nine`: counterexamples
  at $q = 3$ and $q = 9$ for $P \ge 81$ to the intermediate inequality
  $\kappa_\varpi(q) \le 2^{\omega(q)} q^{-1/2}$ asserted on line 324.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{thm31}`, lines 303–305):
  `norm_cubicDiffWeylSum_le`.
- `expander-accepted-arxiv.tex` (`\label{thm32}`, lines 318–325):
  `norm_cubicDiffWeylSum_primorial_le`.

## Formalization notes

- On line 324 (in the deduction of Theorem 1.3 from Theorem 1.2), the paper states that for
  cube-free $q$, $\kappa_\varpi(q) \le 2^{\omega(q)} q^{-1/2}$. When $P \ge 81$ (so $3 \le P^{1/4}$
  and $3 \mid \varpi$), the paper's own definition on line 290 gives $\kappa_\varpi(3) = 2 >
  2 / \sqrt{3}$ and $\kappa_\varpi(9) = 1 > 2 / 3$ (see
  `not_kappaWeight_primorial_le_two_pow_omega_at_three` and
  `not_kappaWeight_primorial_le_two_pow_omega_at_nine`). The repaired inequality
  $\kappa_w(q)^2 \le 3 \cdot 4^{\omega(q)} q^{-1}$ (`kappaWeight_sq_le_of_cubeFree` in `Defs.lean`)
  absorbs the factor of $3$ into the implicit constant of Theorem 1.3 (`\ll`).
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Theorem 1.2 (`\label{thm31}`): Global Farey major-arc envelope bound -/

/-- Theorem 1.2 (`\label{thm31}`): for every $\varepsilon > 0$ there exists $C > 0$ such that
uniformly for all $P \ge 1$, $w \ge 1$, and $\alpha \in [0, 1]$ at $H = \sqrt{P}$,
$\|F_w(\alpha)\| \le C (\sqrt{P}\, P (\log P) \Upsilon_w(\alpha) + P^{1 + \varepsilon})$. -/
theorem norm_cubicDiffWeylSum_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ w ≥ 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
        C * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α + P ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C_maj, hCmaj, hmaj⟩ := norm_cubicDiffWeylSum_majorArcs_le ε hε
  obtain ⟨C_min, hCmin, hmin⟩ := norm_cubicDiffWeylSum_minorArcs_le ε hε
  set C : ℝ := max C_maj C_min
  have hC_pos : 0 < C := lt_of_lt_of_le hCmaj (le_max_left _ _)
  refine ⟨C, hC_pos, fun P hP w hw α hα ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hups_nn : 0 ≤ Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P) hP_pos.le) (Real.log_nonneg hP))
      (upsilonWeight_nonneg P (Real.sqrt_nonneg P) w α)
  by_cases hM : α ∈ cubeMajorArcs P (Real.sqrt P)
  · exact (hmaj P hP w hw α hM).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm : α ∈ cubeMinorArcs P (Real.sqrt P) := ⟨hα, hM⟩
    calc ‖cubicDiffWeylSum P (Real.sqrt P) w α‖
        ≤ C_min * P ^ (1 + ε) := hmin P hP w hw α hm
      _ ≤ C * P ^ (1 + ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C * (Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) w α + P ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hups_nn) hC_pos.le

/-! ### Theorem 1.3 (`\label{thm32}`): Pruned primorial-sieved bound -/

private lemma norm_cubicDiffWeylSum_le_trivial_primorial {P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ‖cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α‖ ≤ 2 * Real.sqrt P * P := by
  rw [cubicDiffWeylSum_def]
  have hinner : ∀ h ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊,
      ‖∑ x ∈ (dyadicNatInterval P).filter
            (fun x ↦ Nat.gcd (Nat.gcd x h) (cubePrimorial P) = 1),
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ≤
        2 * P := fun h _ ↦ (norm_sum_le _ _).trans (by
      simp only [norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
        (by rw [dyadicNatInterval_def, Nat.card_Ioc]; omega))).trans
        (Nat.floor_le (by positivity)))
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hinner)).trans
    ((by simp [Nat.card_Icc] : ∑ _h ∈ Finset.Icc 1 ⌊Real.sqrt P⌋₊, (2 * P) =
        (⌊Real.sqrt P⌋₊ : ℝ) * (2 * P)).trans_le
      ((mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg P))
        (by positivity)).trans_eq (by ring)))

/-- Theorem 1.3 (`\label{thm32}`): for every $\varepsilon > 0$ there exists $C > 0$ such that
uniformly for all $P \ge 1$ and $\alpha \in [0, 1]$ at $H = \sqrt{P}$ and $\varpi =
\prod_{p \le P^{1/4}} p$,
$\|F_\varpi(\alpha)\| \le C (\sqrt{P}\, P (\log P) \Xi(\alpha) + P^{1 + \varepsilon})$. -/
theorem norm_cubicDiffWeylSum_primorial_le :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α‖ ≤
        C * (Real.sqrt P * P * Real.log P * xiWeight P (Real.sqrt P) α + P ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hthm31⟩ := norm_cubicDiffWeylSum_le ε hε
  obtain ⟨C_log, hC_log_ge1, hlog_le⟩ := exists_log_add_one_pow_le_rpow (k := 1) hε
  set C_large : ℝ := max (3 * C₁) (C₁ * ((2 : ℝ) ^ 36 * C_log + 1))
  set C_small : ℝ := 2 * (1296 : ℝ) ^ (3 / 2 : ℝ)
  set C : ℝ := max C_large C_small
  have hCs_pos : 0 < C_small := by dsimp [C_small]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hCs_pos (le_max_right _ _)
  refine ⟨C, hC_pos, fun P hP α hα ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hxi_nn : 0 ≤ Real.sqrt P * P * Real.log P * xiWeight P (Real.sqrt P) α :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P) hP_pos.le) (Real.log_nonneg hP))
      (xiWeight_nonneg P (Real.sqrt_nonneg P) α)
  by_cases hP1296 : 1296 ≤ P
  · have h1 := hthm31 P hP (cubePrimorial P) (cubePrimorial_pos P) α hα
    by_cases hN : α ∈ prunedMajorArcs P
    · rw [prunedMajorArcs_def] at hN
      rcases Set.mem_iUnion₂.mp hN with ⟨q, hq, hN_q⟩
      rcases Set.mem_iUnion₂.mp hN_q with ⟨a, ha, hN_qa⟩
      have hups_xi := upsilonWeight_primorial_le_three_mul_xiWeight_of_mem hP1296 hq ha hN_qa
      have hstep : C₁ * (Real.sqrt P * P * Real.log P *
            upsilonWeight P (Real.sqrt P) (cubePrimorial P) α + P ^ (1 + ε)) ≤
          3 * C₁ * (Real.sqrt P * P * Real.log P * xiWeight P (Real.sqrt P) α + P ^ (1 + ε)) := by
        have hmul : Real.sqrt P * P * Real.log P *
              upsilonWeight P (Real.sqrt P) (cubePrimorial P) α ≤
            Real.sqrt P * P * Real.log P * (3 * xiWeight P (Real.sqrt P) α) :=
          mul_le_mul_of_nonneg_left hups_xi
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P) hP_pos.le) (Real.log_nonneg hP))
        have hpos_term : 0 ≤ C₁ * P ^ (1 + ε) := by positivity
        nlinarith
      have h3C₁_le : 3 * C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      exact (h1.trans hstep).trans (mul_le_mul_of_nonneg_right h3C₁_le (by positivity))
    · have hups_out := upsilonWeight_le_of_not_mem_prunedMajorArcs hP1296 (cubePrimorial P) hN
      have hH_cancel : Real.sqrt P * P ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP_pos]; norm_num
      have hlogP : Real.log P ≤ C_log * P ^ ε :=
        (by linarith : Real.log P ≤ Real.log P + 1).trans (by simpa using hlog_le P hP)
      have hprod_le : Real.sqrt P * P * Real.log P *
            upsilonWeight P (Real.sqrt P) (cubePrimorial P) α ≤
          (2 : ℝ) ^ 36 * C_log * P ^ (1 + ε) := by
        calc Real.sqrt P * P * Real.log P * upsilonWeight P (Real.sqrt P) (cubePrimorial P) α
            ≤ Real.sqrt P * P * Real.log P * ((2 : ℝ) ^ 36 * P ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hups_out
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P) hP_pos.le) (Real.log_nonneg hP))
          _ = (2 : ℝ) ^ 36 * (Real.sqrt P * P ^ (-(1 / 2 : ℝ))) * P * Real.log P := by ring
          _ = (2 : ℝ) ^ 36 * P * Real.log P := by rw [hH_cancel, mul_one]
          _ ≤ (2 : ℝ) ^ 36 * P * (C_log * P ^ ε) :=
              mul_le_mul_of_nonneg_left hlogP (by positivity)
          _ = (2 : ℝ) ^ 36 * C_log * (P * P ^ ε) := by ring
          _ = (2 : ℝ) ^ 36 * C_log * P ^ (1 + ε) := by
              rw [← Real.rpow_one_add' hP_pos.le (by positivity)]
      have hC_mid : C₁ * ((2 : ℝ) ^ 36 * C_log + 1) ≤ C :=
        (le_max_right _ _).trans (le_max_left _ _)
      calc ‖cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α‖
          ≤ C₁ * ((2 : ℝ) ^ 36 * C_log * P ^ (1 + ε) + P ^ (1 + ε)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add_left hprod_le _) hC₁.le)
        _ = C₁ * ((2 : ℝ) ^ 36 * C_log + 1) * P ^ (1 + ε) := by ring
        _ ≤ C * P ^ (1 + ε) := mul_le_mul_of_nonneg_right hC_mid (by positivity)
        _ ≤ C * (Real.sqrt P * P * Real.log P * xiWeight P (Real.sqrt P) α + P ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hxi_nn) hC_pos.le
  · have hP_lt : P < 1296 := lt_of_not_ge hP1296
    have hP32 : Real.sqrt P * P ≤ (1296 : ℝ) ^ (3 / 2 : ℝ) :=
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hP_pos.ne']; congr 1; norm_num :
        Real.sqrt P * P = P ^ (3 / 2 : ℝ)).trans_le
        (Real.rpow_le_rpow hP_pos.le hP_lt.le (by norm_num))
    have htriv : ‖cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α‖ ≤ C_small :=
      (norm_cubicDiffWeylSum_le_trivial_primorial hP_pos.le α).trans (by dsimp [C_small]; linarith)
    calc ‖cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α‖
        ≤ C_small * 1 := by linarith
      _ ≤ C * P ^ (1 + ε) := mul_le_mul (le_max_right _ _)
          (Real.one_le_rpow hP (by positivity)) zero_le_one hC_pos.le
      _ ≤ C * (Real.sqrt P * P * Real.log P * xiWeight P (Real.sqrt P) α + P ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hxi_nn) hC_pos.le

/-! ### Machine-checked counterexamples to the intermediate inequality on line 324 -/

private lemma three_dvd_cubePrimorial_of_ge {P : ℝ} (hP : 81 ≤ P) :
    3 ∣ cubePrimorial P := by
  have hP_pos : 0 < P := by linarith
  have h3_le : (3 : ℝ) ≤ P ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_mul hP_pos.le]
    norm_num; linarith
  exact prime_dvd_cubePrimorial Nat.prime_three h3_le

/-- Counterexample at $q = 3$ (cube-free) to the intermediate inequality
$\kappa_\varpi(q) \le 2^{\omega(q)} q^{-1/2}$ asserted on line 324: for every $P \ge 81$,
$\kappa_\varpi(3) = 2$ whereas $2^{\omega(3)} \cdot 3^{-1/2} = 2 / \sqrt{3} < 2$. -/
theorem not_kappaWeight_primorial_le_two_pow_omega_at_three {P : ℝ} (hP : 81 ≤ P) :
    (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ 3) ∧
      ¬ (kappaWeight (cubePrimorial P) 3 ≤
          (2 : ℝ) ^ (3 : ℕ).primeFactors.card * (3 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨fun p hp hp3 ↦ ?_, fun hle ↦ ?_⟩
  · have hge : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    have hle3 : p ^ 3 ≤ 3 := Nat.le_of_dvd (by norm_num) hp3
    omega
  · have h3w : 3 ∣ cubePrimorial P := three_dvd_cubePrimorial_of_ge hP
    have hval : kappaWeight (cubePrimorial P) 3 = 2 := by
      simpa using (kappaWeight_prime_pow (cubePrimorial P) Nat.prime_three 1).trans
        (by simp [kappaPrimePow_def, h3w])
    have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
    rw [hval, hpf, Finset.card_singleton, pow_one, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow] at hle
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hle hsqrt_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one] at hmul
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Counterexample at $q = 9$ (also cube-free) to the intermediate inequality
$\kappa_\varpi(q) \le 2^{\omega(q)} q^{-1/2}$ asserted on line 324: for every $P \ge 81$,
$\kappa_\varpi(9) = 1$ whereas $2^{\omega(9)} \cdot 9^{-1/2} = 2 / 3 < 1$. -/
theorem not_kappaWeight_primorial_le_two_pow_omega_at_nine {P : ℝ} (hP : 81 ≤ P) :
    (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ 9) ∧
      ¬ (kappaWeight (cubePrimorial P) 9 ≤
          (2 : ℝ) ^ (9 : ℕ).primeFactors.card * (9 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨fun p hp hp3 ↦ ?_, fun hle ↦ ?_⟩
  · rcases eq_or_lt_of_le hp.two_le with rfl | hp3_gt
    · norm_num at hp3
    · have hge : 27 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega : 3 ≤ p) 3
      have hle9 : p ^ 3 ≤ 9 := Nat.le_of_dvd (by norm_num) hp3
      omega
  · have h3w : 3 ∣ cubePrimorial P := three_dvd_cubePrimorial_of_ge hP
    have hval : kappaWeight (cubePrimorial P) 9 = 1 := by
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9, kappaWeight_prime_pow (cubePrimorial P) Nat.prime_three 2]
      simp [kappaPrimePow_def, h3w]
    have hpf : (9 : ℕ).primeFactors = {3} := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow _ two_ne_zero,
        Nat.Prime.primeFactors Nat.prime_three]
    have h9_half : (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hval, hpf, Finset.card_singleton, pow_one, h9_half] at hle
    linarith

end Papers.arxiv_2409_16795
