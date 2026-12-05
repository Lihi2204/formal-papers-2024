module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.TwoPoleReduction

/-!
# Arithmetic Chain Obstructions and Block Geometry for the Two-Pole Window

Coefficient zero-set characterizations, number-theoretic reduction from `gcd(m, 2n)` to parity of
`m`, necessity of the finite-chain condition in Theorem 1.4 (`main.tex:240-241`), and Ron–Shen
column-block geometry (`twoPoleJMax`, `twoPoleBlockSum`) for the two-pole window
`g(x) = 1 / (x + i) + 1 / (x + i + 1)` from Aleksei Kulikov, *Openness of the frame set on the
hyperbolas* (`arXiv:2404.00585v1`).

## Main declarations

- `Papers.arxiv_2404_00585.twoPoleCoeffA_eq_zero_iff`,
  `Papers.arxiv_2404_00585.twoPoleCoeffB_eq_zero_iff`: half-integer zero sets of the bidiagonal
  coefficients `twoPoleCoeffA` and `twoPoleCoeffB`.
- `Papers.arxiv_2404_00585.not_mem_gaborFrameSet_twoPoleWindow_of_chain`: necessity of Case 2 in
  Theorem 1.4 (`main.tex:240-241`).
- `Papers.arxiv_2404_00585.twoPoleJMax`, `Papers.arxiv_2404_00585.twoPoleBlockSum`,
  `Papers.arxiv_2404_00585.sum_twoPoleBlockSum_le_tsum`: maximal row index per active column
  block and finite block-sum lower bound for the bidiagonal row `ℓ²(ℤ)` series.

## Source correspondence

From `main.tex`:
- Theorem 1.4 necessity and block geometry (`main.tex:239-241`):
  `not_mem_gaborFrameSet_twoPoleWindow_of_chain`, `twoPoleJMax`, `twoPoleBlockSum`,
  `sum_twoPoleBlockSum_le_tsum`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2404_00585

/-! ### Zero Sets, Continuity, and Lipschitz Bounds for `twoPoleCoeffA` and `twoPoleCoeffB` -/

private lemma norm_exp_ofReal_mul_I_sub_one_le' (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg x), sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
      4 * Real.sin (x / 2) ^ 2 := by
    have h2c := Real.cos_two_mul (x / 2)
    have h2s := Real.sin_two_mul (x / 2)
    have hcs := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2c h2s
    have hs2 : Real.sin x * Real.sin x = 4 * Real.sin (x / 2) ^ 2 * Real.cos (x / 2) ^ 2 := by
      rw [h2s]; ring
    have hc2 : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by linarith [hcs]
    rw [h2c, hs2, hc2]
    ring
  rw [htrig]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  linarith

private lemma twoPoleCoeffB_eq_factor (α τ : ℝ) :
    twoPoleCoeffB α τ =
      -(Real.exp (-2 * Real.pi / α) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) *
        twoPoleCoeffA (τ - 1 / α) := by
  rw [twoPoleCoeffB_def, twoPoleCoeffA_def]
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((τ - 1 / α : ℝ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) := by
    rw [← Complex.exp_add]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * ((1 / α : ℝ) : ℂ)) +
        -(2 * Real.pi * Complex.I * ((τ - 1 / α : ℝ) : ℂ)) =
        -(2 * Real.pi * Complex.I * (τ : ℂ)) := by
      push_cast; ring
    rw [harg]
  calc -(Real.exp (-2 * Real.pi / α) : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) +
          Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))))
      = -(Real.exp (-2 * Real.pi / α) : ℂ) *
          (Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) +
            Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((τ - 1 / α : ℝ) : ℂ)))) := by
        rw [hexp]
    _ = _ := by ring

private lemma norm_twoPoleCoeffA_le_two (τ : ℝ) : ‖twoPoleCoeffA τ‖ ≤ 2 := by
  rw [twoPoleCoeffA_def]
  calc ‖(1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ)))‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ)))‖ := norm_add_le _ _
    _ = 2 := by
        rw [norm_one, show -(2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) =
          ((-2 * Real.pi * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
        norm_num

private lemma norm_twoPoleCoeffB_le_two {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    ‖twoPoleCoeffB α τ‖ ≤ 2 := by
  rw [twoPoleCoeffB_eq_factor, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    show -(2 * (Real.pi : ℂ) * Complex.I * ((1 / α : ℝ) : ℂ)) =
      ((-2 * Real.pi * (1 / α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp : Real.exp (-2 * Real.pi / α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hα.le)
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans (norm_twoPoleCoeffA_le_two _)

private lemma norm_twoPoleCoeffA_sub_le (τ₁ τ₂ : ℝ) :
    ‖twoPoleCoeffA τ₁ - twoPoleCoeffA τ₂‖ ≤ 2 * Real.pi * |τ₁ - τ₂| := by
  rw [twoPoleCoeffA_def, twoPoleCoeffA_def, add_sub_add_left_eq_sub]
  have hrew : Complex.exp (-(2 * Real.pi * Complex.I * (τ₁ : ℂ))) -
      Complex.exp (-(2 * Real.pi * Complex.I * (τ₂ : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (τ₂ : ℂ))) *
        (Complex.exp (((-2 * Real.pi * (τ₁ - τ₂) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (τ₂ : ℂ)) +
        ((-2 * Real.pi * (τ₁ - τ₂) : ℝ) : ℂ) * Complex.I =
        -(2 * Real.pi * Complex.I * (τ₁ : ℂ)) := by
      push_cast; ring
    rw [harg]
  rw [hrew, norm_mul, show -(2 * (Real.pi : ℂ) * Complex.I * (τ₂ : ℂ)) =
    ((-2 * Real.pi * τ₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_exp_ofReal_mul_I_sub_one_le' _).trans ?_
  rw [abs_mul, show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
    abs_of_pos (mul_pos two_pos Real.pi_pos)]

private lemma norm_twoPoleCoeffB_sub_le {α : ℝ} (hα : 0 < α) (τ₁ τ₂ : ℝ) :
    ‖twoPoleCoeffB α τ₁ - twoPoleCoeffB α τ₂‖ ≤ 2 * Real.pi * |τ₁ - τ₂| := by
  rw [twoPoleCoeffB_eq_factor, twoPoleCoeffB_eq_factor, ← mul_sub, norm_mul, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    show -(2 * (Real.pi : ℂ) * Complex.I * ((1 / α : ℝ) : ℂ)) =
      ((-2 * Real.pi * (1 / α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp : Real.exp (-2 * Real.pi / α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hα.le)
  refine (mul_le_of_le_one_left (norm_nonneg _) hexp).trans ?_
  simpa only [sub_sub_sub_cancel_right] using norm_twoPoleCoeffA_sub_le (τ₁ - 1 / α) (τ₂ - 1 / α)

/-- `twoPoleCoeffA τ = 0` if and only if `τ` is a half-integer `s + 1 / 2` (`s ∈ ℤ`). -/
theorem twoPoleCoeffA_eq_zero_iff (τ : ℝ) :
    twoPoleCoeffA τ = 0 ↔ ∃ s : ℤ, τ = (s : ℝ) + 1 / 2 := by
  rw [twoPoleCoeffA_def]
  constructor
  · intro h
    have hexp : Complex.exp (((1 / 2 - τ : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      have h1 : Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) = -1 := by
        linear_combination h
      have harg : (((1 / 2 - τ : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) =
          -(2 * Real.pi * Complex.I * (τ : ℂ)) + (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, h1, Complex.exp_pi_mul_I]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hnz : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq_c : ((1 / 2 - τ : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      simpa using mul_right_cancel₀ hnz hn
    have heq_r : 1 / 2 - τ = (n : ℝ) := Complex.ofReal_injective heq_c
    refine ⟨-n, ?_⟩
    push_cast; linarith
  · rintro ⟨s, rfl⟩
    have harg : -(2 * (Real.pi : ℂ) * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ)) =
        ((-s - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring

/-- `twoPoleCoeffB α τ = 0` if and only if `1 / α - τ` is a half-integer `s + 1 / 2` (`s ∈ ℤ`). -/
theorem twoPoleCoeffB_eq_zero_iff (α τ : ℝ) :
    twoPoleCoeffB α τ = 0 ↔ ∃ s : ℤ, 1 / α - τ = (s : ℝ) + 1 / 2 := by
  rw [twoPoleCoeffB_eq_factor]
  have hc : -(Real.exp (-2 * Real.pi / α) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
      (Complex.exp_ne_zero _)
  rw [mul_eq_zero, or_iff_right hc, twoPoleCoeffA_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨-t - 1, ?_⟩
    push_cast; linarith
  · rintro ⟨s, hs⟩
    refine ⟨-s - 1, ?_⟩
    push_cast; linarith

/-- Continuity of `twoPoleCoeffA`. -/
theorem continuous_twoPoleCoeffA : Continuous twoPoleCoeffA := by
  have heq : twoPoleCoeffA =
      fun τ : ℝ ↦ 1 + Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) :=
    funext twoPoleCoeffA_def
  rw [heq]; fun_prop

/-- Continuity of `twoPoleCoeffB α`. -/
theorem continuous_twoPoleCoeffB (α : ℝ) : Continuous (twoPoleCoeffB α) := by
  have heq : twoPoleCoeffB α = fun τ : ℝ ↦
      -(Real.exp (-2 * Real.pi / α) : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) +
          Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ)))) :=
    funext (twoPoleCoeffB_def α)
  rw [heq]; fun_prop

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hcongr : (fun x : ℝ ↦ ∑ i ∈ insert a t, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Reduction of the `gcd(m, 2n)` Condition to Parity of `m` (`main.tex:240-241`) -/

private def hasParityObstruction (α β : ℝ) : Prop :=
  ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
    β + (n : ℝ) * (1 / α - β) = (m : ℝ) ∧
    if m % 2 = 1 then
      ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
    else
      ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β

private lemma parity_of_gcd_obstruction {α β : ℝ} {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (heq : (n : ℝ) / α = ((n : ℝ) - 1) * β + (m : ℝ))
    (hcond : if Nat.gcd m (2 * n) = 1 then ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
      else ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β) :
    hasParityObstruction α β := by
  have hδ : β + (n : ℝ) * (1 / α - β) = (m : ℝ) := by
    rw [div_eq_mul_one_div] at heq; linarith
  by_cases hm_odd : m % 2 = 1
  · by_cases hlt : ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
    · exact ⟨n, m, hn1, hm1, hδ, by rw [ite_eq_left hm_odd]; exact hlt⟩
    · have hgcd_ne : Nat.gcd m (2 * n) ≠ 1 := by
        intro hg1
        rw [ite_eq_left hg1] at hcond
        exact hlt hcond
      have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
      have hβ_eq : β = (m : ℝ) / 2 := by
        rw [ite_eq_right hgcd_ne] at hcond
        push Not at hlt
        linarith
      let g : ℕ := Nat.gcd m n
      have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m n
      have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right m n
      have hg_ne1 : g ≠ 1 := by
        intro hg1
        have hcop2 : Nat.Coprime m 2 := by
          rw [Nat.Coprime]
          have hd2 : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
          have hd_m : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
          have hle : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd two_pos hd2
          interval_cases hval : Nat.gcd m 2
          · simp at hd_m; omega
          · rfl
          · obtain ⟨q, rfl⟩ := hd_m; omega
        exact hgcd_ne (Nat.Coprime.mul_right hcop2 hg1)
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
        intro hg0; rw [hg0] at hg_dvd_m; simp at hg_dvd_m; omega)
      have hg_odd : g % 2 = 1 := by
        obtain ⟨q, hq⟩ := hg_dvd_m
        by_contra hge
        have hg_ev : g % 2 = 0 := by omega
        have hmul_ev : (g * q) % 2 = 0 := by rw [Nat.mul_mod, hg_ev, zero_mul, Nat.zero_mod]
        omega
      have hg_ge3 : 3 ≤ g := by omega
      let n' : ℕ := n / g
      let m' : ℕ := m / g
      have hn_eq : n = g * n' := (Nat.mul_div_cancel' hg_dvd_n).symm
      have hm_g : m = g * m' := (Nat.mul_div_cancel' hg_dvd_m).symm
      have hn'1 : 1 ≤ n' := by
        rcases Nat.eq_zero_or_pos n' with hn'0 | hn'pos
        · exfalso; rw [hn'0, mul_zero] at hn_eq; omega
        · exact hn'pos
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with hm'0 | hm'pos
        · exfalso; rw [hm'0, mul_zero] at hm_g; omega
        · exact hm'pos
      have hm'_odd : m' % 2 = 1 := by
        by_contra hme
        have hm'_ev : m' % 2 = 0 := by omega
        have hmul_ev : (g * m') % 2 = 0 := by rw [Nat.mul_mod, hm'_ev, mul_zero, Nat.zero_mod]
        omega
      have hn'δ : (n' : ℝ) * (1 / α - β) = (m' : ℝ) / 2 := by
        have h1 : (g : ℝ) * ((n' : ℝ) * (1 / α - β)) = (g : ℝ) * ((m' : ℝ) / 2) := by
          have hn_r : (n : ℝ) = (g : ℝ) * (n' : ℝ) := by exact_mod_cast hn_eq
          have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_g
          rw [← mul_assoc, ← hn_r, ← mul_div_assoc, ← hm_r]
          linarith [hδ, hβ_eq]
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) h1
      let c : ℕ := (g + 1) / 2
      have hc2 : 2 * c = g + 1 := by dsimp only [c]; omega
      let m'' : ℕ := c * m'
      have hm''1 : 1 ≤ m'' := by
        have hc1 : 1 ≤ c := by dsimp only [c]; omega
        exact Nat.mul_le_mul hc1 hm'1
      have hm''_eq : β + (n' : ℝ) * (1 / α - β) = (m'' : ℝ) := by
        have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_g
        have hc_r : (2 : ℝ) * (c : ℝ) = (g : ℝ) + 1 := by exact_mod_cast hc2
        have hm''_r : (m'' : ℝ) = (c : ℝ) * (m' : ℝ) := by dsimp only [m'']; push_cast; rfl
        rw [hn'δ, hβ_eq, hm_r, hm''_r]
        nlinarith
      refine ⟨n', m'', hn'1, hm''1, hm''_eq, ?_⟩
      by_cases hc_odd : c % 2 = 1
      · have hg_ge5 : 5 ≤ g := by omega
        have hm''_odd : m'' % 2 = 1 := by
          dsimp only [m'']
          rw [Nat.mul_mod, hc_odd, hm'_odd]
        rw [ite_eq_left hm''_odd]
        have hm''_div : 2 * (m'' / 2) + 1 = m'' := by omega
        have hm''_r : 2 * (((m'' / 2 : ℕ) : ℝ) + 1 / 2) = (c : ℝ) * (m' : ℝ) := by
          have h1 : (m'' : ℝ) = 2 * ((m'' / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hm''_div.symm
          have h2 : (m'' : ℝ) = (c : ℝ) * (m' : ℝ) := by dsimp only [m'']; push_cast; rfl
          linarith
        have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_g
        have hc_r : (2 : ℝ) * (c : ℝ) = (g : ℝ) + 1 := by exact_mod_cast hc2
        have hg5_r : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge5
        have hm'1_r : (1 : ℝ) ≤ (m' : ℝ) := Nat.one_le_cast.mpr hm'1
        rw [hβ_eq, hm_r]
        nlinarith
      · have hc_even : c % 2 = 0 := by omega
        have hm''_even : m'' % 2 = 0 := by
          dsimp only [m'']
          rw [Nat.mul_mod, hc_even, zero_mul, Nat.zero_mod]
        have hm''_not_odd : m'' % 2 ≠ 1 := by omega
        rw [ite_eq_right hm''_not_odd]
        have hm''_div : 2 * (m'' / 2) = m'' := by omega
        have hm''_r : 2 * ((m'' / 2 : ℕ) : ℝ) = (c : ℝ) * (m' : ℝ) := by
          have h1 : (m'' : ℝ) = 2 * ((m'' / 2 : ℕ) : ℝ) := by exact_mod_cast hm''_div.symm
          have h2 : (m'' : ℝ) = (c : ℝ) * (m' : ℝ) := by dsimp only [m'']; push_cast; rfl
          linarith
        have hm_r : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hm_g
        have hc_r : (2 : ℝ) * (c : ℝ) = (g : ℝ) + 1 := by exact_mod_cast hc2
        have hg3_r : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge3
        have hm'1_r : (1 : ℝ) ≤ (m' : ℝ) := Nat.one_le_cast.mpr hm'1
        rw [hβ_eq, hm_r]
        nlinarith
  · have hgcd_ne : Nat.gcd m (2 * n) ≠ 1 := by
      intro hg1
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2g : 2 ∣ Nat.gcd m (2 * n) := Nat.dvd_gcd h2m (dvd_mul_right 2 n)
      rw [hg1] at h2g; omega
    rw [ite_eq_right hgcd_ne] at hcond
    exact ⟨n, m, hn1, hm1, hδ, by rw [ite_eq_right hm_odd]; exact hcond⟩

/-! ### Necessity of Case 2: Finite Chain Obstructions (`n = 1` and `n ≥ 2`) -/

private lemma exists_halfInt_in_range {m : ℕ} {β : ℝ}
    (hpar : if m % 2 = 1 then ((m / 2 : ℕ) : ℝ) + 1 / 2 < β else ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β) :
    ∃ s : ℤ, (m : ℝ) - β ≤ (s : ℝ) + 1 / 2 ∧ (s : ℝ) + 1 / 2 < β := by
  by_cases hm_odd : m % 2 = 1
  · rw [ite_eq_left hm_odd] at hpar
    have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
    refine ⟨((m / 2 : ℕ) : ℤ), ?_, ?_⟩ <;> simp only [Int.cast_natCast] <;> linarith
  · rw [ite_eq_right hm_odd] at hpar
    have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m = 2 * (m / 2))
    refine ⟨((m / 2 : ℕ) : ℤ) - 1, ?_, ?_⟩ <;>
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one] <;> linarith

private lemma colIndex_eq_on_chain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    {n : ℕ} (hn1 : 1 ≤ n) {τ₀ : ℝ}
    (hτ_lo : 1 / α - β < τ₀) (hτ_hi : τ₀ < β - ((n : ℝ) - 1) * (1 / α - β)) :
    let δ : ℝ := 1 / α - β
    let ξ₀ : ℝ := α * τ₀
    ∃ η₀ : ℝ, 0 < η₀ ∧ Ioo (ξ₀ - η₀) (ξ₀ + η₀) ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ ξ ∈ Ioo (ξ₀ - η₀) (ξ₀ + η₀),
        (∀ j : ℤ, j < 0 → twoPoleColIndex α β ξ j ≤ -1) ∧
        (∀ j : ℤ, 0 ≤ j → j < (n : ℤ) →
          twoPoleColIndex α β ξ j = j ∧
            |twoPoleTau α β ξ j - (τ₀ + (j : ℝ) * δ)| ≤ |ξ - ξ₀| / α) ∧
        (∀ j : ℤ, (n : ℤ) ≤ j → (n : ℤ) ≤ twoPoleColIndex α β ξ j) := by
  intro δ ξ₀
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hτ_pos : 0 < τ₀ := hδ_pos.trans hτ_lo
  have hτ_lt_inv : τ₀ < 1 / α := by
    have hnn : 0 ≤ ((n : ℝ) - 1) * δ := mul_nonneg (by linarith) hδ_pos.le
    have hβ_lt : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  have hξ₀_pos : 0 < ξ₀ := mul_pos hα hτ_pos
  have hξ₀_lt1 : ξ₀ < 1 := by
    dsimp only [ξ₀]
    calc α * τ₀ < α * (1 / α) := mul_lt_mul_of_pos_left hτ_lt_inv hα
      _ = 1 := mul_one_div_cancel hα.ne'
  let m₁ : ℝ := α * (τ₀ - δ)
  let m₂ : ℝ := α * (β - ((n : ℝ) - 1) * δ - τ₀)
  have hm₁_pos : 0 < m₁ := mul_pos hα (sub_pos.mpr hτ_lo)
  have hm₂_pos : 0 < m₂ := mul_pos hα (sub_pos.mpr hτ_hi)
  let η₀ : ℝ := min (min (ξ₀ / 2) ((1 - ξ₀) / 2)) (min (m₁ / 2) (m₂ / 2))
  have hη₀_pos : 0 < η₀ :=
    lt_min (lt_min (half_pos hξ₀_pos) (half_pos (sub_pos.mpr hξ₀_lt1)))
      (lt_min (half_pos hm₁_pos) (half_pos hm₂_pos))
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have hαδ_eq : α * β = 1 - α * δ := by
    dsimp only [δ]; field_simp [hα.ne']; ring
  refine ⟨η₀, hη₀_pos, fun ξ hξ ↦ ⟨?_, ?_⟩, fun ξ hξ ↦ ?_⟩
  · have h1 : η₀ ≤ ξ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hξ.1]
  · have h2 : η₀ ≤ (1 - ξ₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hξ.2]
  · have hξ_m₁ : |ξ - ξ₀| < m₁ / 2 := by
      rw [abs_lt]
      have hle : η₀ ≤ m₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hξ_m₂ : |ξ - ξ₀| < m₂ / 2 := by
      rw [abs_lt]
      have hle : η₀ ≤ m₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    refine ⟨fun j hj ↦ ?_, fun j hj0 hjn ↦ ?_, fun j hjn ↦ ?_⟩
    · have hj_le : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have hprod_le : α * β * (j : ℝ) ≤ -(α * β) := by nlinarith
      have hlt_neg1 : α * β * (j : ℝ) - ξ < -1 := by
        have hid : -(α * β) - ξ₀ = -1 - m₁ := by
          dsimp only [ξ₀, m₁]; rw [hαδ_eq]; ring
        have hd := (abs_lt.mp hξ_m₁).1
        linarith
      have hfl : ⌊α * β * (j : ℝ) - ξ⌋ ≤ -2 := by
        by_contra hge
        have hge1 : (-1 : ℤ) ≤ ⌊α * β * (j : ℝ) - ξ⌋ := by omega
        have hge_r : (-1 : ℝ) ≤ α * β * (j : ℝ) - ξ :=
          (by exact_mod_cast hge1 : (-1 : ℝ) ≤ (⌊α * β * (j : ℝ) - ξ⌋ : ℝ)).trans
            (Int.floor_le _)
        linarith
      rw [twoPoleColIndex_def]
      omega
    · have hj0_r : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
      have hjn_r : (j : ℝ) ≤ (n : ℝ) - 1 := by
        have h1 : j ≤ (n : ℤ) - 1 := by omega
        exact_mod_cast h1
      have hid : α * β * (j : ℝ) - ξ =
          (j : ℝ) - α * (τ₀ + (j : ℝ) * δ) + (ξ₀ - ξ) := by
        dsimp only [ξ₀]; rw [hαδ_eq]; ring
      have h_upper : α * β * (j : ℝ) - ξ < (j : ℝ) := by
        have h1 : m₁ ≤ α * (τ₀ + (j : ℝ) * δ) := by
          dsimp only [m₁]; nlinarith
        have hd := (abs_lt.mp hξ_m₁).1
        linarith
      have h_lower : (j : ℝ) - 1 < α * β * (j : ℝ) - ξ := by
        have h1 : α * (τ₀ + (j : ℝ) * δ) ≤ 1 - m₂ := by
          dsimp only [m₂]
          have hα1 : α * (1 / α) = 1 := mul_one_div_cancel hα.ne'
          have hδ_def : β = 1 / α - δ := by dsimp only [δ]; ring
          rw [hδ_def]
          nlinarith
        have hd := (abs_lt.mp hξ_m₂).2
        linarith
      have hfl_lt : ⌊α * β * (j : ℝ) - ξ⌋ < j := Int.floor_lt.mpr h_upper
      have hfl_ge : j - 1 ≤ ⌊α * β * (j : ℝ) - ξ⌋ :=
        Int.le_floor.mpr (by push_cast; exact h_lower.le)
      have hcol : twoPoleColIndex α β ξ j = j := by
        rw [twoPoleColIndex_def]; omega
      refine ⟨hcol, ?_⟩
      rw [twoPoleTau_def, hcol]
      have htau_eq : (ξ + (j : ℝ) - α * β * (j : ℝ)) / α - (τ₀ + (j : ℝ) * δ) =
          (ξ - ξ₀) / α := by
        dsimp only [ξ₀]; rw [hαδ_eq]; field_simp [hα.ne']; ring
      rw [htau_eq, abs_div, abs_of_pos hα]
    · have hjn_r : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjn
      have hprod_ge : α * β * (n : ℝ) ≤ α * β * (j : ℝ) :=
        mul_le_mul_of_nonneg_left hjn_r hαβ_pos.le
      have hid_n : α * β * (n : ℝ) - ξ₀ = (n : ℝ) - 1 + m₂ := by
        dsimp only [ξ₀, m₂]
        have hα1 : α * (1 / α) = 1 := mul_one_div_cancel hα.ne'
        have hδ_def : β = 1 / α - δ := by dsimp only [δ]; ring
        rw [hαδ_eq, hδ_def]
        nlinarith
      have hgt : (n : ℝ) - 1 < α * β * (j : ℝ) - ξ := by
        have hd := (abs_lt.mp hξ_m₂).2
        linarith
      have hfl_ge : (n : ℤ) - 1 ≤ ⌊α * β * (j : ℝ) - ξ⌋ :=
        Int.le_floor.mpr (by push_cast; exact hgt.le)
      rw [twoPoleColIndex_def]
      omega

/-- Necessity of Case 2 in Theorem 1.4 (`main.tex:240-241`): if `(α, β)` satisfies the arithmetic
chain inequality for some `n, m ≥ 1` in the subcritical region `α > 0, β > 0, α β < 1`, then
`(α, β) ∉ ℱ_{twoPoleWindow}`. -/
theorem not_mem_gaborFrameSet_twoPoleWindow_of_chain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsub : α * β < 1) {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (heq : (n : ℝ) / α = ((n : ℝ) - 1) * β + (m : ℝ))
    (hcond : if Nat.gcd m (2 * n) = 1 then ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
      else ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow := by
  obtain ⟨n, m, hn1, _, hm_eq, hcond⟩ := parity_of_gcd_obstruction hn1 hm1 heq hcond
  let δ : ℝ := 1 / α - β
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  obtain ⟨s, hs_lo, hs_hi⟩ := exists_halfInt_in_range hcond
  let h : ℝ := (s : ℝ) + 1 / 2
  change (m : ℝ) - β ≤ h at hs_lo
  change h < β at hs_hi
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hm_inv : 1 / α = (m : ℝ) := by
      rw [Nat.cast_one, one_mul] at hm_eq; linarith
    refine not_mem_gaborFrameSet_twoPoleWindow_of_inv_alpha_nat_small hα hm_inv fun ε hε ↦ ?_
    let σ : ℝ := min ((β - h) / 2) (Real.sqrt ε / (4 * Real.pi))
    have hσ_pos : 0 < σ :=
      lt_min (half_pos (sub_pos.mpr hs_hi))
        (div_pos (Real.sqrt_pos.mpr hε) (mul_pos (by norm_num) Real.pi_pos))
    have hσ_lt : σ < β - h :=
      (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hs_hi))
    let τ₀ : ℝ := h + σ
    have hτ_lo : δ < τ₀ := by
      dsimp only [δ, τ₀]; linarith [hm_inv, hs_lo]
    have hτ_hi : τ₀ < β - (((1 : ℕ) : ℝ) - 1) * δ := by
      dsimp only [τ₀]; norm_num; linarith
    obtain ⟨η₀, hη₀_pos, hsub₀, hchain⟩ :=
      colIndex_eq_on_chain hα hβ hsub le_rfl hτ_lo hτ_hi
    let η : ℝ := min η₀ (α * (Real.sqrt ε / (4 * Real.pi)))
    have hη_pos : 0 < η :=
      lt_min hη₀_pos
        (mul_pos hα (div_pos (Real.sqrt_pos.mpr hε) (mul_pos (by norm_num) Real.pi_pos)))
    have hη_le : η ≤ η₀ := min_le_left _ _
    refine ⟨α * τ₀, η, hη_pos, fun ξ hξ ↦ hsub₀ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩,
      fun ξ hξ j ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have hξ₀ : ξ ∈ Ioo (α * τ₀ - η₀) (α * τ₀ + η₀) :=
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      obtain ⟨hneg, hmid, hge⟩ := hchain ξ hξ₀
      constructor
      · intro h0
        by_contra hj0
        rcases lt_or_gt_of_ne hj0 with hlt | hgt
        · have := hneg j hlt; omega
        · have := hge j (by omega); omega
      · rintro rfl
        exact (hmid 0 le_rfl zero_lt_one).1
    · have hξ₀ : ξ ∈ Ioo (α * τ₀ - η₀) (α * τ₀ + η₀) :=
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have htau := (hchain ξ hξ₀).2.1 0 le_rfl zero_lt_one
      simp only [Int.cast_zero, zero_mul, add_zero] at htau
      have hah0 : twoPoleCoeffA h = 0 := (twoPoleCoeffA_eq_zero_iff h).mpr ⟨s, rfl⟩
      have hnorm : ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖ ≤ Real.sqrt ε := by
        have hlip := norm_twoPoleCoeffA_sub_le (twoPoleTau α β ξ 0) h
        rw [hah0, sub_zero] at hlip
        have htri : |twoPoleTau α β ξ 0 - h| ≤ |twoPoleTau α β ξ 0 - τ₀| + σ := by
          dsimp only [τ₀]
          calc |twoPoleTau α β ξ 0 - h| = |(twoPoleTau α β ξ 0 - (h + σ)) + σ| := by ring_nf
            _ ≤ |twoPoleTau α β ξ 0 - (h + σ)| + |σ| := abs_add_le _ _
            _ = |twoPoleTau α β ξ 0 - (h + σ)| + σ := by rw [abs_of_pos hσ_pos]
        have h1 : |twoPoleTau α β ξ 0 - τ₀| ≤ Real.sqrt ε / (4 * Real.pi) := by
          refine htau.2.trans ?_
          rw [div_le_iff₀ hα]
          have habs : |ξ - α * τ₀| < η := abs_lt.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          have hmin : η ≤ α * (Real.sqrt ε / (4 * Real.pi)) := min_le_right _ _
          linarith
        have h2 : σ ≤ Real.sqrt ε / (4 * Real.pi) := min_le_right _ _
        calc ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖
            ≤ 2 * Real.pi * (|twoPoleTau α β ξ 0 - τ₀| + σ) :=
              hlip.trans (mul_le_mul_of_nonneg_left htri (by positivity))
          _ ≤ 2 * Real.pi * (Real.sqrt ε / (4 * Real.pi) + Real.sqrt ε / (4 * Real.pi)) :=
              mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
          _ = Real.sqrt ε := by field_simp [Real.pi_ne_zero]; ring
      calc ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖ ^ 2
          ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ε := Real.sq_sqrt hε.le
  · refine not_mem_gaborFrameSet_twoPoleWindow_of_bidiag_small hα fun ε hε ↦ ?_
    let τ_base : ℝ := 1 / α - h
    let Z : Finset ℕ := (Finset.range (n - 1)).filter
      (fun r ↦ twoPoleCoeffB α (τ_base + (r : ℝ) * δ) = 0)
    have h0_mem : 0 ∈ Z := by
      simp only [Z, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (twoPoleCoeffB_eq_zero_iff α τ_base).mpr ⟨s, by dsimp only [τ_base, h]; ring⟩
    let r_star : ℕ := Z.max' ⟨0, h0_mem⟩
    have hr_star_mem : r_star ∈ Z := Finset.max'_mem Z ⟨0, h0_mem⟩
    have hr_star_lt : r_star < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr_star_mem).1
    have hb_rstar_zero : twoPoleCoeffB α (τ_base + (r_star : ℝ) * δ) = 0 :=
      (Finset.mem_filter.mp hr_star_mem).2
    have hb_gt_ne : ∀ r : ℕ, r_star < r → r < n - 1 →
        twoPoleCoeffB α (τ_base + (r : ℝ) * δ) ≠ 0 := fun r hgt hlt hzero ↦ by
      have hmem : r ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hzero⟩
      have hle := Finset.le_max' Z r hmem
      omega
    let U : Finset ℕ := Finset.Ico (r_star + 1) (n - 1)
    have hm_min_exists : ∃ m_min : ℝ, 0 < m_min ∧
        ∀ r ∈ U, m_min ≤ ‖twoPoleCoeffB α (τ_base + (r : ℝ) * δ)‖ := by
      by_cases hU : U.Nonempty
      · refine ⟨U.inf' hU (fun r ↦ ‖twoPoleCoeffB α (τ_base + (r : ℝ) * δ)‖), ?_,
          fun r hr ↦ Finset.inf'_le _ hr⟩
        rw [Finset.lt_inf'_iff]
        intro r hr
        rw [Finset.mem_Ico] at hr
        exact norm_pos_iff.mpr (hb_gt_ne r (by omega) hr.2)
      · exact ⟨1, zero_lt_one, fun r hr ↦ absurd ⟨r, hr⟩ hU⟩
    obtain ⟨m_min, hm_min_pos, hm_min_le⟩ := hm_min_exists
    let W_max : ℝ := (4 / m_min + 1) ^ n
    have h1le4 : 1 ≤ 4 / m_min + 1 := le_add_of_nonneg_left (by positivity)
    have hW_pos : 1 ≤ W_max := one_le_pow₀ h1le4
    have hW_gt0 : 0 < W_max := zero_lt_one.trans_le hW_pos
    let σ : ℝ := min (min ((β - h) / 2) (m_min / (4 * Real.pi)))
      (Real.sqrt (ε / 8) / (2 * Real.pi * W_max))
    have hσ_pos : 0 < σ :=
      lt_min (lt_min (half_pos (sub_pos.mpr hs_hi))
        (div_pos hm_min_pos (mul_pos (by norm_num) Real.pi_pos)))
        (div_pos (Real.sqrt_pos.mpr (by positivity))
          (mul_pos (mul_pos two_pos Real.pi_pos) hW_gt0))
    have hσ_lt : σ < β - h :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (sub_pos.mpr hs_hi))
    let τ₀ : ℝ := τ_base - σ
    have hτ_lo : δ < τ₀ := by
      dsimp only [τ₀, τ_base, δ]; linarith
    have hτ_hi : τ₀ < β - ((n : ℝ) - 1) * δ := by
      have hm_nδ : (n : ℝ) * δ = (m : ℝ) - β := by linarith
      dsimp only [τ₀, τ_base]
      have h1 : 1 / α = β + δ := by dsimp only [δ]; ring
      linarith [hs_lo]
    obtain ⟨η₀, hη₀_pos, hsub₀, hchain⟩ :=
      colIndex_eq_on_chain hα hβ hsub (by omega : 1 ≤ n) hτ_lo hτ_hi
    have hb_τ₀_lb : ∀ r ∈ U, m_min / 2 ≤ ‖twoPoleCoeffB α (τ₀ + (r : ℝ) * δ)‖ := fun r hr ↦ by
      have hbase := hm_min_le r hr
      have hlip := norm_twoPoleCoeffB_sub_le hα (τ_base + (r : ℝ) * δ) (τ₀ + (r : ℝ) * δ)
      have hdiff : |(τ_base + (r : ℝ) * δ) - (τ₀ + (r : ℝ) * δ)| = σ := by
        rw [show (τ_base + (r : ℝ) * δ) - (τ₀ + (r : ℝ) * δ) = σ by dsimp only [τ₀]; ring,
          abs_of_pos hσ_pos]
      rw [hdiff] at hlip
      have htri := norm_sub_norm_le (twoPoleCoeffB α (τ_base + (r : ℝ) * δ))
        (twoPoleCoeffB α (τ₀ + (r : ℝ) * δ))
      have hσ_m : 2 * Real.pi * σ ≤ m_min / 2 := by
        have h1 : σ ≤ m_min / (4 * Real.pi) := (min_le_left _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)] at h1
        linarith
      linarith
    let w_nat : ℕ → ℂ := fun k ↦
      Nat.recOn k 0 fun j wj ↦
        if j < r_star then 0
        else if j = r_star then 1
        else if j < n - 1 then
          -(twoPoleCoeffA (τ₀ + (j : ℝ) * δ) / twoPoleCoeffB α (τ₀ + (j : ℝ) * δ)) * wj
        else 0
    have hw_nat_eq_zero_of_le : ∀ k : ℕ, k ≤ r_star → w_nat k = 0 := by
      intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        have hj : j < r_star := by omega
        simp [w_nat, hj]
    have hw_nat_rstar1 : w_nat (r_star + 1) = 1 := by
      simp [w_nat]
    have hw_nat_step : ∀ j : ℕ, r_star + 1 ≤ j → j < n - 1 →
        w_nat (j + 1) =
          -(twoPoleCoeffA (τ₀ + (j : ℝ) * δ) / twoPoleCoeffB α (τ₀ + (j : ℝ) * δ)) * w_nat j := by
      intro j hj1 hj2
      have hnot_lt : ¬ j < r_star := by omega
      have hne : j ≠ r_star := by omega
      simp [w_nat, hnot_lt, hne, hj2]
    have hw_nat_bound : ∀ k : ℕ, k ≤ n - 1 → ‖w_nat k‖ ≤ (4 / m_min + 1) ^ k := by
      intro k hk
      induction k with
      | zero => simp [w_nat]
      | succ j ih =>
        by_cases hj1 : j < r_star
        · rw [hw_nat_eq_zero_of_le (j + 1) (by omega), norm_zero]; positivity
        · by_cases hj2 : j = r_star
          · subst hj2
            rw [hw_nat_rstar1, norm_one]
            exact one_le_pow₀ h1le4
          · have hlt_n1 : j < n - 1 := by omega
            rw [hw_nat_step j (by omega) hlt_n1, norm_mul, norm_neg, norm_div]
            have hja : ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ)‖ ≤ 2 := norm_twoPoleCoeffA_le_two _
            have hjb : m_min / 2 ≤ ‖twoPoleCoeffB α (τ₀ + (j : ℝ) * δ)‖ :=
              hb_τ₀_lb j (Finset.mem_Ico.mpr ⟨by omega, hlt_n1⟩)
            have hrat : ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ)‖ /
                ‖twoPoleCoeffB α (τ₀ + (j : ℝ) * δ)‖ ≤ 4 / m_min + 1 := by
              have hdiv : ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ)‖ /
                  ‖twoPoleCoeffB α (τ₀ + (j : ℝ) * δ)‖ ≤ 2 / (m_min / 2) :=
                div_le_div₀ zero_le_two hja (half_pos hm_min_pos) hjb
              have heq4 : 2 / (m_min / 2) = 4 / m_min := by ring
              linarith
            rw [pow_succ']
            exact mul_le_mul hrat (ih (by omega)) (norm_nonneg _) (by positivity)
    let N_cap : ℕ := n - 1
    let w : ℤ → ℂ := fun k ↦
      if 1 ≤ k ∧ k ≤ (N_cap : ℤ) then w_nat k.toNat else 0
    have hw_supp : ∀ k : ℤ, k ∉ Finset.Icc (1 : ℤ) N_cap → w k = 0 := fun k hk ↦ by
      dsimp only [w]
      exact ite_eq_right fun h12 ↦ hk (Finset.mem_Icc.mpr h12)
    have hw_rstar1 : w ((r_star + 1 : ℕ) : ℤ) = 1 := by
      have h1 : (1 : ℤ) ≤ ((r_star + 1 : ℕ) : ℤ) ∧ ((r_star + 1 : ℕ) : ℤ) ≤ (N_cap : ℤ) := by
        dsimp only [N_cap]; omega
      dsimp only [w]
      rw [ite_eq_left h1]
      simpa using hw_nat_rstar1
    have hw_ge_one : 1 ≤ ∑ k ∈ Finset.Icc (1 : ℤ) N_cap, ‖w k‖ ^ 2 := by
      have hmem : ((r_star + 1 : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) N_cap := by
        rw [Finset.mem_Icc]; dsimp only [N_cap]; omega
      calc (1 : ℝ) = ‖w ((r_star + 1 : ℕ) : ℤ)‖ ^ 2 := by rw [hw_rstar1, norm_one, one_pow]
        _ ≤ ∑ k ∈ Finset.Icc (1 : ℤ) N_cap, ‖w k‖ ^ 2 :=
            Finset.single_le_sum (f := fun k : ℤ ↦ ‖w k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    have hw_pos : 0 < ∑ k ∈ Finset.Icc (1 : ℤ) N_cap, ‖w k‖ ^ 2 :=
      zero_lt_one.trans_le hw_ge_one
    have hsum_at_ξ₀ : ∑ j ∈ Finset.Icc (0 : ℤ) N_cap,
        ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ) * w j +
          twoPoleCoeffB α (τ₀ + (j : ℝ) * δ) * w (j + 1)‖ ^ 2 ≤ ε / 4 := by
      have hterm_le : ∀ j ∈ Finset.Icc (0 : ℤ) N_cap,
          ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ) * w j +
            twoPoleCoeffB α (τ₀ + (j : ℝ) * δ) * w (j + 1)‖ ^ 2 ≤
            if j = (r_star : ℤ) ∨ j = (N_cap : ℤ) then ε / 8 else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        let jr : ℕ := j.toNat
        have hjr_eq : (jr : ℤ) = j := Int.toNat_of_nonneg hj.1
        have hjr_le : jr ≤ N_cap := by omega
        by_cases hj_lt : jr < r_star
        · have hnot : ¬ (j = (r_star : ℤ) ∨ j = (N_cap : ℤ)) := by dsimp only [N_cap]; omega
          rw [ite_eq_right hnot]
          have hwj : w j = 0 := by
            dsimp only [w]
            split_ifs with h1
            · exact hw_nat_eq_zero_of_le jr (by omega)
            · rfl
          have hwj1 : w (j + 1) = 0 := by
            dsimp only [w]
            split_ifs with h1
            · have htn : (j + 1).toNat = jr + 1 := by omega
              rw [htn]; exact hw_nat_eq_zero_of_le (jr + 1) (by omega)
            · rfl
          rw [hwj, hwj1, mul_zero, mul_zero, add_zero, norm_zero, sq, mul_zero]
        · by_cases hj_eq : jr = r_star
          · have hor : j = (r_star : ℤ) ∨ j = (N_cap : ℤ) := Or.inl (by omega)
            rw [ite_eq_left hor]
            have hwj : w j = 0 := by
              dsimp only [w]
              split_ifs with h1
              · exact hw_nat_eq_zero_of_le jr (by omega)
              · rfl
            have hwj1 : w (j + 1) = 1 := by
              have : j + 1 = ((r_star + 1 : ℕ) : ℤ) := by omega
              rw [this, hw_rstar1]
            rw [hwj, hwj1, mul_zero, zero_add, mul_one, ← hjr_eq, hj_eq]
            have hlip := norm_twoPoleCoeffB_sub_le hα (τ₀ + (r_star : ℝ) * δ)
              (τ_base + (r_star : ℝ) * δ)
            rw [hb_rstar_zero, sub_zero, show (τ₀ + (r_star : ℝ) * δ) -
              (τ_base + (r_star : ℝ) * δ) = -σ by dsimp only [τ₀]; ring,
              abs_neg, abs_of_pos hσ_pos] at hlip
            have hσ_b : 2 * Real.pi * σ ≤ Real.sqrt (ε / 8) := by
              have h1 : σ ≤ Real.sqrt (ε / 8) / (2 * Real.pi * W_max) := min_le_right _ _
              rw [le_div_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) hW_gt0)] at h1
              have hnn : 0 ≤ 2 * Real.pi * σ := by positivity
              nlinarith [hW_pos]
            calc ‖twoPoleCoeffB α (τ₀ + ((r_star : ℤ) : ℝ) * δ)‖ ^ 2
                = ‖twoPoleCoeffB α (τ₀ + (r_star : ℝ) * δ)‖ ^ 2 := by norm_cast
              _ ≤ (Real.sqrt (ε / 8)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (hlip.trans hσ_b) 2
              _ = ε / 8 := Real.sq_sqrt (by positivity)
          · by_cases hj_lt_cap : jr < N_cap
            · have hnot : ¬ (j = (r_star : ℤ) ∨ j = (N_cap : ℤ)) := by omega
              rw [ite_eq_right hnot]
              have hwj : w j = w_nat jr := by
                have h1 : 1 ≤ j ∧ j ≤ (N_cap : ℤ) := ⟨by omega, hj.2⟩
                dsimp only [w]
                rw [ite_eq_left h1]
              have hwj1 : w (j + 1) = w_nat (jr + 1) := by
                have h1 : 1 ≤ j + 1 ∧ j + 1 ≤ (N_cap : ℤ) := ⟨by omega, by omega⟩
                have htn : (j + 1).toNat = jr + 1 := by omega
                dsimp only [w]
                rw [ite_eq_left h1, htn]
              have hjr_mem : jr ∈ U :=
                Finset.mem_Ico.mpr ⟨by omega, by dsimp only [N_cap] at hj_lt_cap; omega⟩
              have hbnz : twoPoleCoeffB α (τ₀ + (jr : ℝ) * δ) ≠ 0 :=
                norm_pos_iff.mp ((half_pos hm_min_pos).trans_le (hb_τ₀_lb jr hjr_mem))
              rw [hwj, hwj1,
                hw_nat_step jr (by omega) (by dsimp only [N_cap] at hj_lt_cap; omega),
                ← hjr_eq]
              have hcast : ((jr : ℤ) : ℝ) = (jr : ℝ) := by norm_cast
              rw [hcast]
              have hzero_comb : twoPoleCoeffA (τ₀ + (jr : ℝ) * δ) * w_nat jr +
                  twoPoleCoeffB α (τ₀ + (jr : ℝ) * δ) *
                    (-(twoPoleCoeffA (τ₀ + (jr : ℝ) * δ) /
                      twoPoleCoeffB α (τ₀ + (jr : ℝ) * δ)) * w_nat jr) = 0 := by
                field_simp [hbnz]; ring
              rw [hzero_comb, norm_zero, sq, mul_zero]
            · have hj_cap : jr = N_cap := by omega
              have hor : j = (r_star : ℤ) ∨ j = (N_cap : ℤ) := Or.inr (by omega)
              rw [ite_eq_left hor]
              have hwj1 : w (j + 1) = 0 := by
                have hnot1 : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ (N_cap : ℤ)) := by omega
                dsimp only [w]
                exact ite_eq_right hnot1
              have hwj_le : ‖w j‖ ≤ W_max := by
                dsimp only [w, W_max]
                split_ifs with h1
                · refine (hw_nat_bound jr hjr_le).trans ?_
                  exact pow_le_pow_right₀ h1le4 (by dsimp only [N_cap] at hjr_le; omega)
                · rw [norm_zero]; positivity
              rw [hwj1, mul_zero, add_zero, norm_mul]
              have hj_r : (j : ℝ) = (n : ℝ) - 1 := by
                rw [← hjr_eq, hj_cap]
                dsimp only [N_cap]
                rw [Int.cast_natCast, Nat.cast_sub hn1, Nat.cast_one]
              rw [hj_r]
              have htop_eq : τ₀ + ((n : ℝ) - 1) * δ = ((m : ℝ) - h) - σ := by
                dsimp only [τ₀, τ_base]
                have h1 : 1 / α = β + δ := by dsimp only [δ]; ring
                linarith [hm_eq]
              have ha_zero : twoPoleCoeffA ((m : ℝ) - h) = 0 :=
                (twoPoleCoeffA_eq_zero_iff _).mpr
                  ⟨(m : ℤ) - s - 1, by dsimp only [h]; push_cast; ring⟩
              have hlip := norm_twoPoleCoeffA_sub_le (τ₀ + ((n : ℝ) - 1) * δ) ((m : ℝ) - h)
              rw [ha_zero, sub_zero, htop_eq, show (m : ℝ) - h - σ - ((m : ℝ) - h) = -σ by ring,
                abs_neg, abs_of_pos hσ_pos] at hlip
              have hprod_le : ‖twoPoleCoeffA ((m : ℝ) - h - σ)‖ * ‖w j‖ ≤ Real.sqrt (ε / 8) := by
                have h1 : σ ≤ Real.sqrt (ε / 8) / (2 * Real.pi * W_max) := min_le_right _ _
                rw [le_div_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) hW_gt0)] at h1
                calc ‖twoPoleCoeffA ((m : ℝ) - h - σ)‖ * ‖w j‖
                    ≤ (2 * Real.pi * σ) * W_max :=
                      mul_le_mul hlip hwj_le (norm_nonneg _) (by positivity)
                  _ = σ * (2 * Real.pi * W_max) := by ring
                  _ ≤ Real.sqrt (ε / 8) := h1
              rw [htop_eq]
              calc (‖twoPoleCoeffA ((m : ℝ) - h - σ)‖ * ‖w j‖) ^ 2
                  ≤ (Real.sqrt (ε / 8)) ^ 2 :=
                    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod_le 2
                _ = ε / 8 := Real.sq_sqrt (by positivity)
      calc ∑ j ∈ Finset.Icc (0 : ℤ) N_cap,
            ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ) * w j +
              twoPoleCoeffB α (τ₀ + (j : ℝ) * δ) * w (j + 1)‖ ^ 2
          ≤ ∑ j ∈ Finset.Icc (0 : ℤ) N_cap,
              (if j = (r_star : ℤ) ∨ j = (N_cap : ℤ) then ε / 8 else 0) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ j ∈ ({(r_star : ℤ), (N_cap : ℤ)} : Finset ℤ), (ε / 8) := by
            rw [← Finset.sum_filter]
            refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
            intro j hj
            rw [Finset.mem_filter] at hj
            simp [hj.2]
        _ ≤ 2 * (ε / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_insert_le (r_star : ℤ) {(N_cap : ℤ)})
              (by positivity)
        _ = ε / 4 := by ring
    let F_cont : ℝ → ℝ := fun ξ ↦
      ∑ j ∈ Finset.Icc (0 : ℤ) N_cap,
        ‖twoPoleCoeffA (τ₀ + (j : ℝ) * δ + (ξ - α * τ₀) / α) * w j +
          twoPoleCoeffB α (τ₀ + (j : ℝ) * δ + (ξ - α * τ₀) / α) * w (j + 1)‖ ^ 2
    have hF_cont : Continuous F_cont := by
      refine continuous_sum_finset _ _ fun j _ ↦ ?_
      refine Continuous.pow (Continuous.norm ?_) 2
      exact (continuous_twoPoleCoeffA.comp (by fun_prop)).mul continuous_const |>.add
        ((continuous_twoPoleCoeffB α).comp (by fun_prop) |>.mul continuous_const)
    have hF_at : F_cont (α * τ₀) ≤ ε / 4 := by
      simpa only [F_cont, sub_self, zero_div, add_zero] using hsum_at_ξ₀
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ :=
      Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := α * τ₀)) (ε / 2) (half_pos hε)
    let η : ℝ := min η₀ (δ_c / 2)
    have hη_pos : 0 < η := lt_min hη₀_pos (half_pos hδ_c_pos)
    have hη_le0 : η ≤ η₀ := min_le_left _ _
    refine ⟨α * τ₀, η, N_cap, w, hη_pos,
      fun ξ hξ ↦ hsub₀ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩,
      hw_supp, hw_pos, fun ξ hξ j hj ↦ ?_, fun ξ hξ ↦ ?_⟩
    · have hξ₀ : ξ ∈ Ioo (α * τ₀ - η₀) (α * τ₀ + η₀) :=
        ⟨by linarith [hξ.1, hη_le0], by linarith [hξ.2, hη_le0]⟩
      obtain ⟨hneg, _, hge⟩ := hchain ξ hξ₀
      rw [Finset.mem_Icc, not_and_or] at hj
      rcases hj with hj1 | hj2
      · have hk_le := hneg j (by omega)
        have hw0 : w (twoPoleColIndex α β ξ j) = 0 :=
          hw_supp _ (by rw [Finset.mem_Icc]; omega)
        have hw1 : w (twoPoleColIndex α β ξ j + 1) = 0 :=
          hw_supp _ (by rw [Finset.mem_Icc]; omega)
        rw [hw0, hw1, mul_zero, mul_zero, add_zero]
      · have hk_ge := hge j (by dsimp only [N_cap] at hj2; omega)
        have hw0 : w (twoPoleColIndex α β ξ j) = 0 :=
          hw_supp _ (by rw [Finset.mem_Icc]; dsimp only [N_cap]; omega)
        have hw1 : w (twoPoleColIndex α β ξ j + 1) = 0 :=
          hw_supp _ (by rw [Finset.mem_Icc]; dsimp only [N_cap]; omega)
        rw [hw0, hw1, mul_zero, mul_zero, add_zero]
    · have hξ₀ : ξ ∈ Ioo (α * τ₀ - η₀) (α * τ₀ + η₀) :=
        ⟨by linarith [hξ.1, hη_le0], by linarith [hξ.2, hη_le0]⟩
      have hmid := (hchain ξ hξ₀).2.1
      have hsum_eq : (∑ j ∈ Finset.Icc (0 : ℤ) N_cap,
          ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
            twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2) =
          F_cont ξ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hcol := (hmid j hj.1 (by dsimp only [N_cap] at hj; omega)).1
        have htau_id : twoPoleTau α β ξ j = τ₀ + (j : ℝ) * δ + (ξ - α * τ₀) / α := by
          rw [twoPoleTau_def, hcol]
          have hαδ_eq : α * β = 1 - α * δ := by dsimp only [δ]; field_simp [hα.ne']; ring
          rw [hαδ_eq]; field_simp [hα.ne']; ring
        rw [hcol, htau_id]
      rw [hsum_eq]
      have hdist : dist ξ (α * τ₀) < δ_c := by
        rw [Real.dist_eq]
        have habs : |ξ - α * τ₀| < η := abs_lt.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        exact habs.trans_le ((min_le_right _ _).trans (half_lt_self hδ_c_pos).le)
      have hclose := hδ_c hdist
      rw [Real.dist_eq, abs_lt] at hclose
      calc F_cont ξ ≤ F_cont (α * τ₀) + ε / 2 := by linarith [hclose.2]
        _ ≤ ε / 4 + ε / 2 := by linarith [hF_at]
        _ ≤ ε := by linarith
        _ ≤ ε * ∑ k ∈ Finset.Icc (1 : ℤ) N_cap, ‖w k‖ ^ 2 :=
            le_mul_of_one_le_right hε.le hw_ge_one

/-! ### Column-Block Geometry and Bidiagonal Row Summability -/

/-- Maximal row index `j_max(k) = ⌈(ξ + k) / (α β)⌉ - 1` whose leading column index equals `k`. -/
def twoPoleJMax (α β ξ : ℝ) (k : ℤ) : ℤ :=
  ⌈(ξ + (k : ℝ)) / (α * β)⌉ - 1

/-- Definitional equation for `twoPoleJMax`. -/
theorem twoPoleJMax_def (α β ξ : ℝ) (k : ℤ) :
    twoPoleJMax α β ξ k = ⌈(ξ + (k : ℝ)) / (α * β)⌉ - 1 := by
  rfl

/-- In the subcritical region `α > 0, β > 0, α β < 1`, `twoPoleJMax α β ξ k` has column index `k`
and normalized offset in `(0, β]`. -/
theorem twoPoleJMax_spec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1) (ξ : ℝ) (k : ℤ) :
    twoPoleColIndex α β ξ (twoPoleJMax α β ξ k) = k ∧
      twoPoleTau α β ξ (twoPoleJMax α β ξ k) ∈ Ioc (0 : ℝ) β := by
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have hlt_div : (twoPoleJMax α β ξ k : ℝ) < (ξ + (k : ℝ)) / (α * β) := by
    rw [twoPoleJMax_def]
    exact Int.lt_ceil.mp (by omega)
  have hge_div : (ξ + (k : ℝ)) / (α * β) - 1 ≤ (twoPoleJMax α β ξ k : ℝ) := by
    have h1 : (ξ + (k : ℝ)) / (α * β) ≤ (⌈(ξ + (k : ℝ)) / (α * β)⌉ : ℝ) := Int.le_ceil _
    rw [twoPoleJMax_def]; push_cast; linarith
  have h_up : α * β * (twoPoleJMax α β ξ k : ℝ) - ξ < (k : ℝ) := by
    have := (lt_div_iff₀' hαβ_pos).mp hlt_div
    linarith
  have h_lo_tight : (k : ℝ) - α * β ≤ α * β * (twoPoleJMax α β ξ k : ℝ) - ξ := by
    have h2 : (ξ + (k : ℝ)) / (α * β) ≤ (twoPoleJMax α β ξ k : ℝ) + 1 :=
      sub_le_iff_le_add.mp hge_div
    have h3 := (div_le_iff₀' hαβ_pos).mp h2
    linarith
  have h_lo : ((k - 1 : ℤ) : ℝ) ≤ α * β * (twoPoleJMax α β ξ k : ℝ) - ξ := by
    push_cast; linarith
  have hcol : twoPoleColIndex α β ξ (twoPoleJMax α β ξ k) = k := by
    rw [twoPoleColIndex_def]
    have h1 : k - 1 ≤ ⌊α * β * (twoPoleJMax α β ξ k : ℝ) - ξ⌋ := Int.le_floor.mpr h_lo
    have h2 : ⌊α * β * (twoPoleJMax α β ξ k : ℝ) - ξ⌋ < k := Int.floor_lt.mpr h_up
    omega
  refine ⟨hcol, ?_⟩
  rw [mem_Ioc, twoPoleTau_def, hcol, div_pos_iff_of_pos_right hα, div_le_iff₀ hα]
  exact ⟨by linarith, by linarith⟩

/-- When `twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 / α - β`, the preceding row
`twoPoleJMax α β ξ k - 1` also belongs to column block `k` with offset shifted by `+β`. -/
theorem twoPoleJMax_sub_one_of_le_delta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    (ξ : ℝ) (k : ℤ)
    (hθ : twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 / α - β) :
    twoPoleColIndex α β ξ (twoPoleJMax α β ξ k - 1) = k ∧
      twoPoleTau α β ξ (twoPoleJMax α β ξ k - 1) =
        twoPoleTau α β ξ (twoPoleJMax α β ξ k) + β := by
  obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ k
  have htau_eq : ξ + (k : ℝ) - α * β * (twoPoleJMax α β ξ k : ℝ) =
      α * twoPoleTau α β ξ (twoPoleJMax α β ξ k) := by
    rw [twoPoleTau_def, hcol0]; field_simp [hα.ne']
  have h_up : α * β * ((twoPoleJMax α β ξ k - 1 : ℤ) : ℝ) - ξ < (k : ℝ) := by
    rw [Int.cast_sub, Int.cast_one]
    have h0 : 0 < α * twoPoleTau α β ξ (twoPoleJMax α β ξ k) := mul_pos hα hIoc0.1
    have hαβ_pos : 0 < α * β := mul_pos hα hβ
    linarith
  have h_lo : ((k - 1 : ℤ) : ℝ) ≤ α * β * ((twoPoleJMax α β ξ k - 1 : ℤ) : ℝ) - ξ := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_one]
    have hle : α * twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 - α * β := by
      calc α * twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ α * (1 / α - β) :=
            mul_le_mul_of_nonneg_left hθ hα.le
        _ = 1 - α * β := by field_simp [hα.ne']
    linarith
  have hcol1 : twoPoleColIndex α β ξ (twoPoleJMax α β ξ k - 1) = k := by
    rw [twoPoleColIndex_def]
    have h1 : k - 1 ≤ ⌊α * β * ((twoPoleJMax α β ξ k - 1 : ℤ) : ℝ) - ξ⌋ := Int.le_floor.mpr h_lo
    have h2 : ⌊α * β * ((twoPoleJMax α β ξ k - 1 : ℤ) : ℝ) - ξ⌋ < k := Int.floor_lt.mpr h_up
    omega
  refine ⟨hcol1, ?_⟩
  rw [twoPoleTau_def, hcol1, Int.cast_sub, Int.cast_one]
  field_simp [hα.ne']
  linarith [htau_eq]

private lemma twoPoleJMax_eq_of_bounds {α β : ℝ} (hαβ : 0 < α * β) {ξ : ℝ} {k j : ℤ}
    (hlo : 0 < ξ + (k : ℝ) - α * β * (j : ℝ))
    (hhi : ξ + (k : ℝ) - α * β * (j : ℝ) ≤ α * β) :
    twoPoleJMax α β ξ k = j := by
  rw [twoPoleJMax_def]
  have h1 : (j : ℝ) < (ξ + (k : ℝ)) / (α * β) :=
    (lt_div_iff₀' hαβ).mpr (by linarith)
  have h2 : (ξ + (k : ℝ)) / (α * β) ≤ ((j + 1 : ℤ) : ℝ) := by
    rw [Int.cast_add, Int.cast_one]
    exact (div_le_iff₀' hαβ).mpr (by linarith)
  have hc1 : j < ⌈(ξ + (k : ℝ)) / (α * β)⌉ := Int.lt_ceil.mpr h1
  have hc2 : ⌈(ξ + (k : ℝ)) / (α * β)⌉ ≤ j + 1 := Int.ceil_le.mpr h2
  omega

private lemma theta_add_one_of_gt_delta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    (ξ : ℝ) (k : ℤ)
    (h1 : 1 / α - β < twoPoleTau α β ξ (twoPoleJMax α β ξ k))
    (h2 : 1 / α - β < twoPoleTau α β ξ (twoPoleJMax α β ξ (k + 1))) :
    twoPoleTau α β ξ (twoPoleJMax α β ξ (k + 1)) =
      twoPoleTau α β ξ (twoPoleJMax α β ξ k) + (1 / α - β) := by
  let δ : ℝ := 1 / α - β
  let θ₀ : ℝ := twoPoleTau α β ξ (twoPoleJMax α β ξ k)
  obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ k
  obtain ⟨hcol1, _⟩ := twoPoleJMax_spec hα hβ hsub ξ (k + 1)
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have hδ_lt_β : δ < β := h1.trans_le hIoc0.2
  have hαδ : 1 - α * β = α * δ := by dsimp only [δ]; field_simp [hα.ne']
  have htau0 : ξ + (k : ℝ) - α * β * (twoPoleJMax α β ξ k : ℝ) = α * θ₀ := by
    dsimp only [θ₀]; rw [twoPoleTau_def, hcol0]; field_simp [hα.ne']
  have hsum_le_β : θ₀ + δ ≤ β := by
    by_contra hgt
    push Not at hgt
    let j₂ : ℤ := twoPoleJMax α β ξ k + 2
    have hid2 : ξ + ((k + 1 : ℤ) : ℝ) - α * β * (j₂ : ℝ) = α * (θ₀ + δ - β) := by
      dsimp only [j₂]; push_cast
      calc ξ + ((k : ℝ) + 1) - α * β * ((twoPoleJMax α β ξ k : ℝ) + 2)
          = (ξ + (k : ℝ) - α * β * (twoPoleJMax α β ξ k : ℝ)) + (1 - α * β) - α * β := by ring
        _ = α * θ₀ + α * δ - α * β := by rw [htau0, hαδ]
        _ = α * (θ₀ + δ - β) := by ring
    have hj_eq : twoPoleJMax α β ξ (k + 1) = j₂ := by
      refine twoPoleJMax_eq_of_bounds hαβ_pos ?_ ?_
      · rw [hid2]; exact mul_pos hα (by linarith)
      · rw [hid2]; exact mul_le_mul_of_nonneg_left (by linarith [hIoc0.2]) hα.le
    have hθ₁_eq : twoPoleTau α β ξ (twoPoleJMax α β ξ (k + 1)) = θ₀ + δ - β := by
      rw [twoPoleTau_def, hcol1, hj_eq, hid2, mul_div_cancel_left₀ _ hα.ne']
    have hθ₁_le : twoPoleTau α β ξ (twoPoleJMax α β ξ (k + 1)) ≤ δ := by
      linarith [hIoc0.2, hθ₁_eq]
    exact absurd h2 (not_lt.mpr hθ₁_le)
  let j₁ : ℤ := twoPoleJMax α β ξ k + 1
  have hid1 : ξ + ((k + 1 : ℤ) : ℝ) - α * β * (j₁ : ℝ) = α * (θ₀ + δ) := by
    dsimp only [j₁]; push_cast
    calc ξ + ((k : ℝ) + 1) - α * β * ((twoPoleJMax α β ξ k : ℝ) + 1)
        = (ξ + (k : ℝ) - α * β * (twoPoleJMax α β ξ k : ℝ)) + (1 - α * β) := by ring
      _ = α * θ₀ + α * δ := by rw [htau0, hαδ]
      _ = α * (θ₀ + δ) := by ring
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  have hj_eq : twoPoleJMax α β ξ (k + 1) = j₁ := by
    refine twoPoleJMax_eq_of_bounds hαβ_pos ?_ ?_
    · rw [hid1]; exact mul_pos hα (add_pos hIoc0.1 hδ_pos)
    · rw [hid1]; exact mul_le_mul_of_nonneg_left hsum_le_β hα.le
  rw [twoPoleTau_def, hcol1, hj_eq, hid1, mul_div_cancel_left₀ _ hα.ne']

/-- Along any run of `N` consecutive singleton blocks (`twoPoleTau > 1 / α - β`), the block offsets
advance linearly with step `1 / α - β`. -/
theorem twoPoleTau_jMax_add_nat_of_run {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    (ξ : ℝ) (k₀ : ℤ) {N : ℕ}
    (hrun : ∀ r : ℕ, r < N → 1 / α - β < twoPoleTau α β ξ (twoPoleJMax α β ξ (k₀ + r))) :
    ∀ r : ℕ, r < N →
      twoPoleTau α β ξ (twoPoleJMax α β ξ (k₀ + r)) =
        twoPoleTau α β ξ (twoPoleJMax α β ξ k₀) + (r : ℝ) * (1 / α - β) := by
  intro r hr
  induction r with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := by omega
    have hstep := theta_add_one_of_gt_delta hα hβ hsub ξ (k₀ + m) (hrun m hm_lt)
      (by simpa [add_assoc] using hrun (m + 1) hr)
    rw [show k₀ + ((m + 1 : ℕ) : ℤ) = k₀ + (m : ℤ) + 1 by push_cast; ring, hstep, ih hm_lt]
    push_cast; ring

private lemma summable_bidiag_row_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : ℝ) {w : ℤ → ℂ}
    (hw : Summable (fun k : ℤ ↦ ‖w k‖ ^ 2)) :
    Summable (fun j : ℤ ↦
      ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
        twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2) := by
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  let L : ℕ := ⌈1 / (α * β)⌉₊ + 1
  have hL_gt : 1 / (α * β) < (L : ℝ) := by
    dsimp only [L]; push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hw_shift : Summable (fun k : ℤ ↦ ‖w (k + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hw
  let dom : ℤ → ℝ := fun k ↦ 8 * (‖w k‖ ^ 2 + ‖w (k + 1)‖ ^ 2)
  have hdom_sum : Summable dom := (hw.add hw_shift).mul_left 8
  have hdom_nn : ∀ k : ℤ, 0 ≤ dom k := fun k ↦ by dsimp only [dom]; positivity
  have hpt : ∀ j : ℤ,
      ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
        twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2 ≤
        dom (twoPoleColIndex α β ξ j) := fun j ↦ by
    have htri := norm_add_le
      (twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j))
      (twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1))
    rw [norm_mul, norm_mul] at htri
    have ha := norm_twoPoleCoeffA_le_two (twoPoleTau α β ξ j)
    have hb := norm_twoPoleCoeffB_le_two hα (twoPoleTau α β ξ j)
    have hlin : ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
        twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ≤
        2 * ‖w (twoPoleColIndex α β ξ j)‖ + 2 * ‖w (twoPoleColIndex α β ξ j + 1)‖ := by
      have h1 := mul_le_mul_of_nonneg_right ha (norm_nonneg (w (twoPoleColIndex α β ξ j)))
      have h2 := mul_le_mul_of_nonneg_right hb (norm_nonneg (w (twoPoleColIndex α β ξ j + 1)))
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    dsimp only [dom]
    nlinarith [sq_nonneg (‖w (twoPoleColIndex α β ξ j)‖ - ‖w (twoPoleColIndex α β ξ j + 1)‖)]
  have hcard_fiber : ∀ (u : Finset ℤ) (k : ℤ),
      (u.filter (fun j ↦ twoPoleColIndex α β ξ j = k)).card ≤ 2 * L + 1 := fun u k ↦ by
    by_cases hne : (u.filter (fun j ↦ twoPoleColIndex α β ξ j = k)).Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      rw [Finset.mem_filter] at hj₀
      have hsub_Icc : u.filter (fun j ↦ twoPoleColIndex α β ξ j = k) ⊆
          Finset.Icc (j₀ - (L : ℤ)) (j₀ + (L : ℤ)) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hc0 : ((k - 1 : ℤ) : ℝ) ≤ α * β * (j₀ : ℝ) - ξ ∧
            α * β * (j₀ : ℝ) - ξ < (k : ℝ) := by
          have heq : ⌊α * β * (j₀ : ℝ) - ξ⌋ = k - 1 := by
            have := hj₀.2; rw [twoPoleColIndex_def] at this; omega
          exact ⟨heq ▸ Int.floor_le _, by
            have := Int.lt_floor_add_one (α * β * (j₀ : ℝ) - ξ)
            rw [heq] at this; push_cast at this ⊢; linarith⟩
        have hcj : ((k - 1 : ℤ) : ℝ) ≤ α * β * (j : ℝ) - ξ ∧
            α * β * (j : ℝ) - ξ < (k : ℝ) := by
          have heq : ⌊α * β * (j : ℝ) - ξ⌋ = k - 1 := by
            have := hj.2; rw [twoPoleColIndex_def] at this; omega
          exact ⟨heq ▸ Int.floor_le _, by
            have := Int.lt_floor_add_one (α * β * (j : ℝ) - ξ)
            rw [heq] at this; push_cast at this ⊢; linarith⟩
        push_cast at hc0 hcj
        have habs_prod : |α * β * ((j - j₀ : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; exact ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos hαβ_pos] at habs_prod
        have habs_j : |((j - j₀ : ℤ) : ℝ)| < (L : ℝ) :=
          ((lt_div_iff₀' hαβ_pos).mpr habs_prod).trans hL_gt
        have habs_int : |(j - j₀ : ℤ)| < (L : ℤ) := by exact_mod_cast habs_j
        rw [abs_lt] at habs_int
        rw [Finset.mem_Icc]; omega
      calc (u.filter (fun j ↦ twoPoleColIndex α β ξ j = k)).card
          ≤ (Finset.Icc (j₀ - (L : ℤ)) (j₀ + (L : ℤ))).card := Finset.card_le_card hsub_Icc
        _ = 2 * L + 1 := by rw [Int.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := (2 * (L : ℝ) + 1) * ∑' k : ℤ, dom k)
    fun u ↦ ?_
  calc ∑ j ∈ u, ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2
      ≤ ∑ j ∈ u, dom (twoPoleColIndex α β ξ j) := Finset.sum_le_sum fun j _ ↦ hpt j
    _ = ∑ k ∈ u.image (twoPoleColIndex α β ξ),
          ∑ j ∈ u.filter (fun j ↦ twoPoleColIndex α β ξ j = k),
            dom (twoPoleColIndex α β ξ j) := by
        rw [Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem _ hj)]
    _ ≤ ∑ k ∈ u.image (twoPoleColIndex α β ξ), (2 * (L : ℝ) + 1) * dom k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcongr : ∑ j ∈ u.filter (fun j ↦ twoPoleColIndex α β ξ j = k),
            dom (twoPoleColIndex α β ξ j) =
            ((u.filter (fun j ↦ twoPoleColIndex α β ξ j = k)).card : ℝ) * dom k := by
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fiber u k) (hdom_nn k)
    _ = (2 * (L : ℝ) + 1) * ∑ k ∈ u.image (twoPoleColIndex α β ξ), dom k := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * (L : ℝ) + 1) * ∑' k : ℤ, dom k :=
        mul_le_mul_of_nonneg_left (hdom_sum.sum_le_tsum _ fun k _ ↦ hdom_nn k) (by positivity)

/-- Block-grouped squared bidiagonal row contribution for column index `k` (summing two rows on pair
blocks `twoPoleTau ≤ 1 / α - β` and one row on singleton blocks). -/
def twoPoleBlockSum (α β ξ : ℝ) (w : ℤ → ℂ) (k : ℤ) : ℝ :=
  let rowSq : ℤ → ℝ := fun j ↦
    ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
      twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2
  if twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 / α - β then
    rowSq (twoPoleJMax α β ξ k) + rowSq (twoPoleJMax α β ξ k - 1)
  else
    rowSq (twoPoleJMax α β ξ k)

/-- Definitional equation for `twoPoleBlockSum`. -/
theorem twoPoleBlockSum_def (α β ξ : ℝ) (w : ℤ → ℂ) (k : ℤ) :
    twoPoleBlockSum α β ξ w k =
      let rowSq : ℤ → ℝ := fun j ↦
        ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2
      if twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 / α - β then
        rowSq (twoPoleJMax α β ξ k) + rowSq (twoPoleJMax α β ξ k - 1)
      else
        rowSq (twoPoleJMax α β ξ k) := by
  rfl

/-- Nonnegativity of `twoPoleBlockSum`. -/
theorem twoPoleBlockSum_nonneg (α β ξ : ℝ) (w : ℤ → ℂ) (k : ℤ) :
    0 ≤ twoPoleBlockSum α β ξ w k := by
  rw [twoPoleBlockSum_def]
  dsimp only
  split_ifs <;> positivity

/-- Any finite sum of `twoPoleBlockSum α β ξ w k` over distinct column blocks `S` is bounded above
by the total `ℓ²(ℤ)` bidiagonal row series. -/
theorem sum_twoPoleBlockSum_le_tsum {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    (ξ : ℝ) {w : ℤ → ℂ} (hw : Summable (fun k : ℤ ↦ ‖w k‖ ^ 2)) (S : Finset ℤ) :
    ∑ k ∈ S, twoPoleBlockSum α β ξ w k ≤
      ∑' j : ℤ,
        ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2 := by
  let rowSq : ℤ → ℝ := fun j ↦
    ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
      twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2
  let rowsOf : ℤ → Finset ℤ := fun k ↦
    if twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ 1 / α - β then
      {twoPoleJMax α β ξ k, twoPoleJMax α β ξ k - 1}
    else
      {twoPoleJMax α β ξ k}
  have hcol_rowsOf : ∀ (k j : ℤ), j ∈ rowsOf k → twoPoleColIndex α β ξ j = k := by
    intro k j hj
    dsimp only [rowsOf] at hj
    split_ifs at hj with hle
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (twoPoleJMax_spec hα hβ hsub ξ k).1
      · exact (twoPoleJMax_sub_one_of_le_delta hα hβ hsub ξ k hle).1
    · simp only [Finset.mem_singleton] at hj
      subst hj
      exact (twoPoleJMax_spec hα hβ hsub ξ k).1
  have hdisj : (S : Set ℤ).PairwiseDisjoint rowsOf := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj1 hj2
    exact hne ((hcol_rowsOf k₁ j hj1).symm.trans (hcol_rowsOf k₂ j hj2))
  have hblock_eq : ∀ k : ℤ, twoPoleBlockSum α β ξ w k = ∑ j ∈ rowsOf k, rowSq j := fun k ↦ by
    rw [twoPoleBlockSum_def]
    dsimp only [rowsOf, rowSq]
    split_ifs
    · rw [Finset.sum_pair (by omega)]
    · rw [Finset.sum_singleton]
  calc ∑ k ∈ S, twoPoleBlockSum α β ξ w k
      = ∑ k ∈ S, ∑ j ∈ rowsOf k, rowSq j := Finset.sum_congr rfl fun k _ ↦ hblock_eq k
    _ = ∑ j ∈ S.biUnion rowsOf, rowSq j := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' j : ℤ, rowSq j :=
        (summable_bidiag_row_sq hα hβ ξ hw).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

end Papers.arxiv_2404_00585
