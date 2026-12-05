module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02080.SignedBlockEuler

import Mathlib.Data.Finset.NatDivisors

/-!
# Single-Block Logarithmic GCD Bilinear Estimates

Bounds `|blockGcdLogNumSum P α ℓ|` and `|blockGcdLogGcdSum P α ℓ|` in terms of
`∑ p ∈ P, Real.log p / p` and `∏ p ∈ P, eulerFactor p α ℓ` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_02080.abs_blockGcdLog_le`: single-block logarithmic GCD bounds.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.4 (`Proof of Proposition \ref{Prop6}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

private lemma log_nat_eq_sum_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {m : ℕ} (hm : m ∈ Nat.factoredNumbers P) :
    Real.log (m : ℝ) = ∑ p ∈ P, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hm0 : m ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm
  have hsub : m.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hm
  have hm_eq : m = ∏ p ∈ P, p ^ m.factorization p := by
    calc m = m.factorization.prod (fun p k ↦ p ^ k) := (Nat.prod_factorization_pow_eq_self hm0).symm
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
      _ = ∏ p ∈ P, p ^ m.factorization p := by
        refine Finset.prod_subset hsub fun p hpP hp ↦ ?_
        have h0 : m.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦
            hp (Nat.mem_primeFactors.mpr ⟨hP p hpP, hd, hm0⟩)
        simp [h0]
  conv_lhs => rw [hm_eq]
  rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by
    push_cast; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP p hp).ne_zero))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  push_cast
  rw [Real.log_pow]

private lemma log_gcd_eq_sum_min_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Nat.factoredNumbers P) (hm₂ : m₂ ∈ Nat.factoredNumbers P) :
    Real.log (m₁.gcd m₂ : ℝ) =
      ∑ p ∈ P, ((min (m₁.factorization p) (m₂.factorization p) : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hm1_ne : m₁ ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm₁
  have hm2_ne : m₂ ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm₂
  have hgcd_mem : m₁.gcd m₂ ∈ Nat.factoredNumbers P :=
    Nat.mem_factoredNumbers_of_dvd hm₁ (Nat.gcd_dvd_left m₁ m₂)
  rw [log_nat_eq_sum_factorization hP hgcd_mem]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_gcd hm1_ne hm2_ne, Finsupp.inf_apply]

/-- Factorization of `∑ m₁, m₂ ∈ D, gcdKernel α m₁ m₂ * w (m₁.factorization p₀)
(m₂.factorization p₀)` over `p ∈ P`. -/
private theorem sum_divisors_gcdKernel_mul_weight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) (ℓ : ℕ) {p₀ : ℕ} (hp₀ : p₀ ∈ P) (w : ℕ → ℕ → ℝ) :
    ∑ m₁ ∈ (∏ p ∈ P, p ^ ℓ).divisors, ∑ m₂ ∈ (∏ p ∈ P, p ^ ℓ).divisors,
        gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀) =
      (∏ p ∈ P.erase p₀, eulerFactor p α ℓ) *
        ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
          w a b * α ^ (a + b) /
            ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
  classical
  have hp₀_prime := hP p₀ hp₀
  have hP_erase : ∀ q ∈ P.erase p₀, q.Prime := fun q hq ↦ hP q (Finset.mem_of_mem_erase hq)
  have hprod_eq : ∏ p ∈ P, p ^ ℓ = p₀ ^ ℓ * ∏ q ∈ P.erase p₀, q ^ ℓ :=
    (Finset.mul_prod_erase P (fun p ↦ p ^ ℓ) hp₀).symm
  have hcop : (p₀ ^ ℓ).Coprime (∏ q ∈ P.erase p₀, q ^ ℓ) := Nat.Coprime.pow_left ℓ
    (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right ℓ
      ((Nat.coprime_primes hp₀_prime (hP_erase q hq)).mpr fun h ↦
        (Finset.mem_erase.mp hq).1 h.symm))
  set D₀ := (p₀ ^ ℓ).divisors
  set DF := (∏ q ∈ P.erase p₀, q ^ ℓ).divisors
  have hsplit : ∀ g : ℕ → ℝ, ∑ m ∈ (∏ p ∈ P, p ^ ℓ).divisors, g m =
      ∑ x ∈ D₀, ∑ y ∈ DF, g (x * y) := fun g ↦ by
    rw [hprod_eq, Nat.Coprime.divisors_mul hcop, Finset.sum_map]
    change ∑ x ∈ (D₀ ×ˢ DF).attach, g (x.1.1 * x.1.2) = ∑ x ∈ D₀, ∑ y ∈ DF, g (x * y)
    rw [Finset.sum_attach (D₀ ×ˢ DF) (fun z ↦ g (z.1 * z.2))]
    exact Finset.sum_product' D₀ DF (fun x y ↦ g (x * y))
  rw [hsplit]
  have hsplit2 :
      ∑ x₁ ∈ D₀, ∑ y₁ ∈ DF, ∑ m₂ ∈ (∏ p ∈ P, p ^ ℓ).divisors,
          gcdKernel α (x₁ * y₁) m₂ * w ((x₁ * y₁).factorization p₀) (m₂.factorization p₀) =
        ∑ x₁ ∈ D₀, ∑ y₁ ∈ DF, ∑ x₂ ∈ D₀, ∑ y₂ ∈ DF,
          gcdKernel α (x₁ * y₁) (x₂ * y₂) *
            w ((x₁ * y₁).factorization p₀) ((x₂ * y₂).factorization p₀) := by
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
    exact hsplit (fun m₂ ↦
      gcdKernel α (x₁ * y₁) m₂ * w ((x₁ * y₁).factorization p₀) (m₂.factorization p₀))
  rw [hsplit2]
  have hprod_ne : ∏ q ∈ P.erase p₀, q ^ ℓ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hP_erase q hq).ne_zero
  have hndvd : ∀ y ∈ DF, ¬ p₀ ∣ y := fun y hy hd ↦ by
    have hp_dvd : p₀ ∣ ∏ q ∈ P.erase p₀, q ^ ℓ := hd.trans (Nat.dvd_of_mem_divisors hy)
    obtain ⟨q, hq, hq_dvd⟩ := hp₀_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd
    rcases (Nat.dvd_prime (hP_erase q hq)).mp (hp₀_prime.dvd_of_dvd_pow hq_dvd) with h1 | hEq
    · exact hp₀_prime.ne_one h1
    · exact (Finset.mem_erase.mp hq).1 hEq.symm
  have hterm : ∀ x₁ ∈ D₀, ∀ y₁ ∈ DF, ∀ x₂ ∈ D₀, ∀ y₂ ∈ DF,
      gcdKernel α (x₁ * y₁) (x₂ * y₂) *
          w ((x₁ * y₁).factorization p₀) ((x₂ * y₂).factorization p₀) =
        (gcdKernel α x₁ x₂ * w (x₁.factorization p₀) (x₂.factorization p₀)) *
          gcdKernel α y₁ y₂ := by
    intro x₁ hx1 y₁ hy1 x₂ hx2 y₂ hy2
    have hx1_ne : x₁ ≠ 0 := fun h0 ↦ pow_ne_zero ℓ hp₀_prime.ne_zero
      (zero_dvd_iff.mp (h0 ▸ (Nat.mem_divisors.mp hx1).1))
    have hx2_ne : x₂ ≠ 0 := fun h0 ↦ pow_ne_zero ℓ hp₀_prime.ne_zero
      (zero_dvd_iff.mp (h0 ▸ (Nat.mem_divisors.mp hx2).1))
    have hy1_ne : y₁ ≠ 0 := fun h0 ↦
      hprod_ne (zero_dvd_iff.mp (h0 ▸ (Nat.mem_divisors.mp hy1).1))
    have hy2_ne : y₂ ≠ 0 := fun h0 ↦
      hprod_ne (zero_dvd_iff.mp (h0 ▸ (Nat.mem_divisors.mp hy2).1))
    have hx_cop : (x₁ * x₂).Coprime (y₁ * y₂) :=
      ((hcop.mul_right hcop).mul_left (hcop.mul_right hcop)).coprime_dvd_left
        (mul_dvd_mul (Nat.dvd_of_mem_divisors hx1) (Nat.dvd_of_mem_divisors hx2))
        |>.coprime_dvd_right
        (mul_dvd_mul (Nat.dvd_of_mem_divisors hy1) (Nat.dvd_of_mem_divisors hy2))
    rw [gcdKernel_mul_of_coprime α hx_cop, Nat.factorization_mul hx1_ne hy1_ne,
      Nat.factorization_mul hx2_ne hy2_ne, Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hndvd y₁ hy1),
      Nat.factorization_eq_zero_of_not_dvd (hndvd y₂ hy2), add_zero, add_zero]
    ring
  calc ∑ x₁ ∈ D₀, ∑ y₁ ∈ DF, ∑ x₂ ∈ D₀, ∑ y₂ ∈ DF,
          gcdKernel α (x₁ * y₁) (x₂ * y₂) *
            w ((x₁ * y₁).factorization p₀) ((x₂ * y₂).factorization p₀)
      = ∑ x₁ ∈ D₀, ∑ y₁ ∈ DF, ∑ x₂ ∈ D₀, ∑ y₂ ∈ DF,
          (gcdKernel α x₁ x₂ * w (x₁.factorization p₀) (x₂.factorization p₀)) *
            gcdKernel α y₁ y₂ := by
        refine Finset.sum_congr rfl fun x₁ hx1 ↦ Finset.sum_congr rfl fun y₁ hy1 ↦
          Finset.sum_congr rfl fun x₂ hx2 ↦ Finset.sum_congr rfl fun y₂ hy2 ↦
          hterm x₁ hx1 y₁ hy1 x₂ hx2 y₂ hy2
    _ = ∑ x₁ ∈ D₀, ∑ x₂ ∈ D₀, ∑ y₁ ∈ DF, ∑ y₂ ∈ DF,
          (gcdKernel α x₁ x₂ * w (x₁.factorization p₀) (x₂.factorization p₀)) *
            gcdKernel α y₁ y₂ := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (∑ y₁ ∈ DF, ∑ y₂ ∈ DF, gcdKernel α y₁ y₂) *
          ∑ x₁ ∈ D₀, ∑ x₂ ∈ D₀,
            gcdKernel α x₁ x₂ * w (x₁.factorization p₀) (x₂.factorization p₀) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm]
    _ = (∏ p ∈ P.erase p₀, eulerFactor p α ℓ) *
          ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
            w a b * α ^ (a + b) /
              ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
        rw [sum_divisors_gcdKernel_eq_prod hP_erase]
        congr 1
        rw [Nat.sum_divisors_prime_pow hp₀_prime]
        refine Finset.sum_congr (by ext a; simp) fun a _ ↦ ?_
        rw [Nat.sum_divisors_prime_pow hp₀_prime]
        refine Finset.sum_congr (by ext b; simp) fun b _ ↦ ?_
        rw [gcdKernel_prime_pow α hp₀_prime, hp₀_prime.factorization_pow,
          hp₀_prime.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same]
        ring

private lemma abs_sum_Iic_weight_le (α : ℝ) {p₀ : ℕ} (hp₀ : 1 ≤ p₀) (ℓ : ℕ)
    (w : ℕ → ℕ → ℝ) (hw : ∀ a b : ℕ, 0 ≤ w a b ∧ w a b ≤ (a : ℝ)) :
    |∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
        w a b * α ^ (a + b) / ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))| ≤
      |α| * Real.exp (2 * |α|) / (p₀ : ℝ) := by
  have hp₀_ge1 : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
  have h1 : ∀ a ∈ Finset.Iic ℓ, ∀ b ∈ Finset.Iic ℓ,
      |w a b * α ^ (a + b) / ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))| ≤
        ((a : ℝ) * |α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ)) / (p₀ : ℝ) := by
    intro a _ b _
    by_cases ha : a = 0
    · subst ha
      have hw0' := (hw 0 b).2
      simp only [Nat.cast_zero] at hw0'
      have hw0 : w 0 b = 0 := by linarith [(hw 0 b).1]
      simp [hw0]
    · have hmax : 1 ≤ max a b := le_max_of_le_left (Nat.pos_of_ne_zero ha)
      have hp_le : (p₀ : ℝ) ≤ (p₀ : ℝ) ^ max a b := by
        calc (p₀ : ℝ) = (p₀ : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p₀ : ℝ) ^ max a b := pow_le_pow_right₀ hp₀_ge1 hmax
      have hden_nn : 0 ≤ (p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ) := by
        positivity
      rw [abs_div, abs_mul, abs_of_nonneg (hw a b).1, abs_pow, abs_of_nonneg hden_nn, pow_add]
      calc w a b * (|α| ^ a * |α| ^ b) /
            ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))
          ≤ (a : ℝ) * (|α| ^ a * |α| ^ b) /
              ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
            gcongr; exact (hw a b).2
        _ = ((a : ℝ) * |α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ)) /
              (p₀ : ℝ) ^ max a b := by ring
        _ ≤ ((a : ℝ) * |α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ)) /
              (p₀ : ℝ) := div_le_div_of_nonneg_left (by positivity) hp₀_pos hp_le
  have hsum_a : ∑ a ∈ Finset.Iic ℓ, (a : ℝ) * |α| ^ a / (a.factorial : ℝ) ≤
      |α| * Real.exp |α| := by
    cases ℓ with
    | zero =>
      rw [show Finset.Iic 0 = ({0} : Finset ℕ) by rfl, Finset.sum_singleton]
      simp only [Nat.cast_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      positivity
    | succ ℓ' =>
      have hsub : Finset.Iic (ℓ' + 1) =
          insert 0 ((Finset.range (ℓ' + 1)).image Nat.succ) := by
        ext a; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ha
          cases a with
          | zero => exact Or.inl rfl
          | succ a' => exact Or.inr ⟨a', by omega, rfl⟩
        · rintro (rfl | ⟨a', ha', rfl⟩) <;> omega
      rw [hsub, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_div, zero_add,
        Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
      have hterm : ∀ r ∈ Finset.range (ℓ' + 1),
          ((r + 1 : ℕ) : ℝ) * |α| ^ (r + 1) / ((r + 1).factorial : ℝ) =
            |α| * (|α| ^ r / (r.factorial : ℝ)) := fun r _ ↦ by
        rw [Nat.factorial_succ, pow_succ']
        push_cast
        have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hr1]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg α) _) (abs_nonneg α)
  have hsum_b : ∑ b ∈ Finset.Iic ℓ, |α| ^ b / (b.factorial : ℝ) ≤ Real.exp |α| := by
    rw [show Finset.Iic ℓ = Finset.range (ℓ + 1) by ext b; simp]
    exact Real.sum_le_exp_of_nonneg (abs_nonneg α) _
  calc |∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
          w a b * α ^ (a + b) / ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))|
      ≤ ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
          |w a b * α ^ (a + b) / ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
          ((a : ℝ) * |α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ)) / (p₀ : ℝ) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ h1 a ha b hb
    _ = ((∑ a ∈ Finset.Iic ℓ, (a : ℝ) * |α| ^ a / (a.factorial : ℝ)) *
          (∑ b ∈ Finset.Iic ℓ, |α| ^ b / (b.factorial : ℝ))) / (p₀ : ℝ) := by
        simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((|α| * Real.exp |α|) * Real.exp |α|) / (p₀ : ℝ) := by gcongr
    _ = |α| * Real.exp (2 * |α|) / (p₀ : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, show |α| + |α| = 2 * |α| by ring]

private lemma erase_prod_eulerFactor_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    {α : ℝ} (hα : α ≤ 0) {ℓ : ℕ} (hℓ10 : 10 * |α| / 3 ≤ (ℓ : ℝ)) (hℓ1 : |α| / 3 + 1 ≤ (ℓ : ℝ))
    {p₀ : ℕ} (hp₀ : p₀ ∈ P) :
    |∏ p ∈ P.erase p₀, eulerFactor p α ℓ| ≤
      4 * Real.exp (-(2 * α / 3)) * ∏ p ∈ P, eulerFactor p α ℓ := by
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  have hEp_lb := eulerFactor_ge_small (hP p₀ hp₀).1 (hP p₀ hp₀).2 hα hℓ10 hℓ1
  have hF_split : ∏ p ∈ P, eulerFactor p α ℓ =
      eulerFactor p₀ α ℓ * ∏ p ∈ P.erase p₀, eulerFactor p α ℓ :=
    (Finset.mul_prod_erase P (fun p ↦ eulerFactor p α ℓ) hp₀).symm
  have hnn : 0 ≤ ∏ p ∈ P.erase p₀, eulerFactor p α ℓ :=
    Finset.prod_nonneg fun p hp ↦
      eulerFactor_nonneg (hP_prime p (Finset.mem_of_mem_erase hp)) α ℓ
  have h1 : 1 ≤ 4 * Real.exp (-(2 * α / 3)) * eulerFactor p₀ α ℓ := by
    have hexp_mul : Real.exp (-(2 * α / 3)) * Real.exp (2 * α / 3) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h14 : (1 : ℝ) = (4 * Real.exp (-(2 * α / 3))) * ((1 / 4 : ℝ) * Real.exp (2 * α / 3)) := by
      calc (1 : ℝ) = Real.exp (-(2 * α / 3)) * Real.exp (2 * α / 3) := hexp_mul.symm
        _ = (4 * Real.exp (-(2 * α / 3))) * ((1 / 4 : ℝ) * Real.exp (2 * α / 3)) := by ring
    calc (1 : ℝ) = (4 * Real.exp (-(2 * α / 3))) * ((1 / 4 : ℝ) * Real.exp (2 * α / 3)) := h14
      _ ≤ 4 * Real.exp (-(2 * α / 3)) * eulerFactor p₀ α ℓ :=
          mul_le_mul_of_nonneg_left hEp_lb (by positivity)
  rw [abs_of_nonneg hnn]
  calc ∏ p ∈ P.erase p₀, eulerFactor p α ℓ
      = (∏ p ∈ P.erase p₀, eulerFactor p α ℓ) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ P.erase p₀, eulerFactor p α ℓ) *
          (4 * Real.exp (-(2 * α / 3)) * eulerFactor p₀ α ℓ) := mul_le_mul_of_nonneg_left h1 hnn
    _ = 4 * Real.exp (-(2 * α / 3)) * (eulerFactor p₀ α ℓ * ∏ p ∈ P.erase p₀, eulerFactor p α ℓ) :=
        by ring
    _ = 4 * Real.exp (-(2 * α / 3)) * ∏ p ∈ P, eulerFactor p α ℓ := by rw [← hF_split]

private lemma prod_pow_mem_factoredNumbers_log {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (ℓ : ℕ) : (∏ p ∈ P, p ^ ℓ) ∈ Nat.factoredNumbers P := by
  refine Nat.mem_factoredNumbers_of_primeFactors_subset
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero ℓ (hP p hp).ne_zero) fun q hq ↦ ?_
  have hqd := (Nat.mem_primeFactors.mp hq).2.1
  have hqp_prime : Prime q := Nat.Prime.prime (Nat.mem_primeFactors.mp hq).1
  obtain ⟨p, hpP, hqp⟩ := hqp_prime.dvd_finsetProd_iff _ |>.mp hqd
  rcases (Nat.dvd_prime (hP p hpP)).mp
      ((Nat.mem_primeFactors.mp hq).1.dvd_of_dvd_pow hqp) with h1 | rfl
  · exact absurd h1 (Nat.mem_primeFactors.mp hq).1.ne_one
  · exact hpP

/-- Upper bound for `|blockGcdLogNumSum P α ℓ|` and `|blockGcdLogGcdSum P α ℓ|` in terms of
`(∑ p ∈ P, Real.log p / p) * ∏ p ∈ P, eulerFactor p α ℓ`. -/
theorem abs_blockGcdLog_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) {α : ℝ}
    (hα : α ≤ 0) {ℓ : ℕ} (hℓ10 : 10 * |α| / 3 ≤ (ℓ : ℝ)) (hℓ1 : |α| / 3 + 1 ≤ (ℓ : ℝ))
    (hfull_lb : Real.exp (-(ℓ : ℝ) / 5) ≤ ∏ p ∈ P, eulerFactor p α ℓ)
    (hrank_ub : ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ ≤ Real.exp ((ℓ : ℝ)))
    (hℓ_tail : 20 * |α| * Real.exp (20 * |α|) ≤ Real.exp ((ℓ : ℝ) / 5)) :
    let Clog := (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|) + 1)
    |blockGcdLogNumSum P α ℓ| ≤
        Clog * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) * ∏ p ∈ P, eulerFactor p α ℓ ∧
      |blockGcdLogGcdSum P α ℓ| ≤
        Clog * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) * ∏ p ∈ P, eulerFactor p α ℓ := by
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (hP p hp).1
  set D := (∏ p ∈ P, p ^ ℓ).divisors
  set B := blockSupport P ℓ
  set Llog : ℝ := ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)
  set Ffull : ℝ := ∏ p ∈ P, eulerFactor p α ℓ
  have hB_sub : B ⊆ D := blockSupport_subset_divisors_prod_pow hP_prime ℓ
  have hD_fact : ∀ m ∈ D, m ∈ Nat.factoredNumbers P := fun m hm ↦
    Nat.mem_factoredNumbers_of_dvd (prod_pow_mem_factoredNumbers_log hP_prime ℓ)
      (Nat.dvd_of_mem_divisors hm)
  have hfull_weight_bd : ∀ (w : ℕ → ℕ → ℝ)
      (hw : ∀ a b : ℕ, 0 ≤ w a b ∧ w a b ≤ (a : ℝ))
      (g : ℕ → ℕ → ℝ)
      (hg : ∀ m₁ ∈ D, ∀ m₂ ∈ D, g m₁ m₂ =
        ∑ p₀ ∈ P, Real.log (p₀ : ℝ) * w (m₁.factorization p₀) (m₂.factorization p₀)),
      |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂| ≤
        (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull := by
    intro w hw g hg
    have hrew : ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂ =
        ∑ p₀ ∈ P, Real.log (p₀ : ℝ) * ∑ m₁ ∈ D, ∑ m₂ ∈ D,
          gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀) := by
      have h1 : ∀ m₁ ∈ D, ∀ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂ =
          ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
            (gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)) :=
          fun m₁ hm1 m₂ hm2 ↦ by
        rw [hg m₁ hm1 m₂ hm2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₀ _ ↦ by ring
      calc ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂
          = ∑ m₁ ∈ D, ∑ m₂ ∈ D, ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
              (gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)) :=
            Finset.sum_congr rfl fun m₁ hm1 ↦ Finset.sum_congr rfl fun m₂ hm2 ↦ h1 m₁ hm1 m₂ hm2
        _ = ∑ m₁ ∈ D, ∑ p₀ ∈ P, ∑ m₂ ∈ D, Real.log (p₀ : ℝ) *
              (gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p₀ ∈ P, ∑ m₁ ∈ D, ∑ m₂ ∈ D, Real.log (p₀ : ℝ) *
              (gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)) :=
            Finset.sum_comm
        _ = ∑ p₀ ∈ P, Real.log (p₀ : ℝ) * ∑ m₁ ∈ D, ∑ m₂ ∈ D,
              gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀) := by
            refine Finset.sum_congr rfl fun p₀ _ ↦ by simp_rw [← Finset.mul_sum]
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p₀ ∈ P, |Real.log (p₀ : ℝ) * ∑ m₁ ∈ D, ∑ m₂ ∈ D,
          gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)| ≤
        (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) *
          (Real.log (p₀ : ℝ) / (p₀ : ℝ)) * Ffull := fun p₀ hp₀ ↦ by
      have hp₀_ge3 : 3 ≤ (p₀ : ℝ) := by exact_mod_cast (hP p₀ hp₀).2
      have hlog_nn : 0 ≤ Real.log (p₀ : ℝ) := Real.log_nonneg (by linarith)
      rw [sum_divisors_gcdKernel_mul_weight hP_prime α ℓ hp₀ w, abs_mul, abs_mul,
        abs_of_nonneg hlog_nn]
      have hF_nn : 0 ≤ Ffull := Finset.prod_nonneg fun p hp ↦
        eulerFactor_nonneg (hP_prime p hp) α ℓ
      have hF_erase := erase_prod_eulerFactor_le hP hα hℓ10 hℓ1 hp₀
      have hsum_bd := abs_sum_Iic_weight_le α (hP p₀ hp₀).1.one_le ℓ w hw
      calc Real.log (p₀ : ℝ) * (|∏ p ∈ P.erase p₀, eulerFactor p α ℓ| *
              |∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
                w a b * α ^ (a + b) /
                  ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))|)
          ≤ Real.log (p₀ : ℝ) * ((4 * Real.exp (-(2 * α / 3)) * Ffull) *
              (|α| * Real.exp (2 * |α|) / (p₀ : ℝ))) := by gcongr
        _ = (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) *
              (Real.log (p₀ : ℝ) / (p₀ : ℝ)) * Ffull := by ring
    calc ∑ p₀ ∈ P, |Real.log (p₀ : ℝ) * ∑ m₁ ∈ D, ∑ m₂ ∈ D,
            gcdKernel α m₁ m₂ * w (m₁.factorization p₀) (m₂.factorization p₀)|
        ≤ ∑ p₀ ∈ P, (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) *
            (Real.log (p₀ : ℝ) / (p₀ : ℝ)) * Ffull := Finset.sum_le_sum hterm
      _ = (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull := by
          dsimp [Llog]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hfull_num : |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * Real.log (m₁ : ℝ)| ≤
      (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull :=
    hfull_weight_bd (fun a _ ↦ (a : ℝ)) (fun _ _ ↦ ⟨Nat.cast_nonneg _, le_rfl⟩)
      (fun m₁ _ ↦ Real.log (m₁ : ℝ)) (fun m₁ hm1 _ _ ↦ by
        rw [log_nat_eq_sum_factorization hP_prime (hD_fact m₁ hm1)]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hfull_gcd : |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)| ≤
      (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull :=
    hfull_weight_bd (fun a b ↦ ((min a b : ℕ) : ℝ))
      (fun a b ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast min_le_left a b⟩)
      (fun m₁ m₂ ↦ Real.log (m₁.gcd m₂ : ℝ)) (fun m₁ hm1 m₂ hm2 ↦ by
        rw [log_gcd_eq_sum_min_factorization hP_prime (hD_fact m₁ hm1) (hD_fact m₂ hm2)]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htail_bound :
      (∑ m₁ ∈ D, ∑ m₂ ∈ D,
          if m₁ ∉ B ∨ m₂ ∉ B then |gcdKernel α m₁ m₂| * Real.log (m₁ : ℝ) else 0) ≤
        Llog * Ffull := by
    have hlog_nn : ∀ m₁ ∈ D, 0 ≤ Real.log (m₁ : ℝ) := fun m₁ hm1 ↦
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hm1)
    have h10_bound : ∀ m₁ ∈ D, ∀ m₂ ∈ D, m₁ ∉ B ∨ m₂ ∉ B →
        |gcdKernel α m₁ m₂| * Real.log (m₁ : ℝ) ≤
          (10 : ℝ) ^ (-(ℓ : ℝ)) * (gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ)) := by
      intro m₁ hm1 m₂ hm2 hnot
      have hm1_fact := hD_fact m₁ hm1
      have hm2_fact := hD_fact m₂ hm2
      have hm1_ne := Nat.ne_zero_of_mem_factoredNumbers hm1_fact
      have hm2_ne := Nat.ne_zero_of_mem_factoredNumbers hm2_fact
      have hΩ : ℓ < Ω m₁ + Ω m₂ := by
        rcases hnot with h1 | h2
        · have : ℓ < Ω m₁ := by
            by_contra! hle; exact h1 (mem_blockSupport.mpr ⟨hm1_fact, hle⟩)
          omega
        · have : ℓ < Ω m₂ := by
            by_contra! hle; exact h2 (mem_blockSupport.mpr ⟨hm2_fact, hle⟩)
          omega
      have habs_k : |gcdKernel α m₁ m₂| = gcdKernel |α| m₁ m₂ := by
        rw [gcdKernel_def, gcdKernel_def, ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩),
          ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩), abs_mul,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))]
        congr 1
        rw [abs_div, abs_pow]
        congr 1
        exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [habs_k, gcdKernel_def, gcdKernel_def, ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩),
        ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩)]
      have hexp : ((10 : ℝ) * |α|) ^ (Ω m₁ + Ω m₂) =
          (10 : ℝ) ^ (Ω m₁ + Ω m₂) * |α| ^ (Ω m₁ + Ω m₂) := mul_pow _ _ _
      have hpow_neg : (10 : ℝ) ^ (-(ℓ : ℝ)) * (10 : ℝ) ^ (Ω m₁ + Ω m₂) =
          (10 : ℝ) ^ ((Ω m₁ : ℝ) + (Ω m₂ : ℝ) - (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast (10 : ℝ) (Ω m₁ + Ω m₂), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have hge1 : 1 ≤ (10 : ℝ) ^ ((Ω m₁ : ℝ) + (Ω m₂ : ℝ) - (ℓ : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by
          have hcast : (ℓ : ℝ) ≤ ((Ω m₁ + Ω m₂ : ℕ) : ℝ) := by exact_mod_cast hΩ.le
          push_cast at hcast; linarith)
      rw [hexp]
      have hmul : (10 : ℝ) ^ (-(ℓ : ℝ)) * (((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
            ((10 : ℝ) ^ (Ω m₁ + Ω m₂) * |α| ^ (Ω m₁ + Ω m₂) /
              ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ))) * Real.log (m₁ : ℝ)) =
          ((10 : ℝ) ^ (-(ℓ : ℝ)) * (10 : ℝ) ^ (Ω m₁ + Ω m₂)) *
            (((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
              (|α| ^ (Ω m₁ + Ω m₂) / ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ))) *
                Real.log (m₁ : ℝ)) := by ring
      rw [hmul, hpow_neg]
      exact le_mul_of_one_le_left (mul_nonneg (by positivity) (hlog_nn m₁ hm1)) hge1
    have hsplit_10 : ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ) ≤
        (10 * |α| * Real.exp (20 * |α|)) * Llog * Real.exp (ℓ : ℝ) := by
      have hrew : ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ) =
          ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
            ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ) := by
        have h1 : ∀ m₁ ∈ D, ∀ m₂ ∈ D,
            gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ) =
              ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
                (gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ)) := fun m₁ hm1 _ _ ↦ by
          rw [log_nat_eq_sum_factorization hP_prime (hD_fact m₁ hm1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₀ _ ↦ by ring
        calc ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ)
            = ∑ m₁ ∈ D, ∑ m₂ ∈ D, ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
                (gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ)) :=
              Finset.sum_congr rfl fun m₁ hm1 ↦ Finset.sum_congr rfl fun m₂ hm2 ↦ h1 m₁ hm1 m₂ hm2
          _ = ∑ m₁ ∈ D, ∑ p₀ ∈ P, ∑ m₂ ∈ D, Real.log (p₀ : ℝ) *
                (gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ p₀ ∈ P, ∑ m₁ ∈ D, ∑ m₂ ∈ D, Real.log (p₀ : ℝ) *
                (gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ)) := Finset.sum_comm
          _ = ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
                ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ) := by
              refine Finset.sum_congr rfl fun p₀ _ ↦ by simp_rw [← Finset.mul_sum]
      rw [hrew]
      calc ∑ p₀ ∈ P, Real.log (p₀ : ℝ) *
              ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * (m₁.factorization p₀ : ℝ)
          ≤ ∑ p₀ ∈ P, (10 * |α| * Real.exp (20 * |α|)) * (Real.log (p₀ : ℝ) / (p₀ : ℝ)) *
              Real.exp (ℓ : ℝ) := by
            refine Finset.sum_le_sum fun p₀ hp₀ ↦ (le_abs_self _).trans ?_
            have hp₀_ge3 : 3 ≤ (p₀ : ℝ) := by exact_mod_cast (hP p₀ hp₀).2
            have hlog_nn' : 0 ≤ Real.log (p₀ : ℝ) := Real.log_nonneg (by linarith)
            rw [sum_divisors_gcdKernel_mul_weight hP_prime (10 * |α|) ℓ hp₀ (fun a _ ↦ (a : ℝ)),
              abs_mul, abs_mul, abs_of_nonneg hlog_nn']
            have hEp_ge1 : 1 ≤ eulerFactor p₀ (10 * |α|) ℓ := by
              have h00 : (0, 0) ∈ Finset.Iic ℓ ×ˢ Finset.Iic ℓ := by simp
              rw [eulerFactor_def]
              have hsum_prod :
                  ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ, (10 * |α|) ^ (a + b) /
                      ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) =
                    ∑ x ∈ Finset.Iic ℓ ×ˢ Finset.Iic ℓ, (10 * |α|) ^ (x.1 + x.2) /
                      ((p₀ : ℝ) ^ max x.1 x.2 * (x.1.factorial : ℝ) * (x.2.factorial : ℝ)) :=
                (Finset.sum_product' (Finset.Iic ℓ) (Finset.Iic ℓ) _).symm
              rw [hsum_prod]
              have hle := Finset.single_le_sum (f := fun x : ℕ × ℕ ↦ (10 * |α|) ^ (x.1 + x.2) /
                ((p₀ : ℝ) ^ max x.1 x.2 * (x.1.factorial : ℝ) * (x.2.factorial : ℝ)))
                (fun _ _ ↦ by positivity) h00
              simpa using hle
            have hF_erase : |∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ| ≤ Real.exp (ℓ : ℝ) := by
              have hnn : 0 ≤ ∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ :=
                Finset.prod_nonneg fun p hp ↦
                  eulerFactor_nonneg (hP_prime p (Finset.mem_of_mem_erase hp)) _ ℓ
              rw [abs_of_nonneg hnn]
              have hle_prod : ∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ ≤
                  ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ := by
                calc ∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ
                    ≤ (∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ) *
                        eulerFactor p₀ (10 * |α|) ℓ := le_mul_of_one_le_right hnn hEp_ge1
                  _ = ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ :=
                      Finset.prod_erase_mul P (fun p ↦ eulerFactor p (10 * |α|) ℓ) hp₀
              exact hle_prod.trans hrank_ub
            have hsum_bd := abs_sum_Iic_weight_le (10 * |α|) (hP p₀ hp₀).1.one_le ℓ
              (fun a _ ↦ (a : ℝ)) (fun _ _ ↦ ⟨Nat.cast_nonneg _, le_rfl⟩)
            have habs10 : |(10 * |α|)| = 10 * |α| := abs_of_nonneg (by positivity)
            have h20 : 2 * (10 * |α|) = 20 * |α| := by ring
            rw [habs10, h20] at hsum_bd
            calc Real.log (p₀ : ℝ) * (|∏ p ∈ P.erase p₀, eulerFactor p (10 * |α|) ℓ| *
                    |∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
                      (a : ℝ) * (10 * |α|) ^ (a + b) /
                        ((p₀ : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))|)
                ≤ Real.log (p₀ : ℝ) * (Real.exp (ℓ : ℝ) * (10 * |α| * Real.exp (20 * |α|) /
                    (p₀ : ℝ))) := by gcongr
              _ = (10 * |α| * Real.exp (20 * |α|)) * (Real.log (p₀ : ℝ) / (p₀ : ℝ)) *
                    Real.exp (ℓ : ℝ) := by ring
        _ = (10 * |α| * Real.exp (20 * |α|)) * Llog * Real.exp (ℓ : ℝ) := by
            dsimp [Llog]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h10_exp : (10 : ℝ) ^ (-(ℓ : ℝ)) ≤ Real.exp (-(2 * (ℓ : ℝ))) := by
      have hexp2_le : Real.exp 2 ≤ 10 := by
        have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_pos 1]
      have h10_inv : (10 : ℝ)⁻¹ ≤ Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 2) hexp2_le
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
        show -(2 * (ℓ : ℝ)) = (ℓ : ℕ) * (-2 : ℝ) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h10_inv ℓ
    have hLlog_nn : 0 ≤ Llog := Finset.sum_nonneg fun p hp ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).1.one_le)) (Nat.cast_nonneg p)
    have hF_nn : 0 ≤ Ffull := Finset.prod_nonneg fun p hp ↦
      eulerFactor_nonneg (hP_prime p hp) α ℓ
    calc (∑ m₁ ∈ D, ∑ m₂ ∈ D,
            if m₁ ∉ B ∨ m₂ ∉ B then |gcdKernel α m₁ m₂| * Real.log (m₁ : ℝ) else 0)
        ≤ ∑ m₁ ∈ D, ∑ m₂ ∈ D,
            (10 : ℝ) ^ (-(ℓ : ℝ)) * (gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ)) := by
          refine Finset.sum_le_sum fun m₁ hm1 ↦ Finset.sum_le_sum fun m₂ hm2 ↦ ?_
          split_ifs with hnot
          · exact h10_bound m₁ hm1 m₂ hm2 hnot
          · exact mul_nonneg (by positivity) (mul_nonneg (by
              rw [gcdKernel_def]; split_ifs <;> positivity) (hlog_nn m₁ hm1))
      _ = (10 : ℝ) ^ (-(ℓ : ℝ)) *
            ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ * Real.log (m₁ : ℝ) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(2 * (ℓ : ℝ))) *
            ((10 * |α| * Real.exp (20 * |α|)) * Llog * Real.exp (ℓ : ℝ)) :=
          mul_le_mul h10_exp hsplit_10 (Finset.sum_nonneg fun m₁ hm1 ↦
            Finset.sum_nonneg fun m₂ _ ↦ mul_nonneg (by
              rw [gcdKernel_def]; split_ifs <;> positivity) (hlog_nn m₁ hm1))
            (Real.exp_pos _).le
      _ = (10 * |α| * Real.exp (20 * |α|)) * Real.exp (-(ℓ : ℝ)) * Llog := by
          rw [show Real.exp (-(2 * (ℓ : ℝ))) *
                ((10 * |α| * Real.exp (20 * |α|)) * Llog * Real.exp (ℓ : ℝ)) =
              (10 * |α| * Real.exp (20 * |α|)) *
                (Real.exp (-(2 * (ℓ : ℝ))) * Real.exp (ℓ : ℝ)) * Llog by ring,
            ← Real.exp_add, show -(2 * (ℓ : ℝ)) + (ℓ : ℝ) = -(ℓ : ℝ) by ring]
      _ ≤ (Real.exp ((ℓ : ℝ) / 5) * Real.exp (-(ℓ : ℝ))) * Llog := by
          have h10_le : 10 * |α| * Real.exp (20 * |α|) ≤ Real.exp ((ℓ : ℝ) / 5) := by
            nlinarith [Real.exp_pos (20 * |α|), abs_nonneg α]
          gcongr
      _ = Real.exp (-(ℓ : ℝ) / 5) * Real.exp (-(3 * (ℓ : ℝ) / 5)) * Llog := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ Ffull * 1 * Llog := by
          have hle1 : Real.exp (-(3 * (ℓ : ℝ) / 5)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ; linarith)
          gcongr
      _ = Llog * Ffull := by ring
  have hdiff_sub : ∀ (g : ℕ → ℕ → ℝ),
      (∀ m₁ ∈ D, ∀ m₂ ∈ D, 0 ≤ g m₁ m₂ ∧ g m₁ m₂ ≤ Real.log (m₁ : ℝ)) →
      |∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂| ≤
        |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂| + Llog * Ffull := fun g hg ↦ by
    have hsplit_eq : (∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂) -
          (∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂) =
        ∑ m₁ ∈ D, ∑ m₂ ∈ D,
          if m₁ ∉ B ∨ m₂ ∉ B then gcdKernel α m₁ m₂ * g m₁ m₂ else 0 := by
      have hrew1 : ∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂ =
          ∑ m₁ ∈ D, ∑ m₂ ∈ D,
            if ¬ (m₁ ∉ B ∨ m₂ ∉ B) then gcdKernel α m₁ m₂ * g m₁ m₂ else 0 := by
        have h1 : ∀ m₁ ∈ D,
            (if m₁ ∈ B then ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂ else 0) =
              ∑ m₂ ∈ D, if ¬ (m₁ ∉ B ∨ m₂ ∉ B) then gcdKernel α m₁ m₂ * g m₁ m₂ else 0 := by
          intro m₁ _
          by_cases hm1 : m₁ ∈ B
          · rw [ite_eq_left hm1, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            symm
            refine Finset.ext fun m₂ ↦ ?_
            rw [Finset.mem_filter]
            exact ⟨fun h ↦ by by_contra hm2; exact h.2 (Or.inr hm2),
              fun h ↦ ⟨hB_sub h, fun hnot ↦ hnot.elim (fun h1 ↦ h1 hm1) (fun h2 ↦ h2 h)⟩⟩
          · rw [ite_eq_right hm1]
            symm
            exact Finset.sum_eq_zero fun m₂ _ ↦ ite_eq_right (fun h ↦ h (Or.inl hm1))
        have hfil : D.filter (· ∈ B) = B := by
          refine Finset.ext fun m ↦ ?_
          rw [Finset.mem_filter]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hB_sub h, h⟩⟩
        calc ∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂
            = ∑ m₁ ∈ D, if m₁ ∈ B then ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂ else 0 := by
              rw [← Finset.sum_filter, hfil]
          _ = ∑ m₁ ∈ D, ∑ m₂ ∈ D,
                if ¬ (m₁ ∉ B ∨ m₂ ∉ B) then gcdKernel α m₁ m₂ * g m₁ m₂ else 0 :=
              Finset.sum_congr rfl h1
      rw [hrew1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      split_ifs <;> ring
    have hrem : |∑ m₁ ∈ D, ∑ m₂ ∈ D,
          if m₁ ∉ B ∨ m₂ ∉ B then gcdKernel α m₁ m₂ * g m₁ m₂ else 0| ≤ Llog * Ffull := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m₁ ∈ D, |∑ m₂ ∈ D,
              if m₁ ∉ B ∨ m₂ ∉ B then gcdKernel α m₁ m₂ * g m₁ m₂ else 0|
          ≤ ∑ m₁ ∈ D, ∑ m₂ ∈ D,
              |if m₁ ∉ B ∨ m₂ ∉ B then gcdKernel α m₁ m₂ * g m₁ m₂ else 0| :=
            Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m₁ ∈ D, ∑ m₂ ∈ D,
              if m₁ ∉ B ∨ m₂ ∉ B then |gcdKernel α m₁ m₂| * Real.log (m₁ : ℝ) else 0 := by
            refine Finset.sum_le_sum fun m₁ hm1 ↦ Finset.sum_le_sum fun m₂ hm2 ↦ ?_
            split_ifs with hnot
            · rw [abs_mul, abs_of_nonneg (hg m₁ hm1 m₂ hm2).1]
              exact mul_le_mul_of_nonneg_left (hg m₁ hm1 m₂ hm2).2 (abs_nonneg _)
            · simp
        _ ≤ Llog * Ffull := htail_bound
    have htri : |∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂| ≤
        |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂| +
          |(∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂) -
            (∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂)| := by
      have htri0 := abs_sub_le (∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂)
        (∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * g m₁ m₂) 0
      simp only [sub_zero] at htri0
      rw [abs_sub_comm (∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * g m₁ m₂), add_comm] at htri0
      exact htri0
    rw [hsplit_eq] at htri
    linarith
  have h1 := hdiff_sub (fun m₁ _ ↦ Real.log (m₁ : ℝ)) fun m₁ hm1 _ _ ↦
    ⟨Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hm1), le_rfl⟩
  have h2 := hdiff_sub (fun m₁ m₂ ↦ Real.log (m₁.gcd m₂ : ℝ)) fun m₁ hm1 m₂ hm2 ↦ by
    have hm1_pos := Nat.pos_of_mem_divisors hm1
    have hgcd_pos := Nat.gcd_pos_of_pos_left m₂ hm1_pos
    exact ⟨Real.log_nonneg (by exact_mod_cast hgcd_pos),
      Real.log_le_log (by exact_mod_cast hgcd_pos)
        (by exact_mod_cast Nat.le_of_dvd hm1_pos (Nat.gcd_dvd_left m₁ m₂))⟩
  refine ⟨?_, ?_⟩
  · rw [blockGcdLogNumSum_def]
    calc |∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * Real.log (m₁ : ℝ)|
        ≤ |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * Real.log (m₁ : ℝ)| + Llog * Ffull := h1
      _ ≤ (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull +
            Llog * Ffull := add_le_add hfull_num le_rfl
      _ = (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|) + 1) * Llog * Ffull := by ring
  · rw [blockGcdLogGcdSum_def]
    calc |∑ m₁ ∈ B, ∑ m₂ ∈ B, gcdKernel α m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)|
        ≤ |∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel α m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)| +
            Llog * Ffull := h2
      _ ≤ (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|)) * Llog * Ffull +
            Llog * Ffull := add_le_add hfull_gcd le_rfl
      _ = (4 * Real.exp (-(2 * α / 3)) * |α| * Real.exp (2 * |α|) + 1) * Llog * Ffull := by ring

end Papers.arxiv_2412_02080
