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

public import Papers.arxiv_2412_02080.Prop5

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors

/-!
# Signed Block Euler-Product and GCD Bilinear Estimates

Single-block Euler-product bounds for the GCD bilinear form
$$\sum_{m_1, m_2} \frac{\gcd(m_1, m_2)}{m_1 m_2}\, c(m_1)\, c(m_2)$$
arising in the twisted second moment proof of Proposition \ref{Prop6} of Peng Gao's preprint
`arXiv:2412.02080v1` (*Lower bounds for negative moments of Dirichlet $L$-functions to a fixed
modulus*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_02080.gcdKernel`: normalized bilinear kernel
  $\gcd(m_1, m_2) \alpha^{\Omega(m_1) + \Omega(m_2)} / (m_1 m_2 w(m_1) w(m_2))$.
- `Papers.arxiv_2412_02080.eulerFactor`: local prime-power Euler factor $E_p(\alpha, \ell)$.
- `Papers.arxiv_2412_02080.sum_divisors_gcdKernel_eq_prod`,
  `Papers.arxiv_2412_02080.sum_subset_gcdKernel_eq_sum_totient_sq`: totient square-sum and
  full-divisor Euler-product identities.
- `Papers.arxiv_2412_02080.eulerFactor_le_exp`,
  `Papers.arxiv_2412_02080.prod_eulerFactor_lower_bound`: prime-power upper and lower bounds
  producing the exponent $\alpha^2 + 2\alpha = k^2 - 1$ at $\alpha = k - 1$.
- `Papers.arxiv_2412_02080.blockGcdSum`, `Papers.arxiv_2412_02080.blockGcdLogNumSum`,
  `Papers.arxiv_2412_02080.blockGcdLogGcdSum`, and `blockGcdSum_le`.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2.4 (`Proof of Proposition \ref{Prop6}`, `\eqref{Nestmation}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

/-! ### Multiplicative Bi-Sums and Totient Square-Sum Identity -/

/-- Coprime multiplicativity of `Nat.gcd` across two products. -/
theorem gcd_mul_mul_of_coprime {m₁ m₂ n₁ n₂ : ℕ} (hcop : (m₁ * m₂).Coprime (n₁ * n₂)) :
    (m₁ * n₁).gcd (m₂ * n₂) = m₁.gcd m₂ * n₁.gcd n₂ := by
  have hm₁n₁ : m₁.Coprime n₁ :=
    (hcop.coprime_dvd_left (dvd_mul_right m₁ m₂)).coprime_dvd_right (dvd_mul_right n₁ n₂)
  have hm₁n₂ : m₁.Coprime n₂ :=
    (hcop.coprime_dvd_left (dvd_mul_right m₁ m₂)).coprime_dvd_right (dvd_mul_left n₂ n₁)
  have hm₂n₁ : m₂.Coprime n₁ :=
    (hcop.coprime_dvd_left (dvd_mul_left m₂ m₁)).coprime_dvd_right (dvd_mul_right n₁ n₂)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd
    (mul_dvd_mul (Nat.gcd_dvd_left m₁ m₂) (Nat.gcd_dvd_left n₁ n₂))
    (mul_dvd_mul (Nat.gcd_dvd_right m₁ m₂) (Nat.gcd_dvd_right n₁ n₂)))
  set g := (m₁ * n₁).gcd (m₂ * n₂)
  have hg1 : g ∣ m₁ * n₁ := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ m₂ * n₂ := Nat.gcd_dvd_right _ _
  have hsplit : g.gcd m₁ * g.gcd n₁ = g :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hm₁n₁).mpr hg1
  have hdvd1 : g.gcd m₁ ∣ m₁.gcd m₂ := by
    refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    have hcop_n2 : (g.gcd m₁).Coprime n₂ := hm₁n₂.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    exact hcop_n2.dvd_of_dvd_mul_right ((Nat.gcd_dvd_left g m₁).trans hg2)
  have hdvd2 : g.gcd n₁ ∣ n₁.gcd n₂ := by
    refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    have hcop_m2 : (g.gcd n₁).Coprime m₂ := hm₂n₁.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    exact hcop_m2.dvd_of_dvd_mul_left ((Nat.gcd_dvd_left g n₁).trans hg2)
  rw [← hsplit]
  exact mul_dvd_mul hdvd1 hdvd2

/-- Two-variable finitary Euler product over `(∏ p ∈ F, p ^ B p).divisors`. -/
theorem sum_divisors_prod_pow_eq_prod_Iic_two {A : Type*} [CommSemiring A]
    {f : ℕ → ℕ → A} (hf₁ : f 1 1 = 1)
    (hmul : ∀ {m₁ m₂ n₁ n₂ : ℕ}, (m₁ * m₂).Coprime (n₁ * n₂) →
      f (m₁ * n₁) (m₂ * n₂) = f m₁ m₂ * f n₁ n₂)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (B : ℕ → ℕ) :
    ∑ m₁ ∈ (∏ p ∈ F, p ^ B p).divisors, ∑ m₂ ∈ (∏ p ∈ F, p ^ B p).divisors, f m₁ m₂ =
      ∏ p ∈ F, ∑ a ∈ Finset.Iic (B p), ∑ b ∈ Finset.Iic (B p), f (p ^ a) (p ^ b) := by
  classical
  induction F using Finset.induction with
  | empty => simp [hf₁]
  | insert p F' hpF' ih =>
    have hp : p.Prime := hF p (Finset.mem_insert_self p F')
    have hF' : ∀ q ∈ F', q.Prime := fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpF', Finset.prod_insert hpF']
    have hcop : (p ^ B p).Coprime (∏ q ∈ F', q ^ B q) := Nat.Coprime.pow_left (B p)
      (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right (B q)
        ((Nat.coprime_primes hp (hF' q hq)).mpr fun h ↦ hpF' (h ▸ hq)))
    set Dp := (p ^ B p).divisors
    set DF := (∏ q ∈ F', q ^ B q).divisors
    have hsplit : ∀ g : ℕ → A,
        ∑ m ∈ (p ^ B p * ∏ q ∈ F', q ^ B q).divisors, g m =
          ∑ a ∈ Dp, ∑ b ∈ DF, g (a * b) := fun g ↦ by
      rw [Nat.Coprime.divisors_mul hcop, Finset.sum_map]
      change ∑ x ∈ (Dp ×ˢ DF).attach, g (x.1.1 * x.1.2) = ∑ a ∈ Dp, ∑ b ∈ DF, g (a * b)
      rw [Finset.sum_attach (Dp ×ˢ DF) (fun x ↦ g (x.1 * x.2))]
      exact Finset.sum_product' Dp DF (fun a b ↦ g (a * b))
    rw [hsplit]
    have hsplit2 :
        ∑ a₁ ∈ Dp, ∑ b₁ ∈ DF, ∑ m₂ ∈ (p ^ B p * ∏ q ∈ F', q ^ B q).divisors, f (a₁ * b₁) m₂ =
          ∑ a₁ ∈ Dp, ∑ b₁ ∈ DF, ∑ a₂ ∈ Dp, ∑ b₂ ∈ DF, f (a₁ * b₁) (a₂ * b₂) := by
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
      exact hsplit (f (a₁ * b₁))
    rw [hsplit2]
    have hterm : ∀ a₁ ∈ Dp, ∀ b₁ ∈ DF, ∀ a₂ ∈ Dp, ∀ b₂ ∈ DF,
        f (a₁ * b₁) (a₂ * b₂) = f a₁ a₂ * f b₁ b₂ := fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦ by
      have ha : a₁ * a₂ ∣ p ^ B p * p ^ B p :=
        mul_dvd_mul (Nat.dvd_of_mem_divisors ha₁) (Nat.dvd_of_mem_divisors ha₂)
      have hb : b₁ * b₂ ∣ (∏ q ∈ F', q ^ B q) * (∏ q ∈ F', q ^ B q) :=
        mul_dvd_mul (Nat.dvd_of_mem_divisors hb₁) (Nat.dvd_of_mem_divisors hb₂)
      exact hmul (((hcop.mul_right hcop).mul_left (hcop.mul_right hcop)).coprime_dvd_left ha
        |>.coprime_dvd_right hb)
    calc ∑ a₁ ∈ Dp, ∑ b₁ ∈ DF, ∑ a₂ ∈ Dp, ∑ b₂ ∈ DF, f (a₁ * b₁) (a₂ * b₂)
        = ∑ a₁ ∈ Dp, ∑ b₁ ∈ DF, ∑ a₂ ∈ Dp, ∑ b₂ ∈ DF, f a₁ a₂ * f b₁ b₂ := by
          refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun b₁ hb₁ ↦
            Finset.sum_congr rfl fun a₂ ha₂ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦
            hterm a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
      _ = ∑ a₁ ∈ Dp, ∑ a₂ ∈ Dp, ∑ b₁ ∈ DF, ∑ b₂ ∈ DF, f a₁ a₂ * f b₁ b₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (∑ a₁ ∈ Dp, ∑ a₂ ∈ Dp, f a₁ a₂) * (∑ b₁ ∈ DF, ∑ b₂ ∈ DF, f b₁ b₂) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ a ∈ Finset.Iic (B p), ∑ b ∈ Finset.Iic (B p), f (p ^ a) (p ^ b)) *
            ∏ q ∈ F', ∑ a ∈ Finset.Iic (B q), ∑ b ∈ Finset.Iic (B q), f (q ^ a) (q ^ b) := by
          rw [ih hF']
          congr 1
          rw [Nat.sum_divisors_prime_pow hp]
          refine Finset.sum_congr (by ext k; simp) fun a _ ↦ ?_
          rw [Nat.sum_divisors_prime_pow hp]
          exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Normalized GCD bilinear kernel
$\gcd(m_1, m_2) \alpha^{\Omega(m_1) + \Omega(m_2)} / (m_1 m_2 w(m_1) w(m_2))$, guarded to `0` if
`m₁ = 0` or `m₂ = 0`. -/
noncomputable def gcdKernel (α : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  if m₁ = 0 ∨ m₂ = 0 then 0 else
    ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
      (α ^ (Ω m₁ + Ω m₂) / ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ)))

/-- Definitional formula for `gcdKernel`. -/
theorem gcdKernel_def (α : ℝ) (m₁ m₂ : ℕ) :
    gcdKernel α m₁ m₂ = if m₁ = 0 ∨ m₂ = 0 then 0 else
      ((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
        (α ^ (Ω m₁ + Ω m₂) / ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ))) := rfl

/-- Evaluation `gcdKernel α 1 1 = 1`. -/
@[simp, grind =]
theorem gcdKernel_one_one (α : ℝ) : gcdKernel α 1 1 = 1 := by
  simp [gcdKernel_def]

/-- Coprime multiplicativity of `gcdKernel`. -/
theorem gcdKernel_mul_of_coprime (α : ℝ) {m₁ m₂ n₁ n₂ : ℕ}
    (hcop : (m₁ * m₂).Coprime (n₁ * n₂)) :
    gcdKernel α (m₁ * n₁) (m₂ * n₂) = gcdKernel α m₁ m₂ * gcdKernel α n₁ n₂ := by
  by_cases hm : m₁ = 0 ∨ m₂ = 0
  · rcases hm with rfl | rfl <;> simp [gcdKernel_def]
  by_cases hn : n₁ = 0 ∨ n₂ = 0
  · rcases hn with rfl | rfl <;> simp [gcdKernel_def]
  push Not at hm hn
  have hmul_ne : m₁ * n₁ ≠ 0 ∧ m₂ * n₂ ≠ 0 :=
    ⟨mul_ne_zero hm.1 hn.1, mul_ne_zero hm.2 hn.2⟩
  have hm₁n₁ : m₁.Coprime n₁ :=
    (hcop.coprime_dvd_left (dvd_mul_right m₁ m₂)).coprime_dvd_right (dvd_mul_right n₁ n₂)
  have hm₂n₂ : m₂.Coprime n₂ :=
    (hcop.coprime_dvd_left (dvd_mul_left m₂ m₁)).coprime_dvd_right (dvd_mul_left n₂ n₁)
  rw [gcdKernel_def, gcdKernel_def, gcdKernel_def,
    ite_eq_right (not_or.mpr hmul_ne), ite_eq_right (not_or.mpr hm),
    ite_eq_right (not_or.mpr hn), gcd_mul_mul_of_coprime hcop,
    ArithmeticFunction.cardFactors_mul hm.1 hn.1, ArithmeticFunction.cardFactors_mul hm.2 hn.2,
    wWeight_mul_of_coprime hm₁n₁, wWeight_mul_of_coprime hm₂n₂]
  have hexp : Ω m₁ + Ω n₁ + (Ω m₂ + Ω n₂) = (Ω m₁ + Ω m₂) + (Ω n₁ + Ω n₂) := by ring
  rw [hexp, pow_add]
  push_cast
  ring

/-- Evaluation of `gcdKernel` on powers of a prime `p`. -/
theorem gcdKernel_prime_pow (α : ℝ) {p a b : ℕ} (hp : p.Prime) :
    gcdKernel α (p ^ a) (p ^ b) =
      α ^ (a + b) / ((p : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
  have hne : p ^ a ≠ 0 ∧ p ^ b ≠ 0 := ⟨pow_ne_zero a hp.ne_zero, pow_ne_zero b hp.ne_zero⟩
  rw [gcdKernel_def, ite_eq_right (not_or.mpr hne),
    ArithmeticFunction.cardFactors_apply_prime_pow hp,
    ArithmeticFunction.cardFactors_apply_prime_pow hp,
    wWeight_prime_pow hp, wWeight_prime_pow hp]
  have hgcd : (p ^ a).gcd (p ^ b) = p ^ min a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, Nat.gcd_eq_left (Nat.pow_dvd_pow p hab)]
    · rw [min_eq_right hba, Nat.gcd_eq_right (Nat.pow_dvd_pow p hba)]
  rw [hgcd]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsplit : ((p ^ min a b : ℕ) : ℝ) / (((p ^ a : ℕ) : ℝ) * ((p ^ b : ℕ) : ℝ)) =
      1 / (p : ℝ) ^ max a b := by
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add,
      add_comm (min a b) (max a b), max_add_min]
  rw [hsplit]
  ring

/-- Local prime-power Euler factor $E_p(\alpha, \ell) = \sum_{0 \le a, b \le \ell}
\alpha^{a + b} / (p^{\max(a, b)} a! b!)$. -/
noncomputable def eulerFactor (p : ℕ) (α : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
    α ^ (a + b) / ((p : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ))

/-- Definitional formula for `eulerFactor`. -/
theorem eulerFactor_def (p : ℕ) (α : ℝ) (ℓ : ℕ) :
    eulerFactor p α ℓ = ∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
      α ^ (a + b) / ((p : ℝ) ^ max a b * (a.factorial : ℝ) * (b.factorial : ℝ)) := rfl

/-- Full-divisor Euler product identity for `gcdKernel`. -/
theorem sum_divisors_gcdKernel_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) (ℓ : ℕ) :
    ∑ m₁ ∈ (∏ p ∈ P, p ^ ℓ).divisors, ∑ m₂ ∈ (∏ p ∈ P, p ^ ℓ).divisors, gcdKernel α m₁ m₂ =
      ∏ p ∈ P, eulerFactor p α ℓ := by
  rw [sum_divisors_prod_pow_eq_prod_Iic_two (gcdKernel_one_one α)
    (fun hcop ↦ gcdKernel_mul_of_coprime α hcop) hP (fun _ ↦ ℓ)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact gcdKernel_prime_pow α (hP p hp)

/-- Totient square-sum identity for `gcdKernel` over any finite subset `S₀` of
`D := (∏ p ∈ F, p ^ B p).divisors`. -/
theorem sum_subset_gcdKernel_eq_sum_totient_sq {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    (B : ℕ → ℕ) (α : ℝ) {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ (∏ p ∈ F, p ^ B p).divisors) :
    ∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, gcdKernel α m₁ m₂ =
      ∑ d ∈ (∏ p ∈ F, p ^ B p).divisors, (d.totient : ℝ) *
        (∑ m ∈ S₀.filter (fun m ↦ d ∣ m), α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
  classical
  set D := (∏ p ∈ F, p ^ B p).divisors
  have hprod_ne : ∏ p ∈ F, p ^ B p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hF p hp).ne_zero
  have hm_ne : ∀ m ∈ S₀, m ≠ 0 := fun m hm h0 ↦
    hprod_ne (zero_dvd_iff.mp (h0 ▸ Nat.dvd_of_mem_divisors (hS₀ hm)))
  have hgcd_eq : ∀ m₁ ∈ S₀, ∀ m₂ ∈ S₀,
      gcdKernel α m₁ m₂ = ∑ d ∈ D, (if d ∣ m₁ ∧ d ∣ m₂ then
        (d.totient : ℝ) * (α ^ Ω m₁ / ((m₁ : ℝ) * (wWeight m₁ : ℝ))) *
          (α ^ Ω m₂ / ((m₂ : ℝ) * (wWeight m₂ : ℝ))) else 0) := fun m₁ hm₁ m₂ hm₂ ↦ by
    have hm1 := hm_ne m₁ hm₁
    have hm2 := hm_ne m₂ hm₂
    have hsum_tot : (m₁.gcd m₂ : ℝ) = ∑ d ∈ D, if d ∣ m₁ ∧ d ∣ m₂ then (d.totient : ℝ) else 0 := by
      have hsub : (m₁.gcd m₂).divisors ⊆ D := fun d hd ↦ by
        rw [Nat.mem_divisors] at hd ⊢
        refine ⟨hd.1.trans ((Nat.gcd_dvd_left m₁ m₂).trans (Nat.dvd_of_mem_divisors (hS₀ hm₁))),
          hprod_ne⟩
      have hfil : D.filter (fun d ↦ d ∣ m₁ ∧ d ∣ m₂) = (m₁.gcd m₂).divisors := by
        ext d
        rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
        refine ⟨fun h ↦ ⟨Nat.dvd_gcd h.2.1 h.2.2, Nat.gcd_ne_zero_left hm1⟩, fun h ↦ ?_⟩
        exact ⟨⟨h.1.trans ((Nat.gcd_dvd_left m₁ m₂).trans
          (Nat.dvd_of_mem_divisors (hS₀ hm₁))), hprod_ne⟩,
          h.1.trans (Nat.gcd_dvd_left m₁ m₂), h.1.trans (Nat.gcd_dvd_right m₁ m₂)⟩
      have hnat := Nat.sum_totient (m₁.gcd m₂)
      have hreal : (m₁.gcd m₂ : ℝ) = ∑ d ∈ (m₁.gcd m₂).divisors, (d.totient : ℝ) := by
        exact_mod_cast hnat.symm
      rw [hreal, ← hfil, Finset.sum_filter]
    rw [gcdKernel_def, ite_eq_right (not_or.mpr ⟨hm1, hm2⟩), hsum_tot, div_eq_mul_inv,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> [ring; simp]
  calc ∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, gcdKernel α m₁ m₂
      = ∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, ∑ d ∈ D, (if d ∣ m₁ ∧ d ∣ m₂ then
          (d.totient : ℝ) * (α ^ Ω m₁ / ((m₁ : ℝ) * (wWeight m₁ : ℝ))) *
            (α ^ Ω m₂ / ((m₂ : ℝ) * (wWeight m₂ : ℝ))) else 0) :=
        Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ hgcd_eq m₁ hm₁ m₂ hm₂
    _ = ∑ m₁ ∈ S₀, ∑ d ∈ D, ∑ m₂ ∈ S₀, (if d ∣ m₁ ∧ d ∣ m₂ then
          (d.totient : ℝ) * (α ^ Ω m₁ / ((m₁ : ℝ) * (wWeight m₁ : ℝ))) *
            (α ^ Ω m₂ / ((m₂ : ℝ) * (wWeight m₂ : ℝ))) else 0) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d ∈ D, ∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, (if d ∣ m₁ ∧ d ∣ m₂ then
          (d.totient : ℝ) * (α ^ Ω m₁ / ((m₁ : ℝ) * (wWeight m₁ : ℝ))) *
            (α ^ Ω m₂ / ((m₂ : ℝ) * (wWeight m₂ : ℝ))) else 0) := Finset.sum_comm
    _ = ∑ d ∈ D, (d.totient : ℝ) *
          (∑ m ∈ S₀.filter (fun m ↦ d ∣ m), α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        by_cases h1 : d ∣ m₁
        · rw [ite_eq_left h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          by_cases h2 : d ∣ m₂
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
          · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero]
        · simp [h1]

/-- Nonnegativity of `∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, gcdKernel α m₁ m₂` for any `S₀ ⊆ D`. -/
theorem sum_subset_gcdKernel_nonneg {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    (B : ℕ → ℕ) (α : ℝ) {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ (∏ p ∈ F, p ^ B p).divisors) :
    0 ≤ ∑ m₁ ∈ S₀, ∑ m₂ ∈ S₀, gcdKernel α m₁ m₂ := by
  rw [sum_subset_gcdKernel_eq_sum_totient_sq hF B α hS₀]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Splitting bound comparing a subset `B₀ ⊆ D` to the full divisor set `D` and the tail
`D \ B₀` via `(A - B)^2 ≤ (1 + δ) A^2 + (1 + δ⁻¹) B^2`. -/
theorem sum_subset_gcdKernel_le_split {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime)
    (B : ℕ → ℕ) (α : ℝ) {B₀ : Finset ℕ} (hB₀ : B₀ ⊆ (∏ p ∈ F, p ^ B p).divisors)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ m₁ ∈ B₀, ∑ m₂ ∈ B₀, gcdKernel α m₁ m₂ ≤
      (1 + δ) * ∑ m₁ ∈ (∏ p ∈ F, p ^ B p).divisors,
          ∑ m₂ ∈ (∏ p ∈ F, p ^ B p).divisors, gcdKernel α m₁ m₂ +
        (1 + δ⁻¹) * ∑ m₁ ∈ (∏ p ∈ F, p ^ B p).divisors \ B₀,
          ∑ m₂ ∈ (∏ p ∈ F, p ^ B p).divisors \ B₀, gcdKernel |α| m₁ m₂ := by
  set D := (∏ p ∈ F, p ^ B p).divisors
  rw [sum_subset_gcdKernel_eq_sum_totient_sq hF B α hB₀,
    sum_subset_gcdKernel_eq_sum_totient_sq hF B α Finset.Subset.rfl,
    sum_subset_gcdKernel_eq_sum_totient_sq hF B |α| Finset.sdiff_subset]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  let f : ℕ → ℝ := fun m ↦ α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))
  let g : ℕ → ℝ := fun m ↦ |α| ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))
  have hsplit : ∑ m ∈ B₀.filter (fun m ↦ d ∣ m), f m =
      (∑ m ∈ D.filter (fun m ↦ d ∣ m), f m) -
        ∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m := by
    have hpart : (D.filter (fun m ↦ d ∣ m)) =
        (B₀.filter (fun m ↦ d ∣ m)) ∪ ((D \ B₀).filter (fun m ↦ d ∣ m)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ⟨hmD, hdm⟩
        by_cases hmB : m ∈ B₀
        · exact Or.inl ⟨hmB, hdm⟩
        · exact Or.inr ⟨⟨hmD, hmB⟩, hdm⟩
      · rintro (⟨hmB, hdm⟩ | ⟨⟨hmD, _⟩, hdm⟩)
        · exact ⟨hB₀ hmB, hdm⟩
        · exact ⟨hmD, hdm⟩
    have hdisj : Disjoint (B₀.filter (fun m ↦ d ∣ m)) ((D \ B₀).filter (fun m ↦ d ∣ m)) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm2).1).2 (Finset.mem_filter.mp hm1).1
    rw [hpart, Finset.sum_union hdisj, add_sub_cancel_right]
  have hAB : (∑ m ∈ B₀.filter (fun m ↦ d ∣ m), f m) ^ 2 ≤
      (1 + δ) * (∑ m ∈ D.filter (fun m ↦ d ∣ m), f m) ^ 2 +
        (1 + δ⁻¹) * (∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m) ^ 2 := by
    rw [hsplit]
    set A := ∑ m ∈ D.filter (fun m ↦ d ∣ m), f m
    set T := ∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m
    have hpos : 0 ≤ (δ * A + T) ^ 2 := sq_nonneg _
    have hid : δ * ((1 + δ) * A ^ 2 + (1 + δ⁻¹) * T ^ 2 - (A - T) ^ 2) = (δ * A + T) ^ 2 := by
      field_simp [hδ.ne']
      ring
    have hdiff : 0 ≤ (1 + δ) * A ^ 2 + (1 + δ⁻¹) * T ^ 2 - (A - T) ^ 2 :=
      nonneg_of_mul_nonneg_right (hid ▸ hpos) hδ
    linarith
  have hT_abs : (∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m) ^ 2 ≤
      (∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), g m) ^ 2 := by
    have habs : |∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m| ≤
        ∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), g m := by
      calc |∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m|
          ≤ ∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), |f m| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), g m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp [f, g]
            rw [abs_div, abs_pow]
            congr 1
            exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg (wWeight m)))
    rw [← sq_abs (∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), f m)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcomb : (∑ m ∈ B₀.filter (fun m ↦ d ∣ m), f m) ^ 2 ≤
      (1 + δ) * (∑ m ∈ D.filter (fun m ↦ d ∣ m), f m) ^ 2 +
        (1 + δ⁻¹) * (∑ m ∈ (D \ B₀).filter (fun m ↦ d ∣ m), g m) ^ 2 :=
    hAB.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hT_abs (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg d.totient)
  linarith

/-! ### Prime-Power `eulerFactor` Upper and Lower Bounds -/

/-- Nonnegativity `0 ≤ eulerFactor p α ℓ` for every prime `p`. -/
theorem eulerFactor_nonneg {p : ℕ} (hp : p.Prime) (α : ℝ) (ℓ : ℕ) :
    0 ≤ eulerFactor p α ℓ := by
  have h := sum_divisors_gcdKernel_eq_prod (P := {p}) (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; exact hq ▸ hp) α ℓ
  simp only [Finset.prod_singleton] at h
  rw [← h]
  exact sum_subset_gcdKernel_nonneg (F := {p}) (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; exact hq ▸ hp) (fun _ ↦ ℓ) α
    (by simp only [Finset.prod_singleton]; exact Finset.Subset.rfl)

/-- Small-prime / all-prime lower bound `eulerFactor p α ℓ ≥ (1 / 4) * exp (2 * α / 3)` for
primes `p ≥ 3`, `α ≤ 0`, and `ℓ` large enough (`10 * |α| / 3 ≤ ℓ` and `|α| / 3 + 1 ≤ ℓ`). -/
theorem eulerFactor_ge_small {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {α : ℝ} (hα : α ≤ 0)
    {ℓ : ℕ} (hℓ1 : 10 * |α| / 3 ≤ (ℓ : ℝ)) (hℓ2 : |α| / 3 + 1 ≤ (ℓ : ℝ)) :
    (1 / 4 : ℝ) * Real.exp (2 * α / 3) ≤ eulerFactor p α ℓ := by
  have hprod_eq := sum_divisors_gcdKernel_eq_prod (P := {p}) (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; exact hq ▸ hp) α ℓ
  have htot := sum_subset_gcdKernel_eq_sum_totient_sq (F := {p}) (fun q hq ↦ by
    rw [Finset.mem_singleton] at hq; exact hq ▸ hp) (fun _ ↦ ℓ) α
    (by simp only [Finset.prod_singleton]; exact Finset.Subset.rfl)
  simp only [Finset.prod_singleton] at hprod_eq htot
  rw [← hprod_eq, htot]
  have h1_mem : (1 : ℕ) ∈ (p ^ ℓ).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero ℓ hp.ne_zero)
  have hterm1 : (1 : ℝ) *
      (∑ m ∈ (p ^ ℓ).divisors.filter (fun m ↦ 1 ∣ m), α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 ≤
      ∑ d ∈ (p ^ ℓ).divisors, (d.totient : ℝ) *
        (∑ m ∈ (p ^ ℓ).divisors.filter (fun m ↦ d ∣ m),
          α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2 := by
    have hle := Finset.single_le_sum (f := fun d : ℕ ↦ (d.totient : ℝ) *
      (∑ m ∈ (p ^ ℓ).divisors.filter (fun m ↦ d ∣ m),
        α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ))) ^ 2)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h1_mem
    simpa using hle
  have hsum1 : ∑ m ∈ (p ^ ℓ).divisors.filter (fun m ↦ 1 ∣ m),
      α ^ Ω m / ((m : ℝ) * (wWeight m : ℝ)) =
      (AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re := by
    have hfil : (p ^ ℓ).divisors.filter (fun m ↦ 1 ∣ m) = (p ^ ℓ).divisors := by
      ext m; simp
    rw [hfil, Nat.sum_divisors_prime_pow hp, AnalyticNumberTheory.truncExp_def, Complex.re_sum]
    rw [show Finset.range (ℓ + 1) = Finset.Iic ℓ by ext r; simp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ArithmeticFunction.cardFactors_apply_prime_pow hp, wWeight_prime_pow hp]
    have hc : (((α / (p : ℝ) : ℝ) : ℂ) ^ r / (r.factorial : ℂ)).re =
        (α / (p : ℝ)) ^ r / (r.factorial : ℝ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hc, Nat.cast_pow, div_pow]
    ring
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hz_norm : ‖((α / (p : ℝ) : ℝ) : ℂ)‖ ≤ 1 * (ℓ : ℝ) / 10 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ))]
    calc |α| / (p : ℝ) ≤ |α| / 3 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hp_real
      _ ≤ 1 * (ℓ : ℝ) / 10 := by linarith
  have htail := AnalyticNumberTheory.norm_truncExp_sub_exp_le_of_norm_le
    (K := ℓ) (a := 1) (z := ((α / (p : ℝ) : ℝ) : ℂ)) one_pos le_rfl hz_norm
  have htail1 : |(AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re -
      Real.exp (α / (p : ℝ))| ≤ Real.exp (-(ℓ : ℝ)) := by
    have hre : (AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re -
        Real.exp (α / (p : ℝ)) =
        (AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ) -
          Complex.exp (((α / (p : ℝ) : ℝ) : ℂ))).re := by
      rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hre_le : |(AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re -
        Real.exp (α / (p : ℝ))| ≤
        ‖AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ) -
          Complex.exp (((α / (p : ℝ) : ℝ) : ℂ))‖ := by
      rw [hre]; exact Complex.abs_re_le_norm _
    have h10 : (1 * Real.exp 1 / 10) ^ ℓ ≤ Real.exp (-(ℓ : ℝ)) := by
      rw [show -(ℓ : ℝ) = (ℓ : ℕ) * (-1 : ℝ) by ring, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ ℓ
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hneg : 272 / 1000 ≤ Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg]
        have hinv : (1000 / 272 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
          inv_anti₀ (Real.exp_pos 1) (by linarith)
        linarith
      linarith
    exact hre_le.trans (htail.1.trans (htail.2.trans h10))
  have hexp_p : Real.exp (α / 3) ≤ Real.exp (α / (p : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hinv : (p : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_real
    have hmul := mul_le_mul_of_nonpos_left hinv hα
    linarith
  have hexp_ell : Real.exp (-(ℓ : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (α / 3) := by
    have habs_neg : α = -|α| := by linarith [abs_of_nonpos hα]
    have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
    calc Real.exp (-(ℓ : ℝ)) ≤ Real.exp (-1 + α / 3) := by
          refine Real.exp_le_exp.mpr ?_
          rw [habs_neg]; linarith
      _ = Real.exp (-1 : ℝ) * Real.exp (α / 3) := Real.exp_add _ _
      _ ≤ (1 / 2 : ℝ) * Real.exp (α / 3) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  have htrunc_ge : (1 / 2 : ℝ) * Real.exp (α / 3) ≤
      (AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re := by
    linarith [(abs_le.mp htail1).1]
  have hsq : (1 / 4 : ℝ) * Real.exp (2 * α / 3) ≤
      ((AnalyticNumberTheory.truncExp ℓ ((α / (p : ℝ) : ℝ) : ℂ)).re) ^ 2 := by
    have h23 : ((1 / 2 : ℝ) * Real.exp (α / 3)) ^ 2 = (1 / 4 : ℝ) * Real.exp (2 * α / 3) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num; ring
    rw [← h23]
    exact pow_le_pow_left₀ (by positivity) htrunc_ge 2
  rw [hsum1] at hterm1
  linarith

/-- Two-term expansion + tail bound for `eulerFactor p α ℓ`. -/
theorem abs_eulerFactor_sub_main_le {p : ℕ} (hp : p.Prime) (α : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    |eulerFactor p α ℓ - (1 + (2 * α + α ^ 2) / (p : ℝ))| ≤
      Real.exp (2 * |α|) / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set f : ℕ × ℕ → ℝ := fun x ↦
    α ^ (x.1 + x.2) / ((p : ℝ) ^ max x.1 x.2 * (x.1.factorial : ℝ) * (x.2.factorial : ℝ))
  have hsum_eq : eulerFactor p α ℓ = ∑ x ∈ Finset.Iic ℓ ×ˢ Finset.Iic ℓ, f x := by
    rw [eulerFactor_def]
    exact (Finset.sum_product' (Finset.Iic ℓ) (Finset.Iic ℓ) (fun a b ↦ f (a, b))).symm
  set S₀ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  have hS₀_sub : S₀ ⊆ Finset.Iic ℓ ×ˢ Finset.Iic ℓ := by
    intro x hx
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_product, Finset.mem_Iic] <;> omega
  have hS₀_sum : ∑ x ∈ S₀, f x = 1 + (2 * α + α ^ 2) / (p : ℝ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp [f]
    norm_num [hp_pos.ne']
    ring
  have hdiff : eulerFactor p α ℓ - (1 + (2 * α + α ^ 2) / (p : ℝ)) =
      ∑ x ∈ (Finset.Iic ℓ ×ˢ Finset.Iic ℓ) \ S₀, f x := by
    rw [hsum_eq, ← hS₀_sum, ← Finset.sum_sdiff hS₀_sub, add_sub_cancel_right]
  have hmax2 : ∀ x ∈ (Finset.Iic ℓ ×ˢ Finset.Iic ℓ) \ S₀, 2 ≤ max x.1 x.2 := by
    intro ⟨a, b⟩ hx
    have hnot := (Finset.mem_sdiff.mp hx).2
    by_contra! hlt
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [S₀] at hnot
  have hterm : ∀ x ∈ (Finset.Iic ℓ ×ˢ Finset.Iic ℓ) \ S₀,
      |f x| ≤ (|α| ^ x.1 / (x.1.factorial : ℝ)) * (|α| ^ x.2 / (x.2.factorial : ℝ)) /
        (p : ℝ) ^ 2 := fun x hx ↦ by
    have h2 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ max x.1 x.2 :=
      pow_le_pow_right₀ hp_ge1 (hmax2 x hx)
    dsimp [f]
    have hden_nn : 0 ≤ (p : ℝ) ^ max x.1 x.2 * (x.1.factorial : ℝ) * (x.2.factorial : ℝ) := by
      positivity
    rw [abs_div, abs_pow, abs_of_nonneg hden_nn]
    have hnum_eq : |α| ^ (x.1 + x.2) /
        ((p : ℝ) ^ max x.1 x.2 * (x.1.factorial : ℝ) * (x.2.factorial : ℝ)) =
        (|α| ^ x.1 / (x.1.factorial : ℝ)) * (|α| ^ x.2 / (x.2.factorial : ℝ)) /
          (p : ℝ) ^ max x.1 x.2 := by
      rw [pow_add]; ring
    rw [hnum_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have htail_le :
      ∑ x ∈ (Finset.Iic ℓ ×ˢ Finset.Iic ℓ) \ S₀,
          (|α| ^ x.1 / (x.1.factorial : ℝ)) * (|α| ^ x.2 / (x.2.factorial : ℝ)) / (p : ℝ) ^ 2 ≤
        Real.exp (2 * |α|) / (p : ℝ) ^ 2 := by
    calc ∑ x ∈ (Finset.Iic ℓ ×ˢ Finset.Iic ℓ) \ S₀,
          (|α| ^ x.1 / (x.1.factorial : ℝ)) * (|α| ^ x.2 / (x.2.factorial : ℝ)) / (p : ℝ) ^ 2
        ≤ ∑ x ∈ Finset.Iic ℓ ×ˢ Finset.Iic ℓ,
            (|α| ^ x.1 / (x.1.factorial : ℝ)) * (|α| ^ x.2 / (x.2.factorial : ℝ)) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by positivity
      _ = (∑ a ∈ Finset.Iic ℓ, ∑ b ∈ Finset.Iic ℓ,
            (|α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ))) / (p : ℝ) ^ 2 := by
          rw [← Finset.sum_div]
          congr 1
          exact Finset.sum_product' (Finset.Iic ℓ) (Finset.Iic ℓ)
            (fun a b ↦ (|α| ^ a / (a.factorial : ℝ)) * (|α| ^ b / (b.factorial : ℝ)))
      _ = ((∑ a ∈ Finset.range (ℓ + 1), |α| ^ a / (a.factorial : ℝ)) ^ 2) / (p : ℝ) ^ 2 := by
          rw [← Finset.sum_mul_sum, ← sq, show Finset.Iic ℓ = Finset.range (ℓ + 1) by
            ext a; simp]
      _ ≤ (Real.exp |α| ^ 2) / (p : ℝ) ^ 2 := by
          gcongr
          exact Real.sum_le_exp_of_nonneg (abs_nonneg α) (ℓ + 1)
      _ = Real.exp (2 * |α|) / (p : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; push_cast; ring
  rw [hdiff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans htail_le)

/-- Upper bound `eulerFactor p α ℓ ≤ exp ((2 * α + α ^ 2) / p + exp (2 * |α|) / p ^ 2)` for
every prime `p` and `2 ≤ ℓ`. -/
theorem eulerFactor_le_exp {p : ℕ} (hp : p.Prime) (α : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    eulerFactor p α ℓ ≤
      Real.exp ((2 * α + α ^ 2) / (p : ℝ) + Real.exp (2 * |α|) / (p : ℝ) ^ 2) := by
  have h1 := (abs_le.mp (abs_eulerFactor_sub_main_le hp α hℓ)).2
  have h2 : eulerFactor p α ℓ ≤
      1 + ((2 * α + α ^ 2) / (p : ℝ) + Real.exp (2 * |α|) / (p : ℝ) ^ 2) := by linarith
  exact h2.trans (by linarith [Real.add_one_le_exp ((2 * α + α ^ 2) / (p : ℝ) +
    Real.exp (2 * |α|) / (p : ℝ) ^ 2)])

private lemma exp_neg_two_mul_le_one_sub_local {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + 2 * t
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (2 - 1 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd2 := (hd1.log ht1).fun_add ((hasDerivAt_id t).const_mul 2)
    refine hd2.congr_deriv ?_
    field_simp [ht1]; ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht1 : t ≤ 1 / 2 := (interior_subset ht).2
        have hdiv : 1 / (1 - t) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := hg0 ▸ hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨hx0, hx1⟩) hx0
  have hlog : -2 * x ≤ Real.log (1 - x) := by dsimp [g] at hgx; linarith
  calc Real.exp (-2 * x) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr hlog
    _ = 1 - x := Real.exp_log (by linarith)

/-- Lower bound `exp (-4 / p) ≤ eulerFactor p α ℓ` for large primes
`p ≥ ⌈10 * exp (2 * |α|)⌉ + 3` whenever `-1 ≤ 2 * α + α ^ 2` and `2 ≤ ℓ`. -/
theorem eulerFactor_ge_large {p : ℕ} (hp : p.Prime) {α : ℝ} (hquad : -1 ≤ 2 * α + α ^ 2)
    (hp_lg : Nat.ceil (10 * Real.exp (2 * |α|)) + 3 ≤ p) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Real.exp (-4 / (p : ℝ)) ≤ eulerFactor p α ℓ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
  have hp_ge_exp : 10 * Real.exp (2 * |α|) ≤ (p : ℝ) := by
    have h1 := Nat.le_ceil (10 * Real.exp (2 * |α|))
    have h2 : (Nat.ceil (10 * Real.exp (2 * |α|)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (10 * Real.exp (2 * |α|)) ≤ p)
    linarith
  have hquad_div : -(1 : ℝ) / (p : ℝ) ≤ (2 * α + α ^ 2) / (p : ℝ) :=
    div_le_div_of_nonneg_right hquad hp_pos.le
  have htail_div : Real.exp (2 * |α|) / (p : ℝ) ^ 2 ≤ 1 / (10 * (p : ℝ)) := by
    rw [div_le_div_iff₀ (pow_pos hp_pos 2) (by positivity)]
    nlinarith
  have h1 := (abs_le.mp (abs_eulerFactor_sub_main_le hp α hℓ)).1
  have hlow : 1 - 11 / (10 * (p : ℝ)) ≤ eulerFactor p α ℓ := by
    have hsum : -(1 : ℝ) / (p : ℝ) - 1 / (10 * (p : ℝ)) = -(11 / (10 * (p : ℝ))) := by
      field_simp [hp_pos.ne']; ring
    linarith
  have hx0 : 0 ≤ 11 / (10 * (p : ℝ)) := by positivity
  have hx1 : 11 / (10 * (p : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hexp1 : Real.exp (-4 / (p : ℝ)) ≤ Real.exp (-2 * (11 / (10 * (p : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -2 * (11 / (10 * (p : ℝ))) = -(22 / 10 : ℝ) / (p : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le
  exact hexp1.trans ((exp_neg_two_mul_le_one_sub_local hx0 hx1).trans hlow)

/-- Global lower bound on `∏ p ∈ P, eulerFactor p α ℓ` for any finite set `P` of odd primes:
`c₀(α) * exp (-4 * ∑ p ∈ P, 1 / p) ≤ ∏ p ∈ P, eulerFactor p α ℓ`. -/
theorem prod_eulerFactor_lower_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    {α : ℝ} (hα : α ≤ 0) (hquad : -1 ≤ 2 * α + α ^ 2)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ10 : 10 * |α| / 3 ≤ (ℓ : ℝ)) (hℓ1 : |α| / 3 + 1 ≤ (ℓ : ℝ)) :
    let p₀ := Nat.ceil (10 * Real.exp (2 * |α|)) + 3
    let c₀ := min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * α / 3))
    c₀ ^ p₀ * Real.exp (-4 * ∑ p ∈ P, (1 / (p : ℝ))) ≤ ∏ p ∈ P, eulerFactor p α ℓ := by
  classical
  set p₀ : ℕ := Nat.ceil (10 * Real.exp (2 * |α|)) + 3
  set c₀ : ℝ := min (1 : ℝ) ((1 / 4 : ℝ) * Real.exp (2 * α / 3))
  have hc₀_pos : 0 < c₀ := lt_min one_pos (by positivity)
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  let P_sm := P.filter (fun p ↦ p < p₀)
  let P_lg := P.filter (fun p ↦ ¬ p < p₀)
  have hpart : ∏ p ∈ P, eulerFactor p α ℓ =
      (∏ p ∈ P_sm, eulerFactor p α ℓ) * (∏ p ∈ P_lg, eulerFactor p α ℓ) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p ↦ p < p₀) (fun p ↦ eulerFactor p α ℓ)).symm
  have hsm_card : P_sm.card ≤ p₀ := by
    have hsub : P_sm ⊆ Finset.range p₀ := fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range p₀)
  have hsm_lb : c₀ ^ p₀ ≤ ∏ p ∈ P_sm, eulerFactor p α ℓ := by
    calc c₀ ^ p₀ ≤ c₀ ^ P_sm.card := pow_le_pow_of_le_one hc₀_pos.le hc₀_le1 hsm_card
      _ = ∏ _p ∈ P_sm, c₀ := (Finset.prod_const c₀).symm
      _ ≤ ∏ p ∈ P_sm, eulerFactor p α ℓ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ hc₀_pos.le) fun p hp ↦ ?_
          have hpP := (Finset.mem_filter.mp hp).1
          exact (min_le_right _ _).trans (eulerFactor_ge_small (hP p hpP).1 (hP p hpP).2
            hα hℓ10 hℓ1)
  have hlg_lb : Real.exp (-4 * ∑ p ∈ P, (1 / (p : ℝ))) ≤ ∏ p ∈ P_lg, eulerFactor p α ℓ := by
    have hsum_le : ∑ p ∈ P_lg, (1 / (p : ℝ)) ≤ ∑ p ∈ P, (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    calc Real.exp (-4 * ∑ p ∈ P, (1 / (p : ℝ)))
        ≤ Real.exp (-4 * ∑ p ∈ P_lg, (1 / (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = ∏ p ∈ P_lg, Real.exp (-4 / (p : ℝ)) := by
          rw [Finset.mul_sum, ← Real.exp_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∏ p ∈ P_lg, eulerFactor p α ℓ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
          have hp_mem := Finset.mem_filter.mp hp
          exact eulerFactor_ge_large (hP p hp_mem.1).1 hquad (by omega) hℓ2
  rw [hpart]
  exact mul_le_mul hsm_lb hlg_lb (Real.exp_pos _).le
    (Finset.prod_nonneg fun p hp ↦ eulerFactor_nonneg (hP p (Finset.mem_filter.mp hp).1).1 α ℓ)

/-! ### Single-Block Truncated Bounds on `blockSupport` and `powerSupport` -/

/-- The signed block GCD bilinear sum
`∑ m₁, m₂ ∈ blockSupport P ℓ, gcdKernel α m₁ m₂`. -/
noncomputable def blockGcdSum (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ, gcdKernel α m₁ m₂

/-- Definitional formula for `blockGcdSum`. -/
theorem blockGcdSum_def (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) :
    blockGcdSum P α ℓ = ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ, gcdKernel α m₁ m₂ :=
  rfl

/-- The signed block GCD bilinear sum weighted by `log m₁`. -/
noncomputable def blockGcdLogNumSum (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ, gcdKernel α m₁ m₂ * Real.log (m₁ : ℝ)

/-- Definitional formula for `blockGcdLogNumSum`. -/
theorem blockGcdLogNumSum_def (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) :
    blockGcdLogNumSum P α ℓ =
      ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ, gcdKernel α m₁ m₂ * Real.log (m₁ : ℝ) :=
  rfl

/-- The signed block GCD bilinear sum weighted by `log (gcd m₁ m₂)`. -/
noncomputable def blockGcdLogGcdSum (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ,
    gcdKernel α m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ)

/-- Definitional formula for `blockGcdLogGcdSum`. -/
theorem blockGcdLogGcdSum_def (P : Finset ℕ) (α : ℝ) (ℓ : ℕ) :
    blockGcdLogGcdSum P α ℓ =
      ∑ m₁ ∈ blockSupport P ℓ, ∑ m₂ ∈ blockSupport P ℓ,
        gcdKernel α m₁ m₂ * Real.log (m₁.gcd m₂ : ℝ) := rfl

/-- Positivity / nonnegativity of `blockGcdSum P α ℓ`. -/
theorem blockGcdSum_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (α : ℝ) (ℓ : ℕ) :
    0 ≤ blockGcdSum P α ℓ :=
  sum_subset_gcdKernel_nonneg hP (fun _ ↦ ℓ) α (blockSupport_subset_divisors_prod_pow hP ℓ)

/-- Explicit Rankin upper bound on the full-divisor sum with parameter `10 * |α|`. -/
theorem prod_eulerFactor_rankin_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ ≤
      Real.exp ((20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * ∑ p ∈ P, (1 / (p : ℝ))) := by
  have hfac : ∀ p ∈ P, eulerFactor p (10 * |α|) ℓ ≤
      Real.exp ((20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * (1 / (p : ℝ))) := fun p hp ↦ by
    have h1 := eulerFactor_le_exp (hP p hp) (10 * |α|) hℓ
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).one_le
    have hsq : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
    have hid : 2 * (10 * |α|) + (10 * |α|) ^ 2 = 20 * |α| + 100 * α ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have habs10 : |(10 * |α|)| = 10 * |α| := abs_of_nonneg (by positivity)
    have h20 : 2 * |(10 * |α|)| = 20 * |α| := by rw [habs10]; ring
    rw [hid, h20] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hmul : Real.exp (20 * |α|) / (p : ℝ) ^ 2 ≤ Real.exp (20 * |α|) / (p : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
      exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    linarith [show (20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * (1 / (p : ℝ)) =
      (20 * |α| + 100 * α ^ 2) / (p : ℝ) + Real.exp (20 * |α|) / (p : ℝ) by ring]
  calc ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ
      ≤ ∏ p ∈ P, Real.exp ((20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * (1 / (p : ℝ))) :=
        Finset.prod_le_prod₀ (fun p hp ↦ eulerFactor_nonneg (hP p hp) _ ℓ) hfac
    _ = Real.exp (∑ p ∈ P, (20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * (1 / (p : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((20 * |α| + 100 * α ^ 2 + Real.exp (20 * |α|)) * ∑ p ∈ P, (1 / (p : ℝ))) := by
        rw [← Finset.mul_sum]

private lemma prod_pow_mem_factoredNumbers_local {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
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

/-- Upper bound for `blockGcdSum P α ℓ` in terms of `∏ p ∈ P, eulerFactor p α ℓ`. -/
theorem blockGcdSum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (α : ℝ) (ℓ : ℕ)
    (hfull_lb : Real.exp (-(ℓ : ℝ) / 5) ≤ ∏ p ∈ P, eulerFactor p α ℓ)
    (hrank_ub : ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ ≤ Real.exp ((ℓ : ℝ))) :
    blockGcdSum P α ℓ ≤
      (1 + 3 * Real.exp (-(ℓ : ℝ) / 2)) * ∏ p ∈ P, eulerFactor p α ℓ := by
  set D := (∏ p ∈ P, p ^ ℓ).divisors
  set B := blockSupport P ℓ
  have hB_sub : B ⊆ D := blockSupport_subset_divisors_prod_pow hP ℓ
  have hδ : 0 < Real.exp (-(ℓ : ℝ) / 2) := Real.exp_pos _
  have hsplit := sum_subset_gcdKernel_le_split hP (fun _ ↦ ℓ) α hB_sub hδ
  have htail_le : ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂ ≤
      (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ := by
    have hterm : ∀ m₁ ∈ D \ B, ∀ m₂ ∈ D \ B,
        gcdKernel |α| m₁ m₂ ≤ (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * gcdKernel (10 * |α|) m₁ m₂ := by
      intro m₁ hm1 m₂ hm2
      have hm1D := (Finset.mem_sdiff.mp hm1).1
      have hm2D := (Finset.mem_sdiff.mp hm2).1
      have hm1_fact : m₁ ∈ Nat.factoredNumbers P :=
        Nat.mem_factoredNumbers_of_dvd (prod_pow_mem_factoredNumbers_local hP ℓ)
          (Nat.dvd_of_mem_divisors hm1D)
      have hm2_fact : m₂ ∈ Nat.factoredNumbers P :=
        Nat.mem_factoredNumbers_of_dvd (prod_pow_mem_factoredNumbers_local hP ℓ)
          (Nat.dvd_of_mem_divisors hm2D)
      have hΩ1 : ℓ < Ω m₁ := by
        by_contra! hle
        exact (Finset.mem_sdiff.mp hm1).2 (mem_blockSupport.mpr ⟨hm1_fact, hle⟩)
      have hΩ2 : ℓ < Ω m₂ := by
        by_contra! hle
        exact (Finset.mem_sdiff.mp hm2).2 (mem_blockSupport.mpr ⟨hm2_fact, hle⟩)
      have hm1_ne : m₁ ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm1_fact
      have hm2_ne : m₂ ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hm2_fact
      rw [gcdKernel_def, gcdKernel_def, ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩),
        ite_eq_right (not_or.mpr ⟨hm1_ne, hm2_ne⟩)]
      have hexp : ((10 : ℝ) * |α|) ^ (Ω m₁ + Ω m₂) =
          (10 : ℝ) ^ (Ω m₁ + Ω m₂) * |α| ^ (Ω m₁ + Ω m₂) := mul_pow _ _ _
      have hpow_neg : (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * (10 : ℝ) ^ (Ω m₁ + Ω m₂) =
          (10 : ℝ) ^ ((Ω m₁ : ℝ) + (Ω m₂ : ℝ) - 2 * (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast (10 : ℝ) (Ω m₁ + Ω m₂), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have hge1 : 1 ≤ (10 : ℝ) ^ ((Ω m₁ : ℝ) + (Ω m₂ : ℝ) - 2 * (ℓ : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by
          have : 2 * ℓ ≤ Ω m₁ + Ω m₂ := by omega
          have hcast : (2 * (ℓ : ℝ)) ≤ ((Ω m₁ + Ω m₂ : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith)
      rw [hexp]
      have hmul : (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) *
          (((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
            ((10 : ℝ) ^ (Ω m₁ + Ω m₂) * |α| ^ (Ω m₁ + Ω m₂) /
              ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ)))) =
          ((10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * (10 : ℝ) ^ (Ω m₁ + Ω m₂)) *
            (((m₁.gcd m₂ : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ))) *
              (|α| ^ (Ω m₁ + Ω m₂) / ((wWeight m₁ : ℝ) * (wWeight m₂ : ℝ)))) := by ring
      rw [hmul, hpow_neg]
      exact le_mul_of_one_le_left (by positivity) hge1
    have hnn_g : ∀ m₁ m₂ : ℕ, 0 ≤ gcdKernel (10 * |α|) m₁ m₂ := fun m₁ m₂ ↦ by
      rw [gcdKernel_def]; split_ifs <;> positivity
    calc ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂
        ≤ ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B,
            (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * gcdKernel (10 * |α|) m₁ m₂ :=
          Finset.sum_le_sum fun m₁ hm1 ↦ Finset.sum_le_sum fun m₂ hm2 ↦ hterm m₁ hm1 m₂ hm2
      _ = (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) *
            ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel (10 * |α|) m₁ m₂ := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel (10 * |α|) m₁ m₂
              ≤ ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ :=
                Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                  Finset.sdiff_subset fun m₂ _ _ ↦ hnn_g m₁ m₂
            _ ≤ ∑ m₁ ∈ D, ∑ m₂ ∈ D, gcdKernel (10 * |α|) m₁ m₂ :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun m₁ _ _ ↦
                  Finset.sum_nonneg fun m₂ _ ↦ hnn_g m₁ m₂
      _ = (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ := by
          rw [sum_divisors_gcdKernel_eq_prod hP]
  have h10_exp : (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) ≤ Real.exp (-(4 * (ℓ : ℝ))) := by
    have h1 : (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) = ((10 : ℝ)⁻¹) ^ (2 * ℓ) := by
      rw [Real.rpow_neg (by norm_num), show (2 * (ℓ : ℝ)) = ((2 * ℓ : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow]
    have h2 : Real.exp (-(4 * (ℓ : ℝ))) = (Real.exp (-2 : ℝ)) ^ (2 * ℓ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp2_le : Real.exp 2 ≤ 10 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have h10_inv : (10 : ℝ)⁻¹ ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos 2) hexp2_le
    rw [h1, h2]
    exact pow_le_pow_left₀ (by norm_num) h10_inv (2 * ℓ)
  have htail_exp : ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂ ≤
      Real.exp (-(3 * (ℓ : ℝ))) := by
    calc ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂
        ≤ (10 : ℝ) ^ (-(2 * (ℓ : ℝ))) * ∏ p ∈ P, eulerFactor p (10 * |α|) ℓ := htail_le
      _ ≤ Real.exp (-(4 * (ℓ : ℝ))) * Real.exp (ℓ : ℝ) :=
          mul_le_mul h10_exp hrank_ub (Finset.prod_nonneg fun p hp ↦
            eulerFactor_nonneg (hP p hp) _ ℓ) (Real.exp_pos _).le
      _ = Real.exp (-(3 * (ℓ : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  have hinv_eq : (Real.exp (-(ℓ : ℝ) / 2))⁻¹ = Real.exp ((ℓ : ℝ) / 2) := by
    rw [← Real.exp_neg]; congr 1; ring
  have h1_le_ell : (1 : ℝ) ≤ Real.exp ((ℓ : ℝ) / 2) :=
    Real.one_le_exp (by positivity)
  have hsecond : (1 + (Real.exp (-(ℓ : ℝ) / 2))⁻¹) *
        ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂ ≤
      2 * Real.exp (-(ℓ : ℝ) / 2) * ∏ p ∈ P, eulerFactor p α ℓ := by
    have he1 : (1 + (Real.exp (-(ℓ : ℝ) / 2))⁻¹) * Real.exp (-(3 * (ℓ : ℝ))) ≤
        2 * Real.exp (-(5 * (ℓ : ℝ) / 2)) := by
      rw [hinv_eq]
      calc (1 + Real.exp ((ℓ : ℝ) / 2)) * Real.exp (-(3 * (ℓ : ℝ)))
          ≤ (2 * Real.exp ((ℓ : ℝ) / 2)) * Real.exp (-(3 * (ℓ : ℝ))) := by gcongr; linarith
        _ = 2 * Real.exp (-(5 * (ℓ : ℝ) / 2)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have he2 : Real.exp (-(5 * (ℓ : ℝ) / 2)) ≤
        Real.exp (-(ℓ : ℝ) / 2) * Real.exp (-(ℓ : ℝ) / 5) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
    calc (1 + (Real.exp (-(ℓ : ℝ) / 2))⁻¹) *
          ∑ m₁ ∈ D \ B, ∑ m₂ ∈ D \ B, gcdKernel |α| m₁ m₂
        ≤ (1 + (Real.exp (-(ℓ : ℝ) / 2))⁻¹) * Real.exp (-(3 * (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left htail_exp (by positivity)
      _ ≤ 2 * Real.exp (-(5 * (ℓ : ℝ) / 2)) := he1
      _ ≤ 2 * (Real.exp (-(ℓ : ℝ) / 2) * Real.exp (-(ℓ : ℝ) / 5)) := by gcongr
      _ ≤ 2 * (Real.exp (-(ℓ : ℝ) / 2) * ∏ p ∈ P, eulerFactor p α ℓ) := by gcongr
      _ = 2 * Real.exp (-(ℓ : ℝ) / 2) * ∏ p ∈ P, eulerFactor p α ℓ := by ring
  rw [sum_divisors_gcdKernel_eq_prod hP] at hsplit
  rw [blockGcdSum_def]
  linarith

end Papers.arxiv_2412_02080
