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

public import Papers.arxiv_2409_16795.QuadraticGauss
public import Papers.arxiv_2409_16795.TruncatedPoisson

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Small-Curvature Quadratic Weyl Asymptotic

This module formalizes the orthogonality expansion, truncated Poisson summation step, and
small-curvature asymptotic (`|\alpha_2 - a_2/q| \le (5 q X)^{-1}`) for the general quadratic
Weyl sum $f(\alpha_1, \alpha_2; X)$ from Section 2 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».quadWeylSum_eq_sum_range_gauss`: orthogonality decomposition of
  $f(\alpha_1, \alpha_2; X)$ into quadratic Gauss sums modulo $q$.
- `Papers.«arxiv-2409.16795».norm_quadWeylSum_sub_poisson_le`: truncated Poisson summation bound
  expressing $f(\alpha_1, \alpha_2; X)$ in terms of oscillatory integrals $I(\beta_1 - n/q,
  \beta_2; X)$ (`\eqref{26}`).
- `Papers.«arxiv-2409.16795».norm_quadWeylSum_sub_approx_le_of_small`: small-curvature bound
  for $X \ge 1$ and $|\alpha_2 - a_2/q| \le (5 q X)^{-1}$ with explicit constant $400$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{26}`, `\eqref{27}`,
  lines 393–426): `quadWeylSum_eq_sum_range_gauss`, `norm_quadWeylSum_sub_poisson_le`,
  `norm_quadWeylSum_sub_approx_le_of_small`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Orthogonality and truncated Poisson summation (`\eqref{26}`) -/

/-- Orthogonality decomposition of `quadWeylSum` into shifted complete quadratic Gauss sums
modulo $q \ge 1$. -/
theorem quadWeylSum_eq_sum_range_gauss {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ)
    (α₁ α₂ X : ℝ) :
    quadWeylSum α₁ α₂ X =
      (q : ℂ)⁻¹ * ∑ b ∈ Finset.range q,
        quadGaussSum q (a₁ + (b : ℤ)) a₂ *
          quadWeylSum (α₁ - (a₁ : ℝ) / q - (b : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X := by
  have hq_neR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [quadWeylSum_def, quadGaussSum_eq_sum_range hq]
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner :
      ∑ b ∈ Finset.range q, (q : ℂ)⁻¹ *
        ((∑ y ∈ Finset.range q,
          stdExp ((((a₁ + (b : ℤ)) * (y : ℤ) + a₂ * (y : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ))) *
        stdExp ((α₁ - (a₁ : ℝ) / q - (b : ℝ) / q) * (x : ℝ) +
          (α₂ - (a₂ : ℝ) / q) * (x : ℝ) ^ 2)) =
      ∑ y ∈ Finset.range q,
        (q : ℂ)⁻¹ *
          stdExp (((a₁ * (y : ℤ) + a₂ * (y : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) +
            (α₁ - (a₁ : ℝ) / q) * (x : ℝ) + (α₂ - (a₂ : ℝ) / q) * (x : ℝ) ^ 2) *
          (∑ b ∈ Finset.range q, (stdExp ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ) / (q : ℝ))) ^ b) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc]
    congr 1
    symm
    rw [← stdExp_nat_mul, ← stdExp_add, ← stdExp_add]
    congr 1; push_cast; field_simp [hq_neR]; ring
  rw [hinner]
  have hmod_mem : x % q ∈ Finset.range q := Finset.mem_range.mpr (Nat.mod_lt x (by omega))
  rw [Finset.sum_eq_single (x % q)
    (fun y hy hne ↦ by
      rw [geom_sum_stdExp_div hq ((y : ℤ) - (x : ℤ)),
        ite_eq_right_iff.mpr (fun hdvd ↦ by
          exfalso
          rw [Finset.mem_range] at hy
          rcases hdvd with ⟨k, hk⟩
          have hmod1 := Int.mul_ediv_add_emod (x : ℤ) (q : ℤ)
          have hxmod : ((x % q : ℕ) : ℤ) = (x : ℤ) % (q : ℤ) := Int.natCast_emod x q
          have h1 : (y : ℤ) - ((x % q : ℕ) : ℤ) = (q : ℤ) * (k + (x : ℤ) / (q : ℤ)) := by
            linarith
          have hk0 : k + (x : ℤ) / (q : ℤ) = 0 := by
            have := Nat.mod_lt x (by omega : 0 < q); nlinarith
          rw [hk0, mul_zero] at h1
          omega), mul_zero])
    (fun h ↦ absurd hmod_mem h)]
  have hdiv_modZ : (q : ℤ) * ((x / q : ℕ) : ℤ) + ((x % q : ℕ) : ℤ) = (x : ℤ) := by
    exact_mod_cast Nat.div_add_mod x q
  rw [geom_sum_stdExp_div hq (((x % q : ℕ) : ℤ) - (x : ℤ)),
    ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot
      ⟨-((x / q : ℕ) : ℤ), by linarith⟩)),
    mul_right_comm _ (stdExp _) (q : ℂ), inv_mul_cancel₀ hq_neC, one_mul]
  rw [show stdExp (((a₁ * ((x % q : ℕ) : ℤ) + a₂ * ((x % q : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) +
      (α₁ - (a₁ : ℝ) / q) * (x : ℝ) + (α₂ - (a₂ : ℝ) / q) * (x : ℝ) ^ 2) =
      stdExp (((a₁ * ((x % q : ℕ) : ℤ) + a₂ * ((x % q : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) *
      stdExp ((α₁ - (a₁ : ℝ) / q) * (x : ℝ) + (α₂ - (a₂ : ℝ) / q) * (x : ℝ) ^ 2) by
    rw [add_assoc, stdExp_add],
    stdExp_quad_dvd hq a₁ a₂ ((x % q : ℕ) : ℤ) (x : ℤ)
      ⟨-((x / q : ℕ) : ℤ), by linarith⟩,
    ← stdExp_add]
  congr 1; push_cast; field_simp [hq_neR]; ring

/-- Truncated Poisson summation bound for `quadWeylSum`:
for $X \ge 0$, $q \ge 1$, $|\alpha_1 - a_1/q| \le (2q)^{-1}$, and
$M \ge 2 + 2 |\alpha_2 - a_2/q| X$, approximates $f(\alpha_1, \alpha_2; X)$ by the truncated
series over $n \in [-( \lfloor M \rfloor + 1 ) q, ( \lfloor M \rfloor + 1 ) q + q - 1]$. -/
theorem norm_quadWeylSum_sub_poisson_le {X α₁ α₂ M : ℝ} (hX : 0 ≤ X)
    {a₁ a₂ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hβ₁ : |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ)))
    (hM : 2 + 2 * |α₂ - (a₂ : ℝ) / q| * X ≤ M) :
    ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc (-(((⌊M⌋₊ + 1 : ℕ) : ℤ) * (q : ℤ)))
              (((⌊M⌋₊ + 1 : ℕ) : ℤ) * (q : ℤ) + ((q : ℤ) - 1)),
            quadGaussSum q (a₁ + n) a₂ *
              quadOscIntegral (α₁ - (a₁ : ℝ) / q - (n : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
      (10 + 4 * Real.log (M + 2)) *
        (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) := by
  let β₁ : ℝ := α₁ - (a₁ : ℝ) / q; let β₂ : ℝ := α₂ - (a₂ : ℝ) / q
  let K : ℕ := ⌊M⌋₊ + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hM0 : 0 ≤ M := by linarith [show 0 ≤ 2 * |β₂| * X by positivity]
  have hpoiss_b : ∀ b ∈ Finset.range q,
      ‖quadWeylSum (β₁ - (b : ℝ) / q) β₂ X -
          ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            quadOscIntegral (β₁ - ((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) / q) β₂ X‖ ≤
        10 + 4 * Real.log (M + 2) := fun b hb ↦ by
    rw [Finset.mem_range] at hb
    have hsum_eq : quadWeylSum (β₁ - (b : ℝ) / q) β₂ X =
        ∑ x ∈ Finset.Ioc ⌊(0 : ℝ)⌋₊ ⌊X⌋₊,
          stdExp ((β₁ - (b : ℝ) / q) * (x : ℝ) + β₂ * (x : ℝ) ^ 2) := by
      rw [quadWeylSum_def, Nat.floor_zero]
      congr 1
    rw [hsum_eq]
    have hcongr_int : (∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          quadOscIntegral (β₁ - ((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) / q) β₂ X) =
        ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∫ t in (0 : ℝ)..X,
            stdExp (((β₁ - (b : ℝ) / q) * t + β₂ * t ^ 2) - (m : ℝ) * t) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [quadOscIntegral_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1; push_cast; field_simp [hq_pos.ne']; ring
    rw [hcongr_int]
    refine norm_sum_Ioc_stdExp_sub_sum_integral_le_log le_rfl hX
      (g' := fun t ↦ (β₁ - (b : ℝ) / q) + 2 * β₂ * t)
      (g'' := fun _ ↦ 2 * β₂)
      (fun t _ ↦ by
        convert ((hasDerivAt_id t).const_mul (β₁ - (b : ℝ) / q)).add
          (((hasDerivAt_id t).pow 2).const_mul β₂) using 1
        simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      (fun t _ ↦ by
        have hd := ((hasDerivAt_id t).const_mul (2 * β₂)).const_add (β₁ - (b : ℝ) / q)
        simpa [id_eq, mul_one] using hd)
      (by rcases le_or_gt 0 β₂ with hnn | hneg
          · exact Or.inl fun x _ y _ hxy ↦ by nlinarith
          · exact Or.inr fun x _ y _ hxy ↦ by nlinarith)
      hM0
      (fun t ht ↦ by
        have hb_le : |(b : ℝ) / q| ≤ 1 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
          exact_mod_cast (by omega : b ≤ q)
        have hβ₁_le : |β₁| ≤ 1 := hβ₁.trans (by
          rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
        have ht_le : |t| ≤ X := by rw [abs_of_nonneg ht.1]; exact ht.2
        calc |(β₁ - (b : ℝ) / q) + 2 * β₂ * t|
            ≤ |β₁ - (b : ℝ) / q| + |2 * β₂ * t| := abs_add_le _ _
          _ ≤ (|β₁| + |(b : ℝ) / q|) + 2 * |β₂| * |t| := by
              rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
              linarith [abs_sub β₁ ((b : ℝ) / q)]
          _ ≤ (1 + 1) + 2 * |β₂| * X := by nlinarith [abs_nonneg β₂]
          _ ≤ M := by linarith)
  have hsum_nbij : (∑ n ∈ Finset.Icc (-((K : ℤ) * (q : ℤ))) ((K : ℤ) * (q : ℤ) + ((q : ℤ) - 1)),
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X) =
      ∑ b ∈ Finset.range q, quadGaussSum q (a₁ + (b : ℤ)) a₂ *
        ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          quadOscIntegral (β₁ - ((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) / q) β₂ X := by
    have hprod : (∑ p ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.range q),
          quadGaussSum q (a₁ + (p.1 * (q : ℤ) + (p.2 : ℤ))) a₂ *
            quadOscIntegral (β₁ - ((p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) / q) β₂ X) =
        ∑ n ∈ Finset.Icc (-((K : ℤ) * (q : ℤ))) ((K : ℤ) * (q : ℤ) + ((q : ℤ) - 1)),
          quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X := by
      refine Finset.sum_nbij (fun p : ℤ × ℕ ↦ p.1 * (q : ℤ) + (p.2 : ℤ))
        (fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
          have hq_nn : (0 : ℤ) ≤ (q : ℤ) := by omega
          have hp2_nn : (0 : ℤ) ≤ (p.2 : ℤ) := Int.natCast_nonneg _
          have hp2_lt : (p.2 : ℤ) ≤ (q : ℤ) - 1 := by omega
          have hlo := mul_le_mul_of_nonneg_right hp.1.1 hq_nn
          have hhi := mul_le_mul_of_nonneg_right hp.1.2 hq_nn
          rw [Finset.mem_Icc]; constructor <;> linarith)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
          dsimp only at heq
          have hq_nn : (0 : ℤ) ≤ (q : ℤ) := by omega
          have hp1_nn : (0 : ℤ) ≤ (p₁.2 : ℤ) := Int.natCast_nonneg _
          have hp2_nn : (0 : ℤ) ≤ (p₂.2 : ℤ) := Int.natCast_nonneg _
          have hp1_lt : (p₁.2 : ℤ) < (q : ℤ) := by omega
          have hp2_lt : (p₂.2 : ℤ) < (q : ℤ) := by omega
          have hm : p₁.1 = p₂.1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (p₁.1 + 1) * (q : ℤ) ≤ p₂.1 * (q : ℤ) :=
                mul_le_mul_of_nonneg_right (by omega) hq_nn
              linarith
            · have : (p₂.1 + 1) * (q : ℤ) ≤ p₁.1 * (q : ℤ) :=
                mul_le_mul_of_nonneg_right (by omega) hq_nn
              linarith
          have hb : p₁.2 = p₂.2 := by
            have hmul : p₁.1 * (q : ℤ) = p₂.1 * (q : ℤ) := by rw [hm]
            have hcast : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by linarith
            exact Int.ofNat.inj hcast
          exact Prod.ext hm hb)
        (fun n hn ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hn
          have hq0 : (0 : ℤ) < (q : ℤ) := by omega
          let m : ℤ := n / (q : ℤ)
          let b : ℕ := (n % (q : ℤ)).toNat
          have hb_eq : (b : ℤ) = n % (q : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n hq0.ne')
          have hb_lt : b < q := (Int.toNat_lt (Int.emod_nonneg n hq0.ne')).mpr
            (Int.emod_lt_of_pos n hq0)
          have hdiv_add : m * (q : ℤ) + (b : ℤ) = n := by
            dsimp only [m]; rw [hb_eq]; linarith [Int.mul_ediv_add_emod n (q : ℤ)]
          have hm_lo : -(K : ℤ) ≤ m := by nlinarith
          have hm_hi : m ≤ (K : ℤ) := by nlinarith
          exact ⟨(m, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, Finset.mem_range.mpr hb_lt⟩), hdiv_add⟩)
        (fun _ _ ↦ rfl)
    rw [← hprod, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show a₁ + (m * (q : ℤ) + (b : ℤ)) = (a₁ + (b : ℤ)) + m * (q : ℤ) by ring,
      quadGaussSum_add_mul_left]
  rw [quadWeylSum_eq_sum_range_gauss hq a₁ a₂ α₁ α₂ X]
  change ‖(q : ℂ)⁻¹ * ∑ b ∈ Finset.range q, quadGaussSum q (a₁ + (b : ℤ)) a₂ *
        quadWeylSum (β₁ - (b : ℝ) / q) β₂ X -
      (q : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (-((K : ℤ) * (q : ℤ))) ((K : ℤ) * (q : ℤ) + ((q : ℤ) - 1)),
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖ ≤ _
  rw [hsum_nbij, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  simp only [← mul_sub]
  have hlog_nn : 0 ≤ 10 + 4 * Real.log (M + 2) := by
    have : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    linarith
  have hgauss_ub : ∀ b : ℕ,
      ‖quadGaussSum q (a₁ + (b : ℤ)) a₂‖ ≤
        2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) := fun b ↦
    (norm_quadGaussSum_le q hq (a₁ + (b : ℤ)) a₂).trans (by
      gcongr; exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) (by omega))
        (Nat.gcd_dvd_right _ _))
  calc (q : ℝ)⁻¹ *
        ‖∑ b ∈ Finset.range q, quadGaussSum q (a₁ + (b : ℤ)) a₂ *
          (quadWeylSum (β₁ - (b : ℝ) / q) β₂ X -
            ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              quadOscIntegral (β₁ - ((m * (q : ℤ) + (b : ℤ) : ℤ) : ℝ) / q) β₂ X)‖
      ≤ (q : ℝ)⁻¹ *
          ∑ b ∈ Finset.range q,
            (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) *
              (10 + 4 * Real.log (M + 2)) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_))
          (by positivity)
        rw [norm_mul]
        exact mul_le_mul (hgauss_ub b) (hpoiss_b b hb) (norm_nonneg _) (by positivity)
    _ = (10 + 4 * Real.log (M + 2)) *
          (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hq_pos.ne', one_mul]; ring

/-! ### Small-curvature bound (`|β₂| ≤ (5 q X)⁻¹`) -/

private lemma sum_Icc_inv_le_three_mul_log_add_one {q : ℕ} (hq : 1 ≤ q) (K : ℕ) (hK : K ≤ 4 * q) :
    (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ))) ≤ 3 * (Real.log (q : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 : (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ))) ≤ (harmonic (4 * q) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hK)
      (fun _ _ _ ↦ by positivity)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have h4q : Real.log ((4 * q : ℕ) : ℝ) ≤ 2 + Real.log (q : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hq_pos.ne']
    linarith
  linarith [h1.trans (harmonic_le_one_add_log (4 * q)),
    Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]

/-- Small-curvature asymptotic for `quadWeylSum`:
for $X \ge 1$, $q \ge 1$, $|\alpha_1 - a_1/q| \le (2q)^{-1}$, and
$|\alpha_2 - a_2/q| \le (5 q X)^{-1}$,
$|f(\alpha_1, \alpha_2; X) - q^{-1} S(q, a_1, a_2) I(\alpha_1 - a_1/q, \alpha_2 - a_2/q; X)|
\le 400 q^{1/2} \gcd(a_2, q)^{1/2} (\log q + 1)$. -/
theorem norm_quadWeylSum_sub_approx_le_of_small {X α₁ α₂ : ℝ} (hX : 1 ≤ X)
    {a₁ a₂ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hβ₁ : |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ)))
    (hβ₂ : |α₂ - (a₂ : ℝ) / q| ≤ 1 / (5 * (q : ℝ) * X)) :
    ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
      400 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
        (Real.log (q : ℝ) + 1) := by
  let β₁ : ℝ := α₁ - (a₁ : ℝ) / q; let β₂ : ℝ := α₂ - (a₂ : ℝ) / q
  let g₂ : ℕ := Nat.gcd a₂.natAbs q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) (by omega)
  have hlog_ge : 1 ≤ Real.log (q : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
  have hβ₂X : |β₂| * X ≤ 1 / (5 * (q : ℝ)) :=
    (mul_le_mul_of_nonneg_right hβ₂ (by linarith)).trans_eq
      (by field_simp [hq_pos.ne', (zero_lt_one.trans_le hX).ne'])
  have hM_le : 2 + 2 * |β₂| * X ≤ 3 := by
    have : 1 / (5 * (q : ℝ)) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq])
    linarith
  have hpoiss := norm_quadWeylSum_sub_poisson_le (by linarith) hq hβ₁ hM_le
  have hfl3 : (⌊(3 : ℝ)⌋₊ + 1 : ℕ) = 4 := by norm_num
  rw [hfl3] at hpoiss
  have hlog5 : 10 + 4 * Real.log ((3 : ℝ) + 2) ≤ 30 := by
    have : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    norm_num; linarith
  let S : Finset ℤ := Finset.Icc (-(4 * (q : ℤ))) (4 * (q : ℤ) + ((q : ℤ) - 1))
  have h0_mem : (0 : ℤ) ∈ S := by simp only [S, Finset.mem_Icc]; omega
  have hsplit_0 : (q : ℂ)⁻¹ *
      ∑ n ∈ S, quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X =
      (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ * quadOscIntegral β₁ β₂ X +
      (q : ℂ)⁻¹ * ∑ n ∈ S.erase 0,
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X := by
    rw [← Finset.add_sum_erase S _ h0_mem, mul_add]
    simp only [add_zero, Int.cast_zero, zero_div, sub_zero, mul_assoc]
  have hibp_bound : ∀ n ∈ S.erase 0,
      ‖quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖ ≤ 21 * (q : ℝ) / (n.natAbs : ℝ) := fun n hn ↦ by
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hk_pos : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn0
    have hk_posR : (0 : ℝ) < (n.natAbs : ℝ) := Nat.cast_pos.mpr hk_pos
    have habs_n : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 := norm_quadOscIntegral_sub_ibp_le (by linarith) hq hn0 hβ₁ hβ₂
    have hlead : ‖(stdExp (-X * (n : ℝ) / q) * stdExp (β₁ * X + β₂ * X ^ 2) - 1) /
          (-2 * Real.pi * Complex.I * ((n : ℝ) / q))‖ ≤ (q : ℝ) / (n.natAbs : ℝ) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, habs_n]
      have hnum : ‖stdExp (-X * (n : ℝ) / q) * stdExp (β₁ * X + β₂ * X ^ 2) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_mul, norm_stdExp, norm_stdExp, norm_one]; norm_num)
      have hden : 2 * ((n.natAbs : ℝ) / (q : ℝ)) ≤
          2 * Real.pi * ((n.natAbs : ℝ) / (q : ℝ)) := by
        nlinarith [Real.two_le_pi, div_nonneg hk_posR.le hq_pos.le]
      calc ‖stdExp (-X * (n : ℝ) / q) * stdExp (β₁ * X + β₂ * X ^ 2) - 1‖ /
            (2 * Real.pi * ((n.natAbs : ℝ) / (q : ℝ)))
          ≤ 2 / (2 * ((n.natAbs : ℝ) / (q : ℝ))) :=
            div_le_div₀ zero_le_two hnum (by positivity) hden
        _ = (q : ℝ) / (n.natAbs : ℝ) := by field_simp [hk_posR.ne', hq_pos.ne']
    have hsq_le : 20 * (q : ℝ) / (n : ℝ) ^ 2 ≤ 20 * (q : ℝ) / (n.natAbs : ℝ) := by
      rw [show (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 by rw [← sq_abs, habs_n]]
      exact div_le_div_of_nonneg_left (by positivity) hk_posR
        (by nlinarith [show (1 : ℝ) ≤ (n.natAbs : ℝ) by exact_mod_cast hk_pos])
    dsimp only [β₁, β₂] at h1 hlead ⊢
    calc ‖quadOscIntegral (α₁ - (a₁ : ℝ) / q - (n : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖
        = ‖(quadOscIntegral (α₁ - (a₁ : ℝ) / q - (n : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X -
              (stdExp (-X * (n : ℝ) / q) *
                stdExp ((α₁ - (a₁ : ℝ) / q) * X + (α₂ - (a₂ : ℝ) / q) * X ^ 2) - 1) /
                (-2 * Real.pi * Complex.I * ((n : ℝ) / q))) +
            (stdExp (-X * (n : ℝ) / q) *
              stdExp ((α₁ - (a₁ : ℝ) / q) * X + (α₂ - (a₂ : ℝ) / q) * X ^ 2) - 1) /
              (-2 * Real.pi * Complex.I * ((n : ℝ) / q))‖ := by rw [sub_add_cancel]
      _ ≤ ‖quadOscIntegral (α₁ - (a₁ : ℝ) / q - (n : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X -
              (stdExp (-X * (n : ℝ) / q) *
                stdExp ((α₁ - (a₁ : ℝ) / q) * X + (α₂ - (a₂ : ℝ) / q) * X ^ 2) - 1) /
                (-2 * Real.pi * Complex.I * ((n : ℝ) / q))‖ +
            ‖(stdExp (-X * (n : ℝ) / q) *
              stdExp ((α₁ - (a₁ : ℝ) / q) * X + (α₂ - (a₂ : ℝ) / q) * X ^ 2) - 1) /
              (-2 * Real.pi * Complex.I * ((n : ℝ) / q))‖ := norm_add_le _ _
      _ ≤ 20 * (q : ℝ) / (n : ℝ) ^ 2 + (q : ℝ) / (n.natAbs : ℝ) := add_le_add h1 hlead
      _ ≤ 20 * (q : ℝ) / (n.natAbs : ℝ) + (q : ℝ) / (n.natAbs : ℝ) := by linarith
      _ = 21 * (q : ℝ) / (n.natAbs : ℝ) := by ring
  have hrem_sum : ‖(q : ℂ)⁻¹ * ∑ n ∈ S.erase 0,
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖ ≤
      336 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hsub_pair : S.erase 0 ⊆
        (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ -(k : ℤ)) := by
      intro n hn
      rcases Finset.mem_erase.mp hn with ⟨hn0, hnS⟩
      simp only [S, Finset.mem_Icc] at hnS
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rcases Int.natAbs_eq n with h | h
      · exact Or.inl ⟨n.natAbs, ⟨Int.natAbs_pos.mpr hn0, by omega⟩, h.symm⟩
      · exact Or.inr ⟨n.natAbs, ⟨Int.natAbs_pos.mpr hn0, by omega⟩, by omega⟩
    have hinv_sum : ∑ n ∈ S.erase 0, (1 / (n.natAbs : ℝ)) ≤ 8 * (Real.log (q : ℝ) + 1) := by
      have h1 : ∑ n ∈ S.erase 0, (1 / (n.natAbs : ℝ)) ≤
          ∑ k ∈ Finset.Icc 1 (5 * q), (2 / (k : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_pair
          (fun _ _ _ ↦ by positivity)).trans ?_
        have hu := Finset.sum_union_inter
          (s₁ := (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ (k : ℤ)))
          (s₂ := (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ -(k : ℤ)))
          (f := fun n : ℤ ↦ 1 / (n.natAbs : ℝ))
        have hinter_nn : 0 ≤ ∑ n ∈
            (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ (k : ℤ)) ∩
            (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ -(k : ℤ)), (1 / (n.natAbs : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hsum2 :
            (∑ n ∈ (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ (k : ℤ)), (1 / (n.natAbs : ℝ))) +
            (∑ n ∈ (Finset.Icc 1 (5 * q)).image (fun k : ℕ ↦ -(k : ℤ)), (1 / (n.natAbs : ℝ))) =
            ∑ k ∈ Finset.Icc 1 (5 * q), (2 / (k : ℝ)) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
            Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h)),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Int.natAbs_natCast, Int.natAbs_neg]; ring
        linarith
      have h2 : ∑ k ∈ Finset.Icc 1 (5 * q), (1 / (k : ℝ)) ≤ 4 * (Real.log (q : ℝ) + 1) := by
        have hsplit : Finset.Icc 1 (5 * q) = Finset.Icc 1 (4 * q) ∪ Finset.Ioc (4 * q) (5 * q) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have htail : ∑ k ∈ Finset.Ioc (4 * q) (5 * q), (1 / (k : ℝ)) ≤ 1 := by
          calc ∑ k ∈ Finset.Ioc (4 * q) (5 * q), (1 / (k : ℝ))
              ≤ ∑ _k ∈ Finset.Ioc (4 * q) (5 * q), (1 / ((4 * q : ℕ) : ℝ)) :=
                Finset.sum_le_sum fun k hk ↦ by
                  rw [Finset.mem_Ioc] at hk
                  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk.1.le)
            _ = (q : ℝ) / (4 * (q : ℝ)) := by
                simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_mul,
                  Nat.cast_ofNat]
                have : 5 * q - 4 * q = q := by omega
                rw [this, div_eq_mul_inv]; ring
            _ ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
          rw [Finset.mem_Icc] at hk₁; rw [Finset.mem_Ioc] at hk₂; omega)]
        have hhead := sum_Icc_inv_le_three_mul_log_add_one hq (4 * q) le_rfl
        linarith [hhead, hlog_ge]
      rw [show (∑ k ∈ Finset.Icc 1 (5 * q), (2 / (k : ℝ))) =
          2 * ∑ k ∈ Finset.Icc 1 (5 * q), (1 / (k : ℝ)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at h1
      linarith
    have hsum_inner : ‖∑ n ∈ S.erase 0,
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖ ≤
        336 * (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
          (Real.log (q : ℝ) + 1) := by
      calc ‖∑ n ∈ S.erase 0,
            quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖
          ≤ ∑ n ∈ S.erase 0,
              (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ)) *
                (21 * (q : ℝ) / (n.natAbs : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
            rw [norm_mul]
            refine mul_le_mul ((norm_quadGaussSum_le q hq (a₁ + n) a₂).trans (by
              gcongr; exact Nat.le_of_dvd hg₂_pos (Nat.gcd_dvd_right _ _)))
              (hibp_bound n hn) (norm_nonneg _) (by positivity)
        _ = 42 * (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              ∑ n ∈ S.erase 0, (1 / (n.natAbs : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
        _ ≤ 42 * (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              (8 * (Real.log (q : ℝ) + 1)) := mul_le_mul_of_nonneg_left hinv_sum (by positivity)
        _ = 336 * (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              (Real.log (q : ℝ) + 1) := by ring
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ n ∈ S.erase 0,
            quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖
        ≤ (q : ℝ)⁻¹ * (336 * (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              (Real.log (q : ℝ) + 1)) := mul_le_mul_of_nonneg_left hsum_inner (by positivity)
      _ = 336 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1) := by
            field_simp [hq_pos.ne']
  have hpoiss_30 : ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q (a₁ + n) a₂ *
          quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖ ≤
      60 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1) := by
    dsimp only [g₂]
    calc ‖quadWeylSum α₁ α₂ X -
          (q : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q (a₁ + n) a₂ *
            quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X‖
        ≤ (10 + 4 * Real.log ((3 : ℝ) + 2)) *
            (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) := hpoiss
      _ ≤ 30 * (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog5 (by positivity)
      _ = 60 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) * 1 := by ring
      _ ≤ 60 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
            (Real.log (q : ℝ) + 1) := by gcongr
  have hrew_sub : quadWeylSum α₁ α₂ X - (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ * quadOscIntegral β₁ β₂ X =
      (quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X) +
      (q : ℂ)⁻¹ * ∑ n ∈ S.erase 0,
        quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X := by
    rw [hsplit_0]; ring
  dsimp only [g₂] at hpoiss_30 hrem_sum
  rw [hrew_sub]
  linarith [norm_add_le
    (quadWeylSum α₁ α₂ X -
      (q : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X)
    ((q : ℂ)⁻¹ * ∑ n ∈ S.erase 0,
      quadGaussSum q (a₁ + n) a₂ * quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X),
    show (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
      (Real.log (q : ℝ) + 1) by positivity]

end Papers.arxiv_2409_16795
