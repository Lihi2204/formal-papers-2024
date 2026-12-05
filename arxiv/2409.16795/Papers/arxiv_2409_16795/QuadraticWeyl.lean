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

public import Papers.arxiv_2409_16795.QuadraticWeylSmall

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Quadratic Weyl Sum Asymptotic (Theorem 2.1) and Vaughan's Inequality

This module completes Section 2 ("The quadratic Weyl sum", lines 346–440) of Jörg Brüdern and
Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`), proving Vaughan's
quadratic Weyl sum inequality (`\cite[Theorem 4]{gen}`) and the complete major-arc asymptotic
Theorem 2.1 (`\label{quadWeyl}`) for all $X \ge 0$, $q \ge 1$, together with the literal
$\log q$ bound for $q \ge 2$ and an explicit $q = 1$ counterexample to the literal $\log q$
factor.

## Main declarations

- `Papers.«arxiv-2409.16795».norm_quadWeylSum_le_weyl`: Vaughan's quadratic Weyl sum inequality
  for $X \ge 1$, $\gcd(a_0, q_0) = 1$, and $|q_0 \alpha_2 - a_0| \le 1$.
- `Papers.«arxiv-2409.16795».C_quadWeyl`, `Papers.«arxiv-2409.16795».C_quadWeyl_def`,
  `Papers.«arxiv-2409.16795».C_quadWeyl_pos`: explicit constant $C_{\mathrm{quadWeyl}} = 125000$.
- `Papers.«arxiv-2409.16795».norm_quadWeylSum_sub_approx_le`: main quadratic Weyl asymptotic
  for all $X \ge 0$ and $q \ge 1$ with error factor $\log q + 1$.
- `Papers.«arxiv-2409.16795».norm_quadWeylSum_sub_approx_le_log`: literal $\log q$ version
  for $X \ge 0$ and $q \ge 2$.
- `Papers.«arxiv-2409.16795».not_quadWeyl_literal_at_one`,
  `Papers.«arxiv-2409.16795».not_eventually_quadWeyl_literal_at_one`: formal refutations of the
  literal $\log q$ bound at $q = 1$ (even for arbitrarily large $X$).

## Source correspondence

- `expander-accepted-arxiv.tex` (`\cite[Theorem 4]{gen}`,
  lines 428–435): `norm_quadWeylSum_le_weyl`.
- `expander-accepted-arxiv.tex` (`\label{quadWeyl}`, lines
  357–359, 426–439): `C_quadWeyl`, `norm_quadWeylSum_sub_approx_le`,
  `norm_quadWeylSum_sub_approx_le_log`, `not_quadWeyl_literal_at_one`,
  `not_eventually_quadWeyl_literal_at_one`.

## Formalization notes

In `expander-accepted-arxiv.tex` (`\label{quadWeyl}`, lines
357–359), Theorem 2.1 states the bound
`f(\alpha_1, \alpha_2) - q^{-1} S(q, a_1, a_2) I(\beta_1, \beta_2)`
`\ll (q, a_2)^{1/2} (q + q X^2 |\beta_2|)^{1/2} \log q`
for all $q \in \mathbb{N}$ without excluding $q = 1$. At $q = 1$, however, $\log 1 = 0$, whereas
for $a_1 = a_2 = 0$, $\alpha_1 = 1/2$, $\alpha_2 = 0$, and $X = 2m + 1$ ($m \in \mathbb{N}$),
one has $f(1/2, 0; 2m + 1) = -1$ and $I(1/2, 0; 2m + 1) = 0$, so the left-hand side has
modulus $1 > 0$. This is formalized in `not_quadWeyl_literal_at_one` and
`not_eventually_quadWeyl_literal_at_one`. Replacing $\log q$ by $\log q + 1$ (proved unconditionally
for all $q \ge 1$ in `norm_quadWeylSum_sub_approx_le`), or assuming $q \ge 2$ (proved with literal
$\log q$ in `norm_quadWeylSum_sub_approx_le_log`), repairs the statement.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Vaughan's quadratic Weyl sum inequality (`\cite[Theorem 4]{gen}`) -/

private lemma norm_stdExp_sub_one_le (θ : ℝ) : ‖stdExp θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have hftc : stdExp θ - 1 = ∫ t in (0 : ℝ)..θ, 2 * Real.pi * Complex.I * stdExp t := by
    rw [← stdExp_zero]
    have hcont : Continuous (fun t : ℝ ↦ 2 * Real.pi * Complex.I * stdExp t) := by fun_prop
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_stdExp t) (hcont.intervalIntegrable 0 θ)).symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi)
    fun t _ ↦ ?_).trans_eq (by rw [sub_zero])
  simp [norm_stdExp]

private lemma sum_Icc_mul_eq_abel {α : Type*} [Ring α] (w f : ℕ → α) (N : ℕ) :
    ∑ x ∈ Finset.Icc 1 N, w x * f x =
      w N * (∑ y ∈ Finset.Icc 1 N, f y) -
        ∑ x ∈ Finset.Icc 1 (N - 1), (w (x + 1) - w x) * (∑ y ∈ Finset.Icc 1 x, f y) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have hsum_Icc_k : ∀ g : ℕ → α,
          ∑ x ∈ Finset.Icc 1 k, g x = g k + ∑ x ∈ Finset.Icc 1 (k - 1), g x := fun g ↦ by
        rw [show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp; omega)]
      have hsum_Icc_k1 : ∀ g : ℕ → α,
          ∑ x ∈ Finset.Icc 1 (k + 1), g x = g (k + 1) + ∑ x ∈ Finset.Icc 1 k, g x := fun g ↦ by
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
      rw [hsum_Icc_k1 (fun x ↦ w x * f x), ih, show k + 1 - 1 = k by omega,
        hsum_Icc_k (fun x ↦ (w (x + 1) - w x) * (∑ y ∈ Finset.Icc 1 x, f y)),
        hsum_Icc_k1 f]
      noncomm_ring

private lemma inv_mul_two_rpow_half {x : ℝ} (hx : 0 < x) :
    x⁻¹ * (2 * x ^ (1 / 2 : ℝ)) = 2 * x ^ (-(1 / 2 : ℝ)) := by
  have hx_sq : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  rw [Real.rpow_neg hx.le]; conv_lhs => lhs; rw [hx_sq]
  field_simp [(Real.rpow_pos_of_pos hx _).ne']

private lemma one_half_le_two_rpow_neg_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg zero_le_two, one_div]
  refine inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) ?_
  rw [show (2 : ℝ) ^ (2 : ℝ)⁻¹ = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]; norm_num, Real.sqrt_le_iff]
  norm_num

private lemma rpow_neg_half_mul_rpow_neg_half {q X b : ℝ} (hq : 0 < q) (hX : 0 < X) (hb : 0 < b) :
    q ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) = X * (q * X ^ 2 * b) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow (by positivity) hb.le, Real.mul_rpow hq.le (by positivity),
    ← Real.rpow_natCast X 2, ← Real.rpow_mul hX.le,
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    Real.rpow_neg hq.le, Real.rpow_neg hb.le]
  field_simp [(Real.rpow_pos_of_pos hq _).ne', (Real.rpow_pos_of_pos hb _).ne', hX.ne']

private lemma log_five_add_two_mul_le (t : ℝ) (ht : 0 ≤ t) :
    Real.log (5 + 2 * t) ≤ 6 + 4 * t ^ (1 / 2 : ℝ) := by
  have hy : 0 < (5 + 2 * t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hlog_sq : Real.log (5 + 2 * t) = 2 * Real.log ((5 + 2 * t) ^ (1 / 2 : ℝ)) := by
    rw [← Real.log_rpow hy, ← Real.rpow_mul (by linarith), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one]
  have hlog_le : Real.log ((5 + 2 * t) ^ (1 / 2 : ℝ)) ≤ (5 + 2 * t) ^ (1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hy]
  have hrpow_sub : (5 + 2 * t) ^ (1 / 2 : ℝ) ≤ (9 : ℝ) ^ (1 / 2 : ℝ) + (4 * t) ^ (1 / 2 : ℝ) := by
    have hsq : 5 + 2 * t ≤ ((9 : ℝ) ^ (1 / 2 : ℝ) + (4 * t) ^ (1 / 2 : ℝ)) ^ 2 := by
      have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
        rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h4t : ((4 * t) ^ (1 / 2 : ℝ)) ^ 2 = 4 * t := by
        rw [← Real.rpow_natCast ((4 * t) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith),
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [add_sq, h9, h4t]; nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 4 * t) (1 / 2 : ℝ)]
    have hsum_nn : 0 ≤ (9 : ℝ) ^ (1 / 2 : ℝ) + (4 * t) ^ (1 / 2 : ℝ) := by positivity
    calc (5 + 2 * t) ^ (1 / 2 : ℝ)
        ≤ (((9 : ℝ) ^ (1 / 2 : ℝ) + (4 * t) ^ (1 / 2 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hsq (by norm_num)
      _ = (9 : ℝ) ^ (1 / 2 : ℝ) + (4 * t) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn,
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4t : (4 * t) ^ (1 / 2 : ℝ) = 2 * t ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) ht, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  linarith

private lemma norm_quadOscIntegral_tail_le {X β₁ β₂ : ℝ} (hX : 0 < X)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hβ₁ : |β₁| ≤ 1 / (2 * (q₀ : ℝ)))
    {L₀ : ℕ} (hL₀ : 2 * (q₀ : ℝ) * |β₂| * X < (L₀ : ℝ))
    {n : ℤ} (hn_gt : L₀ < n.natAbs) :
    ‖quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      2 * (q₀ : ℝ) / ((n.natAbs - L₀ : ℕ) : ℝ) := by
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hk_pos : 1 ≤ n.natAbs - L₀ := Nat.sub_pos_of_lt hn_gt
  have hk_posR : (0 : ℝ) < ((n.natAbs - L₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
  have hΔ : 0 < ((n.natAbs - L₀ : ℕ) : ℝ) / (2 * (q₀ : ℝ)) := by positivity
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) X,
      HasDerivAt (fun u : ℝ ↦ (β₁ - (n : ℝ) / q₀) * u + β₂ * u ^ 2)
        ((β₁ - (n : ℝ) / q₀) + 2 * β₂ * t) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id t).const_mul (β₁ - (n : ℝ) / q₀)).add
      (((hasDerivAt_id t).pow 2).const_mul β₂)
    convert hd using 1
    · ext u; simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hmono : MonotoneOn (fun t : ℝ ↦ (β₁ - (n : ℝ) / q₀) + 2 * β₂ * t) (Set.Icc 0 X) ∨
      AntitoneOn (fun t : ℝ ↦ (β₁ - (n : ℝ) / q₀) + 2 * β₂ * t) (Set.Icc 0 X) := by
    rcases le_or_gt 0 β₂ with hnn | hneg
    · exact Or.inl fun _ _ _ _ hxy ↦ by nlinarith
    · exact Or.inr fun _ _ _ _ hxy ↦ by nlinarith
  have hlow : ∀ t ∈ Set.Ioo (0 : ℝ) X,
      ((n.natAbs - L₀ : ℕ) : ℝ) / (2 * (q₀ : ℝ)) ≤ |(β₁ - (n : ℝ) / q₀) + 2 * β₂ * t| := by
    intro t ht
    have habs_n : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have htri : |(n : ℝ) / q₀| ≤ |(β₁ - (n : ℝ) / q₀) + 2 * β₂ * t| + |β₁ + 2 * β₂ * t| := by
      rw [← abs_neg, show -((n : ℝ) / q₀) =
        ((β₁ - (n : ℝ) / q₀) + 2 * β₂ * t) - (β₁ + 2 * β₂ * t) by ring]
      exact abs_sub _ _
    have hlin : |β₁ + 2 * β₂ * t| ≤ 1 / (2 * (q₀ : ℝ)) + 2 * |β₂| * X := by
      have ht_le : |t| ≤ X := by rw [abs_of_pos ht.1]; exact ht.2.le
      calc |β₁ + 2 * β₂ * t|
          ≤ |β₁| + |2 * β₂ * t| := abs_add_le _ _
        _ = |β₁| + 2 * |β₂| * |t| := by
            rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ 1 / (2 * (q₀ : ℝ)) + 2 * |β₂| * X := by nlinarith [abs_nonneg β₂]
    have hk_real : ((n.natAbs - L₀ : ℕ) : ℝ) = (n.natAbs : ℝ) - (L₀ : ℝ) :=
      Nat.cast_sub hn_gt.le
    have hk_ge1 : (1 : ℝ) ≤ ((n.natAbs - L₀ : ℕ) : ℝ) := by exact_mod_cast hk_pos
    rw [abs_div, abs_of_pos hq₀_pos, habs_n] at htri
    have hq_tri : (n.natAbs : ℝ) ≤
        (q₀ : ℝ) * |(β₁ - (n : ℝ) / q₀) + 2 * β₂ * t| + (q₀ : ℝ) * |β₁ + 2 * β₂ * t| := by
      have h1 := mul_le_mul_of_nonneg_left htri hq₀_pos.le
      rwa [mul_add, mul_div_cancel₀ _ hq₀_pos.ne'] at h1
    have hq_lin : (q₀ : ℝ) * |β₁ + 2 * β₂ * t| ≤ 1 / 2 + 2 * (q₀ : ℝ) * |β₂| * X := by
      have h1 := mul_le_mul_of_nonneg_left hlin hq₀_pos.le
      rwa [mul_add, show (q₀ : ℝ) * (1 / (2 * (q₀ : ℝ))) = 1 / 2 by field_simp [hq₀_pos.ne'],
        show (q₀ : ℝ) * (2 * |β₂| * X) = 2 * (q₀ : ℝ) * |β₂| * X by ring] at h1
    have hhalf_le : ((n.natAbs - L₀ : ℕ) : ℝ) / 2 ≤
        (q₀ : ℝ) * |(β₁ - (n : ℝ) / q₀) + 2 * β₂ * t| := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [quadOscIntegral_def]
  refine (norm_intervalIntegral_stdExp_le hX hderiv hmono hΔ hlow).trans_eq ?_
  rw [one_div_div, mul_comm (2 : ℝ) (q₀ : ℝ)]

private lemma norm_quadWeylSum_large_curv_out_le {X β₁ β₂ Q₀ : ℝ} (hX_pos : 0 < X)
    {a₁ a₀ : ℤ} {q₀ K L₀ : ℕ} (hq₀ : 1 ≤ q₀) (hcop : Nat.gcd a₀.natAbs q₀ = 1)
    (hβ₁ : |β₁| ≤ 1 / (2 * (q₀ : ℝ)))
    (hQ₀_pos : 0 < Q₀)
    (hQ₀_sqrt_ge : (q₀ : ℝ) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ))
    (hqβX_sqrt : (q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ))
    (hK_le : (K : ℝ) ≤ 3 + 2 * |β₂| * X)
    (hL₀ : 2 * (q₀ : ℝ) * |β₂| * X < (L₀ : ℝ)) :
    (q₀ : ℝ)⁻¹ *
        ‖∑ n ∈ (Finset.Icc (-((K : ℤ) * (q₀ : ℤ)))
            ((K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1))).filter (fun n ↦ L₀ < n.natAbs),
          quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  let S : Finset ℤ := Finset.Icc (-((K : ℤ) * (q₀ : ℤ))) ((K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1))
  let S_out : Finset ℤ := S.filter (fun n ↦ L₀ < n.natAbs)
  let N_max : ℕ := (K + 1) * q₀
  have hN_pos : 1 ≤ N_max := Nat.mul_pos (Nat.succ_pos _) hq₀
  have hsub_out : S_out ⊆
      (Finset.Icc 1 N_max).image (fun k : ℕ ↦ ((L₀ + k : ℕ) : ℤ)) ∪
      (Finset.Icc 1 N_max).image (fun k : ℕ ↦ -((L₀ + k : ℕ) : ℤ)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnS, hn_gt⟩
    simp only [S, Finset.mem_Icc] at hnS
    have hn_abs_le : n.natAbs ≤ N_max := by
      dsimp only [N_max]
      have h1 : -((K : ℤ) * (q₀ : ℤ)) ≤ n := hnS.1
      have h2 : n ≤ (K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1) := hnS.2
      have h3 : -(((K + 1) * q₀ : ℕ) : ℤ) ≤ n := by push_cast; linarith
      have h4 : n ≤ (((K + 1) * q₀ : ℕ) : ℤ) := by push_cast; linarith
      exact Int.ofNat_le.mp (Int.abs_eq_natAbs n ▸ abs_le.mpr ⟨h3, h4⟩)
    let k : ℕ := n.natAbs - L₀
    have hk_mem : k ∈ Finset.Icc 1 N_max := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [Finset.mem_union, Finset.mem_image]
    rcases Int.natAbs_eq n with h | h
    · exact Or.inl ⟨k, hk_mem, by dsimp only [k]; omega⟩
    · exact Or.inr ⟨k, hk_mem, by dsimp only [k]; omega⟩
  have hinv_out : ∑ n ∈ S_out, (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) ≤
      2 * (1 + Real.log (N_max : ℝ)) := by
    have h1 : ∑ n ∈ S_out, (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) ≤
        2 * ∑ k ∈ Finset.Icc 1 N_max, (1 / (k : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_out (fun _ _ _ ↦ by positivity)).trans ?_
      have hu := Finset.sum_union_inter
        (s₁ := (Finset.Icc 1 N_max).image (fun k : ℕ ↦ ((L₀ + k : ℕ) : ℤ)))
        (s₂ := (Finset.Icc 1 N_max).image (fun k : ℕ ↦ -((L₀ + k : ℕ) : ℤ)))
        (f := fun n : ℤ ↦ 1 / ((n.natAbs - L₀ : ℕ) : ℝ))
      have hinter_nn : 0 ≤ ∑ n ∈
          (Finset.Icc 1 N_max).image (fun k : ℕ ↦ ((L₀ + k : ℕ) : ℤ)) ∩
          (Finset.Icc 1 N_max).image (fun k : ℕ ↦ -((L₀ + k : ℕ) : ℤ)),
          (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsum_pos : ∑ n ∈ (Finset.Icc 1 N_max).image (fun k : ℕ ↦ ((L₀ + k : ℕ) : ℤ)),
          (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) = ∑ k ∈ Finset.Icc 1 N_max, (1 / (k : ℝ)) := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Int.natAbs_natCast, Nat.add_sub_cancel_left]
      have hsum_neg : ∑ n ∈ (Finset.Icc 1 N_max).image (fun k : ℕ ↦ -((L₀ + k : ℕ) : ℤ)),
          (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) = ∑ k ∈ Finset.Icc 1 N_max, (1 / (k : ℝ)) := by
        rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel_left]
      linarith
    have hharm : ∑ k ∈ Finset.Icc 1 N_max, (1 / (k : ℝ)) ≤ 1 + Real.log (N_max : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 N_max, (1 / (k : ℝ))
          = (harmonic N_max : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        _ ≤ 1 + Real.log (N_max : ℝ) := harmonic_le_one_add_log N_max
    linarith
  have hlog_Nmax : 1 + Real.log (N_max : ℝ) ≤
      7 * (Real.log (q₀ : ℝ) + 1) + 4 * (|β₂| * X) ^ (1 / 2 : ℝ) := by
    have hNmax_le : (N_max : ℝ) ≤ (5 + 2 * (|β₂| * X)) * (q₀ : ℝ) := by
      dsimp only [N_max]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have : ((K : ℝ) + 1) ≤ 5 + 2 * (|β₂| * X) := by linarith
      exact mul_le_mul_of_nonneg_right this hq₀_pos.le
    have hlog1 : Real.log (N_max : ℝ) ≤ Real.log ((5 + 2 * (|β₂| * X)) * (q₀ : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) hNmax_le
    rw [Real.log_mul (by positivity) hq₀_pos.ne'] at hlog1
    have h5 := log_five_add_two_mul_le (|β₂| * X) (by positivity)
    have hlogq0 : 0 ≤ Real.log (q₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hq₀ : (1 : ℝ) ≤ (q₀ : ℝ))
    linarith
  have hsum_out : ‖∑ n ∈ S_out,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      8 * (q₀ : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N_max : ℝ)) := by
    calc ‖∑ n ∈ S_out,
          quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖
        ≤ ∑ n ∈ S_out,
            (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ)) * (2 * (q₀ : ℝ) / ((n.natAbs - L₀ : ℕ) : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (norm_quadGaussSum_le_of_coprime hq₀ (by simp [hcop]))
            (norm_quadOscIntegral_tail_le hX_pos hq₀ hβ₁ hL₀ (Finset.mem_filter.mp hn).2)
            (norm_nonneg _) (by positivity)
      _ = 4 * (q₀ : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) *
            ∑ n ∈ S_out, (1 / ((n.natAbs - L₀ : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ 4 * (q₀ : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (2 * (1 + Real.log (N_max : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_out (by positivity)
      _ = 8 * (q₀ : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N_max : ℝ)) := by ring
  change (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_out,
      quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
    96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)
  calc (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_out,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖
      ≤ (q₀ : ℝ)⁻¹ * (8 * (q₀ : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N_max : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_out (by positivity)
    _ = 8 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N_max : ℝ)) := by field_simp [hq₀_pos.ne']
    _ ≤ 8 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (7 * (Real.log (q₀ : ℝ) + 1) + 4 * (|β₂| * X) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_Nmax (by positivity)
    _ = 56 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) +
          32 * ((q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 56 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) + 32 * Q₀ ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ 96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
        have hlog_ge : 1 ≤ Real.log (q₀ : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hq₀ : (1 : ℝ) ≤ (q₀ : ℝ))]
        have hQ_nn : 0 ≤ Q₀ ^ (1 / 2 : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlog_ge hQ_nn]

private lemma norm_quadWeylSum_large_curv_in_le {X β₁ β₂ Q₀ : ℝ} (hX_pos : 0 < X)
    {a₁ a₀ : ℤ} {q₀ K L₀ : ℕ} (hq₀ : 1 ≤ q₀) (hcop : Nat.gcd a₀.natAbs q₀ = 1)
    (hβ₂_pos : 0 < |β₂|) (hQ₀_pos : 0 < Q₀)
    (hQ₀_eq : Q₀ = (q₀ : ℝ) + (q₀ : ℝ) * X ^ 2 * |β₂|)
    (hX2β₂ : 1 < X ^ 2 * |β₂|)
    (hU_sqrt_le : ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ))
    (hL₀_le : (L₀ : ℝ) ≤ 2 * (q₀ : ℝ) * |β₂| * X + 1) :
    (q₀ : ℝ)⁻¹ *
        ‖∑ n ∈ (Finset.Icc (-((K : ℤ) * (q₀ : ℤ)))
            ((K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1))).filter (fun n ↦ n.natAbs ≤ L₀),
          quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ) := by
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  let S : Finset ℤ := Finset.Icc (-((K : ℤ) * (q₀ : ℤ))) ((K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1))
  let S_in : Finset ℤ := S.filter (fun n ↦ n.natAbs ≤ L₀)
  have hS_sub : S_in ⊆ Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ) := fun n hn ↦ by
    rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]
    have hna : n.natAbs ≤ L₀ := hn.2
    exact abs_le.mp (Int.abs_eq_natAbs n ▸ Int.ofNat_le.mpr hna)
  have hcard_in : (#S_in : ℝ) ≤ 3 + 4 * (q₀ : ℝ) * |β₂| * X := by
    have hc : #S_in ≤ 2 * L₀ + 1 := by
      refine (Finset.card_le_card hS_sub).trans ?_
      rw [Int.card_Icc]
      have : (L₀ : ℤ) + 1 - -(L₀ : ℤ) = ((2 * L₀ + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    have hcR : (#S_in : ℝ) ≤ 2 * (L₀ : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hterm_in : ∀ n ∈ S_in,
      ‖quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
        8 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * |β₂| ^ (-(1 / 2 : ℝ)) := fun n _ ↦ by
    rw [norm_mul]
    exact (mul_le_mul (norm_quadGaussSum_le_of_coprime hq₀ (by simp [hcop]))
      (norm_quadOscIntegral_le_four_mul_rpow hX_pos.le _ (abs_pos.mp hβ₂_pos))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hstep1 : (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_in,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      (3 + 4 * (q₀ : ℝ) * |β₂| * X) * (8 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by
    have hq_inv : (q₀ : ℝ)⁻¹ * (q₀ : ℝ) ^ (1 / 2 : ℝ) = (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hmul := inv_mul_two_rpow_half hq₀_pos; linarith
    calc (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_in,
          quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖
        ≤ (q₀ : ℝ)⁻¹ * (#S_in * (8 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * |β₂| ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_in).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))) (by positivity)
      _ ≤ (q₀ : ℝ)⁻¹ * ((3 + 4 * (q₀ : ℝ) * |β₂| * X) *
            (8 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * |β₂| ^ (-(1 / 2 : ℝ)))) := by gcongr
      _ = (3 + 4 * (q₀ : ℝ) * |β₂| * X) *
            (8 * ((q₀ : ℝ)⁻¹ * (q₀ : ℝ) ^ (1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by ring
      _ = (3 + 4 * (q₀ : ℝ) * |β₂| * X) *
            (8 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by rw [hq_inv]
  have ht1 : (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ)) ≤
      2 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := by
    have hq_le_prod : (q₀ : ℝ) ≤ (q₀ : ℝ) * (X ^ 2 * |β₂|) :=
      le_mul_of_one_le_right hq₀_pos.le (le_of_lt hX2β₂)
    have hQ₀_le : Q₀ ≤ 2 * ((q₀ : ℝ) * X ^ 2 * |β₂|) := by rw [hQ₀_eq]; linarith
    have hrpow : (2 * ((q₀ : ℝ) * X ^ 2 * |β₂|)) ^ (-(1 / 2 : ℝ)) ≤ Q₀ ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hQ₀_pos hQ₀_le (by norm_num)
    rw [Real.mul_rpow zero_le_two (by positivity)] at hrpow
    have h3 := one_half_le_two_rpow_neg_half
    have hU_le : ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) ≤ 2 * Q₀ ^ (-(1 / 2 : ℝ)) := by
      nlinarith [show 0 ≤ ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) by positivity]
    rw [rpow_neg_half_mul_rpow_neg_half hq₀_pos hX_pos hβ₂_pos]
    exact (mul_le_mul_of_nonneg_left hU_le hX_pos.le).trans_eq (by ring)
  have ht2 : (q₀ : ℝ) * |β₂| * X * ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) ≤
      Q₀ ^ (1 / 2 : ℝ) := by
    have hrew : (q₀ : ℝ) * |β₂| * X * ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) =
        ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) := by
      have hq_sq : (q₀ : ℝ) = (q₀ : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hq₀_pos]; norm_num
      have hβ_sq : |β₂| = |β₂| ^ (1 / 2 : ℝ) * |β₂| ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hβ₂_pos]; norm_num
      rw [Real.mul_rpow (by positivity) hβ₂_pos.le, Real.mul_rpow hq₀_pos.le (by positivity),
        ← Real.rpow_natCast X 2, ← Real.rpow_mul hX_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
        Real.rpow_neg hq₀_pos.le, Real.rpow_neg hβ₂_pos.le]
      conv_lhs => lhs; lhs; lhs; rw [hq_sq]
      conv_lhs => lhs; lhs; rhs; rw [hβ_sq]
      field_simp [(Real.rpow_pos_of_pos hq₀_pos _).ne', (Real.rpow_pos_of_pos hβ₂_pos _).ne']
    rw [hrew]; exact hU_sqrt_le
  change (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_in,
      quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
    48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ)
  calc (q₀ : ℝ)⁻¹ * ‖∑ n ∈ S_in,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖
      ≤ (3 + 4 * (q₀ : ℝ) * |β₂| * X) *
          (8 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := hstep1
    _ = 24 * ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) +
          32 * ((q₀ : ℝ) * |β₂| * X * ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ)))) := by
        ring
    _ ≤ 48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ) := by linarith

private lemma norm_quadWeylSum_le_of_large_curv {X α₁ α₂ β₁ β₂ Q₀ : ℝ} (hX : 1 ≤ X)
    {a₁ a₀ : ℤ} {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hcop : Nat.gcd a₀.natAbs q₀ = 1)
    (hβ₁_eq : β₁ = α₁ - (a₁ : ℝ) / q₀) (hβ₂_eq : β₂ = α₂ - (a₀ : ℝ) / q₀)
    (hβ₁ : |β₁| ≤ 1 / (2 * (q₀ : ℝ))) (hβ₂_le_one : |β₂| ≤ 1)
    (hQ₀_eq : Q₀ = (q₀ : ℝ) + (q₀ : ℝ) * X ^ 2 * |β₂|)
    (hX2β₂ : 1 < X ^ 2 * |β₂|) :
    ‖quadWeylSum α₁ α₂ X‖ ≤ 300 * (X * Q₀ ^ (-(1 / 2 : ℝ)) + Q₀ ^ (1 / 2 : ℝ)) *
      (Real.log (q₀ : ℝ) + 1) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hβ₂_pos : 0 < |β₂| := by
    by_contra h0; push Not at h0
    have : |β₂| = 0 := le_antisymm h0 (abs_nonneg _); rw [this, mul_zero] at hX2β₂; linarith
  have hQ₀_ge : (q₀ : ℝ) ≤ Q₀ := by
    rw [hQ₀_eq]; linarith [show 0 ≤ (q₀ : ℝ) * X ^ 2 * |β₂| by positivity]
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le hq₀_pos hQ₀_ge
  have hQ₀_sqrt_ge : (q₀ : ℝ) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hq₀_pos.le hQ₀_ge (by norm_num)
  have hlog_ge : 1 ≤ Real.log (q₀ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hq₀ : (1 : ℝ) ≤ (q₀ : ℝ))]
  have hU_le_Q₀ : (q₀ : ℝ) * X ^ 2 * |β₂| ≤ Q₀ := by rw [hQ₀_eq]; linarith [hq₀_pos]
  have hU_sqrt_le : ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hU_le_Q₀ (by norm_num)
  have hqβX_sqrt : (q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hq₀_pos.le (by positivity)]
    exact (Real.rpow_le_rpow (by positivity)
      (by nlinarith [show 0 ≤ (q₀ : ℝ) * |β₂| * X by positivity] :
        (q₀ : ℝ) * (|β₂| * X) ≤ (q₀ : ℝ) * X ^ 2 * |β₂|) (by norm_num)).trans hU_sqrt_le
  let M : ℝ := 2 + 2 * |β₂| * X
  let K : ℕ := ⌊M⌋₊ + 1
  have hpoiss := norm_quadWeylSum_sub_poisson_le (a₁ := a₁) (a₂ := a₀) hX_pos.le hq₀
    (hβ₁_eq ▸ hβ₁) (by rw [← hβ₂_eq])
  rw [hcop] at hpoiss; simp only [Nat.cast_one, Real.one_rpow, mul_one] at hpoiss
  let S : Finset ℤ := Finset.Icc (-((K : ℤ) * (q₀ : ℤ))) ((K : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) - 1))
  let L₀ : ℕ := ⌊2 * (q₀ : ℝ) * |β₂| * X⌋₊ + 1
  let S_in : Finset ℤ := S.filter (fun n ↦ n.natAbs ≤ L₀)
  let S_out : Finset ℤ := S.filter (fun n ↦ L₀ < n.natAbs)
  have hS_split : ∑ n ∈ S,
      quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X =
      ∑ n ∈ S_in,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X +
      ∑ n ∈ S_out,
        quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n : ℤ ↦ n.natAbs ≤ L₀)]
    congr 2; ext n; simp only [S_out, Finset.mem_filter, not_le]
  have hL₀_le : (L₀ : ℝ) ≤ 2 * (q₀ : ℝ) * |β₂| * X + 1 := by
    dsimp only [L₀]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * (q₀ : ℝ) * |β₂| * X)]
  have hSin_le := norm_quadWeylSum_large_curv_in_le (β₁ := β₁) (a₁ := a₁) (K := K) hX_pos hq₀ hcop
    hβ₂_pos hQ₀_pos hQ₀_eq hX2β₂ hU_sqrt_le hL₀_le
  have hK_le : (K : ℝ) ≤ 3 + 2 * |β₂| * X := by
    dsimp only [K, M]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ M)]
  have hL₀_gt : 2 * (q₀ : ℝ) * |β₂| * X < (L₀ : ℝ) := by
    dsimp only [L₀]; push_cast; exact Nat.lt_floor_add_one _
  have hSout_le := norm_quadWeylSum_large_curv_out_le (a₁ := a₁) hX_pos hq₀ hcop hβ₁ hQ₀_pos
    hQ₀_sqrt_ge hqβX_sqrt hK_le hL₀_gt
  have herr_le : (10 + 4 * Real.log (M + 2)) * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ)) ≤
      60 * Q₀ ^ (1 / 2 : ℝ) := by
    have hlogM : Real.log (M + 2) ≤ 3 + 2 * |β₂| * X := by
      have := Real.log_le_sub_one_of_pos (by dsimp [M]; positivity : 0 < M + 2)
      dsimp only [M] at this; linarith
    have hprod_le : (q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X) ≤ Q₀ ^ (1 / 2 : ℝ) := by
      have hsq : ((q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X)) ^ 2 ≤ Q₀ := by
        rw [mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _), ← Real.rpow_mul hq₀_pos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, hQ₀_eq]
        have h1 : |β₂| * X ≤ X ^ 2 * |β₂| := by nlinarith [abs_nonneg β₂]
        have h2 : (q₀ : ℝ) * (|β₂| * X) ^ 2 ≤ (q₀ : ℝ) * (X ^ 2 * |β₂|) := by
          have : (|β₂| * X) ^ 2 ≤ 1 * (X ^ 2 * |β₂|) := by
            have : |β₂| * X ≤ 1 * X := mul_le_mul_of_nonneg_right hβ₂_le_one hX_pos.le
            nlinarith [abs_nonneg β₂]
          nlinarith
        nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (q₀ : ℝ) ^ (1 / 2 : ℝ) * (|β₂| * X)),
        Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num)
    nlinarith [Real.rpow_nonneg hq₀_pos.le (1 / 2 : ℝ)]
  rw [← hβ₁_eq, ← hβ₂_eq] at hpoiss
  have hsum_S : ‖(q₀ : ℂ)⁻¹ *
        ∑ n ∈ S, quadGaussSum q₀ (a₁ + n) a₀ * quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ ≤
      48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ) +
        96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
    rw [hS_split, mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    exact add_le_add hSin_le hSout_le
  have htri : ‖quadWeylSum α₁ α₂ X‖ ≤
      60 * Q₀ ^ (1 / 2 : ℝ) + (48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ) +
        96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)) := by
    calc ‖quadWeylSum α₁ α₂ X‖
        = ‖(quadWeylSum α₁ α₂ X -
            (q₀ : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q₀ (a₁ + n) a₀ *
              quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X) +
            (q₀ : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q₀ (a₁ + n) a₀ *
              quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ := by rw [sub_add_cancel]
      _ ≤ ‖quadWeylSum α₁ α₂ X -
            (q₀ : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q₀ (a₁ + n) a₀ *
              quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ +
          ‖(q₀ : ℂ)⁻¹ * ∑ n ∈ S, quadGaussSum q₀ (a₁ + n) a₀ *
            quadOscIntegral (β₁ - (n : ℝ) / q₀) β₂ X‖ := norm_add_le _ _
      _ ≤ 60 * Q₀ ^ (1 / 2 : ℝ) + (48 * (X * Q₀ ^ (-(1 / 2 : ℝ))) + 32 * Q₀ ^ (1 / 2 : ℝ) +
            96 * Q₀ ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)) :=
          add_le_add (hpoiss.trans herr_le) hsum_S
  have hXQ_nn : 0 ≤ X * Q₀ ^ (-(1 / 2 : ℝ)) := by positivity
  have hQ_nn : 0 ≤ Q₀ ^ (1 / 2 : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlog_ge hXQ_nn
  have h2 := mul_le_mul_of_nonneg_left hlog_ge hQ_nn
  linarith

private lemma norm_quadWeylSum_le_of_small_x {X α₁ α₂ β₁ β₂ : ℝ} (hX : 1 ≤ X)
    {a₁ a₀ : ℤ} {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hcop : Nat.gcd a₀.natAbs q₀ = 1)
    (hβ₁_eq : β₁ = α₁ - (a₁ : ℝ) / q₀) (hβ₂_eq : β₂ = α₂ - (a₀ : ℝ) / q₀)
    (hβ₁ : |β₁| ≤ 1 / (2 * (q₀ : ℝ))) (hX_lt_5q₀ : X < 5 * (q₀ : ℝ))
    (hX2β₂ : X ^ 2 * |β₂| ≤ 1) :
    ‖quadWeylSum α₁ α₂ X‖ ≤ 18450 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hlog_ge : 1 ≤ Real.log (q₀ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hq₀ : (1 : ℝ) ≤ (q₀ : ℝ))]
  let N : ℕ := ⌊X⌋₊
  let w : ℕ → ℂ := fun x ↦ stdExp (β₁ * (x : ℝ) + β₂ * (x : ℝ) ^ 2)
  let f : ℕ → ℂ := fun x ↦
    stdExp (((a₁ * (x : ℤ) + a₀ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q₀ : ℝ))
  have hF_bound : ∀ m ≤ N,
      ‖∑ y ∈ Finset.Icc 1 m, f y‖ ≤ 410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, norm_zero, one_div]
      positivity
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hm_posR : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm_pos
    have hrat : ∑ y ∈ Finset.Icc 1 m, f y =
        quadWeylSum ((a₁ : ℝ) / q₀) ((a₀ : ℝ) / q₀) (m : ℝ) := by
      rw [quadWeylSum_def, Nat.floor_natCast]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [f]; congr 1; push_cast; ring
    rw [hrat]
    have h0 := norm_quadWeylSum_sub_approx_le_of_small
      (α₁ := (a₁ : ℝ) / q₀) (α₂ := (a₀ : ℝ) / q₀) (a₁ := a₁) (a₂ := a₀) hm_pos hq₀
      (by simp only [sub_self, abs_zero, one_div, inv_nonneg, Nat.cast_nonneg, mul_nonneg,
        zero_le_two])
      (by simp only [sub_self, abs_zero, one_div, mul_inv_rev]; positivity)
    rw [hcop] at h0; simp only [sub_self, Nat.cast_one, Real.one_rpow, mul_one] at h0
    have hmain_m : ‖(q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral 0 0 (m : ℝ)‖ ≤
        10 * (q₀ : ℝ) ^ (1 / 2 : ℝ) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hm_le : (m : ℝ) ≤ 5 * (q₀ : ℝ) :=
        (Nat.cast_le.mpr hm).trans ((Nat.floor_le hX_pos.le).trans hX_lt_5q₀.le)
      calc (q₀ : ℝ)⁻¹ * ‖quadGaussSum q₀ a₁ a₀‖ * ‖quadOscIntegral 0 0 (m : ℝ)‖
          ≤ ((q₀ : ℝ)⁻¹ * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ))) * (5 * (q₀ : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (norm_quadGaussSum_le_of_coprime hq₀ (by simp [hcop])) (by positivity))
              ((norm_quadOscIntegral_le (by positivity) 0 0).trans hm_le)
              (norm_nonneg _) (by positivity)
        _ = 10 * (q₀ : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hq₀_pos.ne']; ring
    have htri : ‖quadWeylSum ((a₁ : ℝ) / q₀) ((a₀ : ℝ) / q₀) (m : ℝ)‖ ≤
        10 * (q₀ : ℝ) ^ (1 / 2 : ℝ) +
          400 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
      calc ‖quadWeylSum ((a₁ : ℝ) / q₀) ((a₀ : ℝ) / q₀) (m : ℝ)‖
          = ‖(q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral 0 0 (m : ℝ) +
              (quadWeylSum ((a₁ : ℝ) / q₀) ((a₀ : ℝ) / q₀) (m : ℝ) -
                (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral 0 0 (m : ℝ))‖ := by
              rw [add_sub_cancel]
        _ ≤ ‖(q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral 0 0 (m : ℝ)‖ +
              ‖quadWeylSum ((a₁ : ℝ) / q₀) ((a₀ : ℝ) / q₀) (m : ℝ) -
                (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral 0 0 (m : ℝ)‖ :=
            norm_add_le _ _
        _ ≤ 10 * (q₀ : ℝ) ^ (1 / 2 : ℝ) +
              400 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := add_le_add hmain_m h0
    nlinarith [Real.rpow_nonneg hq₀_pos.le (1 / 2 : ℝ)]
  have hdecomp : quadWeylSum α₁ α₂ X = ∑ x ∈ Finset.Icc 1 N, w x * f x := by
    rw [quadWeylSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [w, f]; rw [← stdExp_add]; congr 1
    rw [hβ₁_eq, hβ₂_eq]; push_cast; field_simp [hq₀_pos.ne']; ring
  rw [hdecomp, sum_Icc_mul_eq_abel]
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
  have hw_diff : ∀ x ∈ Finset.Icc 1 (N - 1), ‖w (x + 1) - w x‖ ≤ 44 / X := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx
    have hx1_le : (x + 1 : ℝ) ≤ X := by
      have : x + 1 ≤ N := by omega
      exact (by exact_mod_cast this : (x + 1 : ℝ) ≤ (N : ℝ)).trans hN_le
    have hfact : w (x + 1) - w x =
        w x * (stdExp (β₁ + β₂ * (2 * (x : ℝ) + 1)) - 1) := by
      dsimp only [w]; rw [mul_sub, mul_one, ← stdExp_add]
      congr 1; push_cast; ring_nf
    rw [hfact, norm_mul, norm_stdExp, one_mul]
    have hβ₁_X : |β₁| ≤ 5 / (2 * X) := hβ₁.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    have hβ₂_X2 : |β₂| ≤ 1 / X ^ 2 := by
      calc |β₂| = (X ^ 2 * |β₂|) / X ^ 2 := by field_simp [hX_pos.ne']
        _ ≤ 1 / X ^ 2 := div_le_div_of_nonneg_right hX2β₂ (by positivity)
    have hθ : |β₁ + β₂ * (2 * (x : ℝ) + 1)| ≤ 11 / (2 * X) := by
      have h2x : |2 * (x : ℝ) + 1| ≤ 3 * X := by
        rw [abs_of_pos (by positivity)]; linarith
      calc |β₁ + β₂ * (2 * (x : ℝ) + 1)|
          ≤ |β₁| + |β₂| * |2 * (x : ℝ) + 1| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 5 / (2 * X) + (1 / X ^ 2) * (3 * X) := by nlinarith [abs_nonneg β₂]
        _ = 11 / (2 * X) := by field_simp [hX_pos.ne']; ring
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc ‖stdExp (β₁ + β₂ * (2 * (x : ℝ) + 1)) - 1‖
        ≤ 2 * Real.pi * |β₁ + β₂ * (2 * (x : ℝ) + 1)| := norm_stdExp_sub_one_le _
      _ ≤ (2 * 4) * (11 / (2 * X)) := by nlinarith [abs_nonneg (β₁ + β₂ * (2 * (x : ℝ) + 1))]
      _ = 44 / X := by field_simp [hX_pos.ne']; ring
  have ht1 : ‖w N * (∑ y ∈ Finset.Icc 1 N, f y)‖ ≤
      410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) := by
    rw [norm_mul, norm_stdExp, one_mul]; exact hF_bound N le_rfl
  have ht2 : ‖∑ x ∈ Finset.Icc 1 (N - 1), (w (x + 1) - w x) * (∑ y ∈ Finset.Icc 1 x, f y)‖ ≤
      44 * (410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)) := by
    have hcard_le : ((1 + (N - 1) - 1 : ℕ) : ℝ) ≤ X :=
      (Nat.cast_le.mpr (by omega)).trans hN_le
    calc ‖∑ x ∈ Finset.Icc 1 (N - 1), (w (x + 1) - w x) * (∑ y ∈ Finset.Icc 1 x, f y)‖
        ≤ ∑ x ∈ Finset.Icc 1 (N - 1),
            (44 / X) * (410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ by
            rw [norm_mul]; exact mul_le_mul (hw_diff x hx)
              (hF_bound x (by rw [Finset.mem_Icc] at hx; omega)) (norm_nonneg _) (by positivity))
      _ = (((1 + (N - 1) - 1 : ℕ) : ℝ) / X) *
            (44 * (410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1))) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_comm (N - 1) 1]; ring
      _ ≤ 1 * (44 * (410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1))) := by
          gcongr
          exact (div_le_one hX_pos).mpr hcard_le
      _ = 44 * (410 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1)) := one_mul _
  exact (norm_sub_le _ _).trans (by nlinarith [Real.rpow_nonneg hq₀_pos.le (1 / 2 : ℝ)])

/-- Vaughan's quadratic Weyl sum inequality:
for $X \ge 1$, $\gcd(a_0, q_0) = 1$ ($q_0 \ge 1$), and $|q_0 \alpha_2 - a_0| \le 1$,
$|f(\alpha_1, \alpha_2; X)| \le 20000 \bigl(X (q_0 + X^2 |q_0 \alpha_2 - a_0|)^{-1/2} +
(q_0 + X^2 |q_0 \alpha_2 - a_0|)^{1/2}\bigr) (\log q_0 + 1)$. -/
theorem norm_quadWeylSum_le_weyl {X α₁ α₂ : ℝ} (hX : 1 ≤ X) {a₀ : ℤ} {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (hcop : Nat.gcd a₀.natAbs q₀ = 1) (happrox : |(q₀ : ℝ) * α₂ - a₀| ≤ 1) :
    ‖quadWeylSum α₁ α₂ X‖ ≤
      20000 * (X * ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (-(1 / 2 : ℝ)) +
        ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (1 / 2 : ℝ)) *
        (Real.log (q₀ : ℝ) + 1) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  let a₁ : ℤ := round ((q₀ : ℝ) * α₁)
  let β₁ : ℝ := α₁ - (a₁ : ℝ) / q₀; let β₂ : ℝ := α₂ - (a₀ : ℝ) / q₀
  let Q₀ : ℝ := (q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hQ₀_ge : (q₀ : ℝ) ≤ Q₀ := by
    dsimp [Q₀]; linarith [show 0 ≤ X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| by positivity]
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le hq₀_pos hQ₀_ge
  have hQ₀_sqrt_ge : (q₀ : ℝ) ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hq₀_pos.le hQ₀_ge (by norm_num)
  have hlog_ge : 1 ≤ Real.log (q₀ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hq₀ : (1 : ℝ) ≤ (q₀ : ℝ))]
  have hβ₁ : |β₁| ≤ 1 / (2 * (q₀ : ℝ)) := by
    dsimp only [β₁, a₁]
    rw [show α₁ - (round ((q₀ : ℝ) * α₁) : ℝ) / (q₀ : ℝ) =
      ((q₀ : ℝ) * α₁ - round ((q₀ : ℝ) * α₁)) / (q₀ : ℝ) by field_simp [hq₀_pos.ne'],
      abs_div, abs_of_pos hq₀_pos, div_le_div_iff₀ hq₀_pos (by positivity)]
    nlinarith [abs_sub_round ((q₀ : ℝ) * α₁), hq₀_pos]
  have hq₀_β₂ : (q₀ : ℝ) * |β₂| = |(q₀ : ℝ) * α₂ - a₀| := by
    dsimp only [β₂]
    rw [show (q₀ : ℝ) * α₂ - (a₀ : ℝ) = (q₀ : ℝ) * (α₂ - (a₀ : ℝ) / q₀) by
      field_simp [hq₀_pos.ne'], abs_mul, abs_of_pos hq₀_pos]
  have hQ₀_eq : Q₀ = (q₀ : ℝ) + (q₀ : ℝ) * X ^ 2 * |β₂| := by dsimp only [Q₀]; rw [← hq₀_β₂]; ring
  have hβ₂_le_one : |β₂| ≤ 1 := by
    have : 1 * |β₂| ≤ (q₀ : ℝ) * |β₂| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq₀) (abs_nonneg _)
    linarith
  have hnonneg : 0 ≤ X * Q₀ ^ (-(1 / 2 : ℝ)) + Q₀ ^ (1 / 2 : ℝ) := by positivity
  by_cases hsmall : |β₂| ≤ 1 / (5 * (q₀ : ℝ) * X)
  · have hcase1 := norm_quadWeylSum_sub_approx_le_of_small hX hq₀ hβ₁ hsmall
    rw [hcop] at hcase1; simp only [Nat.cast_one, Real.one_rpow, mul_one] at hcase1
    have hmain : ‖(q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ * quadOscIntegral β₁ β₂ X‖ ≤
        16 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hgauss : ‖quadGaussSum q₀ a₁ a₀‖ ≤ 2 * (q₀ : ℝ) ^ (1 / 2 : ℝ) :=
        norm_quadGaussSum_le_of_coprime hq₀ (by simp [hcop])
      by_cases hX2β₂ : X ^ 2 * |β₂| ≤ 1
      · have hQ₀_le : Q₀ ≤ 2 * (q₀ : ℝ) := by rw [hQ₀_eq]; nlinarith
        have hq₀_inv : (q₀ : ℝ)⁻¹ * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ)) ≤ 4 * Q₀ ^ (-(1 / 2 : ℝ)) := by
          have h2 : (2 * (q₀ : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ Q₀ ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hQ₀_pos hQ₀_le (by norm_num)
          rw [Real.mul_rpow zero_le_two hq₀_pos.le] at h2
          have h3 := one_half_le_two_rpow_neg_half
          rw [inv_mul_two_rpow_half hq₀_pos]
          nlinarith [Real.rpow_nonneg hq₀_pos.le (-(1 / 2 : ℝ))]
        calc (q₀ : ℝ)⁻¹ * ‖quadGaussSum q₀ a₁ a₀‖ * ‖quadOscIntegral β₁ β₂ X‖
            ≤ ((q₀ : ℝ)⁻¹ * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ))) * X :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by positivity))
                (norm_quadOscIntegral_le hX_pos.le β₁ β₂) (norm_nonneg _) (by positivity)
          _ ≤ (4 * Q₀ ^ (-(1 / 2 : ℝ))) * X := mul_le_mul_of_nonneg_right hq₀_inv hX_pos.le
          _ ≤ 16 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := by
              nlinarith [show 0 ≤ X * Q₀ ^ (-(1 / 2 : ℝ)) by positivity]
      · push Not at hX2β₂
        have hβ₂_pos : 0 < |β₂| := by
          by_contra h0; push Not at h0
          have : |β₂| = 0 := le_antisymm h0 (abs_nonneg _); rw [this, mul_zero] at hX2β₂; linarith
        have hQ₀_le : Q₀ ≤ 2 * ((q₀ : ℝ) * X ^ 2 * |β₂|) := by rw [hQ₀_eq]; nlinarith
        have hrew : (q₀ : ℝ)⁻¹ * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ)) * (4 * |β₂| ^ (-(1 / 2 : ℝ))) =
            8 * X * ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) := by
          rw [inv_mul_two_rpow_half hq₀_pos,
            show 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * (4 * |β₂| ^ (-(1 / 2 : ℝ))) =
              8 * ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) by ring,
            rpow_neg_half_mul_rpow_neg_half hq₀_pos hX_pos hβ₂_pos]; ring
        have hrpow : (2 * ((q₀ : ℝ) * X ^ 2 * |β₂|)) ^ (-(1 / 2 : ℝ)) ≤ Q₀ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hQ₀_pos hQ₀_le (by norm_num)
        rw [Real.mul_rpow zero_le_two (by positivity)] at hrpow
        have h3 := one_half_le_two_rpow_neg_half
        have hU_le_Q₀ : ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) ≤ 2 * Q₀ ^ (-(1 / 2 : ℝ)) := by
          nlinarith [show 0 ≤ ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) by positivity]
        calc (q₀ : ℝ)⁻¹ * ‖quadGaussSum q₀ a₁ a₀‖ * ‖quadOscIntegral β₁ β₂ X‖
            ≤ ((q₀ : ℝ)⁻¹ * (2 * (q₀ : ℝ) ^ (1 / 2 : ℝ))) * (4 * |β₂| ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by positivity))
                (norm_quadOscIntegral_le_four_mul_rpow hX_pos.le β₁ (abs_pos.mp hβ₂_pos))
                (norm_nonneg _) (by positivity)
          _ = 8 * X * ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) := hrew
          _ ≤ 16 * X * Q₀ ^ (-(1 / 2 : ℝ)) := by nlinarith [hX_pos]
          _ = 16 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := by ring
    dsimp only [β₁, β₂] at hmain
    have htri : ‖quadWeylSum α₁ α₂ X‖ ≤
        400 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) +
          16 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := by
      calc ‖quadWeylSum α₁ α₂ X‖
          = ‖(quadWeylSum α₁ α₂ X - (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ *
                quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₀ : ℝ) / q₀) X) +
              (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ *
                quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₀ : ℝ) / q₀) X‖ := by
              rw [sub_add_cancel]
        _ ≤ ‖quadWeylSum α₁ α₂ X - (q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ *
                quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₀ : ℝ) / q₀) X‖ +
            ‖(q₀ : ℂ)⁻¹ * quadGaussSum q₀ a₁ a₀ *
              quadOscIntegral (α₁ - (a₁ : ℝ) / q₀) (α₂ - (a₀ : ℝ) / q₀) X‖ := norm_add_le _ _
        _ ≤ 400 * (q₀ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q₀ : ℝ) + 1) +
              16 * (X * Q₀ ^ (-(1 / 2 : ℝ))) := add_le_add hcase1 hmain
    change ‖quadWeylSum α₁ α₂ X‖ ≤
      20000 * (X * Q₀ ^ (-(1 / 2 : ℝ)) + Q₀ ^ (1 / 2 : ℝ)) * (Real.log (q₀ : ℝ) + 1)
    have hX_Q₀ : 0 ≤ X * Q₀ ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith [Real.rpow_nonneg hq₀_pos.le (1 / 2 : ℝ), hX_Q₀]
  · push Not at hsmall
    by_cases hX2β₂ : 1 < X ^ 2 * |β₂|
    · have h1 := norm_quadWeylSum_le_of_large_curv hX hq₀ hcop rfl rfl hβ₁ hβ₂_le_one hQ₀_eq hX2β₂
      nlinarith
    · push Not at hX2β₂
      have hX_lt_5q₀ : X < 5 * (q₀ : ℝ) := by
        have h1 : 1 < |β₂| * (5 * (q₀ : ℝ) * X) := (div_lt_iff₀ (by positivity)).mp hsmall
        nlinarith [show 0 ≤ (q₀ : ℝ) * X by positivity]
      have h2 := norm_quadWeylSum_le_of_small_x hX hq₀ hcop rfl rfl hβ₁ hX_lt_5q₀ hX2β₂
      have h0 : 0 ≤ X * Q₀ ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith [Real.rpow_nonneg hq₀_pos.le (1 / 2 : ℝ)]

/-! ### Main quadratic Weyl sum asymptotic and $q = 1$ erratum counterexample -/

/-- Explicit constant $C_{\mathrm{quadWeyl}} = 125000$ in the quadratic Weyl sum asymptotic. -/
def C_quadWeyl : ℝ := 125000

/-- Definitional equality for `C_quadWeyl`. -/
@[simp] theorem C_quadWeyl_def : C_quadWeyl = 125000 := rfl

/-- Positivity of `C_quadWeyl`. -/
theorem C_quadWeyl_pos : 0 < C_quadWeyl := by norm_num [C_quadWeyl]

private lemma norm_quadWeylSum_sub_approx_le_of_ge_one {X α₁ α₂ : ℝ} (hX : 1 ≤ X) {a₁ a₂ : ℤ}
    {q : ℕ} (hq : 1 ≤ q) (hβ₁ : |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ))) :
    ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
      C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
        ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
        (Real.log (q : ℝ) + 1) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  let β₁ : ℝ := α₁ - (a₁ : ℝ) / q; let β₂ : ℝ := α₂ - (a₂ : ℝ) / q
  let g₂ : ℕ := Nat.gcd a₂.natAbs q
  let R : ℝ := (g₂ : ℝ) ^ (1 / 2 : ℝ) *
    ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hg₂_dvd_q : g₂ ∣ q := Nat.gcd_dvd_right _ _
  have hg₂_pos : 1 ≤ g₂ := Nat.pos_of_dvd_of_pos hg₂_dvd_q (by omega)
  have hg₂_posR : (0 : ℝ) < (g₂ : ℝ) := Nat.cast_pos.mpr hg₂_pos
  have hlog_ge : 1 ≤ Real.log (q : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
  have hq_le_sum : (q : ℝ) ≤ (q : ℝ) + (q : ℝ) * X ^ 2 * |β₂| := by
    linarith [show 0 ≤ (q : ℝ) * X ^ 2 * |β₂| by positivity]
  have hq_rpow_le : (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hq_pos.le hq_le_sum (by norm_num)
  have hg₂_rpow_ge : 1 ≤ (g₂ : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hg₂_pos) (by norm_num)
  have hhalf_le_R :
      (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) ≤ R := by
    dsimp only [R]
    nlinarith [show 0 ≤ (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ)
      by positivity]
  rw [show C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
      ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
      (Real.log (q : ℝ) + 1) = C_quadWeyl * R by dsimp only [R]; ring]
  change ‖quadWeylSum α₁ α₂ X -
      (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ * quadOscIntegral β₁ β₂ X‖ ≤ C_quadWeyl * R
  by_cases hsmall : |β₂| ≤ 1 / (5 * (q : ℝ) * X)
  · refine (norm_quadWeylSum_sub_approx_le_of_small hX hq hβ₁ hsmall).trans ?_
    rw [C_quadWeyl_def]
    have h1 : (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1) ≤ R := by
      dsimp only [R]
      calc (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1)
          = (g₂ : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) * (Real.log (q : ℝ) + 1) := by ring
        _ ≤ (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) *
              (Real.log (q : ℝ) + 1) := by gcongr
    nlinarith [show 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
      (Real.log (q : ℝ) + 1) by positivity]
  · push Not at hsmall
    have hβ₂_pos : 0 < |β₂| := lt_trans (by positivity) hsmall
    have hβ₂_ne : β₂ ≠ 0 := abs_pos.mp hβ₂_pos
    let q₀ : ℕ := q / g₂; let a₀ : ℤ := a₂ / (g₂ : ℤ)
    have hq_eq : q = g₂ * q₀ := (Nat.mul_div_cancel' hg₂_dvd_q).symm
    have hq₀_pos : 1 ≤ q₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hg₂_dvd_q) hg₂_pos
    have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
    have ha₂_eq : a₂ = (g₂ : ℤ) * a₀ :=
      (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))).symm
    have hcop₀ : Nat.gcd a₀.natAbs q₀ = 1 := by
      have ha₂_abs : a₂.natAbs = g₂ * a₀.natAbs := by
        conv_lhs => rw [ha₂_eq, Int.natAbs_mul, Int.natAbs_natCast]
      have hg : g₂ = g₂ * Nat.gcd a₀.natAbs q₀ := by
        conv_lhs => dsimp only [g₂]; rw [ha₂_abs, hq_eq, Nat.gcd_mul_left]
      exact (Nat.eq_of_mul_eq_mul_left hg₂_pos ((mul_one g₂).trans hg)).symm
    have hβ₂_eq₀ : α₂ - (a₀ : ℝ) / q₀ = β₂ := by
      dsimp only [β₂]; rw [ha₂_eq, hq_eq]; push_cast; field_simp [hg₂_posR.ne', hq₀_posR.ne']
    have hq_inv_β₂ : (q : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ)) ≤
        5 * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) := by
      let U : ℝ := (q : ℝ) * X ^ 2 * |β₂|
      have h1 : 1 < |β₂| * (5 * (q : ℝ) * X) := (div_lt_iff₀ (by positivity)).mp hsmall
      have hU_gt : 1 / 5 < U := by
        dsimp only [U]; nlinarith [show 0 ≤ (q : ℝ) * X * |β₂| by positivity]
      have hU_pos : 0 < U := by linarith
      have hU_rpow : X * U ^ (-(1 / 2 : ℝ)) ≤ 5 * U ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hU_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hU_pos _),
          mul_assoc, ← Real.rpow_add hU_pos,
          show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        dsimp only [U]; nlinarith [hX_pos]
      calc (q : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))
          = X * U ^ (-(1 / 2 : ℝ)) := rpow_neg_half_mul_rpow_neg_half hq_pos hX_pos hβ₂_pos
        _ ≤ 5 * U ^ (1 / 2 : ℝ) := hU_rpow
        _ ≤ 5 * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hU_pos.le (by dsimp [U]; linarith [hq_pos]) (by norm_num))
              (by norm_num)
    have hsub_term : ‖(q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ * quadOscIntegral β₁ β₂ X‖ ≤ 40 * R := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hgauss : ‖quadGaussSum q a₁ a₂‖ ≤
          2 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ) :=
        (norm_quadGaussSum_le q hq a₁ a₂).trans
          (by gcongr; exact Nat.le_of_dvd hg₂_pos (Nat.gcd_dvd_right _ _))
      have hint := norm_quadOscIntegral_le_four_mul_rpow hX_pos.le β₁ hβ₂_ne
      calc (q : ℝ)⁻¹ * ‖quadGaussSum q a₁ a₂‖ * ‖quadOscIntegral β₁ β₂ X‖
          ≤ ((q : ℝ)⁻¹ * (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (1 / 2 : ℝ))) *
              (4 * |β₂| ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by positivity)) hint
              (norm_nonneg _) (by positivity)
        _ = 4 * ((q : ℝ)⁻¹ * (2 * (q : ℝ) ^ (1 / 2 : ℝ))) *
              ((g₂ : ℝ) ^ (1 / 2 : ℝ) * |β₂| ^ (-(1 / 2 : ℝ))) := by ring
        _ = 8 * (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by
            rw [inv_mul_two_rpow_half hq_pos]; ring
        _ ≤ 8 * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
              (5 * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hq_inv_β₂ (by positivity)
        _ ≤ 40 * R := by linarith
    have hf_term : ‖quadWeylSum α₁ α₂ X‖ ≤ 120000 * R := by
      by_cases happrox₀ : |(q₀ : ℝ) * α₂ - a₀| ≤ 1
      · have hweyl := norm_quadWeylSum_le_weyl (α₁ := α₁) hX hq₀_pos hcop₀ happrox₀
        have hQ₀_rel : (q : ℝ) + (q : ℝ) * X ^ 2 * |β₂| =
            (g₂ : ℝ) * ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) := by
          rw [← hβ₂_eq₀,
            show (q₀ : ℝ) * α₂ - (a₀ : ℝ) = (q₀ : ℝ) * (α₂ - (a₀ : ℝ) / q₀) by
              field_simp [hq₀_posR.ne'],
            abs_mul, abs_of_pos hq₀_posR, hq_eq, Nat.cast_mul]; ring
        have hQ₀_pos : 0 < (q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| := by
          linarith [show 0 ≤ X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| by positivity]
        have hlog₀_le : Real.log (q₀ : ℝ) + 1 ≤ Real.log (q : ℝ) + 1 := by
          gcongr
          exact_mod_cast (show q₀ ≤ q by rw [hq_eq]; exact Nat.le_mul_of_pos_left q₀ hg₂_pos)
        have ht1 : X * ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (-(1 / 2 : ℝ)) ≤
            5 * (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) := by
          have h1 : (q₀ : ℝ) * X ^ 2 * |β₂| ≤ (q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| := by
            rw [← hβ₂_eq₀,
              show (q₀ : ℝ) * α₂ - (a₀ : ℝ) = (q₀ : ℝ) * (α₂ - (a₀ : ℝ) / q₀) by
                field_simp [hq₀_posR.ne'],
              abs_mul, abs_of_pos hq₀_posR]; nlinarith
          have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          have hrew : X * ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) =
              (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by
            have hq_split : (q : ℝ) ^ (-(1 / 2 : ℝ)) =
                (g₂ : ℝ) ^ (-(1 / 2 : ℝ)) * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hq_eq, Nat.cast_mul, Real.mul_rpow hg₂_posR.le hq₀_posR.le]
            have hg₂_cancel : (g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.rpow_add hg₂_posR]; norm_num
            rw [← rpow_neg_half_mul_rpow_neg_half hq₀_posR hX_pos hβ₂_pos, hq_split]
            calc (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))
                = ((g₂ : ℝ) ^ (1 / 2 : ℝ) * (g₂ : ℝ) ^ (-(1 / 2 : ℝ))) *
                    ((q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by
                  rw [hg₂_cancel, one_mul]
              _ = (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((g₂ : ℝ) ^ (-(1 / 2 : ℝ)) *
                    (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := by ring
          calc X * ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (-(1 / 2 : ℝ))
              ≤ X * ((q₀ : ℝ) * X ^ 2 * |β₂|) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 hX_pos.le
            _ = (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * |β₂| ^ (-(1 / 2 : ℝ))) := hrew
            _ ≤ (g₂ : ℝ) ^ (1 / 2 : ℝ) *
                  (5 * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hq_inv_β₂ (by positivity)
            _ = 5 * (g₂ : ℝ) ^ (1 / 2 : ℝ) *
                  ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) := by ring
        have ht2 : ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (1 / 2 : ℝ) ≤
            (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ) := by
          have h1 : (q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| ≤
              (q : ℝ) + (q : ℝ) * X ^ 2 * |β₂| := by
            rw [hQ₀_rel]; exact le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast hg₂_pos)
          exact (Real.rpow_le_rpow hQ₀_pos.le h1 (by norm_num)).trans
            (le_mul_of_one_le_left (by positivity) hg₂_rpow_ge)
        calc ‖quadWeylSum α₁ α₂ X‖
            ≤ 20000 * (X * ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (-(1 / 2 : ℝ)) +
                ((q₀ : ℝ) + X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) ^ (1 / 2 : ℝ)) *
                  (Real.log (q₀ : ℝ) + 1) := hweyl
          _ ≤ 20000 *
                (6 * (g₂ : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ) + (q : ℝ) * X ^ 2 * |β₂|) ^ (1 / 2 : ℝ)) *
                (Real.log (q : ℝ) + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hlog₀_le
                (by positivity) (by positivity)
          _ = 120000 * R := by dsimp only [R]; ring
      · push Not at happrox₀
        have hX_le_R : X ≤ R := by
          have hX2 : X ^ 2 ≤ (q : ℝ) + (q : ℝ) * X ^ 2 * |β₂| := by
            have hq_β : |(q₀ : ℝ) * α₂ - a₀| = (q₀ : ℝ) * |β₂| := by
              rw [← hβ₂_eq₀, show (q₀ : ℝ) * α₂ - (a₀ : ℝ) = (q₀ : ℝ) * (α₂ - (a₀ : ℝ) / q₀) by
                field_simp [hq₀_posR.ne'], abs_mul, abs_of_pos hq₀_posR]
            have hq_prod : (q : ℝ) * X ^ 2 * |β₂| = (g₂ : ℝ) * (X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) := by
              rw [hq_eq, Nat.cast_mul, hq_β]; ring
            have h1 : X ^ 2 ≤ X ^ 2 * |(q₀ : ℝ) * α₂ - a₀| := by nlinarith
            have h2 : X ^ 2 ≤ (g₂ : ℝ) * (X ^ 2 * |(q₀ : ℝ) * α₂ - a₀|) :=
              h1.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg₂_pos))
            linarith
          have hr := Real.rpow_le_rpow (by positivity) hX2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [show (X ^ 2) ^ (1 / 2 : ℝ) = X by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX_pos.le]; norm_num] at hr
          exact hr.trans ((le_mul_of_one_le_left (by positivity) hg₂_rpow_ge).trans hhalf_le_R)
        refine (norm_quadWeylSum_le hX_pos.le).trans ?_; nlinarith
    have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
    refine (norm_sub_le _ _).trans ?_; rw [C_quadWeyl_def]; linarith

/-- Quadratic Weyl sum asymptotic for all $X \ge 0$ and $q \ge 1$:
if $a_1, a_2 \in \mathbb{Z}$, $q \ge 1$, and $|\alpha_1 - a_1/q| \le (2q)^{-1}$, then
$\bigl|f(\alpha_1, \alpha_2; X) - q^{-1} S(q, a_1, a_2)
I(\alpha_1 - a_1/q, \alpha_2 - a_2/q; X)\bigr|
\le C_{\mathrm{quadWeyl}} \gcd(a_2, q)^{1/2} (q + q X^2 |\alpha_2 - a_2/q|)^{1/2} (\log q + 1)$. -/
theorem norm_quadWeylSum_sub_approx_le {X α₁ α₂ : ℝ} (hX : 0 ≤ X) {a₁ a₂ : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hβ₁ : |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ))) :
    ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
      C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
        ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
        (Real.log (q : ℝ) + 1) := by
  rcases le_or_gt 1 X with hX1 | hX_lt1
  · exact norm_quadWeylSum_sub_approx_le_of_ge_one hX1 hq hβ₁
  · rw [quadWeylSum_of_lt_one hX_lt1, zero_sub, norm_neg, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hg₂_pos : 1 ≤ Nat.gcd a₂.natAbs q :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) (by omega)
    have hgauss : ‖quadGaussSum q a₁ a₂‖ ≤
        2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) :=
      (norm_quadGaussSum_le q hq a₁ a₂).trans
        (by gcongr; exact Nat.le_of_dvd hg₂_pos (Nat.gcd_dvd_right _ _))
    have hint : ‖quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤ 1 :=
      (norm_quadOscIntegral_le hX _ _).trans hX_lt1.le
    have hq_rpow_le_one : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
        _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hq_le_sum : (q : ℝ) ≤ (q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q| := by
      linarith [show 0 ≤ (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q| by positivity]
    have hq_rpow_le_sum :
        (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le hq_le_sum (by norm_num)
    have hlog_ge : 1 ≤ Real.log (q : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
    calc (q : ℝ)⁻¹ * ‖quadGaussSum q a₁ a₂‖ *
          ‖quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖
        ≤ ((q : ℝ)⁻¹ * (2 * (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ))) *
            1 := mul_le_mul (mul_le_mul_of_nonneg_left hgauss (by positivity)) hint
              (norm_nonneg _) (by positivity)
      _ = 2 * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [mul_one, show (q : ℝ)⁻¹ * (2 * (q : ℝ) ^ (1 / 2 : ℝ) *
              (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ)) =
            (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) * ((q : ℝ)⁻¹ * (2 * (q : ℝ) ^ (1 / 2 : ℝ))) by
              ring, inv_mul_two_rpow_half hq_pos]
          ring
      _ ≤ 2 * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (hq_rpow_le_one.trans hq_rpow_le_sum) (by positivity)
      _ ≤ C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
            (Real.log (q : ℝ) + 1) := by
          rw [C_quadWeyl_def]
          have hnonneg : 0 ≤ (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
              ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) := by positivity
          nlinarith

/-- Literal $\log q$ version of the quadratic Weyl sum asymptotic for $X \ge 0$ and $q \ge 2$:
$\bigl|f(\alpha_1, \alpha_2; X) - q^{-1} S(q, a_1, a_2)
I(\alpha_1 - a_1/q, \alpha_2 - a_2/q; X)\bigr|
\le C_{\mathrm{quadWeyl}} (1 + (\log 2)^{-1}) \gcd(a_2, q)^{1/2}
(q + q X^2 |\alpha_2 - a_2/q|)^{1/2} \log q$. -/
theorem norm_quadWeylSum_sub_approx_le_log {X α₁ α₂ : ℝ} (hX : 0 ≤ X) {a₁ a₂ : ℤ} {q : ℕ}
    (hq : 2 ≤ q) (hβ₁ : |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ))) :
    ‖quadWeylSum α₁ α₂ X -
        (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
          quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
      C_quadWeyl * (1 + (Real.log 2)⁻¹) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
        ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
        Real.log (q : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hlog_add : Real.log (q : ℝ) + 1 ≤ (1 + (Real.log 2)⁻¹) * Real.log (q : ℝ) := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log (q : ℝ) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog2, one_mul]; exact hlogq
    linarith
  have hbase := norm_quadWeylSum_sub_approx_le (α₂ := α₂) (a₂ := a₂) hX (by omega : 1 ≤ q) hβ₁
  have hcoef : 0 ≤ C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
      ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) := by
    have := C_quadWeyl_pos; positivity
  calc ‖quadWeylSum α₁ α₂ X -
          (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
            quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖
      ≤ C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
          ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
          (Real.log (q : ℝ) + 1) := hbase
    _ ≤ C_quadWeyl * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
          ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
          ((1 + (Real.log 2)⁻¹) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_add hcoef
    _ = C_quadWeyl * (1 + (Real.log 2)⁻¹) * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
          ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
          Real.log (q : ℝ) := by ring

private lemma quadWeylSum_half_odd (m : ℕ) :
    quadWeylSum (1 / 2 : ℝ) 0 ((2 * m + 1 : ℕ) : ℝ) = -1 := by
  rw [quadWeylSum_def, Nat.floor_natCast]
  have hstd_half : stdExp (1 / 2 : ℝ) = -1 := by
    rw [stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      ((Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_pi_mul_I]
  have hstd : ∀ x : ℕ, stdExp ((1 / 2 : ℝ) * (x : ℝ) + 0 * (x : ℝ) ^ 2) = (-1 : ℂ) ^ x := by
    intro x
    rw [zero_mul, add_zero, mul_comm, stdExp_nat_mul, hstd_half]
  simp_rw [hstd]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (2 * (m + 1) + 1) =
          insert (2 * m + 3) (insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1))) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ,
      show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow]
    ring

private lemma quadOscIntegral_half_odd_re (m : ℕ) :
    (quadOscIntegral (1 / 2 : ℝ) 0 ((2 * m + 1 : ℕ) : ℝ)).re = 0 := by
  rw [quadOscIntegral_def]
  have hre : (∫ u in (0 : ℝ)..((2 * m + 1 : ℕ) : ℝ),
        stdExp ((1 / 2 : ℝ) * u + 0 * u ^ 2)).re =
      ∫ u in (0 : ℝ)..((2 * m + 1 : ℕ) : ℝ), (stdExp ((1 / 2 : ℝ) * u + 0 * u ^ 2)).re := by
    have hcont : Continuous (fun u : ℝ ↦ stdExp ((1 / 2 : ℝ) * u + 0 * u ^ 2)) := by fun_prop
    exact (Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable 0 ((2 * m + 1 : ℕ) : ℝ))).symm
  rw [hre]
  have hcos : ∀ u : ℝ, (stdExp ((1 / 2 : ℝ) * u + 0 * u ^ 2)).re = Real.cos (Real.pi * u) := by
    intro u
    rw [zero_mul, add_zero, stdExp_def,
      show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ) =
        ((Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (Real.pi * u)
  simp_rw [hcos]
  have hftc : ∫ u in (0 : ℝ)..((2 * m + 1 : ℕ) : ℝ), Real.cos (Real.pi * u) =
      Real.sin (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) / Real.pi - Real.sin (Real.pi * 0) / Real.pi := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ((2 * m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / Real.pi) (Real.cos (Real.pi * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
          (Real.cos (Real.pi * u) * Real.pi) u := by
        simpa [mul_comm, id_eq] using ((hasDerivAt_id u).const_mul Real.pi).sin
      have h2 := h1.div_const Real.pi
      simpa [Real.pi_ne_zero] using h2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (Real.pi * t)).intervalIntegrable _ _)
  rw [hftc, mul_zero, Real.sin_zero, zero_div, sub_zero,
    show Real.pi * ((2 * m + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi, zero_div]

private lemma quadGaussSum_one_zero_zero : quadGaussSum 1 0 0 = 1 := by
  simp [quadGaussSum_def]

/-- Counterexample at $q = 1$, $X = 1$: the literal $\log q$ bound fails at $q = 1$ since
$\log 1 = 0$, whereas for $a_1 = a_2 = 0$, $\alpha_1 = 1/2$, $\alpha_2 = 0$, $X = 1$,
$f(1/2, 0; 1) = -1$ and $I(1/2, 0; 1) = 0$ on the real part. -/
theorem not_quadWeyl_literal_at_one :
    ¬ ∃ C > (0 : ℝ), ∀ (X : ℝ), 1 ≤ X → ∀ (a₁ a₂ : ℤ) (q : ℕ), 1 ≤ q →
      ∀ (α₁ α₂ : ℝ), |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ)) →
        ‖quadWeylSum α₁ α₂ X -
            (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
              quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
          C * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
            Real.log (q : ℝ) := by
  rintro ⟨C, _, hbound⟩
  have h1 := hbound 1 le_rfl 0 0 1 le_rfl (1 / 2) 0
    (by simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, mul_one]; norm_num)
  simp only [Nat.cast_one, Real.log_one, mul_zero, Int.cast_zero, zero_div, sub_zero] at h1
  have hre : ‖quadWeylSum (1 / 2 : ℝ) 0 1 -
      1⁻¹ * quadGaussSum 1 0 0 * quadOscIntegral (1 / 2 : ℝ) 0 1‖ ≥ 1 := by
    have hval := quadWeylSum_half_odd 0
    have hint := quadOscIntegral_half_odd_re 0
    simp only [mul_zero, zero_add, Nat.cast_one] at hval hint
    rw [hval, quadGaussSum_one_zero_zero, inv_one, one_mul, one_mul]
    have hre_norm : |(-1 - quadOscIntegral (1 / 2 : ℝ) 0 1).re| ≤
        ‖-1 - quadOscIntegral (1 / 2 : ℝ) 0 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re, hint, sub_zero, abs_neg,
      abs_one] at hre_norm
    exact hre_norm
  linarith

/-- Eventual counterexample at $q = 1$: the literal $\log q$ bound fails even for arbitrarily
large $X$, taking $q = 1$, $a_1 = a_2 = 0$, $\alpha_1 = 1/2$, $\alpha_2 = 0$, and odd integer
$X = 2m + 1 \ge X_0$. -/
theorem not_eventually_quadWeyl_literal_at_one :
    ¬ ∃ C > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a₁ a₂ : ℤ) (q : ℕ), 1 ≤ q →
      ∀ (α₁ α₂ : ℝ), |α₁ - (a₁ : ℝ) / q| ≤ 1 / (2 * (q : ℝ)) →
        ‖quadWeylSum α₁ α₂ X -
            (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ *
              quadOscIntegral (α₁ - (a₁ : ℝ) / q) (α₂ - (a₂ : ℝ) / q) X‖ ≤
          C * (Nat.gcd a₂.natAbs q : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) + (q : ℝ) * X ^ 2 * |α₂ - (a₂ : ℝ) / q|) ^ (1 / 2 : ℝ) *
            Real.log (q : ℝ) := by
  rintro ⟨C, _, X₀, hbound⟩
  let m : ℕ := ⌊max 1 X₀⌋₊ + 1
  let X : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  have hX_ge : X ≥ X₀ := by
    have hm_gt : max 1 X₀ < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (max 1 X₀)
    have h2m : (m : ℝ) ≤ X := by dsimp only [X]; push_cast; linarith
    exact (le_max_right 1 X₀).trans (hm_gt.le.trans h2m)
  have h1 := hbound X hX_ge 0 0 1 le_rfl (1 / 2) 0
    (by simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, mul_one]; norm_num)
  simp only [Nat.cast_one, Real.log_one, mul_zero, Int.cast_zero, zero_div, sub_zero] at h1
  have hre : ‖quadWeylSum (1 / 2 : ℝ) 0 X -
      1⁻¹ * quadGaussSum 1 0 0 * quadOscIntegral (1 / 2 : ℝ) 0 X‖ ≥ 1 := by
    dsimp only [X]
    rw [quadWeylSum_half_odd m, quadGaussSum_one_zero_zero, inv_one, one_mul, one_mul]
    have hre_norm : |(-1 - quadOscIntegral (1 / 2 : ℝ) 0 ((2 * m + 1 : ℕ) : ℝ)).re| ≤
        ‖-1 - quadOscIntegral (1 / 2 : ℝ) 0 ((2 * m + 1 : ℕ) : ℝ)‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re, quadOscIntegral_half_odd_re m,
      sub_zero, abs_neg, abs_one] at hre_norm
    exact hre_norm
  linarith

end Papers.arxiv_2409_16795
