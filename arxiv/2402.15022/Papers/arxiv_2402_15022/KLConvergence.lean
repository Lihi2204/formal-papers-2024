module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yassine Nabou and Ion Necoara, "Moving higher-order Taylor approximations method for smooth
constrained minimization problems", arXiv:2402.15022, https://arxiv.org/abs/2402.15022.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2402_15022.KLLyapunov

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kurdyka–Łojasiewicz Global Convergence and Rates for MTA (Section 4.3)

Formalizes the abstract KL-descent convergence core of Theorem 4.9, its
unconstrained (`m = 0`) end-to-end specialization on problem data, and Remark 4.10 (`p = q = 1`) in
Section 4.3 of Yassine Nabou and Ion Necoara, *Moving higher-order Taylor
approximations method for smooth constrained minimization problems* (`arXiv:2402.15022`,
`ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.mtaKLGamma`, `Papers.arxiv_2402_15022.mtaKLGamma_def`,
  `Papers.arxiv_2402_15022.mtaKLGamma_apply`, `Papers.arxiv_2402_15022.mtaKLGamma_pos`
- `Papers.arxiv_2402_15022.mta_kl_global_convergence` (abstract KL-descent core for
  Theorem 4.9(1))
- `Papers.arxiv_2402_15022.mta_kl_lojasiewicz_rates` (abstract KL-descent rate trichotomy core
  for Theorem 4.9(2)(a)–(c))
- `Papers.arxiv_2402_15022.mta_kl_convergence_of_subdiffKL_unconstrained`,
  `Papers.arxiv_2402_15022.mta_kl_lojasiewicz_of_subdiffKL_unconstrained` (end-to-end Theorem 4.9
  on unconstrained `m = 0` problem data using `mta_primalLagrangian_descent_ascent`,
  `mtaLyapunov_tendsto_of_bounded_below`,
  `exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained`, and
  `SatisfiesKLOnCompact.of_hasLocalSubdiffKLAt`)
- `Papers.arxiv_2402_15022.mta_kl_lojasiewicz_rates_order_one` (Remark 4.10, `p = q = 1`)
- `Papers.arxiv_2402_15022.counterexample_theorem4_9_diameter_two`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Theorem 4.9(1) (`\label{th:kl}`, lines 832–906, `p ≤ q`): `mtaKLGamma`,
  `mta_kl_global_convergence`, `mta_kl_convergence_of_subdiffKL_unconstrained` (`m = 0`).
  (For the symmetric `q ≤ p` case at lines 833 and 874, see
  `Papers/arxiv_2402_15022/KLConvergenceSymm.lean`.)
- Theorem 4.9(2) (`\label{th:kl}`, lines 849–870 and 907–943, `p ≤ q`):
  `mta_kl_lojasiewicz_rates`, `mta_kl_lojasiewicz_of_subdiffKL_unconstrained` (`m = 0`).
- Remark 4.10 (lines 946–948): `mta_kl_lojasiewicz_rates_order_one` (for `p = q = 1`; for the
  counterexample to the literal KL-closure remark on line 947, see
  `Papers/arxiv_2402_15022/Remark410Counterexample.lean`).
- Omitted under Case-2 policy: constrained `m ≥ 1` end-to-end Theorem 4.9, whose
  proof (lines 884 and 913) strictly depends on the refuted constrained `m ≥ 1` Lemma 4.8
  (`\label{lem:5}`, disproved in `Papers.arxiv_2402_15022.disproof_lemma4_8` in
  `KLLyapunov.lean`).

## Formalization Notes

In Theorem 4.9 (`\label{th:kl}`, lines 833, 884, 913, 919):
1. Boundedness `‖x_k‖ ≤ D` gives `‖x_k - x_{k-1}‖ ≤ 2 * D`, so the `q - p` diameter factor is
   `(2 * D) ^ (q - p)` rather than `D ^ (q - p)` (`counterexample_theorem4_9_diameter_two`).
2. The geometric rate in Theorem 4.9(2)(b) telescopes across `k - (1 + k₁)` steps from `S k₁`
   when `S k₁ ≤ 1` (reducing to `S 0` when `S` is nonincreasing from `0` with `S 0 ≤ 1`).
3. End-to-end Theorem 4.9 is restricted to unconstrained problems (`m = 0`), because constrained
   (`m ≥ 1`) Lemma 4.8 is disproved under all standing and local hypotheses
   (`disproof_lemma4_8` in `KLLyapunov.lean`; see `README.md#formalization-notes`).
-/

public section

open Filter Set Topology Finset
open scoped BigOperators

namespace Papers.arxiv_2402_15022

/-! ### 1. Theorem 4.9 Constant and Elementary Helpers -/

section ConstantsAndHelpers

/-- Constant `Γ` in Theorem 4.9 (lines 833 and 919, with the `(2 * D) ^ (q - p)` diameter
factor): `(B₁ + η₁ + B₂ * (2 * D) ^ (q - p)) ^ ((p + 1) / p) * (2 * (p + 1)! / (M_p - L_p))`. -/
noncomputable def mtaKLGamma (p q : ℕ) (L_p M_p B₁ B₂ η₁ D : ℝ) : ℝ :=
  (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
    (2 * ((p + 1).factorial : ℝ) / (M_p - L_p))

theorem mtaKLGamma_def (p q : ℕ) (L_p M_p B₁ B₂ η₁ D : ℝ) :
    mtaKLGamma p q L_p M_p B₁ B₂ η₁ D =
      (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) := by rfl

@[simp, grind =]
theorem mtaKLGamma_apply (p q : ℕ) (L_p M_p B₁ B₂ η₁ D : ℝ) :
    mtaKLGamma p q L_p M_p B₁ B₂ η₁ D =
      (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) := by rfl

theorem mtaKLGamma_pos {p q : ℕ} {L_p M_p B₁ B₂ η₁ D : ℝ} (hMp : L_p < M_p)
    (hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) :
    0 < mtaKLGamma p q L_p M_p B₁ B₂ η₁ D :=
  mul_pos (Real.rpow_pos_of_pos hB_pos _) (div_pos (by positivity) (sub_pos.mpr hMp))

private lemma geom_weighted_am_gm {a b : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ ((1 : ℝ) / ((p : ℝ) + 1)) * b ^ ((p : ℝ) / ((p : ℝ) + 1)) ≤
      (1 / ((p : ℝ) + 1)) * a + ((p : ℝ) / ((p : ℝ) + 1)) * b := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hw_sum : 1 / ((p : ℝ) + 1) + (p : ℝ) / ((p : ℝ) + 1) = 1 := by
    rw [← add_div, add_comm, div_self hp1_pos.ne']
  exact Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) ha hb hw_sum

private lemma sum_Ico_sub_succ_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction m with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n), ih]; ring

private lemma sum_Ico_shift_bot (g : ℕ → ℝ) (k m : ℕ) :
    ∑ t ∈ Finset.Ico k (k + m + 1), g t = g k + ∑ t ∈ Finset.Ico k (k + m), g (t + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega : k ≤ k + m + 1), ih,
      show k + (m + 1) = (k + m) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega : k ≤ k + m)]
    ring

private lemma sum_Ico_sub_vec {E : Type*} [AddCommGroup E] (x : ℕ → E) {a b : ℕ}
    (hab : a ≤ b) : ∑ j ∈ Finset.Ico a b, (x (j + 1) - x j) = x b - x a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction m with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n), ih]; abel

private lemma sum_range_sub_vec {E : Type*} [AddCommGroup E] (x : ℕ → E) (n : ℕ) :
    ∑ j ∈ Finset.range n, (x (j + 1) - x j) = x n - x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

private lemma antitone_of_succ_le_ge (f : ℕ → ℝ) {k₀ : ℕ}
    (hf : ∀ k ≥ k₀, f (k + 1) ≤ f k) {a b : ℕ} (ha : k₀ ≤ a) (hab : a ≤ b) :
    f b ≤ f a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc]; exact (hf (a + m) (by omega)).trans ih

private lemma isDesingularizingOn_rpow_one_sub {η ν : ℝ} (hη : 0 < η)
    (hν : ν ∈ Set.Ico (0 : ℝ) 1) :
    TauCeti.IsDesingularizingOn η (fun s : ℝ ↦ s ^ (1 - ν)) := by
  have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν.2
  have h1ν_le : 1 - ν ≤ 1 := by linarith [hν.1]
  refine ⟨hη, Real.zero_rpow h1ν_pos.ne',
    (Real.continuous_rpow_const h1ν_pos.le).continuousOn,
    (Real.concaveOn_rpow h1ν_pos.le h1ν_le).subset Set.Ico_subset_Ici_self (convex_Ico 0 η),
    fun r hr ↦ ?_⟩
  have hd := Real.hasDerivAt_rpow_const (x := r) (p := 1 - ν) (Or.inl hr.1.ne')
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos h1ν_pos (Real.rpow_pos_of_pos hr.1 _)⟩

private lemma deriv_rpow_one_sub_eq {c ν r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ ↦ c * s ^ (1 - ν)) r = c * (1 - ν) * r ^ (-ν) := by
  have hd := (Real.hasDerivAt_rpow_const (x := r) (p := 1 - ν) (Or.inl hr.ne')).const_mul c
  rw [hd.deriv, show 1 - ν - 1 = -ν by ring, mul_assoc]

private lemma deriv_rpow_one_sub_one {ν r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ ↦ s ^ (1 - ν)) r = (1 - ν) * r ^ (-ν) := by
  have heq : (fun s : ℝ ↦ s ^ (1 - ν)) = (fun s : ℝ ↦ (1 : ℝ) * s ^ (1 - ν)) := by
    ext s; ring
  rw [heq, deriv_rpow_one_sub_eq hr, one_mul]

private lemma le_mul_of_rpow_le_mul_sub {θ Γ x y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hΓ : 0 < Γ) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hstep : x ^ θ ≤ Γ * (y - x)) :
    x ≤ (Γ ^ (1 / θ) / (1 + Γ ^ (1 / θ))) * y := by
  set a : ℝ := Γ ^ (1 / θ)
  set r : ℝ := a / (1 + a)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hΓ _
  have h1a_pos : 0 < 1 + a := by linarith
  have hr_nn : 0 ≤ r := div_nonneg ha_pos.le h1a_pos.le
  have ha_pow : a ^ θ = Γ := by
    dsimp [a]; rw [← Real.rpow_mul hΓ.le, one_div_mul_cancel hθ0.ne', Real.rpow_one]
  have hr_pow : r ^ θ = Γ * (1 + a) ^ (-θ) := by
    dsimp [r]; rw [Real.div_rpow ha_pos.le h1a_pos.le, ha_pow, Real.rpow_neg h1a_pos.le,
      div_eq_mul_inv]
  have hinv_le : (1 + a)⁻¹ ≤ (1 + a) ^ (-θ) := by
    rw [← Real.rpow_neg_one (1 + a)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hkey : Γ ≤ r ^ θ + Γ * r := by
    rw [hr_pow]
    have hsum : (1 + a)⁻¹ + r = 1 := by dsimp [r]; field_simp [h1a_pos.ne']
    nlinarith
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact mul_nonneg hr_nn (hx0.trans hxy)
  · have hy_pos : 0 < y := hx_pos.trans_le hxy
    by_contra hlt; push Not at hlt
    have hry_nn : 0 ≤ r * y := mul_nonneg hr_nn hy_pos.le
    have hpow_lt : (r * y) ^ θ < x ^ θ := Real.rpow_lt_rpow hry_nn hlt hθ0
    rw [Real.mul_rpow hr_nn hy_pos.le] at hpow_lt
    have hy_le : y ≤ y ^ θ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hθ1
    have h1 : r ^ θ * y ≤ r ^ θ * y ^ θ :=
      mul_le_mul_of_nonneg_left hy_le (Real.rpow_nonneg hr_nn θ)
    have h2 : Γ * (y - x) < Γ * (y - r * y) := by nlinarith
    have h3 : (r ^ θ + Γ * r) * y < Γ * y := by linarith
    linarith [lt_of_mul_lt_mul_right h3 hy_pos.le]

end ConstantsAndHelpers

/-! ### 2. Theorem 4.9: Global Convergence and Łojasiewicz Rate Trichotomy -/

section Theorem49

variable {E : Type*} [NormedAddCommGroup E]

private lemma mta_kl_anti {x : ℕ → E} {S : ℕ → ℝ} {p : ℕ} {L_p M_p : ℝ} (hMp : L_p < M_p)
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    {k : ℕ} (hk : 1 ≤ k) : S (k + 1) ≤ S k := by
  have hMp_pos : 0 < M_p - L_p := sub_pos.mpr hMp
  have hnn : 0 ≤ ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) := by positivity
  linarith [hdesc k hk]

private lemma mta_kl_desc_left {x : ℕ → E} {S : ℕ → ℝ} {p : ℕ} {L_p M_p : ℝ} (hMp : L_p < M_p)
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖x (k + 1) - x k‖ ^ (p + 1) ≤
      (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S k - S (k + 1)) := by
  have hMp_pos : 0 < M_p - L_p := sub_pos.mpr hMp
  have hnn : 0 ≤ ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      ‖x k - x (k - 1)‖ ^ (p + 1) := by positivity
  have h1 : ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      ‖x (k + 1) - x k‖ ^ (p + 1) ≤ S k - S (k + 1) := by linarith [hdesc k hk]
  have hc_pos : 0 < (2 * ((p + 1).factorial : ℝ)) / (M_p - L_p) := by positivity
  calc ‖x (k + 1) - x k‖ ^ (p + 1)
      = ((2 * ((p + 1).factorial : ℝ)) / (M_p - L_p)) *
          (((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) * ‖x (k + 1) - x k‖ ^ (p + 1)) := by
        field_simp [hMp_pos.ne']
    _ ≤ (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S k - S (k + 1)) :=
        mul_le_mul_of_nonneg_left h1 hc_pos.le

private lemma mta_kl_desc_right {x : ℕ → E} {S : ℕ → ℝ} {p : ℕ} {L_p M_p : ℝ} (hMp : L_p < M_p)
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖x k - x (k - 1)‖ ^ (p + 1) ≤
      (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S k - S (k + 1)) := by
  have hMp_pos : 0 < M_p - L_p := sub_pos.mpr hMp
  have hnn : 0 ≤ ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      ‖x (k + 1) - x k‖ ^ (p + 1) := by positivity
  have h1 : ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
      ‖x k - x (k - 1)‖ ^ (p + 1) ≤ S k - S (k + 1) := by linarith [hdesc k hk]
  have hc_pos : 0 < (2 * ((p + 1).factorial : ℝ)) / (M_p - L_p) := by positivity
  calc ‖x k - x (k - 1)‖ ^ (p + 1)
      = ((2 * ((p + 1).factorial : ℝ)) / (M_p - L_p)) *
          (((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) * ‖x k - x (k - 1)‖ ^ (p + 1)) := by
        field_simp [hMp_pos.ne']
    _ ≤ (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S k - S (k + 1)) :=
        mul_le_mul_of_nonneg_left h1 hc_pos.le

private lemma mta_kl_grad_bound {x : ℕ → E} {G_norm : ℕ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    {B₁ B₂ η₁ D : ℝ} {k₁ : ℕ} (hB₂_nn : 0 ≤ B₂) (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D)
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    {k : ℕ} (hk : k₁ ≤ k) :
    G_norm k ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) * ‖x k - x (k - 1)‖ ^ p := by
  have hgk := hgrad k hk
  rw [min_eq_left hpq] at hgk
  have hzpow : (2 * D) ^ ((q : ℤ) - (p : ℤ)) = (2 * D) ^ (q - p) := by
    rw [← Nat.cast_sub hpq, zpow_natCast]
  have hpow_q : ‖x k - x (k - 1)‖ ^ q ≤ (2 * D) ^ (q - p) * ‖x k - x (k - 1)‖ ^ p := by
    conv_lhs => rw [show q = (q - p) + p by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD k hk) (q - p))
      (pow_nonneg (norm_nonneg _) p)
  rw [hzpow]
  nlinarith [mul_le_mul_of_nonneg_left hpow_q hB₂_nn]

private lemma mta_kl_global_convergence_core [CompleteSpace E] {x : ℕ → E} {S G_norm : ℕ → ℝ}
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) {L_p M_p B₁ B₂ η₁ D η_kl : ℝ} {κ : ℝ → ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hMp : L_p < M_p)
    (hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) (hB₂_nn : 0 ≤ B₂)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D) (hS_nn : ∀ k ≥ 1, 0 ≤ S k)
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hκ : TauCeti.IsDesingularizingOn η_kl κ) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv κ (S k) * G_norm k) :
    ∃ xStar : E, ∃ ρ > (0 : ℝ),
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ k ≥ k₁, ‖x k - xStar‖ ≤ ρ * max (κ (S k)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1)))) ∧
      (∀ k ≥ k₁ + 1,
        ‖x k - xStar‖ ≤ ρ * max (κ (S k)) (S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)))) := by
  let K_tot := B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))
  let T := (2 * K_tot * (p.factorial : ℝ)) / (M_p - L_p)
  let A_p := 2 * ((p + 1).factorial : ℝ) / (M_p - L_p)
  let ρ := 2 * max (((p : ℝ) + 1) * T) ((p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1)))
  have hMp_pos : 0 < M_p - L_p := sub_pos.mpr hMp
  have hAp_pos : 0 < A_p := div_pos (by positivity) hMp_pos
  have hT_pos : 0 < T := div_pos (by positivity) hMp_pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hρ_pos : 0 < ρ := by
    have h1 : 0 < ((p : ℝ) + 1) * T := mul_pos hp1_pos hT_pos
    dsimp [ρ]; exact mul_pos two_pos (lt_of_lt_of_le h1 (le_max_left _ _))
  have hTA_eq : T * ((p : ℝ) + 1) = K_tot * A_p := by
    dsimp [T, A_p]
    rw [Nat.factorial_succ, Nat.cast_mul, show ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 by push_cast; ring]
    ring
  have hstep_amgm : ∀ k ≥ k₁,
      ‖x (k + 1) - x k‖ ≤ T * (κ (S k) - κ (S (k + 1))) +
        ((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ := by
    intro k hk
    have hk_ge1 : 1 ≤ k := hk₁.trans hk
    have hSk_nn : 0 ≤ S k := hS_nn k hk_ge1
    have hSk1_nn : 0 ≤ S (k + 1) := hS_nn (k + 1) (by omega)
    have hSk_anti : S (k + 1) ≤ S k := mta_kl_anti hMp hdesc hk_ge1
    rcases eq_or_lt_of_le hSk_nn with hSk0 | hSk_pos
    · have hSk1_0 : S (k + 1) = 0 := le_antisymm (by linarith) hSk1_nn
      have hpow0 : ‖x (k + 1) - x k‖ ^ (p + 1) = 0 := le_antisymm
        ((mta_kl_desc_left hMp hdesc hk_ge1).trans (by rw [← hSk0, hSk1_0, sub_zero, mul_zero]))
        (pow_nonneg (norm_nonneg _) _)
      rw [eq_zero_of_pow_eq_zero hpow0, ← hSk0, hSk1_0, sub_self, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (norm_nonneg _)
    · have hSk_mem : S k ∈ Set.Ioo 0 η_kl := ⟨hSk_pos, hS_lt k hk⟩
      have hd_pos : 0 < deriv κ (S k) := hκ.deriv_pos hSk_mem
      have hkl_k : 1 ≤ deriv κ (S k) * G_norm k := hkl k hk hSk_pos
      have hG_pos : 0 < G_norm k := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonneg_of_nonpos hd_pos.le hle]
      have hconc : deriv κ (S k) * (S k - S (k + 1)) ≤ κ (S k) - κ (S (k + 1)) :=
        hκ.mul_sub_le_sub hSk1_nn hSk_anti (hS_lt k hk) hSk_pos
      have hκ_sub_nn : 0 ≤ κ (S k) - κ (S (k + 1)) :=
        (mul_nonneg hd_pos.le (sub_nonneg.2 hSk_anti)).trans hconc
      have hGk_le : G_norm k ≤ K_tot * ‖x k - x (k - 1)‖ ^ p :=
        mta_kl_grad_bound hpq hB₂_nn hD hgrad hk
      have hpow_le : ‖x (k + 1) - x k‖ ^ (p + 1) ≤
          (T * ((p : ℝ) + 1) * (κ (S k) - κ (S (k + 1)))) * ‖x k - x (k - 1)‖ ^ p := by
        calc ‖x (k + 1) - x k‖ ^ (p + 1)
            ≤ ‖x (k + 1) - x k‖ ^ (p + 1) * (deriv κ (S k) * G_norm k) :=
              le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) hkl_k
          _ ≤ (A_p * (S k - S (k + 1))) * (deriv κ (S k) * G_norm k) :=
              mul_le_mul_of_nonneg_right (mta_kl_desc_left hMp hdesc hk_ge1)
                (mul_nonneg hd_pos.le hG_pos.le)
          _ = A_p * (deriv κ (S k) * (S k - S (k + 1))) * G_norm k := by ring
          _ ≤ A_p * (κ (S k) - κ (S (k + 1))) * G_norm k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconc hAp_pos.le) hG_pos.le
          _ ≤ A_p * (κ (S k) - κ (S (k + 1))) * (K_tot * ‖x k - x (k - 1)‖ ^ p) :=
              mul_le_mul_of_nonneg_left hGk_le (mul_nonneg hAp_pos.le hκ_sub_nn)
          _ = (T * ((p : ℝ) + 1) * (κ (S k) - κ (S (k + 1)))) * ‖x k - x (k - 1)‖ ^ p := by
              rw [hTA_eq]; ring
      set a : ℝ := T * ((p : ℝ) + 1) * (κ (S k) - κ (S (k + 1)))
      have ha_nn : 0 ≤ a := by
        dsimp [a]; exact mul_nonneg (mul_nonneg hT_pos.le hp1_pos.le) hκ_sub_nn
      have hroot := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le
        (by positivity : 0 ≤ (1 : ℝ) / ((p : ℝ) + 1))
      have hlhs_rpow : (‖x (k + 1) - x k‖ ^ (p + 1)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) =
          ‖x (k + 1) - x k‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_add, Nat.cast_one,
          mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
      have hrhs_rpow : (a * ‖x k - x (k - 1)‖ ^ p) ^ ((1 : ℝ) / ((p : ℝ) + 1)) =
          a ^ ((1 : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
        rw [Real.mul_rpow ha_nn (pow_nonneg (norm_nonneg _) _), ← Real.rpow_natCast _ p,
          ← Real.rpow_mul (norm_nonneg _), mul_one_div]
      rw [hlhs_rpow, hrhs_rpow] at hroot
      have hamgm := geom_weighted_am_gm (p := p) ha_nn (norm_nonneg (x k - x (k - 1)))
      have halg : (1 / ((p : ℝ) + 1)) * a + ((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ =
          T * (κ (S k) - κ (S (k + 1))) + ((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ := by
        dsimp [a]; field_simp [hp1_pos.ne']
      exact hroot.trans (hamgm.trans_eq halg)
  have hsum_ico_bound : ∀ k N : ℕ, k₁ ≤ k → k ≤ N →
      ∑ t ∈ Finset.Ico k N, ‖x (t + 1) - x t‖ ≤
        ((p : ℝ) + 1) * T * κ (S k) + (p : ℝ) * ‖x k - x (k - 1)‖ := by
    intro k N hk hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty]
      have hSk_mem : S k ∈ Set.Ico 0 η_kl := ⟨hS_nn k (hk₁.trans hk), hS_lt k hk⟩
      exact add_nonneg (mul_nonneg (mul_nonneg hp1_pos.le hT_pos.le) (hκ.nonneg hSk_mem))
        (mul_nonneg (Nat.cast_nonneg p) (norm_nonneg _))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hN_eq : N = k + m + 1 := by omega
      have hsum1 : ∑ t ∈ Finset.Ico k N, ‖x (t + 1) - x t‖ ≤
          ∑ t ∈ Finset.Ico k N, (T * (κ (S t) - κ (S (t + 1))) +
            ((p : ℝ) / ((p : ℝ) + 1)) * ‖x t - x (t - 1)‖) :=
        Finset.sum_le_sum fun t ht ↦ hstep_amgm t (hk.trans (Finset.mem_Ico.1 ht).1)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_Ico_sub_succ_real (fun t ↦ κ (S t)) hle, hN_eq,
        sum_Ico_shift_bot (fun t ↦ ‖x t - x (t - 1)‖) k m] at hsum1
      simp only [Nat.add_sub_cancel] at hsum1
      have hle_sum : ∑ t ∈ Finset.Ico k (k + m), ‖x (t + 1) - x t‖ ≤
          ∑ t ∈ Finset.Ico k (k + m + 1), ‖x (t + 1) - x t‖ := by
        rw [Finset.sum_Ico_succ_top (by omega : k ≤ k + m)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      have hSN_mem : S (k + m + 1) ∈ Set.Ico 0 η_kl :=
        ⟨hS_nn _ (by omega), lt_of_le_of_lt (antitone_of_succ_le_ge S
          (fun j hj ↦ mta_kl_anti hMp hdesc hj) (hk₁.trans hk) (by omega)) (hS_lt k hk)⟩
      have hκSN : 0 ≤ κ (S (k + m + 1)) := hκ.nonneg hSN_mem
      set S_sum := ∑ t ∈ Finset.Ico k (k + m + 1), ‖x (t + 1) - x t‖
      have hκ_sub : T * (κ (S k) - κ (S (k + m + 1))) ≤ T * κ (S k) := by nlinarith
      have hmul_p : ((p : ℝ) / ((p : ℝ) + 1)) *
            (‖x k - x (k - 1)‖ + ∑ t ∈ Finset.Ico k (k + m), ‖x (t + 1) - x t‖) ≤
          ((p : ℝ) / ((p : ℝ) + 1)) * (‖x k - x (k - 1)‖ + S_sum) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hle_sum) (by positivity)
      have hineq : S_sum ≤ T * κ (S k) +
          ((p : ℝ) / ((p : ℝ) + 1)) * (‖x k - x (k - 1)‖ + S_sum) := by
        dsimp [S_sum]; linarith
      have hdiv : (1 / ((p : ℝ) + 1)) * S_sum ≤ T * κ (S k) +
          ((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ := by
        have hsum_w : (1 / ((p : ℝ) + 1)) * S_sum + ((p : ℝ) / ((p : ℝ) + 1)) * S_sum = S_sum := by
          rw [← add_mul, ← add_div, add_comm, div_self hp1_pos.ne', one_mul]
        have hadd : T * κ (S k) + ((p : ℝ) / ((p : ℝ) + 1)) * (‖x k - x (k - 1)‖ + S_sum) =
            T * κ (S k) + ((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖ +
              ((p : ℝ) / ((p : ℝ) + 1)) * S_sum := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hp1_pos.le
      rw [← mul_assoc, mul_one_div_cancel hp1_pos.ne', one_mul, mul_add, ← mul_assoc] at hmul
      have halg : ((p : ℝ) + 1) * (((p : ℝ) / ((p : ℝ) + 1)) * ‖x k - x (k - 1)‖) =
          (p : ℝ) * ‖x k - x (k - 1)‖ := by
        field_simp [hp1_pos.ne']
      rw [halg] at hmul
      dsimp [S_sum] at hmul; rw [hN_eq]; exact hmul
  have hsum_tail : Summable (fun j ↦ ‖x (k₁ + j + 1) - x (k₁ + j)‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (c := ((p : ℝ) + 1) * T * κ (S k₁) + (p : ℝ) * ‖x k₁ - x (k₁ - 1)‖) fun n ↦ ?_
    have hshift : ∑ j ∈ Finset.range n, ‖x (k₁ + j + 1) - x (k₁ + j)‖ =
        ∑ t ∈ Finset.Ico k₁ (k₁ + n), ‖x (t + 1) - x t‖ := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc,
          Finset.sum_Ico_succ_top (Nat.le_add_right k₁ m), ih]
    rw [hshift]
    exact hsum_ico_bound k₁ (k₁ + n) le_rfl (Nat.le_add_right k₁ n)
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    (summable_nat_add_iff k₁).mp (by simpa [Nat.add_comm, Nat.add_assoc] using hsum_tail)
  let xStar : E := x 0 + ∑' k, (x (k + 1) - x k)
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    (tendsto_const_nhds.add hsum.of_norm.hasSum.tendsto_sum_nat).congr fun n ↦ by
      rw [sum_range_sub_vec x n, add_sub_cancel]
  have htail_norm : ∀ k ≥ k₁,
      ‖x k - xStar‖ ≤ ((p : ℝ) + 1) * T * κ (S k) + (p : ℝ) * ‖x k - x (k - 1)‖ := by
    intro k hk
    have hlim_dist : Tendsto (fun N ↦ ‖x N - x k‖) atTop (𝓝 ‖x k - xStar‖) := by
      rw [norm_sub_rev]; exact (hx_lim.sub_const (x k)).norm
    refine le_of_tendsto hlim_dist (eventually_atTop.2 ⟨k, fun N hN ↦ ?_⟩)
    exact (le_of_eq_of_le (by rw [← sum_Ico_sub_vec x hN]) (norm_sum_le _ _)).trans
      (hsum_ico_bound k N hk hN)
  have hstep_S : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤
      A_p ^ ((1 : ℝ) / ((p : ℝ) + 1)) * S k ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
    intro k hk
    have h1 : ‖x k - x (k - 1)‖ ^ (p + 1) ≤ A_p * S k :=
      (mta_kl_desc_right hMp hdesc (hk₁.trans hk)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hS_nn (k + 1) (by omega)]) hAp_pos.le)
    have h2 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h1
      (by positivity : 0 ≤ (1 : ℝ) / ((p : ℝ) + 1))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hp1_pos.ne', Real.rpow_one,
      Real.mul_rpow hAp_pos.le (hS_nn k (hk₁.trans hk))] at h2
  have hbound1 : ∀ k ≥ k₁,
      ‖x k - xStar‖ ≤ ρ * max (κ (S k)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1))) := by
    intro k hk
    set Mmax := max (κ (S k)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1)))
    have hM_nn : 0 ≤ Mmax := le_max_of_le_right (Real.rpow_nonneg (hS_nn k (hk₁.trans hk)) _)
    have hc1 : ((p : ℝ) + 1) * T ≤ ρ / 2 := by
      dsimp [ρ]; linarith [le_max_left (((p : ℝ) + 1) * T)
        ((p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1)))]
    have hc2 : (p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤ ρ / 2 := by
      dsimp [ρ]; linarith [le_max_right (((p : ℝ) + 1) * T)
        ((p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1)))]
    have h1 : ((p : ℝ) + 1) * T * κ (S k) ≤ (ρ / 2) * Mmax :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hp1_pos.le hT_pos.le)).trans
        (mul_le_mul_of_nonneg_right hc1 hM_nn)
    have h2 : (p : ℝ) * ‖x k - x (k - 1)‖ ≤ (ρ / 2) * Mmax := by
      calc (p : ℝ) * ‖x k - x (k - 1)‖
          ≤ ((p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1))) * S k ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
            linarith [mul_le_mul_of_nonneg_left (hstep_S k hk) (Nat.cast_nonneg p)]
        _ ≤ ((p : ℝ) * A_p ^ ((1 : ℝ) / ((p : ℝ) + 1))) * Mmax :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
        _ ≤ (ρ / 2) * Mmax := mul_le_mul_of_nonneg_right hc2 hM_nn
    linarith [htail_norm k hk]
  have hbound2 : ∀ k ≥ k₁ + 1,
      ‖x k - xStar‖ ≤ ρ * max (κ (S k)) (S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1))) := by
    intro k hk
    have hS_le : S k ≤ S (k - 1) := by
      have h := mta_kl_anti hMp hdesc (by omega : 1 ≤ k - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact (hbound1 k (by omega)).trans (mul_le_mul_of_nonneg_left
      (max_le_max_left _ (Real.rpow_le_rpow (hS_nn k (by omega)) hS_le (by positivity))) hρ_pos.le)
  exact ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hbound1, hbound2⟩

/-- **Theorem 4.9(1)** (`\label{th:kl}`, lines 836–906): global Cauchy summability, full-sequence
convergence, and both desingularizing error bounds (line 843 with `S k` for `k ≥ k₁`, and
`\label{eq:rt_kl}` on line 905 with `S (k - 1)` for `k ≥ k₁ + 1`). -/
theorem mta_kl_global_convergence [CompleteSpace E] {x : ℕ → E} {S G_norm : ℕ → ℝ} {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L_p M_p B₁ B₂ η₁ D η_kl : ℝ} {κ : ℝ → ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hMp : L_p < M_p)
    (hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) (hB₂_nn : 0 ≤ B₂)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D) (hS_nn : ∀ k ≥ 1, 0 ≤ S k)
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hκ : TauCeti.IsDesingularizingOn η_kl κ) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv κ (S k) * G_norm k) :
    ∃ xStar : E,
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∃ ρ₁ > (0 : ℝ), ∀ k ≥ k₁,
        ‖x k - xStar‖ ≤ ρ₁ * max (κ (S k)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1)))) ∧
      (∃ ρ₂ > (0 : ℝ), ∀ k ≥ k₁ + 1,
        ‖x k - xStar‖ ≤ ρ₂ * max (κ (S k)) (S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)))) := by
  obtain ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hb1, hb2⟩ :=
    mta_kl_global_convergence_core hp hpq hk₁ hMp hB_pos hB₂_nn hD hS_nn hdesc hgrad hκ hS_lt hkl
  exact ⟨xStar, hsum, hx_lim, ⟨ρ, hρ_pos, hb1⟩, ⟨ρ, hρ_pos, hb2⟩⟩

private lemma kl_rpow_step_aux {x : ℕ → E} {S G_norm : ℕ → ℝ} {p q : ℕ} (hp : 1 ≤ p)
    (hpq : p ≤ q) {B₁ B₂ η₁ D ν : ℝ} {k₁ : ℕ}
    (hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ)))
    (hB₂_nn : 0 ≤ B₂) (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D)
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hν : ν ∈ Set.Ico (0 : ℝ) 1)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * G_norm k)
    {k : ℕ} (hk : k₁ ≤ k) (hSk_pos : 0 < S k) :
    S k ^ (ν * ((p : ℝ) + 1) / (p : ℝ)) ≤
      (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        ‖x k - x (k - 1)‖ ^ (p + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν.2
  have h1ν_le : 1 - ν ≤ 1 := by linarith [hν.1]
  have hkl_k := hkl k hk hSk_pos
  rw [deriv_rpow_one_sub_one hSk_pos] at hkl_k
  have hG_pos : 0 < G_norm k := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg h1ν_pos.le (Real.rpow_nonneg hSk_pos.le (-ν))) hle]
  have hSν_le : S k ^ ν ≤ (1 - ν) * G_norm k := by
    have hmul := mul_le_mul_of_nonneg_left hkl_k (Real.rpow_nonneg hSk_pos.le ν)
    have hcancel : S k ^ ν * ((1 - ν) * S k ^ (-ν) * G_norm k) = (1 - ν) * G_norm k := by
      calc S k ^ ν * ((1 - ν) * S k ^ (-ν) * G_norm k)
          = (S k ^ ν * S k ^ (-ν)) * ((1 - ν) * G_norm k) := by ring
        _ = (1 - ν) * G_norm k := by
            rw [← Real.rpow_add hSk_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  have hGk_le := mta_kl_grad_bound hpq hB₂_nn hD hgrad hk
  have hSν_le2 : S k ^ ν ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) *
      ‖x k - x (k - 1)‖ ^ p :=
    hSν_le.trans ((mul_le_mul_of_nonneg_right h1ν_le hG_pos.le).trans
      (by simpa [one_mul] using hGk_le))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hSk_pos.le ν) hSν_le2
    (by positivity : (0 : ℝ) ≤ ((p : ℝ) + 1) / (p : ℝ))
  rw [← Real.rpow_mul hSk_pos.le, Real.mul_rpow hB_pos.le (pow_nonneg (norm_nonneg _) _),
    ← Real.rpow_natCast _ p, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_pos.ne',
    show ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hpow
  simpa [mul_div_assoc] using hpow

/-- **Theorem 4.9(2)** (`\label{th:kl}`, lines 849–870 and 907–943): convergence rate trichotomy
for `κ(s) = s ^ (1 - ν)` (`ν ∈ [0, 1)`):
- `(a)` `ν = 0`: finite-step termination;
- `(b)` `ν ∈ (0, p / (p + 1)]`: R-linear convergence and explicit geometric bound from `S k₁`
  (and from `S 0` when `S` is nonincreasing from `0` and `S 0 ≤ 1`);
- `(c)` `ν ∈ (p / (p + 1), 1)`: explicit sublinear `O((k - k₁) ^ (-(p (1 - ν)) / (ν (p + 1) - p)))`
  rate. -/
theorem mta_kl_lojasiewicz_rates [CompleteSpace E] {x : ℕ → E} {S G_norm : ℕ → ℝ} {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) {L_p M_p B₁ B₂ η₁ D η_kl ν : ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hMp : L_p < M_p)
    (hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) (hB₂_nn : 0 ≤ B₂)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D)
    (hS_nn : ∀ k ≥ 1, 0 ≤ S k) (hS_lim : Tendsto S atTop (𝓝 0))
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ p + B₂ * ‖x k - x (k - 1)‖ ^ q +
        η₁ * ‖x k - x (k - 1)‖ ^ min p q)
    (hν : ν ∈ Set.Ico (0 : ℝ) 1) (hη_kl : 0 < η_kl) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * G_norm k) :
    let Γ := mtaKLGamma p q L_p M_p B₁ B₂ η₁ D
    ∃ xStar : E, ∃ ρ > (0 : ℝ),
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (ν = 0 → ∃ k₀ ≥ k₁, ∀ k ≥ k₀, x k = xStar) ∧
      (ν ∈ Set.Ioc 0 ((p : ℝ) / ((p : ℝ) + 1)) →
        Optimization.ConvergesRLinearlyTo x xStar ∧
        (S k₁ ≤ 1 → ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^
              (k - (1 + k₁)) * S k₁ ^ ((1 : ℝ) / ((p : ℝ) + 1))) ∧
        ((∀ j, S (j + 1) ≤ S j) → S 0 ≤ 1 → ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^
              (k - (1 + k₁)) * S 0 ^ ((1 : ℝ) / ((p : ℝ) + 1)))) ∧
      (ν ∈ Set.Ioo ((p : ℝ) / ((p : ℝ) + 1)) 1 →
        ∃ α > (0 : ℝ), ∀ k > k₁, ‖x k - xStar‖ ≤
          (ρ * α ^ (1 - ν)) /
            ((k - k₁ : ℕ) : ℝ) ^ (((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ)))) := by
  intro Γ
  have hMp_pos : 0 < M_p - L_p := sub_pos.mpr hMp
  have hΓ_pos : 0 < Γ := mtaKLGamma_pos hMp hB_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h1ν_pos : 0 < 1 - ν := sub_pos.2 hν.2
  have hκ := isDesingularizingOn_rpow_one_sub hη_kl hν
  obtain ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hb1, hb2⟩ :=
    mta_kl_global_convergence_core hp hpq hk₁ hMp hB_pos hB₂_nn hD hS_nn hdesc hgrad hκ hS_lt hkl
  have hstep_succ : ∀ k ≥ k₁, 0 < S k →
      S k ^ (ν * ((p : ℝ) + 1) / (p : ℝ)) ≤ Γ * (S k - S (k + 1)) := fun k hk hSk_pos ↦ by
    have h1 := kl_rpow_step_aux hp hpq hB_pos hB₂_nn hD hgrad hν hkl hk hSk_pos
    have h2 := mta_kl_desc_right hMp hdesc (hk₁.trans hk)
    calc S k ^ (ν * ((p : ℝ) + 1) / (p : ℝ))
        ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
            ‖x k - x (k - 1)‖ ^ (p + 1) := h1
      _ ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
            ((2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S k - S (k + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Γ * (S k - S (k + 1)) := by dsimp [Γ, mtaKLGamma]; ring
  have hstep_prev : ∀ k ≥ k₁ + 1, 0 < S k →
      S k ^ (ν * ((p : ℝ) + 1) / (p : ℝ)) ≤ Γ * (S (k - 1) - S k) := fun k hk hSk_pos ↦ by
    have h1 := kl_rpow_step_aux hp hpq hB_pos hB₂_nn hD hgrad hν hkl (by omega) hSk_pos
    have h2 : ‖x k - x (k - 1)‖ ^ (p + 1) ≤
        (2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S (k - 1) - S k) := by
      have h := mta_kl_desc_left hMp hdesc (by omega : 1 ≤ k - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    calc S k ^ (ν * ((p : ℝ) + 1) / (p : ℝ))
        ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
            ‖x k - x (k - 1)‖ ^ (p + 1) := h1
      _ ≤ (B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ))) ^ (((p : ℝ) + 1) / (p : ℝ)) *
            ((2 * ((p + 1).factorial : ℝ) / (M_p - L_p)) * (S (k - 1) - S k)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Γ * (S (k - 1) - S k) := by dsimp [Γ, mtaKLGamma]; ring
  refine ⟨xStar, ρ, hρ_pos, hsum, hx_lim, ?_, ?_, ?_⟩
  · rintro rfl
    have hconst : ∀ k ≥ k₁, 0 < S k → Γ⁻¹ ≤ S k - S (k + 1) := fun k hk hSk_pos ↦ by
      have h1 := hstep_succ k hk hSk_pos
      rw [zero_mul, zero_div, Real.rpow_zero] at h1
      rwa [inv_le_iff_one_le_mul₀ hΓ_pos, mul_comm]
    obtain ⟨k₀, hk₀, hS0⟩ := Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
      (inv_pos.2 hΓ_pos) (fun k hk ↦ hS_nn k (hk₁.trans hk))
      (fun k hk ↦ mta_kl_anti hMp hdesc (hk₁.trans hk))
      (fun k hk ↦ hS_nn k (hk₁.trans hk)) hconst
    refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
    have hconst_x : ∀ m ≥ k₀, x m = x k₀ := fun m hm ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih, ← Nat.add_assoc]
        have hpow0 : ‖x (k₀ + j + 1) - x (k₀ + j)‖ ^ (p + 1) = 0 := le_antisymm
          ((mta_kl_desc_left hMp hdesc (by omega)).trans
            (by rw [hS0 (k₀ + j) (Nat.le_add_right k₀ j), hS0 (k₀ + j + 1) (by omega),
              sub_self, mul_zero]))
          (pow_nonneg (norm_nonneg _) _)
        exact sub_eq_zero.1 (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hpow0))
    rw [hconst_x k hk]
    exact tendsto_nhds_unique tendsto_const_nhds
      (hx_lim.congr' ((eventually_ge_atTop k₀).mono hconst_x))
  · intro hν_ioc
    set θ : ℝ := ν * ((p : ℝ) + 1) / (p : ℝ)
    have hθ_pos : 0 < θ := div_pos (mul_pos hν_ioc.1 hp1_pos) hp_pos
    have hθ_le1 : θ ≤ 1 := by
      dsimp [θ]; rw [div_le_one hp_pos]
      have h1 := mul_le_mul_of_nonneg_right hν_ioc.2 hp1_pos.le
      rwa [div_mul_cancel₀ _ hp1_pos.ne'] at h1
    set a : ℝ := Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))
    have ha_eq : a = Γ ^ (1 / θ) := by
      dsimp [a, θ]; congr 1; field_simp [hp_pos.ne', hν_ioc.1.ne', hp1_pos.ne']
    set r : ℝ := a / (1 + a)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hΓ_pos _
    have hr_pos : 0 < r := div_pos ha_pos (by linarith)
    have hr_lt1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    set μ : ℝ := r ^ ((1 : ℝ) / ((p : ℝ) + 1))
    have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hr_pos _
    have hμ_lt1 : μ < 1 := Real.rpow_lt_one hr_pos.le hr_lt1 (one_div_pos.2 hp1_pos)
    have hμ_eq : μ = Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1) ^ 2)) /
        (1 + Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
      dsimp [μ, r, a]
      rw [Real.div_rpow ha_pos.le (by linarith : 0 ≤ 1 + Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))),
        ← Real.rpow_mul hΓ_pos.le]
      congr 2; field_simp [hp_pos.ne', hν_ioc.1.ne', hp1_pos.ne']
    have hstep_geom : ∀ j ≥ k₁ + 1, S (j - 1) ≤ 1 → S j ≤ r * S (j - 1) := by
      intro j hj hS_prev_le1
      have hSj_nn : 0 ≤ S j := hS_nn j (by omega)
      have hSj_le : S j ≤ S (j - 1) := by
        have h := mta_kl_anti hMp hdesc (by omega : 1 ≤ j - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      rcases eq_or_lt_of_le hSj_nn with hSj0 | hSj_pos
      · rw [← hSj0]; exact mul_nonneg hr_pos.le (hSj_nn.trans hSj_le)
      · have hr_eq : r = Γ ^ (1 / θ) / (1 + Γ ^ (1 / θ)) := by dsimp [r]; rw [ha_eq]
        rw [hr_eq]
        exact le_mul_of_rpow_le_mul_sub hθ_pos hθ_le1 hΓ_pos hSj_nn hSj_le hS_prev_le1
          (hstep_prev j hj hSj_pos)
    have hfrom : ∀ k₀ ≥ k₁, S k₀ ≤ 1 → ∀ k > k₀,
        ‖x k - xStar‖ ≤ ρ * μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
      intro k₀ hk₀ hSk₀_le1 k hk
      have hiter : ∀ m : ℕ, S (k₀ + m) ≤ r ^ m * S k₀ ∧ S (k₀ + m) ≤ 1 := fun m ↦ by
        induction m with
        | zero => simp [hSk₀_le1]
        | succ m ih =>
          have h1 : S (k₀ + (m + 1)) ≤ r * S (k₀ + m) := by
            simpa [Nat.add_assoc] using hstep_geom (k₀ + m + 1) (by omega) ih.2
          refine ⟨h1.trans ((mul_le_mul_of_nonneg_left ih.1 hr_pos.le).trans_eq
            (by rw [pow_succ']; ring)), ?_⟩
          have hanti := mta_kl_anti hMp hdesc (by omega : 1 ≤ k₀ + m)
          rw [Nat.add_assoc] at hanti
          exact hanti.trans ih.2
      have hSk1_le : S (k - 1) ≤ r ^ (k - (1 + k₀)) * S k₀ := by
        have h := (hiter (k - (1 + k₀))).1
        rwa [show k₀ + (k - (1 + k₀)) = k - 1 by omega] at h
      have hSk1_le1 : S (k - 1) ≤ 1 := by
        have h := (hiter (k - (1 + k₀))).2
        rwa [show k₀ + (k - (1 + k₀)) = k - 1 by omega] at h
      have hSk_le : S k ≤ S (k - 1) := by
        have h := mta_kl_anti hMp hdesc (by omega : 1 ≤ k - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
      have h1p_le : (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 - ν := by
        have : 1 - (p : ℝ) / ((p : ℝ) + 1) = 1 / ((p : ℝ) + 1) := by field_simp [hp1_pos.ne']; ring
        linarith [hν_ioc.2]
      have hmax_le : max (S k ^ (1 - ν)) (S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ≤
          S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
        refine max_le ?_ le_rfl
        rcases eq_or_lt_of_le (hS_nn k (by omega)) with h0 | hpos
        · rw [← h0, Real.zero_rpow h1ν_pos.ne']; exact Real.rpow_nonneg (hS_nn (k - 1) (by omega)) _
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hSk_le.trans hSk1_le1) h1p_le).trans
            (Real.rpow_le_rpow hpos.le hSk_le (by positivity))
      have hpow_bound : S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤
          μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
        calc S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1))
            ≤ (r ^ (k - (1 + k₀)) * S k₀) ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
              Real.rpow_le_rpow (hS_nn (k - 1) (by omega)) hSk1_le (by positivity)
          _ = (r ^ (k - (1 + k₀))) ^ ((1 : ℝ) / ((p : ℝ) + 1)) *
                S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
              Real.mul_rpow (pow_nonneg hr_pos.le _) (hS_nn k₀ (hk₁.trans hk₀))
          _ = μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
              congr 1; dsimp [μ]
              calc (r ^ (k - (1 + k₀))) ^ ((1 : ℝ) / ((p : ℝ) + 1))
                  = (r ^ ((k - (1 + k₀) : ℕ) : ℝ)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
                      rw [Real.rpow_natCast]
                _ = r ^ (((k - (1 + k₀) : ℕ) : ℝ) * ((1 : ℝ) / ((p : ℝ) + 1))) := by
                      rw [← Real.rpow_mul hr_pos.le]
                _ = r ^ (((1 : ℝ) / ((p : ℝ) + 1)) * ((k - (1 + k₀) : ℕ) : ℝ)) := by rw [mul_comm]
                _ = (r ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^ ((k - (1 + k₀) : ℕ) : ℝ) := by
                      rw [Real.rpow_mul hr_pos.le]
                _ = (r ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^ (k - (1 + k₀)) := by
                      rw [Real.rpow_natCast]
      calc ‖x k - xStar‖
          ≤ ρ * max (S k ^ (1 - ν)) (S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1))) := hb2 k (by omega)
        _ ≤ ρ * S (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left hmax_le hρ_pos.le
        _ ≤ ρ * (μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hpow_bound hρ_pos.le
        _ = ρ * μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by ring
    refine ⟨?_, fun hSk₁ k hk ↦ ?_, fun hanti_0 hS0_le1 k hk ↦ ?_⟩
    · obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (hS_lim (Iic_mem_nhds zero_lt_one))
      let k₀ := max k₁ k₂
      refine Optimization.convergesRLinearlyTo_of_eventually_le hμ_pos hμ_lt1
        (C := ρ / μ ^ (1 + k₀)) (eventually_atTop.2 ⟨1 + k₀ + 1, fun k hk ↦ ?_⟩)
      rw [dist_eq_norm]
      have hSk₀_le1 : S k₀ ≤ 1 := hk₂ k₀ (le_max_right _ _)
      have hSk₀_rpow : S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one (hS_nn k₀ (hk₁.trans (le_max_left _ _))) hSk₀_le1 (by positivity)
      have hpow_eq : μ ^ (k - (1 + k₀)) = μ ^ k / μ ^ (1 + k₀) := by
        rw [eq_div_iff (pow_pos hμ_pos _).ne', ← pow_add, Nat.sub_add_cancel (by omega)]
      calc ‖x k - xStar‖
          ≤ ρ * μ ^ (k - (1 + k₀)) * S k₀ ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
            hfrom k₀ (le_max_left _ _) hSk₀_le1 k (by omega)
        _ ≤ ρ * μ ^ (k - (1 + k₀)) * 1 :=
            mul_le_mul_of_nonneg_left hSk₀_rpow (mul_nonneg hρ_pos.le (pow_nonneg hμ_pos.le _))
        _ = (ρ / μ ^ (1 + k₀)) * μ ^ k := by rw [mul_one, hpow_eq]; ring
    · have hb := hfrom k₁ le_rfl hSk₁ k hk; rwa [hμ_eq] at hb
    · have hSk₁_le_S0 : S k₁ ≤ S 0 := antitone_nat_of_succ_le hanti_0 (Nat.zero_le k₁)
      have hrpow_le : S k₁ ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤ S 0 ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
        Real.rpow_le_rpow (hS_nn k₁ hk₁) hSk₁_le_S0 (by positivity)
      rw [← hμ_eq]
      exact (hfrom k₁ le_rfl (hSk₁_le_S0.trans hS0_le1) k hk).trans
        (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hρ_pos.le (pow_nonneg hμ_pos.le _)))
  · intro hν_ioo
    set θ : ℝ := ν * ((p : ℝ) + 1) / (p : ℝ)
    have hθ_gt1 : 1 < θ := by
      dsimp [θ]; rw [one_lt_div hp_pos]
      have := mul_lt_mul_of_pos_right hν_ioo.1 hp1_pos
      rwa [div_mul_cancel₀ _ hp1_pos.ne'] at this
    have hdenom_pos : 0 < ν * ((p : ℝ) + 1) - (p : ℝ) := by
      have := mul_lt_mul_of_pos_right hν_ioo.1 hp1_pos
      rw [div_mul_cancel₀ _ hp1_pos.ne'] at this; linarith
    let Δ : ℕ → ℝ := fun m ↦ S (m + k₁)
    have hΔ_poly := Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one (Δ := Δ) (N := 0)
      hθ_gt1 hΓ_pos (fun m _ ↦ hS_nn (m + k₁) (by omega))
      (fun m _ ↦ by
        dsimp [Δ]; rw [show m + 1 + k₁ = m + k₁ + 1 by omega]
        exact mta_kl_anti hMp hdesc (k := m + k₁) (by omega))
      (fun m _ hpos ↦ by
        dsimp [Δ] at hpos ⊢; rw [show m + 1 + k₁ = m + k₁ + 1 by omega]
        simpa only [θ] using hstep_succ (m + k₁) (by omega) hpos)
    set c₀ : ℝ := (θ - 1) / (2 * Γ)
    have hc₀_pos : 0 < c₀ := div_pos (sub_pos.2 hθ_gt1) (mul_pos two_pos hΓ_pos)
    set C₀ : ℝ := c₀ ^ (-(1 / (θ - 1)))
    have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos hc₀_pos _
    set B : ℝ := max (S k₁) 1
    have hB_ge1 : 1 ≤ B := le_max_right _ _
    have hB_pos' : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    set δ : ℝ := (1 : ℝ) / ((p : ℝ) + 1) - (1 - ν)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have h1 : (p : ℝ) / ((p : ℝ) + 1) = 1 - 1 / ((p : ℝ) + 1) := by field_simp [hp1_pos.ne']; ring
      linarith [hν_ioo.1]
    set α : ℝ := B ^ (δ / (1 - ν)) * C₀
    refine ⟨α, mul_pos (Real.rpow_pos_of_pos hB_pos' _) hC₀_pos, fun k hk ↦ ?_⟩
    have hm_ge1 : 1 ≤ k - k₁ := by omega
    have hΔ_k := hΔ_poly (k - k₁) (by simp [hm_ge1])
    dsimp [Δ] at hΔ_k; rw [Nat.sub_add_cancel (by omega)] at hΔ_k
    have hSk_le_B : S k ≤ B :=
      (antitone_of_succ_le_ge S (fun j hj ↦ mta_kl_anti hMp hdesc hj) hk₁ (by omega)).trans
        (le_max_left _ _)
    have hmax_le : max (S k ^ (1 - ν)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1))) ≤
        B ^ δ * S k ^ (1 - ν) := by
      rcases eq_or_lt_of_le (hS_nn k (by omega)) with h0 | hpos
      · rw [← h0, Real.zero_rpow h1ν_pos.ne', Real.zero_rpow (one_div_pos.2 hp1_pos).ne',
          max_self, mul_zero]
      · refine max_le (le_mul_of_one_le_left (Real.rpow_nonneg hpos.le _)
          (Real.one_le_rpow hB_ge1 hδ_pos.le)) ?_
        rw [show (1 : ℝ) / ((p : ℝ) + 1) = (1 - ν) + δ by dsimp [δ]; ring, Real.rpow_add hpos,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hSk_le_B hδ_pos.le)
          (Real.rpow_nonneg hpos.le _)
    have hα_pow : B ^ δ * C₀ ^ (1 - ν) = α ^ (1 - ν) := by
      dsimp [α]
      rw [Real.mul_rpow (Real.rpow_nonneg hB_pos'.le _) hC₀_pos.le,
        ← Real.rpow_mul hB_pos'.le, div_mul_cancel₀ _ h1ν_pos.ne']
    have hexp_eq : (1 / (θ - 1)) * (1 - ν) =
        ((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ)) := by
      dsimp [θ]; field_simp [hp_pos.ne', hdenom_pos.ne']
    have hk_sub_pos : (0 : ℝ) < ((k - k₁ : ℕ) : ℝ) := by exact_mod_cast hm_ge1
    have hSk_rpow : S k ^ (1 - ν) ≤ C₀ ^ (1 - ν) /
        ((k - k₁ : ℕ) : ℝ) ^ (((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ))) := by
      have h1 := Real.rpow_le_rpow (hS_nn k (by omega)) hΔ_k h1ν_pos.le
      rwa [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hk_sub_pos.le _),
        ← Real.rpow_mul hk_sub_pos.le, neg_mul, hexp_eq, Real.rpow_neg hk_sub_pos.le,
        ← div_eq_mul_inv] at h1
    calc ‖x k - xStar‖
        ≤ ρ * max (S k ^ (1 - ν)) (S k ^ ((1 : ℝ) / ((p : ℝ) + 1))) := hb1 k (by omega)
      _ ≤ ρ * (B ^ δ * S k ^ (1 - ν)) := mul_le_mul_of_nonneg_left hmax_le hρ_pos.le
      _ ≤ ρ * (B ^ δ * (C₀ ^ (1 - ν) /
            ((k - k₁ : ℕ) : ℝ) ^ (((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSk_rpow (Real.rpow_nonneg hB_pos'.le _)) hρ_pos.le
      _ = (ρ * α ^ (1 - ν)) /
            ((k - k₁ : ℕ) : ℝ) ^ (((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ))) := by
          rw [← hα_pow]; ring

end Theorem49

/-! ### 3. Unconstrained (`m = 0`) End-to-End Convergence under Subdifferential KL -/

section EndToEndTheorem49Unconstrained

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma mtaConstC1_pos {p : ℕ} {L_p M_p : ℝ} (hLp : 0 < L_p) (hMp : L_p < M_p) :
    0 < mtaConstC1 p L_p M_p := by
  rw [mtaConstC1_def]
  exact div_pos (by linarith) (by positivity)

private lemma mtaLyapunov_descent_unconstrained {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ}
    {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x_prev x_curr x_next : E} {u_curr u_next : Fin 0 → ℝ} {Λ_curr Λ_next : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hM : 0 ≤ M)
    (hdesc : IsMTADescent F₀ h p q M_p M x_curr x_next)
    (hakkt_prev : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_prev x_curr u_curr Λ_curr)
    (hakkt_curr : IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u_next Λ_next) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    mtaLyapunov F₀ h F p q θ₁ 0 x_next u_next x_curr -
        mtaLyapunov F₀ h F p q θ₁ 0 x_curr u_curr x_prev ≤
      -((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
        (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) := by
  have hL := mta_primalLagrangian_descent_ascent (C_u := 0) hsmooth (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.elim0 i) hdesc hakkt_prev hakkt_curr
  have hM_nn : 0 ≤ (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero,
    zero_mul, sub_zero, zero_div, mtaLyapunov_def, mtaLyapunovTheta1_apply] at hL ⊢
  calc primalLagrangian F₀ h F x_next u_next +
          (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_next - x_curr‖ ^ (p + 1) -
        (primalLagrangian F₀ h F x_curr u_curr +
          (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_curr - x_prev‖ ^ (p + 1))
      ≤ (-((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (p + 1) -
          (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) +
        (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_next - x_curr‖ ^ (p + 1) -
        (M_p - L_p) / 2 / ((p + 1).factorial : ℝ) * ‖x_curr - x_prev‖ ^ (p + 1) := by linarith
    _ = -((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x_next - x_curr‖ ^ (p + 1) + ‖x_curr - x_prev‖ ^ (p + 1)) -
        (M / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1) := by ring
    _ ≤ _ := by linarith

private lemma mtaLyapunov_limit_isKKTPoint_unconstrained [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ D : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E} {xStar : E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q) (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hD : ∀ k, ‖x k‖ ≤ D)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hx_lim : Tendsto x atTop (𝓝 xStar)) :
    IsKKTPoint F₀ h F xStar := by
  rcases hasSmoothData_iff.mp hsmooth with ⟨_, _, hLp_pos, _⟩
  have hMp_nn : 0 ≤ M_p := hLp_pos.le.trans hMp.le
  have hx0 : x 0 ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  have hfeas : ∀ k, x k ∈ feasibleSet F := fun _ ↦ mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow
    (mta_summable_step_pow_of_lt hsmooth hsub hx0 hMp hM hη₃ (fun i ↦ Fin.elim0 i) hdesc hakkt)
  obtain ⟨xBar, φ_sub, hφ_mono, hxBar, hKKT⟩ := exists_subseq_tendsto_isKKTPoint hsmooth
    hMp_nn hM (fun i ↦ Fin.elim0 i) hη₂ (fun _ i ↦ Fin.elim0 i) le_rfl hD hfeas
    hstep_zero hakkt
  rwa [tendsto_nhds_unique (hx_lim.comp hφ_mono.tendsto_atTop) hxBar]

private lemma mtaLyapunov_compact_cluster_setup_unconstrained [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ}
    {L_p M_p M η₁ η₂ η₃ : ℝ} {L_q M_q : Fin 0 → ℝ}
    {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1))) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let φ := mtaLyapunovEReal F₀ h F p q θ₁ 0
    let w : ℕ → E × (Fin 0 → ℝ) × E := fun t ↦ (x (t + 1), u (t + 1), x t)
    ∃ D > (0 : ℝ), ∃ ξ_star : ℝ, ∃ Ω : Set (E × (Fin 0 → ℝ) × E),
      IsCompact Ω ∧ Ω.Nonempty ∧
      (∀ z ∈ Ω, φ z = (ξ_star : EReal)) ∧
      (∀ z ∈ Ω, (0 : (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z) ∧
      (∀ k, ‖x k‖ ≤ D) ∧
      (Tendsto (fun t ↦ Metric.infDist (w t) Ω) atTop (𝓝 0)) ∧
      (∀ k ≥ 1, 0 ≤ mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star) ∧
      Tendsto (fun k ↦ mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star)
        atTop (𝓝 0) ∧
      (∀ k ≥ 1,
        ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
            (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
          (mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star) -
            (mtaLyapunov F₀ h F p q θ₁ 0 (x (k + 1)) (u (k + 1)) (x k) - ξ_star)) ∧
      (∀ k ≥ 1, ∃ G ∈ VariationalAnalysis.limitingSubdiff φ (w (k - 1)),
        ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x k - x (k - 1)‖ ^ p +
          (M / (q.factorial : ℝ)) * ‖x k - x (k - 1)‖ ^ q +
          η₁ * ‖x k - x (k - 1)‖ ^ min p q) := by
  intro θ₁ φ w
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, hq, _, _, _, _, _, _, _, _⟩
  have hx0 : x 0 ∈ feasibleSet F := mem_feasibleSet_iff.mpr fun i ↦ Fin.elim0 i
  obtain ⟨_, _, _, _, _, ⟨D, hD_pos, hD⟩, _⟩ :=
    mta_iterates_feasible_bounded hsmooth hsub hx0 hMp.le hM hη₃ (fun i ↦ Fin.elim0 i) hdesc hakkt
  have hstep_zero := tendsto_step_norm_zero_of_summable_pow
    (mta_summable_step_pow_of_lt hsmooth hsub hx0 hMp hM hη₃ (fun i ↦ Fin.elim0 i) hdesc hakkt)
  let K : Set (E × (Fin 0 → ℝ) × E) :=
    Metric.closedBall (0 : E) D ×ˢ
      (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 0) ×ˢ Metric.closedBall (0 : E) D)
  have hK_comp : IsCompact K := (isCompact_closedBall 0 D).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall 0 D))
  have hw_mem : ∀ t : ℕ, w t ∈ K := fun t ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hD (t + 1),
      fun i _ ↦ Fin.elim0 i,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hD t⟩
  let ξ_fn : (E × (Fin 0 → ℝ) × E) → ℝ := fun z ↦ mtaLyapunov F₀ h F p q θ₁ 0 z.1 z.2.1 z.2.2
  have hξ_cont : Continuous ξ_fn := continuous_mtaLyapunov hsmooth θ₁ 0
  obtain ⟨w_min, _, hw_min⟩ := hK_comp.exists_isMinOn ⟨w 0, hw_mem 0⟩ hξ_cont.continuousOn
  have hanti_seq : ∀ t : ℕ, ξ_fn (w (t + 1)) ≤ ξ_fn (w t) := fun t ↦ by
    have hd := mtaLyapunov_descent_unconstrained hsmooth hM
      (hdesc (t + 1)) (hakkt t) (hakkt (t + 1))
    have hnn1 : 0 ≤ ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
        (‖x (t + 2) - x (t + 1)‖ ^ (p + 1) + ‖x (t + 1) - x t‖ ^ (p + 1)) := by
      have : 0 < M_p - L_p := sub_pos.mpr hMp; positivity
    dsimp [ξ_fn, w]; linarith
  obtain ⟨ξ_star, hξ_lim, hξ_ge⟩ := mtaLyapunov_tendsto_of_bounded_below hanti_seq
    fun t ↦ hw_min (hw_mem t)
  let Ω : Set (E × (Fin 0 → ℝ) × E) := ⋂ N : ℕ, closure (w '' Set.Ici N)
  have hΩ_comp : IsCompact Ω := hK_comp.of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_closure)
    ((Set.iInter_subset _ 0).trans (closure_minimal (by rintro _ ⟨t, _, rfl⟩; exact hw_mem t)
      hK_comp.isClosed))
  obtain ⟨z₀, _, φ₀, hφ₀_mono, hφ₀_lim⟩ := hK_comp.tendsto_subseq hw_mem
  have hz₀_mem : z₀ ∈ Ω := Set.mem_iInter.2 fun N ↦ mem_closure_of_tendsto hφ₀_lim
    (eventually_atTop.2 ⟨N, fun n hn ↦ ⟨φ₀ n, (hφ₀_mono.id_le n).trans' hn, rfl⟩⟩)
  have hconst : ∀ z ∈ Ω, ξ_fn z = ξ_star := fun z hz ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hξ_cont.continuousAt (x := z)) (ε / 2)
      (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hξ_lim (ε / 2) (half_pos hε)
    obtain ⟨y, ⟨t, htN, rfl⟩, hyz⟩ :=
      Metric.mem_closure_iff.1 (Set.mem_iInter.1 hz N) δ hδ_pos
    have h1 := hδ (by simpa [dist_comm] using hyz)
    have h2 := hN t htN
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (ξ_fn z) (ξ_fn (w t)) ξ_star]
  have hθ₂0 : mtaLyapunovTheta2 (0 : ℝ) η₂ L_q M_q = 0 := by simp
  have hG_all : ∀ t : ℕ, ∃ G ∈ VariationalAnalysis.limitingSubdiff φ (w t),
      ‖G‖ ≤ mtaConstC1 p L_p M_p * ‖x (t + 1) - x t‖ ^ p +
        (M / (q.factorial : ℝ)) * ‖x (t + 1) - x t‖ ^ q +
        η₁ * ‖x (t + 1) - x t‖ ^ min p q := fun t ↦ by
    obtain ⟨G, hG, hGb, _⟩ := exists_limitingSubdiff_mtaLyapunovEReal_le_unconstrained
      (C_u := 0) (D := 0) hsmooth hMp.le hM hη₂ (hakkt t)
    rw [hθ₂0] at hG
    exact ⟨G, hG, hGb⟩
  have h0_mem : ∀ z ∈ Ω,
      (0 : (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z := fun z hz ↦ by
    have hex : ∀ (n prev : ℕ), ∃ k ≥ prev + 1, dist (w k) z < 1 / ((n : ℝ) + 1) := fun n prev ↦ by
      obtain ⟨y, ⟨k, hk, rfl⟩, hyz⟩ := Metric.mem_closure_iff.1
        (Set.mem_iInter.1 hz (prev + 1)) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨k, hk, by simpa [dist_comm] using hyz⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
      (fun n prev ↦ Classical.choose (hex (n + 1) prev))
    have hψ_lim : Tendsto (fun n ↦ w (ψ n)) atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
      refine ⟨K₀, fun n hn ↦ ?_⟩
      have hdist : dist (w (ψ n)) z < 1 / ((n : ℝ) + 1) := by
        cases n with
        | zero => exact (Classical.choose_spec (hex 0 0)).2
        | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
      exact hdist.trans_le (le_trans (by gcongr) hK₀.le)
    let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun n ↦ Classical.choose (hG_all (ψ n))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (ψ n))).1
    have hstep_sub : Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖) atTop (𝓝 0) :=
      hstep_zero.comp hψ_mono.tendsto_atTop
    have hpow0 : ∀ r : ℕ, r ≠ 0 →
        Tendsto (fun n ↦ ‖x (ψ n + 1) - x (ψ n)‖ ^ r) atTop (𝓝 0) := fun r hr ↦ by
      simpa [zero_pow hr] using hstep_sub.pow r
    have hG_lim : Tendsto G atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (Classical.choose_spec (hG_all (ψ n))).2) <| by
      simpa using (((hpow0 p (by omega)).const_mul _).add
        ((hpow0 q (by omega)).const_mul _)).add ((hpow0 (min p q) (by omega)).const_mul _)
    have hval_lim : Tendsto (fun n ↦ (φ (w (ψ n))).toReal) atTop (𝓝 (φ z).toReal) := by
      have h1 : Tendsto (fun n ↦ ξ_fn (w (ψ n))) atTop (𝓝 (ξ_fn z)) :=
        (hξ_cont.continuousAt (x := z)).tendsto.comp hψ_lim
      simpa only [φ, mtaLyapunovEReal_apply, EReal.toReal_coe, ξ_fn] using h1
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto
      (by simp [φ, mtaLyapunovEReal_apply]) (by simp [φ, mtaLyapunovEReal_apply])
      (fun n ↦ (Classical.choose_spec (hG_all (ψ n))).1) hψ_lim hval_lim hG_lim
  have hinfDist0 : Tendsto (fun t ↦ Metric.infDist (w t) Ω) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    by_contra hnot; push Not at hnot
    have hex : ∀ n prev : ℕ, ∃ t ≥ prev + 1, ε ≤ Metric.infDist (w t) Ω := fun n prev ↦ by
      obtain ⟨t, ht, hge⟩ := hnot (prev + 1)
      exact ⟨t, ht, by simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hge⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
      (fun n prev ↦ Classical.choose (hex (n + 1) prev))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (n + 1) (ψ n))).1
    have hψ_ge : ∀ n, ε ≤ Metric.infDist (w (ψ n)) Ω := fun n ↦ by
      cases n with
      | zero => exact (Classical.choose_spec (hex 0 0)).2
      | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
    obtain ⟨z, _, χ, hχ_mono, hz_lim⟩ := hK_comp.tendsto_subseq fun n ↦ hw_mem (ψ n)
    have hz_Ω : z ∈ Ω := Set.mem_iInter.2 fun N ↦
      mem_closure_of_tendsto hz_lim (eventually_atTop.2 ⟨N, fun n hn ↦
        ⟨ψ (χ n), le_trans hn ((hψ_mono.comp hχ_mono).id_le n), rfl⟩⟩)
    have hinf_lim : Tendsto (fun n ↦ Metric.infDist (w (ψ (χ n))) Ω) atTop
        (𝓝 (Metric.infDist z Ω)) :=
      (Metric.continuous_infDist_pt Ω).continuousAt.tendsto.comp hz_lim
    rw [Metric.infDist_zero_of_mem hz_Ω] at hinf_lim
    linarith [ge_of_tendsto hinf_lim (Eventually.of_forall fun n ↦ hψ_ge (χ n))]
  have hS_nn' : ∀ k ≥ 1, 0 ≤ mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star :=
    fun k hk ↦ by
      have h := hξ_ge (k - 1); dsimp [ξ_fn, w] at h; rw [Nat.sub_add_cancel hk] at h; linarith
  have hS_lim' :
      Tendsto (fun k ↦ mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star)
        atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [ξ_fn, w] using hξ_lim.sub_const ξ_star
  have hS_desc' : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * ((p + 1).factorial : ℝ))) *
          (‖x (k + 1) - x k‖ ^ (p + 1) + ‖x k - x (k - 1)‖ ^ (p + 1)) ≤
        (mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star) -
          (mtaLyapunov F₀ h F p q θ₁ 0 (x (k + 1)) (u (k + 1)) (x k) - ξ_star) := by
    intro k hk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    have hk_eq : k = t + 1 := by omega
    subst hk_eq
    have hd := mtaLyapunov_descent_unconstrained hsmooth hM
      (hdesc (t + 1)) (hakkt t) (hakkt (t + 1))
    dsimp [θ₁] at hd ⊢; linarith
  refine ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, ⟨z₀, hz₀_mem⟩,
    fun z hz ↦ by
      dsimp [φ]; rw [mtaLyapunovEReal_apply]; exact congrArg ((↑) : ℝ → EReal) (hconst z hz),
    h0_mem, hD, hinfDist0, hS_nn', hS_lim', hS_desc', fun k hk ↦ ?_⟩
  simpa [Nat.sub_add_cancel hk] using hG_all (k - 1)

/-- **Theorem 4.9(1) end-to-end on unconstrained (`m = 0`) problem data**: under `HasSmoothData`,
`HasFeasibleBoundedSublevels`, `L_p < M_p`, `0 ≤ M`, `IsMTADescent`, `IsMTAApproxKKT`, and
`VariationalAnalysis.IsSubdiffKLFun (mtaLyapunovEReal ...)`, the whole iterate sequence converges to
a stationary (`IsKKTPoint`) point `xStar` with finite length `∑ ‖x (k + 1) - x k‖ < ∞` and both
KL error bounds. -/
theorem mta_kl_convergence_of_subdiffKL_unconstrained [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hpq : p ≤ q)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hkl_fun : VariationalAnalysis.IsSubdiffKLFun
      (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) 0)) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    let S : ℝ → ℕ → ℝ := fun ξ_star k ↦
      mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star
    ∃ xStar : E,
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsKKTPoint F₀ h F xStar ∧
      ∃ D > (0 : ℝ), ∃ ξ_star : ℝ, ∃ η_kl > (0 : ℝ), ∃ κ : ℝ → ℝ, ∃ k₁ : ℕ,
        1 ≤ k₁ ∧ (∀ k, ‖x k‖ ≤ D) ∧ (∀ k ≥ 1, 0 ≤ S ξ_star k) ∧
        Tendsto (S ξ_star) atTop (𝓝 0) ∧ TauCeti.IsDesingularizingOn η_kl κ ∧
        (∃ ρ₁ > (0 : ℝ), ∀ k ≥ k₁,
          ‖x k - xStar‖ ≤ ρ₁ * max (κ (S ξ_star k)) (S ξ_star k ^ ((1 : ℝ) / ((p : ℝ) + 1)))) ∧
        (∃ ρ₂ > (0 : ℝ), ∀ k ≥ k₁ + 1,
          ‖x k - xStar‖ ≤
            ρ₂ * max (κ (S ξ_star k)) (S ξ_star (k - 1) ^ ((1 : ℝ) / ((p : ℝ) + 1)))) := by
  intro θ₁ S
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, _, hLp_pos, _, _, _, _, _, _, _⟩
  obtain ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, hΩ_ne, hconst, h0_mem, hD, hinfDist0,
      hS_nn, hS_lim, hS_desc, hG_all⟩ :=
    mtaLyapunov_compact_cluster_setup_unconstrained hsmooth hsub hMp hM hη₂ hη₃ hdesc hakkt
  have hkl_Ω : ∀ z ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt
      (mtaLyapunovEReal F₀ h F p q θ₁ 0) z := fun z hz ↦ hkl_fun z ⟨0, h0_mem z hz⟩
  obtain ⟨_, _, δ, hδ_pos, η_kl, hη_pos, κ, hsat⟩ := satisfiesKLOnCompact_iff.mp
    (SatisfiesKLOnCompact.of_hasLocalSubdiffKLAt hΩ_comp hΩ_ne hconst hkl_Ω)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hinfDist0 (Iio_mem_nhds hδ_pos))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    ((hS_lim.comp (tendsto_add_atTop_nat 1)) (Iio_mem_nhds hη_pos))
  let k₁ : ℕ := max t₀ t₁ + 1
  have hk₁ : 1 ≤ k₁ := by omega
  let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun k ↦
    Classical.choose (hG_all (max k 1) (le_max_right k 1))
  let B₁ : ℝ := mtaConstC1 p L_p M_p
  let B₂ : ℝ := M / (q.factorial : ℝ)
  have hB₁_pos : 0 < B₁ := mtaConstC1_pos hLp_pos hMp
  have hB₂_nn : 0 ≤ B₂ := div_nonneg hM (Nat.cast_nonneg _)
  have hB_pos : 0 < B₁ + η₁ + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ)) := by
    have : 0 ≤ B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ)) := mul_nonneg hB₂_nn (by positivity)
    linarith
  have hkl_seq : ∀ k ≥ k₁, 0 < S ξ_star k → 1 ≤ deriv κ (S ξ_star k) * ‖G k‖ := by
    intro k hk hSk_pos
    have hk1 : 1 ≤ k := hk₁.trans hk
    have hdist_le : Metric.infDist (x k, u k, x (k - 1)) Ω ≤ δ := by
      have hmem := ht₀ (k - 1) (by omega)
      dsimp only [Set.mem_Iio] at hmem; rw [Nat.sub_add_cancel hk1] at hmem; exact hmem.le
    have hSk_lt : S ξ_star k < η_kl := by
      have hmem := ht₁ (k - 1) (by omega)
      dsimp only [Function.comp_apply, Set.mem_Iio] at hmem; rwa [Nat.sub_add_cancel hk1] at hmem
    have hG_mem : G k ∈ VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q θ₁ 0) (x k, u k, x (k - 1)) := by
      simpa only [G, max_eq_left hk1, Nat.sub_add_cancel hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).1
    have hφ_val : (mtaLyapunovEReal F₀ h F p q θ₁ 0 (x k, u k, x (k - 1))).toReal ∈
        Set.Ioo ξ_star (ξ_star + η_kl) := by
      simp only [mtaLyapunovEReal_apply, EReal.toReal_coe, Set.mem_Ioo]
      dsimp [S] at hSk_pos hSk_lt; constructor <;> linarith
    have h1 := hsat.2 (x k, u k, x (k - 1)) hdist_le
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_bot _)
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_top _) hφ_val (G k) hG_mem
    simpa only [mtaLyapunovEReal_apply, EReal.toReal_coe] using h1
  obtain ⟨xStar, hsum, hx_lim, hb1, hb2⟩ := mta_kl_global_convergence hp hpq hk₁ hMp hB_pos hB₂_nn
    (fun k _ ↦ (norm_sub_le _ _).trans ((add_le_add (hD k) (hD (k - 1))).trans_eq (by ring)))
    hS_nn hS_desc
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := hk₁.trans hk
      simpa only [G, max_eq_left hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).2)
    hsat.1
    (fun k hk ↦ by
      have hmem := ht₁ (k - 1) (by omega)
      dsimp only [Function.comp_apply, Set.mem_Iio] at hmem
      rwa [Nat.sub_add_cancel (hk₁.trans hk)] at hmem)
    hkl_seq
  have hKKT := mtaLyapunov_limit_isKKTPoint_unconstrained hsmooth hsub hMp hM hη₂ hη₃ hD
    hdesc hakkt hx_lim
  exact ⟨xStar, hsum, hx_lim, hKKT, D, hD_pos, ξ_star, η_kl, hη_pos, κ, k₁, hk₁, hD,
    hS_nn, hS_lim, hsat.1, hb1, hb2⟩

/-- **Theorem 4.9(2) end-to-end on unconstrained (`m = 0`) problem data**: under the assumptions
of `mta_kl_convergence_of_subdiffKL_unconstrained` and a power KL inequality with
`c_kl * s ^ (1 - ν)` (`0 < c_kl`, `ν ∈ [0, 1)`), the iterate sequence satisfies the
finite-termination (`ν = 0`), R-linear (`ν ∈ (0, p / (p + 1)]`), and sublinear
(`ν ∈ (p / (p + 1), 1)`) convergence rates. -/
theorem mta_kl_lojasiewicz_of_subdiffKL_unconstrained [FiniteDimensional ℝ E]
    {F₀ h : E → ℝ} {F : Fin 0 → E → ℝ} {p q : ℕ} {L_p M_p M η₁ η₂ η₃ c_kl ν : ℝ}
    {L_q M_q : Fin 0 → ℝ} {x : ℕ → E} {u : ℕ → Fin 0 → ℝ} {Λ : ℕ → E}
    (hsmooth : HasSmoothData F₀ h F p q L_p L_q)
    (hsub : HasFeasibleBoundedSublevels F₀ h F) (hpq : p ≤ q)
    (hMp : L_p < M_p) (hM : 0 ≤ M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃)
    (hdesc : ∀ k, IsMTADescent F₀ h p q M_p M (x k) (x (k + 1)))
    (hakkt : ∀ k, IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃
      (x k) (x (k + 1)) (u (k + 1)) (Λ (k + 1)))
    (hc_kl : 0 < c_kl) (hν : ν ∈ Set.Ico (0 : ℝ) 1)
    (hkl_pow : ∀ z,
      (VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) 0) z).Nonempty →
      ∃ U ∈ 𝓝 z, ∃ η_kl > (0 : ℝ),
        VariationalAnalysis.SatisfiesSubdiffKLOn
          (mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) 0) U
          ((mtaLyapunovEReal F₀ h F p q (mtaLyapunovTheta1 L_p M_p) 0) z).toReal η_kl
          (fun s ↦ c_kl * s ^ (1 - ν))) :
    let θ₁ := mtaLyapunovTheta1 L_p M_p
    ∃ xStar : E, ∃ D ξ_star ρ : ℝ, ∃ k₁ : ℕ,
      0 < D ∧ 0 < ρ ∧ 1 ≤ k₁ ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsKKTPoint F₀ h F xStar ∧
      (ν = 0 → ∃ k₀ ≥ k₁, ∀ k ≥ k₀, x k = xStar) ∧
      (ν ∈ Set.Ioc 0 ((p : ℝ) / ((p : ℝ) + 1)) →
        let Γ := mtaKLGamma p q L_p M_p (c_kl * mtaConstC1 p L_p M_p)
          (c_kl * (M / (q.factorial : ℝ))) (c_kl * η₁) D
        let S_k1 := mtaLyapunov F₀ h F p q θ₁ 0 (x k₁) (u k₁) (x (k₁ - 1)) - ξ_star
        Optimization.ConvergesRLinearlyTo x xStar ∧
        ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1) ^ 2)) /
            (1 + Γ ^ ((p : ℝ) / (ν * ((p : ℝ) + 1)))) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^
              (k - (1 + k₁)) * S_k1 ^ ((1 : ℝ) / ((p : ℝ) + 1))) ∧
      (ν ∈ Set.Ioo ((p : ℝ) / ((p : ℝ) + 1)) 1 →
        ∃ α > (0 : ℝ), ∀ k > k₁, ‖x k - xStar‖ ≤
          (ρ * α ^ (1 - ν)) /
            ((k - k₁ : ℕ) : ℝ) ^ (((p : ℝ) * (1 - ν)) / (ν * ((p : ℝ) + 1) - (p : ℝ)))) := by
  intro θ₁
  rcases hasSmoothData_iff.mp hsmooth with ⟨hp, _, hLp_pos, _, _, _, _, _, _, _⟩
  obtain ⟨D, hD_pos, ξ_star, Ω, hΩ_comp, hΩ_ne, hconst, h0_mem, hD, hinfDist0,
      hS_nn, hS_lim, hS_desc, hG_all⟩ :=
    mtaLyapunov_compact_cluster_setup_unconstrained hsmooth hsub hMp hM hη₂ hη₃ hdesc hakkt
  have hex : ∀ z : Ω, ∃ r η : ℝ, 0 < r ∧ 0 < η ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn (mtaLyapunovEReal F₀ h F p q θ₁ 0)
        (Metric.ball z.1 r) ξ_star η (fun s ↦ c_kl * s ^ (1 - ν)) := fun z ↦ by
    obtain ⟨U, hU, η, hη, hsat⟩ := hkl_pow z.1 ⟨0, h0_mem z.1 z.2⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [hconst z.1 z.2, EReal.toReal_coe] at hsat
    exact ⟨r, η, hr, hη, hsat.mono_set hball⟩
  choose r η hr_pos hη_pos hsat using hex
  have hcover : Ω ⊆ ⋃ z : Ω, Metric.ball z.1 (r z / 2) := fun z hz ↦
    Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun z : Ω ↦ Metric.ball z.1 (r z / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hΩ_ne
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw₀)
    exact ⟨z, hz⟩
  let ε : ℝ := s.inf' hs_ne fun z ↦ r z / 2
  let η₀ : ℝ := s.inf' hs_ne fun z ↦ η z
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ half_pos (hr_pos z)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ hη_pos z
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hinfDist0 (Iio_mem_nhds hε_pos))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1
    ((hS_lim.comp (tendsto_add_atTop_nat 1)) (Iio_mem_nhds (lt_min hη₀_pos zero_lt_one)))
  let k₁ : ℕ := max t₀ t₁ + 1
  have hk₁ : 1 ≤ k₁ := by omega
  let S : ℕ → ℝ := fun k ↦ mtaLyapunov F₀ h F p q θ₁ 0 (x k) (u k) (x (k - 1)) - ξ_star
  let G : ℕ → (E × (Fin 0 → ℝ) × E) →L[ℝ] ℝ := fun k ↦
    Classical.choose (hG_all (max k 1) (le_max_right k 1))
  let B₁ : ℝ := c_kl * mtaConstC1 p L_p M_p
  let B₂ : ℝ := c_kl * (M / (q.factorial : ℝ))
  let η₁' : ℝ := c_kl * η₁
  have hB₁_pos : 0 < B₁ := mul_pos hc_kl (mtaConstC1_pos hLp_pos hMp)
  have hB₂_nn : 0 ≤ B₂ := mul_nonneg hc_kl.le (div_nonneg hM (Nat.cast_nonneg _))
  have hB_pos : 0 < B₁ + η₁' + B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ)) := by
    have : 0 ≤ η₁' := mul_nonneg hc_kl.le hη₁
    have : 0 ≤ B₂ * (2 * D) ^ ((q : ℤ) - (p : ℤ)) := mul_nonneg hB₂_nn (by positivity)
    linarith
  have hS_lt : ∀ k ≥ k₁, S k < min η₀ 1 := fun k hk ↦ by
    have hmem := ht₁ (k - 1) (by omega)
    dsimp only [Function.comp_apply, Set.mem_Iio] at hmem
    rwa [Nat.sub_add_cancel (hk₁.trans hk)] at hmem
  have hkl_seq : ∀ k ≥ k₁, 0 < S k →
      1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * (c_kl * ‖G k‖) := fun k hk hSk_pos ↦ by
    have hk1 : 1 ≤ k := hk₁.trans hk
    have hinf_lt : Metric.infDist (x k, u k, x (k - 1)) Ω < ε := by
      have hmem := ht₀ (k - 1) (by omega)
      dsimp only [Set.mem_Iio] at hmem; rwa [Nat.sub_add_cancel hk1] at hmem
    obtain ⟨w_near, hw_near_Ω, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hinf_lt
    obtain ⟨z, hzs, hzw⟩ := Set.mem_iUnion₂.1 (hs_cover hw_near_Ω)
    have hball_mem : (x k, u k, x (k - 1)) ∈ Metric.ball z.1 (r z) := by
      rw [Metric.mem_ball] at hzw ⊢
      have htri := dist_triangle (x k, u k, x (k - 1)) w_near z.1
      have hε_le : ε ≤ r z / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hzs
      linarith
    have hφ_mem : (mtaLyapunovEReal F₀ h F p q θ₁ 0 (x k, u k, x (k - 1))).toReal ∈
        Set.Ioo ξ_star (ξ_star + η z) := by
      have hη_le : η₀ ≤ η z := Finset.inf'_le (f := fun u ↦ η u) hzs
      have hlt : S k < η₀ := (hS_lt k hk).trans_le (min_le_left _ _)
      simp only [mtaLyapunovEReal_apply, EReal.toReal_coe, Set.mem_Ioo]
      dsimp [S] at hSk_pos; constructor <;> linarith
    have hG_mem : G k ∈ VariationalAnalysis.limitingSubdiff
        (mtaLyapunovEReal F₀ h F p q θ₁ 0) (x k, u k, x (k - 1)) := by
      simpa only [G, max_eq_left hk1, Nat.sub_add_cancel hk1] using
        (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).1
    have h1 := (hsat z).2 (x k, u k, x (k - 1)) hball_mem
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_bot _)
      (by rw [mtaLyapunovEReal_apply]; exact EReal.coe_ne_top _) hφ_mem (G k) hG_mem
    simp only [mtaLyapunovEReal_apply, EReal.toReal_coe] at h1
    change 1 ≤ deriv (fun s : ℝ ↦ c_kl * s ^ (1 - ν)) (S k) * ‖G k‖ at h1
    rw [deriv_rpow_one_sub_eq hSk_pos] at h1
    rw [deriv_rpow_one_sub_one hSk_pos]
    linarith [show c_kl * (1 - ν) * S k ^ (-ν) * ‖G k‖ =
      (1 - ν) * S k ^ (-ν) * (c_kl * ‖G k‖) by ring]
  obtain ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hfin, hlin, hsub_rate⟩ :=
    mta_kl_lojasiewicz_rates hp hpq hk₁ hMp hB_pos hB₂_nn
      (fun k _ ↦ (norm_sub_le _ _).trans ((add_le_add (hD k) (hD (k - 1))).trans_eq (by ring)))
      hS_nn hS_lim hS_desc
      (fun k hk ↦ by
        have hk1 : 1 ≤ k := hk₁.trans hk
        have hGn : ‖G k‖ ≤ mtaConstC1 p L_p M_p * ‖x k - x (k - 1)‖ ^ p +
            (M / (q.factorial : ℝ)) * ‖x k - x (k - 1)‖ ^ q +
            η₁ * ‖x k - x (k - 1)‖ ^ min p q := by
          simpa only [G, max_eq_left hk1] using
            (Classical.choose_spec (hG_all (max k 1) (le_max_right k 1))).2
        have hm := mul_le_mul_of_nonneg_left hGn hc_kl.le
        dsimp [B₁, B₂, η₁']; linarith)
      hν hη₀_pos (fun k hk ↦ (hS_lt k hk).trans_le (min_le_left _ _)) hkl_seq
  have hKKT := mtaLyapunov_limit_isKKTPoint_unconstrained hsmooth hsub hMp hM hη₂ hη₃ hD
    hdesc hakkt hx_lim
  refine ⟨xStar, D, ξ_star, ρ, k₁, hD_pos, hρ_pos, hk₁, hsum, hx_lim, hKKT, hfin,
    fun hν_ioc ↦ ⟨(hlin hν_ioc).1, ?_⟩, hsub_rate⟩
  exact (hlin hν_ioc).2.1 ((hS_lt k₁ le_rfl).trans_le (min_le_right _ _)).le

end EndToEndTheorem49Unconstrained

/-! ### 4. Remark 4.10 (`p = q = 1` First-Order Specialization) and Diameter Counterexample -/

section RemarkAndCounterexample

/-- **Remark 4.10** (lines 946–948): when `p = q = 1`, `mtaKLGamma` simplifies to
`(B₁ + η₁ + B₂) ^ 2 * (4 / (M_p - L_p))` (independent of `D`), and Theorem 4.9(2) recovers
the classical first-order KL trichotomy (`ν = 0` finite termination, `ν ∈ (0, 1 / 2]` R-linear
rate, and `ν ∈ (1 / 2, 1)` sublinear rate `O((k - k₁)^(-(1 - ν) / (2 * ν - 1)))`). -/
theorem mta_kl_lojasiewicz_rates_order_one {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℕ → E} {S G_norm : ℕ → ℝ} {L_p M_p B₁ B₂ η₁ D η_kl ν : ℝ} {k₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hMp : L_p < M_p)
    (hB_pos : 0 < B₁ + η₁ + B₂) (hB₂_nn : 0 ≤ B₂)
    (hD : ∀ k ≥ k₁, ‖x k - x (k - 1)‖ ≤ 2 * D)
    (hS_nn : ∀ k ≥ 1, 0 ≤ S k) (hS_lim : Tendsto S atTop (𝓝 0))
    (hdesc : ∀ k ≥ 1,
      ((M_p - L_p) / 4) * (‖x (k + 1) - x k‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2) ≤ S k - S (k + 1))
    (hgrad : ∀ k ≥ k₁, G_norm k ≤ (B₁ + B₂ + η₁) * ‖x k - x (k - 1)‖)
    (hν : ν ∈ Set.Ico (0 : ℝ) 1) (hη_kl : 0 < η_kl) (hS_lt : ∀ k ≥ k₁, S k < η_kl)
    (hkl : ∀ k ≥ k₁, 0 < S k → 1 ≤ deriv (fun s : ℝ ↦ s ^ (1 - ν)) (S k) * G_norm k) :
    let Γ := (B₁ + η₁ + B₂) ^ 2 * (4 / (M_p - L_p))
    mtaKLGamma 1 1 L_p M_p B₁ B₂ η₁ D = Γ ∧
    ∃ xStar : E, ∃ ρ > (0 : ℝ),
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (ν = 0 → ∃ k₀ ≥ k₁, ∀ k ≥ k₀, x k = xStar) ∧
      (ν ∈ Set.Ioc 0 (1 / 2 : ℝ) →
        Optimization.ConvergesRLinearlyTo x xStar ∧
        (S k₁ ≤ 1 → ∀ k > k₁, ‖x k - xStar‖ ≤
          ρ * (Γ ^ (1 / (4 * ν)) / (1 + Γ ^ (1 / (2 * ν))) ^ (1 / 2 : ℝ)) ^
            (k - (1 + k₁)) * S k₁ ^ (1 / 2 : ℝ))) ∧
      (ν ∈ Set.Ioo (1 / 2 : ℝ) 1 →
        ∃ α > (0 : ℝ), ∀ k > k₁, ‖x k - xStar‖ ≤
          (ρ * α ^ (1 - ν)) / ((k - k₁ : ℕ) : ℝ) ^ ((1 - ν) / (2 * ν - 1))) := by
  intro Γ
  have hΓ_eq : mtaKLGamma 1 1 L_p M_p B₁ B₂ η₁ D = Γ := by
    dsimp [mtaKLGamma, Γ]; rw [zpow_zero, mul_one]; norm_num [Nat.factorial_two]
  have hdesc1 : ∀ k ≥ 1,
      ((M_p - L_p) / (2 * (((1 + 1 : ℕ).factorial : ℝ)))) *
          (‖x (k + 1) - x k‖ ^ (1 + 1) + ‖x k - x (k - 1)‖ ^ (1 + 1)) ≤
        S k - S (k + 1) := fun k hk ↦ by
    simpa [Nat.factorial_two, show (2 : ℝ) * 2 = 4 by norm_num] using hdesc k hk
  have hgrad1 : ∀ k ≥ k₁,
      G_norm k ≤ B₁ * ‖x k - x (k - 1)‖ ^ 1 + B₂ * ‖x k - x (k - 1)‖ ^ 1 +
        η₁ * ‖x k - x (k - 1)‖ ^ min 1 1 := fun k hk ↦ by
    simpa [min_self, pow_one] using (hgrad k hk).trans_eq (by ring : (B₁ + B₂ + η₁) * _ = _)
  obtain ⟨xStar, ρ, hρ_pos, hsum, hx_lim, hfin, hlin, hsub_rate⟩ :=
    mta_kl_lojasiewicz_rates (x := x) (S := S) (G_norm := G_norm) (p := 1) (q := 1)
      le_rfl le_rfl hk₁ hMp (by simpa using hB_pos) hB₂_nn hD hS_nn hS_lim hdesc1 hgrad1 hν
      hη_kl hS_lt hkl
  refine ⟨hΓ_eq, xStar, ρ, hρ_pos, hsum, hx_lim, hfin, fun hν_ioc ↦ ?_, fun hν_ioo ↦ ?_⟩
  · have hν_ioc' : ν ∈ Set.Ioc 0 (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hν_ioc
    obtain ⟨hrlin, hb, _⟩ := hlin hν_ioc'
    refine ⟨hrlin, fun hSk1 k hk ↦ ?_⟩
    have h1 := hb hSk1 k hk
    rw [hΓ_eq] at h1
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show ν * 4 = 4 * ν by ring, show ν * 2 = 2 * ν by ring] using h1
  · have hν_ioo' : ν ∈ Set.Ioo (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1)) 1 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hν_ioo
    simpa [show (1 : ℝ) + 1 = 2 by norm_num, show ν * 2 - 1 = 2 * ν - 1 by ring] using
      hsub_rate hν_ioo'

/-- **Counterexample justifying `(2 * D) ^ (q - p)` over `D ^ (q - p)` in Theorem 4.9**
(lines 833, 884, 913, 919): on `EuclideanSpace ℝ (Fin 1)`, the bounded iterate sequence
`x 0 = D • e₀`, `x (k + 1) = (-D) • e₀` satisfies `‖x k‖ ≤ D` for all `k` yet
`‖x 1 - x 0‖ = 2 * D`, so for any `p < q`, `0 < D`, and `0 < B₂`, the `D ^ (q - p)` bound is
strictly smaller than `B₁ * ‖x 1 - x 0‖ ^ p + B₂ * ‖x 1 - x 0‖ ^ q + η₁ * ‖x 1 - x 0‖ ^ min p q`.
-/
theorem counterexample_theorem4_9_diameter_two {p q : ℕ} (hpq : p < q) {B₁ B₂ η₁ D : ℝ}
    (hD : 0 < D) (hB₂ : 0 < B₂) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ k, ‖x k‖ ≤ D) ∧
      ‖x 1 - x 0‖ = 2 * D ∧
      (B₁ + η₁ + B₂ * D ^ (q - p)) * ‖x 1 - x 0‖ ^ p <
        B₁ * ‖x 1 - x 0‖ ^ p + B₂ * ‖x 1 - x 0‖ ^ q + η₁ * ‖x 1 - x 0‖ ^ min p q := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then D • e0 else (-D) • e0
  have hx_norm : ∀ k, ‖x k‖ ≤ D := fun k ↦ by
    dsimp [x]; split_ifs <;> simp [norm_smul, he0, abs_of_pos hD]
  have hstep : ‖x 1 - x 0‖ = 2 * D := by
    have hdiff : x 1 - x 0 = (-2 * D) • e0 := by dsimp [x]; simp; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, show -2 * D = -(2 * D) by ring, abs_neg,
      abs_of_pos (by positivity), he0, mul_one]
  refine ⟨x, hx_norm, hstep, ?_⟩
  rw [hstep, min_eq_left hpq.le]
  have hpow_lt : D ^ (q - p) < (2 * D) ^ (q - p) :=
    pow_lt_pow_left₀ (by linarith) hD.le (by omega)
  have hpow_p : 0 < (2 * D) ^ p := pow_pos (by positivity) p
  have hq_split : (2 * D) ^ q = (2 * D) ^ (q - p) * (2 * D) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hpq.le]
  rw [hq_split]
  nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt hB₂) hpow_p]

end RemarkAndCounterexample

end Papers.arxiv_2402_15022
