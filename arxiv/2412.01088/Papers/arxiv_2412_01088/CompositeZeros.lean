module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Ishfaq Dar, Suhail Gulzar,
   "On the zeros of certain composite polynomials and an operator preserving inequalities",
   arXiv:2412.01088v1, https://arxiv.org/abs/2412.01088v1, DOI:
   https://doi.org/10.1007/s11139-020-00261-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Norm
public import Papers.arxiv_2412_01088.Defs

import PaperLib.Analysis.Polynomial.BernsteinLax
import PaperLib.Analysis.Polynomial.CircleModulus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2412_01088.AzizCoincidence

/-!
# Zero Location of Composite Polynomials and Operator Domination Inequalities

This module formalizes Section 1's composite zero-location theorems (Theorem 1 and Marden's
Theorem A), the exterior polynomial-domination inequality for `ratherOperator` (Theorem 2), the
monomial upper bound (Corollary 1), and the higher-order Bernstein derivative bound (Remark 1) of
Rather, Dar, and Gulzar (`arXiv:2412.01088`).

## Main declarations

* `Papers.«arxiv-2412.01088».coeff_mardenCompositeLinearMap_self`: $n$th coefficient formula for the
  composite polynomial $h$.
* `Papers.«arxiv-2412.01088».degree_mardenCompositeLinearMap_eq`: exact degree $n$ of $h$ under
  $\sigma \ne 0$ and the circular-region hypothesis on `mardenMultiplierPoly`.
* `Papers.«arxiv-2412.01088».composite_zeros_disk`: Theorem 1 (`\label{th1}`), showing all zeros
  of $h$ lie in $|w| \le r \max(1, s)$.
* `Papers.«arxiv-2412.01088».marden_composite_zeros_disk`: Theorem A (`\label{thmx}`), Marden's
  equal-degree specialization $m = n$.
* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le_of_norm_eval_le_sphere`: Theorem 2
  (`\label{th2}`), $|N[P](z)| \le |N[f](z)|$ on $|z| \ge 1$, together with sharpness
  `ratherOperator_exp_I_mul_eq`.
* `Papers.«arxiv-2412.01088».ratherOperator_norm_eval_le`: Corollary 1 (`\label{co1}`),
  $|N[P](z)| \le |N[X^n](z)| \|P\|_{\mathbb{T}}$ on $|z| \ge 1$, together with sharpness
  `ratherOperator_monomial_sharp`.
* `Papers.«arxiv-2412.01088».norm_eval_iterate_derivative_le_circleSupNorm`: Remark 1
  (`\label{rm1}`), $|P^{(m)}(z)| \le |(z^n)^{(m)}| \|P\|_{\mathbb{T}}$ for $|z| \ge 1$.

## Source correspondence

* `main.tex`: Theorem A (`thmx`), Theorem 1 (`\label{th1}`),
  Theorem 2 (`\label{th2}`), Corollary 1 (`\label{co1}`), Remark 1 (`\label{rm1}`).
-/

public section

namespace Papers.arxiv_2412_01088

open Polynomial
open scoped Polynomial

private lemma iterate_derivative_eq_zero_of_degree_le {R : Type*} [CommRing R]
    {p : R[X]} {n k : ℕ} (hp : p.degree ≤ (n : WithBot ℕ)) (hk : n < k) :
    derivative^[k] p = 0 := by
  ext m
  rw [coeff_iterate_derivative_eq_descFactorial, coeff_zero]
  have hm : p.coeff (m + k) = 0 :=
    (degree_le_iff_forall_coeff_gt_eq_zero p n).mp hp (m + k) (by omega)
  rw [hm, mul_zero]

private lemma mardenCompositeLinearMap_min {n : ℕ} (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) {f : ℂ[X]}
    (hf : f.degree ≤ (n : WithBot ℕ)) :
    mardenCompositeLinearMap m lam σ f = mardenCompositeLinearMap (min m n) lam σ f := by
  rw [mardenCompositeLinearMap_apply, mardenCompositeLinearMap_apply]
  rcases le_or_gt m n with hmn | hnm
  · rw [min_eq_left hmn]
  · rw [min_eq_right hnm.le]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn ↦ ?_
    have hlt : n < k := by
      rw [Finset.mem_range] at hk hkn
      omega
    rw [iterate_derivative_eq_zero_of_degree_le hf hlt, mul_zero]

private lemma mardenMultiplierPoly_min (n m : ℕ) (lam : ℕ → ℂ) :
    mardenMultiplierPoly n m lam = mardenMultiplierPoly n (min m n) lam := by
  ext k
  rw [coeff_mardenMultiplierPoly, coeff_mardenMultiplierPoly]
  by_cases hk : k ≤ min m n
  · have hkm : k ≤ m := hk.trans (min_le_left m n)
    simp [hk, hkm]
  · rw [ite_eq_right hk]
    split_ifs with hkm
    · have hlt : n < k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · rfl

/-- The `n`th coefficient of the composite polynomial `mardenCompositeLinearMap m lam σ f` is
`f.coeff n * (mardenMultiplierPoly n m lam).eval σ`. -/
theorem coeff_mardenCompositeLinearMap_self (n m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) (f : ℂ[X]) :
    (mardenCompositeLinearMap m lam σ f).coeff n =
      f.coeff n * (mardenMultiplierPoly n m lam).eval σ := by
  rw [mardenCompositeLinearMap_apply, finsetSum_coeff, eval_mardenMultiplierPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hkn
  · have hfac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hcomb : (Nat.descFactorial n k : ℂ) / (Nat.factorial k : ℂ) = (Nat.choose n k : ℂ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfac]
    rw [coeff_iterate_derivative_eq_descFactorial, Nat.sub_add_cancel hkn]
    calc
      lam k / (Nat.factorial k : ℂ) *
          (σ ^ k * ((Nat.descFactorial n k : ℂ) * f.coeff n))
          = f.coeff n * (((Nat.descFactorial n k : ℂ) / (Nat.factorial k : ℂ)) *
              lam k * σ ^ k) := by ring
      _ = f.coeff n * ((Nat.choose n k : ℂ) * lam k * σ ^ k) := by rw [hcomb]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.choose_eq_zero_of_lt hlt]
    ring

/-- Under `f.degree = n`, `σ ≠ 0`, and the circular-region zero hypothesis on
`mardenMultiplierPoly n m lam`, the composite polynomial `mardenCompositeLinearMap m lam σ f`
has exact degree `n`. -/
theorem degree_mardenCompositeLinearMap_eq {n m : ℕ} {f : ℂ[X]}
    (hf_deg : f.degree = (n : WithBot ℕ)) {lam : ℕ → ℂ} {σ : ℂ} (hσ : σ ≠ 0) {s : ℝ}
    (hg_roots : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ s * ‖z - σ‖) :
    (mardenCompositeLinearMap m lam σ f).degree = (n : WithBot ℕ) := by
  refine le_antisymm (degree_mardenCompositeLinearMap_le m lam σ hf_deg.le)
    (le_degree_of_ne_zero ?_)
  have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
  have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf_deg
  have hfn_ne : f.coeff n ≠ 0 := by rw [← hf_nat]; exact leadingCoeff_ne_zero.mpr hf0
  have hg_ne := eval_mardenMultiplierPoly_ne_zero_of_norm_le hσ hg_roots
  rw [coeff_mardenCompositeLinearMap_self]
  exact mul_ne_zero hfn_ne hg_ne

private lemma exists_root_tuple_of_natDegree_eq {f : ℂ[X]} (hf0 : f ≠ 0) {n : ℕ}
    (hn : f.natDegree = n) :
    ∃ ζ : Fin n → ℂ, (∀ i : Fin n, f.eval (ζ i) = 0) ∧
      f = C (f.coeff n) * ∏ i : Fin n, (X - C (ζ i)) := by
  have hcard : f.roots.card = n := IsAlgClosed.card_roots_eq_natDegree.trans hn
  have hlist : ∀ (l : List ℂ) (k : ℕ), l.length = k →
      ∃ ζ : Fin k → ℂ, (∀ i, ζ i ∈ l) ∧
        (∏ i : Fin k, (X - C (ζ i))) = (l.map fun α ↦ X - C α).prod := by
    intro l
    induction l with
    | nil =>
      intro k hk
      subst hk
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    | cons a t ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ m =>
        obtain ⟨ζ, hmem, hprod⟩ := ih m (by simpa using hk)
        refine ⟨Fin.cons a ζ, fun i ↦ ?_, ?_⟩
        · refine Fin.cases (by simp) (fun j ↦ List.mem_cons_of_mem a (hmem j)) i
        · rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp_rw [Fin.cons_succ]
          rw [hprod, List.map_cons, List.prod_cons]
  obtain ⟨ζ, hmem, hprod⟩ := hlist f.roots.toList n (by simpa using hcard)
  refine ⟨ζ, fun i ↦ ?_, ?_⟩
  · exact (mem_roots hf0).mp (Multiset.mem_toList.mp (hmem i))
  · conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, leadingCoeff, hn]
    rw [← Multiset.coe_toList f.roots, Multiset.map_coe, Multiset.prod_coe, hprod]

/-- **Theorem 1** (`arXiv:2412.01088`, `\label{th1}`): if `f` has degree `n` and all its complex
zeros lie in `‖z‖ ≤ r`, `σ ≠ 0`, `s > 0`, and all zeros of `mardenMultiplierPoly n m lam` lie in
`‖z‖ ≤ s * ‖z - σ‖`, then all complex zeros of `mardenCompositeLinearMap m lam σ f` lie in
`‖w‖ ≤ r * max 1 s`. -/
theorem composite_zeros_disk {n m : ℕ} {f : ℂ[X]} (hf_deg : f.degree = (n : WithBot ℕ))
    {lam : ℕ → ℂ} {σ : ℂ} (hσ : σ ≠ 0) {r s : ℝ} (hs : 0 < s)
    (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ r)
    (hg_roots : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ s * ‖z - σ‖) :
    ∀ w : ℂ, (mardenCompositeLinearMap m lam σ f).eval w = 0 → ‖w‖ ≤ r * max 1 s := by
  rcases eq_or_ne n 0 with rfl | hn0
  · intro w hw
    have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
    have hfc : f = C (f.coeff 0) := eq_C_of_degree_le_zero hf_deg.le
    have hf_coeff0 : f.coeff 0 ≠ 0 := by
      have hnat : f.natDegree = 0 := natDegree_eq_of_degree_eq_some hf_deg
      rw [← hnat]
      exact leadingCoeff_ne_zero.mpr hf0
    have hg0 : (mardenMultiplierPoly 0 m lam).eval σ = lam 0 := by
      rw [mardenMultiplierPoly_min, min_zero, eval_mardenMultiplierPoly, Finset.sum_range_one]
      simp
    have hlam0 : lam 0 ≠ 0 := by
      rw [← hg0]
      exact eval_mardenMultiplierPoly_ne_zero_of_norm_le hσ hg_roots
    rw [hfc, mardenCompositeLinearMap_C, eval_C] at hw
    exact absurd hw (mul_ne_zero hlam0 hf_coeff0)
  · intro w hw
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set m' : ℕ := min m n
    have hm' : m' ≤ n := min_le_right m n
    have hf0 : f ≠ 0 := degree_ne_bot.mp (hf_deg ▸ WithBot.coe_ne_bot)
    have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf_deg
    have hfn_ne : f.coeff n ≠ 0 := by rw [← hf_nat]; exact leadingCoeff_ne_zero.mpr hf0
    obtain ⟨ζ, hζ_root, hfac⟩ := exists_root_tuple_of_natDegree_eq hf0 hf_nat
    have hr0 : 0 ≤ r :=
      (norm_nonneg (ζ ⟨0, hn⟩)).trans (hf_roots (ζ ⟨0, hn⟩) (hζ_root ⟨0, hn⟩))
    have hball : ∀ i : Fin n, ζ i ∈ Metric.closedBall (0 : ℂ) r := fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hf_roots (ζ i) (hζ_root i)
    let G := mardenCompositeMultiPoly n m' lam σ (f.coeff n) w
    obtain ⟨α, hα_ball, hα_eq⟩ := aziz_coincidence
      (isSymmetric_mardenCompositeMultiPoly n m' lam σ (f.coeff n) w)
      (degreeOf_mardenCompositeMultiPoly_le_one n m' lam σ (f.coeff n) w) hr0 hball
    have hα_norm : ‖α‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hα_ball
    have hw_min : (mardenCompositeLinearMap m' lam σ f).eval w = 0 := by
      rwa [← mardenCompositeLinearMap_min m lam σ hf_deg.le]
    have hG_zero : MvPolynomial.eval (fun _ ↦ α) G = 0 := by
      rw [hα_eq, eval_mardenCompositeMultiPoly_eq hm' lam σ (f.coeff n) w ζ hfac, hw_min]
    by_cases hwα : w = α
    · subst hwα
      exact hα_norm.trans (le_mul_of_one_le_right hr0 (le_max_left 1 s))
    · have hdiag := eval_diag_mardenCompositeMultiPoly_of_ne hm' lam σ (f.coeff n) w α hwα
      rw [show mardenCompositeMultiPoly n m' lam σ (f.coeff n) w = G from rfl, hG_zero, eq_comm,
        mul_eq_zero] at hdiag
      have hsub_ne : (w - α) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hwα)
      have hmul_ne : f.coeff n * (w - α) ^ n ≠ 0 := mul_ne_zero hfn_ne hsub_ne
      have hg_eval0 : (mardenMultiplierPoly n m lam).eval (σ * w / (w - α)) = 0 := by
        rw [mardenMultiplierPoly_min]
        exact hdiag.resolve_left hmul_ne
      set β : ℂ := σ * w / (w - α)
      have hβ_le : ‖β‖ ≤ s * ‖β - σ‖ := hg_roots β hg_eval0
      have hβσ : β - σ ≠ 0 := sub_ne_zero.mpr fun h ↦
        eval_mardenMultiplierPoly_ne_zero_of_norm_le hσ hg_roots (h ▸ hg_eval0)
      have hrel : (β - σ) * w = α * β := by
        dsimp only [β]
        have hwa : w - α ≠ 0 := sub_ne_zero.mpr hwα
        field_simp [hwa]
        ring
      have hw_eq : w = α * β / (β - σ) := eq_div_of_mul_eq hβσ (by rw [mul_comm, hrel])
      have hβσ_pos : 0 < ‖β - σ‖ := norm_pos_iff.mpr hβσ
      have hw_le_sα : ‖w‖ ≤ s * ‖α‖ := by
        rw [hw_eq, norm_div, norm_mul]
        rw [div_le_iff₀ hβσ_pos]
        calc
          ‖α‖ * ‖β‖ ≤ ‖α‖ * (s * ‖β - σ‖) :=
            mul_le_mul_of_nonneg_left hβ_le (norm_nonneg α)
          _ = s * ‖α‖ * ‖β - σ‖ := by ring
      calc
        ‖w‖ ≤ s * ‖α‖ := hw_le_sα
        _ ≤ s * r := mul_le_mul_of_nonneg_left hα_norm hs.le
        _ = r * s := by ring
        _ ≤ r * max 1 s := mul_le_mul_of_nonneg_left (le_max_right 1 s) hr0

/-- **Theorem A** (Marden's theorem, `arXiv:2412.01088`, `thmx`): equal-degree specialization
`m = n` of Theorem 1. -/
theorem marden_composite_zeros_disk {n : ℕ} {f : ℂ[X]} (hf_deg : f.degree = (n : WithBot ℕ))
    {lam : ℕ → ℂ} {σ : ℂ} (hσ : σ ≠ 0) {r s : ℝ} (hs : 0 < s)
    (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ r)
    (hg_roots : ∀ z : ℂ, (mardenMultiplierPoly n n lam).eval z = 0 → ‖z‖ ≤ s * ‖z - σ‖) :
    ∀ w : ℂ, (mardenCompositeLinearMap n lam σ f).eval w = 0 → ‖w‖ ≤ r * max 1 s :=
  composite_zeros_disk hf_deg hσ hs hf_roots hg_roots

private lemma ratherOperator_norm_eval_le_of_sphere_of_one_lt {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {f P : ℂ[X]} (hf_deg : f.degree = (n : WithBot ℕ))
    (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ 1) (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hle : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖f.eval z‖) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤ ‖(ratherOperator n m lam f).eval z‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hf_c : f = C (f.coeff 0) := eq_C_of_degree_le_zero hf_deg.le
    have hP_c : P = C (P.coeff 0) := eq_C_of_degree_le_zero hP_deg
    have h1 := hle 1 (by simp)
    rw [hf_c, hP_c, eval_C, eval_C] at h1
    rw [hf_c, hP_c, ratherOperator_C, ratherOperator_C, eval_C, eval_C, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg (lam 0))
  · have hσ : (n : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn0) two_ne_zero
    have hφ1 : ∀ w : ℂ, (mardenMultiplierPoly n m lam).eval w = 0 →
        ‖w‖ ≤ 1 * ‖w - (n : ℂ) / 2‖ := fun w hw ↦ by simpa using hφ w hw
    rcases exists_eq_C_mul_or_factor_sphere_lt hf_deg hP_deg zero_lt_one hf_roots hle with
      ⟨c, hc, rfl⟩ |
      ⟨m₀, f₁, f₂, p₁, hm₀_lt, hf_eq, hP_eq, hf₁_deg, hf₂_deg, hp₁_deg, hf₁_roots, hf₂_roots,
        hpf_le⟩
    · rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc
    · have hNf_ne : (ratherOperator n m lam f).eval z ≠ 0 := fun h0 ↦ by
        have hloc := composite_zeros_disk hf_deg hσ zero_lt_one hf_roots hφ1 z
          (by simpa [ratherOperator_def] using h0)
        rw [max_self, mul_one] at hloc
        linarith
      by_contra! hgt
      set γ : ℂ := (ratherOperator n m lam P).eval z / (ratherOperator n m lam f).eval z
      have hγ_gt : 1 < ‖γ‖ := by
        dsimp only [γ]
        rw [norm_div]
        exact (one_lt_div (norm_pos_iff.mpr hNf_ne)).mpr hgt
      obtain ⟨hsub_deg, hsub_roots⟩ := degree_sub_C_mul_and_norm_lt_of_one_lt_norm hf₂_deg hp₁_deg
        zero_lt_one hf₂_roots hpf_le hγ_gt
      let Q : ℂ[X] := P - C γ * f
      have hQ_fac : Q = (p₁ - C γ * f₂) * f₁ := by
        dsimp only [Q]
        rw [hP_eq, hf_eq]
        ring
      have hQ_deg : Q.degree = (n : WithBot ℕ) := by
        rw [hQ_fac, degree_mul, hsub_deg, hf₁_deg]
        norm_cast
        exact Nat.sub_add_cancel hm₀_lt.le
      have hQ_roots : ∀ w : ℂ, Q.eval w = 0 → ‖w‖ ≤ 1 := fun w hw ↦ by
        rw [hQ_fac, eval_mul, mul_eq_zero] at hw
        rcases hw with hw1 | hw2
        · exact (hsub_roots w hw1).le
        · exact (hf₁_roots w hw2).le
      have hNQ_eval : (ratherOperator n m lam Q).eval z = 0 := by
        have hlin : ratherOperator n m lam Q =
            ratherOperator n m lam P - γ • ratherOperator n m lam f := by
          simp only [Q, map_sub, ← smul_eq_C_mul, map_smul]
        rw [hlin, eval_sub, eval_smul, smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hNf_ne).symm
      have hloc := composite_zeros_disk hQ_deg hσ zero_lt_one hQ_roots hφ1 z
        (by simpa [ratherOperator_def] using hNQ_eval)
      rw [max_self, mul_one] at hloc
      linarith

/-- **Theorem 2** (`arXiv:2412.01088`, `\label{th2}`): if `f` has degree `n` with all zeros in
`‖z‖ ≤ 1`, `P` has degree at most `n` with `‖P(z)‖ ≤ ‖f(z)‖` on `‖z‖ = 1`, and
`mardenMultiplierPoly n m lam` has all zeros in `‖z‖ ≤ ‖z - n/2‖`, then
`‖(ratherOperator n m lam P).eval z‖ ≤ ‖(ratherOperator n m lam f).eval z‖` for `1 ≤ ‖z‖`. -/
theorem ratherOperator_norm_eval_le_of_norm_eval_le_sphere {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {f P : ℂ[X]} (hf_deg : f.degree = (n : WithBot ℕ))
    (hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ 1) (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hle : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖f.eval z‖) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤ ‖(ratherOperator n m lam f).eval z‖ := by
  rcases eq_or_lt_of_le hz with hz1 | hz_gt
  · have hcont_lhs : ContinuousAt (fun t : ℝ ↦ ‖(ratherOperator n m lam P).eval ((t : ℂ) * z)‖)
        1 := by fun_prop
    have hcont_rhs : ContinuousAt (fun t : ℝ ↦ ‖(ratherOperator n m lam f).eval ((t : ℂ) * z)‖)
        1 := by fun_prop
    have hev : ∀ᶠ t : ℝ in nhdsWithin 1 (Set.Ioi 1),
        ‖(ratherOperator n m lam P).eval ((t : ℂ) * z)‖ ≤
          ‖(ratherOperator n m lam f).eval ((t : ℂ) * z)‖ := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have ht_gt : 1 < t := ht
      have htz : 1 < ‖(t : ℂ) * z‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (zero_le_one.trans ht_gt.le), ← hz1, mul_one]
        exact ht_gt
      exact ratherOperator_norm_eval_le_of_sphere_of_one_lt hφ hf_deg hf_roots hP_deg hle htz
    simpa using le_of_tendsto_of_tendsto hcont_lhs.continuousWithinAt hcont_rhs.continuousWithinAt
      hev
  · exact ratherOperator_norm_eval_le_of_sphere_of_one_lt hφ hf_deg hf_roots hP_deg hle hz_gt

/-- Sharpness of Theorem 2 (`\label{th2}`): `P = C (Complex.exp (α * I)) * f` satisfies the degree
and unit-circle hypotheses and achieves equality everywhere on `ℂ`. -/
theorem ratherOperator_exp_I_mul_eq (n m : ℕ) (lam : ℕ → ℂ) (α : ℝ) (f : ℂ[X]) :
    (C (Complex.exp ((α : ℂ) * Complex.I)) * f).degree ≤ f.degree ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(C (Complex.exp ((α : ℂ) * Complex.I)) * f).eval z‖ ≤ ‖f.eval z‖) ∧
      ∀ z : ℂ, ‖(ratherOperator n m lam (C (Complex.exp ((α : ℂ) * Complex.I)) * f)).eval z‖ =
        ‖(ratherOperator n m lam f).eval z‖ := by
  have hexp_norm : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I α
  refine ⟨?_, fun z _ ↦ ?_, fun z ↦ ?_⟩
  · rw [← smul_eq_C_mul]
    exact degree_smul_le _ _
  · rw [eval_mul, eval_C, norm_mul, hexp_norm, one_mul]
  · rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, norm_mul, hexp_norm, one_mul]

/-- **Corollary 1** (`arXiv:2412.01088`, `\label{co1}`): for `P` of degree at most `n` and
`mardenMultiplierPoly n m lam` having all zeros in `‖z‖ ≤ ‖z - n/2‖`,
`‖(ratherOperator n m lam P).eval z‖ ≤ ‖(ratherOperator n m lam (X ^ n)).eval z‖ * P.circleSupNorm`
for all `1 ≤ ‖z‖`. -/
theorem ratherOperator_norm_eval_le {n m : ℕ} {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(ratherOperator n m lam P).eval z‖ ≤
      ‖(ratherOperator n m lam (X ^ n)).eval z‖ * P.circleSupNorm := by
  by_cases hP0 : P = 0
  · simp [hP0]
  have hM : 0 < P.circleSupNorm := circleSupNorm_pos_iff.mpr hP0
  let f : ℂ[X] := C (P.circleSupNorm : ℂ) * X ^ n
  have hf_deg : f.degree = (n : WithBot ℕ) := by
    dsimp only [f]
    rw [degree_C_mul (Complex.ofReal_ne_zero.mpr hM.ne'), degree_X_pow]
  have hf_roots : ∀ w : ℂ, f.eval w = 0 → ‖w‖ ≤ 1 := by
    intro w hw
    dsimp only [f] at hw
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero] at hw
    have hw_pow : w ^ n = 0 := hw.resolve_left (Complex.ofReal_ne_zero.mpr hM.ne')
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hw_pow
    · simp [pow_eq_zero_iff hn0 |>.mp hw_pow]
  have hle : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖f.eval w‖ := by
    intro w hw
    dsimp only [f]
    rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hw, one_pow, mul_one,
      Complex.norm_of_nonneg hM.le]
    exact norm_eval_le_circleSupNorm_of_norm_eq_one hw
  have hmain := ratherOperator_norm_eval_le_of_norm_eval_le_sphere hφ hf_deg hf_roots hP_deg hle hz
  have hf_op :
      ratherOperator n m lam f = (P.circleSupNorm : ℂ) • ratherOperator n m lam (X ^ n) := by
    dsimp only [f]
    rw [← smul_eq_C_mul, map_smul]
  rw [hf_op, eval_smul, smul_eq_mul, norm_mul, Complex.norm_of_nonneg hM.le, mul_comm] at hmain
  exact hmain

/-- Sharpness of Corollary 1 (`\label{co1}`): for `0 ≤ M` and `α : ℝ`, the polynomial
`P = C (Complex.exp (α * I) * M) * X ^ n` has degree at most `n`, `P.circleSupNorm = M`, and
attains equality identically for all `z : ℂ`. -/
theorem ratherOperator_monomial_sharp (n m : ℕ) (lam : ℕ → ℂ) (α : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let P : ℂ[X] := C (Complex.exp ((α : ℂ) * Complex.I) * (M : ℂ)) * X ^ n
    P.degree ≤ (n : WithBot ℕ) ∧ P.circleSupNorm = M ∧
      ∀ z : ℂ, ‖(ratherOperator n m lam P).eval z‖ =
        ‖(ratherOperator n m lam (X ^ n)).eval z‖ * P.circleSupNorm := by
  intro P
  have hexp : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hnorm_c : ‖Complex.exp ((α : ℂ) * Complex.I) * (M : ℂ)‖ = M := by
    rw [norm_mul, hexp, one_mul, Complex.norm_of_nonneg hM]
  have hcircle : P.circleSupNorm = M := by
    dsimp only [P]
    rw [circleSupNorm_C_mul, circleSupNorm_X_pow, mul_one, hnorm_c]
  refine ⟨?_, hcircle, fun z ↦ ?_⟩
  · dsimp only [P]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans (degree_X_pow_le n)
  · dsimp only [P]
    rw [hcircle, ← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, norm_mul, hnorm_c, mul_comm]

/-- **Remark 1** (`arXiv:2412.01088`, `\label{rm1}`): higher-order exterior Bernstein inequality,
for any `P` of degree at most `n`, any `m : ℕ`, and `1 ≤ ‖z‖`,
`‖(derivative^[m] P).eval z‖ ≤ ‖(derivative^[m] (X ^ n)).eval z‖ * P.circleSupNorm`. -/
theorem norm_eval_iterate_derivative_le_circleSupNorm {n : ℕ} (m : ℕ) {P : ℂ[X]}
    (hP_deg : P.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(derivative^[m] P).eval z‖ ≤
      ‖(derivative^[m] (X ^ n : ℂ[X])).eval z‖ * P.circleSupNorm := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Function.iterate_zero_apply, Function.iterate_zero_apply, eval_pow, eval_X, norm_pow]
    have hmax : max 1 ‖z‖ = ‖z‖ := max_eq_right hz
    have hbw := norm_eval_le_max_one_norm_pow_mul_circleSupNorm
      ((degree_le_iff_forall_coeff_gt_eq_zero P n).mp hP_deg) z
    rwa [hmax] at hbw
  · rcases lt_or_ge n m with hnm | hmn
    · rw [iterate_derivative_eq_zero_of_degree_le hP_deg hnm, eval_zero, norm_zero]
      exact mul_nonneg (norm_nonneg _) (circleSupNorm_nonneg P)
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      let lam : ℕ → ℂ := fun i ↦ if i = m then 1 else 0
      have hφ := eval_mardenMultiplierPoly_single_norm_le hm_pos hmn
      have hcor := ratherOperator_norm_eval_le hφ hP_deg hz
      rw [eval_ratherOperator_single, eval_ratherOperator_single, norm_mul, norm_mul,
        mul_assoc] at hcor
      have hn_ne : (n : ℂ) / 2 ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hfac_pos : 0 < ‖((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ)‖ := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_pos (pow_pos (norm_pos_iff.mpr (mul_ne_zero hn_ne hz0)) m)
          (Nat.cast_pos.mpr (Nat.factorial_pos m))
      exact le_of_mul_le_mul_left hcor hfac_pos

/-- Concrete joint non-vacuity witness for Theorem 1 (`\label{th1}`) and Theorem 2
(`\label{th2}`): with `n = 2`, `m = 1`, `lam i = if i = 0 then 1 else if i = 1 then 1 / 2 else 0`,
`f = X ^ 2 - C (1 / 4)`, and `P = C (3 / 4) * X`, all hypotheses of Theorems 1 and 2 are jointly
satisfied (`(ratherOperator 2 1 lam f).eval z = 2 * z ^ 2 - 1 / 4` and
`(ratherOperator 2 1 lam P).eval z = 9 / 8 * z`). -/
theorem composite_zeros_nonvacuity_witness :
    let lam : ℕ → ℂ := fun i ↦ if i = 0 then 1 else if i = 1 then 1 / 2 else 0
    let f : ℂ[X] := X ^ 2 - C (1 / 4)
    let P : ℂ[X] := C (3 / 4) * X
    f.degree = (2 : WithBot ℕ) ∧
      (∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ 1) ∧
      (∀ z : ℂ, (mardenMultiplierPoly 2 1 lam).eval z = 0 → ‖z‖ ≤ ‖z - (2 : ℂ) / 2‖) ∧
      P.degree ≤ (2 : WithBot ℕ) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖f.eval z‖) ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ →
        ‖(ratherOperator 2 1 lam P).eval z‖ ≤ ‖(ratherOperator 2 1 lam f).eval z‖) := by
  intro lam f P
  have hf_deg : f.degree = (2 : WithBot ℕ) := by
    dsimp only [f]
    compute_degree!
  have hf_roots : ∀ z : ℂ, f.eval z = 0 → ‖z‖ ≤ 1 := by
    intro z hz
    dsimp only [f] at hz
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
    have hsq : ‖z‖ ^ 2 = 1 / 4 := by
      rw [← norm_pow, hz]
      norm_num
    nlinarith [norm_nonneg z]
  have hφ : ∀ z : ℂ, (mardenMultiplierPoly 2 1 lam).eval z = 0 → ‖z‖ ≤ ‖z - (2 : ℂ) / 2‖ := by
    intro z hz
    rw [eval_mardenMultiplierPoly, Finset.sum_range_succ, Finset.sum_range_one] at hz
    simp only [lam, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      one_ne_zero, Nat.choose_one_right, Nat.cast_ofNat, pow_one] at hz
    have hz1 : z = -1 := by linear_combination hz
    subst hz1
    norm_num
  have hP_deg : P.degree ≤ (2 : WithBot ℕ) := by
    dsimp only [P]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans (degree_X_le.trans (by decide))
  have hle : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ ‖f.eval z‖ := by
    intro z hz
    dsimp only [P, f]
    rw [eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_X, eval_C, norm_mul, hz, mul_one]
    have hnorm34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    have hnorm14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hrev := norm_sub_norm_le (z ^ 2) (1 / 4 : ℂ)
    rw [norm_pow, hz, one_pow, hnorm14] at hrev
    rw [hnorm34]
    linarith
  exact ⟨hf_deg, hf_roots, hφ, hP_deg, hle, fun z hz ↦
    ratherOperator_norm_eval_le_of_norm_eval_le_sphere hφ hf_deg hf_roots hP_deg hle hz⟩

end Papers.arxiv_2412_01088

end
