module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Bhunia, Raj Kumar Nayak, "Numerical
   Radius Inequalities via Orlicz function", arXiv:2408.12848v1, https://arxiv.org/abs/2408.12848.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2408_12848.OrliczPrelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power and Nilpotent Numerical Radius Bounds via Orlicz Functions

This module formalizes the multi-vector Buzano extension, the Orlicz power numerical radius
inequalities, the exponential/logarithmic power and nilpotent numerical radius bounds, a
non-vacuous two-dimensional nilpotent sharpness witness, and compiling discrepancy counterexamples
for Pintu Bhunia and Raj Kumar Nayak, *Numerical Radius Inequalities via Orlicz function*
(`arXiv:2408.12848v1`).

## Main declarations

- `Papers.arxiv_2408_12848.extended_buzano`: multi-vector extension of Buzano's inequality for
  $n \ge 2$ vectors and a unit vector $e$.
- `Papers.arxiv_2408_12848.orlicz_numericalRadius_pow_le`: Orlicz bound on $\phi(w^n(T))$ in
  terms of $\phi(w(T^n))$, $\phi(\|T^k\| \|T\|^{n - k})$, and $\phi(\|T\|^n)$.
- `Papers.arxiv_2408_12848.exp_numericalRadius_le_rpow_log`,
  `Papers.arxiv_2408_12848.exp_numericalRadius_le_sqrt_log`: logarithmic-exponential upper
  bounds on $w(T)$ for $n \ge 2$ and $n = 2$.
- `Papers.arxiv_2408_12848.nilpotent_numericalRadius_le`: upper bound on $w(T)$ for nilpotent
  operators satisfying $T^n = 0$ ($n \ge 2$).
- `Papers.arxiv_2408_12848.exists_nilpotent_strict_bound_finTwo`: non-vacuity and strict
  improvement over $w(T) \le \|T\|$ witnessed by the $2 \times 2$ Jordan shift.
- `Papers.arxiv_2408_12848.errata_th3_stray_w_counterexample`,
  `Papers.arxiv_2408_12848.errata_ex12_rpowMulLogOneAdd_not_convex_half`,
  `Papers.arxiv_2408_12848.errata_ex12_rpowMulLogOneAdd_not_convex_of_Ioo`: counterexamples
  documenting typographical and convexity boundary discrepancies in the source preprint.

## Source correspondence

Read against `main.tex` (`arXiv:2408.12848v1`):
- Lemma 2.27: `extended_buzano`.
- Theorem 2.28: `orlicz_numericalRadius_pow_le`.
- Corollary 2.29: `exp_numericalRadius_le_rpow_log`, `exp_numericalRadius_le_sqrt_log`.
- Corollary 2.30: `nilpotent_numericalRadius_le`.
- Example 1.2(iii) & Theorem 2.17: `errata_ex12_rpowMulLogOneAdd_not_convex_half`,
  `errata_ex12_rpowMulLogOneAdd_not_convex_of_Ioo`, `errata_th3_stray_w_counterexample`.
-/

public section

open Filter Topology Set
open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule NNReal

namespace Papers.arxiv_2408_12848

section MultiBuzanoAndPowers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma prod_fin_eq_mul_tail {M : Type*} [CommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → M) :
    ∏ k : Fin n, f k =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * ∏ k : Fin (n - 2), f ⟨k + 2, by omega⟩ := by
  set m : ℕ := n - 2
  have hm : m + 2 = n := by omega
  let g : Fin (m + 2) → M := fun i ↦ f ⟨i.val, by omega⟩
  have hconv : ∏ k : Fin n, f k = ∏ i : Fin (m + 2), g i := by
    refine (Equiv.prod_comp (finCongr hm) f).symm.trans ?_
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hconv, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  rfl

/-- **Lemma 2.27 (Extended Buzano inequality)**: for `n ≥ 2`, vectors `x : Fin n → E`, and a unit
vector `e : E` (`‖e‖ = 1`),
`‖∏ k, ⟪x k, e⟫_ℂ‖ ≤ (‖⟪x 0, x 1⟫_ℂ * ∏ k : Fin (n - 2), ⟪x (k + 2), e⟫_ℂ‖ + ∏ k, ‖x k‖) / 2`. -/
theorem extended_buzano {n : ℕ} (hn : 2 ≤ n) (x : Fin n → E) {e : E} (he : ‖e‖ = 1) :
    ‖∏ k : Fin n, ⟪x k, e⟫_ℂ‖ ≤
      (‖⟪x ⟨0, by omega⟩, x ⟨1, by omega⟩⟫_ℂ *
          ∏ k : Fin (n - 2), ⟪x ⟨k + 2, by omega⟩, e⟫_ℂ‖ +
        ∏ k : Fin n, ‖x k‖) / 2 := by
  rw [prod_fin_eq_mul_tail hn (fun k ↦ ⟪x k, e⟫_ℂ), prod_fin_eq_mul_tail hn (fun k ↦ ‖x k‖)]
  set x₀ : E := x ⟨0, by omega⟩
  set x₁ : E := x ⟨1, by omega⟩
  set P : ℂ := ∏ k : Fin (n - 2), ⟪x ⟨k + 2, by omega⟩, e⟫_ℂ
  set N : ℝ := ∏ k : Fin (n - 2), ‖x ⟨k + 2, by omega⟩‖
  have hP_le : ‖P‖ ≤ N := by
    dsimp only [P, N]
    rw [norm_prod]
    gcongr with k _
    simpa [he] using norm_inner_le_norm (x ⟨k + 2, by omega⟩) e
  have hbuz : ‖⟪x₀, e⟫_ℂ * ⟪x₁, e⟫_ℂ‖ ≤ (‖x₀‖ * ‖x₁‖ + ‖⟪x₀, x₁⟫_ℂ‖) / 2 := by
    have hconj : ‖⟪x₀, e⟫_ℂ * ⟪x₁, e⟫_ℂ‖ = ‖⟪x₀, e⟫_ℂ * ⟪e, x₁⟫_ℂ‖ := by
      rw [norm_mul, norm_mul, ← inner_conj_symm x₁ e, RCLike.norm_conj]
    rw [hconj]
    exact buzano_unit_vector x₀ x₁ e he
  rw [norm_mul]
  calc ‖⟪x₀, e⟫_ℂ * ⟪x₁, e⟫_ℂ‖ * ‖P‖
      ≤ ((‖x₀‖ * ‖x₁‖ + ‖⟪x₀, x₁⟫_ℂ‖) / 2) * ‖P‖ :=
        mul_le_mul_of_nonneg_right hbuz (norm_nonneg P)
    _ = (‖⟪x₀, x₁⟫_ℂ‖ * ‖P‖ + ‖x₀‖ * ‖x₁‖ * ‖P‖) / 2 := by ring
    _ ≤ (‖⟪x₀, x₁⟫_ℂ * P‖ + ‖x₀‖ * ‖x₁‖ * N) / 2 := by
        rw [norm_mul ⟪x₀, x₁⟫_ℂ P]
        gcongr

private lemma sum_inv_two_pow_Icc (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 / (2 : ℝ) ^ k) = 1 - 1 / (2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
    norm_num
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    rw [hpow]
    ring

private lemma extended_buzano_pow_step [CompleteSpace E] (T : E →L[ℂ] E) {x : E} (hx : ‖x‖ = 1)
    {m n : ℕ} (hmn : m < n) :
    ‖⟪(T ^ m) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - m)‖ ≤
      (‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖ +
        ‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m)) / 2 := by
  set r : ℕ := n - (m + 1)
  have hnm : n - m = r + 1 := by omega
  let y : Fin (r + 2) → E := fun k ↦ if k.val = 0 then (T ^ m) x else (T†) x
  have hy0 : y ⟨0, by omega⟩ = (T ^ m) x := rfl
  have hy1 : y ⟨1, by omega⟩ = (T†) x := rfl
  have hy_tail : ∀ k : Fin r, y ⟨k + 2, by omega⟩ = (T†) x := fun k ↦ by
    dsimp only [y]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hprod_inner :
      ∏ k : Fin (r + 2), ⟪y k, x⟫_ℂ = ⟪(T ^ m) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - m) := by
    rw [prod_fin_eq_mul_tail (by omega : 2 ≤ r + 2) (fun k ↦ ⟪y k, x⟫_ℂ)]
    simp only [hy0, hy1, hy_tail, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, hnm, pow_succ', mul_assoc]
  have hprod_norm :
      ∏ k : Fin (r + 2), ‖y k‖ = ‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m) := by
    rw [prod_fin_eq_mul_tail (by omega : 2 ≤ r + 2) (fun k ↦ ‖y k‖)]
    simp only [hy0, hy1, hy_tail, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, hnm, pow_succ', mul_assoc]
  have hinner_adj :
      ⟪y ⟨0, by omega⟩, y ⟨1, by omega⟩⟫_ℂ *
          ∏ k : Fin ((r + 2) - 2), ⟪y ⟨k + 2, by omega⟩, x⟫_ℂ =
        ⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1)) := by
    simp only [hy0, hy1, hy_tail, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ', r]
  have hb := extended_buzano (by omega : 2 ≤ r + 2) y hx
  rwa [hprod_inner, hprod_norm, hinner_adj] at hb

private lemma phi_norm_inner_pow_le_unit [CompleteSpace E] (T : E →L[ℂ] E) (φ : OrliczFunction)
    {n : ℕ} (hn : 2 ≤ n) {x : E} (hx : ‖x‖ = 1) :
    φ (‖⟪x, T x⟫_ℂ‖ ^ n) ≤
      (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k)) := by
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      φ (‖⟪x, T x⟫_ℂ‖ ^ n) ≤
        (1 / (2 : ℝ) ^ (m - 1)) *
            φ (‖⟪(T ^ m) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - m)‖) +
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (1 / (2 : ℝ) ^ k) * φ (‖(T ^ k) x‖ * ‖(T†) x‖ ^ (n - k)) := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hIcc0 : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [hIcc0, Finset.sum_empty, add_zero, Nat.sub_self, pow_zero, div_one, one_mul, pow_one]
      have hadj_norm : ‖⟪(T†) x, x⟫_ℂ‖ = ‖⟪x, T x⟫_ℂ‖ := by
        rw [ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
      have hbase_eq : ‖⟪T x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - 1)‖ = ‖⟪x, T x⟫_ℂ‖ ^ n := by
        rw [norm_mul, norm_pow, norm_inner_symm, hadj_norm, ← pow_succ',
          Nat.sub_add_cancel (by omega)]
      rw [hbase_eq]
    | succ m hm1 ih =>
      have hmn_lt : m < n := by omega
      have hstep := extended_buzano_pow_step T hx hmn_lt
      have hφ_mono :
          φ (‖⟪(T ^ m) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - m)‖) ≤
            φ ((‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖ +
              ‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m)) / 2) :=
        φ.le_of_le (norm_nonneg _) hstep
      have hφ_mid :
          φ ((‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖ +
              ‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m)) / 2) ≤
            (φ (‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖) +
              φ (‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m))) / 2 :=
        φ.map_midpoint_le (norm_nonneg _) (by positivity)
      have hcoeff :
          (1 / (2 : ℝ) ^ (m - 1)) *
              ((φ (‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖) +
                φ (‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m))) / 2) =
            (1 / (2 : ℝ) ^ m) *
                φ (‖⟪(T ^ (m + 1)) x, x⟫_ℂ * ⟪(T†) x, x⟫_ℂ ^ (n - (m + 1))‖) +
              (1 / (2 : ℝ) ^ m) * φ (‖(T ^ m) x‖ * ‖(T†) x‖ ^ (n - m)) := by
        have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
        rw [hpow]
        ring
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hih := ih hmn_lt.le
      have hmul := mul_le_mul_of_nonneg_left (hφ_mono.trans hφ_mid)
        (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (m - 1))
      rw [hcoeff] at hmul
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnotmem]
      linarith
  have hn_stage := hind n (by omega) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one, norm_inner_symm ((T ^ n) x) x] at hn_stage
  have hhead :
      (1 / (2 : ℝ) ^ (n - 1)) * φ (‖⟪x, (T ^ n) x⟫_ℂ‖) ≤
        (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact φ.le_of_le (norm_nonneg _) (norm_inner_le_numericalRadius_of_unit (T ^ n) hx)
  have htail :
      ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖(T ^ k) x‖ * ‖(T†) x‖ ^ (n - k)) ≤
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left (φ.le_of_le (by positivity) ?_) (by positivity)
    have hk1 : ‖(T ^ k) x‖ ≤ ‖T ^ k‖ := by simpa [hx] using (T ^ k).le_opNorm x
    have hk2 : ‖(T†) x‖ ≤ ‖T‖ := by
      simpa [hx, LinearIsometryEquiv.norm_map] using (T†).le_opNorm x
    exact mul_le_mul hk1 (pow_le_pow_left₀ (norm_nonneg _) hk2 (n - k)) (by positivity)
      (ContinuousLinearMap.opNorm_nonneg _)
  linarith

/-- **Theorem 2.28**: for every bounded operator `T : E →L[ℂ] E`, Orlicz function `φ`, and
positive integer `n ≥ 1`,
`φ (w(T) ^ n) ≤ (1 / 2 ^ (n - 1)) * φ (w(T ^ n)) +`
`∑ k ∈ Icc 1 (n - 1), (1 / 2 ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k))` and this sum is at most
`(1 / 2 ^ (n - 1)) * φ (w(T ^ n)) + (1 - 1 / 2 ^ (n - 1)) * φ (‖T‖ ^ n)`. -/
theorem orlicz_numericalRadius_pow_le [CompleteSpace E] (T : E →L[ℂ] E) (φ : OrliczFunction)
    {n : ℕ} (hn : 1 ≤ n) :
    φ (T.numericalRadius ^ n) ≤
      (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k)) ∧
    (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k)) ≤
      (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) +
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * φ (‖T‖ ^ n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  constructor
  · have hC : 0 ≤ (1 / (2 : ℝ) ^ (n - 1)) * φ ((T ^ n).numericalRadius) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k)) := by
      refine add_nonneg
        (mul_nonneg (by positivity) (φ.nonneg (T ^ n).numericalRadius_nonneg))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (φ.nonneg (by positivity)))
    exact phi_numericalRadius_pow_le_of_forall φ T (by omega) hC fun x hx ↦
      phi_norm_inner_pow_le_unit T φ (by omega) hx
  · refine add_le_add (le_refl _) ?_
    calc ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T ^ k‖ * ‖T‖ ^ (n - k))
        ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (2 : ℝ) ^ k) * φ (‖T‖ ^ n) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
          have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
          refine mul_le_mul_of_nonneg_left (φ.le_of_le (by positivity) ?_) (by positivity)
          calc ‖T ^ k‖ * ‖T‖ ^ (n - k)
              ≤ ‖T‖ ^ k * ‖T‖ ^ (n - k) :=
                mul_le_mul_of_nonneg_right (norm_pow_le' T hk_pos) (by positivity)
            _ = ‖T‖ ^ (k + (n - k)) := (pow_add ‖T‖ k (n - k)).symm
            _ = ‖T‖ ^ n := by rw [Nat.add_sub_cancel' (by omega)]
      _ = (1 - 1 / (2 : ℝ) ^ (n - 1)) * φ (‖T‖ ^ n) := by
          rw [← Finset.sum_mul, sum_inv_two_pow_Icc (n - 1) (by omega)]

/-! ### Exponential/Logarithmic and Nilpotent Bounds (Corollaries 2.29–2.30) -/

/-- **Corollary 2.29 (General exponent `n ≥ 2`)**: for every bounded operator `T : E →L[ℂ] E` and
integer `n ≥ 2`,
`w(T) ≤ (log ((1 / 2 ^ (n - 1)) * exp (w(T ^ n)) +`
`(1 - 1 / 2 ^ (n - 1)) * exp (‖T‖ ^ n))) ^ (1 / n)` and this bound is at most `‖T‖`. -/
theorem exp_numericalRadius_le_rpow_log [CompleteSpace E] (T : E →L[ℂ] E) {n : ℕ} (hn : 2 ≤ n) :
    T.numericalRadius ≤
      (Real.log ((1 / (2 : ℝ) ^ (n - 1)) * Real.exp ((T ^ n).numericalRadius) +
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.exp (‖T‖ ^ n))) ^ ((1 : ℝ) / n) ∧
    (Real.log ((1 / (2 : ℝ) ^ (n - 1)) * Real.exp ((T ^ n).numericalRadius) +
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.exp (‖T‖ ^ n))) ^ ((1 : ℝ) / n) ≤ ‖T‖ := by
  have h12 := orlicz_numericalRadius_pow_le T OrliczFunction.expSubOne (Nat.one_le_of_lt hn)
  have htr : Real.exp (T.numericalRadius ^ n) - 1 ≤
      (1 / (2 : ℝ) ^ (n - 1)) * (Real.exp ((T ^ n).numericalRadius) - 1) +
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * (Real.exp (‖T‖ ^ n) - 1) := by
    simpa only [OrliczFunction.expSubOne_apply] using h12.1.trans h12.2
  set c : ℝ := 1 / (2 : ℝ) ^ (n - 1)
  set A : ℝ := c * Real.exp ((T ^ n).numericalRadius) + (1 - c) * Real.exp (‖T‖ ^ n)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hexp_le : Real.exp (T.numericalRadius ^ n) ≤ A := by
    have hrew : c * (Real.exp ((T ^ n).numericalRadius) - 1) +
        (1 - c) * (Real.exp (‖T‖ ^ n) - 1) = A - 1 := by
      dsimp only [A]; ring
    linarith
  have hA1 : 1 ≤ A := by
    have he1 : 1 ≤ Real.exp ((T ^ n).numericalRadius) :=
      Real.one_le_exp (T ^ n).numericalRadius_nonneg
    have he2 : 1 ≤ Real.exp (‖T‖ ^ n) := Real.one_le_exp (by positivity)
    have h1 : c * 1 ≤ c * Real.exp ((T ^ n).numericalRadius) :=
      mul_le_mul_of_nonneg_left he1 hc0
    have h2 : (1 - c) * 1 ≤ (1 - c) * Real.exp (‖T‖ ^ n) :=
      mul_le_mul_of_nonneg_left he2 (sub_nonneg.mpr hc1)
    dsimp only [A]
    linarith
  have hA_pos : 0 < A := zero_lt_one.trans_le hA1
  have hlog_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_nn : 0 ≤ (1 : ℝ) / n := by positivity
  constructor
  · have hpow_le : T.numericalRadius ^ n ≤ Real.log A := by
      rw [← Real.log_exp (T.numericalRadius ^ n)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hrpow := Real.rpow_le_rpow (pow_nonneg T.numericalRadius_nonneg n) hpow_le hinv_nn
    rwa [← Real.rpow_natCast T.numericalRadius n, one_div,
      Real.rpow_rpow_inv T.numericalRadius_nonneg hn_pos.ne', ← one_div] at hrpow
  · have hTn_le : (T ^ n).numericalRadius ≤ ‖T‖ ^ n :=
      (T ^ n).numericalRadius_le_opNorm.trans (norm_pow_le' T (by omega))
    have hA_le : A ≤ Real.exp (‖T‖ ^ n) := by
      have h1 : c * Real.exp ((T ^ n).numericalRadius) ≤ c * Real.exp (‖T‖ ^ n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTn_le) hc0
      dsimp only [A]
      linarith
    have hlog_le : Real.log A ≤ ‖T‖ ^ n := by
      rw [← Real.log_exp (‖T‖ ^ n)]
      exact Real.log_le_log hA_pos hA_le
    have hrpow := Real.rpow_le_rpow hlog_nn hlog_le hinv_nn
    rwa [← Real.rpow_natCast ‖T‖ n, one_div,
      Real.rpow_rpow_inv (ContinuousLinearMap.opNorm_nonneg T) hn_pos.ne', ← one_div] at hrpow

/-- **Corollary 2.29 (`n = 2` specialization)**: for every bounded operator `T : E →L[ℂ] E`,
`w(T) ≤ √(log ((1 / 2) * exp (w(T ^ 2)) + (1 / 2) * exp (‖T‖ ^ 2))) ≤ ‖T‖`. -/
theorem exp_numericalRadius_le_sqrt_log [CompleteSpace E] (T : E →L[ℂ] E) :
    T.numericalRadius ≤
      √(Real.log ((1 / 2 : ℝ) * Real.exp ((T ^ 2).numericalRadius) +
        (1 / 2 : ℝ) * Real.exp (‖T‖ ^ 2))) ∧
    √(Real.log ((1 / 2 : ℝ) * Real.exp ((T ^ 2).numericalRadius) +
      (1 / 2 : ℝ) * Real.exp (‖T‖ ^ 2))) ≤ ‖T‖ := by
  have h := exp_numericalRadius_le_rpow_log T (n := 2) le_rfl
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
  rwa [← Real.sqrt_eq_rpow] at h

/-- **Corollary 2.30 (Nilpotent operators)**: if `T : E →L[ℂ] E` satisfies `T ^ n = 0` for some
`n ≥ 2`, then
`w(T) ≤ (log ((1 / 2 ^ (n - 1)) + (1 - 1 / 2 ^ (n - 1)) * exp 1)) ^ (1 / n) * ‖T‖`. -/
theorem nilpotent_numericalRadius_le [CompleteSpace E] (T : E →L[ℂ] E) {n : ℕ} (hn : 2 ≤ n)
    (hT : T ^ n = 0) :
    T.numericalRadius ≤
      (Real.log ((1 / (2 : ℝ) ^ (n - 1)) +
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.exp 1)) ^ ((1 : ℝ) / n) * ‖T‖ := by
  by_cases hT0 : T = 0
  · simp [hT0]
  · set c : ℝ := ‖T‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hT0
    set S : E →L[ℂ] E := ((c⁻¹ : ℝ) : ℂ) • T
    have hS_norm : ‖S‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
        inv_mul_cancel₀ hc_pos.ne']
    have hSn : S ^ n = 0 := by
      rw [smul_pow, hT, smul_zero]
    have hS_rad := (exp_numericalRadius_le_rpow_log S hn).1
    rw [hSn, ContinuousLinearMap.numericalRadius_zero, Real.exp_zero, mul_one,
      hS_norm, one_pow] at hS_rad
    have hT_eq : T = (c : ℂ) • S := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_smul]
    have hT_rad : T.numericalRadius = S.numericalRadius * c := by
      conv_lhs => rw [hT_eq]
      rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc_pos, mul_comm]
    rw [hT_rad]
    exact mul_le_mul_of_nonneg_right hS_rad hc_pos.le

end MultiBuzanoAndPowers

/-! ### Non-Vacuity Witness and Errata Counterexamples -/

section WitnessesAndErrata

private lemma jordanShiftFinTwo_sq :
    ContinuousLinearMap.jordanShiftFinTwo ^ 2 = 0 := by
  ext v
  rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  rw [h10, mul_zero, zero_smul, zero_apply]

/-- Non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` using `jordanShiftFinTwo` (`n = 2`):
`T ≠ 0`, `T ^ 2 = 0`, `‖T‖ = 1`, `w(T) = 1 / 2`, and
`w(T) ≤ √(log ((1 / 2) * exp (w(T ^ 2)) + (1 / 2) * exp (‖T‖ ^ 2))) < ‖T‖`. -/
theorem exists_nilpotent_strict_bound_finTwo :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ T ^ 2 = 0 ∧ ‖T‖ = 1 ∧ T.numericalRadius = 1 / 2 ∧
      T.numericalRadius ≤
        √(Real.log ((1 / 2 : ℝ) * Real.exp ((T ^ 2).numericalRadius) +
          (1 / 2 : ℝ) * Real.exp (‖T‖ ^ 2))) ∧
      √(Real.log ((1 / 2 : ℝ) * Real.exp ((T ^ 2).numericalRadius) +
        (1 / 2 : ℝ) * Real.exp (‖T‖ ^ 2))) < ‖T‖ := by
  refine ⟨ContinuousLinearMap.jordanShiftFinTwo, ContinuousLinearMap.jordanShiftFinTwo_ne_zero,
    jordanShiftFinTwo_sq, ContinuousLinearMap.norm_jordanShiftFinTwo,
    ContinuousLinearMap.numericalRadius_jordanShiftFinTwo,
    (exp_numericalRadius_le_sqrt_log ContinuousLinearMap.jordanShiftFinTwo).1, ?_⟩
  rw [jordanShiftFinTwo_sq, ContinuousLinearMap.numericalRadius_zero,
    ContinuousLinearMap.norm_jordanShiftFinTwo, Real.exp_zero, one_pow]
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlog_lt : Real.log ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * Real.exp 1) < 1 := by
    conv_rhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log (by linarith [Real.exp_pos 1]) (by linarith)
  conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (Real.log_nonneg (by linarith)) hlog_lt

/-- **Erratum counterexample for Theorem 2.17**: interpreting the stray `w`
before the operator norm in the second displayed inequality of Theorem 2.17 as `T.numericalRadius`
yields a strict violation `1 / 8 < 1 / 4` on `EuclideanSpace ℂ (Fin 2)` for `T = (1 / 2) • 1`,
`φ = OrliczFunction.id`, and `α = 0`. -/
theorem errata_th3_stray_w_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : OrliczFunction) (α : ℝ),
      α ∈ Icc (0 : ℝ) 1 ∧
      (α / 2) * φ ((T ^ 2).numericalRadius) +
        T.numericalRadius *
          ‖(α / 4) • cfc φ ((T†).modulus ^ 2) +
            (1 - 3 * α / 4) • cfc φ (T.modulus ^ 2)‖ <
        φ (T.numericalRadius ^ 2) := by
  let H := EuclideanSpace ℂ (Fin 2)
  have hNontriv : Nontrivial H := by
    refine ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : H ↦ v.ofLp 0) h
    simp at h0
  let T : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have hTw : T.numericalRadius = 1 / 2 := by
    rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num), ContinuousLinearMap.numericalRadius_one, mul_one]
  have hTmod_sq_sa : IsSelfAdjoint (T.modulus ^ 2) := T.isSelfAdjoint_modulus.pow 2
  have hcfc_id : cfc OrliczFunction.id (T.modulus ^ 2) = T.modulus ^ 2 := by
    rw [OrliczFunction.coe_id]
    exact cfc_id' ℝ (T.modulus ^ 2) hTmod_sq_sa
  have hTmod_norm : ‖T.modulus ^ 2‖ = 1 / 4 := by
    rw [← hTmod_sq_sa.numericalRadius_eq_opNorm]
    refine le_antisymm ?_ ?_
    · rw [ContinuousLinearMap.numericalRadius_le_iff (by norm_num)]
      intro x hx
      have hsymm := hTmod_sq_sa.isSymmetric.apply_clm x x
      have hre := re_inner_modulus_sq_eq_norm_sq T x
      have hTx_norm : ‖T x‖ = 1 / 2 := by
        simp [T, norm_smul, hx]
      rw [hTx_norm] at hre
      have him : (⟪x, (T.modulus ^ 2) x⟫_ℂ).im = 0 :=
        Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans hsymm)
      have hz_eq : ⟪x, (T.modulus ^ 2) x⟫_ℂ = ((1 / 4 : ℝ) : ℂ) := by
        apply Complex.ext
        · simpa [RCLike.re_to_complex] using hre.trans (by norm_num)
        · simp [him]
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · let e₀ : H := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
      have hle := (T.modulus ^ 2).norm_inner_apply_self_le_numericalRadius e₀
      rw [he₀, one_pow, mul_one] at hle
      have hre := re_inner_modulus_sq_eq_norm_sq T e₀
      have hTe₀ : ‖T e₀‖ = 1 / 2 := by
        simp [T, norm_smul, he₀]
      rw [hTe₀] at hre
      have hre_le : ‖⟪e₀, (T.modulus ^ 2) e₀⟫_ℂ‖ ≥ 1 / 4 := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ = RCLike.re ⟪e₀, (T.modulus ^ 2) e₀⟫_ℂ := hre.symm
          _ ≤ ‖⟪e₀, (T.modulus ^ 2) e₀⟫_ℂ‖ := RCLike.re_le_norm _
      linarith
  refine ⟨T, OrliczFunction.id, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [hcfc_id, hTw]
  simp only [OrliczFunction.id_apply, zero_div, zero_mul, zero_add, zero_smul]
  rw [show (1 - 3 * (0 : ℝ) / 4) = 1 by norm_num, one_smul, hTmod_norm]
  norm_num

/-- **Erratum counterexample for Example 1.2(iii)**: the function
`t ↦ t ^ (1 / 2 : ℝ) * Real.log (1 + t)` (`p = 1 / 2 ∈ (0, 1)`) is not convex on `[0, ∞)`,
witnessed at `0`, `10`, and `20`. -/
theorem errata_ex12_rpowMulLogOneAdd_not_convex_half :
    ¬ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.log (1 + t)) := by
  intro hconv
  have hmid := hconv.2 (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
    (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 20))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hpt : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (20 : ℝ) = 10 := by norm_num
  rw [hpt] at hmid
  simp only [smul_eq_mul, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul,
    mul_zero, zero_add] at hmid
  have h21_11 : (21 : ℝ) ^ 10 ≤ (11 : ℝ) ^ 14 := by norm_num
  have hlog : 10 * Real.log 21 ≤ 14 * Real.log 11 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
      show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (by positivity) h21_11
  have hsqrt2 : (14 / 10 : ℝ) < √2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hlog11 : 0 < Real.log 11 := Real.log_pos (by norm_num)
  have hr20 : (20 : ℝ) ^ (1 / 2 : ℝ) = 2 * √5 := by
    rw [← Real.sqrt_eq_rpow, show (20 : ℝ) = 2 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hr10 : (10 : ℝ) ^ (1 / 2 : ℝ) = √2 * √5 := by
    rw [← Real.sqrt_eq_rpow, show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
  rw [show (1 : ℝ) + 10 = 11 by norm_num, show (1 : ℝ) + 20 = 21 by norm_num, hr10, hr20] at hmid
  have h1 : (14 / 10 : ℝ) * (√5 * Real.log 11) < √2 * (√5 * Real.log 11) :=
    mul_lt_mul_of_pos_right hsqrt2 (mul_pos hsqrt5 hlog11)
  have h2 : (1 / 2 : ℝ) * (2 * √5 * Real.log 21) ≤ (14 / 10 : ℝ) * (√5 * Real.log 11) := by
    nlinarith [hlog, hsqrt5]
  linarith

/-- **General counterexample for Example 1.2(iii)**: for every `p ∈ (0, 1)`, the function
`t ↦ t ^ p * Real.log (1 + t)` is not convex on `[0, ∞)` (since convexity with `φ(0) = 0` would
force `log 2 = φ(1) ≤ φ(t) / t = t ^ (p - 1) * log (1 + t) → 0` as `t → ∞`). -/
theorem errata_ex12_rpowMulLogOneAdd_not_convex_of_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ¬ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p * Real.log (1 + t)) := by
  intro hconv
  have hp_pos : 0 < p := hp.1
  have hp_lt : p < 1 := hp.2
  have hbound : ∀ t : ℝ, 1 ≤ t → Real.log 2 ≤ t ^ (p - 1) * Real.log (1 + t) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hmid := hconv.2 (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
      (mem_Ici.mpr ht_pos.le) (sub_nonneg.mpr (div_le_one_of_le₀ ht ht_pos.le))
      (div_nonneg zero_le_one ht_pos.le) (by ring)
    have hpt : (1 - 1 / t) • (0 : ℝ) + (1 / t) • t = 1 := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ 1 ht_pos.ne'
    rw [hpt] at hmid
    simp only [smul_eq_mul, Real.zero_rpow hp_pos.ne', zero_mul, mul_zero, zero_add,
      Real.one_rpow, one_mul, one_add_one_eq_two] at hmid
    have hpow : (1 / t) * t ^ p = t ^ (p - 1) := by
      rw [one_div, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos, neg_add_eq_sub]
    rwa [← mul_assoc, hpow] at hmid
  have h1p : 0 < 1 - p := by linarith
  have hlo := (isLittleO_log_rpow_atTop h1p).comp_tendsto
    (Filter.Tendsto.add_atTop (tendsto_const_nhds (x := (1 : ℝ))) tendsto_id)
  have hratio_zero : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / (1 + t) ^ (1 - p)) atTop
      (nhds 0) := by
    simpa [Function.comp_def] using hlo.tendsto_div_nhds_zero
  have hprod_zero : Tendsto (fun t : ℝ ↦ t ^ (p - 1) * Real.log (1 + t)) atTop (nhds 0) := by
    have hmul := hratio_zero.const_mul ((2 : ℝ) ^ (1 - p))
    rw [mul_zero] at hmul
    have hle_ev : ∀ᶠ t : ℝ in atTop,
        0 ≤ t ^ (p - 1) * Real.log (1 + t) ∧
          t ^ (p - 1) * Real.log (1 + t) ≤
            (2 : ℝ) ^ (1 - p) * (Real.log (1 + t) / (1 + t) ^ (1 - p)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
      refine ⟨mul_nonneg (Real.rpow_nonneg ht_pos.le _) hlog_nn, ?_⟩
      have hpow_le : (1 + t) ^ (1 - p) ≤ (2 : ℝ) ^ (1 - p) * t ^ (1 - p) := by
        rw [← Real.mul_rpow (by norm_num) ht_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) h1p.le
      have hdiv_le : t ^ (p - 1) ≤ (2 : ℝ) ^ (1 - p) / (1 + t) ^ (1 - p) := by
        rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg ht_pos.le]
        rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
          inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
        exact hpow_le.trans_eq (mul_comm _ _)
      calc t ^ (p - 1) * Real.log (1 + t)
          ≤ ((2 : ℝ) ^ (1 - p) / (1 + t) ^ (1 - p)) * Real.log (1 + t) :=
            mul_le_mul_of_nonneg_right hdiv_le hlog_nn
        _ = (2 : ℝ) ^ (1 - p) * (Real.log (1 + t) / (1 + t) ^ (1 - p)) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨t, ht1, ht_lt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hprod_zero (Iio_mem_nhds hlog2_pos))).exists
  exact (not_lt_of_ge (hbound t ht1)) ht_lt

end WitnessesAndErrata

end Papers.arxiv_2408_12848
