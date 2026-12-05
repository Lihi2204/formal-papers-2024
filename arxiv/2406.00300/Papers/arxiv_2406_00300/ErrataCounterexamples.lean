module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v1), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00300.NoiselessAndEncoder

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Genuine-Carrier Errata Counterexamples for `arXiv:2406.00300v1`

Mechanized counterexamples on the canonical paper and Sobolev RKHS carriers demonstrating the
mathematical discrepancies documented in `README.md#formalization-notes`.

## Main declarations
* `Papers.arxiv_2406_00300.erratum_betaDeltaMin_gt_two_div_N`: counterexample to
  `Δ_min ≤ 2 / N` (`N = 2`, `β = (-9/10, 9/10)`).
* `Papers.arxiv_2406_00300.erratum_kernel_unshifted_at_neg_one`: counterexample to the
  unshifted Kimeldorf--Wahba reproducing kernel formula on `(-1, 1)`.
* `Papers.arxiv_2406_00300.erratum_thm6_ragozinL_interval_scaling`: counterexample showing the
  extra `(b - a)^{-1}` factor in Ragozin's `L` fails on large intervals `[0, b]`.
* `Papers.arxiv_2406_00300.erratum_eq39_thm7_nonzero_target_at_zero_noise`: counterexample to
  `f - S_λ(ε)` inside the Equation (39) and Theorem 7 noise-variance expectation.
* `Papers.arxiv_2406_00300.erratum_lem4_noisy_constant_shift_no_zero_crossing`: counterexample
  to zero crossings of noisy decoder residuals `u_dec - f ∘ u_enc`.
* `Papers.arxiv_2406_00300.erratum_thm2_c_ratio_not_increasing`: counterexample to monotonicity
  of `C(λ₀)` in Appendix B.2.
* `Papers.arxiv_2406_00300.erratum_prop1_zero_lipschitz_unbounded_minimizer`,
  `Papers.arxiv_2406_00300.erratum_natural_spline_gram_singular`: counterexamples requiring
  `q > 0` in Proposition 1(ii) and strict positive definiteness in Lemma 6.
* `Papers.arxiv_2406_00300.erratum_uniform_grid_consecutive_stragglers_ratio_ge_succ`,
  `Papers.arxiv_2406_00300.erratum_arbitrary_grid_surv_ratio_gt_S`,
  `Papers.arxiv_2406_00300.erratum_utreras_surviving_Q0_unbounded`: counterexamples showing
  arbitrary `S`-straggler subsets violate any `S`-independent surviving mesh ratio or Utreras
  constant `Q₀`.
* `Papers.arxiv_2406_00300.erratum_berrut_rate_exceeds_S4_inv_N2`: counterexample showing the
  Appendix C.1 Berrut uniform envelope squared grows as `(S + 1)^6 N^{-2}` rather than
  `S^4 N^{-2}`.

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v1`):
* `\label{eq:sob:kernel}`, `\label{app:comp_berrut_conv_rate}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace Matrix Polynomial

/-! ### 1. Interior Knot-Gap, Shifted Kernel, and Ragozin Interval-Length Counterexamples -/

/-- **Erratum 1 counterexample (`\label{app:proof_noiseless}` line 1563 & `\label{sec:proof_noisy}`
line 1677):** at `N = 2` with `β = (-9/10, 9/10)` in `(-1, 1)`, `Δ_max / Δ_min = 1` yet
`Δ_min = 9/5 > 1 = 2 / N` (refuting `Δ_min ≤ 2 / N`). -/
theorem erratum_betaDeltaMin_gt_two_div_N :
    let β : Fin 2 → ℝ := ![-9 / 10, 9 / 10]
    StrictMono β ∧ (∀ n : Fin 2, β n ∈ Ioo (-1 : ℝ) 1) ∧
      betaDeltaMax β / betaDeltaMin β = 1 ∧
      betaDeltaMin β = 9 / 5 ∧ (2 / (2 : ℝ)) < betaDeltaMin β := by
  intro β
  have hβ : StrictMono β := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [β]
  have hβ_mem : ∀ n : Fin 2, β n ∈ Ioo (-1 : ℝ) 1 := fun n ↦ by fin_cases n <;> norm_num [β]
  have hmin : betaDeltaMin β = 9 / 5 := by
    rw [betaDeltaMin_def]; simp only [le_rfl, ↓reduceDIte]; let _ : Nonempty (Fin 1) := ⟨0⟩
    exact le_antisymm
      ((Finset.inf'_le (fun i : Fin 1 ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
        (Finset.mem_univ 0)).trans (by norm_num [β]))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ by fin_cases i; norm_num [β])
  have hmax : betaDeltaMax β = 9 / 5 := le_antisymm
    (by rw [betaDeltaMax_def]; exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
          fin_cases i <;> norm_num [betaExtKnot_def, β])
    (by rw [betaDeltaMax_def]
        exact (by norm_num [betaExtKnot_def, β] : (9 / 5 : ℝ) ≤ betaExtKnot β 2 - betaExtKnot β 1
          ).trans (Finset.le_sup' (fun i : Fin 3 ↦ betaExtKnot β i.succ - betaExtKnot β i.castSucc)
            (Finset.mem_univ 1)))
  exact ⟨hβ, hβ_mem, by rw [hmax, hmin]; norm_num, hmin, by rw [hmin]; norm_num⟩

/-- Unshifted polynomial-plus-Green kernel `1 + t s + R^0(t, s)` printed in Appendix A.1 Eq. (31)
(`\label{eq:sob:kernel}`, line 1251) on `Ω = (-1, 1)` for `m = 2`. -/
def unshiftedKernel (t s : ℝ) : ℝ :=
  1 + t * s + SmoothingSpline.intervalHm0Kernel (-1) 1 2 t s

/-- Definitional unfolding of `unshiftedKernel`. -/
theorem unshiftedKernel_def (t s : ℝ) :
    unshiftedKernel t s = 1 + t * s + SmoothingSpline.intervalHm0Kernel (-1) 1 2 t s := by rfl

/-- **Erratum 2 counterexample (`\label{eq:sob:kernel}`, line 1251):** on `(a, b) = (-1, 1)` with
`m = 2`, the unique element `k_bad : IntervalHm (-1) 1 2 ℝ` whose evaluation on `[-1, 1]` equals
`t ↦ unshiftedKernel t 0` gives `⟪u, k_bad⟫ = -1 ≠ 0 = u(0)` on `u(t) = t` (showing
`(t - a)^j (s - a)^j / (j!)^2` is required when `a = -1 ≠ 0`). -/
theorem erratum_kernel_unshifted_at_neg_one :
    let u : IntervalHm (-1) 1 2 ℝ := IntervalHm.ofPoly (-1) 1 ![-1, 1]
    let k_bad : IntervalHm (-1) 1 2 ℝ :=
      ⟨![1, 0], (SmoothingSpline.intervalHm0Feature (-1) 1 2 0).derivM⟩
    (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (∀ t ∈ Icc (-1 : ℝ) 1, u.eval t = t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, k_bad.eval t = unshiftedKernel t 0) ∧
      (∀ k : IntervalHm (-1) 1 2 ℝ,
        (∀ t ∈ Icc (-1 : ℝ) 1, k.eval t = unshiftedKernel t 0) → k = k_bad) ∧
      u.eval 0 = 0 ∧ ⟪u, k_bad⟫_ℝ = -1 ∧ ⟪u, k_bad⟫_ℝ ≠ u.eval 0 := by
  intro u k_bad
  have hu_eval : ∀ t ∈ Icc (-1 : ℝ) 1, u.eval t = t := fun t ht ↦ by
    rw [IntervalHm.ofPoly_eval (by norm_num : 1 ≤ 2) ![-1, 1] ht, Fin.sum_univ_two]; norm_num
  have hk_eval : ∀ t ∈ Icc (-1 : ℝ) 1, k_bad.eval t = unshiftedKernel t 0 := fun t ht ↦ by
    have h0 : (⟨0, (SmoothingSpline.intervalHm0Feature (-1) 1 2 0).derivM⟩ :
        IntervalHm (-1) 1 2 ℝ).eval t = SmoothingSpline.intervalHm0Kernel (-1) 1 2 t 0 :=
      SmoothingSpline.intervalHm0Feature_eval (a := -1) (b := 1) (m := 2)
        (by norm_num : 1 ≤ 2) (s := 0) ht
    rw [IntervalHm.eval_eq_taylor (by norm_num : 1 ≤ 2)] at h0
    simp only [Pi.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at h0
    rw [IntervalHm.eval_eq_taylor (by norm_num : 1 ≤ 2), Fin.sum_univ_two, unshiftedKernel_def]
    dsimp only [k_bad]
    simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, Fin.val_one, Matrix.cons_val_one, mul_zero,
      add_zero]; linarith
  have hk_uniq : ∀ k : IntervalHm (-1) 1 2 ℝ,
      (∀ t ∈ Icc (-1 : ℝ) 1, k.eval t = unshiftedKernel t 0) → k = k_bad := fun k hk ↦
    sub_eq_zero.mp <| IntervalHm.eq_zero_of_eval_eq_zero (by norm_num) (by norm_num) fun t ht ↦ by
      rw [IntervalHm.eval_sub k k_bad ht, hk t ht, hk_eval t ht, sub_self]
  have hu_jet : u.jetA = ![-1, 1] := rfl; have hu_dm : u.derivM = 0 := rfl
  have hinner : ⟪u, k_bad⟫_ℝ = -1 := by
    rw [IntervalHm.inner_def, Fin.sum_univ_two, hu_jet, hu_dm, inner_zero_left]
    simp [k_bad, RCLike.inner_apply]
  have hu0 : u.eval 0 = 0 := hu_eval 0 (by norm_num)
  exact ⟨by norm_num, hu_eval, hk_eval, hk_uniq, hu0, hinner, by rw [hinner, hu0]; norm_num⟩

/-- Paper's unscaled quantity `L` in Theorem 6 (`\label{th:lit_spline_noiseless}`, line 1310),
which divides `(n * Δ_max) * (λ / 2)` by `b - a`. -/
def paperRagozinL {n : ℕ} (p : ℝ → ℝ) (D_m : ℝ) (a b : ℝ) (m : ℕ) (t : Fin n → ℝ)
    (lam : ℝ) : ℝ :=
  p (knotDeltaMax a b t / knotDeltaMin t) * ((n : ℝ) * knotDeltaMax a b t / (b - a)) * (lam / 2) +
    D_m * (knotDeltaMax a b t) ^ (2 * m)

/-- Definitional unfolding of `paperRagozinL`. -/
theorem paperRagozinL_def {n : ℕ} (p : ℝ → ℝ) (D_m : ℝ) (a b : ℝ) (m : ℕ) (t : Fin n → ℝ)
    (lam : ℝ) :
    paperRagozinL p D_m a b m t lam =
      p (knotDeltaMax a b t / knotDeltaMin t) *
        ((n : ℝ) * knotDeltaMax a b t / (b - a)) * (lam / 2) +
        D_m * (knotDeltaMax a b t) ^ (2 * m) := by rfl

/-- **Erratum 3 counterexample (`\label{th:lit_spline_noiseless}`, line 1310):** for `(m, j) =
(1, 0)` and **any** `(a, b)`-independent `p : ℝ → ℝ` and constants `D₁, H₀ : ℝ`, dividing
`(n * Δ_max) * (λ / 2)` by `b - a` in `paperRagozinL` violates Theorem 6 Eq. (38) on `[0, b]` with
equispaced interior knots (`Δ_max / Δ_min = 1`) and `f(x) = x`. -/
theorem erratum_thm6_ragozinL_interval_scaling (p : ℝ → ℝ) (D₁ H₀ : ℝ) :
    ∃ (b : ℝ) (hab : 0 < b) (n : ℕ) (hn : 2 ≤ n) (t : Fin n → ℝ) (hmono : StrictMono t)
      (ht : ∀ i, t i ∈ Ioo 0 b) (lam : ℝ) (hlam : 0 < lam) (f : IntervalHm 0 b 1 ℝ),
      knotDeltaMax 0 b t / knotDeltaMin t = 1 ∧ 0 < derivL2Sq 1 f ∧
      H₀ * paperRagozinL p D₁ 0 b 1 t lam * derivL2Sq 1 f <
        derivL2Sq 0 (f - smoothingSplineHm hab.le le_rfl t (fun i ↦ Ioo_subset_Icc_self (ht i))
          (distinctKnots_of_strictMono (by omega) hmono) hlam (fun i ↦ f.eval (t i))) := by
  let C₀ : ℝ := |H₀| * (|p 1| / 2 + 1); let K : ℝ := max 16 (256 * C₀ + 1)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hK16 : (16 : ℝ) ≤ K := le_max_left _ _; have hK_pos : 0 < K := by linarith
  let b : ℝ := K ^ 4; have hb_pos : 0 < b := by dsimp [b]; positivity
  let lam : ℝ := K ^ 6; have hlam : 0 < lam := by dsimp [lam]; positivity
  let n : ℕ := max 2 (Nat.ceil (b * (|D₁| + 1))); have hn : 2 ≤ n := le_max_left _ _
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let δ : ℝ := b / (n + 1 : ℝ); have hδ_pos : 0 < δ := div_pos hb_pos hn1_pos
  let t : Fin n → ℝ := fun i ↦ (i.1 + 1 : ℝ) * δ
  have hmono : StrictMono t := fun i j hij ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) hδ_pos
  have ht : ∀ i : Fin n, t i ∈ Ioo 0 b := fun i ↦ ⟨mul_pos (by positivity) hδ_pos,
    (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ i.2 :
      (i.1 + 1 : ℝ) < (n + 1 : ℝ)) hδ_pos).trans_eq (by dsimp [δ]; field_simp [hn1_pos.ne'])⟩
  have ht_icc : ∀ i : Fin n, t i ∈ Icc 0 b := fun i ↦ Ioo_subset_Icc_self (ht i)
  have hext_gap : ∀ r : Fin (n + 1), extKnot 0 b t r.succ - extKnot 0 b t r.castSucc = δ :=
    fun r ↦ by
      by_cases hr0 : r.1 = 0
      · rw [show r.castSucc = 0 from Fin.ext hr0, extKnot_zero,
          show r.succ = ⟨(⟨0, by omega⟩ : Fin n).1 + 1, by omega⟩ from Fin.ext (by simp [hr0]),
          extKnot_succ]; simp [t]
      · rw [show r.castSucc = ⟨(⟨r.1 - 1, by omega⟩ : Fin n).1 + 1, by omega⟩ from
          Fin.ext (by simp; omega), extKnot_succ]
        by_cases hrn : r.1 < n
        · rw [show r.succ = ⟨(⟨r.1, hrn⟩ : Fin n).1 + 1, by omega⟩ from Fin.ext rfl, extKnot_succ]
          dsimp only [t]; rw [Nat.cast_sub (by omega : 1 ≤ r.1), Nat.cast_one]; ring
        · have hr_eq : r.1 = n := by omega
          rw [show r.succ = ⟨n + 1, by omega⟩ from Fin.ext (by simp [hr_eq]), extKnot_last]
          dsimp only [t, δ]; simp only [hr_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          field_simp [hn1_pos.ne']; ring
  have hdmax : knotDeltaMax 0 b t = δ := le_antisymm
    ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun r _ ↦ (hext_gap r).le)
    (hext_gap 0 ▸ extKnot_gap_le_knotDeltaMax 0 b t 0)
  have hdmin : knotDeltaMin t = δ := le_antisymm
    ((by dsimp [t]; ring : t ⟨1, by omega⟩ - t ⟨0, by omega⟩ = δ) ▸
      knotDeltaMin_le_gap hn t ⟨0, by omega⟩)
    (by change δ ≤ (if h : 2 ≤ n then Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin (n - 1) ↦ t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) else 0)
        simp only [hn, ↓reduceDIte]; refine (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ ?_
        dsimp only [t]; push_cast; linarith)
  have hratio : knotDeltaMax 0 b t / knotDeltaMin t = 1 := by
    rw [hdmax, hdmin, div_self hδ_pos.ne']
  have hD_abs : |D₁ * δ ^ 2| ≤ lam := by
    have hceil : b * (|D₁| + 1) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hδ_le : δ ≤ 1 / (|D₁| + 1) := by
      rw [le_div_iff₀ (by positivity)]; dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hn1_pos]; linarith
    have hδ1 : δ ≤ 1 :=
      hδ_le.trans (div_le_one_of_le₀ (by linarith [abs_nonneg D₁]) (by positivity))
    have h1 : |D₁ * δ ^ 2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : δ ^ 2 ≤ δ) (abs_nonneg D₁)).trans
        (((mul_le_mul_of_nonneg_left hδ_le (abs_nonneg D₁)).trans_eq (mul_one_div _ _)).trans
          (div_le_one_of_le₀ (by linarith) (by positivity)))
    exact h1.trans (one_le_pow₀ (by linarith : (1 : ℝ) ≤ K))
  let hm1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioc 0 b)) :=
    SmoothingSpline.memLp_of_continuousOn_Icc continuousOn_const
  let f : IntervalHm 0 b 1 ℝ := ⟨![0], hm1.toLp (fun _ ↦ 1)⟩
  have hf_eval : ∀ x ∈ Icc 0 b, f.eval x = x := fun x hx ↦ by
    rw [IntervalHm.eval_eq_taylor le_rfl f x, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, f,
      Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add, Nat.sub_self, one_mul]
    have hae : ∀ᵐ r ∂volume, r ∈ uIoc 0 x → ((hm1.toLp (fun _ ↦ 1) : ℝ → ℝ) r) = 1 := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) hm1.coeFn_toLp
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, sub_zero]
  have hf_d1 : derivL2Sq 1 f = b := by
    have hae : (fun x ↦ ((f.derivM : ℝ → ℝ) x) ^ 2) =ᵐ[volume.restrict (Ioo 0 b)]
        fun _ ↦ (1 : ℝ) :=
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hm1.coeFn_toLp).mono fun x hx ↦ by
        dsimp only [f] at hx ⊢; rw [hx, one_pow]
    rw [derivL2Sq_self_eq_integral, MeasureTheory.integral_congr_ae hae, setIntegral_const,
      Real.volume_real_Ioo_of_le hb_pos.le, smul_eq_mul, mul_one, sub_zero]
  set s := smoothingSplineHm hb_pos.le le_rfl t ht_icc
    (distinctKnots_of_strictMono (by omega) hmono) hlam (fun i ↦ f.eval (t i))
  let c_half : IntervalHm 0 b 1 ℝ := IntervalHm.ofPoly 0 b ![b / 2]
  have hmin_s : smoothingSplineHmObjective t (fun i ↦ f.eval (t i)) lam s ≤
      smoothingSplineHmObjective t (fun i ↦ f.eval (t i)) lam c_half := by
    have hex := smoothingSplineHmObjective_sub_minimizer hb_pos.le le_rfl t ht_icc
      (distinctKnots_of_strictMono (by omega) hmono) hlam (fun i ↦ f.eval (t i)) c_half
    have hnn := (isCoercive_smoothingSplineHmBilin (E := ℝ) hb_pos.le le_rfl t ht_icc
      (distinctKnots_of_strictMono (by omega) hmono) hlam).apply_self_nonneg (c_half - s)
    dsimp only [s] at hex hnn ⊢; linarith
  have hc_obj : smoothingSplineHmObjective t (fun i ↦ f.eval (t i)) lam c_half ≤ b ^ 2 / 4 := by
    have hc_dm : c_half.derivM = 0 := rfl
    change (1 / (n : ℝ)) * (∑ i : Fin n, ‖c_half.eval (t i) - f.eval (t i)‖ ^ 2) +
      lam * ‖c_half.derivM‖ ^ 2 ≤ b ^ 2 / 4
    rw [hc_dm, norm_zero, sq, mul_zero, mul_zero, add_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum : (∑ i : Fin n, ‖c_half.eval (t i) - f.eval (t i)‖ ^ 2) ≤ (n : ℝ) * (b ^ 2 / 4) := by
      calc (∑ i : Fin n, ‖c_half.eval (t i) - f.eval (t i)‖ ^ 2)
          ≤ ∑ _i : Fin n, (b ^ 2 / 4) := Finset.sum_le_sum fun i _ ↦ by
            rw [IntervalHm.ofPoly_eval le_rfl ![b / 2] (ht_icc i), Fin.sum_univ_one,
              hf_eval (t i) (ht_icc i), Real.norm_eq_abs, sq_abs]
            simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
              Matrix.cons_val_zero, smul_eq_mul, one_mul]; nlinarith [(ht i).1, (ht i).2]
        _ = (n : ℝ) * (b ^ 2 / 4) := by simp
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  have hdm_le : ‖s.derivM‖ ≤ K / 2 := by
    have hdata_nn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ‖s.eval (t i) - f.eval (t i)‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmin_s' : (1 / (n : ℝ)) * (∑ i : Fin n, ‖s.eval (t i) - f.eval (t i)‖ ^ 2) +
        lam * ‖s.derivM‖ ^ 2 ≤ b ^ 2 / 4 := hmin_s.trans hc_obj
    have h1 : lam * ‖s.derivM‖ ^ 2 ≤ lam * (K ^ 2 / 4) :=
      (by linarith : lam * ‖s.derivM‖ ^ 2 ≤ b ^ 2 / 4).trans_eq (by dsimp [b, lam]; ring)
    nlinarith [(mul_le_mul_iff_right₀ hlam).mp h1, norm_nonneg s.derivM]
  have hosc : ∀ x ∈ Icc 0 b, |s.eval x - s.jetA 0| ≤ b / 32 := fun x hx ↦ by
    have hev : s.eval x - s.jetA 0 =
        ∫ r in 0..x, ((x - r) ^ 0 / (Nat.factorial 0 : ℝ)) • (s.derivM : ℝ → ℝ) r := by
      rw [IntervalHm.eval_eq_taylor le_rfl s x, Fin.sum_univ_one]; simp
    have hrem := s.norm_taylorRemainder_le hb_pos.le 0 hx
    rw [← hev, Real.norm_eq_abs, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, show Real.sqrt b = K ^ 2 by
        dsimp [b]; rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg K)]] at hrem
    have hK3 : K ^ 2 * (K / 2) ≤ b / 32 := by
      dsimp [b]; linarith [mul_le_mul_of_nonneg_right hK16 (by positivity : 0 ≤ K ^ 3)]
    exact hrem.trans ((mul_le_mul_of_nonneg_left hdm_le (sq_nonneg K)).trans hK3)
  have hsub_lb : ∀ a₁ b₁ : ℝ, 0 ≤ a₁ → b₁ ≤ b → b₁ - a₁ = b / 4 →
      (∀ x ∈ Ioo a₁ b₁, b ^ 2 / 64 ≤ ((f - s).eval x) ^ 2) → b ^ 3 / 256 ≤ derivL2Sq 0 (f - s) :=
    fun a₁ b₁ ha₁ hb₁ hlen hpt ↦ by
      rw [derivL2Sq_zero_eq le_rfl]
      have hsub : Ioo a₁ b₁ ⊆ Ioo 0 b := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hint_err : IntegrableOn (fun x ↦ ((f - s).eval x) ^ 2) (Ioo 0 b) volume :=
        ((((f - s).continuousOn_derivK hb_pos.le 0).pow 2).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hmono_set := setIntegral_mono_set hint_err (ae_of_all _ fun _ ↦ sq_nonneg _)
        hsub.eventuallySubset
      have hint_sub := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hint_err.mono_set hsub) measurableSet_Ioo hpt
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul, hlen]
        at hint_sub; linarith
  have herr_lb : b ^ 3 / 256 ≤ derivL2Sq 0 (f - s) := by
    by_cases hc : s.jetA 0 ≤ b / 2
    · refine hsub_lb (3 * b / 4) b (by positivity) le_rfl (by ring) fun x hx ↦ ?_
      have hx_icc : x ∈ Icc 0 b := ⟨by linarith [hx.1], hx.2.le⟩
      rw [IntervalHm.eval_sub f s hx_icc, hf_eval x hx_icc]
      have hgap : b / 8 ≤ x - s.eval x := by linarith [(abs_le.mp (hosc x hx_icc)).2, hx.1]
      nlinarith
    · push Not at hc; refine hsub_lb 0 (b / 4) le_rfl (by linarith) (by ring) fun x hx ↦ ?_
      have hx_icc : x ∈ Icc 0 b := ⟨hx.1.le, by linarith [hx.2]⟩
      rw [IntervalHm.eval_sub f s hx_icc, hf_eval x hx_icc]
      have hgap : x - s.eval x ≤ -(b / 8) := by linarith [(abs_le.mp (hosc x hx_icc)).1, hx.2]
      nlinarith
  have hclaim_ub : H₀ * paperRagozinL p D₁ 0 b 1 t lam * derivL2Sq 1 f < b ^ 3 / 256 := by
    rw [paperRagozinL_def, hratio, hdmax, hf_d1, sub_zero]
    have hfrac_le : |(n : ℝ) * δ / b| ≤ 1 := by
      rw [show (n : ℝ) * δ / b = (n : ℝ) / (n + 1 : ℝ) by dsimp [δ]; field_simp [hb_pos.ne'],
        abs_of_nonneg (by positivity)]; exact (div_le_one hn1_pos).mpr (by linarith)
    have hL_abs : |p 1 * ((n : ℝ) * δ / b) * (lam / 2) + D₁ * δ ^ (2 * 1)| ≤
        (|p 1| / 2 + 1) * lam := by
      have h1 : |p 1 * ((n : ℝ) * δ / b) * (lam / 2)| ≤ (|p 1| / 2) * lam := by
        rw [abs_mul, abs_mul, abs_of_pos (half_pos hlam)]
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg (p 1))) (half_pos hlam).le]
      exact (abs_add_le _ _).trans (by change _ + |D₁ * δ ^ 2| ≤ _; linarith)
    have hprod_le : H₀ * (p 1 * ((n : ℝ) * δ / b) * (lam / 2) + D₁ * δ ^ (2 * 1)) * b ≤
        C₀ * K ^ 10 := (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_pos hb_pos]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_abs (abs_nonneg H₀))
        hb_pos.le).trans_eq (by dsimp [C₀, lam, b]; ring)
    have hK_gt : 256 * C₀ < K := lt_of_lt_of_le (by linarith) (le_max_right 16 (256 * C₀ + 1))
    have hmul := mul_lt_mul_of_pos_right (by nlinarith : 256 * C₀ < K ^ 2)
      (by positivity : 0 < K ^ 10)
    have hb3 : b ^ 3 / 256 = K ^ 2 * K ^ 10 / 256 := by dsimp [b]; ring
    exact hprod_le.trans_lt (by rw [hb3]; linarith)
  exact ⟨b, hb_pos, n, hn, t, hmono, ht, lam, hlam, f, hratio, by rw [hf_d1]; exact hb_pos,
    hclaim_ub.trans_le herr_lb⟩

/-! ### 2. Utreras Noise-Spline, Zero-Crossing, and Encoder Nullspace Counterexamples -/

/-- **Erratum 4 counterexample (`\label{eq:smooth_spline_linear_eq}` line 1319,
`\label{th:lit_spline_noisy}` line 1325, & `\label{sec:proof_noisy}` line 1670):** on
`IntervalHm (-1) 1 2 ℝ` with `n = 2`, `t = (-1/2, 1/2)`, `λ = 1`, zero noise `ε = 0` (`σ₀ = 0`),
and `f(x) = 1`, `S(ε) = 0` whereas `‖f - S(ε)‖_{L^2}^2 = 2 > 0`. -/
theorem erratum_eq39_thm7_nonzero_target_at_zero_noise :
    let ℙ := canonicalProb 2 0 1
    let ε := zeroWorkerNoise (CanonicalSample 2 0 1) 2 1
    let t : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let ht : ∀ i : Fin 2, t i ∈ Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [t]
    let hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [t]
    let hd := distinctKnots_of_strictMono le_rfl hmono
    let f : IntervalHm (-1) 1 2 ℝ := IntervalHm.ofPoly (-1) 1 ![1, 0]
    let S_op := smoothingSplineHmLinear (E := ℝ) (by norm_num : (-1 : ℝ) ≤ 1)
      (by norm_num : 1 ≤ 2) t ht hd zero_lt_one
    IsWorkerNoise ℙ 0 ε ∧
      (∫ ω, derivL2Sq 0 (f - S_op (fun i ↦ f.eval (t i) + ε ω i 0)) ∂ℙ) = 0 ∧
      derivL2Sq 0 (f - S_op (fun i ↦ f.eval (t i))) = 0 ∧
      (∫ ω, derivL2Sq 0 (S_op (fun i ↦ ε ω i 0)) ∂ℙ) = 0 ∧
      (∫ ω, derivL2Sq 0 (f - S_op (fun i ↦ ε ω i 0)) ∂ℙ) = 2 ∧
      ∀ Q₀ : ℝ, ¬ ((∫ ω, derivL2Sq 0 (f - S_op (fun i ↦ ε ω i 0)) ∂ℙ) ≤
        (Q₀ * (0 : ℝ) ^ 2 / (2 : ℝ)) * (1 : ℝ) ^ (-(1 : ℝ) / 4)) := by
  intro ℙ ε t ht hmono hd f S_op
  have hε0 : ∀ ω i, ε ω i 0 = 0 := fun _ _ ↦ by simp [ε]
  have hbias0 : derivL2Sq 0 (f - S_op (fun i ↦ f.eval (t i))) = 0 :=
    (ragozin_error_eq_zero_ofPoly (by norm_num) (by norm_num) t ht hd zero_lt_one ![1, 0] 0).2
  have hSop0 : S_op 0 = 0 := map_zero S_op
  have hf_l2 : derivL2Sq 0 f = 2 := by
    rw [derivL2Sq_zero_eq (by norm_num : 1 ≤ 2), setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      show (f.eval x) ^ 2 = (1 : ℝ) by
        rw [IntervalHm.ofPoly_eval (by norm_num : 1 ≤ 2) ![1, 0] (Ioo_subset_Icc_self hx),
          Fin.sum_univ_two]; norm_num,
      setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]; norm_num
  have hlhs0 : (∫ ω, derivL2Sq 0 (f - S_op (fun i ↦ f.eval (t i) + ε ω i 0)) ∂ℙ) = 0 := by
    simp_rw [hε0, add_zero, hbias0]; exact MeasureTheory.integral_zero _ ℝ
  have hvar_true : (∫ ω, derivL2Sq 0 (S_op (fun i ↦ ε ω i 0)) ∂ℙ) = 0 := by
    simp_rw [hε0]; change (∫ _, derivL2Sq 0 (S_op 0) ∂ℙ) = 0
    rw [hSop0, derivL2Sq_zero_right (by norm_num)]; exact MeasureTheory.integral_zero _ ℝ
  have hvar_bad : (∫ ω, derivL2Sq 0 (f - S_op (fun i ↦ ε ω i 0)) ∂ℙ) = 2 := by
    simp_rw [hε0]; change (∫ _, derivL2Sq 0 (f - S_op 0) ∂ℙ) = 2
    rw [hSop0, sub_zero, hf_l2, MeasureTheory.integral_const, probReal_univ, one_smul]
  refine ⟨isWorkerNoise_zeroWorkerNoise ℙ, hlhs0, hbias0, hvar_true, hvar_bad, fun Q₀ hle ↦ ?_⟩
  rw [hvar_bad] at hle; norm_num at hle

/-- **Erratum 5 counterexample (`\label{lem:norm_infty_bound_1}`,
lines 1420--1444):** under nonzero worker noise (`σ₀ = 1` on `canonicalProb 2 0 1`), at the
realization `y_noisy r = 1` with `g = 0`, `optimalDecoder` equals `1` on `[-1, 1]`, so `h = u_dec -
g` has **no** zero crossing in `(-1, 1)` and satisfies `‖h'‖_{L^2} = 0` while `h(0) = 1 > 0`. -/
theorem erratum_lem4_noisy_constant_shift_no_zero_crossing :
    let β : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    let hβ : StrictMono β := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [β]
    let hβ_mem : ∀ n : Fin 2, β n ∈ Ioo (-1 : ℝ) 1 := fun n ↦ by fin_cases n <;> norm_num [β]
    let A : Finset (Fin 2) := Finset.univ
    let hA : 2 ≤ A.card := by simp [A]
    let g : IntervalH2 (-1) 1 ℝ := 0
    let ω₀ : CanonicalSample 2 0 1 := (⟨fun _ ↦ true, by simp⟩, fun _ _ ↦ true)
    let y_noisy : Fin A.card → ℝ :=
      fun r ↦ g.eval (subKnots β A r) + subNoise (canonicalNoise 2 0 1 1) A ω₀ r
    let u_dec := optimalDecoder β hβ hβ_mem A hA zero_lt_one y_noisy
    IsWorkerNoise (canonicalProb 2 0 1) 1 (canonicalNoise 2 0 1 1) ∧
      (∀ r : Fin A.card, y_noisy r = 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, (u_dec - g).eval x = 1) ∧
      (¬ ∃ x ∈ Ioo (-1 : ℝ) 1, (u_dec - g).eval x = 0) ∧
      (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2) = 0 ∧
      ¬ (|(u_dec - g).eval 0| ≤
        2 * Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).eval s) ^ 2) *
          Real.sqrt (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2)) := by
  intro β hβ hβ_mem A hA g ω₀ y_noisy u_dec
  have hy_one : ∀ r : Fin A.card, y_noisy r = 1 := fun r ↦ by
    dsimp only [y_noisy, g, ω₀]
    rw [IntervalH2.eval_zero (Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)), zero_add,
      subNoise_apply, canonicalNoise_apply]; simp
  have hsymm : (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u_dec =
      IntervalHm.ofPoly (-1) 1 ![1, 0] := by
    dsimp only [u_dec]; rw [equivIntervalH2_symm_optimalDecoder,
      show y_noisy = fun r : Fin A.card ↦ ∑ j : Fin 2,
        ((subKnots β A r - (-1)) ^ j.1 / (j.1.factorial : ℝ)) • (![1, 0] : Fin 2 → ℝ) j from
        funext fun r ↦ by rw [hy_one r, Fin.sum_univ_two]; norm_num]
    exact smoothingSplineHm_ofPoly (by norm_num) (by norm_num) (subKnots β A)
      (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r))
      (distinct_subKnots hβ hA) zero_lt_one ![1, 0]
  have hu_eq : u_dec = IntervalHm.equivIntervalH2 (-1) 1 ℝ (IntervalHm.ofPoly (-1) 1 ![1, 0]) := by
    rw [← hsymm, (IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply]
  have heval1 : ∀ x ∈ Icc (-1 : ℝ) 1, (u_dec - g).eval x = 1 := fun x hx ↦ by
    rw [show u_dec - g = u_dec from sub_zero u_dec, hu_eq,
      IntervalHm.equivIntervalH2_eval (by norm_num) _ hx,
      IntervalHm.ofPoly_eval (by norm_num : 1 ≤ 2) ![1, 0] hx, Fin.sum_univ_two]; norm_num
  have hjet1 : (IntervalHm.ofPoly (-1) 1 (![1, 0] : Fin 2 → ℝ)).jetA ⟨1, by omega⟩ = 0 := rfl
  have hderiv0 : (∫ s in Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2) = 0 := by
    have hpt : ∀ s ∈ Ioo (-1 : ℝ) 1, ((u_dec - g).deriv1 s) ^ 2 = 0 := fun s hs ↦ by
      rw [show u_dec - g = u_dec from sub_zero u_dec, hu_eq, IntervalHm.equivIntervalH2_deriv1,
        IntervalHm.derivK_pred _ (by norm_num : 1 ≤ 2)]
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-1) s →
          (((IntervalHm.ofPoly (-1) 1 (![1, 0] : Fin 2 → ℝ)).derivM : ℝ → ℝ) x) = 0 := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hs.1.le]
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2.le)
          (Lp.coeFn_zero ℝ 2 _)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, hjet1]; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]; exact MeasureTheory.integral_zero _ ℝ
  refine ⟨(isWorkerNoise_canonical 2 0 1 zero_le_one).1, hy_one, heval1,
    fun ⟨x, hx, hz⟩ ↦ by linarith [heval1 x (Ioo_subset_Icc_self hx)], hderiv0, fun hle ↦ ?_⟩
  rw [heval1 0 (by norm_num), hderiv0, Real.sqrt_zero, mul_zero] at hle; norm_num at hle

/-- Paper's factor `C(λ₀) = max{4, λ₀}^{1/2} / max{λ₀^{1/4}, c}` from Appendix B.2
(`\label{sec:proof_noisy}`, line 1753), where `c = w̃_max / w_max`. -/
def thm2PaperRatio (c lam₀ : ℝ) : ℝ :=
  (max 4 lam₀) ^ (1 / 2 : ℝ) / max (lam₀ ^ (1 / 4 : ℝ)) c

/-- Definitional unfolding of `thm2PaperRatio`. -/
theorem thm2PaperRatio_def (c lam₀ : ℝ) :
    thm2PaperRatio c lam₀ = (max 4 lam₀) ^ (1 / 2 : ℝ) / max (lam₀ ^ (1 / 4 : ℝ)) c := by rfl

/-- **Erratum 6 counterexample (`\label{th:conv_rate_noisy}` line 392 vs.
`\label{sec:proof_noisy}` line 1753):** `thm2PaperRatio c` is **not** increasing in `λ₀ > 0`: for
every `0 < c < √2` (e.g. `c = 1`), `thm2PaperRatio c 4 < thm2PaperRatio c (c^4)` (`√2 < 2` at
`c = 1`), and `¬ StrictMonoOn (thm2PaperRatio c) (Ioi 0)` for all `c > 0`. -/
theorem erratum_thm2_c_ratio_not_increasing :
    thm2PaperRatio 1 1 = 2 ∧ thm2PaperRatio 1 4 = Real.sqrt 2 ∧
      thm2PaperRatio 1 4 < thm2PaperRatio 1 1 ∧
      (∀ {c : ℝ}, 0 < c → c < Real.sqrt 2 → ¬ MonotoneOn (thm2PaperRatio c) (Ioi 0)) ∧
      (∀ {c : ℝ}, 0 < c → ¬ StrictMonoOn (thm2PaperRatio c) (Ioi 0)) := by
  have h4_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4_quarter : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
      h4_half, Real.sqrt_eq_rpow]
  have hdiv_sqrt2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs]; exact (Real.sq_sqrt (by norm_num)).symm
  have hc1_1 : thm2PaperRatio 1 1 = 2 := by
    rw [thm2PaperRatio_def, max_eq_left (by norm_num : (1 : ℝ) ≤ 4), h4_half, Real.one_rpow,
      max_self, div_one]
  have hc1_4 : thm2PaperRatio 1 4 = Real.sqrt 2 := by
    have h1_le : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    rw [thm2PaperRatio_def, max_self, h4_half, h4_quarter, max_eq_left h1_le, hdiv_sqrt2]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_mono : ∀ {c : ℝ}, 0 < c → c < Real.sqrt 2 → ¬ MonotoneOn (thm2PaperRatio c) (Ioi 0) :=
    fun {c} hc hclt hmono ↦ by
      have hc2_lt : c ^ 2 < 2 := by
        have h := pow_lt_pow_left₀ hclt hc.le two_ne_zero; rwa [Real.sq_sqrt (by norm_num)] at h
      have hc4_lt : c ^ 4 < 4 := by nlinarith [sq_nonneg c]
      have hc4_q : (c ^ 4) ^ (1 / 4 : ℝ) = c := by
        rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc.le]; norm_num
      have hle := hmono (by positivity : 0 < c ^ 4) (by norm_num : (0 : ℝ) < 4) hc4_lt.le
      rw [thm2PaperRatio_def, thm2PaperRatio_def, max_eq_left hc4_lt.le, max_self, h4_half, hc4_q,
        max_self, h4_quarter, max_eq_left hclt.le, hdiv_sqrt2, div_le_iff₀ hc] at hle
      have hprod : c * Real.sqrt 2 < 2 := by
        have h1 := mul_lt_mul_of_pos_right hclt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
        rwa [Real.mul_self_sqrt (by norm_num)] at h1
      linarith
  have hnot_strict : ∀ {c : ℝ}, 0 < c → ¬ StrictMonoOn (thm2PaperRatio c) (Ioi 0) :=
    fun {c} hc hstrict ↦ by
      by_cases hclt : c < Real.sqrt 2
      · exact hnot_mono hc hclt hstrict.monotoneOn
      · push Not at hclt
        have h1_le : (1 : ℝ) ≤ c :=
          (Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)).le.trans
            hclt
        have hv1 : thm2PaperRatio c 1 = 2 / c := by
          rw [thm2PaperRatio_def, max_eq_left (by norm_num : (1 : ℝ) ≤ 4), h4_half, Real.one_rpow,
            max_eq_right h1_le]
        have hv4 : thm2PaperRatio c 4 = 2 / c := by
          rw [thm2PaperRatio_def, max_self, h4_half, h4_quarter, max_eq_right hclt]
        have hlt := hstrict (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 4) (by norm_num)
        linarith
  exact ⟨hc1_1, hc1_4, by linarith, hnot_mono, hnot_strict⟩

/-- **Erratum 7a counterexample (`\label{prop:encoder_optimal}`, line 433):** when `q = 0`, for
every `M ≥ 0`, `0 ≤ lam_e`, and `R > M`, the constant encoder `u_R(t) = √(R + 1)` globally
minimizes `encoderLinearUpperBound α x 0 lam_e M` while `‖u_R‖ ^ 2 = R + 1 > M`. -/
theorem erratum_prop1_zero_lipschitz_unbounded_minimizer {K : ℕ} (α x : Fin K → ℝ)
    {lam_e M R : ℝ} (hlam_e : 0 ≤ lam_e) (hM : 0 ≤ M) (hMR : M < R) :
    let u_R := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1) (Polynomial.C (Real.sqrt (R + 1)))
    IsMinOn (encoderLinearUpperBound α x 0 lam_e M) Set.univ u_R ∧
      ‖u_R‖ ^ 2 = R + 1 ∧ M < ‖u_R‖ ^ 2 := by
  intro u_R
  have hvalA : u_R.valA = Real.sqrt (R + 1) := by
    rw [← u_R.eval_left,
      polyToIntervalH2_eval (by norm_num) _ (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1),
      Polynomial.eval_C]
  have hderivA : u_R.derivA = 0 := by
    rw [← u_R.deriv1_left,
      polyToIntervalH2_deriv1 (by norm_num) _ (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1),
      Polynomial.derivative_C, Polynomial.eval_zero]
  have hd2_sq : ‖u_R.deriv2‖ ^ 2 = 0 := by
    have hae : (fun t ↦ ‖(u_R.deriv2 : ℝ → ℝ) t‖ ^ 2) =ᵐ[volume.restrict (Ioc (-1) 1)]
        fun _ ↦ (0 : ℝ) :=
      (polyToIntervalH2_deriv2_ae (by norm_num : (-1 : ℝ) ≤ 1)
        (Polynomial.C (Real.sqrt (R + 1)))).mono fun t ht ↦ by dsimp only [u_R]; rw [ht]; simp
    rw [u_R.norm_deriv2_sq_eq_integral, MeasureTheory.integral_congr_ae hae]
    exact MeasureTheory.integral_zero _ ℝ
  have hnorm_sq : ‖u_R‖ ^ 2 = R + 1 := by
    rw [u_R.norm_sq_eq, hvalA, hderivA, hd2_sq, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith : 0 ≤ R + 1), norm_zero, zero_pow two_ne_zero, add_zero, add_zero]
  have hmin : IsMinOn (encoderLinearUpperBound α x 0 lam_e M) Set.univ u_R := fun v _ ↦ by
    change encoderLinearUpperBound α x 0 lam_e M u_R ≤ encoderLinearUpperBound α x 0 lam_e M v
    rw [encoderLinearUpperBound_def, encoderLinearUpperBound_def, prop1M1_def, prop1M2_def, hd2_sq,
      show (2 * (0 : ℝ) ^ 2 / (K : ℝ)) = 0 by norm_num, zero_mul, zero_mul, zero_add, zero_add]
    have hc_nn : 0 ≤ lam_e * (73 + 4 * 73 ^ 2 * M) := by positivity
    nlinarith [mul_nonneg hc_nn (sq_nonneg ‖v.deriv2‖)]
  exact ⟨hmin, hnorm_sq, by linarith⟩

/-- **Erratum 7b counterexample (`\label{lem:ridge_reg_weight_upperbound}`, lines 1931--1986):**
for **any** finite family `b : Fin d → IntervalH2 (-1) 1 ℝ` whose span contains a nonzero affine
function `c₀ + c₁ t`, the second-derivative Gram matrix `Φ_{i, j} = ∫_{-1}^1 b_i''(t) b_j''(t) dt`
satisfies `det Φ = 0` and `¬ Φ.PosDef`. -/
theorem erratum_natural_spline_gram_singular {d : ℕ} (b : Fin d → IntervalH2 (-1) 1 ℝ)
    {c₀ c₁ : ℝ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (hspan : polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
      (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X) ∈ Submodule.span ℝ (Set.range b)) :
    let Φ : Matrix (Fin d) (Fin d) ℝ := fun i j ↦ ⟪(b i).deriv2, (b j).deriv2⟫_ℝ
    (∀ i j : Fin d, Φ i j = ∫ t in Ioo (-1 : ℝ) 1, (b i).deriv2 t * (b j).deriv2 t) ∧
      Φ.det = 0 ∧ ¬ Φ.PosDef := by
  intro Φ
  set u_aff := polyToIntervalH2 (by norm_num : (-1 : ℝ) ≤ 1)
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X)
  have hu_ne : u_aff ≠ 0 := fun h0 ↦ by
    have hm1 : u_aff.eval (-1) = 0 := by rw [h0, IntervalH2.eval_zero (by norm_num)]
    have hp1 : u_aff.eval 1 = 0 := by rw [h0, IntervalH2.eval_zero (by norm_num)]
    rw [polyToIntervalH2_eval (by norm_num) _ (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)] at hm1
    rw [polyToIntervalH2_eval (by norm_num) _ (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)] at hp1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_neg, mul_one] at hm1 hp1
    rcases hc with h | h <;> exact h (by linarith)
  have hu_d2 : u_aff.deriv2 = 0 :=
    Lp.ext <| ((polyToIntervalH2_deriv2_ae (by norm_num : (-1 : ℝ) ≤ 1)
      (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X)).trans
        (Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp))).trans
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (-1 : ℝ) 1))).symm
  obtain ⟨w, hw_sum⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hw_ne : w ≠ 0 := fun hw0 ↦ hu_ne (by rw [← hw_sum, hw0]; simp)
  have hw_d2 : ∑ j : Fin d, w j • (b j).deriv2 = 0 := by
    have h := congrArg (IntervalH2.deriv2CLM (-1) 1 ℝ) hw_sum
    rw [map_sum, IntervalH2.deriv2CLM_apply, hu_d2] at h
    simpa only [map_smul, IntervalH2.deriv2CLM_apply] using h
  have hΦw : Φ *ᵥ w = 0 := funext fun i ↦ by
    change (∑ j : Fin d, ⟪(b i).deriv2, (b j).deriv2⟫_ℝ * w j) = 0
    rw [show (∑ j : Fin d, ⟪(b i).deriv2, (b j).deriv2⟫_ℝ * w j) =
        ⟪(b i).deriv2, ∑ j : Fin d, w j • (b j).deriv2⟫_ℝ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_right, mul_comm],
      hw_d2, inner_zero_right]
  have hdet0 : Φ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hΦw⟩
  have hentry : ∀ i j : Fin d,
      Φ i j = ∫ t in Ioo (-1 : ℝ) 1, (b i).deriv2 t * (b j).deriv2 t := fun i j ↦ by
    change ⟪(b i).deriv2, (b j).deriv2⟫_ℝ = _
    rw [L2.inner_def, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  exact ⟨hentry, hdet0, fun hpos ↦ (ne_of_gt hpos.det_pos) hdet0⟩

/-! ### 3. Surviving-Subset Mesh-Ratio, Utreras `S`-Dependence, and Berrut Rate Counterexamples -/

private lemma filter_ge_card_and_emb {N k : ℕ} (hk : k ≤ N) :
    let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ k ≤ n.1)
    A.card = N - k ∧ ∀ j : Fin A.card, (A.orderEmbOfFin rfl j).1 = k + j.1 := by
  intro A
  have hcard : A.card = N - k := by
    let e : Fin (N - k) → Fin N := fun j ↦ ⟨k + j.1, by omega⟩
    have he_inj : Function.Injective e := fun i j hij ↦
      Fin.ext (by have := congrArg Fin.val hij; dsimp [e] at this; omega)
    have him : Finset.univ.image e = A := by
      ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter,
        Fin.ext_iff, e]
      exact ⟨fun ⟨j, hj⟩ ↦ by omega, fun hn ↦ ⟨⟨n.1 - k, by omega⟩, by dsimp only; omega⟩⟩
    rw [← him, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  refine ⟨hcard, fun j ↦ ?_⟩
  let emb := A.orderEmbOfFin rfl
  have hemb_ge : ∀ r : Fin A.card, k ≤ (emb r).1 := fun r ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A rfl r)).2
  have hemb_step : ∀ a b : Fin A.card, a ≤ b → (b.1 - a.1) + (emb a).1 ≤ (emb b).1 :=
    fun a b hab ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
      induction d generalizing a with
      | zero => have : a = b := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        have ha1 : a.1 + 1 < A.card := by have := b.2; omega
        have hlt : (emb a).1 < (emb ⟨a.1 + 1, ha1⟩).1 :=
          emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hrec := ih (a := ⟨a.1 + 1, ha1⟩) (Fin.mk_le_mk.mpr (by simp; omega)) (by simp; omega)
        dsimp only at hrec; omega
  have hk_lt : 0 < A.card := Nat.zero_lt_of_lt j.2
  have hj_lt : j.1 < N - k := hcard ▸ j.2
  have hlo := hemb_step ⟨0, hk_lt⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h0_ge := hemb_ge ⟨0, hk_lt⟩
  have hhi := hemb_step j ⟨N - k - 1, by rw [hcard]; omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have htop : (emb ⟨N - k - 1, by rw [hcard]; omega⟩).1 ≤ N - 1 := by
    have := (emb ⟨N - k - 1, by rw [hcard]; omega⟩).2; omega
  change (emb j).1 = k + j.1
  dsimp only at hlo hhi; omega

private lemma filter_lt_card_and_emb {N M : ℕ} (hM : M ≤ N) :
    let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ n.1 < M)
    A.card = M ∧ ∀ j : Fin A.card, (A.orderEmbOfFin rfl j).1 = j.1 := by
  intro A
  have hcard : A.card = M := by
    let e : Fin M → Fin N := fun j ↦ ⟨j.1, by omega⟩
    have he_inj : Function.Injective e := fun i j hij ↦
      Fin.ext (by have := congrArg Fin.val hij; dsimp [e] at this; omega)
    have him : Finset.univ.image e = A := by
      ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter,
        Fin.ext_iff, e]
      exact ⟨fun ⟨j, hj⟩ ↦ by omega, fun hn ↦ ⟨⟨n.1, hn⟩, rfl⟩⟩
    rw [← him, Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  refine ⟨hcard, fun j ↦ ?_⟩
  let emb := A.orderEmbOfFin rfl
  have hemb_lt : ∀ r : Fin A.card, (emb r).1 < M := fun r ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem A rfl r)).2
  have hemb_step : ∀ a b : Fin A.card, a ≤ b → (b.1 - a.1) + (emb a).1 ≤ (emb b).1 :=
    fun a b hab ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
      induction d generalizing a with
      | zero => have : a = b := Fin.ext (by omega); subst this; simp
      | succ d ih =>
        have ha1 : a.1 + 1 < A.card := by have := b.2; omega
        have hlt : (emb a).1 < (emb ⟨a.1 + 1, ha1⟩).1 :=
          emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hrec := ih (a := ⟨a.1 + 1, ha1⟩) (Fin.mk_le_mk.mpr (by simp; omega)) (by simp; omega)
        dsimp only at hrec; omega
  have hA_pos : 0 < A.card := Nat.zero_lt_of_lt j.2
  have hj_lt : j.1 < M := hcard ▸ j.2
  have hlo := hemb_step ⟨0, hA_pos⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hhi := hemb_step j ⟨M - 1, by rw [hcard]; omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have htop := hemb_lt ⟨M - 1, by rw [hcard]; omega⟩
  change (emb j).1 = j.1
  dsimp only at hlo hhi; omega

private lemma equispaced_grid_props {N : ℕ} (hN : 2 ≤ N) :
    let δ : ℝ := 2 / (N + 1 : ℝ)
    let β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
    0 < δ ∧ StrictMono β ∧ (∀ n, β n ∈ Ioo (-1 : ℝ) 1) ∧
      betaDeltaMax β = δ ∧ betaDeltaMin β = δ := by
  intro δ β
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hβ : StrictMono β := fun i j hij ↦ by
    have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; dsimp [β]; nlinarith
  have hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1 := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n.1 + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.1 + 1)
    have h2 : (n.1 + 1 : ℝ) < (N + 1 : ℝ) := by exact_mod_cast (by omega : n.1 + 1 < N + 1)
    have htop : (n.1 + 1 : ℝ) * δ < 2 :=
      (mul_lt_mul_of_pos_right h2 hδ_pos).trans_eq (by dsimp [δ]; field_simp)
    dsimp [β]; exact ⟨by nlinarith, by linarith⟩
  have hext_gap : ∀ i : Fin (N + 1),
      betaExtKnot β ⟨i.1 + 1, by omega⟩ - betaExtKnot β ⟨i.1, by omega⟩ = δ := fun i ↦ by
    rw [betaExtKnot_def, betaExtKnot_def]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self,
        show (0 : ℕ) < N by omega, ↓reduceDIte]
      dsimp [β]; simp
    · have hi1N : i.1 - 1 < N := by omega
      have his0 : i.1 + 1 ≠ 0 := by omega
      by_cases hiN : i.1 < N
      · simp only [hi0, ↓reduceIte, hi1N, ↓reduceDIte, his0, Nat.add_sub_cancel, hiN]
        dsimp [β]; rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]; ring
      · have hi_eq : i.1 = N := by omega
        simp only [hi0, ↓reduceIte, hi1N, ↓reduceDIte, his0, Nat.add_sub_cancel, hiN]
        dsimp [β]; rw [hi_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        dsimp [δ]; field_simp [hN1]; ring
  have hdmax : betaDeltaMax β = δ := by
    rw [betaDeltaMax_def]
    exact le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hext_gap i).le)
      ((hext_gap 0).symm ▸ Finset.le_sup'
        (fun r : Fin (N + 1) ↦ betaExtKnot β r.succ - betaExtKnot β r.castSucc)
        (Finset.mem_univ (0 : Fin (N + 1))))
  have hdmin : betaDeltaMin β = δ := by
    rw [betaDeltaMin_def]; simp only [hN, ↓reduceDIte]
    let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq ?_)
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
    · dsimp [β]; simp; ring
    · dsimp [β]; push_cast; ring_nf; linarith
  exact ⟨hδ_pos, hβ, hβ_mem, hdmax, hdmin⟩

/-- **Erratum 5a counterexample (`\label{th:conv_rate_noisy}`, `\label{sec:proof_noisy}` lines
1676--1686):** for every `S ≥ 1` and `N ≥ S + 2`, dropping the first `S` consecutive workers on
equispaced knots `β_n = -1 + 2(n + 1)/(N + 1)` (`Δ_max / Δ_min = 1`) yields a surviving subset `A`
with `N - S ≤ |A|` and `Δ_max^A / Δ_min^A = S + 1 > S`. -/
theorem erratum_uniform_grid_consecutive_stragglers_ratio_ge_succ (S N : ℕ) (hS : 1 ≤ S)
    (hN : S + 2 ≤ N) :
    let δ : ℝ := 2 / (N + 1 : ℝ)
    let β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
    let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ S ≤ n.1)
    StrictMono β ∧ (∀ n, β n ∈ Ioo (-1 : ℝ) 1) ∧ betaDeltaMax β / betaDeltaMin β = 1 ∧
      N - S ≤ A.card ∧ 2 ≤ A.card ∧ subBetaDeltaMax β A / subBetaDeltaMin β A = (S + 1 : ℝ) := by
  intro δ β A
  obtain ⟨hδ_pos, hβ, hβ_mem, hdmax, hdmin⟩ := equispaced_grid_props (by omega : 2 ≤ N)
  obtain ⟨hA_card, hemb⟩ := filter_ge_card_and_emb (N := N) (k := S) (by omega)
  have hA2 : 2 ≤ A.card := by rw [hA_card]; omega
  have hsub_val : ∀ j : Fin A.card, subKnots β A j = -1 + ((S : ℝ) + j.1 + 1) * δ := fun j ↦ by
    rw [subKnots_apply]; dsimp only [β]; rw [hemb j]; push_cast; ring
  have hgap : ∀ i : Fin (A.card + 1),
      betaExtKnot (subKnots β A) ⟨i.1 + 1, by omega⟩ -
        betaExtKnot (subKnots β A) ⟨i.1, by omega⟩ =
      if i.1 = 0 then (S + 1 : ℝ) * δ else δ := fun i ↦ by
    rw [betaExtKnot_def, betaExtKnot_def]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, Nat.sub_self,
        show 0 < A.card by omega, ↓reduceDIte]
      rw [hsub_val ⟨0, by omega⟩]; dsimp only; simp
    · have hi_lt : i.1 < N - S + 1 := (by rw [← hA_card]; exact i.2)
      have hiA1 : i.1 - 1 < A.card := by have := i.2; omega
      have his0 : i.1 + 1 ≠ 0 := by omega
      by_cases hiA : i.1 < A.card
      · simp only [hi0, ↓reduceIte, hiA1, ↓reduceDIte, his0, Nat.add_sub_cancel, hiA]
        rw [hsub_val ⟨i.1, hiA⟩, hsub_val ⟨i.1 - 1, hiA1⟩]; dsimp only
        rw [show ((i.1 : ℝ)) = ((i.1 - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]; ring]; ring
      · simp only [hi0, ↓reduceIte, hiA1, ↓reduceDIte, his0, Nat.add_sub_cancel, hiA]
        rw [hsub_val ⟨i.1 - 1, hiA1⟩]; dsimp only
        have hlast_nat : i.1 - 1 = N - S - 1 := by
          have : i.1 = A.card := by have := i.2; omega
          rw [this, hA_card]
        have hlast : ((i.1 - 1 : ℕ) : ℝ) = ((N - S - 1 : ℕ) : ℝ) := by exact_mod_cast hlast_nat
        rw [hlast, Nat.cast_sub (by omega : 1 ≤ N - S), Nat.cast_sub (by omega : S ≤ N),
          Nat.cast_one]
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        dsimp [δ]; field_simp [hN1]; ring
  have hsub_max : subBetaDeltaMax β A = (S + 1 : ℝ) * δ := by
    rw [subBetaDeltaMax_def, betaDeltaMax_def]
    have h0_gap : betaExtKnot (subKnots β A) (0 : Fin (A.card + 1)).succ -
        betaExtKnot (subKnots β A) (0 : Fin (A.card + 1)).castSucc = (S + 1 : ℝ) * δ := by
      have h0 := hgap 0
      have h1 : (⟨(0 : Fin (A.card + 1)).1 + 1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ :
          Fin (A.card + 1 + 1)) = (0 : Fin (A.card + 1)).succ := Fin.ext (by simp)
      have h2 : (⟨(0 : Fin (A.card + 1)).1, Nat.zero_lt_succ _⟩ :
          Fin (A.card + 1 + 1)) = (0 : Fin (A.card + 1)).castSucc := Fin.ext (by simp)
      rw [h1, h2] at h0; simpa only [Fin.val_zero, ↓reduceIte] using h0
    refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_)
      (h0_gap ▸ Finset.le_sup' (fun r : Fin (A.card + 1) ↦
        betaExtKnot (subKnots β A) r.succ - betaExtKnot (subKnots β A) r.castSucc)
        (Finset.mem_univ (0 : Fin (A.card + 1))))
    rw [show i.succ = ⟨i.1 + 1, by omega⟩ from Fin.ext rfl,
      show i.castSucc = ⟨i.1, by omega⟩ from Fin.ext rfl, hgap i]
    split_ifs
    · exact le_rfl
    · have : (1 : ℝ) ≤ S + 1 := by exact_mod_cast (by omega : 1 ≤ S + 1)
      nlinarith
  have hsub_min : subBetaDeltaMin β A = δ := by
    rw [subBetaDeltaMin_def, betaDeltaMin_def]; simp only [hA2, ↓reduceDIte]
    let _ : Nonempty (Fin (A.card - 1)) := ⟨⟨0, by omega⟩⟩
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq ?_)
      ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
    · rw [hsub_val ⟨1, by omega⟩, hsub_val ⟨0, by omega⟩]; dsimp only; push_cast; ring
    · rw [hsub_val ⟨i.1 + 1, by omega⟩, hsub_val ⟨i.1, by omega⟩]; dsimp only; push_cast; linarith
  exact ⟨hβ, hβ_mem, by rw [hdmax, hdmin, div_self hδ_pos.ne'], by rw [hA_card], hA2,
    by rw [hsub_max, hsub_min, mul_div_cancel_right₀ _ hδ_pos.ne']⟩

/-- **Erratum 5b counterexample (`\label{th:conv_rate_noisy}`, `\label{sec:proof_noisy}` lines
1676--1686):** for every `S ≥ 1`, `N ≥ 2 * S + 2`, and **arbitrary** strictly increasing worker
grid `β : Fin N → (-1, 1)`, there exists a surviving set `A` with `N - S ≤ |A|` and
`S < Δ_max^A / Δ_min^A` (refuting any `S`-independent `B_surv` across all `|A| ≥ N - S`). -/
theorem erratum_arbitrary_grid_surv_ratio_gt_S (S N : ℕ) (hS : 1 ≤ S) (hN : 2 * S + 2 ≤ N)
    (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) :
    ∃ A : Finset (Fin N), N - S ≤ A.card ∧ 2 ≤ A.card ∧
      (S : ℝ) < subBetaDeltaMax β A / subBetaDeltaMin β A := by
  have hN2 : 2 ≤ N := by omega
  have hdmin_pos : 0 < betaDeltaMin β := betaDeltaMin_pos hβ hN2
  obtain ⟨i₀, _, hi₀⟩ := by
    let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    exact Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
  have hi₀_eq : betaDeltaMin β = β ⟨i₀.1 + 1, by omega⟩ - β ⟨i₀.1, by omega⟩ := by
    rw [betaDeltaMin_def]; simp only [hN2, ↓reduceDIte]; exact hi₀
  have hgap_sum : ∀ {p q : ℕ} (hpq : p ≤ q) (hq : q < N),
      ((q - p : ℕ) : ℝ) * betaDeltaMin β ≤ β ⟨q, hq⟩ - β ⟨p, by omega⟩ := by
    intro p q hpq hq
    let g : ℕ → ℝ := fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0
    have htele := Finset.sum_range_sub (fun k ↦ g (p + k)) (q - p)
    simp only [Nat.add_zero, g, show p < N by omega, Nat.add_sub_of_le hpq, hq, ↓reduceDIte]
      at htele
    rw [← htele, show ((q - p : ℕ) : ℝ) * betaDeltaMin β =
      ∑ _ ∈ Finset.range (q - p), betaDeltaMin β by simp]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : p + (k + 1) < N := by omega
    have hk0 : p + k < N := by omega
    simp only [hk1, hk0, ↓reduceDIte, betaDeltaMin_def, hN2]
    let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    exact (Finset.inf'_le (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
      (Finset.mem_univ ⟨p + k, by omega⟩)).trans_eq rfl
  have finish : ∀ A : Finset (Fin N), 2 ≤ A.card →
      subBetaDeltaMin β A ≤ betaDeltaMin β → (S : ℝ) * betaDeltaMin β < subBetaDeltaMax β A →
      (S : ℝ) < subBetaDeltaMax β A / subBetaDeltaMin β A := fun A hA2 hmin hmax ↦ by
    have hsub_min_pos : 0 < subBetaDeltaMin β A :=
      lt_of_lt_of_le hdmin_pos (betaDeltaMin_le_subBetaDeltaMin hβ hA2)
    have hS_lt : (S : ℝ) < subBetaDeltaMax β A / betaDeltaMin β := by
      rw [lt_div_iff₀ hdmin_pos]; exact hmax
    exact hS_lt.trans_le (div_le_div_of_nonneg_left
      ((mul_nonneg (Nat.cast_nonneg S) hdmin_pos.le).trans hmax.le) hsub_min_pos hmin)
  by_cases hi₀_ge : S ≤ i₀.1
  · let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ S ≤ n.1)
    obtain ⟨hA_card, hemb⟩ := filter_ge_card_and_emb (N := N) (k := S) (by omega)
    have hA2 : 2 ≤ A.card := by rw [hA_card]; omega
    have hmin_le : subBetaDeltaMin β A ≤ betaDeltaMin β := by
      rw [subBetaDeltaMin_def, betaDeltaMin_def]; simp only [hA2, ↓reduceDIte]
      have hidx : i₀.1 - S < A.card - 1 := by have := i₀.2; rw [hA_card]; omega
      refine (Finset.inf'_le _ (Finset.mem_univ ⟨i₀.1 - S, hidx⟩)).trans_eq ?_
      rw [subKnots_apply, subKnots_apply, hi₀_eq]
      congr 1 <;> apply congrArg β <;> apply Fin.ext <;>
        [rw [hemb ⟨i₀.1 - S + 1, by omega⟩]; rw [hemb ⟨i₀.1 - S, by omega⟩]] <;>
        dsimp only <;> omega
    have hmax_gt : (S : ℝ) * betaDeltaMin β < subBetaDeltaMax β A := by
      rw [subBetaDeltaMax_def, betaDeltaMax_def]
      have h0A : 0 < A.card := by omega
      have hle_sup := Finset.le_sup' (fun r : Fin (A.card + 1) ↦
        betaExtKnot (subKnots β A) r.succ - betaExtKnot (subKnots β A) r.castSucc)
        (Finset.mem_univ (0 : Fin (A.card + 1)))
      have hgap0 : betaExtKnot (subKnots β A) (0 : Fin (A.card + 1)).succ -
          betaExtKnot (subKnots β A) (0 : Fin (A.card + 1)).castSucc = β ⟨S, by omega⟩ - (-1) := by
        rw [betaExtKnot_def, betaExtKnot_def]
        simp only [Fin.val_zero, Fin.val_succ, zero_add, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
          Nat.sub_self, h0A, ↓reduceDIte, subKnots_apply]
        congr 1; apply congrArg β; apply Fin.ext; rw [hemb ⟨0, h0A⟩]; simp
      have hsum := hgap_sum (p := 0) (q := S) (Nat.zero_le S) (by omega)
      simp only [Nat.sub_zero] at hsum
      have h0_mem := (hβ_mem ⟨0, by omega⟩).1
      linarith
    exact ⟨A, by rw [hA_card], hA2, finish A hA2 hmin_le hmax_gt⟩
  · push Not at hi₀_ge
    let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ n.1 < N - S)
    obtain ⟨hA_card, hemb⟩ := filter_lt_card_and_emb (N := N) (M := N - S) (by omega)
    have hA2 : 2 ≤ A.card := by rw [hA_card]; omega
    have hmin_le : subBetaDeltaMin β A ≤ betaDeltaMin β := by
      rw [subBetaDeltaMin_def, betaDeltaMin_def]; simp only [hA2, ↓reduceDIte]
      have hidx : i₀.1 < A.card - 1 := by rw [hA_card]; omega
      refine (Finset.inf'_le _ (Finset.mem_univ ⟨i₀.1, hidx⟩)).trans_eq ?_
      rw [subKnots_apply, subKnots_apply, hi₀_eq]
      congr 1 <;> apply congrArg β <;> apply Fin.ext <;>
        [rw [hemb ⟨i₀.1 + 1, by omega⟩]; rw [hemb ⟨i₀.1, by omega⟩]]
    have hmax_gt : (S : ℝ) * betaDeltaMin β < subBetaDeltaMax β A := by
      rw [subBetaDeltaMax_def, betaDeltaMax_def]
      let r_last : Fin (A.card + 1) := ⟨A.card, by omega⟩
      have hle_sup := Finset.le_sup' (fun r : Fin (A.card + 1) ↦
        betaExtKnot (subKnots β A) r.succ - betaExtKnot (subKnots β A) r.castSucc)
        (Finset.mem_univ r_last)
      have hgapL : betaExtKnot (subKnots β A) r_last.succ -
          betaExtKnot (subKnots β A) r_last.castSucc = 1 - β ⟨N - S - 1, by omega⟩ := by
        rw [betaExtKnot_def, betaExtKnot_def]
        simp only [r_last, Fin.val_castSucc, Fin.val_succ, show A.card ≠ 0 by omega, ↓reduceIte,
          show A.card - 1 < A.card by omega, ↓reduceDIte, show A.card + 1 ≠ 0 by omega,
          Nat.add_sub_cancel, lt_irrefl A.card, subKnots_apply]
        congr 2
        have hlast_lt : A.card - 1 < A.card := Nat.sub_lt (by omega) one_pos
        exact Fin.ext (by rw [hemb ⟨A.card - 1, hlast_lt⟩]; dsimp only; rw [hA_card])
      have hsum := hgap_sum (p := N - S - 1) (q := N - 1) (by omega) (by omega)
      rw [show (N - 1) - (N - S - 1) = S by omega] at hsum
      have htop_mem := (hβ_mem ⟨N - 1, by omega⟩).2
      linarith
    exact ⟨A, by rw [hA_card], hA2, finish A hA2 hmin_le hmax_gt⟩

/-- **Erratum 5c counterexample (`\label{th:conv_rate_noisy}`, `\label{sec:proof_noisy}` lines
1678--1686):** with `σ₀ = 1`, uniform grid `N = S + 2` (`B = 1`), `λ = ((N - S : ℝ)^4)⁻¹ = 1/16`,
and surviving boundary workers `A = {S, S + 1}` (`|A| = 2`), `𝔼[‖S_λ(ε_A)‖_{L^2}^2]` grows at least
as `(S + 3)^2 / 3`, refuting any `S`-independent constant `Q₀` in `(Q₀ σ₀^2 / (N - S)) λ^{-1/4}`. -/
theorem erratum_utreras_surviving_Q0_unbounded :
    (∀ S : ℕ,
      let N := S + 2
      let δ : ℝ := 2 / (N + 1 : ℝ)
      let β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
      let A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ S ≤ n.1)
      let ℙ := canonicalProb N S 1
      let ε := canonicalNoise N S 1 1
      let lam : ℝ := ((2 : ℝ) ^ 4)⁻¹
      ∃ (ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1)
        (hd : ∃ idx : Fin 2 ↪ Fin A.card, Function.Injective (subKnots β A ∘ idx)),
        IsWorkerNoise ℙ 1 ε ∧ betaDeltaMax β / betaDeltaMin β = 1 ∧
          A.card = N - S ∧ (A.card : ℝ) * lam ^ (1 / (2 * (2 : ℝ))) = 1 ∧
          (S + 3 : ℝ) ^ 2 / 3 ≤
            ∫ ω, derivL2Sq 0 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1)
              (by norm_num : 1 ≤ 2) (subKnots β A) ht hd (by positivity : 0 < lam)
              (subNoise ε A ω)) ∂ℙ) ∧
    ¬ ∃ Q₀ : ℝ, ∀ S : ℕ, 1 ≤ S →
      (S + 3 : ℝ) ^ 2 / 3 ≤
        (Q₀ * (1 : ℝ) ^ 2 / (((S + 2 - S : ℕ) : ℝ))) * (((2 : ℝ) ^ 4)⁻¹) ^ (-(1 / 4 : ℝ)) := by
  refine ⟨fun S ↦ ?_, fun ⟨Q₀, hQ⟩ ↦ ?_⟩
  · set N := S + 2; set δ : ℝ := 2 / (N + 1 : ℝ)
    set β : Fin N → ℝ := fun n ↦ -1 + (n.1 + 1 : ℝ) * δ
    set A : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ S ≤ n.1)
    set ℙ := canonicalProb N S 1; set ε := canonicalNoise N S 1 1; set lam : ℝ := ((2 : ℝ) ^ 4)⁻¹
    obtain ⟨hδ_pos, hβ, hβ_mem, hdmax, hdmin⟩ := equispaced_grid_props (by omega : 2 ≤ N)
    obtain ⟨hA_card, hemb⟩ := filter_ge_card_and_emb (N := N) (k := S) (by omega)
    have hA2 : 2 ≤ A.card := by rw [hA_card]; omega
    have ht : ∀ r : Fin A.card, subKnots β A r ∈ Icc (-1 : ℝ) 1 :=
      fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
    have hd : ∃ idx : Fin 2 ↪ Fin A.card, Function.Injective (subKnots β A ∘ idx) :=
      distinctKnots_of_strictMono hA2 (strictMono_subKnots hβ A)
    have hdens : (A.card : ℝ) * lam ^ (1 / (2 * (2 : ℝ))) = 1 := by
      rw [hA_card, show S + 2 - S = 2 by omega, Nat.cast_ofNat]
      have hl : lam ^ (1 / (2 * (2 : ℝ))) = 1 / 2 := by
        dsimp [lam]; rw [Real.inv_rpow (by norm_num), ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl]; norm_num
    have hε := isWorkerNoise_canonical N S 1 zero_le_one
    let j0 : Fin A.card := ⟨0, by omega⟩; let j1 : Fin A.card := ⟨1, by omega⟩
    let t0 := subKnots β A j0; let t1 := subKnots β A j1
    have hdt : t1 - t0 = δ := by
      dsimp only [t0, t1]; rw [subKnots_apply, subKnots_apply]
      dsimp only [β]; rw [hemb j1, hemb j0]; dsimp only [j1, j0]; push_cast; ring
    let c₁ : CanonicalSample N S 1 → ℝ := fun ω ↦ (subNoise ε A ω j1 - subNoise ε A ω j0) / δ
    let c₀ : CanonicalSample N S 1 → ℝ := fun ω ↦ subNoise ε A ω j0 - c₁ ω * (t0 + 1)
    let p : CanonicalSample N S 1 → IntervalHm (-1) 1 2 ℝ :=
      fun ω ↦ IntervalHm.ofPoly (-1) 1 ![c₀ ω, c₁ ω]
    have hp_spline : ∀ ω, smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1)
        (by norm_num : 1 ≤ 2) (subKnots β A) ht hd (by positivity : 0 < lam)
        (subNoise ε A ω) = p ω := fun ω ↦ by
      change smoothingSplineHm _ _ _ _ _ _ (subNoise ε A ω) = p ω
      have hy_eq : subNoise ε A ω = fun r : Fin A.card ↦
          ∑ j : Fin 2, ((subKnots β A r - (-1)) ^ j.1 / (j.1.factorial : ℝ)) •
            (![c₀ ω, c₁ ω] : Fin 2 → ℝ) j := funext fun r ↦ by
        rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Fin.val_one,
          pow_one, Nat.factorial_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
          one_mul]
        by_cases hr0 : r.1 = 0
        · have hr_eq : r = j0 := Fin.ext hr0
          subst hr_eq; change subNoise ε A ω j0 = c₀ ω + (t0 - -1) * c₁ ω
          dsimp [c₀]; ring
        · have hr_lt : r.1 < 2 := by
            have hA2_eq : A.card = 2 := by rw [hA_card]; dsimp [N]; omega
            exact hA2_eq ▸ r.2
          have hr_eq : r = j1 := Fin.ext (by dsimp [j1]; omega)
          subst hr_eq; change subNoise ε A ω j1 = c₀ ω + (t1 - -1) * c₁ ω
          dsimp [c₀, c₁]
          rw [show t1 - -1 = t0 + 1 + δ by linarith [hdt]]
          calc subNoise ε A ω j1
              = subNoise ε A ω j0 + (subNoise ε A ω j1 - subNoise ε A ω j0) := by ring
            _ = subNoise ε A ω j0 + δ * ((subNoise ε A ω j1 - subNoise ε A ω j0) / δ) := by
                rw [mul_div_cancel₀ _ hδ_pos.ne']
            _ = subNoise ε A ω j0 - (subNoise ε A ω j1 - subNoise ε A ω j0) / δ * (t0 + 1) +
                  (t0 + 1 + δ) * ((subNoise ε A ω j1 - subNoise ε A ω j0) / δ) := by ring
      rw [hy_eq]
      exact smoothingSplineHm_ofPoly (by norm_num) (by norm_num) (subKnots β A) ht hd
        (by positivity : 0 < lam) ![c₀ ω, c₁ ω]
    have hpoly_int : ∀ ω, (2 / 3 : ℝ) * (c₁ ω) ^ 2 ≤ derivL2Sq 0 (p ω) := fun ω ↦ by
      rw [derivL2Sq_zero_eq (by norm_num : 1 ≤ 2)]
      let u₀ := c₀ ω + c₁ ω; let u₁ := c₁ ω
      have hfn : EqOn (fun s ↦ ((p ω).eval s) ^ 2)
          (fun s ↦ u₀ ^ 2 + (2 * u₀ * u₁) * s + u₁ ^ 2 * s ^ 2) (Ioo (-1 : ℝ) 1) := fun s hs ↦ by
        dsimp only [p]
        rw [IntervalHm.ofPoly_eval (by norm_num : 1 ≤ 2) ![c₀ ω, c₁ ω] (Ioo_subset_Icc_self hs)]
        simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, Fin.val_one, pow_one, Nat.factorial_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, one_mul]
        dsimp only [u₀, u₁]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hfn, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)]
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ u₀ ^ 2) volume (-1) 1 := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ (2 * u₀ * u₁) * s) volume (-1) 1 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun s : ℝ ↦ u₁ ^ 2 * s ^ 2) volume (-1) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow]
      rw [smul_eq_mul]; dsimp only [u₁]; norm_num; nlinarith [sq_nonneg u₀]
    have hne : A.orderEmbOfFin rfl j0 ≠ A.orderEmbOfFin rfl j1 := fun h ↦ by
      have := congrArg Fin.val ((A.orderEmbOfFin rfl).injective h); dsimp [j0, j1] at this; omega
    have hy_sq : ∀ r : Fin A.card, ∫ ω, (subNoise ε A ω r) ^ 2 ∂ℙ = 1 := fun r ↦ by
      dsimp only [ℙ, ε]; simp_rw [subNoise_apply]
      simpa only [one_pow] using hε.2 (A.orderEmbOfFin rfl r) 0
    have hy_uncorr : ∫ ω, subNoise ε A ω j0 * subNoise ε A ω j1 ∂ℙ = 0 := by
      dsimp only [ℙ, ε]; simp_rw [subNoise_apply]
      exact hε.1.uncorrelated _ 0 _ 0 (fun h ↦ hne (Prod.ext_iff.mp h).1)
    have hvar_c1 : ∫ ω, (2 / 3 : ℝ) * (c₁ ω) ^ 2 ∂ℙ = (S + 3 : ℝ) ^ 2 / 3 := by
      have hpt : (fun ω ↦ (2 / 3 : ℝ) * (c₁ ω) ^ 2) = fun ω ↦ (2 / (3 * δ ^ 2)) *
          ((subNoise ε A ω j1) ^ 2 - 2 * (subNoise ε A ω j0 * subNoise ε A ω j1) +
            (subNoise ε A ω j0) ^ 2) := funext fun ω ↦ by dsimp [c₁]; ring
      have hint_a : Integrable (fun ω ↦ (subNoise ε A ω j1) ^ 2 -
          2 * (subNoise ε A ω j0 * subNoise ε A ω j1)) ℙ := Integrable.of_finite
      have hint_b : Integrable (fun ω ↦ (subNoise ε A ω j0) ^ 2) ℙ := Integrable.of_finite
      have hint_c : Integrable (fun ω ↦ (subNoise ε A ω j1) ^ 2) ℙ := Integrable.of_finite
      have hint_d : Integrable (fun ω ↦ 2 * (subNoise ε A ω j0 * subNoise ε A ω j1)) ℙ :=
        Integrable.of_finite
      rw [hpt, MeasureTheory.integral_const_mul, integral_add hint_a hint_b,
        integral_sub hint_c hint_d, MeasureTheory.integral_const_mul, hy_sq j1, hy_sq j0,
        hy_uncorr]
      have hN_eq : (N + 1 : ℝ) = (S + 3 : ℝ) := by dsimp [N]; push_cast; ring
      dsimp [δ]; rw [hN_eq]; field_simp; ring
    have hint_le : ∫ ω, (2 / 3 : ℝ) * (c₁ ω) ^ 2 ∂ℙ ≤ ∫ ω, derivL2Sq 0 (p ω) ∂ℙ :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoly_int
    refine ⟨ht, hd, hε.1, by rw [hdmax, hdmin, div_self hδ_pos.ne'], by rw [hA_card], hdens, ?_⟩
    have h_eq : (∫ ω, derivL2Sq 0 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1)
        (by norm_num : 1 ≤ 2) (subKnots β A) ht hd (by positivity : 0 < lam)
        (subNoise ε A ω)) ∂ℙ) = ∫ ω, derivL2Sq 0 (p ω) ∂ℙ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      exact congrArg (derivL2Sq 0) (hp_spline ω)
    rw [h_eq]; exact hvar_c1.symm.trans_le hint_le
  · set S₀ := max 1 (Nat.ceil |Q₀| + 1)
    have hle := hQ S₀ (le_max_left _ _)
    have hrpow : (((2 : ℝ) ^ 4)⁻¹) ^ (-(1 / 4 : ℝ)) = 2 := by
      rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
        ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [show S₀ + 2 - S₀ = 2 by omega, Nat.cast_ofNat, one_pow, mul_one, hrpow,
      show Q₀ / 2 * 2 = Q₀ by ring] at hle
    have hS_ge : |Q₀| + 1 ≤ (S₀ : ℝ) := by
      have h1 : |Q₀| + 1 ≤ ((Nat.ceil |Q₀| + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil |Q₀|]
      exact h1.trans (by exact_mod_cast le_max_right 1 (Nat.ceil |Q₀| + 1))
    nlinarith [le_abs_self Q₀]

/-- **Erratum 7 counterexample (`\label{app:comp_berrut_conv_rate}`, line 2071):** for every
constant `C : ℝ`, there exist `1 ≤ S < N` (`N = 2 * (S + 1)`) and an error function `err`
satisfying both odd and even uniform Berrut bounds (2063)/(2067) with `M₁ = 0, M₂ = 1`, yet
`C * S^4 / N^2 < ∫_{-1}^1 err(t)^2 dt` (since squaring (2063)/(2067) gives `(S + 1)^6 / N^2`). -/
theorem erratum_berrut_rate_exceeds_S4_inv_N2 (C : ℝ) :
    ∃ (S N : ℕ), 1 ≤ S ∧ S < N ∧ N = 2 * (S + 1) ∧
      ∃ err : ℝ → ℝ, MemLp err 2 (volume.restrict (Ioo (-1 : ℝ) 1)) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1, |err t| ≤ 2 * (1 + berrutR S) *
          |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| * 1) ∧
        C * (S : ℝ) ^ 4 / (N : ℝ) ^ 2 < ∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2 := by
  set S := max 1 (Nat.ceil |C| + 1); set N := 2 * (S + 1)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS_gt : |C| < (S : ℝ) := by
    have h1 : |C| < ((Nat.ceil |C| + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil |C|]
    exact h1.trans_le (by exact_mod_cast le_max_right 1 (Nat.ceil |C| + 1))
  let A₀ : ℝ := 2 * (1 + berrutR S) * |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))|
  let err : ℝ → ℝ := fun _ ↦ A₀
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; rw [berrutR_def]; positivity
  have hsin_eq : |Real.sin (((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))| = Real.sqrt 2 / 2 := by
    have hS1_ne : (S + 1 : ℝ) ≠ 0 := by positivity
    rw [show ((S + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) = Real.pi / 4 by
        dsimp [N]; push_cast; field_simp [hS1_ne]; ring,
      Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
  have hint_eq : (∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2) = 4 * (1 + berrutR S) ^ 2 := by
    dsimp only [err]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
    have hsq : A₀ ^ 2 = 2 * (1 + berrutR S) ^ 2 := by
      dsimp only [A₀]; rw [hsin_eq]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hsq]; ring
  have hR_lb : 2 * (S + 1 : ℝ) ^ 2 ≤ 1 + berrutR S := by
    rw [berrutR_def]
    have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    nlinarith [mul_nonneg (show 0 ≤ (S + 1 : ℝ) * (S + 3 : ℝ) by positivity)
      (by linarith : 0 ≤ Real.pi ^ 2 - 9)]
  have hint_lb : 16 * (S + 1 : ℝ) ^ 4 ≤ ∫ t in Ioo (-1 : ℝ) 1, (err t) ^ 2 := by
    rw [hint_eq]; nlinarith [pow_le_pow_left₀ (by positivity) hR_lb 2]
  have hS_le : (S : ℝ) ≤ (S + 1 : ℝ) := by linarith
  have hbad_ub : C * (S : ℝ) ^ 4 / (N : ℝ) ^ 2 < 16 * (S + 1 : ℝ) ^ 4 := by
    have hN_sq : (N : ℝ) ^ 2 = 4 * (S + 1 : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
    have h1 : C * (S : ℝ) ^ 4 / (N : ℝ) ^ 2 ≤ |C| * (S + 1 : ℝ) ^ 2 / 4 := by
      rw [hN_sq]
      calc C * (S : ℝ) ^ 4 / (4 * (S + 1 : ℝ) ^ 2)
          ≤ |C| * (S + 1 : ℝ) ^ 4 / (4 * (S + 1 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul (le_abs_self C)
              (pow_le_pow_left₀ (Nat.cast_nonneg S) hS_le 4) (by positivity) (abs_nonneg C))
              (by positivity)
        _ = |C| * (S + 1 : ℝ) ^ 2 / 4 := by
            have hS1_ne : (S + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hS1_ne]
    have hS1_pos : (1 : ℝ) ≤ (S + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) S]
    have h2 : |C| * (S + 1 : ℝ) ^ 2 / 4 < (S + 1 : ℝ) ^ 3 := by
      nlinarith [mul_pos (by positivity : (0 : ℝ) < (S + 1 : ℝ) ^ 2)
        (by linarith : 0 < (S + 1 : ℝ) - |C|)]
    nlinarith [pow_le_pow_right₀ hS1_pos (by norm_num : 3 ≤ 4)]
  exact ⟨S, N, hS1, by omega, rfl, err, memLp_const _, fun _ _ ↦ by
    dsimp [err, A₀]; rw [mul_one, abs_of_nonneg hA₀_nn], hbad_ub.trans_le hint_lb⟩

end Papers.arxiv_2406_00300
