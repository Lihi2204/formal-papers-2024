module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.BackwardLpPropagation

/-!
# Forward Operator `L^p` Stability Matrix `c_{j,k}(p)` and `\hat c_n, \bar v_n` Bounds

Formalizes the closed-form stability matrix `c_{j,k}(p)` for the forward transfer operators
`q_{j,k}` (`Lemma \ref{lem:p=2}`, `main.tex:1118`) and the resulting bounds on `\hat c_n` and
`\bar v_n` (`Corollary \ref{cor:cv}`, `main.tex:1165`).

## Main declarations

- `Papers.arxiv_2405_19553.cBound_qOp_le`: `Lemma \ref{lem:p=2}` (`main.tex:1118`).
- `Papers.arxiv_2405_19553.cHat_le_and_vBar_le`: `Corollary \ref{cor:cv}` (`main.tex:1165`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section ForwardOperatorStability

variable {E : Type*} [MeasurableSpace E]

/-- **Forward Operator `L^p` Moment Matrix `c_{j,k}(p)` (`Lemma \ref{lem:p=2}`, `main.tex:1118`)**:
for `p ≥ 2` and `j < k ≤ steps`, bounds `‖q_{j,k}(f)^2‖_{L_p(μ_j)}`, `‖q_{j,k}(f)‖_{L_p(μ_j)}^2`,
and `‖q_{j,k}(f^2)‖_{L_p(μ_j)}` by `γ^{(2p-1)/p} δ(2p)^2 θ(p, p/2) ‖f‖_{L_p(μ_k)}^2`. -/
theorem cBound_qOp_le {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, gBar j x * h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    (hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(μ k) = ∫ x, h x ∂(μ k))
    {γ p δp δ2p θhc : ℝ} (hp : 2 ≤ p) (hγ1 : 1 ≤ γ) (hγ_le : ∀ j x, gBar j x ≤ γ)
    (hδp1 : 1 ≤ δp) (hδp_le : δp ≤ δ2p) (hθhc1 : 1 ≤ θhc)
    (h_lp : ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      lpNorm p (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k h) ≤
        δp * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) h)
    (h_l2p : ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k h) ≤
        δ2p * lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩) h)
    (h_hc : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h → (∀ x, 0 ≤ h x) →
      lpNorm p (μ k) (markovStepOp (P k) h) ≤ θhc * lpNorm (p / 2) (μ k) h)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
          (fun x ↦ qOp gBar P j k f x ^ 2))
      (max (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
          (qOp gBar P j k f) ^ 2)
        (lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
          (qOp gBar P j k (fun x ↦ f x ^ 2)))) ≤
      (γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc) *
        lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p := by positivity
  have hp2_pos : 0 < p / 2 := by positivity
  have hj_lt : j < steps := lt_of_lt_of_le hjk hk
  have hj1_le : j + 1 ≤ k := Nat.succ_le_of_lt hjk
  have hδ2p1 : 1 ≤ δ2p := hδp1.trans hδp_le
  let C : ℝ := γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _))
    (by linarith)
  have hmul_rn : ∀ (r : ℝ) (hr : 1 ≤ r) {h : E → ℝ}, IsBoundedMeasurable h →
      lpNorm r (μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩) (fun x ↦ gBar ⟨j, hj_lt⟩ x * h x) ≤
        γ ^ ((r - 1) / r) * lpNorm r (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) h := by
    intro r hr h hh
    have hr_pos : 0 < r := by linarith
    have hgh_bm : IsBoundedMeasurable (fun x ↦ gBar ⟨j, hj_lt⟩ x * h x) := (hg_bm ⟨j, hj_lt⟩).mul hh
    rw [lpNorm_eq_integral_rpow hr_pos _ hgh_bm, lpNorm_eq_integral_rpow hr_pos _ hh]
    have hpt : ∀ x, |gBar ⟨j, hj_lt⟩ x * h x| ^ r ≤ γ ^ (r - 1) * (gBar ⟨j, hj_lt⟩ x * |h x| ^ r) :=
      fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hg_nn ⟨j, hj_lt⟩ x),
          Real.mul_rpow (hg_nn ⟨j, hj_lt⟩ x) (abs_nonneg _)]
        have hgp_split :
            gBar ⟨j, hj_lt⟩ x ^ r = gBar ⟨j, hj_lt⟩ x ^ (r - 1) * gBar ⟨j, hj_lt⟩ x := by
          conv_lhs => rw [show r = (r - 1) + 1 by ring]
          rw [Real.rpow_add_one' (hg_nn ⟨j, hj_lt⟩ x) (by linarith)]
        have hpow_le : gBar ⟨j, hj_lt⟩ x ^ (r - 1) ≤ γ ^ (r - 1) :=
          Real.rpow_le_rpow (hg_nn ⟨j, hj_lt⟩ x) (hγ_le ⟨j, hj_lt⟩ x) (by linarith)
        rw [hgp_split]
        calc gBar ⟨j, hj_lt⟩ x ^ (r - 1) * gBar ⟨j, hj_lt⟩ x * |h x| ^ r
            = gBar ⟨j, hj_lt⟩ x ^ (r - 1) * (gBar ⟨j, hj_lt⟩ x * |h x| ^ r) := by ring
          _ ≤ γ ^ (r - 1) * (gBar ⟨j, hj_lt⟩ x * |h x| ^ r) :=
              mul_le_mul_of_nonneg_right hpow_le
                (mul_nonneg (hg_nn ⟨j, hj_lt⟩ x) (Real.rpow_nonneg (abs_nonneg _) r))
    have hint : ∫ x, |gBar ⟨j, hj_lt⟩ x * h x| ^ r ∂(μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩) ≤
        γ ^ (r - 1) * ∫ x, |h x| ^ r ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) := by
      have habs_r_bm := isBoundedMeasurable_rpow_abs hh hr_pos.le
      calc ∫ x, |gBar ⟨j, hj_lt⟩ x * h x| ^ r ∂(μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩)
          ≤ ∫ x, γ ^ (r - 1) * (gBar ⟨j, hj_lt⟩ x * |h x| ^ r)
              ∂(μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩) :=
            integral_mono (isBoundedMeasurable_rpow_abs hgh_bm hr_pos.le).integrable_finite
              (((hg_bm ⟨j, hj_lt⟩).mul habs_r_bm).const_mul _).integrable_finite hpt
        _ = γ ^ (r - 1) * ∫ x, gBar ⟨j, hj_lt⟩ x * |h x| ^ r
              ∂(μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩) := integral_const_mul _ _
        _ = γ ^ (r - 1) * ∫ x, |h x| ^ r ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) := by
            have hcast : (⟨j, Nat.lt_succ_of_le hj_lt.le⟩ : Fin (steps + 1)) =
                (⟨j, hj_lt⟩ : Fin steps).castSucc := rfl
            have hsucc : (⟨j + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (steps + 1)) =
                (⟨j, hj_lt⟩ : Fin steps).succ := rfl
            rw [hcast, hsucc, hg_rn ⟨j, hj_lt⟩ _ habs_r_bm]
    have hraise := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
      (one_div_nonneg.mpr hr_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (by linarith)] at hraise
    simpa [div_eq_mul_inv] using hraise
  have hPk_sq : lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩)
        (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) ^ 2 ≤
      θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have hPf_bm := isBoundedMeasurable_markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) hf
    have hfsq_bm : IsBoundedMeasurable (fun x ↦ f x ^ 2) := hf.pow 2
    have hpt : ∀ x, |markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f x ^ 2| ≤
        |markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2) x| := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f x| ≤
          ∫ y, |f y| ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ x) := by
        rw [markovStepOp_apply, ← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm f).trans_eq (by simp [Real.norm_eq_abs])
      have h2 : markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f x ^ 2 ≤
          (∫ y, |f y| ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ x)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (∫ y, |f y| ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ x)) ^ (2 : ℝ) ≤
          ∫ y, |f y| ^ (2 : ℝ) ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ x) :=
        rpow_integral_le_integral_rpow_kernel (P ⟨k, Nat.lt_succ_of_le hk⟩)
          (by norm_num : (1 : ℝ) ≤ 2) (isBoundedMeasurable_abs hf) (fun _ ↦ abs_nonneg _) x
      norm_cast at h3
      have h4 : (∫ y, |f y| ^ 2 ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ x)) =
          markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2) x := by
        simp [markovStepOp_apply, sq_abs]
      exact h2.trans (h3.trans (h4.le.trans (le_abs_self _)))
    calc lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩)
            (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) ^ 2
        = lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩)
            (fun x ↦ markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f x ^ 2) :=
          (lpNorm_sq_eq hp_pos _ hPf_bm).symm
      _ ≤ lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩)
            (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2)) :=
          lpNorm_mono _ (hPf_bm.pow 2) (isBoundedMeasurable_markovStepOp _ hfsq_bm) hpt
      _ ≤ θhc * lpNorm (p / 2) (μ ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2) :=
          h_hc ⟨k, Nat.lt_succ_of_le hk⟩ (fun y ↦ f y ^ 2) hfsq_bm (fun _ ↦ sq_nonneg _)
      _ = θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
          rw [lpNorm_sq_eq hp2_pos _ hf]
          have h2p2 : 2 * (p / 2) = p := by ring
          rw [h2p2]
  have hterm1 : lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
        (fun x ↦ qOp gBar P j k f x ^ 2) ≤
      C * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have hq_bm := isBoundedMeasurable_qOp hg_bm P j k hf
    have hPf_bm := isBoundedMeasurable_markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) hf
    have hq_eq : qOp gBar P j k f =
        fun x ↦ gBar ⟨j, hj_lt⟩ x *
          qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) x := by
      have hP_eq : (fun y ↦ ∫ z, f z ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ y)) =
          markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f := by
        ext y; rw [markovStepOp_apply]
      ext x
      rw [qOp_eq_mul_qHatOp_markovStepOp gBar P hjk hk f x, hP_eq]
    rw [lpNorm_sq_eq hp_pos _ hq_bm, hq_eq]
    have h1 := pow_le_pow_left₀ (lpNorm_nonneg (2 * p) _ _)
      (hmul_rn (2 * p) (by linarith) (isBoundedMeasurable_qHatOp hg_bm P (j + 1) k hPf_bm)) 2
    have h2 := pow_le_pow_left₀ (lpNorm_nonneg (2 * p) _ _)
      (h_l2p (j + 1) k hj1_le hk _ hPf_bm) 2
    have hγ_pow : (γ ^ ((2 * p - 1) / (2 * p))) ^ 2 = γ ^ ((2 * p - 1) / p) := by
      rw [← Real.rpow_natCast (γ ^ ((2 * p - 1) / (2 * p))) 2,
        ← Real.rpow_mul (by linarith), Nat.cast_ofNat]
      congr 1; field_simp [hp_pos.ne']
    calc lpNorm (2 * p) (μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩)
            (fun x ↦ gBar ⟨j, hj_lt⟩ x *
              qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) x) ^ 2
        ≤ (γ ^ ((2 * p - 1) / (2 * p)) *
            lpNorm (2 * p) (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
              (qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f))) ^ 2 := h1
      _ = γ ^ ((2 * p - 1) / p) *
            lpNorm (2 * p) (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
              (qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f)) ^ 2 := by
          rw [mul_pow, hγ_pow]
      _ ≤ γ ^ ((2 * p - 1) / p) *
            (δ2p * lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩)
              (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by linarith) _)
      _ = γ ^ ((2 * p - 1) / p) * δ2p ^ 2 *
            lpNorm (2 * p) (μ ⟨k, Nat.lt_succ_of_le hk⟩)
              (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) ^ 2 := by ring
      _ ≤ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 *
            (θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) :=
          mul_le_mul_of_nonneg_left hPk_sq (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (sq_nonneg _))
      _ = C * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by dsimp only [C]; ring
  have hterm2 : lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
        (qOp gBar P j k f) ^ 2 ≤
      C * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have hPf_bm := isBoundedMeasurable_markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) hf
    have hq_eq : qOp gBar P j k f =
        fun x ↦ gBar ⟨j, hj_lt⟩ x *
          qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) x := by
      have hP_eq : (fun y ↦ ∫ z, f z ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ y)) =
          markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f := by
        ext y; rw [markovStepOp_apply]
      ext x
      rw [qOp_eq_mul_qHatOp_markovStepOp gBar P hjk hk f x, hP_eq]
    rw [hq_eq]
    have h1 := pow_le_pow_left₀ (lpNorm_nonneg p _ _)
      (hmul_rn p (by linarith) (isBoundedMeasurable_qHatOp hg_bm P (j + 1) k hPf_bm)) 2
    have h2 := pow_le_pow_left₀ (lpNorm_nonneg p _ _)
      (h_lp (j + 1) k hj1_le hk _ hPf_bm) 2
    have h3 : lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩)
          (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) ≤
        lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f :=
      lpNorm_markovStepOp_le _ (hP_inv ⟨k, Nat.lt_succ_of_le hk⟩) (by linarith) hf
    have hγ_pow : (γ ^ ((p - 1) / p)) ^ 2 = γ ^ ((2 * p - 2) / p) := by
      rw [← Real.rpow_natCast (γ ^ ((p - 1) / p)) 2, ← Real.rpow_mul (by linarith),
        Nat.cast_ofNat]
      congr 1; ring
    have hγ_mono : γ ^ ((2 * p - 2) / p) ≤ γ ^ ((2 * p - 1) / p) :=
      Real.rpow_le_rpow_of_exponent_le hγ1 (div_le_div_of_nonneg_right (by linarith) hp_pos.le)
    have hδ_mono : δp ^ 2 ≤ δ2p ^ 2 := pow_le_pow_left₀ (by linarith) hδp_le 2
    calc lpNorm p (μ ⟨j, Nat.lt_succ_of_le hj_lt.le⟩)
            (fun x ↦ gBar ⟨j, hj_lt⟩ x *
              qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f) x) ^ 2
        ≤ γ ^ ((2 * p - 2) / p) *
            lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
              (qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f)) ^ 2 := by
          simpa [mul_pow, hγ_pow] using h1
      _ ≤ γ ^ ((2 * p - 2) / p) * δp ^ 2 *
            lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
          have h23 : lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                (qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f)) ^ 2 ≤
              δp ^ 2 * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 :=
            h2.trans (by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (lpNorm_nonneg p _ _) h3 2) (sq_nonneg _))
          calc γ ^ ((2 * p - 2) / p) *
                lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                  (qHatOp gBar P (j + 1) k (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) f)) ^ 2
              ≤ γ ^ ((2 * p - 2) / p) * (δp ^ 2 * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) :=
                mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg (by linarith) _)
            _ = γ ^ ((2 * p - 2) / p) * δp ^ 2 * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
                ring
      _ ≤ C * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
          have hcoef : γ ^ ((2 * p - 2) / p) * δp ^ 2 ≤ C := by
            dsimp only [C]
            calc γ ^ ((2 * p - 2) / p) * δp ^ 2
                ≤ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 :=
                  mul_le_mul hγ_mono hδ_mono (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
              _ ≤ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc :=
                  le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg (by linarith) _)
                    (sq_nonneg _)) hθhc1
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hterm3 : lpNorm p (μ ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjk) hk)⟩)
        (qOp gBar P j k (fun x ↦ f x ^ 2)) ≤
      C * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
    have hfsq_bm : IsBoundedMeasurable (fun x ↦ f x ^ 2) := hf.pow 2
    have hPfsq_bm := isBoundedMeasurable_markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) hfsq_bm
    have hq_eq : qOp gBar P j k (fun x ↦ f x ^ 2) =
        fun x ↦ gBar ⟨j, hj_lt⟩ x *
          qHatOp gBar P (j + 1) k
            (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2)) x := by
      have hP_eq : (fun y ↦ ∫ z, f z ^ 2 ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ y)) =
          markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2) := by
        ext y; rw [markovStepOp_apply]
      ext x
      rw [qOp_eq_mul_qHatOp_markovStepOp gBar P hjk hk (fun y ↦ f y ^ 2) x, hP_eq]
    rw [hq_eq]
    have h1 := hmul_rn p (by linarith) (isBoundedMeasurable_qHatOp hg_bm P (j + 1) k hPfsq_bm)
    have h2 := h_lp (j + 1) k hj1_le hk _ hPfsq_bm
    have h3 : lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩)
          (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2)) ≤
        θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
      have := h_hc ⟨k, Nat.lt_succ_of_le hk⟩ (fun y ↦ f y ^ 2) hfsq_bm (fun _ ↦ sq_nonneg _)
      rwa [lpNorm_sq_eq hp2_pos _ hf, show 2 * (p / 2) = p by ring] at this
    have hγ_mono : γ ^ ((p - 1) / p) ≤ γ ^ ((2 * p - 1) / p) :=
      Real.rpow_le_rpow_of_exponent_le hγ1 (div_le_div_of_nonneg_right (by linarith) hp_pos.le)
    have hδ_mono : δp ≤ δ2p ^ 2 := by nlinarith
    have hcoef : γ ^ ((p - 1) / p) * (δp * θhc) ≤ C := by
      dsimp only [C]
      have h12 : γ ^ ((p - 1) / p) * δp ≤ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 :=
        mul_le_mul hγ_mono hδ_mono (by linarith) (Real.rpow_nonneg (by linarith) _)
      have h123_c := mul_le_mul_of_nonneg_right h12 (by linarith : 0 ≤ θhc)
      linarith
    have h23 : lpNorm p (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
          (qHatOp gBar P (j + 1) k
            (markovStepOp (P ⟨k, Nat.lt_succ_of_le hk⟩) (fun y ↦ f y ^ 2))) ≤
        δp * (θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    have h123 := h1.trans (mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg (by linarith) _))
    have h123_assoc :
        γ ^ ((p - 1) / p) * (δp * (θhc * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2)) =
        (γ ^ ((p - 1) / p) * (δp * θhc)) * lpNorm p (μ ⟨k, Nat.lt_succ_of_le hk⟩) f ^ 2 := by
      ring
    rw [h123_assoc] at h123
    exact h123.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  exact max_le hterm1 (max_le hterm2 hterm3)

/-- **Upper Bounds on `\hat c_k` and `\bar v_k` (`Corollary \ref{cor:cv}`, `main.tex:1165`)**. -/
theorem cHat_le_and_vBar_le {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_rn : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, gBar j x * h x ∂(μ j.castSucc) = ∫ x, h x ∂(μ j.succ))
    (hP_inv : ∀ (k : Fin (steps + 1)) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, markovStepOp (P k) h x ∂(μ k) = ∫ x, h x ∂(μ k))
    {γ p α β δ2p θhc : ℝ} (hp : 2 ≤ p) (hγ1 : 1 ≤ γ) (hγ_le : ∀ j x, gBar j x ≤ γ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 ≤ β) (hθhc1 : 1 ≤ θhc)
    (h_l2 : ∀ (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ), IsBoundedMeasurable h →
      lpNorm 2 (μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) (qHatOp gBar P j k h) ≤
        Real.sqrt (β / (1 - α)) * lpNorm 2 (μ ⟨k, Nat.lt_succ_of_le hk⟩) h)
    {k : ℕ} (hk : k ≤ steps) :
    cHat p gBar P μ (fun _ _ ↦ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc) k ≤
        (k : ℝ) * (3 + γ) * γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc ∧
      vBar p gBar P μ k ≤ ((k : ℝ) + 1) * γ * (β / (1 - α)) := by
  have hp_pos : 0 < p := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hratio1 : 1 ≤ β / (1 - α) := (le_div_iff₀ h1α).mpr (by linarith)
  refine ⟨?_, ?_⟩
  · have hterm : ∀ j ∈ Finset.range k,
        (if hj : j ≤ steps then
          (γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc) *
            (2 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hj⟩) (fun x ↦ qOp gBar P j (j + 1) 1 x - 1))
        else 0) ≤ (3 + γ) * γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjs : j ≤ steps := by omega
      have hj_lt : j < steps := by omega
      simp only [hjs, ↓reduceDIte]
      have hq1 : (fun x ↦ qOp gBar P j (j + 1) 1 x - 1) =
          fun x ↦ gBar ⟨j, hj_lt⟩ x + (-1 : ℝ) := by
        ext x
        rw [qOp_succ_left gBar P (Nat.lt_succ_self j) (by omega) (1 : E → ℝ), qOp_self, qStep_one]
        ring
      have htri := lpNorm_add_le (by linarith : (1 : ℝ) ≤ p)
        (μ ⟨j, Nat.lt_succ_of_le hjs⟩) (hg_bm ⟨j, hj_lt⟩) (isBoundedMeasurable_const (-1 : ℝ))
      have hg_lp : lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩) (gBar ⟨j, hj_lt⟩) ≤ γ :=
        lpNorm_le_of_abs_le hp_pos _ (hg_bm ⟨j, hj_lt⟩) (by linarith) fun x ↦ by
          rw [abs_of_nonneg (hg_nn ⟨j, hj_lt⟩ x)]; exact hγ_le ⟨j, hj_lt⟩ x
      have hm1_lp : lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩) (fun _ : E ↦ (-1 : ℝ)) = 1 := by
        have heq : (fun _ : E ↦ (-1 : ℝ)) = fun x ↦ (-1 : ℝ) * (1 : E → ℝ) x := by ext; simp
        rw [heq, lpNorm_const_mul, lpNorm_one hp_pos, abs_neg, abs_one, one_mul]
      rw [hq1]
      have hc_nn : 0 ≤ γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) (by linarith)
      calc (γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc) *
              (2 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hjs⟩) (fun x ↦ gBar ⟨j, hj_lt⟩ x + -1))
          ≤ (γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc) * (2 + (γ + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_nn
        _ = (3 + γ) * γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc := by ring
    rw [cHat_def]
    calc (∑ j ∈ Finset.range k,
          if hj : j ≤ steps then
            γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc *
              (2 + lpNorm p (μ ⟨j, Nat.lt_succ_of_le hj⟩) (fun x ↦ qOp gBar P j (j + 1) 1 x - 1))
          else 0)
        ≤ ∑ _j ∈ Finset.range k, (3 + γ) * γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc :=
          Finset.sum_le_sum hterm
      _ = (k : ℝ) * (3 + γ) * γ ^ ((2 * p - 1) / p) * δ2p ^ 2 * θhc := by
          simp [mul_assoc]
  · rw [vBar_def]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hms : m ≤ steps := hmk.trans hk
    rw [vHat_def]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    rintro r ⟨f, hf, hf1, rfl⟩
    have hf_le1 : lpNorm p (μ ⟨m, Nat.lt_succ_of_le hms⟩) f ≤ 1 := hf1 hms
    have hf_l2_le1 : lpNorm 2 (μ ⟨m, Nat.lt_succ_of_le hms⟩) f ≤ 1 :=
      (lpNorm_mono_exponent hp _ hf).trans hf_le1
    have hterm_j : ∀ j ∈ Finset.range (m + 1),
        (if hj : j ≤ steps then
          variance (qOp gBar P j m f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0) ≤
        γ * (β / (1 - α)) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjs : j ≤ steps := hjm.trans hms
      simp only [hjs, ↓reduceDIte]
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · have hj_lt : j < steps := by omega
        have hj1_le : j + 1 ≤ m := Nat.succ_le_of_lt hlt
        have hPf_bm := isBoundedMeasurable_markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) hf
        have hq_bm := isBoundedMeasurable_qOp hg_bm P j m hf
        have hqhat_bm := isBoundedMeasurable_qHatOp hg_bm P (j + 1) m hPf_bm
        have hq_eq : qOp gBar P j m f =
            fun x ↦ gBar ⟨j, hj_lt⟩ x *
              qHatOp gBar P (j + 1) m (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x := by
          have hP_eq : (fun y ↦ ∫ z, f z ∂(P ⟨m, Nat.lt_succ_of_le hms⟩ y)) =
              markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f := by
            ext y; rw [markovStepOp_apply]
          ext x
          rw [qOp_eq_mul_qHatOp_markovStepOp gBar P hlt hms f x, hP_eq]
        have hv_sq : variance (qOp gBar P j m f) (μ ⟨j, Nat.lt_succ_of_le hjs⟩) ≤
            ∫ x, qOp gBar P j m f x ^ 2 ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩) := by
          rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable hq_bm)]
          simp only [Pi.pow_apply]
          linarith [sq_nonneg (∫ x, qOp gBar P j m f x ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩))]
        have hpt_sq : ∀ x, qOp gBar P j m f x ^ 2 ≤
            γ * (gBar ⟨j, hj_lt⟩ x *
              qHatOp gBar P (j + 1) m (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2) :=
          fun x ↦ by
            rw [hq_eq]
            dsimp only
            have hg0 := hg_nn ⟨j, hj_lt⟩ x
            have hgγ := hγ_le ⟨j, hj_lt⟩ x
            have hsq0 : 0 ≤ qHatOp gBar P (j + 1) m
                (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2 := sq_nonneg _
            calc (gBar ⟨j, hj_lt⟩ x *
                    qHatOp gBar P (j + 1) m
                      (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x) ^ 2
                = gBar ⟨j, hj_lt⟩ x * (gBar ⟨j, hj_lt⟩ x *
                    qHatOp gBar P (j + 1) m
                      (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2) := by ring
              _ ≤ γ * (gBar ⟨j, hj_lt⟩ x *
                    qHatOp gBar P (j + 1) m
                      (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2) :=
                  mul_le_mul_of_nonneg_right hgγ (mul_nonneg hg0 hsq0)
        have hint_q : ∫ x, qOp gBar P j m f x ^ 2 ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩) ≤
            γ * lpNorm 2 (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
              (qHatOp gBar P (j + 1) m (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f)) ^ 2 := by
          calc ∫ x, qOp gBar P j m f x ^ 2 ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩)
              ≤ ∫ x, γ * (gBar ⟨j, hj_lt⟩ x *
                  qHatOp gBar P (j + 1) m
                    (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2)
                  ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩) :=
                integral_mono (hq_bm.pow 2).integrable_finite
                  (((hg_bm ⟨j, hj_lt⟩).mul (hqhat_bm.pow 2)).const_mul γ).integrable_finite hpt_sq
            _ = γ * ∫ x, gBar ⟨j, hj_lt⟩ x *
                  qHatOp gBar P (j + 1) m
                    (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2
                  ∂(μ ⟨j, Nat.lt_succ_of_le hjs⟩) := integral_const_mul _ _
            _ = γ * ∫ x, qHatOp gBar P (j + 1) m
                  (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2
                  ∂(μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩) := by
                have hcast : (⟨j, Nat.lt_succ_of_le hjs⟩ : Fin (steps + 1)) =
                    (⟨j, hj_lt⟩ : Fin steps).castSucc := rfl
                have hsucc : (⟨j + 1, Nat.lt_succ_of_le (by omega)⟩ : Fin (steps + 1)) =
                    (⟨j, hj_lt⟩ : Fin steps).succ := rfl
                have hq_sq : ∀ x, qHatOp gBar P (j + 1) m
                      (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) x ^ 2 =
                    ((qHatOp gBar P (j + 1) m
                      (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f)) ^ 2) x := fun _ ↦ rfl
                simp_rw [hq_sq]
                rw [hcast, hsucc, hg_rn ⟨j, hj_lt⟩ _ (hqhat_bm.pow 2)]
            _ = γ * lpNorm 2 (μ ⟨j + 1, Nat.lt_succ_of_le (by omega)⟩)
                  (qHatOp gBar P (j + 1) m
                    (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f)) ^ 2 := by
                rw [lpNorm_two_sq_eq_integral_sq _ hqhat_bm]
        have hl2_qhat := pow_le_pow_left₀ (lpNorm_nonneg 2 _ _)
          (h_l2 (j + 1) m hj1_le hms _ hPf_bm) 2
        have hl2_Pm : lpNorm 2 (μ ⟨m, Nat.lt_succ_of_le hms⟩)
              (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) ≤ 1 :=
          (lpNorm_markovStepOp_le _ (hP_inv ⟨m, Nat.lt_succ_of_le hms⟩)
            (by norm_num : (1 : ℝ) ≤ 2) hf).trans hf_l2_le1
        have hsqrt_sq : (Real.sqrt (β / (1 - α)) *
              lpNorm 2 (μ ⟨m, Nat.lt_succ_of_le hms⟩)
                (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f)) ^ 2 ≤
            β / (1 - α) := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          have hsq1 : lpNorm 2 (μ ⟨m, Nat.lt_succ_of_le hms⟩)
              (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) ^ 2 ≤ 1 := by
            simpa using pow_le_pow_left₀ (lpNorm_nonneg 2 _ _) hl2_Pm 2
          calc (β / (1 - α)) * lpNorm 2 (μ ⟨m, Nat.lt_succ_of_le hms⟩)
                (markovStepOp (P ⟨m, Nat.lt_succ_of_le hms⟩) f) ^ 2
              ≤ (β / (1 - α)) * 1 := mul_le_mul_of_nonneg_left hsq1 (by linarith)
            _ = β / (1 - α) := mul_one _
        exact hv_sq.trans (hint_q.trans (mul_le_mul_of_nonneg_left
          (hl2_qhat.trans hsqrt_sq) (by linarith)))
      · rw [qOp_self]
        have hv1 : variance f (μ ⟨j, Nat.lt_succ_of_le hms⟩) ≤ 1 := by
          have := (variance_le_lpNorm_two_sq (μ ⟨j, Nat.lt_succ_of_le hms⟩) hf).trans
            (pow_le_pow_left₀ (lpNorm_nonneg 2 _ f) hf_l2_le1 2)
          simpa using this
        nlinarith
    calc (∑ j ∈ Finset.range (m + 1),
          if hj : j ≤ steps then variance (qOp gBar P j m f) (μ ⟨j, Nat.lt_succ_of_le hj⟩) else 0)
        ≤ ∑ _j ∈ Finset.range (m + 1), γ * (β / (1 - α)) := Finset.sum_le_sum hterm_j
      _ = ((m : ℝ) + 1) * γ * (β / (1 - α)) := by simp; ring
      _ ≤ ((k : ℝ) + 1) * γ * (β / (1 - α)) := by
          have hmk_r : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
            (by linarith)

end ForwardOperatorStability

end Papers.arxiv_2405_19553
