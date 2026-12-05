module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.NonlocalConservation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Depth-Derivative Conformal Operators and Time Differentiation (Appendix A)

This module formalizes the depth-derivative Fourier multipliers $\partial_h T_h$ and
$\partial_h T_h^{-1} = -T_h^{-1}(\partial_h T_h)T_h^{-1}$ (`appendix`, eqs. 1215, 1232) and
establishes strong time differentiability in $H^s(\mathbb{T})$ for $t \mapsto T_{h(t)} a(t)$,
$t \mapsto T_{h(t)}^{-1} a(t)$, and $t \mapsto K_{h(t)} a(t)$ for Spencer Locke and Dmitry E.
Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water waves*
(`arXiv:2406.06722`).

## Main declarations

* `Papers.arxiv_2406_06722.opDhTh`, `Papers.arxiv_2406_06722.opDhThInv`,
  `Papers.arxiv_2406_06722.opDhThInv_eq_neg_comp`: depth-derivative Fourier multipliers and the
  operator identity $\partial_h T_h^{-1} = -T_h^{-1} (\partial_h T_h) T_h^{-1}$.
* `Papers.arxiv_2406_06722.hasDerivAt_opTh`, `Papers.arxiv_2406_06722.hasDerivAt_opThInv`,
  `Papers.arxiv_2406_06722.hasDerivAt_opKh`: Sobolev time differentiation of $T_{h(t)}$,
  $T_{h(t)}^{-1}$, and $K_{h(t)}$.

## Source correspondence

* `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`, Appendix A).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real TauCeti Topology

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosConfOp : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Depth-Derivative Fourier Multipliers and Skew-Adjointness -/

private def diagOpConf (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C) {s : ℝ} :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun n ↦ m n * a.coeff n,
        CircleSobolev.memℓp_of_forall_le (a := a) (C := C) fun n ↦ by
          rw [norm_mul, ← mul_assoc, mul_comm (CircleSobolev.weight s n) (‖m n‖), mul_assoc]
          exact mul_le_mul_of_nonneg_right (hm n)
            (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg (a.coeff n)))⟩
      map_add' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp [mul_add])
      map_smul' _ _ := CircleSobolev.ext (funext fun _ ↦ by simp; ring) }
    C fun a ↦ CircleSobolev.norm_le_of_forall_le fun n ↦ by
      change CircleSobolev.weight s n * ‖m n * a.coeff n‖ ≤
        C * (CircleSobolev.weight s n * ‖a.coeff n‖)
      rw [norm_mul, ← mul_assoc, mul_comm (CircleSobolev.weight s n) (‖m n‖), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm n)
        (mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg (a.coeff n)))

private theorem coeff_diagOpConf (m : ℤ → ℂ) (C : ℝ) (hm : ∀ n, ‖m n‖ ≤ C)
    {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) : (diagOpConf m C hm a).coeff n = m n * a.coeff n :=
  rfl

private def dhThBound (h : ℝ) : ℝ := if h = 0 then 0 else 2 * |h|⁻¹

private theorem dhThBound_nonneg (h : ℝ) : 0 ≤ dhThBound h := by
  dsimp [dhThBound]; split_ifs
  · exact le_rfl
  · positivity

private theorem abs_div_cosh_sq_le (h : ℝ) (n : ℤ) :
    |(if h = 0 then (0 : ℝ) else (n : ℝ) / Real.cosh (h * n) ^ 2)| ≤ dhThBound h := by
  by_cases hh : h = 0
  · subst hh; simp [dhThBound]
  simp only [hh, ↓reduceIte, dhThBound]
  have hch_pos : 0 < Real.cosh (h * n) := Real.cosh_pos _
  have h1ch : 1 ≤ Real.cosh (h * n) := Real.one_le_cosh _
  have hch_abs : Real.cosh (h * n) = Real.cosh |h * (n : ℝ)| := by
    rcases le_total 0 (h * (n : ℝ)) with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.cosh_neg]
  have hexp_ge : |h * (n : ℝ)| ≤ Real.exp |h * (n : ℝ)| := by
    linarith [Real.add_one_le_exp |h * (n : ℝ)|]
  have hexp_ch : Real.exp |h * (n : ℝ)| ≤ 2 * Real.cosh (h * n) := by
    rw [hch_abs, Real.cosh_eq]
    have hp : 0 < Real.exp (-|h * (n : ℝ)|) := Real.exp_pos _
    linarith
  have habs_hn : |h * (n : ℝ)| ≤ 2 * Real.cosh (h * n) := hexp_ge.trans hexp_ch
  have hsq_ge : Real.cosh (h * n) ≤ Real.cosh (h * n) ^ 2 := by nlinarith
  have hdiv : |h * (n : ℝ)| / Real.cosh (h * n) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hch_pos)]
    linarith [habs_hn, hsq_ge]
  have habs_pos : 0 < |h| := abs_pos.mpr hh
  rw [abs_div, abs_sq]
  calc |(n : ℝ)| / Real.cosh (h * n) ^ 2
      = |h|⁻¹ * (|h * (n : ℝ)| / Real.cosh (h * n) ^ 2) := by
        rw [abs_mul]; field_simp [habs_pos.ne']
    _ ≤ |h|⁻¹ * 2 := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr habs_pos.le)
    _ = 2 * |h|⁻¹ := by ring

private lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sinh u - u) (Real.cosh t - 1) t :=
    fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hmono : Monotone fun t : ℝ ↦ Real.sinh t - t :=
    monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
      rw [(hd t).deriv]; linarith [Real.one_le_cosh t]
  simpa using hmono hx

private def dhThInvBound (h : ℝ) : ℝ := if h = 0 then 0 else (|h| * Real.sinh |h|)⁻¹

private theorem dhThInvBound_nonneg (h : ℝ) : 0 ≤ dhThInvBound h := by
  dsimp [dhThInvBound]; split_ifs with hh
  · exact le_rfl
  · have hpos : 0 < |h| := abs_pos.mpr hh
    have hsh : 0 < Real.sinh |h| := Real.sinh_pos_iff.mpr hpos
    positivity

private theorem abs_div_sinh_sq_le (h : ℝ) (n : ℤ) :
    |(if h = 0 ∨ n = 0 then (0 : ℝ) else (n : ℝ) / Real.sinh (h * n) ^ 2)| ≤ dhThInvBound h := by
  by_cases hh : h = 0
  · subst hh; simp [dhThInvBound]
  by_cases hn : n = 0
  · subst hn; simp [dhThInvBound_nonneg h]
  simp only [hh, hn, or_self, ↓reduceIte, dhThInvBound]
  have habs_h : 0 < |h| := abs_pos.mpr hh
  have habs_n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hle_hn : |h| ≤ |h * (n : ℝ)| := by
    rw [abs_mul]; exact le_mul_of_one_le_right habs_h.le habs_n
  have hsh_abs : |Real.sinh (h * n)| = Real.sinh |h * (n : ℝ)| := by
    rcases le_total 0 (h * (n : ℝ)) with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
    · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), abs_of_nonpos hx, Real.sinh_neg]
  have hsh_h : Real.sinh |h| ≤ Real.sinh |h * (n : ℝ)| := Real.sinh_strictMono.monotone hle_hn
  have hsh_pos : 0 < Real.sinh |h| := Real.sinh_pos_iff.mpr habs_h
  have hlin : |h * (n : ℝ)| ≤ Real.sinh |h * (n : ℝ)| := le_sinh_of_nonneg (abs_nonneg _)
  have hsh_sq_pos : 0 < Real.sinh (h * n) ^ 2 := by
    rw [← sq_abs, hsh_abs]; positivity
  have hprod : |h * (n : ℝ)| * Real.sinh |h| ≤ Real.sinh (h * n) ^ 2 := by
    rw [← sq_abs, hsh_abs, sq]
    exact mul_le_mul hlin hsh_h hsh_pos.le (Real.sinh_nonneg_iff.mpr (abs_nonneg _))
  rw [abs_div, abs_sq]
  calc |(n : ℝ)| / Real.sinh (h * n) ^ 2
      = |h * (n : ℝ)| / (|h| * Real.sinh (h * n) ^ 2) := by
        rw [abs_mul]; field_simp [habs_h.ne']
    _ ≤ (|h| * Real.sinh |h|)⁻¹ := by
        rw [div_le_iff₀ (mul_pos habs_h hsh_sq_pos)]
        calc |h * (n : ℝ)|
            = (|h| * Real.sinh |h|)⁻¹ * (|h| * (|h * (n : ℝ)| * Real.sinh |h|)) := by
              field_simp [habs_h.ne', hsh_pos.ne']
          _ ≤ (|h| * Real.sinh |h|)⁻¹ * (|h| * Real.sinh (h * n) ^ 2) := by gcongr

/-- Depth-derivative operator $\partial_h T_h : H^s(\mathbb{T}) \to H^s(\mathbb{T})$ with Fourier
symbol $i n \mathrm{sech}^2(h n)$ for $h \ne 0$ (`appendix`, eq. 1215). -/
def opDhTh (h : ℝ) {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOpConf (fun n ↦ if h = 0 then 0 else I * (((n : ℝ) / Real.cosh (h * n) ^ 2 : ℝ) : ℂ))
    (dhThBound h) fun n ↦ by
      by_cases hh : h = 0
      · simp [hh, dhThBound_nonneg 0]
      · simp only [hh, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        simpa only [hh, ↓reduceIte] using abs_div_cosh_sq_le h n

/-- Fourier coefficients of `opDhTh h a`. -/
@[simp]
theorem coeff_opDhTh (h : ℝ) {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (opDhTh h a).coeff n =
      (if h = 0 then 0 else I * (((n : ℝ) / Real.cosh (h * n) ^ 2 : ℝ) : ℂ)) * a.coeff n :=
  coeff_diagOpConf _ _ _ a n

/-- Depth-derivative operator $\partial_h T_h^{-1} : H^s(\mathbb{T}) \to H^s(\mathbb{T})$ with
Fourier symbol $i n \mathrm{csch}^2(h n)$ for $h \ne 0, n \ne 0$ (`appendix`, eq. 1232). -/
def opDhThInv (h : ℝ) {s : ℝ} : CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  diagOpConf
    (fun n ↦ if h = 0 ∨ n = 0 then 0 else I * (((n : ℝ) / Real.sinh (h * n) ^ 2 : ℝ) : ℂ))
    (dhThInvBound h) fun n ↦ by
      by_cases hcond : h = 0 ∨ n = 0
      · simp [hcond, dhThInvBound_nonneg h]
      · simp only [hcond, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        simpa only [hcond, ↓reduceIte] using abs_div_sinh_sq_le h n

/-- Fourier coefficients of `opDhThInv h a`. -/
@[simp]
theorem coeff_opDhThInv (h : ℝ) {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (opDhThInv h a).coeff n =
      (if h = 0 ∨ n = 0 then 0 else I * (((n : ℝ) / Real.sinh (h * n) ^ 2 : ℝ) : ℂ)) *
        a.coeff n :=
  coeff_diagOpConf _ _ _ a n

/-- Operator identity $\partial_h T_h^{-1} = -T_h^{-1} (\partial_h T_h) T_h^{-1}$ (`appendix`,
line 1232) for $h \ne 0$. -/
theorem opDhThInv_eq_neg_comp {h : ℝ} (hh : h ≠ 0) {s : ℝ} (a : CircleSobolev s ℂ) :
    opDhThInv h a = -opThInv h (opDhTh h (opThInv h a)) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [coeff_opDhThInv, CircleSobolev.coeff_neg, Pi.neg_apply, coeff_opThInv, coeff_opDhTh,
    hh, false_or]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hhn : h * (n : ℝ) ≠ 0 := mul_ne_zero hh (Int.cast_ne_zero.mpr hn)
    have hsh : (Real.sinh (h * n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hhn)
    have hch : (Real.cosh (h * n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    simp only [hn, ↓reduceIte, Real.coth_def, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_intCast]
    field_simp [hsh, hch]
    simp only [I_mul_I, sq]; ring

/-- `opDhTh h` preserves real-valuedness. -/
theorem isRealValued_opDhTh (h : ℝ) {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (opDhTh h a) := fun n ↦ by
  simp only [coeff_opDhTh]
  by_cases hh : h = 0
  · simp [hh]
  · simp only [hh, ↓reduceIte, Int.cast_neg, mul_neg, Real.cosh_neg, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_pow, map_mul, Complex.conj_I,
      map_div₀, Complex.conj_ofReal, map_intCast, map_pow, ha n]
    ring

/-- `opDhThInv h` preserves real-valuedness. -/
theorem isRealValued_opDhThInv (h : ℝ) {s : ℝ} {a : CircleSobolev s ℂ} (ha : IsRealValued a) :
    IsRealValued (opDhThInv h a) := fun n ↦ by
  simp only [coeff_opDhThInv, neg_eq_zero]
  by_cases hcond : h = 0 ∨ n = 0
  · simp [hcond]
  · simp only [hcond, ↓reduceIte, Int.cast_neg, mul_neg, Real.sinh_neg, neg_sq, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_intCast, Complex.ofReal_pow, map_mul, Complex.conj_I,
      map_div₀, Complex.conj_ofReal, map_intCast, map_pow, ha n]
    ring

/-- Skew-symmetry of $T_h$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem opTh_fourierPairing_skew (h : ℝ) (a b : CircleSobolev 0 ℂ) :
    fourierPairing (opTh h a) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      -fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (opTh h b)) := by
  simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opTh, ← mul_neg, ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Skew-symmetry of $\partial_h T_h$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem opDhTh_fourierPairing_skew (h : ℝ) (a b : CircleSobolev 0 ℂ) :
    fourierPairing (opDhTh h a) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      -fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (opDhTh h b)) := by
  simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opDhTh, ← mul_neg,
    ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  split_ifs
  · simp
  · simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Skew-symmetry of $\partial_h T_h^{-1}$ under the $L^2(\mathbb{T})$ Fourier pairing. -/
theorem opDhThInv_fourierPairing_skew (h : ℝ) (a b : CircleSobolev 0 ℂ) :
    fourierPairing (opDhThInv h a) (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) b) =
      -fourierPairing a
        (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 0) (opDhThInv h b)) := by
  simp only [fourierPairing_def, CircleSobolev.coeff_inclusion, coeff_opDhThInv, ← mul_neg,
    ← tsum_neg]
  congr 1; refine tsum_congr fun n ↦ ?_
  split_ifs
  · simp
  · simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-! ### Time Differentiation of $T_{h(t)}$, $T_{h(t)}^{-1}$, and $K_{h(t)}$ -/

private lemma hasDerivAt_diagOpConf_of_symbol {s : ℝ}
    (M : ℝ → CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ)
    (D : ℝ → CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ)
    (m m' : ℝ → ℤ → ℂ)
    (hm_coeff : ∀ x a n, (M x a).coeff n = m x n * a.coeff n)
    (hd_coeff : ∀ x a n, (D x a).coeff n = m' x n * a.coeff n)
    {h : ℝ → ℝ} {h' t₀ : ℝ} (hh : HasDerivAt h h' t₀)
    {r : ℝ} (B : ℝ) (hr : 0 < r)
    (ht₀_ball : ∀ ξ ∈ Metric.ball (h t₀) r, ∀ n : ℤ,
      HasDerivAt (fun x : ℝ ↦ m x n) (m' ξ n) ξ ∧ ‖m' ξ n‖ ≤ B)
    {a : ℝ → CircleSobolev s ℂ} {a' : CircleSobolev s ℂ} (ha : HasDerivAt a a' t₀) :
    HasDerivAt (fun t ↦ M (h t) (a t)) (h' • D (h t₀) (a t₀) + M (h t₀) a') t₀ := by
  let h₀ : ℝ := h t₀
  have hM_fixed : HasDerivAt (fun x : ℝ ↦ M x (a t₀)) (D h₀ (a t₀)) h₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun x : ℝ ↦ (x - h₀)⁻¹ • (M x (a t₀) - M h₀ (a t₀)))
        (𝓝[≠] h₀) (𝓝 (D h₀ (a t₀))) := by
      let bound : ℤ → ℝ := fun n ↦ (2 * B * CircleSobolev.weight s n * ‖(a t₀).coeff n‖) ^ 2
      have hbound : Summable bound := by
        have hsq : Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖(a t₀).coeff n‖) ^ 2 :=
          (CircleSobolev.hasSum_sq_weight_mul_norm_coeff (a t₀)).summable
        refine (hsq.mul_left ((2 * B) ^ 2)).congr fun n ↦ ?_
        dsimp [bound]; ring
      refine CircleSobolev.tendsto_of_tendsto_coeff hbound (fun n ↦ ?_) ?_
      · have hd0 : HasDerivAt (fun x : ℝ ↦ m x n) (m' h₀ n) h₀ :=
          (ht₀_ball h₀ (Metric.mem_ball_self hr) n).1
        have hslope : Tendsto (fun x : ℝ ↦ (x - h₀)⁻¹ • (m x n - m h₀ n))
            (𝓝[≠] h₀) (𝓝 (m' h₀ n)) :=
          hd0.tendsto_slope.congr fun x ↦ slope_def_module _ _ _
        have hmul := hslope.mul_const ((a t₀).coeff n)
        refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) |>.trans ?_
        · simp only [CircleSobolev.coeff_real_smul, CircleSobolev.coeff_sub, Pi.smul_apply,
            Pi.sub_apply, hm_coeff, ← sub_mul, smul_mul_assoc]
        · rw [← hd_coeff]
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds h₀ hr),
          self_mem_nhdsWithin] with x hx_ball hx_ne n
        rw [Set.mem_compl_singleton_iff] at hx_ne
        have hmvt : ‖m x n - m h₀ n‖ ≤ B * |x - h₀| := by
          have hu : ∀ ξ ∈ Set.uIcc h₀ x, ξ ∈ Metric.ball h₀ r := fun ξ hξ ↦ by
            rw [Metric.mem_ball, Real.dist_eq] at hx_ball ⊢
            rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [abs_lt] at hx_ball ⊢ <;> constructor <;> linarith
          have hmv := (convex_uIcc h₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun ξ hξ ↦ ((ht₀_ball ξ (hu ξ hξ) n).1).hasDerivWithinAt)
            (fun ξ hξ ↦ (ht₀_ball ξ (hu ξ hξ) n).2)
            Set.left_mem_uIcc Set.right_mem_uIcc
          simpa only [Real.norm_eq_abs] using hmv
        have hdiff_ne : x - h₀ ≠ 0 := sub_ne_zero.mpr hx_ne
        have hm0_le : ‖m' h₀ n‖ ≤ B := (ht₀_ball h₀ (Metric.mem_ball_self hr) n).2
        have hcoeff_eq : (((x - h₀)⁻¹ • (M x (a t₀) - M h₀ (a t₀)) - D h₀ (a t₀)).coeff n) =
            ((x - h₀)⁻¹ • (m x n - m h₀ n) - m' h₀ n) * (a t₀).coeff n := by
          simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_real_smul, Pi.sub_apply,
            Pi.smul_apply, hm_coeff, hd_coeff]
          rw [← sub_mul, ← smul_mul_assoc, sub_mul]
        have hfac_le : ‖(x - h₀)⁻¹ • (m x n - m h₀ n) - m' h₀ n‖ ≤ 2 * B := by
          calc ‖(x - h₀)⁻¹ • (m x n - m h₀ n) - m' h₀ n‖
              ≤ ‖(x - h₀)⁻¹ • (m x n - m h₀ n)‖ + ‖m' h₀ n‖ := norm_sub_le _ _
            _ = |x - h₀|⁻¹ * ‖m x n - m h₀ n‖ + ‖m' h₀ n‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_inv]
            _ ≤ |x - h₀|⁻¹ * (B * |x - h₀|) + B := by gcongr
            _ = 2 * B := by
                rw [← mul_assoc, mul_comm |x - h₀|⁻¹ B, mul_assoc,
                  inv_mul_cancel₀ (abs_ne_zero.mpr hdiff_ne), mul_one]; ring
        have hw_nn : 0 ≤ CircleSobolev.weight s n := CircleSobolev.weight_nonneg s n
        have hnorm_le : CircleSobolev.weight s n *
            ‖((x - h₀)⁻¹ • (M x (a t₀) - M h₀ (a t₀)) - D h₀ (a t₀)).coeff n‖ ≤
            2 * B * CircleSobolev.weight s n * ‖(a t₀).coeff n‖ := by
          rw [hcoeff_eq, norm_mul]
          calc CircleSobolev.weight s n *
                (‖(x - h₀)⁻¹ • (m x n - m h₀ n) - m' h₀ n‖ * ‖(a t₀).coeff n‖)
              ≤ CircleSobolev.weight s n * (2 * B * ‖(a t₀).coeff n‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)) hw_nn
            _ = 2 * B * CircleSobolev.weight s n * ‖(a t₀).coeff n‖ := by ring
        calc (CircleSobolev.weight s n *
              ‖((x - h₀)⁻¹ • (M x (a t₀) - M h₀ (a t₀)) - D h₀ (a t₀)).coeff n‖) ^ 2
            ≤ (2 * B * CircleSobolev.weight s n * ‖(a t₀).coeff n‖) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hw_nn (norm_nonneg _)) hnorm_le 2
          _ = bound n := rfl
    exact hlim.congr fun x ↦ (slope_def_module _ _ _).symm
  have hcomp : HasDerivAt (fun t ↦ M (h t) (a t₀)) (h' • D h₀ (a t₀)) t₀ :=
    (show HasDerivAt (fun x : ℝ ↦ M x (a t₀)) (D (h t₀) (a t₀)) (h t₀) from hM_fixed).scomp t₀
      hh
  have hM_lip : ∀ x ∈ Metric.ball h₀ r, ∀ w : CircleSobolev s ℂ,
      ‖M x w - M h₀ w‖ ≤ B * |x - h₀| * ‖w‖ := fun x hx w ↦ by
    refine CircleSobolev.norm_le_of_forall_le fun n ↦ ?_
    have hmvt : ‖m x n - m h₀ n‖ ≤ B * |x - h₀| := by
      have hu : ∀ ξ ∈ Set.uIcc h₀ x, ξ ∈ Metric.ball h₀ r := fun ξ hξ ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
        rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_lt] at hx ⊢ <;> constructor <;> linarith
      have hmv := (convex_uIcc h₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ξ hξ ↦ ((ht₀_ball ξ (hu ξ hξ) n).1).hasDerivWithinAt)
        (fun ξ hξ ↦ (ht₀_ball ξ (hu ξ hξ) n).2)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [Real.norm_eq_abs] using hmv
    change CircleSobolev.weight s n * ‖(M x w - M h₀ w).coeff n‖ ≤
      B * |x - h₀| * (CircleSobolev.weight s n * ‖w.coeff n‖)
    rw [CircleSobolev.coeff_sub, Pi.sub_apply, hm_coeff, hm_coeff, ← sub_mul, norm_mul]
    calc CircleSobolev.weight s n * (‖m x n - m h₀ n‖ * ‖w.coeff n‖)
        ≤ CircleSobolev.weight s n * (B * |x - h₀| * ‖w.coeff n‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)) (CircleSobolev.weight_nonneg s n)
      _ = B * |x - h₀| * (CircleSobolev.weight s n * ‖w.coeff n‖) := by ring
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hh_cont_add : ContinuousAt (fun t ↦ h (t₀ + t)) 0 := by
    have hc := hh.continuousAt
    rw [← add_zero t₀] at hc
    exact hc.comp (continuousAt_const.add continuousAt_id)
  have hU : ∀ᶠ t in 𝓝[≠] (0 : ℝ), h (t₀ + t) ∈ Metric.ball h₀ r :=
    nhdsWithin_le_nhds (hh_cont_add.preimage_mem_nhds
      (by simpa [h₀] using Metric.ball_mem_nhds h₀ hr))
  have hp1 : Tendsto (fun t : ℝ ↦
      t⁻¹ • (M (h (t₀ + t)) (a t₀) - M h₀ (a t₀)) - h' • D h₀ (a t₀))
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (by simpa [h₀] using hcomp.tendsto_slope_zero)
  have hp2 : Tendsto (fun t : ℝ ↦ M h₀ (t⁻¹ • (a (t₀ + t) - a t₀) - a')) (𝓝[≠] 0) (𝓝 0) := by
    have ha_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (a (t₀ + t) - a t₀) - a') (𝓝[≠] 0) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr ha.tendsto_slope_zero
    have hcont : ContinuousAt (M h₀) 0 := (M h₀).continuous.continuousAt
    simpa only [Function.comp_def, map_zero] using hcont.tendsto.comp ha_lim
  have hp3 : Tendsto (fun t : ℝ ↦
      M (h (t₀ + t)) (t⁻¹ • (a (t₀ + t) - a t₀)) - M h₀ (t⁻¹ • (a (t₀ + t) - a t₀)))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_lim : Tendsto (fun t : ℝ ↦
        B * |h (t₀ + t) - h₀| * ‖t⁻¹ • (a (t₀ + t) - a t₀)‖) (𝓝[≠] 0) (𝓝 0) := by
      have hh_lim : Tendsto (fun t : ℝ ↦ |h (t₀ + t) - h₀|) (𝓝[≠] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ h (t₀ + t)) (𝓝[≠] 0) (𝓝 h₀) :=
          (by simpa [h₀] using hh_cont_add.tendsto :
            Tendsto (fun t ↦ h (t₀ + t)) (𝓝 0) (𝓝 h₀)).mono_left nhdsWithin_le_nhds
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1)
      have ha_lim : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (a (t₀ + t) - a t₀)‖) (𝓝[≠] 0) (𝓝 ‖a'‖) :=
        ha.tendsto_slope_zero.norm
      simpa using ((tendsto_const_nhds (x := B).mul hh_lim).mul ha_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hU] with t ht
    simpa only [sub_zero] using hM_lip (h (t₀ + t)) ht (t⁻¹ • (a (t₀ + t) - a t₀))
  have hsum := ((hp1.add hp2).add hp3).norm
  simp only [add_zero, norm_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
  congr 1
  simp only [h₀]
  have hsplit : M (h (t₀ + t)) (a (t₀ + t)) - M (h t₀) (a t₀) =
      (M (h (t₀ + t)) (a t₀) - M h₀ (a t₀)) + M (h (t₀ + t)) (a (t₀ + t) - a t₀) := by
    rw [map_sub]; abel
  rw [hsplit, smul_add, map_sub, ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower]
  abel

/-- Time differentiation of $t \mapsto T_{h(t)} a(t)$ in $H^s(\mathbb{T})$ for $h(t_0) \ne 0$. -/
theorem hasDerivAt_opTh {s : ℝ} {h : ℝ → ℝ} {h' t₀ : ℝ} (hh : HasDerivAt h h' t₀)
    (hh₀ : h t₀ ≠ 0) {a : ℝ → CircleSobolev s ℂ} {a' : CircleSobolev s ℂ}
    (ha : HasDerivAt a a' t₀) :
    HasDerivAt (fun t ↦ opTh (h t) (a t)) (h' • opDhTh (h t₀) (a t₀) + opTh (h t₀) a') t₀ := by
  let r := |h t₀| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hh₀)
  refine hasDerivAt_diagOpConf_of_symbol (fun x ↦ opTh x) (fun x ↦ opDhTh x)
    (fun x n ↦ I * (Real.tanh (x * n) : ℂ))
    (fun x n ↦ if x = 0 then 0 else I * (((n : ℝ) / Real.cosh (x * n) ^ 2 : ℝ) : ℂ))
    (fun x a n ↦ coeff_opTh x a n) (fun x a n ↦ coeff_opDhTh x a n) hh (2 * r⁻¹) hr ?_ ha
  intro ξ hξ n
  have hξ_abs : r < |ξ| := by
    rw [Metric.mem_ball, Real.dist_eq] at hξ
    have h1 := abs_sub_abs_le_abs_sub (h t₀) ξ
    rw [abs_sub_comm] at h1
    linarith [show |h t₀| - r = r by dsimp [r]; ring]
  have hξ_ne : ξ ≠ 0 := abs_pos.mp (hr.trans hξ_abs)
  refine ⟨?_, ?_⟩
  · simp only [hξ_ne, ↓reduceIte]
    have hd_real : HasDerivAt (fun x : ℝ ↦ Real.tanh (x * n))
        ((n : ℝ) / Real.cosh (ξ * n) ^ 2) ξ := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x * (n : ℝ)) (1 * (n : ℝ)) ξ :=
        (hasDerivAt_id ξ).mul_const (n : ℝ)
      have hth : HasDerivAt Real.tanh (1 / Real.cosh (ξ * n) ^ 2) (ξ * n) := by
        have hfun : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
        rw [hfun]
        exact ((Real.hasDerivAt_sinh (ξ * n)).div (Real.hasDerivAt_cosh (ξ * n))
          (Real.cosh_pos _).ne').congr_deriv (by
            have hid : Real.cosh (ξ * n) * Real.cosh (ξ * n) -
                Real.sinh (ξ * n) * Real.sinh (ξ * n) = 1 := by
              linear_combination Real.cosh_sq_sub_sinh_sq (ξ * n)
            rw [hid])
      exact (hth.comp ξ hd1).congr_deriv
        (show 1 / Real.cosh (ξ * n) ^ 2 * (1 * (n : ℝ)) = (n : ℝ) / Real.cosh (ξ * n) ^ 2 by
          ring)
    convert hd_real.ofReal_comp.const_mul I using 1
  · simp only [hξ_ne, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hle := abs_div_cosh_sq_le ξ n
    simp only [hξ_ne, ↓reduceIte, dhThBound] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hr hξ_abs.le) (by norm_num))

/-- Time differentiation of $t \mapsto T_{h(t)}^{-1} a(t)$ in $H^s(\mathbb{T})$ for
$h(t_0) \ne 0$. -/
theorem hasDerivAt_opThInv {s : ℝ} {h : ℝ → ℝ} {h' t₀ : ℝ} (hh : HasDerivAt h h' t₀)
    (hh₀ : h t₀ ≠ 0) {a : ℝ → CircleSobolev s ℂ} {a' : CircleSobolev s ℂ}
    (ha : HasDerivAt a a' t₀) :
    HasDerivAt (fun t ↦ opThInv (h t) (a t))
      (h' • opDhThInv (h t₀) (a t₀) + opThInv (h t₀) a') t₀ := by
  let r := |h t₀| / 2
  have hr : 0 < r := half_pos (abs_pos.mpr hh₀)
  have hsh_r : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  refine hasDerivAt_diagOpConf_of_symbol (fun x ↦ opThInv x) (fun x ↦ opDhThInv x)
    (fun x n ↦ if n = 0 then 0 else -I * (Real.coth (x * n) : ℂ))
    (fun x n ↦ if x = 0 ∨ n = 0 then 0 else I * (((n : ℝ) / Real.sinh (x * n) ^ 2 : ℝ) : ℂ))
    (fun x a n ↦ coeff_opThInv x a n) (fun x a n ↦ coeff_opDhThInv x a n) hh
    ((r * Real.sinh r)⁻¹) hr ?_ ha
  intro ξ hξ n
  have hξ_abs : r < |ξ| := by
    rw [Metric.mem_ball, Real.dist_eq] at hξ
    have h1 := abs_sub_abs_le_abs_sub (h t₀) ξ
    rw [abs_sub_comm] at h1
    linarith [show |h t₀| - r = r by dsimp [r]; ring]
  have hξ_ne : ξ ≠ 0 := abs_pos.mp (hr.trans hξ_abs)
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨by simpa using hasDerivAt_const ξ (0 : ℂ), ?_⟩
    simp only [or_true, ↓reduceIte, norm_zero]
    positivity
  · refine ⟨?_, ?_⟩
    · simp only [hn, hξ_ne, or_self, ↓reduceIte]
      have hd := hasDerivAt_opThInv_symbol hξ_ne hn
      have hsh : (Real.sinh (ξ * n) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero hξ_ne
          (Int.cast_ne_zero.mpr hn)))
      have hch : (Real.cosh (ξ * n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      convert hd using 1
      simp only [Real.coth_def, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast]
      field_simp [hsh, hch]
      simp [I_sq]
    · simp only [hξ_ne, hn, or_self, ↓reduceIte, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hle := abs_div_sinh_sq_le ξ n
      simp only [hξ_ne, hn, or_self, ↓reduceIte, dhThInvBound] at hle
      have hsh_mono : Real.sinh r ≤ Real.sinh |ξ| := Real.sinh_strictMono.monotone hξ_abs.le
      have hprod_le : r * Real.sinh r ≤ |ξ| * Real.sinh |ξ| :=
        mul_le_mul hξ_abs.le hsh_mono hsh_r.le (abs_nonneg ξ)
      exact hle.trans (inv_anti₀ (mul_pos hr hsh_r) hprod_le)

/-- Time differentiation of $t \mapsto K_{h(t)} a(t) = T_{h(t)}^{-1} \partial_u a(t)$ in
$H^s(\mathbb{T})$ ($s + 1 \le t_{\mathrm{reg}}$) for $h(t_0) \ne 0$. -/
theorem hasDerivAt_opKh {s t_reg : ℝ} (hst : s + 1 ≤ t_reg)
    {h : ℝ → ℝ} {h' t₀ : ℝ} (hh : HasDerivAt h h' t₀) (hh₀ : h t₀ ≠ 0)
    {a : ℝ → CircleSobolev t_reg ℂ} {a' : CircleSobolev t_reg ℂ} (ha : HasDerivAt a a' t₀) :
    HasDerivAt (fun t ↦ opKh (h t) hst (a t))
      (h' • opDhThInv (h t₀) (CircleSobolev.derivative (2 * π) hst (a t₀)) +
        opKh (h t₀) hst a') t₀ := by
  have heq : (fun t ↦ opKh (h t) hst (a t)) =
      fun t ↦ opThInv (h t) (CircleSobolev.derivative (2 * π) hst (a t)) :=
    funext fun t ↦ opKh_eq_opThInv_comp_derivative (h t) hst (a t)
  have hda : HasDerivAt (fun t ↦ CircleSobolev.derivative (2 * π) hst (a t))
      (CircleSobolev.derivative (2 * π) hst a') t₀ :=
    ((CircleSobolev.derivative (2 * π) hst).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ ha
  rw [heq, opKh_eq_opThInv_comp_derivative (h t₀) hst a']
  exact hasDerivAt_opThInv hh hh₀ hda

end Papers.arxiv_2406_06722
