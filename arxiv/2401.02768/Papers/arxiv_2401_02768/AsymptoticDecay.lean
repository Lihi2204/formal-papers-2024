module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.HolderFramework

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Asymptotic Decay and Gradient Maximum Principle for Problem Two

Formalizes Section 6 of Jeffres & Solanilla (`arXiv:2401.02768`):
1. The Gaussian prototype `protoGaussian` (`P(x) = e^{-x²}`) and scaled barrier
   `scaledGaussian` (`E(x) = h e^{-w x²}`), together with the global second-derivative upper
   bound `4 h w e^{-3/2}` and domination of compactly constant initial data.
2. `wholeSpace_asymptotic_decay_of_compact_perturbation`: uniform asymptotic convergence
   `u(x, t) → c` as `|x| → ∞` on `[0, T]` for solutions of `modifiedParabolicOp m u = 0`
   whose initial profile equals `c` outside a compact set, using both the upper barrier `v_R`
   and symmetric lower barrier `v_R_low` together with the finite-interval parabolic comparison
   principle.
3. `tendsto_deriv_x_zero_of_tendsto_const` and
   `uniform_tendsto_deriv_x_zero_of_uniform_tendsto_const`: spatial gradient decay `u_x → 0`
   from `u → c` and bounded `u_xx`.
4. `finiteInterval_bdry_grad_bounds_of_compactData`,
   `finiteInterval_bdry_grad_le_of_compactData`, `finiteInterval_grad_bounds_of_smooth_sol`, and
   `wholeSpace_grad_bounds_of_decay`: boundary linear barriers and the homogeneous parabolic
   maximum principle for `u_x` yielding `min f' ≤ u_x ≤ max f'`.

## Source correspondence

* Section 6 (`main.tex` L338–475): Gaussian prototypes (`L348–363`), Sec. 6 Asymptotic Decay
  Lemma (`L366–461`), gradient decay (`L467–468`), and global gradient maximum principle for
  Problem Two (`L468–470`).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

/-! ### Private Calculus and Continuity Helpers -/

private lemma deriv_fun_neg (g : ℝ → ℝ) (x : ℝ) : deriv (fun y ↦ -g y) x = -deriv g x :=
  deriv.neg

private lemma deriv2_fun_neg (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y ↦ -g y)) x = -deriv (deriv g) x := by
  have hfun : deriv (fun y ↦ -g y) = fun y ↦ -deriv g y := funext (deriv_fun_neg g)
  rw [hfun, deriv_fun_neg]

private lemma deriv_fun_smul (s : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ s * g y) x = s * deriv g x :=
  deriv_const_mul_field s

private lemma deriv2_fun_smul (s : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y ↦ s * g y)) x = s * deriv (deriv g) x := by
  have hfun : deriv (fun y ↦ s * g y) = fun y ↦ s * deriv g y := funext (deriv_fun_smul s g)
  rw [hfun, deriv_fun_smul]

private lemma continuousOn_Icc_le_of_Ico {a b T : ℝ} (hT : 0 < T) {w : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hco : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Ico 0 T, w x t ≤ 0) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, w x t ≤ 0 := by
  intro x hx t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · rw [ht_eq]
    have hcont_t : ContinuousWithinAt (w x) (Set.Ico 0 T) T := by
      have hpair : ContinuousWithinAt (fun s : ℝ ↦ (x, s)) (Set.Icc 0 T) T :=
        (continuous_const.prodMk continuous_id).continuousWithinAt
      exact ((hw_cont (x, T) ⟨hx, right_mem_Icc.mpr hT.le⟩).comp hpair
        fun s hs ↦ ⟨hx, hs⟩).mono Set.Ico_subset_Icc_self
    have hnhds : 𝓝[Set.Ico 0 T] T = 𝓝[<] T := nhdsWithin_Ico_eq_nhdsLT hT
    have htend : Tendsto (w x) (𝓝[<] T) (𝓝 (w x T)) := by
      simpa [hnhds] using hcont_t.tendsto
    have hnonpos : ∀ᶠ s in 𝓝[<] T, w x s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact hco x hx s ⟨hs.1.le, hs.2⟩
    exact le_of_tendsto htend hnonpos
  · exact hco x hx t ⟨ht.1, ht_lt⟩

/-! ### 1. Gaussian Prototype and Scaled Exponential Barrier (Section 6, L348–363) -/

/-- Prototype Gaussian `P(x) = exp (-x ^ 2)` (`L348`). -/
def protoGaussian (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2)

theorem protoGaussian_def : protoGaussian = fun x ↦ Real.exp (-x ^ 2) := by rfl

@[simp]
theorem protoGaussian_apply (x : ℝ) : protoGaussian x = Real.exp (-x ^ 2) := by rfl

theorem protoGaussian_pos (x : ℝ) : 0 < protoGaussian x :=
  Real.exp_pos _

theorem contDiff_protoGaussian : ContDiff ℝ ∞ protoGaussian := by
  rw [protoGaussian_def]
  exact (contDiff_id.pow 2).neg.exp

theorem protoGaussian_deriv_eq (x : ℝ) :
    deriv protoGaussian x = -2 * x * Real.exp (-x ^ 2) := by
  rw [protoGaussian_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).neg using 1
    ring
  rw [h1.exp.deriv]
  ring

theorem protoGaussian_secondDeriv_eq (x : ℝ) :
    deriv (deriv protoGaussian) x = (4 * x ^ 2 - 2) * Real.exp (-x ^ 2) := by
  have hfun : deriv protoGaussian = fun y ↦ -2 * y * Real.exp (-y ^ 2) :=
    funext protoGaussian_deriv_eq
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_pow 2 x).neg using 1
      ring
    convert hpow.exp using 1
    ring
  exact (h1.mul h2).deriv.trans (by ring)

/-- Global upper bound `P''(x) ≤ 4 e^{-3/2}` (`L350`), proved via `Real.add_one_le_exp`. -/
theorem protoGaussian_secondDeriv_le (x : ℝ) :
    deriv (deriv protoGaussian) x ≤ 4 * Real.exp (-3 / 2 : ℝ) := by
  rw [protoGaussian_secondDeriv_eq]
  have hexp : x ^ 2 - 1 / 2 ≤ Real.exp (x ^ 2 - 3 / 2) := by
    linarith [Real.add_one_le_exp (x ^ 2 - 3 / 2 : ℝ)]
  have hmul := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ 4 * Real.exp (-x ^ 2))
  have hadd : Real.exp (x ^ 2 - 3 / 2) * (4 * Real.exp (-x ^ 2)) = 4 * Real.exp (-3 / 2 : ℝ) := by
    calc Real.exp (x ^ 2 - 3 / 2) * (4 * Real.exp (-x ^ 2))
        = 4 * (Real.exp (x ^ 2 - 3 / 2) * Real.exp (-x ^ 2)) := by ring
      _ = 4 * Real.exp ((x ^ 2 - 3 / 2) + (-x ^ 2)) := by rw [← Real.exp_add]
      _ = 4 * Real.exp (-3 / 2 : ℝ) := by ring_nf
  linarith [hmul, hadd]

theorem protoGaussian_secondDeriv_at_sqrt :
    deriv (deriv protoGaussian) (Real.sqrt (3 / 2)) = 4 * Real.exp (-3 / 2 : ℝ) ∧
      deriv (deriv protoGaussian) (-Real.sqrt (3 / 2)) = 4 * Real.exp (-3 / 2 : ℝ) := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  rw [protoGaussian_secondDeriv_eq, protoGaussian_secondDeriv_eq, neg_sq, hsq]
  norm_num

/-- Scaled Gaussian barrier `E(x) = h * exp (-w * x ^ 2)` (`L354`). -/
def scaledGaussian (h w x : ℝ) : ℝ :=
  h * Real.exp (-w * x ^ 2)

theorem scaledGaussian_def (h w : ℝ) :
    scaledGaussian h w = fun x ↦ h * Real.exp (-w * x ^ 2) := by rfl

@[simp]
theorem scaledGaussian_apply (h w x : ℝ) :
    scaledGaussian h w x = h * Real.exp (-w * x ^ 2) := by rfl

theorem scaledGaussian_nonneg {h : ℝ} (hh : 0 ≤ h) (w x : ℝ) :
    0 ≤ scaledGaussian h w x := by
  rw [scaledGaussian_apply]
  exact mul_nonneg hh (Real.exp_pos _).le

theorem contDiff_scaledGaussian (h w : ℝ) : ContDiff ℝ ∞ (scaledGaussian h w) := by
  rw [scaledGaussian_def]
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)

theorem scaledGaussian_deriv_eq (h w x : ℝ) :
    deriv (scaledGaussian h w) x = -2 * h * w * x * Real.exp (-w * x ^ 2) := by
  rw [scaledGaussian_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ -w * y ^ 2) (-2 * w * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (-w) using 1
    ring
  rw [(h1.exp.const_mul h).deriv]
  ring

theorem scaledGaussian_secondDeriv_eq (h w x : ℝ) :
    deriv (deriv (scaledGaussian h w)) x =
      h * w * (4 * w * x ^ 2 - 2) * Real.exp (-w * x ^ 2) := by
  have hfun : deriv (scaledGaussian h w) = fun y ↦ -2 * h * w * y * Real.exp (-w * y ^ 2) :=
    funext (scaledGaussian_deriv_eq h w)
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ -2 * h * w * y) (-2 * h * w) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * h * w)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-w * y ^ 2))
      (-2 * w * x * Real.exp (-w * x ^ 2)) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ -w * y ^ 2) (-2 * w * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-w) using 1
      ring
    convert hpow.exp using 1
    ring
  exact (h1.mul h2).deriv.trans (by ring)

/-- Global second-derivative upper bound `E''(x) ≤ 4 h w e^{-3/2}` (`L357`). -/
theorem scaledGaussian_secondDeriv_le {h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w) (x : ℝ) :
    deriv (deriv (scaledGaussian h w)) x ≤ 4 * h * w * Real.exp (-3 / 2 : ℝ) := by
  rw [scaledGaussian_secondDeriv_eq]
  have hexp : w * x ^ 2 - 1 / 2 ≤ Real.exp (w * x ^ 2 - 3 / 2) := by
    linarith [Real.add_one_le_exp (w * x ^ 2 - 3 / 2 : ℝ)]
  have hc : 0 ≤ 4 * h * w * Real.exp (-w * x ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hexp hc
  have hadd : Real.exp (w * x ^ 2 - 3 / 2) * (4 * h * w * Real.exp (-w * x ^ 2)) =
      4 * h * w * Real.exp (-3 / 2 : ℝ) := by
    calc Real.exp (w * x ^ 2 - 3 / 2) * (4 * h * w * Real.exp (-w * x ^ 2))
        = 4 * h * w * (Real.exp (w * x ^ 2 - 3 / 2) * Real.exp (-w * x ^ 2)) := by ring
      _ = 4 * h * w * Real.exp ((w * x ^ 2 - 3 / 2) + (-w * x ^ 2)) := by rw [← Real.exp_add]
      _ = 4 * h * w * Real.exp (-3 / 2 : ℝ) := by ring_nf
  linarith [hmul, hadd]

/-- Width monotonicity `h e^{-x²} ≤ h e^{-w x²}` for `w ≤ 1` and `0 ≤ h` (`L359`). -/
theorem scaledGaussian_ge_of_w_lt_one {h w : ℝ} (hh : 0 ≤ h) (hw : w ≤ 1) (x : ℝ) :
    h * Real.exp (-x ^ 2) ≤ scaledGaussian h w x := by
  rw [scaledGaussian_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh
  nlinarith [sq_nonneg x]

/-- Initial data `f` equal to `c` for `|x| > R₀` with `0 ≤ m ≤ f ≤ M` is enclosed between
`c - scaledGaussian h w` and `c + scaledGaussian h w` when `M e^{R₀²} ≤ h` and `w ≤ 1`
(`L362–363`). -/
theorem compactData_le_const_add_scaledGaussian {m M c R₀ h w : ℝ} {f : ℝ → ℝ}
    (hm : 0 ≤ m) (hf_lo : ∀ x, m ≤ f x) (hf_hi : ∀ x, f x ≤ M)
    (hf_const : ∀ x, R₀ < |x| → f x = c)
    (hh : M * Real.exp (R₀ ^ 2) ≤ h) (hw : w ≤ 1) (x : ℝ) :
    c - scaledGaussian h w x ≤ f x ∧ f x ≤ c + scaledGaussian h w x := by
  have hx_far : R₀ < |max 0 R₀ + 1| := by
    rw [abs_of_nonneg (by positivity)]
    linarith [le_max_right 0 R₀]
  have hc_eq : f (max 0 R₀ + 1) = c := hf_const _ hx_far
  have hc_nn : 0 ≤ c := hm.trans (hc_eq ▸ hf_lo (max 0 R₀ + 1))
  have hc_le_M : c ≤ M := hc_eq ▸ hf_hi (max 0 R₀ + 1)
  have hM_nn : 0 ≤ M := hc_nn.trans hc_le_M
  have hh_nn : 0 ≤ h := (mul_nonneg hM_nn (Real.exp_pos _).le).trans hh
  have hE_nn : 0 ≤ scaledGaussian h w x := scaledGaussian_nonneg hh_nn w x
  by_cases hgt : R₀ < |x|
  · rw [hf_const x hgt]
    exact ⟨by linarith, by linarith⟩
  · have hle : |x| ≤ R₀ := not_lt.mp hgt
    have hx2 : x ^ 2 ≤ R₀ ^ 2 := by
      rw [← sq_abs x]
      exact sq_le_sq' (by linarith [abs_nonneg x]) hle
    have hM_le_E : M ≤ scaledGaussian h w x := by
      have h1 : M ≤ h * Real.exp (-R₀ ^ 2) := by
        calc M = (M * Real.exp (R₀ ^ 2)) * Real.exp (-R₀ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ h * Real.exp (-R₀ ^ 2) := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
      have h2 : h * Real.exp (-R₀ ^ 2) ≤ h * Real.exp (-x ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hh_nn
      exact h1.trans (h2.trans (scaledGaussian_ge_of_w_lt_one hh_nn hw x))
    exact ⟨by linarith [hf_lo x], by linarith [hf_hi x]⟩

/-! ### 2. Parabolic Comparison Helper and Asymptotic Decay Lemma (Section 6, L366–461) -/

private theorem finiteInterval_le_of_modified_sub_linearized_super {a b T m : ℝ}
    (hab : a < b) (hT : 0 < T) (hm : 0 < m) {u v : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hv_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hv_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (v x) t)
    (hu_pde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, 0 ≤ modifiedParabolicOp m u x t)
    (hv_pde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, linearizedParabolicOp m u v x t ≤ 0)
    (hinit : ∀ x ∈ Set.Icc a b, u x 0 ≤ v x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, u a t ≤ v a t)
    (hright : ∀ t ∈ Set.Icc 0 T, u b t ≤ v b t) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, u x t ≤ v x t := by
  suffices hsub : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, u x t - v x t ≤ 0 from
    fun x hx t ht ↦ sub_nonpos.mp (hsub x hx t ht)
  refine continuousOn_Icc_le_of_Ico hT (hu_cont.sub hv_cont) fun x hx t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0]
    exact sub_nonpos.mpr (hinit x hx)
  · let T' : ℝ := (t + T) / 2
    have hT'_pos : 0 < T' := by dsimp only [T']; linarith
    have hT'_lt : T' < T := by dsimp only [T']; linarith [ht.2]
    have ht_mem' : t ∈ Set.Icc 0 T' := ⟨ht_pos.le, by dsimp only [T']; linarith [ht.2]⟩
    have hsub_t : ∀ s ∈ Set.Ioc 0 T', s ∈ Set.Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT'_lt⟩
    let w : ℝ → ℝ → ℝ := fun y s ↦ u y s - v y s
    let wt : ℝ → ℝ → ℝ := fun y s ↦ deriv (u y) s - deriv (v y) s
    let A : ℝ → ℝ → ℝ :=
      fun y s ↦ modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y)
    let B : ℝ → ℝ → ℝ := fun y s ↦
      if deriv (fun z ↦ w z s) y = 0 then 0 else
        ((modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y) -
            modifiedDiffusivity m (u y s) (deriv (fun z ↦ v z s) y)) *
          deriv (deriv (fun z ↦ v z s)) y) / deriv (fun z ↦ w z s) y
    refine finiteInterval_parabolic_le_of_subsolution hab hT'_pos (w := w) (A := A) (B := B)
      (wt := wt) ((hu_cont.sub hv_cont).mono (Set.prod_mono_right (Set.Icc_subset_Icc_right
        hT'_lt.le)))
      (fun y _ s _ ↦ (modifiedDiffusivity_pos hm _ _).le)
      (fun y hy s hs ↦ (hu_x1 y hy s (hsub_t s hs)).sub (hv_x1 y hy s (hsub_t s hs)))
      (fun y hy s hs ↦ by
        have hnhd : deriv (fun z ↦ w z s) =ᶠ[𝓝 y]
            fun z ↦ deriv (fun r ↦ u r s) z - deriv (fun r ↦ v r s) z := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          exact deriv_sub (hu_x1 z hz s (hsub_t s hs)) (hv_x1 z hz s (hsub_t s hs))
        exact ((hu_x2 y hy s (hsub_t s hs)).sub
          (hv_x2 y hy s (hsub_t s hs))).congr_of_eventuallyEq hnhd)
      (fun y hy s hs ↦
        (((hu_t y hy s (hsub_t s hs)).hasDerivAt.sub
          (hv_t y hy s (hsub_t s hs)).hasDerivAt).hasDerivWithinAt))
      (fun y hy s hs ↦ ?_)
      (fun y hy ↦ sub_nonpos.mpr (hinit y hy))
      (fun s hs ↦ sub_nonpos.mpr (hleft s ⟨hs.1, hs.2.trans hT'_lt.le⟩))
      (fun s hs ↦ sub_nonpos.mpr (hright s ⟨hs.1, hs.2.trans hT'_lt.le⟩))
      x hx t ht_mem'
    have hs_oo := hsub_t s hs
    have hwx : deriv (fun z ↦ w z s) y =
        deriv (fun z ↦ u z s) y - deriv (fun z ↦ v z s) y :=
      deriv_sub (hu_x1 y hy s hs_oo) (hv_x1 y hy s hs_oo)
    have hwxx : deriv (deriv (fun z ↦ w z s)) y =
        deriv (deriv (fun z ↦ u z s)) y - deriv (deriv (fun z ↦ v z s)) y := by
      have hnhd : deriv (fun z ↦ w z s) =ᶠ[𝓝 y]
          fun z ↦ deriv (fun r ↦ u r s) z - deriv (fun r ↦ v r s) z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact deriv_sub (hu_x1 z hz s hs_oo) (hv_x1 z hz s hs_oo)
      rw [hnhd.deriv_eq]
      exact deriv_sub (hu_x2 y hy s hs_oo) (hv_x2 y hy s hs_oo)
    have hB_term : B y s * deriv (fun z ↦ w z s) y =
        (modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y) -
          modifiedDiffusivity m (u y s) (deriv (fun z ↦ v z s) y)) *
          deriv (deriv (fun z ↦ v z s)) y := by
      dsimp only [B]
      split_ifs with h0
      · rw [h0] at hwx
        have heq : deriv (fun z ↦ u z s) y = deriv (fun z ↦ v z s) y := sub_eq_zero.mp hwx.symm
        simp [heq]
      · rw [div_mul_cancel₀ _ h0]
    have hu_s := hu_pde y hy s hs_oo
    have hv_s := hv_pde y hy s hs_oo
    rw [modifiedParabolicOp_def] at hu_s
    rw [linearizedParabolicOp_def] at hv_s
    have hid : -wt y s + A y s * deriv (deriv (fun z ↦ w z s)) y +
        B y s * deriv (fun z ↦ w z s) y =
        (-deriv (u y) s +
          modifiedDiffusivity m (u y s) (deriv (fun z ↦ u z s) y) *
            deriv (deriv (fun z ↦ u z s)) y) -
        (-deriv (v y) s +
          modifiedDiffusivity m (u y s) (deriv (fun z ↦ v z s) y) *
            deriv (deriv (fun z ↦ v z s)) y) := by
      dsimp only [wt, A]
      rw [hwxx, hB_term]
      ring
    linarith [hid, hu_s, hv_s]

private theorem finiteInterval_ge_of_modified_super_linearized_sub {a b T m : ℝ}
    (hab : a < b) (hT : 0 < T) (hm : 0 < m) {u v : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hv_x1 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_x2 : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hv_t : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (v x) t)
    (hu_pde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t ≤ 0)
    (hv_pde : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, 0 ≤ linearizedParabolicOp m u v x t)
    (hinit : ∀ x ∈ Set.Icc a b, v x 0 ≤ u x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, v a t ≤ u a t)
    (hright : ∀ t ∈ Set.Icc 0 T, v b t ≤ u b t) :
    ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, v x t ≤ u x t := by
  have hneg : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, -u x t ≤ -v x t := by
    refine finiteInterval_le_of_modified_sub_linearized_super hab hT hm
      (u := fun x t ↦ -u x t) (v := fun x t ↦ -v x t) hu_cont.neg hv_cont.neg
      (fun x hx t ht ↦ (hu_x1 x hx t ht).neg)
      (fun x hx t ht ↦ by
        rw [show deriv (fun y ↦ -u y t) = fun y ↦ -deriv (fun z ↦ u z t) y from
          funext (deriv_fun_neg _)]
        exact (hu_x2 x hx t ht).neg)
      (fun x hx t ht ↦ (hu_t x hx t ht).neg)
      (fun x hx t ht ↦ (hv_x1 x hx t ht).neg)
      (fun x hx t ht ↦ by
        rw [show deriv (fun y ↦ -v y t) = fun y ↦ -deriv (fun z ↦ v z t) y from
          funext (deriv_fun_neg _)]
        exact (hv_x2 x hx t ht).neg)
      (fun x hx t ht ↦ (hv_t x hx t ht).neg)
      (fun x hx t ht ↦ by
        rw [modifiedParabolicOp_def, deriv_fun_neg, deriv_fun_neg, deriv2_fun_neg,
          modifiedDiffusivity_def, smoothTruncG_even, neg_sq, ← modifiedDiffusivity_def]
        have := hu_pde x hx t ht
        rw [modifiedParabolicOp_def] at this
        linarith)
      (fun x hx t ht ↦ by
        rw [linearizedParabolicOp_def, deriv_fun_neg, deriv_fun_neg, deriv2_fun_neg,
          modifiedDiffusivity_def, smoothTruncG_even, neg_sq, ← modifiedDiffusivity_def]
        have := hv_pde x hx t ht
        rw [linearizedParabolicOp_def] at this
        linarith)
      (fun x hx ↦ neg_le_neg (hinit x hx))
      (fun t ht ↦ neg_le_neg (hleft t ht))
      (fun t ht ↦ neg_le_neg (hright t ht))
  exact fun x hx t ht ↦ neg_le_neg_iff.mp (hneg x hx t ht)

private def decayBarrierOffset (ε h w a lam R x t : ℝ) : ℝ :=
  ε + ε * (t / (t + 1)) + scaledGaussian h w x +
    2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x

private lemma decayBarrierOffset_continuousOn (ε h w a lam R T : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ decayBarrierOffset ε h w a lam R p.1 p.2)
      (Set.Icc (-R) R ×ˢ Set.Icc 0 T) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ε + ε * (p.2 / (p.2 + 1)))
      (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_snd.div
      (continuousOn_snd.add continuousOn_const) fun p hp ↦ by linarith [hp.2.1]))
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ scaledGaussian h w p.1 +
      2 * (a / Real.cosh R) * Real.exp (lam * p.2) * Real.cosh p.1)
      (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
    (((contDiff_scaledGaussian h w).continuous.comp continuous_fst).add
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd))).mul
        (Real.continuous_cosh.comp continuous_fst))).continuousOn
  exact (h1.add h2).congr fun p _ ↦ by
    simp only [Pi.add_apply, decayBarrierOffset]
    ring

private lemma decayBarrierOffset_x_derivs (ε h w a lam R x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ decayBarrierOffset ε h w a lam R y t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ decayBarrierOffset ε h w a lam R y t)) x ∧
      deriv (deriv (fun y ↦ decayBarrierOffset ε h w a lam R y t)) x =
        deriv (deriv (scaledGaussian h w)) x +
          2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x := by
  let k : ℝ := 2 * (a / Real.cosh R) * Real.exp (lam * t)
  have hcd_cosh : ContDiff ℝ ∞ Real.cosh := by
    rw [show Real.cosh = fun y ↦ (Real.exp y + Real.exp (-y)) / 2 from funext Real.cosh_eq]
    exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2
  have hcd_all : ContDiff ℝ ∞ (fun y ↦ decayBarrierOffset ε h w a lam R y t) := by
    have heq : (fun y ↦ decayBarrierOffset ε h w a lam R y t) =
        fun y ↦ (ε + ε * (t / (t + 1))) + (scaledGaussian h w y + k * Real.cosh y) := by
      ext y; dsimp only [decayBarrierOffset, k]; ring
    rw [heq]
    exact contDiff_const.add ((contDiff_scaledGaussian h w).add (contDiff_const.mul hcd_cosh))
  have hd1 : ∀ y, deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t) y =
      deriv (scaledGaussian h w) y + k * Real.sinh y := fun y ↦ by
    have hE : HasDerivAt (scaledGaussian h w) (deriv (scaledGaussian h w) y) y :=
      ((contDiff_scaledGaussian h w).differentiable (by simp) y).hasDerivAt
    have hC := (Real.hasDerivAt_cosh y).const_mul k
    refine (((hE.fun_add hC).const_add (ε + ε * (t / (t + 1)))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)).deriv
    dsimp only [decayBarrierOffset, k]; ring
  have hd2 : HasDerivAt (deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t))
      (deriv (deriv (scaledGaussian h w)) x + k * Real.cosh x) x := by
    rw [show deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t) =
        fun y ↦ deriv (scaledGaussian h w) y + k * Real.sinh y from funext hd1]
    have hcd3 : ContDiff ℝ (3 : ℕ∞) (scaledGaussian h w) :=
      (contDiff_scaledGaussian h w).of_le (by simp)
    have hE2 := (hcd3.deriv' (n := 2)).differentiable (by decide) x |>.hasDerivAt
    exact hE2.fun_add ((Real.hasDerivAt_sinh x).const_mul k)
  exact ⟨hcd_all.differentiable (by simp) x, hd2.differentiableAt, hd2.deriv⟩

private lemma decayBarrierOffset_hasDerivAt_t {ε h w a lam R x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ decayBarrierOffset ε h w a lam R x s)
      (ε / (t + 1) ^ 2 + 2 * (a / Real.cosh R) * lam * Real.exp (lam * t) * Real.cosh x) t := by
  have ht1_ne : t + 1 ≠ 0 := by linarith
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / (s + 1)) (1 / (t + 1) ^ 2) t := by
    have hraw := (hasDerivAt_id t).fun_div ((hasDerivAt_id t).add_const (1 : ℝ)) ht1_ne
    refine hraw.congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).exp
  have h1 := ((hdiv.const_mul ε).const_add ε).add_const (scaledGaussian h w x)
  have h2 := (hexp.const_mul (2 * (a / Real.cosh R))).mul_const (Real.cosh x)
  exact (h1.fun_add h2).congr_deriv (by ring)

/-- **Section 6 Asymptotic Decay Lemma (`main.tex` L366–461)**:
If `u` solves `modifiedParabolicOp m u = 0` on `ℝ × (0, T)`, is continuous and bounded by `a` on
`ℝ × [0, T]`, and satisfies `u(x, 0) = f(x)` with `0 < m ≤ f(x) ≤ M` and `f(x) = c` outside a
compact set `[-R₀, R₀]`, then `u(x, t) → c` as `|x| → ∞` uniformly on `t ∈ [0, T]`. -/
theorem wholeSpace_asymptotic_decay_of_compact_perturbation {T m M c a : ℝ}
    (hT : 0 < T) (hm : 0 < m) {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hf_lo : ∀ x, m ≤ f x) (hf_hi : ∀ x, f x ≤ M)
    (hf_compact : ∃ R₀ > 0, ∀ x, R₀ < |x| → f x = c)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Set.Icc 0 T))
    (hu_bd : ∀ x, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ a)
    (hu_x1 : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ x, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t = 0)
    (hu_init : ∀ x, u x 0 = f x) :
    ∀ ε > 0, ∃ K > 0, ∀ x t, K < |x| → t ∈ Set.Icc 0 T → |u x t - c| < 3 * ε := by
  obtain ⟨R₀, _, hf_const⟩ := hf_compact
  have hx_far : R₀ < |max 0 R₀ + 1| := by
    rw [abs_of_nonneg (by positivity)]; linarith [le_max_right 0 R₀]
  have hc_pos : 0 < c := hm.trans_le (hf_const _ hx_far ▸ hf_lo (max 0 R₀ + 1))
  have hc_le_M : c ≤ M := hf_const _ hx_far ▸ hf_hi (max 0 R₀ + 1)
  have hM_pos : 0 < M := hc_pos.trans_le hc_le_M
  have hc_le_a : c ≤ a := by
    have h0 := hu_bd (max 0 R₀ + 1) 0 ⟨le_rfl, hT.le⟩
    rw [hu_init, hf_const _ hx_far] at h0
    exact (le_abs_self c).trans h0
  have ha_pos : 0 < a := hc_pos.trans_le hc_le_a
  intro ε hε
  let h : ℝ := 2 * M * Real.exp (R₀ ^ 2)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_ge : M * Real.exp (R₀ ^ 2) ≤ h := by
    dsimp only [h]; nlinarith [Real.exp_pos (R₀ ^ 2)]
  let w₀ : ℝ := ((m / 4) * ε / (T + 1) ^ 2) / (4 * h * Real.exp (-3 / 2 : ℝ))
  have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; positivity
  let w : ℝ := min (1 / 2) w₀
  have hw_pos : 0 < w := lt_min (by norm_num) hw₀_pos
  have hw_le_one : w ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hw_bd : 4 * h * w * Real.exp (-3 / 2 : ℝ) ≤ (m / 4) * ε / (T + 1) ^ 2 := by
    calc 4 * h * w * Real.exp (-3 / 2 : ℝ)
        ≤ 4 * h * w₀ * Real.exp (-3 / 2 : ℝ) := by
          have hc : 0 ≤ 4 * h * Real.exp (-3 / 2 : ℝ) := by positivity
          nlinarith [min_le_right (1 / 2) w₀]
      _ = (m / 4) * ε / (T + 1) ^ 2 := by
          dsimp only [w₀]
          field_simp [hh_pos.ne', (Real.exp_pos (-3 / 2 : ℝ)).ne']
  let lam : ℝ := 4 / m + 1
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hcompact_bd := fun x ↦
    compactData_le_const_add_scaledGaussian hm.le hf_lo hf_hi hf_const hh_ge hw_le_one x
  have hbounds_R : ∀ (R : ℝ), 0 < R →
      ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
        c - decayBarrierOffset ε h w a lam R x t ≤ u x t ∧
          u x t ≤ c + decayBarrierOffset ε h w a lam R x t := by
    intro R hR
    have hab : -R < R := by linarith
    have hcoshR : 0 < Real.cosh R := Real.cosh_pos R
    let v_up : ℝ → ℝ → ℝ := fun x t ↦ c + decayBarrierOffset ε h w a lam R x t
    let v_lo : ℝ → ℝ → ℝ := fun x t ↦ c - decayBarrierOffset ε h w a lam R x t
    have hcont_off := decayBarrierOffset_continuousOn ε h w a lam R T
    have hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
      hu_cont.mono fun p hp ↦ ⟨Set.mem_univ _, hp.2⟩
    have hoff_diff_t : ∀ x, ∀ t ∈ Set.Ioo 0 T,
        DifferentiableAt ℝ (fun s ↦ decayBarrierOffset ε h w a lam R x s) t :=
      fun x t ht ↦ (decayBarrierOffset_hasDerivAt_t ht.1.le).differentiableAt
    have hoff_pde : ∀ x, ∀ t ∈ Set.Ioo 0 T, ∀ p : ℝ,
        -deriv (fun s ↦ decayBarrierOffset ε h w a lam R x s) t +
          modifiedDiffusivity m (u x t) p *
            deriv (deriv (fun y ↦ decayBarrierOffset ε h w a lam R y t)) x ≤ 0 := by
      intro x t ht p
      rw [(decayBarrierOffset_hasDerivAt_t ht.1.le (ε := ε) (h := h) (w := w)
        (a := a) (lam := lam) (R := R) (x := x)).deriv,
        (decayBarrierOffset_x_derivs ε h w a lam R x t).2.2]
      have hD_nn : 0 ≤ modifiedDiffusivity m (u x t) p := (modifiedDiffusivity_pos hm _ _).le
      have hD_le := modifiedDiffusivity_le_four_div hm (u x t) p
      have hE_le : modifiedDiffusivity m (u x t) p * deriv (deriv (scaledGaussian h w)) x ≤
          ε / (t + 1) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left
          (scaledGaussian_secondDeriv_le hh_pos.le hw_pos.le x) hD_nn
        have h2 : modifiedDiffusivity m (u x t) p * (4 * h * w * Real.exp (-3 / 2 : ℝ)) ≤
            (4 / m) * ((m / 4) * ε / (T + 1) ^ 2) :=
          (mul_le_mul_of_nonneg_right hD_le (by positivity)).trans
            (mul_le_mul_of_nonneg_left hw_bd (by positivity))
        have h3 : (4 / m) * ((m / 4) * ε / (T + 1) ^ 2) = ε / (T + 1) ^ 2 := by
          field_simp [hm.ne']
        have h4 : ε / (T + 1) ^ 2 ≤ ε / (t + 1) ^ 2 :=
          div_le_div_of_nonneg_left hε.le (sq_pos_of_pos (by linarith [ht.1]))
            (sq_le_sq' (by linarith [ht.1, hT]) (by linarith [ht.2]))
        exact h1.trans (h2.trans (h3.trans_le h4))
      have hcosh_x : 0 ≤ 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x := by
        have := Real.cosh_pos x; positivity
      have hlam_term :
          (modifiedDiffusivity m (u x t) p - lam) *
            (2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by dsimp only [lam]; linarith) hcosh_x
      linarith [hE_le, hlam_term]
    have hbdry_off : ∀ (s : ℝ), |s| = R → ∀ t ∈ Set.Icc 0 T,
        2 * a ≤ decayBarrierOffset ε h w a lam R s t := by
      intro s hs t ht
      have hcos_s : Real.cosh s = Real.cosh R := by
        rcases abs_eq hR.le |>.mp hs with rfl | rfl <;> simp [Real.cosh_neg]
      have hcos : 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh s =
          2 * a * Real.exp (lam * t) := by
        rw [hcos_s]; field_simp [hcoshR.ne']
      have hexp_a : a ≤ a * Real.exp (lam * t) :=
        le_mul_of_one_le_right ha_pos.le (Real.one_le_exp (mul_nonneg hlam_pos.le ht.1))
      have hE := scaledGaussian_nonneg hh_pos.le w s
      have htdiv : 0 ≤ t / (t + 1) := div_nonneg ht.1 (by linarith [ht.1])
      have heps_mul : 0 ≤ ε * (t / (t + 1)) := mul_nonneg hε.le htdiv
      dsimp only [decayBarrierOffset]
      linarith
    have hup : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, u x t ≤ v_up x t := by
      refine finiteInterval_le_of_modified_sub_linearized_super hab hT hm hcont_u
        (continuousOn_const.add hcont_off) (fun x _ t ht ↦ hu_x1 x t ht)
        (fun x _ t ht ↦ hu_x2 x t ht) (fun x _ t ht ↦ hu_t x t ht)
        (fun x _ t _ ↦ (decayBarrierOffset_x_derivs ε h w a lam R x t).1.const_add c)
        (fun x _ t _ ↦ by
          rw [show deriv (fun y ↦ v_up y t) =
              deriv (fun y ↦ decayBarrierOffset ε h w a lam R y t) from
            funext fun _ ↦ deriv_const_add c]
          exact (decayBarrierOffset_x_derivs ε h w a lam R x t).2.1)
        (fun x _ t ht ↦ (hoff_diff_t x t ht).const_add c)
        (fun x _ t ht ↦ (hu_pde x t ht).ge)
        (fun x _ t ht ↦ by
          rw [linearizedParabolicOp_def, deriv_const_add,
            show deriv (fun y ↦ v_up y t) =
              deriv (fun y ↦ decayBarrierOffset ε h w a lam R y t) from
            funext fun _ ↦ deriv_const_add c]
          exact hoff_pde x t ht _)
        (fun x _ ↦ by
          rw [hu_init x]
          dsimp only [v_up, decayBarrierOffset]
          have hcos : 0 ≤ 2 * (a / Real.cosh R) * Real.exp (lam * 0) * Real.cosh x := by
            have := Real.cosh_pos x; positivity
          linarith [(hcompact_bd x).2])
        (fun t ht ↦ by
          have hub := (abs_le.mp (hu_bd (-R) t ht)).2
          have hoff := hbdry_off (-R) (by rw [abs_neg, abs_of_pos hR]) t ht
          dsimp only [v_up]; linarith)
        (fun t ht ↦ by
          have hub := (abs_le.mp (hu_bd R t ht)).2
          have hoff := hbdry_off R (abs_of_pos hR) t ht
          dsimp only [v_up]; linarith)
    have hlo : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, v_lo x t ≤ u x t := by
      refine finiteInterval_ge_of_modified_super_linearized_sub hab hT hm hcont_u
        (continuousOn_const.sub hcont_off) (fun x _ t ht ↦ hu_x1 x t ht)
        (fun x _ t ht ↦ hu_x2 x t ht) (fun x _ t ht ↦ hu_t x t ht)
        (fun x _ t _ ↦ (decayBarrierOffset_x_derivs ε h w a lam R x t).1.const_sub c)
        (fun x _ t _ ↦ by
          rw [show deriv (fun y ↦ v_lo y t) =
              fun y ↦ -deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t) y from
            funext fun _ ↦ deriv_const_sub c]
          exact (decayBarrierOffset_x_derivs ε h w a lam R x t).2.1.neg)
        (fun x _ t ht ↦ (hoff_diff_t x t ht).const_sub c)
        (fun x _ t ht ↦ (hu_pde x t ht).le)
        (fun x _ t ht ↦ by
          rw [linearizedParabolicOp_def, deriv_const_sub,
            show deriv (fun y ↦ v_lo y t) =
              fun y ↦ -deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t) y from
            funext fun _ ↦ deriv_const_sub c, deriv_fun_neg]
          have hp := hoff_pde x t ht (-deriv (fun z ↦ decayBarrierOffset ε h w a lam R z t) x)
          rw [neg_neg, mul_neg]
          linarith [hp])
        (fun x _ ↦ by
          rw [hu_init x]
          dsimp only [v_lo, decayBarrierOffset]
          have hcos : 0 ≤ 2 * (a / Real.cosh R) * Real.exp (lam * 0) * Real.cosh x := by
            have := Real.cosh_pos x; positivity
          linarith [(hcompact_bd x).1])
        (fun t ht ↦ by
          have hub := (abs_le.mp (hu_bd (-R) t ht)).1
          have hoff := hbdry_off (-R) (by rw [abs_neg, abs_of_pos hR]) t ht
          dsimp only [v_lo]; linarith)
        (fun t ht ↦ by
          have hub := (abs_le.mp (hu_bd R t ht)).1
          have hoff := hbdry_off R (abs_of_pos hR) t ht
          dsimp only [v_lo]; linarith)
    exact fun x hx t ht ↦ ⟨hlo x hx t ht, hup x hx t ht⟩
  have hlimit_R : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      c - (ε + ε * (t / (t + 1)) + scaledGaussian h w x) ≤ u x t ∧
        u x t ≤ c + (ε + ε * (t / (t + 1)) + scaledGaussian h w x) := by
    intro x t ht
    let B := 2 * a * Real.exp (lam * t) * Real.cosh x
    have hB_nn : 0 ≤ B := by dsimp only [B]; have := Real.cosh_pos x; positivity
    have htail_tend : Tendsto (fun R : ℝ ↦ B / Real.cosh R) atTop (𝓝 0) := by
      have hdom : ∀ R : ℝ, 0 ≤ B / Real.cosh R ∧ B / Real.cosh R ≤ (2 * B) * Real.exp (-R) :=
        fun R ↦ ⟨div_nonneg hB_nn (Real.cosh_pos R).le, by
          calc B / Real.cosh R ≤ B / (Real.exp R / 2) :=
                div_le_div_of_nonneg_left hB_nn (by positivity)
                  (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)])
            _ = (2 * B) * Real.exp (-R) := by rw [Real.exp_neg]; ring⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * B))
        (fun R ↦ (hdom R).1) (fun R ↦ (hdom R).2)
    have hR_ev : ∀ᶠ R in atTop,
        c - (ε + ε * (t / (t + 1)) + scaledGaussian h w x) - B / Real.cosh R ≤ u x t ∧
          u x t ≤ c + (ε + ε * (t / (t + 1)) + scaledGaussian h w x) + B / Real.cosh R := by
      filter_upwards [eventually_gt_atTop (max 0 |x|)] with R hR
      have hbd := hbounds_R R (lt_of_le_of_lt (le_max_left _ _) hR) x
        (abs_le.mp (lt_of_le_of_lt (le_max_right _ _) hR).le) t ht
      have hrew : 2 * (a / Real.cosh R) * Real.exp (lam * t) * Real.cosh x = B / Real.cosh R := by
        dsimp only [B]; ring
      dsimp only [decayBarrierOffset] at hbd
      rw [hrew] at hbd
      exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
    exact ⟨le_of_tendsto (by simpa using tendsto_const_nhds.sub htail_tend)
        (hR_ev.mono fun _ h ↦ h.1),
      ge_of_tendsto (by simpa using tendsto_const_nhds.add htail_tend)
        (hR_ev.mono fun _ h ↦ h.2)⟩
  let K : ℝ := Real.sqrt (max 1 (Real.log (h / ε) + 1) / w)
  have hmax_pos : 0 < max 1 (Real.log (h / ε) + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (div_pos hmax_pos hw_pos)
  refine ⟨K, hK_pos, fun x t hKx ht ↦ ?_⟩
  have hE_lt : scaledGaussian h w x < ε := by
    have hK2 : K ^ 2 < x ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [hK_pos]) hKx
    have hK2_eq : K ^ 2 = max 1 (Real.log (h / ε) + 1) / w :=
      Real.sq_sqrt (div_nonneg hmax_pos.le hw_pos.le)
    have hwx : Real.log (h / ε) < w * x ^ 2 := by
      have h1 : max 1 (Real.log (h / ε) + 1) < w * x ^ 2 := by
        rw [← div_lt_iff₀' hw_pos, ← hK2_eq]; exact hK2
      linarith [le_max_right (1 : ℝ) (Real.log (h / ε) + 1)]
    have hexp_lt : Real.exp (-w * x ^ 2) < ε / h := by
      have hexp := Real.exp_lt_exp.mpr (by linarith : -w * x ^ 2 < -Real.log (h / ε))
      rwa [Real.exp_neg, Real.exp_log (div_pos hh_pos hε), inv_div] at hexp
    rw [scaledGaussian_apply]
    calc h * Real.exp (-w * x ^ 2) < h * (ε / h) := mul_lt_mul_of_pos_left hexp_lt hh_pos
      _ = ε := mul_div_cancel₀ ε hh_pos.ne'
  have ht_lt : t / (t + 1) < 1 := (div_lt_one (by linarith [ht.1])).mpr (by linarith)
  have hlim := hlimit_R x t ht
  rw [abs_lt]
  constructor <;> nlinarith [hlim.1, hlim.2, hE_lt, ht_lt, hε]

/-! ### 3. Spatial Gradient Decay (`L467–468`) -/

/-- Second-order Taylor MVT remainder bound:
`|(g (x + h) - g x) / h - deriv g x| ≤ (h / 2) * M₂` for `h > 0` when `|g''| ≤ M₂`. -/
private lemma abs_deriv_sub_slope_le_of_secondDeriv_le {g : ℝ → ℝ} {x h M₂ : ℝ}
    (hh : 0 < h)
    (hg1 : ∀ y ∈ Set.Icc x (x + h), DifferentiableAt ℝ g y)
    (hg2 : ∀ y ∈ Set.Icc x (x + h), DifferentiableAt ℝ (deriv g) y)
    (hg_bd : ∀ y ∈ Set.Icc x (x + h), |deriv (deriv g) y| ≤ M₂) :
    |(g (x + h) - g x) / h - deriv g x| ≤ (h / 2) * M₂ := by
  let φ : ℝ → ℝ := fun s ↦ g (x + s) - g x - s * deriv g x
  let φ' : ℝ → ℝ := fun s ↦ deriv g (x + s) - deriv g x
  let ψ : ℝ → ℝ := fun s ↦ s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ 2 * s
  have hφ_cont : ContinuousOn φ (Set.Icc 0 h) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.mul continuousOn_const)
    refine ContinuousOn.sub (fun s hs ↦ ((hg1 (x + s) ⟨by linarith [hs.1],
      by linarith [hs.2]⟩).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt) continuousOn_const
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 h, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hmem : x + s ∈ Set.Icc x (x + h) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hg_at : HasDerivAt (fun r ↦ g (x + r)) (deriv g (x + s)) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ x + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add x
      simpa [Function.comp_def] using (hg1 (x + s) hmem).hasDerivAt.comp s harg
    simpa [φ, φ'] using (hg_at.sub_const (g x)).fun_sub ((hasDerivAt_id s).mul_const (deriv g x))
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hh hφ_cont hφ_deriv
    ψ ψ' (continuous_pow 2).continuousOn fun s _ ↦ by simpa [ψ'] using hasDerivAt_pow 2 s
  have hs₀_pos : 0 < s₀ := hs₀.1
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (deriv g) (deriv (deriv g))
    (by linarith : x < x + s₀)
    (fun y hy ↦ (hg2 y ⟨hy.1, hy.2.trans (by linarith [hs₀.2])⟩).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hg2 y ⟨hy.1.le, hy.2.le.trans (by linarith [hs₀.2])⟩).hasDerivAt)
  have hdiff_s₀ : |deriv g (x + s₀) - deriv g x| ≤ M₂ * s₀ := by
    have h1 : (deriv g (x + s₀) - deriv g x) / s₀ = deriv (deriv g) ξ := by
      simpa [add_sub_cancel_left] using hξ_eq.symm
    rw [← div_mul_cancel₀ (deriv g (x + s₀) - deriv g x) hs₀_pos.ne', h1, abs_mul,
      abs_of_pos hs₀_pos]
    exact mul_le_mul_of_nonneg_right
      (hg_bd ξ ⟨hξ.1.le, hξ.2.le.trans (by linarith [hs₀.2])⟩) hs₀_pos.le
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; simp
  rw [hφ0, hψ0, sub_zero, sub_zero] at hs₀_eq
  have hrem_mul : |φ h| * (2 * s₀) ≤ (h ^ 2 / 2 * M₂) * (2 * s₀) := by
    calc |φ h| * (2 * s₀) = |φ h * ψ' s₀| := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * s₀)]
      _ = |ψ h * φ' s₀| := by rw [← hs₀_eq]
      _ = h ^ 2 * |deriv g (x + s₀) - deriv g x| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
      _ ≤ h ^ 2 * (M₂ * s₀) := mul_le_mul_of_nonneg_left hdiff_s₀ (sq_nonneg h)
      _ = (h ^ 2 / 2 * M₂) * (2 * s₀) := by ring
  have hrem := le_of_mul_le_mul_right hrem_mul (by linarith)
  have hdiv : (g (x + h) - g x) / h - deriv g x = (g (x + h) - g x - h * deriv g x) / h := by
    field_simp [hh.ne']
  rw [hdiv, abs_div, abs_of_pos hh]
  calc |g (x + h) - g x - h * deriv g x| / h
      ≤ (h ^ 2 / 2 * M₂) / h := div_le_div_of_nonneg_right hrem hh.le
    _ = (h / 2) * M₂ := by field_simp [hh.ne']

/-- Uniform-in-`t` spatial gradient decay: if `u(x, t) → c` uniformly on `t ∈ [0, T]` and
`|u_xx(x, t)| ≤ M₂` on `ℝ × [0, T]`, then `u_x(x, t) → 0` uniformly on `[0, T]`. -/
theorem uniform_tendsto_deriv_x_zero_of_uniform_tendsto_const {T c M₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_x1 : ∀ x, ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x, ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_xx_bd : ∀ x, ∀ t ∈ Set.Icc 0 T, |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂)
    (hu_tend : ∀ ε > 0, ∃ K > 0, ∀ x t, K < |x| → t ∈ Set.Icc 0 T → |u x t - c| < ε) :
    ∀ ε > 0, ∃ K > 0, ∀ x t, K < |x| → t ∈ Set.Icc 0 T →
      |deriv (fun y ↦ u y t) x| < ε := by
  intro ε hε
  let M₂' : ℝ := max M₂ 0
  have hM₂'_nn : 0 ≤ M₂' := le_max_right _ _
  let h : ℝ := min 1 (ε / (2 * (M₂' + 1)))
  have hh_pos : 0 < h := lt_min zero_lt_one (div_pos hε (by positivity))
  have hh_bd : (h / 2) * M₂' < ε / 2 := by
    have h1 : (h / 2) * M₂' ≤ (ε / (2 * (M₂' + 1)) / 2) * M₂' := by
      gcongr; exact min_le_right _ _
    have hne : M₂' + 1 ≠ 0 := by positivity
    have h2 : (ε / (2 * (M₂' + 1)) / 2) * M₂' = (ε / 4) * (M₂' / (M₂' + 1)) := by
      field_simp [hne]
      ring
    have h3 : (ε / 4) * (M₂' / (M₂' + 1)) ≤ (ε / 4) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
    linarith
  obtain ⟨K₀, _, hK₀⟩ := hu_tend (h * ε / 4) (by positivity)
  refine ⟨K₀ + h, by positivity, fun x t hx ht ↦ ?_⟩
  have hxh_far : K₀ < |x + h| := by
    have htri := abs_sub_abs_le_abs_sub x (-h)
    rw [abs_neg, abs_of_pos hh_pos, sub_neg_eq_add] at htri
    linarith
  have hslope_bd : |(u (x + h) t - u x t) / h| < ε / 2 := by
    have htri := abs_add_le (u (x + h) t - c) (c - u x t)
    have heq : (u (x + h) t - c) + (c - u x t) = u (x + h) t - u x t := by ring
    rw [heq, abs_sub_comm c (u x t)] at htri
    have hnum : |u (x + h) t - u x t| < h * (ε / 2) :=
      htri.trans_lt (add_lt_add (hK₀ (x + h) t hxh_far ht) (hK₀ x t (by linarith) ht) |>.trans_eq
        (by ring))
    rwa [abs_div, abs_of_pos hh_pos, div_lt_iff₀ hh_pos, mul_comm (ε / 2) h]
  have htay : |deriv (fun y ↦ u y t) x - (u (x + h) t - u x t) / h| ≤ (h / 2) * M₂' := by
    rw [abs_sub_comm]
    exact abs_deriv_sub_slope_le_of_secondDeriv_le hh_pos
      (fun y _ ↦ hu_x1 y t ht) (fun y _ ↦ hu_x2 y t ht)
      (fun y _ ↦ (hu_xx_bd y t ht).trans (le_max_left _ _))
  have htri := abs_add_le ((u (x + h) t - u x t) / h)
    (deriv (fun y ↦ u y t) x - (u (x + h) t - u x t) / h)
  have heq : (u (x + h) t - u x t) / h +
      (deriv (fun y ↦ u y t) x - (u (x + h) t - u x t) / h) =
      deriv (fun y ↦ u y t) x := by ring
  rw [heq] at htri
  linarith

/-- If `u(·, t)` is spatially `C²` with `|u_xx(·, t)| ≤ M₂` and `u(x, t) → c` along
`cocompact ℝ`, then `u_x(x, t) → 0` along `cocompact ℝ` (`L467–468`). -/
theorem tendsto_deriv_x_zero_of_tendsto_const {c M₂ t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu_x1 : ∀ y, DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hu_x2 : ∀ y, DifferentiableAt ℝ (deriv (fun z ↦ u z t)) y)
    (hu_xx_bd : ∀ y, |deriv (deriv (fun z ↦ u z t)) y| ≤ M₂)
    (hu_tend : Tendsto (fun x ↦ u x t) (cocompact ℝ) (𝓝 c)) :
    Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) (cocompact ℝ) (𝓝 0) := by
  have hunif_u : ∀ ε > 0, ∃ K > 0, ∀ x s, K < |x| → s ∈ Set.Icc (0 : ℝ) 0 →
      |u x t - c| < ε := by
    intro ε hε
    obtain ⟨C, hC_comp, hC_sub⟩ := Filter.mem_cocompact.mp
      (hu_tend.eventually (Metric.ball_mem_nhds c hε))
    obtain ⟨R, hCR⟩ := hC_comp.isBounded.subset_closedBall 0
    refine ⟨max R 0 + 1, by positivity, fun x _ hx _ ↦ ?_⟩
    have hx_not : x ∉ C := fun hmem ↦ by
      have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hCR hmem
      linarith [le_max_left R 0]
    simpa [Real.dist_eq] using hC_sub hx_not
  have hunif_ux := uniform_tendsto_deriv_x_zero_of_uniform_tendsto_const (T := 0) (c := c)
    (M₂ := M₂) (u := fun x _ ↦ u x t) (fun x _ _ ↦ hu_x1 x) (fun x _ _ ↦ hu_x2 x)
    (fun x _ _ ↦ hu_xx_bd x) hunif_u
  rw [_root_.tendsto_nhds]
  intro s hs_open hs_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open 0 hs_mem
  obtain ⟨K, _, hK⟩ := hunif_ux ε hε
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 K, isCompact_closedBall 0 K, fun x hx ↦ ?_⟩
  have hKx : K < |x| := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx
  exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hK x 0 hKx ⟨le_rfl, le_rfl⟩)

/-! ### 4. Boundary Linear Barrier and Gradient Maximum Principle (L468–470) -/

private lemma linearizedParabolicOp_affine (m c₀ s₀ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearizedParabolicOp m u (fun y _ ↦ c₀ + s₀ * y) x t = 0 := by
  rw [linearizedParabolicOp_def]
  have ht0 : deriv (fun _ : ℝ ↦ c₀ + s₀ * x) t = 0 := deriv_const t (c₀ + s₀ * x)
  have hx1 : deriv (fun y ↦ c₀ + s₀ * y) = fun _ ↦ s₀ := funext fun y ↦ by
    have hd : HasDerivAt (fun z : ℝ ↦ c₀ + s₀ * z) s₀ y := by
      simpa using ((hasDerivAt_id y).const_mul s₀).const_add c₀
    exact hd.deriv
  rw [ht0, hx1, deriv_const]
  ring

private lemma finiteInterval_le_affine {R T m c₀ s₀ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t = 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R, u x 0 ≤ c₀ + s₀ * x)
    (hleft : ∀ t ∈ Set.Icc 0 T, u (-R) t ≤ c₀ + s₀ * (-R))
    (hright : ∀ t ∈ Set.Icc 0 T, u R t ≤ c₀ + s₀ * R) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, u x t ≤ c₀ + s₀ * x :=
  finiteInterval_le_of_modified_sub_linearized_super (by linarith : -R < R) hT hm hu_cont
    (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
    hu_x1 hu_x2 hu_t
    (fun x _ _ _ ↦ (differentiableAt_id.const_mul s₀).const_add c₀)
    (fun x _ _ _ ↦ by
      rw [show deriv (fun y ↦ c₀ + s₀ * y) = fun _ ↦ s₀ from funext fun y ↦ by
        simp]
      exact differentiableAt_const s₀)
    (fun x _ t _ ↦ differentiableAt_const _)
    (fun x hx t ht ↦ (hu_pde x hx t ht).ge)
    (fun x _ t _ ↦ (linearizedParabolicOp_affine m c₀ s₀ u x t).le)
    hinit hleft hright

private lemma finiteInterval_affine_le {R T m c₀ s₀ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (hu_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t = 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R, c₀ + s₀ * x ≤ u x 0)
    (hleft : ∀ t ∈ Set.Icc 0 T, c₀ + s₀ * (-R) ≤ u (-R) t)
    (hright : ∀ t ∈ Set.Icc 0 T, c₀ + s₀ * R ≤ u R t) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, c₀ + s₀ * x ≤ u x t :=
  finiteInterval_ge_of_modified_super_linearized_sub (by linarith : -R < R) hT hm hu_cont
    (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
    hu_x1 hu_x2 hu_t
    (fun x _ _ _ ↦ (differentiableAt_id.const_mul s₀).const_add c₀)
    (fun x _ _ _ ↦ by
      rw [show deriv (fun y ↦ c₀ + s₀ * y) = fun _ ↦ s₀ from funext fun y ↦ by
        simp]
      exact differentiableAt_const s₀)
    (fun x _ t _ ↦ differentiableAt_const _)
    (fun x hx t ht ↦ (hu_pde x hx t ht).le)
    (fun x _ t _ ↦ (linearizedParabolicOp_affine m c₀ s₀ u x t).ge)
    hinit hleft hright

private lemma tendsto_slope_left_at {g : ℝ → ℝ} {a : ℝ} (hg : DifferentiableAt ℝ g a) :
    Tendsto (fun y ↦ (g y - g a) / (y - a)) (𝓝[<] a) (𝓝 (deriv g a)) := by
  have hle : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_le_iff.mpr
    (eventually_nhdsWithin_of_forall fun _ hy ↦ ne_of_lt hy)
  have h1 : Tendsto (slope g a) (𝓝[<] a) (𝓝 (deriv g a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).mono_left hle
  refine h1.congr' (Eventually.of_forall fun y ↦ ?_)
  simp [slope_def_field]

private lemma tendsto_slope_right_at {g : ℝ → ℝ} {a : ℝ} (hg : DifferentiableAt ℝ g a) :
    Tendsto (fun y ↦ (g y - g a) / (y - a)) (𝓝[>] a) (𝓝 (deriv g a)) := by
  have hle : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_le_iff.mpr
    (eventually_nhdsWithin_of_forall fun _ hy ↦ ne_of_gt hy)
  have h1 : Tendsto (slope g a) (𝓝[>] a) (𝓝 (deriv g a)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).mono_left hle
  refine h1.congr' (Eventually.of_forall fun y ↦ ?_)
  simp [slope_def_field]

/-- Boundary gradient bounds on `[-R, R] × [0, T]` via linear barriers `c - m_grad * (R - x)`,
`c - M_grad * (R - x)`, `c + m_grad * (R + x)`, and `c + M_grad * (R + x)`. -/
theorem finiteInterval_bdry_grad_bounds_of_compactData {R T m c m_grad M_grad : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m)
    (hm_le : m_grad ≤ 0) (hM_ge : 0 ≤ M_grad) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (hu_init_diff : ∀ x ∈ Set.Ioo (-R) R, DifferentiableAt ℝ (fun y ↦ u y 0) x)
    (hu_init_grad : ∀ x ∈ Set.Ioo (-R) R,
      m_grad ≤ deriv (fun y ↦ u y 0) x ∧ deriv (fun y ↦ u y 0) x ≤ M_grad)
    (hu_bdry : ∀ t ∈ Set.Icc 0 T, u (-R) t = c ∧ u R t = c)
    (hu_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t = 0)
    (hu_bdry_diff : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) R ∧ DifferentiableAt ℝ (fun y ↦ u y t) (-R)) :
    ∀ t ∈ Set.Icc 0 T,
      (m_grad ≤ deriv (fun y ↦ u y t) R ∧ deriv (fun y ↦ u y t) R ≤ M_grad) ∧
      (m_grad ≤ deriv (fun y ↦ u y t) (-R) ∧ deriv (fun y ↦ u y t) (-R) ≤ M_grad) := by
  have hinit_cont : ContinuousOn (fun y ↦ u y 0) (Set.Icc (-R) R) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, left_mem_Icc.mpr hT.le⟩
  have hright_init : ∀ x ∈ Set.Icc (-R) R,
      c - M_grad * (R - x) ≤ u x 0 ∧ u x 0 ≤ c - m_grad * (R - x) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxR
    · rw [(hu_bdry 0 (left_mem_Icc.mpr hT.le)).2]; simp
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun y ↦ u y 0)
        (deriv (fun y ↦ u y 0)) hxR (hinit_cont.mono (Set.Icc_subset_Icc_left hx.1))
        (fun y hy ↦ (hu_init_diff y ⟨hx.1.trans_lt hy.1, hy.2⟩).hasDerivAt)
      have hξ_mem : ξ ∈ Set.Ioo (-R) R := ⟨hx.1.trans_lt hξ.1, hξ.2⟩
      have heq : c - u x 0 = deriv (fun y ↦ u y 0) ξ * (R - x) := by
        rw [← (hu_bdry 0 (left_mem_Icc.mpr hT.le)).2, hξ_eq,
          div_mul_cancel₀ _ (sub_ne_zero.mpr hxR.ne')]
      have h1 := mul_le_mul_of_nonneg_right (hu_init_grad ξ hξ_mem).1 (by linarith : 0 ≤ R - x)
      have h2 := mul_le_mul_of_nonneg_right (hu_init_grad ξ hξ_mem).2 (by linarith : 0 ≤ R - x)
      rw [← heq] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hleft_init : ∀ x ∈ Set.Icc (-R) R,
      c + m_grad * (R + x) ≤ u x 0 ∧ u x 0 ≤ c + M_grad * (R + x) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxR
    · rw [(hu_bdry 0 (left_mem_Icc.mpr hT.le)).1]; simp
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun y ↦ u y 0)
        (deriv (fun y ↦ u y 0)) hxR (hinit_cont.mono (Set.Icc_subset_Icc_right hx.2))
        (fun y hy ↦ (hu_init_diff y ⟨hy.1, hy.2.trans_le hx.2⟩).hasDerivAt)
      have hξ_mem : ξ ∈ Set.Ioo (-R) R := ⟨hξ.1, hξ.2.trans_le hx.2⟩
      have heq : u x 0 - c = deriv (fun y ↦ u y 0) ξ * (R + x) := by
        rw [← (hu_bdry 0 (left_mem_Icc.mpr hT.le)).1, hξ_eq,
          show x - (-R) = R + x by ring, div_mul_cancel₀ _ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_right (hu_init_grad ξ hξ_mem).1 (by linarith : 0 ≤ R + x)
      have h2 := mul_le_mul_of_nonneg_right (hu_init_grad ξ hξ_mem).2 (by linarith : 0 ≤ R + x)
      rw [← heq] at h1 h2
      exact ⟨by linarith, by linarith⟩
  have hright_up := finiteInterval_le_affine (c₀ := c - m_grad * R) (s₀ := m_grad)
    hR hT hm hu_cont hu_x1 hu_x2 hu_t hu_pde
    (fun x hx ↦ by linarith [(hright_init x hx).2])
    (fun t ht ↦ by rw [(hu_bdry t ht).1]; nlinarith [hm_le, hR])
    (fun t ht ↦ by rw [(hu_bdry t ht).2]; linarith)
  have hright_lo := finiteInterval_affine_le (c₀ := c - M_grad * R) (s₀ := M_grad)
    hR hT hm hu_cont hu_x1 hu_x2 hu_t hu_pde
    (fun x hx ↦ by linarith [(hright_init x hx).1])
    (fun t ht ↦ by rw [(hu_bdry t ht).1]; nlinarith [hM_ge, hR])
    (fun t ht ↦ by rw [(hu_bdry t ht).2]; linarith)
  have hleft_up := finiteInterval_le_affine (c₀ := c + M_grad * R) (s₀ := M_grad)
    hR hT hm hu_cont hu_x1 hu_x2 hu_t hu_pde
    (fun x hx ↦ by linarith [(hleft_init x hx).2])
    (fun t ht ↦ by rw [(hu_bdry t ht).1]; linarith)
    (fun t ht ↦ by rw [(hu_bdry t ht).2]; nlinarith [hM_ge, hR])
  have hleft_lo := finiteInterval_affine_le (c₀ := c + m_grad * R) (s₀ := m_grad)
    hR hT hm hu_cont hu_x1 hu_x2 hu_t hu_pde
    (fun x hx ↦ by linarith [(hleft_init x hx).1])
    (fun t ht ↦ by rw [(hu_bdry t ht).1]; linarith)
    (fun t ht ↦ by rw [(hu_bdry t ht).2]; nlinarith [hm_le, hR])
  intro t ht
  have ht_R := tendsto_slope_left_at (hu_bdry_diff t ht).1
  have ht_L := tendsto_slope_right_at (hu_bdry_diff t ht).2
  refine ⟨⟨ge_of_tendsto ht_R ?_, le_of_tendsto ht_R ?_⟩,
      ⟨ge_of_tendsto ht_L ?_, le_of_tendsto ht_L ?_⟩⟩ <;>
    [filter_upwards [Ioo_mem_nhdsLT (by linarith : -R < R)] with y hy;
     filter_upwards [Ioo_mem_nhdsLT (by linarith : -R < R)] with y hy;
     filter_upwards [Ioo_mem_nhdsGT (by linarith : -R < R)] with y hy;
     filter_upwards [Ioo_mem_nhdsGT (by linarith : -R < R)] with y hy]
  · rw [(hu_bdry t ht).2, le_div_iff_of_neg (sub_neg.mpr hy.2)]
    linarith [hright_up y ⟨hy.1.le, hy.2.le⟩ t ht]
  · rw [(hu_bdry t ht).2, div_le_iff_of_neg (sub_neg.mpr hy.2)]
    linarith [hright_lo y ⟨hy.1.le, hy.2.le⟩ t ht]
  · rw [(hu_bdry t ht).1, le_div_iff₀ (sub_pos.mpr hy.1)]
    linarith [hleft_lo y ⟨hy.1.le, hy.2.le⟩ t ht]
  · rw [(hu_bdry t ht).1, div_le_iff₀ (sub_pos.mpr hy.1)]
    linarith [hleft_up y ⟨hy.1.le, hy.2.le⟩ t ht]

/-- Symmetric boundary gradient bound `|u_x(±R, t)| ≤ B₁` on `[-R, R] × [0, T]` when
`|u_x(·, 0)| ≤ B₁` and `u(±R, t) = c`. -/
theorem finiteInterval_bdry_grad_le_of_compactData {R T m c B₁ : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (hu_init_diff : ∀ x ∈ Set.Ioo (-R) R, DifferentiableAt ℝ (fun y ↦ u y 0) x)
    (hu_init_grad : ∀ x ∈ Set.Ioo (-R) R, |deriv (fun y ↦ u y 0) x| ≤ B₁)
    (hu_bdry : ∀ t ∈ Set.Icc 0 T, u (-R) t = c ∧ u R t = c)
    (hu_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hu_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u x) t)
    (hu_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T, modifiedParabolicOp m u x t = 0)
    (hu_bdry_diff : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) R ∧ DifferentiableAt ℝ (fun y ↦ u y t) (-R)) :
    ∀ t ∈ Set.Icc 0 T,
      |deriv (fun y ↦ u y t) R| ≤ B₁ ∧ |deriv (fun y ↦ u y t) (-R)| ≤ B₁ := by
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hu_init_grad 0 ⟨by linarith, hR⟩)
  have hres := finiteInterval_bdry_grad_bounds_of_compactData hR hT hm (m_grad := -B₁)
    (M_grad := B₁) (neg_nonpos.mpr hB₁_nn) hB₁_nn hu_cont hu_init_diff
    (fun x hx ↦ abs_le.mp (hu_init_grad x hx)) hu_bdry hu_x1 hu_x2 hu_t hu_pde hu_bdry_diff
  exact fun t ht ↦ ⟨abs_le.mpr (hres t ht).1, abs_le.mpr (hres t ht).2⟩

/-- **Finite-Interval Gradient Maximum Principle (`L468–470`)**:
If `u` is `C^3` and positive on `[-R, R] × [0, T]` solving
`-u_t + u_xx / (u (1 + u_x^2)^(3/2)) = 0` on `(-R, R) × (0, T)`, then `v = u_x` satisfies a
homogeneous linear parabolic PDE `v_t = a v_xx + b v_x` with zero zeroth-order term, hence
`min_∂ u_x ≤ u_x ≤ max_∂ u_x` throughout `[-R, R] × [0, T]`. -/
theorem finiteInterval_grad_bounds_of_smooth_sol {R T m_grad M_grad : ℝ}
    (hR : 0 < R) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_pos : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hu_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t +
        deriv (deriv (fun y ↦ u y t)) x /
          (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R,
      m_grad ≤ deriv (fun y ↦ u y 0) x ∧ deriv (fun y ↦ u y 0) x ≤ M_grad)
    (hleft : ∀ t ∈ Set.Icc 0 T,
      m_grad ≤ deriv (fun y ↦ u y t) (-R) ∧ deriv (fun y ↦ u y t) (-R) ≤ M_grad)
    (hright : ∀ t ∈ Set.Icc 0 T,
      m_grad ≤ deriv (fun y ↦ u y t) R ∧ deriv (fun y ↦ u y t) R ≤ M_grad) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      m_grad ≤ deriv (fun y ↦ u y t) x ∧ deriv (fun y ↦ u y t) x ≤ M_grad := by
  have hab : -R < R := by linarith
  let v : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ u y t) x
  have hv_fderiv : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T,
      v p.1 p.2 = fderiv ℝ (Function.uncurry u) p (1, 0) := by
    intro p hp
    have hd := ((hu_cd p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hd.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    change HasDerivAt (fun y ↦ u y p.2) (fderiv ℝ (Function.uncurry u) p (1, 0)) p.1 at hcomp
    exact hcomp.deriv
  have hut_fderiv : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T,
      deriv (u p.1) p.2 = fderiv ℝ (Function.uncurry u) p (0, 1) := by
    intro p hp
    have hd := ((hu_cd p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hd.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    change HasDerivAt (u p.1) (fderiv ℝ (Function.uncurry u) p (0, 1)) p.2 at hcomp
    exact hcomp.deriv
  have hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.Icc (-R) R ×ˢ Set.Icc 0 T) :=
    ContinuousOn.congr (fun p hp ↦
      (((hu_cd p hp).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt)
      hv_fderiv
  have hv_x1 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (fun y ↦ v y t) x := by
    intro x hx t ht
    have hfd := ((hu_cd (x, t) ⟨Set.Ioo_subset_Icc_self hx,
      Set.Ioo_subset_Icc_self ht⟩).fderiv_right (m := 2) (by norm_num) :
        ContDiffAt ℝ 2 (fderiv ℝ (Function.uncurry u)) (x, t))
    have hd_fderiv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (Function.uncurry u) (y, t) (1, 0)) x :=
      ((hfd.differentiableAt (by norm_num)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const t))).clm_apply
        (differentiableAt_const _)
    exact hd_fderiv.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hv_fderiv (y, t) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self ht⟩)
  have hv_x2 : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x := by
    intro x hx t ht
    have hu_slice : ContDiffAt ℝ 3 (fun y ↦ u y t) x :=
      (hu_cd (x, t) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self ht⟩).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hv_cd : ContDiffAt ℝ 2 (fun y ↦ v y t) x := by
      have heq : (fun y ↦ v y t) = fun y ↦ fderiv ℝ (fun z ↦ u z t) y 1 := by
        ext y; simp [v, fderiv_eq_smul_deriv]
      rw [heq]
      exact (hu_slice.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have heq' : deriv (fun y ↦ v y t) = fun y ↦ fderiv ℝ (fun z ↦ v z t) y 1 := by
      ext y; simp [fderiv_eq_smul_deriv]
    rw [heq']
    exact ((hv_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have hv_t : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (v x) t ∧ deriv (v x) t = deriv (fun y ↦ deriv (u y) t) x := by
    intro x hx t ht
    have hu_at := hu_cd (x, t) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self ht⟩
    have hfd_diff := ((hu_at.fderiv_right (m := 2) (by norm_num) :
      ContDiffAt ℝ 2 (fderiv ℝ (Function.uncurry u)) (x, t)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hvt_has : HasDerivAt (v x)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (1, 0)) t := by
      simpa using ((hfd_diff.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))).clm_apply
        (hasDerivAt_const t (1, 0))).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          exact hv_fderiv (x, s) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hs⟩)
    have huxt_has : HasDerivAt (fun y ↦ deriv (u y) t)
        (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (0, 1)) x := by
      simpa using ((hfd_diff.comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).clm_apply
        (hasDerivAt_const x (0, 1))).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact hut_fderiv (y, t) ⟨Set.Ioo_subset_Icc_self hy, Set.Ioo_subset_Icc_self ht⟩)
    refine ⟨hvt_has.differentiableAt, ?_⟩
    rw [hvt_has.deriv, huxt_has.deriv, (hu_at.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)]
  let A : ℝ → ℝ → ℝ := fun x t ↦ 1 / (u x t * (1 + v x t ^ 2) ^ (3 / 2 : ℝ))
  let B : ℝ → ℝ → ℝ := fun x t ↦ deriv (fun y ↦ 1 / (u y t * (1 + v y t ^ 2) ^ (3 / 2 : ℝ))) x
  have hv_pde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (v x) t + A x t * deriv (deriv (fun y ↦ v y t)) x +
        B x t * deriv (fun y ↦ v y t) x = 0 := by
    intro x hx t ht
    let φ : ℝ → ℝ := fun y ↦ 1 / (u y t * (1 + v y t ^ 2) ^ (3 / 2 : ℝ))
    let ψ : ℝ → ℝ := fun y ↦ deriv (fun z ↦ v z t) y
    have huxt_eq : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x] fun y ↦ φ y * ψ y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hp := hu_pde y hy t ht
      dsimp only [φ, ψ, v]
      rw [one_div, inv_mul_eq_div]
      linarith
    have hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) x := by
      change DifferentiableAt ℝ (Function.uncurry u ∘ fun y ↦ (y, t)) x
      exact ((hu_cd (x, t) ⟨Set.Ioo_subset_Icc_self hx,
        Set.Ioo_subset_Icc_self ht⟩).differentiableAt (by norm_num)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const t))
    have hφ_diff : DifferentiableAt ℝ φ x := by
      have hden_pos : 0 < u x t * (1 + v x t ^ 2) ^ (3 / 2 : ℝ) :=
        mul_pos (hu_pos x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht))
          (Real.rpow_pos_of_pos (by positivity) _)
      exact (differentiableAt_const (1 : ℝ)).div
        (hu_diff.mul (((hv_x1 x hx t ht).pow 2).const_add 1 |>.rpow_const (Or.inr (by norm_num))))
        hden_pos.ne'
    have hmul_deriv : deriv (fun y ↦ deriv (u y) t) x = deriv φ x * ψ x + φ x * deriv ψ x := by
      rw [huxt_eq.deriv_eq]
      exact (hφ_diff.hasDerivAt.mul (hv_x2 x hx t ht).hasDerivAt).deriv
    rw [(hv_t x hx t ht).2, hmul_deriv]
    dsimp only [A, B, φ, ψ]
    ring
  have hbound_sign : ∀ (σ C₀ : ℝ),
      (∀ x ∈ Set.Icc (-R) R, σ * v x 0 ≤ C₀) →
      (∀ t ∈ Set.Icc 0 T, σ * v (-R) t ≤ C₀) →
      (∀ t ∈ Set.Icc 0 T, σ * v R t ≤ C₀) →
      ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, σ * v x t ≤ C₀ := by
    intro σ C₀ hi hl hr x hx t ht
    refine sub_nonpos.mp (continuousOn_Icc_le_of_Ico hT (w := fun y s ↦ σ * v y s - C₀)
      (fun p hp ↦ ((hv_cont p hp).const_mul σ).fun_sub continuousWithinAt_const)
      (fun x hx t ht ↦ ?_) x hx t ht)
    rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
    · rw [← ht0]; exact sub_nonpos.mpr (hi x hx)
    · let T' := (t + T) / 2
      have hT'_pos : 0 < T' := by dsimp only [T']; linarith
      have hT'_lt : T' < T := by dsimp only [T']; linarith [ht.2]
      have hsub_t : ∀ s ∈ Set.Ioc 0 T', s ∈ Set.Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT'_lt⟩
      exact sub_nonpos.mpr (finiteInterval_parabolic_le_of_subsolution hab hT'_pos
        (w := fun y s ↦ σ * v y s) (A := A) (B := B) (wt := fun y s ↦ σ * deriv (v y) s)
        ((continuousOn_const.mul hv_cont).mono
          (Set.prod_mono_right (Set.Icc_subset_Icc_right hT'_lt.le)))
        (fun y hy s hs ↦ by
          have := hu_pos y (Set.Ioo_subset_Icc_self hy) s (Set.Ioo_subset_Icc_self (hsub_t s hs))
          dsimp only [A]; positivity)
        (fun y hy s hs ↦ (hv_x1 y hy s (hsub_t s hs)).const_mul σ)
        (fun y hy s hs ↦ by
          rw [show deriv (fun z ↦ σ * v z s) = fun z ↦ σ * deriv (fun r ↦ v r s) z from
            funext (deriv_fun_smul σ _)]
          exact (hv_x2 y hy s (hsub_t s hs)).const_mul σ)
        (fun y hy s hs ↦ (((hv_t y hy s (hsub_t s hs)).1.hasDerivAt.const_mul σ)).hasDerivWithinAt)
        (fun y hy s hs ↦ by
          rw [deriv_fun_smul, deriv2_fun_smul]
          have heq := hv_pde y hy s (hsub_t s hs)
          have hzero : -(σ * deriv (v y) s) +
              A y s * (σ * deriv (deriv (fun z ↦ v z s)) y) +
              B y s * (σ * deriv (fun z ↦ v z s) y) = 0 := by
            calc -(σ * deriv (v y) s) +
                  A y s * (σ * deriv (deriv (fun z ↦ v z s)) y) +
                  B y s * (σ * deriv (fun z ↦ v z s) y)
                = σ * (-deriv (v y) s + A y s * deriv (deriv (fun z ↦ v z s)) y +
                    B y s * deriv (fun z ↦ v z s) y) := by ring
              _ = σ * 0 := by rw [heq]
              _ = 0 := mul_zero σ
          linarith [hzero])
        hi (fun s hs ↦ hl s ⟨hs.1, hs.2.trans hT'_lt.le⟩)
        (fun s hs ↦ hr s ⟨hs.1, hs.2.trans hT'_lt.le⟩) x hx t ⟨ht_pos.le, by
          dsimp only [T']; linarith [ht.2]⟩)
  have hup := hbound_sign 1 M_grad
    (fun x hx ↦ by simpa using (hinit x hx).2)
    (fun t ht ↦ by simpa using (hleft t ht).2)
    (fun t ht ↦ by simpa using (hright t ht).2)
  have hlo := hbound_sign (-1) (-m_grad)
    (fun x hx ↦ by linarith [(hinit x hx).1])
    (fun t ht ↦ by linarith [(hleft t ht).1])
    (fun t ht ↦ by linarith [(hright t ht).1])
  exact fun x hx t ht ↦ ⟨by linarith [hlo x hx t ht], by simpa using hup x hx t ht⟩

/-- **Whole-Space Gradient Maximum Principle (`L468–470`)**:
For a positive `C^3` solution `u` of the Gauss curvature flow PDE on `ℝ × [0, T]` whose spatial
gradient `u_x(x, t) → 0` uniformly on `[0, T]` as `|x| → ∞`, with `m_grad ≤ 0 ≤ M_grad` and
`m_grad ≤ u_x(·, 0) ≤ M_grad`, we have `m_grad ≤ u_x(x, t) ≤ M_grad` on `ℝ × [0, T]`. -/
theorem wholeSpace_grad_bounds_of_decay {T m_grad M_grad : ℝ}
    (hT : 0 < T) (hm_le : m_grad ≤ 0) (hM_ge : 0 ≤ M_grad) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.univ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_pos : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hu_pde : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t +
        deriv (deriv (fun y ↦ u y t)) x /
          (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hinit : ∀ x : ℝ,
      m_grad ≤ deriv (fun y ↦ u y 0) x ∧ deriv (fun y ↦ u y 0) x ≤ M_grad)
    (hdecay : ∀ ε > 0, ∃ K > 0, ∀ x t, K < |x| → t ∈ Set.Icc 0 T →
      |deriv (fun y ↦ u y t) x| < ε) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      m_grad ≤ deriv (fun y ↦ u y t) x ∧ deriv (fun y ↦ u y t) x ≤ M_grad := by
  intro x t ht
  have heps : ∀ ε > 0, m_grad - ε ≤ deriv (fun y ↦ u y t) x ∧
      deriv (fun y ↦ u y t) x ≤ M_grad + ε := by
    intro ε hε
    obtain ⟨K, _, hK⟩ := hdecay ε hε
    let R : ℝ := max K |x| + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hKR : K < R := by dsimp only [R]; linarith [le_max_left K |x|]
    have hx_mem : x ∈ Set.Icc (-R) R := Set.mem_Icc.mpr <| abs_le.mp <| by
      dsimp only [R]; linarith [le_max_right K |x|]
    exact finiteInterval_grad_bounds_of_smooth_sol hR_pos hT
      (m_grad := m_grad - ε) (M_grad := M_grad + ε)
      (fun z hz ↦ hu_cd z ⟨Set.mem_univ _, hz.2⟩) (fun y _ s hs ↦ hu_pos y s hs)
      (fun y _ s hs ↦ hu_pde y s hs)
      (fun y _ ↦ ⟨by linarith [(hinit y).1], by linarith [(hinit y).2]⟩)
      (fun s hs ↦ by
        have hab := abs_lt.mp (hK (-R) s (by rw [abs_neg, abs_of_pos hR_pos]; exact hKR) hs)
        exact ⟨by linarith, by linarith⟩)
      (fun s hs ↦ by
        have hab := abs_lt.mp (hK R s (by rw [abs_of_pos hR_pos]; exact hKR) hs)
        exact ⟨by linarith, by linarith⟩)
      x hx_mem t ht
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have h := (heps ((m_grad - deriv (fun y ↦ u y t) x) / 2) (by linarith)).1
    linarith
  · by_contra! hlt
    have h := (heps ((deriv (fun y ↦ u y t) x - M_grad) / 2) (by linarith)).2
    linarith

end

end Papers.arxiv_2401_02768
