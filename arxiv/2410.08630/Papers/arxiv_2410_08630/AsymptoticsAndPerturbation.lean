module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Gadella, Luis Pedro Lara, "A note on
   linear differential equations with variable coefficients", arXiv:2410.08630,
   https://arxiv.org/abs/2410.08630. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08630/README.md.
-/

public import Papers.arxiv_2410_08630.PlanarSpectral

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Qualitative Asymptotics, Elliptic Periodicity, and Variation of Parameters

This module formalizes Subsection 2.1 (*"Some properties"*, including `\label{18}`–`\label{20}`) of
M. Gadella and L. P. Lara, *"A note on linear differential equations with variable coefficients"*,
`arXiv:2410.08630v1` (2024; CC0 1.0 Universal, `https://arxiv.org/abs/2410.08630`).

We prove `ℓ^∞` operator-norm bounds and asymptotic, boundedness, periodicity, and two-frequency
quasiperiodicity properties for `NormedSpace.exp (planarCommMatrix α β (f t) (g t))` and
`planarFundMatrix α β a₁₁ a₁₂ t₀ t` across the hyperbolic (`0 < 4 * α + β ^ 2`), elliptic
(`4 * α + β ^ 2 < 0`), and parabolic (`4 * α + β ^ 2 = 0`) regimes, together with the
variation-of-parameters equivalence of Equations `(18)`–`(20)` and entire real-analytic
counterexamples for the statement discrepancies in Subsection 2.1.

## Main declarations

* `Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_eq`,
  `Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_le`,
  `Papers.arxiv_2410_08630.trace_exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.trace_exp_planarCommMatrix_eq_add_exp_of_pos`,
  `Papers.arxiv_2410_08630.exp_mul_cosh_le_norm_exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.half_mul_exp_add_le_norm_exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.exp_le_norm_exp_planarCommMatrix_of_pos`,
  `Papers.arxiv_2410_08630.trace_exp_planarCommMatrix_of_eq_zero`,
  `Papers.arxiv_2410_08630.exp_le_norm_exp_planarCommMatrix_of_eq_zero`,
  `Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_le_of_eq_zero`,
  `Papers.arxiv_2410_08630.norm_exp_planarCommMatrix_le_of_neg`: trace identities and
  operator-norm bounds.
* `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_right`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_atTop_of_tendsto_right`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_left`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_atTop_of_tendsto_left`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_nhds_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_nhds_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_nhds_zero_of_pos`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_nhds_zero_of_pos`: hyperbolic
  (`0 < 4 * α + β ^ 2`) laws.
* `Papers.arxiv_2410_08630.exists_norm_exp_planarCommMatrix_le_of_neg`,
  `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_le_of_neg`,
  `Papers.arxiv_2410_08630.periodic_exp_planarCommMatrix_of_periodic`,
  `Papers.arxiv_2410_08630.periodic_exp_planarCommMatrix_of_affine`,
  `Papers.arxiv_2410_08630.periodic_norm_exp_planarCommMatrix_of_periodic`,
  `Papers.arxiv_2410_08630.periodic_norm_exp_planarCommMatrix_of_affine`,
  `Papers.arxiv_2410_08630.periodic_planarFundMatrix_of_const`,
  `Papers.arxiv_2410_08630.periodic_norm_planarFundMatrix_of_periodic`,
  `Papers.arxiv_2410_08630.periodic_norm_planarFundMatrix_of_const`,
  `Papers.arxiv_2410_08630.exists_biperiodic_norm_exp_planarCommMatrix_of_periodic`,
  `Papers.arxiv_2410_08630.exists_biperiodic_norm_exp_planarCommMatrix_of_affine`,
  `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic`,
  `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_const`,
  `Papers.arxiv_2410_08630.exists_biperiodic_norm_planarFundMatrix_of_periodic_coeff`: elliptic
  (`4 * α + β ^ 2 < 0`) properties.
* `Papers.arxiv_2410_08630.exists_norm_exp_planarCommMatrix_le_of_eq_zero`,
  `Papers.arxiv_2410_08630.exists_norm_planarFundMatrix_le_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_exp_planarCommMatrix_nhds_one_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_planarFundMatrix_nhds_one_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_atTop_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_atTop_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_zero_atTop`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_zero_atTop`,
  `Papers.arxiv_2410_08630.tendsto_norm_exp_planarCommMatrix_nhds_zero_of_eq_zero`,
  `Papers.arxiv_2410_08630.tendsto_norm_planarFundMatrix_nhds_zero_of_eq_zero`: parabolic
  (`4 * α + β ^ 2 = 0`) bounds.
* `Papers.arxiv_2410_08630.planarFundMatrix_inv_mulVec_iff`,
  `Papers.arxiv_2410_08630.planarFundMatrix_zero_inv_mulVec_eq`,
  `Papers.arxiv_2410_08630.planarFundMatrix_initial_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarFundMatrixInv`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarFundMatrix_mulVec_add_iff`,
  `Papers.arxiv_2410_08630.planarFundMatrix_cauchy_mulVec_add_iff`: variation-of-parameters
  equivalence for Equations `(18)`–`(20)`.
* `Papers.arxiv_2410_08630.erratum2_imaginary_not_periodic_counterexample`,
  `Papers.arxiv_2410_08630.erratum2_zero_gamma_limit_counterexample`,
  `Papers.arxiv_2410_08630.erratum2_zero_gamma_unbounded_g_counterexamples`: entire
  real-analytic counterexamples.

## Source correspondence

* Subsection 2.1, bullets 1–3 (lines 177–224): hyperbolic, elliptic, and parabolic theorems above.
* `\label{18}`, `\label{20}` (lines 226–247):
  `Papers.arxiv_2410_08630.planarFundMatrix_inv_mulVec_iff`,
  `Papers.arxiv_2410_08630.planarFundMatrix_initial_iff`,
  `Papers.arxiv_2410_08630.hasDerivAt_planarFundMatrix_mulVec_add_iff`,
  `Papers.arxiv_2410_08630.planarFundMatrix_cauchy_mulVec_add_iff`.

## Formalization Notes

In `arXiv:2410.08630v1`, Subsection 2.1 has three statement discrepancies (besides prose slips
calling `B(x(t), t)` in `(18)` a `2 × 2` matrix rather than an `ℝ²`-valued vector field and citing
`(5)` instead of `(7)` for `A(t)`):
1. **Elliptic bullet (`4 * α + β ^ 2 < 0`, items 1–2)**: `Φ(t)` is periodic in `g(t)` when
   `f + (β / 2) g = 0`, giving periodicity or two-frequency quasiperiodicity when `g` is periodic
   or nonconstant affine (including general `T`-periodic coefficients `a₁₁, a₁₂` with
   mean-zero `a₁₁ + (β / 2) a₁₂` and nonzero mean `a₁₂`), but not for general entire real-analytic
   systems with bounded non-periodic `g`
   (`Papers.arxiv_2410_08630.erratum2_imaginary_not_periodic_counterexample`).
2. **Parabolic bullet (`4 * α + β ^ 2 = 0`, item 2)**: `f(t) → 0` and `g(t) → 0` imply `Φ(t) → I`
   and `‖Φ(t)‖ → 1` rather than `0`
   (`Papers.arxiv_2410_08630.erratum2_zero_gamma_limit_counterexample`).
3. **Parabolic bullet (`4 * α + β ^ 2 = 0`, items 3–4)**: `f(t) → +∞ ⟹ ‖Φ(t)‖ → +∞` and
   `f(t) → -∞ ⟹ ‖Φ(t)‖ → 0` require bounded `g(t)` (or `β = 0` for item 3) due to `exp(f + β/2 g)`
   in `(16)` (`Papers.arxiv_2410_08630.erratum2_zero_gamma_unbounded_g_counterexamples`).
-/

public section

namespace Papers.arxiv_2410_08630

open Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

section PrivateHelpers

private lemma norm_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ = max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset (Fin 2)).sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) =
      max (‖M 0 0‖₊ + ‖M 0 1‖₊) (‖M 1 0‖₊ + ‖M 1 1‖₊) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · simpa only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two] using le_max_left _ _
      · simpa only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two] using le_max_right _ _
    · simpa only [Fin.sum_univ_two] using
        Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ 0)
    · simpa only [Fin.sum_univ_two] using
        Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ 1)
  rw [hsup, NNReal.coe_max, NNReal.coe_add, NNReal.coe_add]
  simp only [coe_nnNorm, Real.norm_eq_abs]

private lemma trace_le_two_mul_norm (M : Matrix (Fin 2) (Fin 2) ℝ) : M.trace ≤ 2 * ‖M‖ := by
  have h0 : M 0 0 ≤ ‖M‖ := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 0 0)
  have h1 : M 1 1 ≤ ‖M‖ := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M 1 1)
  have htr : M.trace = M 0 0 + M 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  linarith

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma periodic_add_nat_mul {E : Type*} {f : ℝ → E} {P : ℝ} (hf : Function.Periodic f P)
    (n : ℕ) (x : ℝ) : f (x + (n : ℝ) * P) = f x := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc f (x + ((k + 1 : ℕ) : ℝ) * P) = f ((x + (k : ℝ) * P) + P) := by push_cast; ring_nf
      _ = f (x + (k : ℝ) * P) := hf _
      _ = f x := ih

private lemma not_periodic_of_tendsto_atTop_ne {h : ℝ → ℝ} {L P : ℝ} (hP : 0 < P)
    (htend : Filter.Tendsto h Filter.atTop (𝓝 L)) (hne : h 0 ≠ L) : ¬ Function.Periodic h P := by
  intro hper
  have hseq_lim : Filter.Tendsto (fun n : ℕ ↦ h ((n : ℝ) * P)) Filter.atTop (𝓝 L) :=
    htend.comp (Filter.Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop)
  have hseq_const : (fun n : ℕ ↦ h ((n : ℝ) * P)) = fun _ ↦ h 0 :=
    funext fun n ↦ by simpa only [zero_add] using periodic_add_nat_mul hper n 0
  rw [hseq_const] at hseq_lim; exact hne (tendsto_nhds_unique tendsto_const_nhds hseq_lim)

private lemma not_tendsto_nhds_zero_and_atTop {h : ℝ → ℝ}
    (h0 : Filter.Tendsto h Filter.atTop (𝓝 0)) (htop : Filter.Tendsto h Filter.atTop Filter.atTop) :
    False := by
  obtain ⟨t, ht1, ht2⟩ :=
    ((h0.eventually (gt_mem_nhds zero_lt_one)).and (htop.eventually_ge_atTop 1)).exists
  linarith

private lemma hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i ↦ f s i) (φ' := fun i ↦ f' i)).trans
    (forall_congr' fun _ ↦ hasDerivAt_pi)

private lemma hasDerivAt_mulVec {m n : Type*} [Finite m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {v : ℝ → n → ℝ} {v' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  let _ := Fintype.ofFinite m; rw [hasDerivAt_pi]; intro i
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_matrix_iff.1 hM i j).mul (hasDerivAt_pi.1 hv j)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_ <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma exp_smul_planarTracelessGen_affine_shift {α β c d : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    (hc : c ≠ 0) {g : ℝ → ℝ} (hg : ∀ t, g t = c * t + d) (t : ℝ) :
    NormedSpace.exp (g (t + Real.pi / (planarOmega α β * |c|)) • planarTracelessGen α β) =
      -NormedSpace.exp (g t • planarTracelessGen α β) := by
  set ω := planarOmega α β; have hω0 : ω ≠ 0 := ((planarOmega_pos_iff α β).2 hΔ).ne'
  rw [exp_smul_planarTracelessGen_of_neg hΔ, exp_smul_planarTracelessGen_of_neg hΔ]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have harg : ω * g (t + Real.pi / (ω * |c|)) = ω * g t - Real.pi := by
      rw [hg, hg, abs_of_neg hc_neg]; field_simp [hω0, hc]; ring
    have hcos : Real.cos (ω * g t - Real.pi) = -Real.cos (ω * g t) := by
      rw [← neg_neg (Real.cos (_ - _)), ← Real.cos_add_pi]; ring_nf
    have hsin : Real.sin (ω * g t - Real.pi) = -Real.sin (ω * g t) := by
      rw [← neg_neg (Real.sin (_ - _)), ← Real.sin_add_pi]; ring_nf
    rw [harg, hcos, hsin, neg_smul, neg_div, neg_smul, neg_add]
  · have harg : ω * g (t + Real.pi / (ω * |c|)) = ω * g t + Real.pi := by
      rw [hg, hg, abs_of_pos hc_pos]; field_simp [hω0, hc]; ring
    rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_div, neg_smul, neg_add]

private lemma tendsto_atTop_of_exp_le_norm {β : ℝ} {f g h : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (hg : ∃ M, ∀ t, |g t| ≤ M)
    (hle : ∀ t, Real.exp (f t + β / 2 * g t) ≤ h t) :
    Filter.Tendsto h Filter.atTop Filter.atTop := by
  obtain ⟨M, hM⟩ := hg
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_) (Real.tendsto_exp_atTop.comp
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-(|β / 2| * M)) hf))
  have hbg : -(|β / 2| * M) ≤ β / 2 * g t :=
    neg_le_of_abs_le ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _)))
  exact (Real.exp_le_exp.2 (by linarith)).trans (hle t)

private lemma tendsto_nhds_zero_of_le_exp_mul (β : ℝ) {M K : ℝ} {f g h : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atBot) (hM : ∀ t, |g t| ≤ M) (hK : 0 ≤ K)
    (h0 : ∀ t, 0 ≤ h t) (hle : ∀ t, h t ≤ Real.exp (f t + β / 2 * g t) * K) :
    Filter.Tendsto h Filter.atTop (𝓝 0) := by
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (f t + |β / 2| * M) * K) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_atBot_add_const_right Filter.atTop (|β / 2| * M) hf)).mul_const K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp h0 fun t ↦ ?_
  have hbg : β / 2 * g t ≤ |β / 2| * M :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _)))
  exact (hle t).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hK)

end PrivateHelpers

section NormBounds

/-- Operator-norm factorization of `exp (planarCommMatrix α β u v)`. -/
theorem norm_exp_planarCommMatrix_eq (α β u v : ℝ) :
    ‖NormedSpace.exp (planarCommMatrix α β u v)‖ =
      Real.exp (u + β / 2 * v) * ‖NormedSpace.exp (v • planarTracelessGen α β)‖ := by
  rw [exp_planarCommMatrix_eq_exp_smul_exp, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- General operator-norm upper bound for `exp (planarCommMatrix α β u v)` for all `α, β, u, v`. -/
theorem norm_exp_planarCommMatrix_le (α β u v : ℝ) :
    ‖NormedSpace.exp (planarCommMatrix α β u v)‖ ≤
      Real.exp (u + β / 2 * v + ‖planarTracelessGen α β‖ * |v|) := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  rw [norm_exp_planarCommMatrix_eq, Real.exp_add (u + β / 2 * v)]
  have hle := TauCeti.norm_exp_le_exp_norm (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) (by simp)
    (v • planarTracelessGen α β)
  rw [norm_smul, Real.norm_eq_abs, mul_comm] at hle
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Hyperbolic trace formula `(exp (planarCommMatrix α β u v)).trace = 2 exp(u + β/2 v) cosh(γ v)`.
-/
theorem trace_exp_planarCommMatrix_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) (u v : ℝ) :
    (NormedSpace.exp (planarCommMatrix α β u v)).trace =
      2 * Real.exp (u + β / 2 * v) * Real.cosh (planarGamma α β * v) := by
  rw [exp_planarCommMatrix_of_pos hΔ, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, trace_planarTracelessGen]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
  rw [htr1]; simp only [smul_eq_mul, mul_zero, add_zero]; ring

/-- Sum-of-exponentials trace identity for `exp (planarCommMatrix α β u v)` (`0 < 4 * α + β²`). -/
theorem trace_exp_planarCommMatrix_eq_add_exp_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) (u v : ℝ) :
    (NormedSpace.exp (planarCommMatrix α β u v)).trace =
      Real.exp (u + (β / 2 + planarGamma α β) * v) +
        Real.exp (u + (β / 2 - planarGamma α β) * v) := by
  rw [trace_exp_planarCommMatrix_of_pos hΔ, Real.cosh_eq]
  have h1 : u + (β / 2 + planarGamma α β) * v = (u + β / 2 * v) + planarGamma α β * v := by ring
  have h2 : u + (β / 2 - planarGamma α β) * v = (u + β / 2 * v) + -(planarGamma α β * v) := by ring
  rw [h1, h2, Real.exp_add (u + β / 2 * v), Real.exp_add (u + β / 2 * v)]; ring

/-- Hyperbolic lower bound `exp(u + β/2 v) cosh(γ v) ≤ ‖exp (planarCommMatrix α β u v)‖`. -/
theorem exp_mul_cosh_le_norm_exp_planarCommMatrix_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    (u v : ℝ) : Real.exp (u + β / 2 * v) * Real.cosh (planarGamma α β * v) ≤
      ‖NormedSpace.exp (planarCommMatrix α β u v)‖ := by
  have htr := trace_le_two_mul_norm (NormedSpace.exp (planarCommMatrix α β u v))
  rw [trace_exp_planarCommMatrix_of_pos hΔ] at htr; linarith

/-- Hyperbolic lower bound `(1 / 2) exp(u + (β/2 + γ) v) ≤ ‖exp (planarCommMatrix α β u v)‖`. -/
theorem half_mul_exp_add_le_norm_exp_planarCommMatrix_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    (u v : ℝ) : (1 / 2 : ℝ) * Real.exp (u + (β / 2 + planarGamma α β) * v) ≤
      ‖NormedSpace.exp (planarCommMatrix α β u v)‖ := by
  have htr := trace_le_two_mul_norm (NormedSpace.exp (planarCommMatrix α β u v))
  rw [trace_exp_planarCommMatrix_eq_add_exp_of_pos hΔ] at htr
  linarith [Real.exp_pos (u + (β / 2 - planarGamma α β) * v)]

/-- Hyperbolic lower bound `exp(u + β/2 v) ≤ ‖exp (planarCommMatrix α β u v)‖`. -/
theorem exp_le_norm_exp_planarCommMatrix_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2) (u v : ℝ) :
    Real.exp (u + β / 2 * v) ≤ ‖NormedSpace.exp (planarCommMatrix α β u v)‖ := by
  nlinarith [exp_mul_cosh_le_norm_exp_planarCommMatrix_of_pos hΔ u v,
    one_le_cosh_real (planarGamma α β * v), Real.exp_pos (u + β / 2 * v)]

/-- Parabolic trace formula `(exp (planarCommMatrix α β u v)).trace = 2 exp(u + β/2 v)`. -/
theorem trace_exp_planarCommMatrix_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0) (u v : ℝ) :
    (NormedSpace.exp (planarCommMatrix α β u v)).trace = 2 * Real.exp (u + β / 2 * v) := by
  rw [exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_eq_zero hΔ,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, trace_planarTracelessGen]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace]
  rw [htr1]; simp only [smul_eq_mul, mul_zero, add_zero]; ring

/-- Parabolic lower bound `exp(u + β/2 v) ≤ ‖exp (planarCommMatrix α β u v)‖`. -/
theorem exp_le_norm_exp_planarCommMatrix_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0) (u v : ℝ) :
    Real.exp (u + β / 2 * v) ≤ ‖NormedSpace.exp (planarCommMatrix α β u v)‖ := by
  have htr := trace_le_two_mul_norm (NormedSpace.exp (planarCommMatrix α β u v))
  rw [trace_exp_planarCommMatrix_of_eq_zero hΔ] at htr; linarith

/-- Parabolic upper operator-norm bound when `4 * α + β ^ 2 = 0`. -/
theorem norm_exp_planarCommMatrix_le_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0) (u v : ℝ) :
    ‖NormedSpace.exp (planarCommMatrix α β u v)‖ ≤
      Real.exp (u + β / 2 * v) * (1 + |v| * ‖planarTracelessGen α β‖) := by
  rw [norm_exp_planarCommMatrix_eq, exp_smul_planarTracelessGen_of_eq_zero hΔ]; gcongr
  exact (norm_add_le _ _).trans_eq (by rw [norm_one, norm_smul, Real.norm_eq_abs])

/-- Uniform-in-`v` elliptic upper operator-norm bound when `4 * α + β ^ 2 < 0`. -/
theorem norm_exp_planarCommMatrix_le_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0) (u v : ℝ) :
    ‖NormedSpace.exp (planarCommMatrix α β u v)‖ ≤
      Real.exp (u + β / 2 * v) * (1 + ‖planarTracelessGen α β‖ / planarOmega α β) := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  rw [norm_exp_planarCommMatrix_eq, exp_smul_planarTracelessGen_of_neg hΔ]; gcongr
  calc ‖Real.cos (planarOmega α β * v) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sin (planarOmega α β * v) / planarOmega α β) • planarTracelessGen α β‖
      ≤ |Real.cos (planarOmega α β * v)| +
          (|Real.sin (planarOmega α β * v)| / planarOmega α β) * ‖planarTracelessGen α β‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_one, mul_one, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
            abs_of_pos hω])
    _ ≤ 1 + (1 / planarOmega α β) * ‖planarTracelessGen α β‖ := by
        gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
    _ = 1 + ‖planarTracelessGen α β‖ / planarOmega α β := by ring

end NormBounds

section HyperbolicRegime

/-- When `0 < 4 * α + β ^ 2`, `0 < β`, `f` is uniformly bounded, and `g(t) → +∞` as `t → +∞`, the
operator norm `‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` diverges to `+∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_right {α β : ℝ}
    (hΔ : 0 < 4 * α + β ^ 2) (hβ : 0 < β) {f g : ℝ → ℝ} (hf : ∃ M, ∀ t, |f t| ≤ M)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop Filter.atTop := by
  obtain ⟨M, hM⟩ := hf; set c := β / 2 + planarGamma α β
  have hγ : 0 < planarGamma α β := (planarGamma_pos_iff α β).2 hΔ
  have hlin : Filter.Tendsto (fun t ↦ -M + c * g t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop (-M)
      (Filter.Tendsto.const_mul_atTop (by positivity) hg)
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_)
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_exp_atTop.comp hlin))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add (neg_le_of_abs_le (hM t)) le_rfl))
    (by positivity)).trans (half_mul_exp_add_le_norm_exp_planarCommMatrix_of_pos hΔ (f t) (g t))

/-- Fundamental-matrix specialization of
`tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_right` for continuous `a₁₁, a₁₂`. -/
theorem tendsto_norm_planarFundMatrix_atTop_of_tendsto_right {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    (hβ : 0 < β) {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : ∃ M, ∀ t, |∫ s in t₀..t, a₁₁ s| ≤ M)
    (hg : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₂ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop Filter.atTop :=
  (tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_right hΔ hβ hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

/-- When `0 < 4 * α + β ^ 2`, `f(t) → +∞` as `t → +∞`, and `g` is uniformly bounded, the operator
norm `‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` diverges to `+∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_left {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    {f g : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (hg : ∃ M, ∀ t, |g t| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop Filter.atTop :=
  tendsto_atTop_of_exp_le_norm hf hg fun t ↦ exp_le_norm_exp_planarCommMatrix_of_pos hΔ (f t) (g t)

/-- Fundamental-matrix specialization of
`tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_left` for continuous `a₁₁, a₁₂`. -/
theorem tendsto_norm_planarFundMatrix_atTop_of_tendsto_left {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atTop)
    (hg : ∃ M, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop Filter.atTop :=
  (tendsto_norm_exp_planarCommMatrix_atTop_of_tendsto_left hΔ hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

/-- Regime-independent decay law: for all `α, β : ℝ`, if `f(t) → -∞` and `g` is bounded, then
`‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ → 0` as `t → +∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_nhds_zero (α β : ℝ) {f g : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atBot) (hg : ∃ M, ∀ t, |g t| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg
  refine tendsto_nhds_zero_of_le_exp_mul β hf hM
    (Real.exp_pos (‖planarTracelessGen α β‖ * M)).le (fun _ ↦ norm_nonneg _) fun t ↦
    (norm_exp_planarCommMatrix_le α β (f t) (g t)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)))

/-- Fundamental-matrix specialization of `tendsto_norm_exp_planarCommMatrix_nhds_zero`. -/
theorem tendsto_norm_planarFundMatrix_nhds_zero (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atBot)
    (hg : ∃ M, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop (𝓝 0) :=
  (tendsto_norm_exp_planarCommMatrix_nhds_zero α β hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

/-- Hyperbolic decay law: when `0 < 4 * α + β ^ 2`, `f(t) → -∞`, and `g` is uniformly bounded,
`‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ → 0` as `t → +∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_nhds_zero_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    {f g : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atBot) (hg : ∃ M, ∀ t, |g t| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg; set γ := planarGamma α β
  have hγ : 0 < γ := (planarGamma_pos_iff α β).2 hΔ
  refine tendsto_nhds_zero_of_le_exp_mul β hf hM
    (by positivity : 0 ≤ Real.exp (γ * M) * (1 + ‖planarTracelessGen α β‖ / γ))
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  rw [norm_exp_planarCommMatrix_eq, exp_smul_planarTracelessGen_of_pos hΔ]
  have he1 := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM t)) hγ.le)
  have he2 : Real.exp (-(γ * g t)) ≤ Real.exp (γ * M) := by
    have : -g t ≤ M := (neg_le_abs _).trans (hM t); exact Real.exp_le_exp.2 (by nlinarith)
  have hcosh : Real.cosh (γ * g t) ≤ Real.exp (γ * M) := by rw [Real.cosh_eq]; linarith
  have hsinh : |Real.sinh (γ * g t)| ≤ Real.exp (γ * M) := by
    rw [Real.sinh_eq, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hp1 := Real.exp_pos (γ * g t); have hp2 := Real.exp_pos (-(γ * g t))
    linarith [abs_le.2 (⟨by linarith, by linarith⟩ :
      -(Real.exp (γ * g t) + Real.exp (-(γ * g t))) ≤ Real.exp (γ * g t) - Real.exp (-(γ * g t)) ∧
        Real.exp (γ * g t) - Real.exp (-(γ * g t)) ≤ Real.exp (γ * g t) + Real.exp (-(γ * g t)))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc ‖Real.cosh (γ * g t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sinh (γ * g t) / γ) • planarTracelessGen α β‖
      ≤ Real.cosh (γ * g t) + (|Real.sinh (γ * g t)| / γ) * ‖planarTracelessGen α β‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (Real.cosh_pos _).le,
            norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hγ])
    _ ≤ Real.exp (γ * M) + (Real.exp (γ * M) / γ) * ‖planarTracelessGen α β‖ := by gcongr
    _ = Real.exp (γ * M) * (1 + ‖planarTracelessGen α β‖ / γ) := by ring

/-- Fundamental-matrix specialization of `tendsto_norm_exp_planarCommMatrix_nhds_zero_of_pos`.
-/
theorem tendsto_norm_planarFundMatrix_nhds_zero_of_pos {α β : ℝ} (hΔ : 0 < 4 * α + β ^ 2)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atBot)
    (hg : ∃ M, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop (𝓝 0) :=
  (tendsto_norm_exp_planarCommMatrix_nhds_zero_of_pos hΔ hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

end HyperbolicRegime

section EllipticRegime

/-- Elliptic global boundedness: when `4 * α + β ^ 2 < 0` and `f(t) + (β / 2) g(t) = 0` for all
`t`, `‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` has a uniform positive upper bound. -/
theorem exists_norm_exp_planarCommMatrix_le_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hfg : ∀ t, f t + β / 2 * g t = 0) :
    ∃ C > 0, ∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ ≤ C := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  refine ⟨1 + ‖planarTracelessGen α β‖ / planarOmega α β, by positivity, fun t ↦ ?_⟩
  simpa only [hfg t, Real.exp_zero, one_mul] using
    norm_exp_planarCommMatrix_le_of_neg hΔ (f t) (g t)

/-- Fundamental-matrix specialization of `exists_norm_exp_planarCommMatrix_le_of_neg`. -/
theorem exists_norm_planarFundMatrix_le_of_neg {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hfg : ∀ t, (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ s in t₀..t, a₁₂ s) = 0) :
    ∃ C > 0, ∀ t, ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ ≤ C := by
  simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀]
  exact exists_norm_exp_planarCommMatrix_le_of_neg hΔ hfg

/-- When `4 * α + β ^ 2 < 0`, `f + (β / 2) g = 0`, and `g` is `T`-periodic, the matrix path
`t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t))` is `T`-periodic. -/
theorem periodic_exp_planarCommMatrix_of_periodic {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hfg : ∀ t, f t + β / 2 * g t = 0) {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (fun t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t))) T := fun t ↦ by
  dsimp only
  rw [exp_planarCommMatrix_of_neg hΔ, exp_planarCommMatrix_of_neg hΔ, hfg (t + T), hfg t, hg t]

/-- When `4 * α + β ^ 2 < 0`, `f + (β / 2) g = 0`, and `g` is `T`-periodic, the operator norm
`t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` is `T`-periodic. -/
theorem periodic_norm_exp_planarCommMatrix_of_periodic {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hfg : ∀ t, f t + β / 2 * g t = 0) {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖) T :=
  fun t ↦ congrArg norm (periodic_exp_planarCommMatrix_of_periodic hΔ hfg hg t)

/-- Fundamental-matrix specialization of `periodic_norm_exp_planarCommMatrix_of_periodic`. -/
theorem periodic_norm_planarFundMatrix_of_periodic {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hfg : ∀ t, (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ s in t₀..t, a₁₂ s) = 0) {T : ℝ}
    (hg : Function.Periodic (fun t ↦ ∫ s in t₀..t, a₁₂ s) T) :
    Function.Periodic (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) T := fun t ↦ by
  dsimp only; simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀]
  exact periodic_norm_exp_planarCommMatrix_of_periodic hΔ hfg hg t

/-- When `4 * α + β ^ 2 < 0`, `f + (β / 2) g = 0`, and `g(t) = c * t + d` with `c ≠ 0`, the matrix
path `t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t))` has positive period
`2 * π / (planarOmega α β * |c|)`. -/
theorem periodic_exp_planarCommMatrix_of_affine {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hfg : ∀ t, f t + β / 2 * g t = 0) {c d : ℝ} (hc : c ≠ 0)
    (hg : ∀ t, g t = c * t + d) :
    0 < 2 * Real.pi / (planarOmega α β * |c|) ∧
      Function.Periodic (fun t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t)))
        (2 * Real.pi / (planarOmega α β * |c|)) := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  have hc_abs : 0 < |c| := abs_pos.2 hc; let P := Real.pi / (planarOmega α β * |c|)
  refine ⟨by positivity, fun t ↦ ?_⟩; dsimp only
  have h2P : 2 * Real.pi / (planarOmega α β * |c|) = P + P := by dsimp [P]; ring
  rw [h2P, exp_planarCommMatrix_eq_exp_smul_exp, exp_planarCommMatrix_eq_exp_smul_exp,
    hfg (t + (P + P)), hfg t, Real.exp_zero, one_smul, one_smul, ← add_assoc,
    exp_smul_planarTracelessGen_affine_shift hΔ hc hg (t + P),
    exp_smul_planarTracelessGen_affine_shift hΔ hc hg t, neg_neg]

/-- When `4 * α + β ^ 2 < 0`, `f + (β / 2) g = 0`, and `g(t) = c * t + d` with `c ≠ 0`, the
operator norm `t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` has positive period
`π / (planarOmega α β * |c|)`. -/
theorem periodic_norm_exp_planarCommMatrix_of_affine {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hfg : ∀ t, f t + β / 2 * g t = 0) {c d : ℝ} (hc : c ≠ 0)
    (hg : ∀ t, g t = c * t + d) : 0 < Real.pi / (planarOmega α β * |c|) ∧
      Function.Periodic (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
        (Real.pi / (planarOmega α β * |c|)) := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  have hc_abs : 0 < |c| := abs_pos.2 hc; refine ⟨by positivity, fun t ↦ ?_⟩; dsimp only
  rw [norm_exp_planarCommMatrix_eq, norm_exp_planarCommMatrix_eq, hfg (t + _), hfg t,
    Real.exp_zero, one_mul, one_mul, exp_smul_planarTracelessGen_affine_shift hΔ hc hg t, norm_neg]

/-- Constant-`a₁₂` fundamental-matrix specialization of
`periodic_exp_planarCommMatrix_of_affine` for `c ≠ 0`. -/
theorem periodic_planarFundMatrix_of_const {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) {c : ℝ} (hc : c ≠ 0) (t₀ : ℝ)
    (hfg : ∀ t, (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ _ in t₀..t, c) = 0) :
    0 < 2 * Real.pi / (planarOmega α β * |c|) ∧
      Function.Periodic (fun t ↦ planarFundMatrix α β a₁₁ (fun _ ↦ c) t₀ t)
        (2 * Real.pi / (planarOmega α β * |c|)) := by
  have hg : ∀ t, (∫ _ in t₀..t, c) = c * t + (-c * t₀) := fun t ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  obtain ⟨hpos, hper⟩ := periodic_exp_planarCommMatrix_of_affine hΔ hfg hc hg
  refine ⟨hpos, fun t ↦ ?_⟩; dsimp only
  simpa only [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ continuous_const t₀]
    using hper t

/-- Constant-`a₁₂` fundamental-matrix specialization of
`periodic_norm_exp_planarCommMatrix_of_affine` for `c ≠ 0`. -/
theorem periodic_norm_planarFundMatrix_of_const {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) {c : ℝ} (hc : c ≠ 0) (t₀ : ℝ)
    (hfg : ∀ t, (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ _ in t₀..t, c) = 0) :
    0 < Real.pi / (planarOmega α β * |c|) ∧
      Function.Periodic (fun t ↦ ‖planarFundMatrix α β a₁₁ (fun _ ↦ c) t₀ t‖)
        (Real.pi / (planarOmega α β * |c|)) := by
  have hg : ∀ t, (∫ _ in t₀..t, c) = c * t + (-c * t₀) := fun t ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  obtain ⟨hpos, hper⟩ := periodic_norm_exp_planarCommMatrix_of_affine hΔ hfg hc hg
  refine ⟨hpos, fun t ↦ ?_⟩; dsimp only
  simpa only [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ continuous_const t₀]
    using hper t

private lemma exists_biperiodic_of_periodic_traceless {α β : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg_cont : Continuous g) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hfg : Function.Periodic (fun t ↦ f t + β / 2 * g t) T₁)
    (hper₂ : Function.Periodic (fun s ↦ ‖NormedSpace.exp (g s • planarTracelessGen α β)‖) T₂) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T₁ ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T₁ = (n : ℝ) * T₂ → 0 < (m : ℝ) * T₁ ∧
        Function.Periodic (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
          ((m : ℝ) * T₁)) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (f p.1 + β / 2 * g p.1) * ‖NormedSpace.exp (g p.2 • planarTracelessGen α β)‖
  have hsmul : Continuous fun p : ℝ × ℝ ↦ g p.2 • planarTracelessGen α β :=
    (hg_cont.comp continuous_snd).smul continuous_const
  have hexp_cont : Continuous fun p : ℝ × ℝ ↦ NormedSpace.exp (g p.2 • planarTracelessGen α β) :=
    continuous_iff_continuousAt.2 fun p ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt.comp hsmul.continuousAt
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp
      ((hf.comp continuous_fst).add (continuous_const.mul (hg_cont.comp continuous_fst)))).mul
      (continuous_norm.comp hexp_cont)
  have hF₁ : ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁ := fun _ s₁ ↦ by
    have h := hfg s₁; dsimp only at h; dsimp only [F]; rw [h]
  have hF₂ : ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂ := fun _ s₂ ↦ by
    have h := hper₂ s₂; dsimp only at h; dsimp only [F]; rw [h]
  have hdiag : ∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t) :=
    fun t ↦ norm_exp_planarCommMatrix_eq α β (f t) (g t)
  refine ⟨F, hF_cont, ⟨hT₁, hF₁⟩, ⟨hT₂, hF₂⟩, hdiag, fun m n hm _ hcomm ↦ ⟨by positivity, ?_⟩⟩
  intro t; dsimp only
  rw [hdiag (t + (m : ℝ) * T₁), hdiag t, periodic_add_nat_mul (hF₁ _) m t, hcomm,
    periodic_add_nat_mul (hF₂ t) n t]

/-- Two-frequency quasiperiodicity for periodic `g`: when `4 * α + β ^ 2 < 0`, `f, g` are
continuous, `f + (β / 2) g` is `T₁`-periodic (`0 < T₁`), and `g` is `T₂`-periodic (`0 < T₂`),
there exists a continuous `(T₁, T₂)`-biperiodic `F : ℝ × ℝ → ℝ` restricting along the diagonal to
`‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t)` (and periodic when `T₁, T₂` are
commensurable). -/
theorem exists_biperiodic_norm_exp_planarCommMatrix_of_periodic {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg_cont : Continuous g) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) (hfg : Function.Periodic (fun t ↦ f t + β / 2 * g t) T₁)
    (hg : Function.Periodic g T₂) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T₁ ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T₁ = (n : ℝ) * T₂ → 0 < (m : ℝ) * T₁ ∧
        Function.Periodic (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
          ((m : ℝ) * T₁)) :=
  exists_biperiodic_of_periodic_traceless hf hg_cont hT₁ hT₂ hfg fun s ↦ by
    dsimp only
    rw [exp_smul_planarTracelessGen_of_neg hΔ, exp_smul_planarTracelessGen_of_neg hΔ, hg s]

/-- Two-frequency quasiperiodicity for affine `g`: when `4 * α + β ^ 2 < 0`, `f` is continuous,
`f + (β / 2) g` is `T₁`-periodic (`0 < T₁`), and `g(t) = c * t + d` (`c ≠ 0`), setting
`T₂ = π / (planarOmega α β * |c|) > 0` yields a continuous `(T₁, T₂)`-biperiodic `F : ℝ × ℝ → ℝ`
with `‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t)`. -/
theorem exists_biperiodic_norm_exp_planarCommMatrix_of_affine {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {f g : ℝ → ℝ} (hf : Continuous f) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (hfg : Function.Periodic (fun t ↦ f t + β / 2 * g t) T₁) {c d : ℝ} (hc : c ≠ 0)
    (hg : ∀ t, g t = c * t + d) :
    let T₂ := Real.pi / (planarOmega α β * |c|)
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T₁ ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T₁ = (n : ℝ) * T₂ → 0 < (m : ℝ) * T₁ ∧
        Function.Periodic (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
          ((m : ℝ) * T₁)) := by
  have hω : 0 < planarOmega α β := (planarOmega_pos_iff α β).2 hΔ
  have hc_abs : 0 < |c| := abs_pos.2 hc; have hg_cont : Continuous g := by
    rw [funext hg]; exact (continuous_const.mul continuous_id).add continuous_const
  exact exists_biperiodic_of_periodic_traceless hf hg_cont hT₁ (by positivity) hfg fun s ↦ by
    dsimp only; rw [exp_smul_planarTracelessGen_affine_shift hΔ hc hg s, norm_neg]

/-- Fundamental-matrix specialization of
`exists_biperiodic_norm_exp_planarCommMatrix_of_periodic`. -/
theorem exists_biperiodic_norm_planarFundMatrix_of_periodic {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hfg : Function.Periodic (fun t ↦ (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ s in t₀..t, a₁₂ s)) T₁)
    (hg : Function.Periodic (fun t ↦ ∫ s in t₀..t, a₁₂ s) T₂) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T₁ ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T₁ = (n : ℝ) * T₂ → 0 < (m : ℝ) * T₁ ∧
        Function.Periodic (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) ((m : ℝ) * T₁)) := by
  simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀]
  exact exists_biperiodic_norm_exp_planarCommMatrix_of_periodic hΔ
    (intervalIntegral.continuous_primitive (fun a b ↦ ha₁₁.intervalIntegrable a b) t₀)
    (intervalIntegral.continuous_primitive (fun a b ↦ ha₁₂.intervalIntegrable a b) t₀)
    hT₁ hT₂ hfg hg

/-- Constant-`a₁₂` fundamental-matrix specialization of
`exists_biperiodic_norm_exp_planarCommMatrix_of_affine` for `c ≠ 0`. -/
theorem exists_biperiodic_norm_planarFundMatrix_of_const {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) {c : ℝ} (hc : c ≠ 0) (t₀ : ℝ) {T₁ : ℝ} (hT₁ : 0 < T₁)
    (hfg : Function.Periodic (fun t ↦ (∫ s in t₀..t, a₁₁ s) + β / 2 * (∫ _ in t₀..t, c)) T₁) :
    let T₂ := Real.pi / (planarOmega α β * |c|)
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T₁ ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T₁) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖planarFundMatrix α β a₁₁ (fun _ ↦ c) t₀ t‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T₁ = (n : ℝ) * T₂ → 0 < (m : ℝ) * T₁ ∧
        Function.Periodic (fun t ↦ ‖planarFundMatrix α β a₁₁ (fun _ ↦ c) t₀ t‖)
          ((m : ℝ) * T₁)) := by
  have hg : ∀ t, (∫ _ in t₀..t, c) = c * t + (-c * t₀) := fun t ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ continuous_const t₀]
  exact exists_biperiodic_norm_exp_planarCommMatrix_of_affine hΔ
    (intervalIntegral.continuous_primitive (fun a b ↦ ha₁₁.intervalIntegrable a b) t₀) hT₁ hfg hc hg

/-- Two-frequency quasiperiodicity for general `T`-periodic coefficients `a₁₁, a₁₂`: when
`4 * α + β ^ 2 < 0`, `a₁₁, a₁₂` are continuous and `T`-periodic (`0 < T`),
`∫_0^T a₁₁ + (β / 2) ∫_0^T a₁₂ = 0`, and `c := (1 / T) * ∫_0^T a₁₂ ≠ 0`, setting
`T₂ = π / (planarOmega α β * |c|) > 0` yields a continuous `(T, T₂)`-biperiodic `F : ℝ × ℝ → ℝ`
satisfying `‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ = F (t, t)` for all `t` (and `m * T`-periodic
when `m * T = n * T₂`). -/
theorem exists_biperiodic_norm_planarFundMatrix_of_periodic_coeff {α β : ℝ} (hΔ : 4 * α + β ^ 2 < 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ) {T : ℝ}
    (hT : 0 < T) (hper₁₁ : Function.Periodic a₁₁ T) (hper₁₂ : Function.Periodic a₁₂ T)
    (havg : (∫ s in 0..T, a₁₁ s) + β / 2 * (∫ s in 0..T, a₁₂ s) = 0)
    (hc : (1 / T) * ∫ s in 0..T, a₁₂ s ≠ 0) :
    let c := (1 / T) * ∫ s in 0..T, a₁₂ s
    let T₂ := Real.pi / (planarOmega α β * |c|)
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (0 < T ∧ ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T) ∧
      (0 < T₂ ∧ ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) T₂) ∧
      (∀ t, ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ = F (t, t)) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → (m : ℝ) * T = (n : ℝ) * T₂ → 0 < (m : ℝ) * T ∧
        Function.Periodic (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) ((m : ℝ) * T)) := by
  set c := (1 / T) * ∫ s in 0..T, a₁₂ s
  set ω := planarOmega α β
  have hω : 0 < ω := (planarOmega_pos_iff α β).2 hΔ
  have hT₂ : 0 < Real.pi / (ω * |c|) := by positivity
  let f : ℝ → ℝ := fun s₁ ↦ ∫ s in t₀..s₁, a₁₁ s
  let g : ℝ → ℝ := fun s₁ ↦ ∫ s in t₀..s₁, a₁₂ s
  let q : ℝ → ℝ := fun s₁ ↦ g s₁ - c * s₁
  have hf_cont : Continuous f :=
    intervalIntegral.continuous_primitive (fun a b ↦ ha₁₁.intervalIntegrable a b) t₀
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_primitive (fun a b ↦ ha₁₂.intervalIntegrable a b) t₀
  have hq_cont : Continuous q := hg_cont.sub (continuous_const.mul continuous_id)
  have hint₁ (t : ℝ) : f (t + T) = f t + ∫ s in 0..T, a₁₁ s := by
    dsimp only [f]
    rw [hper₁₁.intervalIntegral_add_eq_add t₀ t (fun a b ↦ ha₁₁.intervalIntegrable a b),
      hper₁₁.intervalIntegral_add_eq t₀ 0, zero_add]
  have hint₂ (t : ℝ) : g (t + T) = g t + ∫ s in 0..T, a₁₂ s := by
    dsimp only [g]
    rw [hper₁₂.intervalIntegral_add_eq_add t₀ t (fun a b ↦ ha₁₂.intervalIntegrable a b),
      hper₁₂.intervalIntegral_add_eq t₀ 0, zero_add]
  have hfg_per : Function.Periodic (fun s₁ ↦ f s₁ + β / 2 * g s₁) T := fun s₁ ↦ by
    dsimp only
    rw [hint₁ s₁, hint₂ s₁]
    linear_combination havg
  have hcT : c * T = ∫ s in 0..T, a₁₂ s := by
    dsimp only [c]
    field_simp [hT.ne']
  have hq_per : Function.Periodic q T := fun s₁ ↦ by
    dsimp only [q]
    rw [hint₂ s₁, mul_add, hcT]
    ring
  let F : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (f p.1 + β / 2 * g p.1) *
      ‖Real.cos (ω * (c * p.2 + q p.1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sin (ω * (c * p.2 + q p.1)) / ω) • planarTracelessGen α β‖
  have harg_cont : Continuous fun p : ℝ × ℝ ↦ ω * (c * p.2 + q p.1) :=
    continuous_const.mul ((continuous_const.mul continuous_snd).add (hq_cont.comp continuous_fst))
  have hmat_cont : Continuous fun p : ℝ × ℝ ↦
      Real.cos (ω * (c * p.2 + q p.1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sin (ω * (c * p.2 + q p.1)) / ω) • planarTracelessGen α β :=
    ((Real.continuous_cos.comp harg_cont).smul continuous_const).add
      (((Real.continuous_sin.comp harg_cont).div_const ω).smul continuous_const)
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp
      ((hf_cont.comp continuous_fst).add (continuous_const.mul (hg_cont.comp continuous_fst)))).mul
      (continuous_norm.comp hmat_cont)
  have hF₁ : ∀ s₂, Function.Periodic (fun s₁ ↦ F (s₁, s₂)) T := fun s₂ s₁ ↦ by
    have h1 := hfg_per s₁
    have h2 := hq_per s₁
    dsimp only [F] at *
    rw [h1, h2]
  have hF₂ : ∀ s₁, Function.Periodic (fun s₂ ↦ F (s₁, s₂)) (Real.pi / (ω * |c|)) := fun s₁ s₂ ↦ by
    dsimp only [F]
    set θ := ω * (c * s₂ + q s₁)
    have hshift :
        (ω * (c * (s₂ + Real.pi / (ω * |c|)) + q s₁) = θ - Real.pi) ∨
          (ω * (c * (s₂ + Real.pi / (ω * |c|)) + q s₁) = θ + Real.pi) := by
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · left; dsimp only [θ]; rw [abs_of_neg hc_neg]; field_simp [hω.ne', hc]; ring
      · right; dsimp only [θ]; rw [abs_of_pos hc_pos]; field_simp [hω.ne', hc]; ring
    have hneg_mat :
        Real.cos (ω * (c * (s₂ + Real.pi / (ω * |c|)) + q s₁)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (Real.sin (ω * (c * (s₂ + Real.pi / (ω * |c|)) + q s₁)) / ω) •
              planarTracelessGen α β =
          -(Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (Real.sin θ / ω) • planarTracelessGen α β) := by
      rcases hshift with hsub | hadd
      · have hcos : Real.cos (θ - Real.pi) = -Real.cos θ := by
          rw [← neg_neg (Real.cos (θ - Real.pi)), ← Real.cos_add_pi]; ring_nf
        have hsin : Real.sin (θ - Real.pi) = -Real.sin θ := by
          rw [← neg_neg (Real.sin (θ - Real.pi)), ← Real.sin_add_pi]; ring_nf
        rw [hsub, hcos, hsin, neg_smul, neg_div, neg_smul, neg_add]
      · rw [hadd, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_div, neg_smul, neg_add]
    rw [hneg_mat, norm_neg]
  have hdiag (t : ℝ) : ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ = F (t, t) := by
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t,
      exp_planarCommMatrix_of_neg hΔ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hcg : c * t + q t = g t := by dsimp only [q]; ring
    dsimp only [F, f, g, ω]
    rw [hcg]
  refine ⟨F, hF_cont, ⟨hT, hF₁⟩, ⟨hT₂, hF₂⟩, hdiag, fun m n hm _ hcomm ↦ ⟨by positivity, ?_⟩⟩
  intro t
  dsimp only
  rw [hdiag (t + (m : ℝ) * T), hdiag t, periodic_add_nat_mul (hF₁ _) m t, hcomm,
    periodic_add_nat_mul (hF₂ t) n t]

end EllipticRegime

section ParabolicRegime

/-- Parabolic global boundedness: when `4 * α + β ^ 2 = 0` and both `f` and `g` are uniformly
bounded, `‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖` is uniformly bounded. -/
theorem exists_norm_exp_planarCommMatrix_le_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {f g : ℝ → ℝ} (hf : ∃ M₁, ∀ t, |f t| ≤ M₁) (hg : ∃ M₂, ∀ t, |g t| ≤ M₂) :
    ∃ C, ∀ t, ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ ≤ C := by
  obtain ⟨M₁, hM₁⟩ := hf; obtain ⟨M₂, hM₂⟩ := hg
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg (g 0)).trans (hM₂ 0)
  refine ⟨Real.exp (M₁ + |β / 2| * M₂) * (1 + M₂ * ‖planarTracelessGen α β‖), fun t ↦ ?_⟩
  have hft : f t ≤ M₁ := (le_abs_self _).trans (hM₁ t)
  have hgt : β / 2 * g t ≤ |β / 2| * M₂ := (le_abs_self _).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hM₂ t) (abs_nonneg _)))
  exact (norm_exp_planarCommMatrix_le_of_eq_zero hΔ (f t) (g t)).trans
    (mul_le_mul (Real.exp_le_exp.2 (by linarith))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hM₂ t) (norm_nonneg _)))
      (by positivity) (Real.exp_pos _).le)

/-- Fundamental-matrix specialization of `exists_norm_exp_planarCommMatrix_le_of_eq_zero`. -/
theorem exists_norm_planarFundMatrix_le_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : ∃ M₁, ∀ t, |∫ s in t₀..t, a₁₁ s| ≤ M₁) (hg : ∃ M₂, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M₂) :
    ∃ C, ∀ t, ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖ ≤ C := by
  simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀]
  exact exists_norm_exp_planarCommMatrix_le_of_eq_zero hΔ hf hg

/-- When `4 * α + β ^ 2 = 0`, `f(t) → 0`, and `g(t) → 0` as `t → +∞`,
`NormedSpace.exp (planarCommMatrix α β (f t) (g t)) → 1`, its distance to `1` converges to `0`,
and its operator norm converges to `1`. -/
theorem tendsto_exp_planarCommMatrix_nhds_one_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {f g : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop (𝓝 0))
    (hg : Filter.Tendsto g Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t))) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t)) - 1‖)
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
        Filter.atTop (𝓝 1) := by
  have hexp : Filter.Tendsto (fun t ↦ NormedSpace.exp (planarCommMatrix α β (f t) (g t)))
      Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun t ↦ f t + β / 2 * g t) Filter.atTop (𝓝 0) := by
      simpa using hf.add (hg.const_mul (β / 2))
    have hfg : Filter.Tendsto (fun t ↦ Real.exp (f t + β / 2 * g t)) Filter.atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp h0
    have hmat : Filter.Tendsto (fun t ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        g t • planarTracelessGen α β) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hg.smul_const (planarTracelessGen α β))
    have hsmul := hfg.smul hmat; rw [one_smul] at hsmul
    exact hsmul.congr fun t ↦ by
      rw [exp_planarCommMatrix_eq_exp_smul_exp, exp_smul_planarTracelessGen_of_eq_zero hΔ]
  exact ⟨hexp, tendsto_iff_norm_sub_tendsto_zero.1 hexp, by simpa only [norm_one] using hexp.norm⟩

/-- Fundamental-matrix specialization of `tendsto_exp_planarCommMatrix_nhds_one_of_eq_zero`. -/
theorem tendsto_planarFundMatrix_nhds_one_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop (𝓝 0))
    (hg : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₂ s) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ planarFundMatrix α β a₁₁ a₁₂ t₀ t) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t - 1‖) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop (𝓝 1) := by
  simp_rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀]
  exact tendsto_exp_planarCommMatrix_nhds_one_of_eq_zero hΔ hf hg

/-- When `4 * α + β ^ 2 = 0`, `f(t) → +∞`, and `g` is uniformly bounded,
`‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ → +∞` as `t → +∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_atTop_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {f g : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (hg : ∃ M, ∀ t, |g t| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop Filter.atTop :=
  tendsto_atTop_of_exp_le_norm hf hg fun t ↦
    exp_le_norm_exp_planarCommMatrix_of_eq_zero hΔ (f t) (g t)

/-- Fundamental-matrix specialization of `tendsto_norm_exp_planarCommMatrix_atTop_of_eq_zero`.
-/
theorem tendsto_norm_planarFundMatrix_atTop_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atTop)
    (hg : ∃ M, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop Filter.atTop :=
  (tendsto_norm_exp_planarCommMatrix_atTop_of_eq_zero hΔ hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

/-- When `4 * α + 0 ^ 2 = 0` (`α = 0, β = 0`) and `f(t) → +∞`,
`‖NormedSpace.exp (planarCommMatrix α 0 (f t) (g t))‖ → +∞` for arbitrary `g : ℝ → ℝ`. -/
theorem tendsto_norm_exp_planarCommMatrix_zero_atTop {α : ℝ} (hΔ : 4 * α + (0 : ℝ) ^ 2 = 0)
    {f : ℝ → ℝ} (g : ℝ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α 0 (f t) (g t))‖)
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun t ↦ by simpa using exp_le_norm_exp_planarCommMatrix_of_eq_zero hΔ (f t) (g t))
    (Real.tendsto_exp_atTop.comp hf)

/-- Fundamental-matrix specialization of `tendsto_norm_exp_planarCommMatrix_zero_atTop`. -/
theorem tendsto_norm_planarFundMatrix_zero_atTop {α : ℝ} (hΔ : 4 * α + (0 : ℝ) ^ 2 = 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α 0 a₁₁ a₁₂ t₀ t‖) Filter.atTop Filter.atTop :=
  (tendsto_norm_exp_planarCommMatrix_zero_atTop hΔ _ hf).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α 0 ha₁₁ ha₁₂ t₀ t).symm

/-- When `4 * α + β ^ 2 = 0`, `f(t) → -∞`, and `g` is uniformly bounded,
`‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖ → 0` as `t → +∞`. -/
theorem tendsto_norm_exp_planarCommMatrix_nhds_zero_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {f g : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atBot) (hg : ∃ M, ∀ t, |g t| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖NormedSpace.exp (planarCommMatrix α β (f t) (g t))‖)
      Filter.atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg; have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  refine tendsto_nhds_zero_of_le_exp_mul β hf hM
    (by positivity : 0 ≤ 1 + M * ‖planarTracelessGen α β‖) (fun _ ↦ norm_nonneg _) fun t ↦
    (norm_exp_planarCommMatrix_le_of_eq_zero hΔ (f t) (g t)).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))) (Real.exp_pos _).le)

/-- Fundamental-matrix specialization of
`tendsto_norm_exp_planarCommMatrix_nhds_zero_of_eq_zero`. -/
theorem tendsto_norm_planarFundMatrix_nhds_zero_of_eq_zero {α β : ℝ} (hΔ : 4 * α + β ^ 2 = 0)
    {a₁₁ a₁₂ : ℝ → ℝ} (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ : ℝ)
    (hf : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, a₁₁ s) Filter.atTop Filter.atBot)
    (hg : ∃ M, ∀ t, |∫ s in t₀..t, a₁₂ s| ≤ M) :
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix α β a₁₁ a₁₂ t₀ t‖) Filter.atTop (𝓝 0) :=
  (tendsto_norm_exp_planarCommMatrix_nhds_zero_of_eq_zero hΔ hf hg).congr fun t ↦
    congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous α β ha₁₁ ha₁₂ t₀ t).symm

end ParabolicRegime

section VariationOfParameters

/-- Invertible state-vector change of variables `y(t) = Φ(t)⁻¹ *ᵥ x(t) ↔ x(t) = Φ(t) *ᵥ y(t)` for
`planarFundMatrix`. -/
theorem planarFundMatrix_inv_mulVec_iff {α β : ℝ} {a₁₁ a₁₂ : ℝ → ℝ} {t₀ t : ℝ}
    {x y : ℝ → Fin 2 → ℝ} : y t = (planarFundMatrix α β a₁₁ a₁₂ t₀ t)⁻¹ *ᵥ x t ↔
      x t = planarFundMatrix α β a₁₁ a₁₂ t₀ t *ᵥ y t := by
  constructor <;> intro h <;> rw [h, planarFundMatrix_inv, Matrix.mulVec_mulVec] <;> simp

/-- Action of `(planarFundMatrix α β a₁₁ a₁₂ 0 0)⁻¹` on an initial vector `x₀`. -/
theorem planarFundMatrix_zero_inv_mulVec_eq (α β : ℝ) (a₁₁ a₁₂ : ℝ → ℝ) (x₀ : Fin 2 → ℝ) :
    (planarFundMatrix α β a₁₁ a₁₂ 0 0)⁻¹ *ᵥ x₀ = x₀ := by simp

/-- Initial-value equivalence `x 0 = x₀ ↔ y 0 = (planarFundMatrix α β a₁₁ a₁₂ 0 0)⁻¹ *ᵥ x₀` under
`∀ t, x t = planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t`. -/
theorem planarFundMatrix_initial_iff {α β : ℝ} {a₁₁ a₁₂ : ℝ → ℝ} {x y : ℝ → Fin 2 → ℝ}
    (hxy : ∀ t, x t = planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t) (x₀ : Fin 2 → ℝ) :
    x 0 = x₀ ↔ y 0 = (planarFundMatrix α β a₁₁ a₁₂ 0 0)⁻¹ *ᵥ x₀ := by
  rw [planarFundMatrix_zero_inv_mulVec_eq, hxy 0, planarFundMatrix_self, Matrix.one_mulVec]

/-- Matrix differential equation `(Φ(t)⁻¹)' = -(Φ(t)⁻¹ * A(t))` satisfied by
`planarFundMatrixInv`. -/
theorem hasDerivAt_planarFundMatrixInv (α β : ℝ) {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (t₀ t : ℝ) :
    HasDerivAt (planarFundMatrixInv α β a₁₁ a₁₂ t₀)
      (-(planarFundMatrixInv α β a₁₁ a₁₂ t₀ t * planarCommMatrix α β (a₁₁ t) (a₁₂ t))) t := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ planarCommMatrix α β (a₁₁ s) (a₁₂ s)
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := matrixPrimitive A t₀
  have hcomm : Commute (A t) (D t) := commute_planarCommMatrix_matrixPrimitive α β
    (ha₁₁.intervalIntegrable t₀ t) (ha₁₂.intervalIntegrable t₀ t)
  have hDneg : HasDerivAt (fun s ↦ -D s) (-A t) t :=
    (hasDerivAt_matrixPrimitive (continuous_planarCommMatrix α β ha₁₁ ha₁₂) t₀ t).neg
  have hexp_comm : -A t * NormedSpace.exp (-D t) = -(NormedSpace.exp (-D t) * A t) := by
    rw [neg_mul, ((hcomm.neg_right).exp_right).symm]
  have hd := (hasDerivAt_exp_of_commute (D := fun s ↦ -D s) (A := fun s ↦ -A s)
    hDneg hcomm.neg_left.neg_right).congr_deriv hexp_comm
  rw [funext (planarFundMatrixInv_def α β a₁₁ a₁₂ t₀)]; exact hd

/-- Variation-of-parameters differential equivalence: for continuous `a₁₁, a₁₂`, arbitrary
perturbation `B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)`, and `∀ t, x t = Φ(t) *ᵥ y t`, `x` solves
`x'(t) = A(t) *ᵥ x(t) + B (x t) t` on `ℝ` if and only if `y` solves
`y'(t) = Φ(t)⁻¹ *ᵥ B (Φ(t) *ᵥ y(t)) t` on `ℝ`. -/
theorem hasDerivAt_planarFundMatrix_mulVec_add_iff {α β : ℝ} {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    {x y : ℝ → Fin 2 → ℝ} (hxy : ∀ t, x t = planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t) :
    (∀ t, HasDerivAt x (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ x t + B (x t) t) t) ↔
      (∀ t, HasDerivAt y ((planarFundMatrix α β a₁₁ a₁₂ 0 t)⁻¹ *ᵥ
        B (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t) t) t) := by
  constructor
  · intro hx t
    have hy_eq : y = fun s ↦ planarFundMatrixInv α β a₁₁ a₁₂ 0 s *ᵥ x s := by
      ext s i; have hy_s := (planarFundMatrix_inv_mulVec_iff (x := x) (y := y)).2 (hxy s)
      rw [planarFundMatrix_inv] at hy_s; exact congrFun hy_s i
    have hd := (hasDerivAt_mulVec (hasDerivAt_planarFundMatrixInv α β ha₁₁ ha₁₂ 0 t) (hx t)
      ).congr_deriv (by
        rw [Matrix.neg_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, neg_add_cancel_left,
          ← planarFundMatrix_inv, hxy t])
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hy_eq))
  · intro hy t
    have hd := hasDerivAt_mulVec (hasDerivAt_planarFundMatrix α β ha₁₁ ha₁₂ 0 t) (hy t)
    rw [funext hxy]; exact hd.congr_deriv (by
      rw [Matrix.mulVec_mulVec, planarFundMatrix_inv, Matrix.mulVec_mulVec,
        planarFundMatrix_mul_planarFundMatrixInv, Matrix.one_mulVec])

/-- Full Cauchy-problem equivalence between `x'(t) = A(t) *ᵥ x(t) + B (x t) t`, `x 0 = x₀` and
`y'(t) = Φ(t)⁻¹ *ᵥ B (Φ(t) *ᵥ y(t)) t`, `y 0 = Φ(0)⁻¹ *ᵥ x₀` under `x(t) = Φ(t) *ᵥ y(t)`. -/
theorem planarFundMatrix_cauchy_mulVec_add_iff {α β : ℝ} {a₁₁ a₁₂ : ℝ → ℝ}
    (ha₁₁ : Continuous a₁₁) (ha₁₂ : Continuous a₁₂) (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ))
    {x y : ℝ → Fin 2 → ℝ} (hxy : ∀ t, x t = planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t)
    (x₀ : Fin 2 → ℝ) :
    (x 0 = x₀ ∧ ∀ t, HasDerivAt x (planarCommMatrix α β (a₁₁ t) (a₁₂ t) *ᵥ x t + B (x t) t) t) ↔
    (y 0 = (planarFundMatrix α β a₁₁ a₁₂ 0 0)⁻¹ *ᵥ x₀ ∧
      ∀ t, HasDerivAt y ((planarFundMatrix α β a₁₁ a₁₂ 0 t)⁻¹ *ᵥ
        B (planarFundMatrix α β a₁₁ a₁₂ 0 t *ᵥ y t) t) t) :=
  and_congr (planarFundMatrix_initial_iff hxy x₀)
    (hasDerivAt_planarFundMatrix_mulVec_add_iff ha₁₁ ha₁₂ B hxy)

end VariationOfParameters

section Erratum2Witnesses

/-- For `α = -2, β = 0` (`4 * α + β ^ 2 = -8 < 0`, `planarOmega (-2) 0 = √2`) with entire
real-analytic `a₁₁(t) = 0` and `a₁₂(t) = (π / (2 √2)) exp(-t)`, `f(t) + (β / 2) g(t) = 0` is both
identically zero and `T`-periodic for every `T > 0`, yet `‖Φ(0)‖ = 1` and `‖Φ(t)‖ → √2`, excluding
both periodicity for every `P > 0` and arbitrarily large `ε`-almost-periods. -/
theorem erratum2_imaginary_not_periodic_counterexample :
    let a₁₁ : ℝ → ℝ := fun _ ↦ 0
    let a₁₂ : ℝ → ℝ := fun t ↦ (Real.pi / (2 * Real.sqrt 2)) * Real.exp (-t)
    (4 * (-2 : ℝ) + 0 ^ 2 < 0 ∧ planarOmega (-2) 0 = Real.sqrt 2) ∧
    (AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ) ∧
    ((∀ t, (∫ s in 0..t, a₁₁ s) + (0 : ℝ) / 2 * (∫ s in 0..t, a₁₂ s) = 0) ∧ ∀ T : ℝ, 0 < T →
      Function.Periodic (fun t ↦ (∫ s in 0..t, a₁₁ s) + (0 : ℝ) / 2 * (∫ s in 0..t, a₁₂ s)) T) ∧
    ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 0‖ = 1 ∧
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 t‖)
      Filter.atTop (𝓝 (Real.sqrt 2)) ∧
    (∀ P : ℝ, 0 < P → ¬ Function.Periodic (fun t ↦ ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 t‖) P) ∧
    ∃ ε > 0, ∀ᶠ τ in Filter.atTop, ε <
      |‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 (0 + τ)‖ - ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 0‖| := by
  intro a₁₁ a₁₂
  have hΔ : 4 * (-2 : ℝ) + 0 ^ 2 < 0 := by norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hω : planarOmega (-2) 0 = Real.sqrt 2 := by
    rw [planarOmega_def, show (-(4 * (-2 : ℝ) + 0 ^ 2)) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have ha₁₂_an : AnalyticOnNhd ℝ a₁₂ Set.univ :=
    analyticOnNhd_const.mul analyticOnNhd_id.neg.rexp
  have hf_eq : ∀ t, ∫ s in 0..t, a₁₁ s = 0 := fun t ↦ by simp [a₁₁]
  have hg_eq : ∀ t, ∫ s in 0..t, a₁₂ s =
      (Real.pi / (2 * Real.sqrt 2)) * (1 - Real.exp (-t)) := fun t ↦ by
    have hd : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-s)) s := fun s _ ↦
      ((Real.hasDerivAt_exp (-s)).scomp s (hasDerivAt_id s).neg).neg.congr_deriv (by simp)
    dsimp only [a₁₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]
    simp only [neg_zero, Real.exp_zero]; ring
  have hg_lim : Filter.Tendsto (fun t ↦ ∫ s in 0..t, a₁₂ s)
      Filter.atTop (𝓝 (Real.pi / (2 * Real.sqrt 2))) := by
    simp_rw [hg_eq]
    have h1 : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    simpa only [mul_one] using h1.const_mul (Real.pi / (2 * Real.sqrt 2))
  have hnorm_at0 : ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 0‖ = 1 := by simp
  have hnorm_lim : Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 t‖)
      Filter.atTop (𝓝 (Real.sqrt 2)) := by
    let g_inf := Real.pi / (2 * Real.sqrt 2)
    have hM_cont : Continuous fun v : ℝ ↦ planarCommMatrix (-2 : ℝ) 0 0 v :=
      continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          planarCommMatrix_apply, ↓reduceIte, one_ne_zero] <;> fun_prop
    have hM_lim : Filter.Tendsto
        (fun t ↦ planarCommMatrix (-2) 0 (∫ s in 0..t, a₁₁ s) (∫ s in 0..t, a₁₂ s))
        Filter.atTop (𝓝 (planarCommMatrix (-2) 0 0 g_inf)) :=
      ((hM_cont.tendsto g_inf).comp hg_lim).congr fun t ↦ by simp [hf_eq]
    have hexp_lim : Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 t‖)
        Filter.atTop (𝓝 ‖NormedSpace.exp (planarCommMatrix (-2) 0 0 g_inf)‖) :=
      (((NormedSpace.exp_analytic (𝕂 := ℝ) _).continuousAt.tendsto.comp hM_lim).norm).congr
        fun t ↦ congrArg norm (planarFundMatrix_eq_exp_planarCommMatrix_of_continuous (-2) 0
          continuous_const ha₁₂_an.continuous 0 t).symm
    have harg : planarOmega (-2) 0 * g_inf = Real.pi / 2 := by
      dsimp [g_inf]; rw [hω]; field_simp [hsqrt2_ne]
    have hval : ‖NormedSpace.exp (planarCommMatrix (-2) 0 0 g_inf)‖ = Real.sqrt 2 := by
      rw [exp_planarCommMatrix_of_neg hΔ, harg, hω, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [zero_div, zero_mul, add_zero, Real.exp_zero, zero_smul, zero_add, one_smul]
      rw [norm_fin_two_eq]
      simp only [Fin.isValue, Matrix.smul_apply, planarTracelessGen_apply, ↓reduceIte, one_ne_zero,
        smul_eq_mul, neg_zero, zero_div, mul_zero, abs_zero, zero_add, add_zero, mul_one,
        abs_of_pos (one_div_pos.2 hsqrt2_pos)]
      have hneg : 1 / Real.sqrt 2 * -2 = -Real.sqrt 2 := mul_right_cancel₀ hsqrt2_ne (by
        rw [show 1 / Real.sqrt 2 * -2 * Real.sqrt 2 = -2 by field_simp [hsqrt2_ne],
          neg_mul, Real.mul_self_sqrt (by norm_num)])
      rw [hneg, abs_neg, abs_of_pos hsqrt2_pos, max_eq_right]
      exact (div_le_iff₀ hsqrt2_pos).2 (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num)
    rwa [hval] at hexp_lim
  have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  refine ⟨⟨hΔ, hω⟩, ⟨analyticOnNhd_const, ha₁₂_an⟩, ⟨fun t ↦ by simp [hf_eq],
    fun T _ t ↦ by simp [hf_eq]⟩, hnorm_at0, hnorm_lim, fun P hP ↦ ?_, ?_⟩
  · refine not_periodic_of_tendsto_atTop_ne hP hnorm_lim (hnorm_at0.symm ▸ fun h1eq ↦ ?_)
    linarith
  · refine ⟨(Real.sqrt 2 - 1) / 2, by linarith, ?_⟩
    filter_upwards [hnorm_lim.eventually (lt_mem_nhds (show (1 + Real.sqrt 2) / 2 < Real.sqrt 2 by
      linarith))] with τ hτ
    rw [zero_add, hnorm_at0]
    exact (show (Real.sqrt 2 - 1) / 2 < ‖planarFundMatrix (-2) 0 a₁₁ a₁₂ 0 τ‖ - 1 by
      linarith).trans_le (le_abs_self _)

/-- For `α = -1, β = 2` (`4 * α + β ^ 2 = 0`) and entire real-analytic
`a₁₁(t) = a₁₂(t) = (1 - t) exp(-t)`, both primitives equal `t exp(-t) → 0`, yet `‖Φ(t)‖ → 1` and
does not converge to `0`. -/
theorem erratum2_zero_gamma_limit_counterexample :
    let a₁₁ : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (-t)
    let a₁₂ : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (-t)
    4 * (-1 : ℝ) + 2 ^ 2 = 0 ∧ (AnalyticOnNhd ℝ a₁₁ Set.univ ∧ AnalyticOnNhd ℝ a₁₂ Set.univ ∧
      a₁₁ ≠ 0) ∧ ((∀ t, ∫ s in 0..t, a₁₁ s = t * Real.exp (-t)) ∧
      ∀ t, ∫ s in 0..t, a₁₂ s = t * Real.exp (-t)) ∧
    (Filter.Tendsto (fun t ↦ ∫ s in 0..t, a₁₁ s) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ ∫ s in 0..t, a₁₂ s) Filter.atTop (𝓝 0)) ∧
    Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 a₁₁ a₁₂ 0 t‖) Filter.atTop (𝓝 1) ∧
    ¬ Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 a₁₁ a₁₂ 0 t‖) Filter.atTop (𝓝 0) := by
  intro a₁₁ a₁₂; have hΔ : 4 * (-1 : ℝ) + 2 ^ 2 = 0 := by norm_num
  have han : AnalyticOnNhd ℝ a₁₁ Set.univ :=
    (analyticOnNhd_const.sub analyticOnNhd_id).mul analyticOnNhd_id.neg.rexp
  have hne : a₁₁ ≠ 0 := fun h0 ↦ by simpa [a₁₁] using congrFun h0 0
  have hint : ∀ t, ∫ s in 0..t, a₁₁ s = t * Real.exp (-t) := fun t ↦ by
    have hd : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun u ↦ u * Real.exp (-u)) ((1 - s) * Real.exp (-s)) s := fun s _ ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv (by simp)
      exact ((hasDerivAt_id s).mul hexp).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (han.continuous.intervalIntegrable 0 t)]
    simp
  have hlim : Filter.Tendsto (fun t ↦ ∫ s in 0..t, a₁₁ s) Filter.atTop (𝓝 0) := by
    simp_rw [hint]; simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hnorm1 :=
    (tendsto_planarFundMatrix_nhds_one_of_eq_zero hΔ han.continuous han.continuous 0 hlim hlim).2.2
  exact ⟨hΔ, ⟨han, han, hne⟩, ⟨hint, hint⟩, ⟨hlim, hlim⟩, hnorm1,
    fun hnorm0 ↦ one_ne_zero (tendsto_nhds_unique hnorm1 hnorm0)⟩

/-- For `α = -1, β = 2` (`4 * α + β ^ 2 = 0`), constant real-analytic `a₁₁ = 1, a₁₂ = -2` gives
`f(t) → +∞` with `‖Φ(t)‖ → 0`, while constant real-analytic `a₁₁ = -1, a₁₂ = 2` gives `f(t) → -∞`
with `‖Φ(t)‖ → +∞`. -/
theorem erratum2_zero_gamma_unbounded_g_counterexamples :
    4 * (-1 : ℝ) + 2 ^ 2 = 0 ∧ (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (-2 : ℝ)) Set.univ ∧
      Filter.Tendsto (fun t : ℝ ↦ ∫ _ in 0..t, (1 : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ 1) (fun _ ↦ -2) 0 t‖)
        Filter.atTop (𝓝 0) ∧
      ¬ Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ 1) (fun _ ↦ -2) 0 t‖)
        Filter.atTop Filter.atTop) ∧
    (AnalyticOnNhd ℝ (fun _ : ℝ ↦ (-1 : ℝ)) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (2 : ℝ)) Set.univ ∧
      Filter.Tendsto (fun t : ℝ ↦ ∫ _ in 0..t, (-1 : ℝ)) Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ -1) (fun _ ↦ 2) 0 t‖)
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ -1) (fun _ ↦ 2) 0 t‖)
        Filter.atTop (𝓝 0)) := by
  have hΔ : 4 * (-1 : ℝ) + 2 ^ 2 = 0 := by norm_num
  have hf1 : Filter.Tendsto (fun t : ℝ ↦ ∫ _ in 0..t, (1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.congr fun t ↦ by simp
  have hdecay : Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ 1) (fun _ ↦ -2) 0 t‖)
      Filter.atTop (𝓝 0) := by
    let Knorm := ‖planarTracelessGen (-1 : ℝ) 2‖
    have ht : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-t)) Filter.atTop (𝓝 0) := by
      simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hmaj : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) + 2 * Knorm * (t * Real.exp (-t)))
        Filter.atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.add (ht.const_mul (2 * Knorm))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht0 ↦ ?_)
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous (-1) 2
      continuous_const continuous_const 0 t]
    refine (norm_exp_planarCommMatrix_le_of_eq_zero hΔ _ _).trans ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    rw [show t + (2 : ℝ) / 2 * (t * -2) = -t by ring,
      show |t * (-2 : ℝ)| = 2 * t by rw [abs_mul, abs_of_nonneg ht0]; norm_num; ring]
    exact le_of_eq (by dsimp [Knorm]; ring)
  have hf2 : Filter.Tendsto (fun t : ℝ ↦ ∫ _ in 0..t, (-1 : ℝ)) Filter.atTop Filter.atBot := by
    simpa using Filter.tendsto_neg_atTop_atBot
  have hgrow : Filter.Tendsto (fun t ↦ ‖planarFundMatrix (-1) 2 (fun _ ↦ -1) (fun _ ↦ 2) 0 t‖)
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono (fun t ↦ by
    rw [planarFundMatrix_eq_exp_planarCommMatrix_of_continuous (-1) 2
      continuous_const continuous_const 0 t]
    refine (le_of_eq ?_).trans (exp_le_norm_exp_planarCommMatrix_of_eq_zero hΔ _ _)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact congrArg Real.exp (by ring)) Real.tendsto_exp_atTop
  exact ⟨hΔ, ⟨analyticOnNhd_const, analyticOnNhd_const, hf1, hdecay,
    not_tendsto_nhds_zero_and_atTop hdecay⟩, ⟨analyticOnNhd_const, analyticOnNhd_const, hf2, hgrow,
    fun h0 ↦ not_tendsto_nhds_zero_and_atTop h0 hgrow⟩⟩

end Erratum2Witnesses

end Papers.arxiv_2410_08630

end
