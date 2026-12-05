module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.Defs
public import Papers.arxiv_2403_09356.MatrixDecomp
public import Papers.arxiv_2403_09356.Mollification
public import Papers.arxiv_2403_09356.Params

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2403_09356.ConvexIntegrationProp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Section 3 Preparation: Extension, Parameter Choice, and Pre-Iteration

Provides the global smooth regularization and elliptic `C^{0,\beta}` extension
(`smooth_reg_and_extension`), exponential parameter choice (`exists_params_thm1`), pre-iteration
to deficit `δ_1` (`pre_iter_prop1`), and `C^{1,\alpha}` limit helper (`c1alpha_limit_from_bounds`)
supporting `thm1` in `Papers.«arxiv-2403.09356».ConvexIntegrationThm`.

## Main declarations

* `Papers.«arxiv-2403.09356».smooth_reg_and_extension`: Step 2 extension of `A` and smoothing of
  `(v^b, w^b)`.
* `Papers.«arxiv-2403.09356».exists_params_thm1`: parameter selection `(a, b)` for `thm1`.
* `Papers.«arxiv-2403.09356».pre_iter_prop1`: pre-iteration reaching stage-zero deficit `δ_1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 3, Steps 2–4
(`lines 476–820`).

-/

public section

noncomputable section

namespace Papers.arxiv_2403_09356


open MeasureTheory Metric Set Filter
open scoped ContDiff Laplacian Matrix NNReal Topology

/-- Entrywise quadratic-form bound `|⟨ξ, M ξ⟩| ≤ n^2 B ‖ξ‖^2`. -/
lemma abs_dotProduct_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) (ξ : EuclideanSpace ℝ (Fin n)) :
    |dotProduct ξ (M *ᵥ ξ)| ≤ (n : ℝ) ^ 2 * B * ‖ξ‖ ^ 2 := by
  have hc : ∀ i : Fin n, |ξ i| ≤ ‖ξ‖ := fun i ↦ by simpa using PiLp.norm_apply_le ξ i
  calc |dotProduct ξ (M *ᵥ ξ)|
      = |∑ i, ∑ j, ξ i * (M i j * ξ j)| := by simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |ξ i * (M i j * ξ j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, B * ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (hc i) (mul_le_mul (hM i j) (hc j) (abs_nonneg _) hB)
            (by positivity) (norm_nonneg _)).trans_eq (by ring)
    _ = (n : ℝ) ^ 2 * B * ‖ξ‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Triangle inequality for `C^1` bounds of `(v, w)` via `(v - g_v, w - g_w)` and `(g_v, g_w)`. -/
lemma pair_c1_tri {n : ℕ} {v d_v g_v : EuclideanSpace ℝ (Fin n) → ℝ}
    {w d_w g_w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {A B C : ℝ}
    (hv_eq : ∀ y, v y - g_v y = d_v y) (hw_eq : ∀ y, w y - g_w y = d_w y)
    (hdv : ContDiff ℝ 1 d_v) (hdw : ContDiff ℝ 1 d_w)
    (hgv : ContDiff ℝ 1 g_v) (hgw : ContDiff ℝ 1 g_w)
    (hA : |d_v x| ≤ A ∧ ‖fderiv ℝ d_v x‖ ≤ A ∧ ‖d_w x‖ ≤ A ∧ ‖fderiv ℝ d_w x‖ ≤ A)
    (hB : |g_v x| ≤ B ∧ ‖fderiv ℝ g_v x‖ ≤ B ∧ ‖g_w x‖ ≤ B ∧ ‖fderiv ℝ g_w x‖ ≤ B)
    (hC : A + B ≤ C) :
    |v x| ≤ C ∧ ‖fderiv ℝ v x‖ ≤ C ∧ ‖w x‖ ≤ C ∧ ‖fderiv ℝ w x‖ ≤ C := by
  have hv : v = d_v + g_v := funext fun y ↦ eq_add_of_sub_eq (hv_eq y)
  have hw : w = d_w + g_w := funext fun y ↦ eq_add_of_sub_eq (hw_eq y)
  rw [hv, hw, Pi.add_apply, Pi.add_apply,
    fderiv_add (hdv.differentiable one_ne_zero x) (hgv.differentiable one_ne_zero x),
    fderiv_add (hdw.differentiable one_ne_zero x) (hgw.differentiable one_ne_zero x)]
  exact ⟨(abs_add_le _ _).trans ((add_le_add hA.1 hB.1).trans hC),
    (norm_add_le _ _).trans ((add_le_add hA.2.1 hB.2.1).trans hC),
    (norm_add_le _ _).trans ((add_le_add hA.2.2.1 hB.2.2.1).trans hC),
    (norm_add_le _ _).trans ((add_le_add hA.2.2.2 hB.2.2.2).trans hC)⟩

private lemma holderWith_blend {n : ℕ} {ψ f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Cψ Kf Kg : ℝ≥0} {Mf Mg : ℝ} {β : ℝ≥0} (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
    (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hψ : HolderWith Cψ β ψ) (hf_bdd : ∀ x, |f x| ≤ Mf)
    (hf : HolderWith Kf β f) (hg_bdd : ∀ x, |g x| ≤ Mg) (hg : HolderWith Kg β g) :
    HolderWith (Cψ * Mf.toNNReal + Kf + Cψ * Mg.toNNReal + Kg) β
      (fun x ↦ ψ x * f x + (1 - ψ x) * g x) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have hψy : |ψ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hψ01 y).1], (hψ01 y).2⟩
  have h1ψy : |1 - ψ y| ≤ 1 := abs_le.mpr ⟨by linarith [(hψ01 y).2], by linarith [(hψ01 y).1]⟩
  have h1 := mul_le_mul (by simpa [Real.dist_eq] using hψ.dist_le x y) (hf_bdd x) (abs_nonneg _)
    (by positivity)
  have h2 := mul_le_mul hψy (by simpa [Real.dist_eq] using hf.dist_le x y)
    (abs_nonneg _) zero_le_one
  have h3 := mul_le_mul (by simpa [Real.dist_eq] using hψ.dist_le x y) (hg_bdd x) (abs_nonneg _)
    (by positivity)
  have h4 := mul_le_mul h1ψy (by simpa [Real.dist_eq] using hg.dist_le x y)
    (abs_nonneg _) zero_le_one
  rw [Real.dist_eq, show ψ x * f x + (1 - ψ x) * g x - (ψ y * f y + (1 - ψ y) * g y) =
      ((ψ x - ψ y) * f x + ψ y * (f x - f y)) +
      ((-(ψ x - ψ y)) * g x + (1 - ψ y) * (g x - g y)) by ring]
  have t1 := abs_add_le ((ψ x - ψ y) * f x) (ψ y * (f x - f y))
  have t2 := abs_add_le ((-(ψ x - ψ y)) * g x) ((1 - ψ y) * (g x - g y))
  simp only [abs_mul, abs_neg] at t1 t2
  have htri := (abs_add_le _ _).trans (add_le_add t1 t2)
  calc _ ≤ ((Cψ : ℝ) * Mf + Kf + Cψ * Mg + Kg) * dist x y ^ (β : ℝ) := by linarith
    _ = ↑(Cψ * Mf.toNNReal + Kf + Cψ * Mg.toNNReal + Kg) * dist x y ^ (β : ℝ) := by
        simp [Real.coe_toNNReal _ hMf0, Real.coe_toNNReal _ hMg0]

/-- Pointwise mollification error from local oscillation on `closedBall x l`. -/
lemma abs_mollifyScalar_sub_le_of_osc {n : ℕ} {l η : ℝ} (hl : 0 < l)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ y ∈ Metric.closedBall x l, |g y - g x| ≤ η) : |mollifyScalar l g x - g x| ≤ η := by
  have hφ_c := (MeasureTheory.contDiff_normalizedRadialBump (n := 0)
    (E := EuclideanSpace ℝ (Fin n))).continuous
  rw [mollifyScalar_apply, ← MeasureTheory.radialMollification_const_of_integral_eq_one hl
    MeasureTheory.integral_normalizedRadialBump (g x) x, ← MeasureTheory.radialMollification_sub
    hl hφ_c (fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm)
    hg_cont.locallyIntegrable (locallyIntegrable_const _) x, ← mollifyScalar_apply]
  exact abs_mollifyScalar_le hl hg

/-- Global `C^m` derivative bounds for functions constant outside a closed ball. -/
lemma exists_global_d_bounds_of_const {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : ContDiff ℝ m f) {R : ℝ} {c : F}
    (hf_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, f x = c) :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M k := by
  have h1 : ∀ k : Fin (m + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k.1 f x‖ ≤ M := fun k ↦ by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      (R + 1)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).continuousOn
    refine ⟨max 0 (max M₀ ‖c‖), le_max_left _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)
    · exact (by simpa using hM₀ x hx : ‖iteratedFDeriv ℝ k.1 f x‖ ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hev : f =ᶠ[𝓝 x] fun _ ↦ c := Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy ↦
        hf_out y fun h ↦ hy (Metric.closedBall_subset_closedBall (by linarith) h)
      rw [(hev.iteratedFDeriv ℝ k.1).eq_of_nhds]
      rcases eq_or_ne k.1 0 with hk0 | hk0
      · rw [hk0, norm_iteratedFDeriv_zero]; exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [iteratedFDeriv_const_of_ne hk0]; simp
  choose M hM0 hMb using h1
  refine ⟨fun k ↦ if hk : k ≤ m then M ⟨k, Nat.lt_succ_of_le hk⟩ else 0,
    fun k ↦ by dsimp only; split_ifs with hk; exacts [hM0 _, le_rfl],
    fun k hk x ↦ by simpa [hk] using hMb ⟨k, Nat.lt_succ_of_le hk⟩ x⟩

/-- Uniform `C^{1,\alpha}` convergence from stagewise `C^0`, `C^1`, and `C^2` bounds. -/
lemma c1alpha_limit_from_bounds {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {a b c K : ℝ} (ha1 : 1 < a) (hb1 : 1 < b) (hK : 0 < K) (hc : 1 / 2 < c)
    (hsum1 : Summable fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ))
    (hsum2 : Summable fun q : ℕ ↦
      K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ (α : ℝ))
    {u : ℕ → EuclideanSpace ℝ (Fin n) → F} (hu_cd : ∀ q, ContDiff ℝ 2 (u q))
    (hu0_bnd : ∀ x, ‖u 0 x‖ ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ (u 0) x‖ ≤ Real.sqrt K / 2)
    (hu_d2 : ∀ q x, ‖iteratedFDeriv ℝ 2 (u q) x‖ ≤ K * (deltaSeq a b q) ^ (1 / 2 : ℝ) *
      lambdaSeq a b c q)
    (hu_step : ∀ q x, ‖u (q + 1) x - u q x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ∧
      ‖fderiv ℝ (fun y ↦ u (q + 1) y - u q y) x‖ ≤ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) :
    ∃ u_lim : EuclideanSpace ℝ (Fin n) → F,
      ContinuousOn u_lim (closure Ω) ∧ ContDiffOn ℝ 1 u_lim Ω ∧
      TendstoUniformlyOn (fun q ↦ fderiv ℝ (u q)) (fderiv ℝ u_lim) atTop Ω ∧
      (∀ x ∈ closure Ω, ‖u_lim x - u 0 x‖ ≤ ∑' q, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ∧
      (∃ M, ∀ x ∈ Ω, ‖u_lim x‖ ≤ M ∧ ‖fderiv ℝ u_lim x‖ ≤ M) ∧
      (∃ Kh : ℝ≥0, HolderOnWith Kh α (fderiv ℝ u_lim) Ω) := by
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let Hseq : ℕ → ℝ := fun q ↦ (2 * (K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ))) ^ (1 - (α : ℝ)) *
    (2 * K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1)) ^ (α : ℝ)
  have hLip2 : ∀ (g : EuclideanSpace ℝ (Fin n) → F) (M : ℝ), 0 ≤ M → ContDiff ℝ 2 g →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M) → LipschitzOnWith M.toNNReal (fderiv ℝ g) Ω :=
    fun g M _ hg hbg ↦ (lipschitzWith_of_nnNorm_fderiv_le
      ((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm,
        ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.norm_map]
      exact (hbg x).trans (Real.le_coe_toNNReal M)).lipschitzOnWith
  have hH_sum : Summable Hseq := Summable.of_nonneg_of_le
    (fun q ↦ by
      dsimp [Hseq]; have := deltaSeq_pos ha0 b (q + 1); have := lambdaSeq_pos ha0 b c (q + 1)
      positivity)
    (fun q ↦ by
      dsimp only [Hseq]
      have hds := Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le (1 / 2 : ℝ)
      have hlam := (lambdaSeq_pos ha0 b c (q + 1)).le
      rw [show 2 * (K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) =
          2 * K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) by ring, Real.mul_rpow (by positivity) hlam,
        ← mul_assoc, ← Real.rpow_add_of_nonneg (by positivity)
          (sub_nonneg.mpr (by exact_mod_cast hα1))
          α.coe_nonneg, sub_add_cancel, Real.rpow_one]
      ring_nf; exact le_rfl) (hsum2.mul_left 2)
  have hH : ∀ q, 0 ≤ Hseq q ∧ HolderOnWith (Hseq q).toNNReal α
      (fun x ↦ fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) Ω := fun q ↦ by
    have hfd : (fun x ↦ fderiv ℝ (u (q + 1)) x - fderiv ℝ (u q) x) =
        fderiv ℝ (fun y ↦ u (q + 1) y - u q y) := funext fun x ↦ by
      rw [← fderiv_sub ((hu_cd (q + 1)).differentiable (by simp) x)
        ((hu_cd q).differentiable (by simp) x)]; rfl
    have hds := Real.rpow_nonneg (deltaSeq_pos ha0 b (q + 1)).le (1 / 2 : ℝ)
    have hlam := (lambdaSeq_pos ha0 b c (q + 1)).le
    have hL2 : ∀ x, ‖iteratedFDeriv ℝ 2 (fun y ↦ u (q + 1) y - u q y) x‖ ≤
        2 * K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := fun x ↦ by
      rw [show (fun y ↦ u (q + 1) y - u q y) = u (q + 1) - u q from rfl,
        iteratedFDeriv_sub_apply (hu_cd (q + 1)).contDiffAt (hu_cd q).contDiffAt]
      have hmono : (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q ≤
          (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * lambdaSeq a b c (q + 1) := by
        rw [deltaSeq_apply, deltaSeq_apply, lambdaSeq_apply, lambdaSeq_apply,
          ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0, ← Real.rpow_add ha0]
        exact Real.rpow_le_rpow_of_exponent_le ha1.le (by
          rw [show -(b ^ q) * (1 / 2 : ℝ) + c * b ^ q = (c - 1 / 2) * b ^ q by ring,
            show -(b ^ (q + 1)) * (1 / 2 : ℝ) + c * b ^ (q + 1) = (c - 1 / 2) * b ^ (q + 1) by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1.le (Nat.le_succ q)) (by linarith))
      have := hu_d2 q x; have := hu_d2 (q + 1) x; have := mul_le_mul_of_nonneg_left hmono hK.le
      linarith [norm_sub_le (iteratedFDeriv ℝ 2 (u (q + 1)) x) (iteratedFDeriv ℝ 2 (u q) x)]
    rw [hfd]; exact ⟨by dsimp [Hseq]; positivity, holderOnWith_interpolate_of_lipschitzOnWith
      (mul_nonneg hK.le hds) (mul_nonneg (mul_nonneg (by positivity) hds) hlam) hα1
      (fun x _ ↦ (hu_step q x).2) (hLip2 _ _ (mul_nonneg (mul_nonneg (by positivity) hds) hlam)
        ((hu_cd (q + 1)).sub (hu_cd q)) hL2)⟩
  obtain ⟨u_lim, huc, hucd, -, hdu, hud, hub, huh, -⟩ := exists_c1alpha_limit hΩ
    (fun q ↦ (hu_cd q).continuous.continuousOn) (fun q ↦ (hu_cd q).contDiffOn.of_le one_le_two)
    ⟨Real.sqrt K / 2, fun x _ ↦ hu0_bnd x⟩
    ⟨_, holderOnWith_interpolate_of_lipschitzOnWith (div_nonneg (Real.sqrt_nonneg K) two_pos.le)
      (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _))
        (lambdaSeq_pos ha0 _ _ _).le) hα1 (fun x _ ↦ (hu0_bnd x).2)
      (hLip2 (u 0) _ (mul_nonneg (mul_nonneg hK.le
        (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _)) (lambdaSeq_pos ha0 _ _ _).le)
        (hu_cd 0) (hu_d2 0))⟩
    (fun q ↦ ⟨mul_nonneg hK.le (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _),
      fun x _ ↦ (hu_step q x).1⟩) hsum1
    (fun q ↦ ⟨mul_nonneg hK.le (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _), fun x _ ↦ by
      rw [← fderiv_sub ((hu_cd (q + 1)).differentiable (by simp) x)
        ((hu_cd q).differentiable (by simp) x)]
      exact (hu_step q x).2⟩) hsum1 hH hH_sum
  exact ⟨u_lim, huc, hucd, hdu, hud, hub, huh⟩

/-- Global smooth regularization of `(v^b, w^b)` and elliptic `C^{0,\beta}` extension of `A`. -/
lemma smooth_reg_and_extension {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {vb : EuclideanSpace ℝ (Fin n) → ℝ}
    {wb : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hvb : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 vb U)
    (hwb : ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ContDiffOn ℝ 1 wb U)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : ∀ x ∈ closure Ω, (A x).IsSymm)
    (hA_hol : ∃ K_A : ℝ≥0, ∀ i j, HolderOnWith K_A β (fun x ↦ A x i j) (closure Ω))
    {τbar : ℝ} (hτ : 0 < τbar)
    (hDb : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      τbar * ‖ξ‖ ^ 2 ≤ dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter vb x - symGrad wb x) *ᵥ ξ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v_sm : EuclideanSpace ℝ (Fin n) → ℝ)
      (w_sm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (A_glob : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (K_Ag : ℝ≥0) (R_B M_D : ℝ), 0 < R_B ∧ 0 < M_D ∧ ContDiff ℝ ∞ v_sm ∧ ContDiff ℝ ∞ w_sm ∧
      (∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_B,
        v_sm x = 0 ∧ w_sm x = 0 ∧ A_glob x = (τbar / 4 : ℝ) • 1) ∧
      (∀ x ∈ closure Ω, |v_sm x - vb x| ≤ ε / 4 ∧ ‖w_sm x - wb x‖ ≤ ε / 4) ∧
      (∀ x ∈ closure Ω, A_glob x = A x) ∧ (∀ x, (A_glob x).IsSymm) ∧
      (∀ i j, HolderWith K_Ag β (fun x ↦ A_glob x i j)) ∧
      (∀ x (ξ : EuclideanSpace ℝ (Fin n)), (τbar / 4) * ‖ξ‖ ^ 2 ≤
        dotProduct ξ ((A_glob x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x) *ᵥ ξ) ∧
        dotProduct ξ ((A_glob x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x) *ᵥ ξ) ≤
          M_D * ‖ξ‖ ^ 2) := by
  classical
  rcases hvb with ⟨Uv, hUv_open, hUv_sub, hvb_cd⟩; rcases hwb with ⟨Uw, hUw_open, hUw_sub, hwb_cd⟩
  rcases hA_hol with ⟨K_A, hA_hol⟩
  have hcl_comp := hΩ_bdd.isCompact_closure; have hcl_ne := hΩ_ne.closure
  obtain ⟨R₀, hR₀_sub⟩ := hΩ_bdd.closure.subset_ball 0
  have hR₀_pos : 0 < R₀ := by
    obtain ⟨x, hx⟩ := hcl_ne
    exact (norm_nonneg x).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hR₀_sub hx)
  let U := Uv ∩ Uw ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R₀
  have hU_open : IsOpen U := (hUv_open.inter hUw_open).inter isOpen_ball
  obtain ⟨χ, hχ_cd, -, hχ_one, -, hχ_tsupp⟩ := hcl_comp.exists_contDiff_cutoff hU_open
    fun x hx ↦ ⟨⟨hUv_sub hx, hUw_sub hx⟩, hR₀_sub hx⟩
  let vb₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x • vb x
  let wb₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ x • wb x
  have hvb₁_cd : ContDiff ℝ 1 vb₁ := (hvb_cd.mono fun _ (hx : _ ∈ U) ↦ hx.1.1)
    |>.contDiff_smul_of_tsupport_subset hU_open (hχ_cd.of_le (by simp)).contDiffOn hχ_tsupp
  have hwb₁_cd : ContDiff ℝ 1 wb₁ := (hwb_cd.mono fun _ (hx : _ ∈ U) ↦ hx.1.2)
    |>.contDiff_smul_of_tsupport_subset hU_open (hχ_cd.of_le (by simp)).contDiffOn hχ_tsupp
  have hzero_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀,
      vb₁ x = 0 ∧ wb₁ x = 0 := fun x hx ↦ by
    have h := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hχ_tsupp h).2)
    simp [vb₁, wb₁, h]
  have heq_cl : ∀ x ∈ closure Ω, vb₁ x = vb x ∧ wb₁ x = wb x ∧ fderiv ℝ vb₁ x = fderiv ℝ vb x ∧
      (∀ i : Fin n, fderiv ℝ (fun y ↦ wb₁ y i) x = fderiv ℝ (fun y ↦ wb y i) x) := fun x hx ↦ by
    have hnh := isOpen_interior.mem_nhds (hχ_one hx)
    have hv_ev : vb₁ =ᶠ[𝓝 x] vb := Filter.eventually_of_mem hnh fun y hy ↦ by
      simp [vb₁, show χ y = 1 from interior_subset hy]
    have hw_ev : wb₁ =ᶠ[𝓝 x] wb := Filter.eventually_of_mem hnh fun y hy ↦ by
      simp [wb₁, show χ y = 1 from interior_subset hy]
    exact ⟨hv_ev.eq_of_nhds, hw_ev.eq_of_nhds, hv_ev.fderiv_eq, fun i ↦
      (Filter.EventuallyEq.fun_comp hw_ev (fun u : EuclideanSpace ℝ (Fin n) ↦ u i)).fderiv_eq⟩
  obtain ⟨Mv, -, hMv_glob⟩ :=
    exists_global_d_bounds_of_const hvb₁_cd (fun x hx ↦ (hzero_out x hx).1)
  obtain ⟨Mw, -, hMw_glob⟩ :=
    exists_global_d_bounds_of_const hwb₁_cd (fun x hx ↦ (hzero_out x hx).2)
  let M_d1 := max 1 (max (Mv 1) (Mw 1)); have hM_d1_pos : 0 < M_d1 := by positivity
  let η : ℝ := min 1 (τbar / (8 * (n : ℝ) ^ 2 * (M_d1 + 1))); have hη_pos : 0 < η := by positivity
  obtain ⟨δv, hδv0, hδv⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 (R₀ + 1)).uniformContinuousOn_of_continuous
      (hvb₁_cd.continuous_fderiv one_ne_zero).continuousOn) η hη_pos
  obtain ⟨δw, hδw0, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 (R₀ + 1)).uniformContinuousOn_of_continuous
      (hwb₁_cd.continuous_fderiv one_ne_zero).continuousOn) η hη_pos
  let l₀ : ℝ := min (min 1 (min (δv / 2) (δw / 2))) (ε / (4 * M_d1))
  have hl₀_pos : 0 < l₀ := by positivity
  let v_sm := mollifyScalar l₀ vb₁; let w_sm := mollifyVec l₀ wb₁
  have hv_sm_cd := contDiff_mollifyScalar hl₀_pos hvb₁_cd.continuous.locallyIntegrable
  have hw_sm_cd := contDiff_mollifyVec hl₀_pos hwb₁_cd.continuous.locallyIntegrable
  have hsm_zero_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 1),
      v_sm x = 0 ∧ w_sm x = 0 := fun x hx ↦ by
    have hbo : ∀ y ∈ Metric.closedBall x l₀, y ∉ Metric.closedBall 0 R₀ := fun y hy h0 ↦ hx (by
      rw [Metric.mem_closedBall, dist_zero_right] at h0 ⊢; rw [Metric.mem_closedBall, dist_eq_norm,
        norm_sub_rev] at hy
      linarith [norm_sub_norm_le x y, show l₀ ≤ 1 from (min_le_left _ _).trans (min_le_left _ _)])
    have hmz : ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ y ∉ Metric.closedBall 0 R₀, g y = 0) →
        Continuous g → mollifyScalar l₀ g x = 0 := fun hg hgc ↦ by
      have h := abs_mollifyScalar_sub_le_of_osc hl₀_pos hgc fun y hy ↦ by
        rw [hg y (hbo y hy), hg x (hbo x (Metric.mem_closedBall_self hl₀_pos.le)),
          sub_self, abs_zero]
      rwa [hg x (hbo x (Metric.mem_closedBall_self hl₀_pos.le)), sub_zero, abs_nonpos_iff] at h
    refine ⟨hmz (fun y hy ↦ (hzero_out y hy).1) hvb₁_cd.continuous, ?_⟩
    ext i; rw [mollifyVec_apply]
    exact hmz (fun y hy ↦ congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) (hzero_out y hy).2)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hwb₁_cd.continuous)
  have hsm_close : ∀ x ∈ closure Ω, |v_sm x - vb x| ≤ ε / 4 ∧ ‖w_sm x - wb x‖ ≤ ε / 4 :=
    fun x hx ↦ by
      have hMe : M_d1 * l₀ ≤ ε / 4 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
        hM_d1_pos.le).trans_eq (by field_simp [hM_d1_pos.ne'])
      refine ⟨?_, ?_⟩
      · rw [← (heq_cl x hx).1]
        exact (abs_mollifyScalar_sub_le_of_fderiv hl₀_pos isOpen_univ (subset_univ _)
          hvb₁_cd.contDiffOn
          fun z _ ↦ ((by simpa [norm_iteratedFDeriv_one] using hMv_glob 1 le_rfl z :
            ‖fderiv ℝ vb₁ z‖ ≤ Mv 1).trans (le_max_left _ _)).trans (le_max_right 1 _)).trans hMe
      · rw [← (heq_cl x hx).2.1]
        exact (norm_mollifyVec_sub_le_of_fderiv hl₀_pos isOpen_univ (subset_univ _)
          hwb₁_cd.contDiffOn
          fun z _ ↦ ((by simpa [norm_iteratedFDeriv_one] using hMw_glob 1 le_rfl z :
            ‖fderiv ℝ wb₁ z‖ ≤ Mw 1).trans (le_max_right _ _)).trans (le_max_right 1 _)).trans hMe
  have hDb_sm : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      (τbar / 2) * ‖ξ‖ ^ 2 ≤
        dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x) *ᵥ ξ) :=
    fun x hx ξ ↦ by
      have hmb : ∀ z ∈ Metric.closedBall x l₀, z ∈ Metric.closedBall 0 (R₀ + 1) := fun z hz ↦ by
        have hx_b := Metric.ball_subset_closedBall (hR₀_sub hx)
        rw [Metric.mem_closedBall, dist_zero_right] at hx_b ⊢
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have htr := norm_add_le (z - x) x; rw [sub_add_cancel] at htr
        linarith [show l₀ ≤ 1 from (min_le_left _ _).trans (min_le_left _ _)]
      have hsub_x := hmb x (Metric.mem_closedBall_self hl₀_pos.le)
      have hder : ∀ i : Fin n, |partialDeriv i v_sm x - partialDeriv i vb x| ≤ η ∧ ∀ j : Fin n,
          |fderiv ℝ (fun y ↦ w_sm y j) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun y ↦ wb y j) x (EuclideanSpace.single i 1)| ≤ η := fun i ↦ by
        refine ⟨?_, fun j ↦ ?_⟩
        · rw [partialDeriv_apply, fderiv_mollifyScalar_eq_mollify hl₀_pos isOpen_univ
            (subset_univ _)
              hvb₁_cd.contDiffOn _, partialDeriv_apply, ← (heq_cl x hx).2.2.1]
          refine abs_mollifyScalar_sub_le_of_osc hl₀_pos
            ((hvb₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) fun z hz ↦ ?_
          have hlv : l₀ ≤ δv / 2 :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
          have hd :=
            (hδv z (hmb z hz) x hsub_x ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))).le
          exact ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm
            (fderiv ℝ vb₁ z - fderiv ℝ vb₁ x) _)).trans
            (by simpa [PiLp.norm_single, dist_eq_norm] using hd)
        · have hwj_cd : ContDiff ℝ 1 (fun y ↦ wb₁ y j) :=
            (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hwb₁_cd
          have hfd_w : fderiv ℝ (fun y ↦ w_sm y j) x (EuclideanSpace.single i 1) =
              mollifyScalar l₀ (fun y ↦
                fderiv ℝ (fun z ↦ wb₁ z j) y (EuclideanSpace.single i 1)) x := by
            rw [show (fun y ↦ w_sm y j) = mollifyScalar l₀ (fun y ↦ wb₁ y j) from
              funext fun y ↦ by simp [w_sm]]
            exact fderiv_mollifyScalar_eq_mollify hl₀_pos isOpen_univ (subset_univ _)
              hwj_cd.contDiffOn _
          rw [hfd_w, ← (heq_cl x hx).2.2.2 j]
          refine abs_mollifyScalar_sub_le_of_osc hl₀_pos
            ((hwj_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) fun z hz ↦ ?_
          have hlw : l₀ ≤ δw / 2 :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
          have hd :=
            (hδw z (hmb z hz) x hsub_x ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))).le
          have hfc : ∀ u, fderiv ℝ (fun y ↦ wb₁ y j) u (EuclideanSpace.single i 1) =
              (fderiv ℝ wb₁ u (EuclideanSpace.single i 1)) j := fun u ↦ by
            change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ wb₁) u _ = _
            rw [((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp u
              (hwb₁_cd.differentiable one_ne_zero u).hasFDerivAt).fderiv]; rfl
          rw [hfc z, hfc x]
          have h1 : |((fderiv ℝ wb₁ z - fderiv ℝ wb₁ x) (EuclideanSpace.single i 1)) j| ≤
              ‖(fderiv ℝ wb₁ z - fderiv ℝ wb₁ x) (EuclideanSpace.single i 1)‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
              ((fderiv ℝ wb₁ z - fderiv ℝ wb₁ x) (EuclideanSpace.single i 1)) j
          exact (h1.trans (ContinuousLinearMap.le_opNorm _ _)).trans
            (by simpa [PiLp.norm_single, dist_eq_norm] using hd)
      have hmat : ∀ i j : Fin n, |((1 / 2 : ℝ) • gradOuter v_sm x + symGrad w_sm x -
          ((1 / 2 : ℝ) • gradOuter vb x + symGrad wb x)) i j| ≤
            τbar / (2 * (n : ℝ) ^ 2) := fun i j ↦ by
        have hvb_le : ∀ k, |partialDeriv k vb x| ≤ M_d1 := fun k ↦ by
          rw [partialDeriv_apply, ← (heq_cl x hx).2.2.1]
          have hb1 : ‖fderiv ℝ vb₁ x‖ ≤ M_d1 := ((by
            simpa [norm_iteratedFDeriv_one] using hMv_glob 1 le_rfl x :
            ‖fderiv ℝ vb₁ x‖ ≤ Mv 1).trans (le_max_left _ _)).trans (le_max_right 1 _)
          exact ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)).trans
            (by simpa [PiLp.norm_single] using hb1)
        have hsm_vi : |partialDeriv i v_sm x| ≤ M_d1 + 1 := by
          have h1 := abs_add_le (partialDeriv i v_sm x - partialDeriv i vb x) (partialDeriv i vb x)
          rw [sub_add_cancel] at h1
          linarith [h1, (hder i).1, hvb_le i, show η ≤ 1 from min_le_left _ _]
        have hgo : |(1 / 2 : ℝ) * (partialDeriv i v_sm x * partialDeriv j v_sm x -
            partialDeriv i vb x * partialDeriv j vb x)| ≤ (M_d1 + 1) * η := by
          rw [show partialDeriv i v_sm x * partialDeriv j v_sm x -
              partialDeriv i vb x * partialDeriv j vb x =
            partialDeriv i v_sm x * (partialDeriv j v_sm x - partialDeriv j vb x) +
            (partialDeriv i v_sm x - partialDeriv i vb x) * partialDeriv j vb x by ring, abs_mul,
            abs_of_nonneg (by norm_num)]
          have ha1 : |partialDeriv i v_sm x * (partialDeriv j v_sm x - partialDeriv j vb x)| ≤
              (M_d1 + 1) * η := by
            rw [abs_mul]; exact mul_le_mul hsm_vi (hder j).1 (abs_nonneg _) (by positivity)
          have ha2 : |(partialDeriv i v_sm x - partialDeriv i vb x) * partialDeriv j vb x| ≤
              η * M_d1 := by
            rw [abs_mul]; exact mul_le_mul (hder i).1 (hvb_le j) (abs_nonneg _) hη_pos.le
          have := (abs_add_le _ _).trans (add_le_add ha1 ha2); nlinarith [hη_pos]
        have hsg : |symGrad w_sm x i j - symGrad wb x i j| ≤ η := by
          rw [symGrad_apply, symGrad_apply, show (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * _ = (1 / 2 : ℝ) *
            ((fderiv ℝ (fun y ↦ w_sm y j) x (EuclideanSpace.single i 1) -
              fderiv ℝ (fun y ↦ wb y j) x (EuclideanSpace.single i 1)) +
              (fderiv ℝ (fun y ↦ w_sm y i) x (EuclideanSpace.single j 1) -
              fderiv ℝ (fun y ↦ wb y i) x (EuclideanSpace.single j 1))) by ring,
            abs_mul, abs_of_nonneg (by norm_num)]
          linarith [abs_add_le (fderiv ℝ (fun y ↦ w_sm y j) x (EuclideanSpace.single i 1) -
            fderiv ℝ (fun y ↦ wb y j) x (EuclideanSpace.single i 1)) (fderiv ℝ (fun y ↦ w_sm y i) x
            (EuclideanSpace.single j 1) - fderiv ℝ (fun y ↦ wb y i) x (EuclideanSpace.single j 1)),
            (hder i).2 j, (hder j).2 i]
        have hη_le : (M_d1 + 2) * η ≤ τbar / (2 * (n : ℝ) ^ 2) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          calc (M_d1 + 2) * η ≤ (2 * (M_d1 + 1)) * (τbar / (8 * (n : ℝ) ^ 2 * (M_d1 + 1))) :=
                mul_le_mul (by linarith) (min_le_right _ _) hη_pos.le (by positivity)
            _ = τbar / (4 * (n : ℝ) ^ 2) := by field_simp [hn0, hM_d1_pos.ne']; ring
            _ ≤ τbar / (2 * (n : ℝ) ^ 2) := by gcongr; norm_num
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          gradOuter_apply]
        rw [show (1 / 2 : ℝ) * (partialDeriv i v_sm x * partialDeriv j v_sm x) +
            symGrad w_sm x i j -
          ((1 / 2 : ℝ) * (partialDeriv i vb x * partialDeriv j vb x) + symGrad wb x i j) =
          (1 / 2 : ℝ) * (partialDeriv i v_sm x * partialDeriv j v_sm x -
            partialDeriv i vb x * partialDeriv j vb x) +
            (symGrad w_sm x i j - symGrad wb x i j) by ring]
        exact ((abs_add_le _ _).trans (add_le_add hgo hsg)).trans (by linarith)
      have hquad : |dotProduct ξ (((1 / 2 : ℝ) • gradOuter v_sm x + symGrad w_sm x -
          ((1 / 2 : ℝ) • gradOuter vb x + symGrad wb x)) *ᵥ ξ)| ≤ (τbar / 2) * ‖ξ‖ ^ 2 :=
        (abs_dotProduct_mulVec_le _ (by positivity) hmat ξ).trans_eq
          (by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            field_simp [hn0])
      have hsp : dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x) *ᵥ ξ) =
          dotProduct ξ ((A x - (1 / 2 : ℝ) • gradOuter vb x - symGrad wb x) *ᵥ ξ) - dotProduct ξ
          (((1 / 2 : ℝ) • gradOuter v_sm x + symGrad w_sm x - ((1 / 2 : ℝ) • gradOuter vb x +
            symGrad wb x)) *ᵥ ξ) := by
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]; ring
      rw [hsp]; linarith [hDb x hx ξ, (abs_le.mp hquad).2]
  obtain ⟨M_A0, hM_A0⟩ := hcl_comp.exists_bound_of_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ (hA_hol i j).continuousOn hβ0)
  let M_A := max 0 M_A0
  have hA_bdd : ∀ x ∈ closure Ω, ∀ i j, |A x i j| ≤ M_A := fun x hx i j ↦ by
    have h2 := (norm_le_pi_norm (toEntryFun (A x) i) j).trans (norm_le_pi_norm (toEntryFun (A x)) i)
    rw [toEntryFun_apply, Real.norm_eq_abs] at h2
    exact (h2.trans (hM_A0 x hx)).trans (le_max_right 0 M_A0)
  obtain ⟨A_ext, hA_ext_eq, hA_ext_symm, hA_ext_bdd, hA_ext_hol⟩ :=
    exists_global_holder_symm_extension hcl_ne hβ0 hβ1 (le_max_left 0 M_A0) hA_symm hA_bdd hA_hol
  let H : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦
    (1 / 2 : ℝ) * (partialDeriv i v_sm x * partialDeriv j v_sm x) + symGrad w_sm x i j
  let D_raw : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ A_ext x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x
  have hH_cd : ∀ i j, ContDiff ℝ 1 (H i j) := fun i j ↦ by
    rw [show H i j = fun x ↦ (1 / 2 : ℝ) * (partialDeriv i v_sm x * partialDeriv j v_sm x) +
        (1 / 2 : ℝ) * (partialDeriv i (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ w_sm) x +
          partialDeriv j (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ w_sm) x) from
      funext fun x ↦ by simp [H, symGrad_apply, partialDeriv_apply]; rfl]
    exact (contDiff_const.mul ((contDiff_partialDeriv (hv_sm_cd.of_le (by simp)) i).mul
      (contDiff_partialDeriv (hv_sm_cd.of_le (by simp)) j))).add
      (contDiff_const.mul ((contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (hw_sm_cd.of_le (by simp))) i).add (contDiff_partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hw_sm_cd.of_le (by simp))) j)))
  have hD_raw_cont : Continuous (fun x ↦ toEntryFun (D_raw x)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
    rw [show (fun x ↦ toEntryFun (D_raw x) i j) = fun x ↦ A_ext x i j - H i j x from
      funext fun x ↦ by simp [D_raw, H, gradOuter_apply]; ring]
    exact ((hA_ext_hol i j).continuous hβ0).sub (hH_cd i j).continuous
  obtain ⟨δ_W, hδ_W_pos, hδ_W⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 (R₀ + 1)).uniformContinuousOn_of_continuous hD_raw_cont.continuousOn)
    (τbar / (4 * (n : ℝ) ^ 2)) (by positivity)
  let r_W := min (1 / 2 : ℝ) δ_W; have hr_W_pos : 0 < r_W := by positivity
  let W := Metric.thickening r_W (closure Ω)
  have hW_sub : W ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 1) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hyb := Metric.ball_subset_closedBall (hR₀_sub hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hyb ⊢; rw [dist_eq_norm] at hxy
    have htr := norm_add_le (x - y) y; rw [sub_add_cancel] at htr
    linarith [min_le_left (1 / 2 : ℝ) δ_W]
  have hD_raw_W : ∀ x ∈ W, ∀ ξ : EuclideanSpace ℝ (Fin n),
      (τbar / 4) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (D_raw x *ᵥ ξ) := fun x hx ξ ↦ by
    obtain ⟨x₀, hx₀, hxx₀⟩ := Metric.mem_thickening_iff.mp hx
    have hD_diff := hδ_W x (hW_sub hx) x₀ (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall (hR₀_sub hx₀))) (hxx₀.trans_le (min_le_right _ _))
    have hentry : ∀ i j, |(D_raw x - D_raw x₀) i j| ≤ τbar / (4 * (n : ℝ) ^ 2) := fun i j ↦ by
      have hi := norm_le_pi_norm (toEntryFun (D_raw x) - toEntryFun (D_raw x₀)) i
      have hj := norm_le_pi_norm ((toEntryFun (D_raw x) - toEntryFun (D_raw x₀)) i) j
      simpa [toEntryFun_apply, Real.norm_eq_abs, dist_eq_norm] using (hj.trans hi).trans hD_diff.le
    have hquad : |dotProduct ξ ((D_raw x - D_raw x₀) *ᵥ ξ)| ≤ (τbar / 4) * ‖ξ‖ ^ 2 :=
      (abs_dotProduct_mulVec_le (D_raw x - D_raw x₀) (by positivity) hentry ξ).trans_eq
        (by have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0])
    have hbase : (τbar / 2) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (D_raw x₀ *ᵥ ξ) := by
      simpa [D_raw, hA_ext_eq x₀ hx₀] using hDb_sm x₀ hx₀ ξ
    rw [show dotProduct ξ (D_raw x *ᵥ ξ) =
      dotProduct ξ (D_raw x₀ *ᵥ ξ) + dotProduct ξ ((D_raw x - D_raw x₀) *ᵥ ξ) by
      simp [Matrix.sub_mulVec, dotProduct_sub]]; linarith [(abs_le.mp hquad).1]
  obtain ⟨ψ_W, hψ_W_cd, hψ_W_rng, hψ_W_one, hψ_W_cpt, hψ_W_tsupp⟩ :=
    hcl_comp.exists_contDiff_cutoff Metric.isOpen_thickening
      (Metric.self_subset_thickening hr_W_pos _)
  have hψ_W_01 : ∀ x, 0 ≤ ψ_W x ∧ ψ_W x ≤ 1 := fun x ↦ hψ_W_rng (mem_range_self x)
  let A_glob : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ ψ_W x • A_ext x +
    (1 - ψ_W x) • ((τbar / 4 : ℝ) • 1 + (1 / 2 : ℝ) • gradOuter v_sm x + symGrad w_sm x)
  have hsm_out_ev : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 2),
      v_sm =ᶠ[𝓝 x] 0 ∧ w_sm =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    have hnb : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 1))ᶜ ∈ 𝓝 x :=
      isClosed_closedBall.isOpen_compl.mem_nhds fun h ↦
        hx (Metric.closedBall_subset_closedBall (by linarith) h)
    exact ⟨Filter.eventually_of_mem hnb fun y hy ↦ (hsm_zero_out y hy).1,
      Filter.eventually_of_mem hnb fun y hy ↦ (hsm_zero_out y hy).2⟩
  have hA_glob_out : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 2),
      v_sm x = 0 ∧ w_sm x = 0 ∧ A_glob x = (τbar / 4 : ℝ) • 1 := fun x hx ↦ by
    obtain ⟨hv_ev, hw_ev⟩ := hsm_out_ev x hx
    have hgo : gradOuter v_sm x = 0 := by rw [gradOuter_congr_nhds hv_ev]; ext i j; simp
    have hsg : symGrad w_sm x = 0 := by rw [symGrad_congr_nhds hw_ev]; ext i j; simp
    have hψ0 : ψ_W x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.closedBall_subset_closedBall (by linarith) (hW_sub (hψ_W_tsupp h)))
    exact ⟨hv_ev.eq_of_nhds, hw_ev.eq_of_nhds, by simp [A_glob, hψ0, hgo, hsg]⟩
  have hH_props : ∀ i j, ∃ C_H : ℝ≥0, HolderWith C_H β (H i j) ∧ ∀ x, |H i j x| ≤ C_H :=
      fun i j ↦ by
    have hsupp : HasCompactSupport (H i j) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₀ + 2)) fun x hx ↦ by
        by_contra hnot; obtain ⟨hv_ev, hw_ev⟩ := hsm_out_ev x hnot
        have hv0 : fderiv ℝ v_sm x = 0 := by rw [hv_ev.fderiv_eq]; simp
        have hw0 : ∀ k, fderiv ℝ (fun y ↦ w_sm y k) x = 0 := fun k ↦ by
          have hk : (fun y ↦ w_sm y k) =ᶠ[𝓝 x] 0 := hw_ev.mono fun y hy ↦ by simp [hy]
          rw [hk.fderiv_eq]; simp
        exact hx (by simp [H, partialDeriv_apply, symGrad_apply, hv0, hw0])
    simpa [Real.norm_eq_abs] using
      (hH_cd i j).exists_holderWith_and_norm_le_of_hasCompactSupport hsupp hβ1
  choose C_H hCH_hol hCH_bdd using hH_props
  obtain ⟨Cψ, hCψ_hol, -⟩ :=
    (hψ_W_cd.of_le (by simp)).exists_holderWith_and_norm_le_of_hasCompactSupport hψ_W_cpt hβ1
  let K_H : ℝ≥0 := Finset.univ.sup fun p : Fin n × Fin n ↦ C_H p.1 p.2
  have hKH_le : ∀ i j, C_H i j ≤ K_H := fun i j ↦
    Finset.le_sup (f := fun p : Fin n × Fin n ↦ C_H p.1 p.2) (Finset.mem_univ (i, j))
  let K_Ag := Cψ * M_A.toNNReal + K_A + Cψ * (τbar / 4 + K_H).toNNReal + K_H
  have hA_glob_hol : ∀ i j, HolderWith K_Ag β (fun x ↦ A_glob x i j) := fun i j ↦ by
    let Gij : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (τbar / 4 : ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j + H i j x
    have hG_hol : HolderWith K_H β Gij := fun x y ↦ by
      have h1 : dist (Gij x) (Gij y) = dist (H i j x) (H i j y) := by simp [Gij, Real.dist_eq]
      rw [edist_dist, h1, ← edist_dist]
      exact (hCH_hol i j x y).trans
        (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (hKH_le i j))
        (by positivity))
    have hG_bdd : ∀ x, |Gij x| ≤ τbar / 4 + K_H := fun x ↦ by
      have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      have h2 := (hCH_bdd i j x).trans (NNReal.coe_le_coe.mpr (hKH_le i j))
      calc |Gij x| ≤ |(τbar / 4 : ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j| + |H i j x| :=
          abs_add_le _ _
        _ ≤ τbar / 4 * 1 + K_H :=
          add_le_add (by rw [abs_mul, abs_of_pos (by positivity)]; gcongr) h2
        _ = τbar / 4 + K_H := by ring
    have heq_f : (fun x ↦ ψ_W x * A_ext x i j + (1 - ψ_W x) * Gij x) = fun x ↦ A_glob x i j := by
      ext x
      simp only [A_glob, Gij, H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        gradOuter_apply]
      ring
    simpa only [heq_f, K_Ag, add_assoc] using holderWith_blend (le_max_left 0 M_A0) (by positivity)
      hψ_W_01 hCψ_hol (fun x ↦ hA_ext_bdd x i j) (hA_ext_hol i j) hG_bdd hG_hol
  let B0 := M_A + (K_H : ℝ); have hB0_nn : 0 ≤ B0 := add_nonneg (le_max_left 0 M_A0) K_H.coe_nonneg
  let M_D := max (τbar / 4 + 1) ((n : ℝ) ^ 2 * B0 + τbar / 4)
  refine ⟨v_sm, w_sm, A_glob, K_Ag, R₀ + 2, M_D, by linarith, by positivity, hv_sm_cd, hw_sm_cd,
    hA_glob_out, hsm_close, fun x hx ↦ by
      have hψ1 : ψ_W x = 1 := interior_subset (hψ_W_one hx)
      simp [A_glob, hψ1, hA_ext_eq x hx],
    fun x ↦ ((hA_ext_symm x).smul _).add ((((Matrix.isSymm_one.smul _).add
      ((gradOuter_isSymm v_sm x).smul _)).add (symGrad_isSymm w_sm x)).smul _), hA_glob_hol,
      fun x ξ ↦ ?_⟩
  have hDeq : A_glob x - (1 / 2 : ℝ) • gradOuter v_sm x - symGrad w_sm x =
      ψ_W x • D_raw x + (1 - ψ_W x) • ((τbar / 4 : ℝ) • 1) := by
    dsimp only [A_glob, D_raw]; ext i j; simp; ring
  rw [hDeq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_smul,
    show dotProduct ξ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ) =
      ‖ξ‖ ^ 2 by rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq],
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hDraw_bnd : ∀ i j, |D_raw x i j| ≤ B0 := fun i j ↦ by
    rw [show D_raw x i j = A_ext x i j - H i j x by simp [D_raw, H, gradOuter_apply]; ring]
    exact (abs_sub _ _).trans (add_le_add (hA_ext_bdd x i j)
      ((hCH_bdd i j x).trans (NNReal.coe_le_coe.mpr (hKH_le i j))))
  have hlow : (τbar / 4) * ‖ξ‖ ^ 2 ≤
      ψ_W x * dotProduct ξ (D_raw x *ᵥ ξ) + (1 - ψ_W x) * ((τbar / 4) * ‖ξ‖ ^ 2) := by
    by_cases hxW : x ∈ W
    · nlinarith [hD_raw_W x hxW ξ, hψ_W_01 x]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hxW (hψ_W_tsupp h)]
  have hraw_up := (abs_le.mp (abs_dotProduct_mulVec_le (D_raw x) hB0_nn hDraw_bnd ξ)).2
  have h1 : ψ_W x * dotProduct ξ (D_raw x *ᵥ ξ) ≤ ((n : ℝ) ^ 2 * B0) * ‖ξ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hraw_up (hψ_W_01 x).1).trans
      (mul_le_of_le_one_left (by positivity) (hψ_W_01 x).2)
  have h2 : (1 - ψ_W x) * ((τbar / 4) * ‖ξ‖ ^ 2) ≤ (τbar / 4) * ‖ξ‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (by linarith [hψ_W_01 x])
  have hle : ((n : ℝ) ^ 2 * B0 + τbar / 4) ≤ M_D := le_max_right _ _
  refine ⟨hlow, ?_⟩; nlinarith [sq_nonneg ‖ξ‖]

private lemma mul_rpow_le_rpow_of_le {a B e1 e2 : ℝ} (ha : 0 < a) (hB : B ≤ a ^ (e2 - e1)) :
    B * a ^ e1 ≤ a ^ e2 :=
  (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg ha.le _)).trans_eq
    (by rw [← Real.rpow_add ha, sub_add_cancel])

private lemma one_le_rpow_neg_of_pos_of_le_one {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ht : 0 ≤ t) :
    1 ≤ r ^ (-t) := by
  rw [Real.rpow_neg hr0.le, inv_eq_one_div, one_le_div (Real.rpow_pos_of_pos hr0 t)]
  exact Real.rpow_le_one hr0.le hr1 ht

private lemma stepFreq_one_ge_of_ratio {Nstar : ℕ} (hN : 0 < Nstar) {σ C_l mu0 lam1 : ℝ}
    (hσ0 : 0 < σ) (hCl0 : 0 < C_l) (hmu0 : 0 < mu0) (hlam1 : 0 < lam1)
    (hratio : mu0 / lam1 ≤ (σ / C_l) ^ Nstar) : C_l * mu0 / σ ≤ stepFreq mu0 lam1 Nstar 1 := by
  have hmul : (C_l / σ) ^ Nstar * mu0 ≤ lam1 := by
    calc (C_l / σ) ^ Nstar * mu0
        ≤ (C_l / σ) ^ Nstar * ((σ / C_l) ^ Nstar * lam1) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hlam1).mp hratio) (by positivity)
      _ = ((C_l / σ) * (σ / C_l)) ^ Nstar * lam1 := by rw [← mul_assoc, ← mul_pow]
      _ = lam1 := by rw [div_mul_div_cancel₀ hσ0.ne', div_self hCl0.ne', one_pow, one_mul]
  have hrp := Real.rpow_le_rpow (by positivity) hmul (by positivity : 0 ≤ 1 / (Nstar : ℝ))
  rw [Real.mul_rpow (by positivity) hmu0.le, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos hCl0 hσ0).le, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne'),
    Real.rpow_one] at hrp
  have hm := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hmu0.le (1 - 1 / (Nstar : ℝ)))
  have hls : mu0 ^ (1 - 1 / (Nstar : ℝ)) * ((C_l / σ) * mu0 ^ (1 / (Nstar : ℝ))) =
      C_l * mu0 / σ := by
    rw [mul_left_comm, ← Real.rpow_add hmu0, sub_add_cancel, Real.rpow_one]; ring
  rw [stepFreq_apply, Nat.cast_one]; exact hls ▸ hm

/-- Parameter selection `(a, b)` for `thm1` satisfying all exponential iteration constraints. -/
lemma exists_params_thm1 {Nstar : ℕ} (hN : 0 < Nstar) {β α : ℝ} (hβ0 : 0 < β) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 6) {K C_err C_l ε r γ c M_pre C_pre : ℝ} (hK : 1 ≤ K)
    (hCerr : 1 ≤ C_err) (hCl : 1 ≤ C_l) (hε : 0 < ε) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hγ_β : 1 / β < γ) (hγ_N : (Nstar : ℝ) + 1 / 2 < γ) (hγ_c : γ < c) (hc_α : c * α < 1 / 2)
    (hMpre : 0 < M_pre) (hCpre : 0 < C_pre) :
    ∃ a b : ℝ, 1 < a ∧ 1 < b ∧ b < 2 ∧ b * γ < c ∧ deltaSeq a b 1 ≤ σ * r ∧
      deltaSeq a b 1 / (σ * r) ≤ deltaSeq a b 0 ∧
      (∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1)) ∧
      M_pre * a ^ (b * γ - c) ≤ C_pre ∧
      (∀ q : ℕ, let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) *
          (deltaSeq a b q) ^ (1 / 2 : ℝ) * lambdaSeq a b c q
        let l := σ / (C_l * mu0)
        1 ≤ mu0 ∧ mu0 ≤ lambdaSeq a b c (q + 1) ∧ l ≤ 1 ∧ l ^ β ≤ σ * deltaSeq a b (q + 2) / C_err ∧
        C_l * mu0 / σ ≤ stepFreq mu0 (lambdaSeq a b c (q + 1)) Nstar 1 ∧
        mu0 / lambdaSeq a b c (q + 1) ≤
          (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar) ∧
      Summable (fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ∧
      (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤ min (Real.sqrt K / 4) (ε / 4) ∧
      Summable (fun q : ℕ ↦
        K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α) := by
  have hN_pos : (0 : ℝ) < Nstar := Nat.cast_pos.mpr hN
  have hγ_pos : 0 < γ := by linarith [show (1 : ℝ) ≤ Nstar from mod_cast hN]
  have hc_N : (Nstar : ℝ) + 1 / 2 < c := hγ_N.trans hγ_c
  have hK_pos : 0 < K := by linarith
  have hCerr_pos : 0 < C_err := by linarith
  have hCl_pos : 0 < C_l := by linarith
  have hβc_gt1 : 1 < β * c := by have := (div_lt_iff₀ hβ0).mp (hγ_β.trans hγ_c); linarith
  obtain ⟨b, hb1, hb0, hb2, hb_Nstar, hb_sq, hbc⟩ :
      ∃ b : ℝ, 1 < b ∧ 0 ≤ b ∧ b < 2 ∧ b < (c - 1 / 2) / Nstar ∧ b ^ 2 < β * c ∧ b * γ < c := by
    let g := min (1 / 2 : ℝ) (min ((c - 1 / 2) / Nstar - 1) (min ((β * c - 1) / 3) (c / γ - 1)))
    have hg0 : 0 < g := lt_min (by norm_num) (lt_min (by rw [sub_pos, lt_div_iff₀ hN_pos]; linarith)
      (lt_min (by linarith) (by rw [sub_pos, lt_div_iff₀ hγ_pos]; linarith)))
    have hg1 : g ≤ 1 / 2 := min_le_left _ _
    have hgN : g ≤ (c - 1 / 2) / Nstar - 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hgβ : g ≤ (β * c - 1) / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hgγ : g ≤ c / γ - 1 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨1 + g / 2, by linarith, by linarith, by linarith, by linarith, by nlinarith,
      (lt_div_iff₀ hγ_pos).mp (by linarith)⟩
  have he1 : 0 < b - 1 := sub_pos.mpr hb1
  have he2 : 0 < (b - 1) * (c - 1 / 2 - Nstar * b) :=
    mul_pos he1 (by linarith [(lt_div_iff₀' hN_pos).mp hb_Nstar])
  have he3 : 0 < β * c - b ^ 2 := sub_pos.mpr hb_sq
  have he4 : 0 < b / 2 := by positivity
  have he5 : 0 < c - b * γ := sub_pos.mpr hbc
  let e0 := min (min (b - 1) ((b - 1) * (c - 1 / 2 - Nstar * b)))
    (min (β * c - b ^ 2) (min (b / 2) (c - b * γ)))
  have he0_pos : 0 < e0 := lt_min (lt_min he1 he2) (lt_min he3 (lt_min he4 he5))
  let M0 := max 2 (max (σ * r)⁻¹ (max C_l (max (C_err / σ)
    (max (K * (C_err / σ) ^ Nstar) (max (8 * Real.sqrt K) (max (8 * K / ε) (M_pre / C_pre)))))))
  have hM0_gt1 : 1 < M0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let a := M0 ^ (1 / e0); have ha1 : 1 < a := Real.one_lt_rpow hM0_gt1 (one_div_pos.mpr he0_pos)
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have ha_pow : ∀ {e B : ℝ}, e0 ≤ e → B ≤ M0 → B ≤ a ^ e := fun {e B} he hB ↦ by
    have hM : M0 ≤ M0 ^ (e / e0) := by
      conv_lhs => rw [← Real.rpow_one M0]
      exact Real.rpow_le_rpow_of_exponent_le hM0_gt1.le ((one_le_div he0_pos).mpr he)
    have hae : a ^ e = M0 ^ (e / e0) := by
      dsimp [a]; rw [← Real.rpow_mul (by linarith), one_div_mul_eq_div]
    linarith
  have hsr0 : 0 < σ * r := mul_pos hσ0 hr0
  have hM0_sr : (σ * r)⁻¹ ≤ M0 := (le_max_left _ _).trans (le_max_right _ _)
  have hM0_Cl : C_l ≤ M0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM0_Ce : C_err / σ ≤ M0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM0_Ns : K * (C_err / σ) ^ Nstar ≤ M0 := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hM0_sK : 8 * Real.sqrt K ≤ M0 := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))
  have hM0_Ke : 8 * K / ε ≤ M0 := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))
  have hM0_pr : M_pre / C_pre ≤ M0 := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))))
  have h_d1 : deltaSeq a b 1 ≤ σ * r := by
    rw [deltaSeq_apply, pow_one, Real.rpow_neg ha0.le]
    exact inv_le_of_inv_le₀ hsr0
      (ha_pow (le_trans (min_le_left _ _) (min_le_left _ _) |>.trans (by linarith))
      hM0_sr)
  have h_d1_d0 : deltaSeq a b 1 / (σ * r) ≤ deltaSeq a b 0 := by
    have hp := ha_pow ((min_le_left _ _).trans (min_le_left _ _)) hM0_sr
    rw [deltaSeq_apply, deltaSeq_apply, pow_one, pow_zero, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg ha0.le _)).trans_eq
      (by rw [← Real.rpow_add ha0]; ring_nf)
  have h_dstep : ∀ q : ℕ, deltaSeq a b (q + 2) ≤ σ * deltaSeq a b (q + 1) := fun q ↦ by
    have hinv : a ^ (-(b ^ (q + 1) * (b - 1))) ≤ σ := by
      rw [Real.rpow_neg ha0.le]
      exact inv_le_of_inv_le₀ hσ0 (ha_pow (((min_le_left _ _).trans (min_le_left _ _)).trans
        (le_mul_of_one_le_left he1.le (one_le_pow₀ hb1.le)))
        ((inv_anti₀ hsr0 (mul_le_of_le_one_right hσ0.le hr1)).trans hM0_sr))
    rw [show deltaSeq a b (q + 2) = deltaSeq a b (q + 1) * a ^ (-(b ^ (q + 1) * (b - 1))) by
      rw [deltaSeq_apply, deltaSeq_apply, ← Real.rpow_add ha0]
      congr 2; rw [pow_succ]; ring, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv (deltaSeq_pos ha0 _ _).le
  have h_pre : M_pre * a ^ (b * γ - c) ≤ C_pre := by
    have h0 : M_pre / C_pre * a ^ (b * γ - c) ≤ 1 := by
      have h1 := mul_rpow_le_rpow_of_le ha0 (e1 := b * γ - c) (e2 := 0) (B := M_pre / C_pre) (by
        rw [zero_sub, neg_sub]
        exact ha_pow
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hM0_pr)
      rwa [Real.rpow_zero] at h1
    calc
      M_pre * a ^ (b * γ - c) = C_pre * ((M_pre / C_pre) * a ^ (b * γ - c)) := by
        field_simp [hCpre.ne']
      _ ≤ C_pre * 1 := mul_le_mul_of_nonneg_left h0 hCpre.le
      _ = C_pre := mul_one _
  have h_iter : ∀ q : ℕ, deltaSeq a b (q + 1) ≤ σ ^ q * deltaSeq a b 1 := fun q ↦ by
    induction q with | zero => simp | succ k ih =>
      exact (h_dstep k).trans
        ((mul_le_mul_of_nonneg_left ih hσ0.le).trans_eq (by rw [pow_succ']; ring))
  have h_term : ∀ q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) ≤
      (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q := fun q ↦ by
    have h1 := Real.rpow_le_rpow (deltaSeq_pos ha0 _ _).le (h_iter q)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow (pow_nonneg hσ0.le q) (deltaSeq_pos ha0 _ _).le, ← Real.rpow_natCast σ q,
      ← Real.rpow_mul hσ0.le, mul_comm (q : ℝ), Real.rpow_mul hσ0.le, Real.rpow_natCast] at h1
    have hsig : σ ^ (1 / 2 : ℝ) ≤ 1 / 2 :=
      (Real.rpow_le_rpow hσ0.le (by linarith : σ ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
        (by rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num)
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hsig q) (Real.rpow_nonneg (deltaSeq_pos ha0 _ _).le _)))
      hK_pos.le).trans_eq (by ring)
  have hsum1 : Summable (fun q : ℕ ↦ K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hK_pos.le (Real.rpow_nonneg
      (deltaSeq_pos ha0 _ _).le _)) h_term
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine ⟨a, b, ha1, hb1, hb2, hbc, h_d1, h_d1_d0, h_dstep, h_pre, fun q ↦ ?_, hsum1, ?_, ?_⟩
  · let mu0 := K * (deltaSeq a b (q + 1)) ^ (-(1 / 2 : ℝ)) * (deltaSeq a b q) ^ (1 / 2 : ℝ) *
      lambdaSeq a b c q
    let l := σ / (C_l * mu0); have hbq : 1 ≤ b ^ q := one_le_pow₀ hb1.le
    have hmu0_eq : mu0 = K * a ^ ((c + (b - 1) / 2) * b ^ q) := by
      dsimp [mu0]; rw [deltaSeq_apply, deltaSeq_apply, lambdaSeq_apply, ← Real.rpow_mul ha0.le,
        ← Real.rpow_mul ha0.le, mul_assoc K, mul_assoc K, ← Real.rpow_add ha0, ← Real.rpow_add ha0]
      congr 2; rw [pow_succ]; ring
    have hmu0_ge1 : 1 ≤ mu0 := hmu0_eq ▸ one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow ha1.le
      (mul_nonneg (by linarith) (pow_nonneg hb0 q)))
    have hmu0_pos : 0 < mu0 := zero_lt_one.trans_le hmu0_ge1
    have hl_le1 : l ≤ 1 := (div_le_one (by positivity)).mpr ((hσ.trans (by norm_num)).trans
      (one_le_mul_of_one_le_of_one_le hCl hmu0_ge1))
    have hl_β : l ^ β ≤ σ * deltaSeq a b (q + 2) / C_err := by
      have hl_p : l ≤ a ^ (-c * b ^ q) := by
        have hc1 : σ / (C_l * K) ≤ 1 :=
          (div_le_one (by positivity)).mpr
            ((hσ.trans (by norm_num)).trans (one_le_mul_of_one_le_of_one_le hCl hK))
        rw [show l = (σ / (C_l * K)) * a ^ (-(c + (b - 1) / 2) * b ^ q) by
          dsimp [l]; rw [hmu0_eq, ← mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (σ / (C_l * K)),
            ← Real.rpow_neg ha0.le]; congr 2; ring]
        exact (mul_le_of_le_one_left (by positivity) hc1).trans
          (Real.rpow_le_rpow_of_exponent_le ha1.le
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 q)))
      have hl_b : l ^ β ≤ a ^ (-(β * c) * b ^ q) :=
        (Real.rpow_le_rpow (by positivity) hl_p hβ0.le).trans_eq
        (by rw [← Real.rpow_mul ha0.le]; congr 1; ring)
      have hle : C_err / σ * a ^ (-(β * c) * b ^ q) ≤ a ^ (-b ^ 2 * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0 (e1 := -(β * c) * b ^ q) (e2 := -b ^ 2 * b ^ q) (by
          rw [show -b ^ 2 * b ^ q - -(β * c) * b ^ q = (β * c - b ^ 2) * b ^ q by ring]
          exact ha_pow
            (((min_le_right _ _).trans (min_le_left _ _)).trans (le_mul_of_one_le_right he3.le hbq))
            hM0_Ce)
      rw [deltaSeq_apply, mul_div_right_comm, show -(b ^ (q + 2)) = -b ^ 2 * b ^ q by
        rw [pow_succ, pow_succ]; ring]
      calc l ^ β ≤ a ^ (-(β * c) * b ^ q) := hl_b
        _ = (σ / C_err) * (C_err / σ * a ^ (-(β * c) * b ^ q)) := by
            rw [← mul_assoc, div_mul_div_cancel₀ hCerr_pos.ne', div_self hσ0.ne', one_mul]
        _ ≤ (σ / C_err) * a ^ (-b ^ 2 * b ^ q) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hσ0.le hCerr_pos.le)
    have h_ratio_N : mu0 / lambdaSeq a b c (q + 1) ≤
        (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar := by
      have hlhs : mu0 / lambdaSeq a b c (q + 1) = K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q) := by
        rw [hmu0_eq, lambdaSeq_apply, mul_div_assoc, ← Real.rpow_sub ha0]
        congr 2; rw [pow_succ]; ring
      have hrhs : (σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1))) ^ Nstar =
          (σ / C_err) ^ Nstar * a ^ (-((Nstar : ℝ) * b * (b - 1)) * b ^ q) := by
        rw [div_pow, mul_pow, mul_pow, deltaSeq_apply, deltaSeq_apply, ← Real.rpow_natCast (a ^ _),
          ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le,
          mul_div_mul_comm,
          ← Real.rpow_sub ha0, ← div_pow]; congr 2; rw [pow_succ, pow_succ]; ring
      have hle : K * (C_err / σ) ^ Nstar * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q) ≤
          a ^ (-((Nstar : ℝ) * b * (b - 1)) * b ^ q) :=
        mul_rpow_le_rpow_of_le ha0 (e1 := -((b - 1) * (c - 1 / 2)) * b ^ q)
          (e2 := -((Nstar : ℝ) * b * (b - 1)) * b ^ q) (by
            rw [show -((Nstar : ℝ) * b * (b - 1)) * b ^ q - -((b - 1) * (c - 1 / 2)) * b ^ q =
              (b - 1) * (c - 1 / 2 - Nstar * b) * b ^ q by ring]
            exact ha_pow (((min_le_left _ _).trans (min_le_right _ _)).trans
              (le_mul_of_one_le_right he2.le hbq)) hM0_Ns)
      rw [hlhs, hrhs]
      calc K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)
          = (σ / C_err) ^ Nstar * (K * (C_err / σ) ^ Nstar *
              a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := by
            have hc : (σ / C_err) ^ Nstar * (C_err / σ) ^ Nstar = 1 := by
              rw [← mul_pow, div_mul_div_cancel₀ hCerr_pos.ne', div_self hσ0.ne', one_pow]
            calc K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)
                = 1 * (K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := (one_mul _).symm
              _ = ((σ / C_err) ^ Nstar * (C_err / σ) ^ Nstar) *
                  (K * a ^ (-((b - 1) * (c - 1 / 2)) * b ^ q)) := by rw [hc]
              _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (pow_nonneg (div_nonneg hσ0.le hCerr_pos.le) _)
    have h_ratio_Cl : mu0 / lambdaSeq a b c (q + 1) ≤ (σ / C_l) ^ Nstar := by
      have hpow := ha_pow (((min_le_left _ _).trans (min_le_left _ _)).trans
        (le_mul_of_one_le_left he1.le (one_le_pow₀ hb1.le : 1 ≤ b ^ (q + 1)))) hM0_Cl
      have hdr : deltaSeq a b (q + 2) / deltaSeq a b (q + 1) ≤ C_l⁻¹ := by
        rw [deltaSeq_apply, deltaSeq_apply, ← Real.rpow_sub ha0,
          show -(b ^ (q + 2)) - -(b ^ (q + 1)) = -(b ^ (q + 1) * (b - 1)) by rw [pow_succ]; ring,
          Real.rpow_neg ha0.le]
        exact inv_anti₀ hCl_pos hpow
      have hbase : σ * deltaSeq a b (q + 2) / (C_err * deltaSeq a b (q + 1)) ≤ σ / C_l := by
        calc _ = (σ / C_err) * (deltaSeq a b (q + 2) / deltaSeq a b (q + 1)) := by ring
          _ ≤ σ * C_l⁻¹ := mul_le_mul (div_le_self hσ0.le hCerr) hdr
              (div_nonneg (deltaSeq_pos ha0 _ _).le (deltaSeq_pos ha0 _ _).le) hσ0.le
          _ = σ / C_l := (div_eq_mul_inv σ C_l).symm
      exact h_ratio_N.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg hσ0.le
        (deltaSeq_pos ha0 _ _).le) (mul_nonneg hCerr_pos.le (deltaSeq_pos ha0 _ _).le))
        hbase Nstar)
    have hlam_pos := lambdaSeq_pos ha0 b c (q + 1)
    exact ⟨hmu0_ge1, (div_le_one hlam_pos).mp (h_ratio_Cl.trans (pow_le_one₀ (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith)))), hl_le1, hl_β,
      stepFreq_one_ge_of_ratio hN hσ0 (by linarith) hmu0_pos hlam_pos h_ratio_Cl, h_ratio_N⟩
  · have hsum2 : Summable (fun q : ℕ ↦ (K * (deltaSeq a b 1) ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ q) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum : (∑' q : ℕ, K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ)) ≤ 2 * K * a ^ (-b / 2) :=
      (hsum1.tsum_le_tsum h_term hsum2).trans_eq (by
        rw [tsum_mul_left, tsum_geometric_two, deltaSeq_apply, pow_one, ← Real.rpow_mul ha0.le,
          show -b * (1 / 2 : ℝ) = -b / 2 by ring]; ring)
    have hab2_pos : 0 < a ^ (b / 2) := Real.rpow_pos_of_pos ha0 _
    have hneg : a ^ (-b / 2) = (a ^ (b / 2))⁻¹ := by
      rw [show -b / 2 = -(b / 2) by ring, Real.rpow_neg ha0.le]
    have he04 : e0 ≤ b / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hbK : 2 * K * a ^ (-b / 2) ≤ Real.sqrt K / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (ha_pow he04 hM0_sK) (Real.sqrt_nonneg K)
      rw [show Real.sqrt K * (8 * Real.sqrt K) = 8 * (Real.sqrt K * Real.sqrt K) by ring,
        Real.mul_self_sqrt hK_pos.le] at h1
      rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ hab2_pos (by norm_num)]; linarith
    have hbE : 2 * K * a ^ (-b / 2) ≤ ε / 4 := by
      rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ hab2_pos (by norm_num)]
      linarith [(div_le_iff₀' hε).mp (ha_pow he04 hM0_Ke)]
    exact htsum.trans (le_min hbK hbE)
  · set θ := 1 / 2 - c * α; have hθ : 0 < θ := sub_pos.mpr hc_α
    set r₀ := a ^ (-(θ * (b - 1)))
    have hr₀1 : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1 (neg_neg_of_pos (mul_pos hθ he1))
    refine Summable.of_nonneg_of_le (fun q ↦ by
      have := deltaSeq_pos ha0 b (q + 1); have := lambdaSeq_pos ha0 b c (q + 1); positivity)
      (fun q ↦ ?_) ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos ha0 _).le hr₀1).mul_left K)
    have hbern : (q : ℝ) * (b - 1) ≤ b ^ (q + 1) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) (q + 1)
      rw [show 1 + (b - 1) = b by ring] at h1; push_cast at h1; linarith [he1, h1]
    rw [show K * (deltaSeq a b (q + 1)) ^ (1 / 2 : ℝ) * (lambdaSeq a b c (q + 1)) ^ α =
        K * a ^ (-(θ * b ^ (q + 1))) by
      rw [deltaSeq_apply, lambdaSeq_apply, ← Real.rpow_mul ha0.le, ← Real.rpow_mul ha0.le,
        mul_assoc K, ← Real.rpow_add ha0]; congr 2; dsimp [θ]; ring]
    refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
    rw [← Real.rpow_natCast r₀ q, ← Real.rpow_mul ha0.le]
    exact Real.rpow_le_rpow_of_exponent_le ha1.le
      (by have := mul_le_mul_of_nonneg_left hbern hθ.le; linarith only [this])

/-- One-stage convex integration induction signature used by `pre_iter_prop1`. -/
abbrev Prop1Step (n : ℕ) (σ K₀ C_l C_err₀ : ℝ) : Prop :=
  ∀ (K : ℝ), K₀ ≤ K → ∀ (β : ℝ), 0 < β → β ≤ 1 → ∀ (K_A : ℝ), 0 ≤ K_A →
  ∀ (C_err : ℝ), C_err₀ * (1 + K_A) ≤ C_err →
  ∀ (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ),
    Continuous A → (∀ x, (A x).IsSymm) →
    (∀ x y i j, |A x i j - A y i j| ≤ K_A * dist x y ^ β) →
  ∀ (δ₀ δ₁ δ₂ lam0 lam1 : ℝ),
    0 < δ₀ → 0 < δ₁ → δ₁ ≤ 1 → 0 < δ₂ → δ₂ ≤ σ * δ₁ → 0 < lam0 → 0 < lam1 →
    let mu0 := K * δ₁ ^ (-(1 / 2 : ℝ)) * δ₀ ^ (1 / 2 : ℝ) * lam0
    let l := σ / (C_l * mu0)
    1 ≤ mu0 → mu0 ≤ lam1 → l ≤ 1 → l ^ β ≤ σ * δ₂ / C_err →
    C_l * mu0 / σ ≤ stepFreq mu0 lam1 (symDim n) 1 →
    mu0 / lam1 ≤ (σ * δ₂ / (C_err * δ₁)) ^ symDim n →
  ∀ (Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ 2 Vq → ContDiff ℝ 2 Wq →
    (∀ x, |Vq x| ≤ Real.sqrt K ∧ ‖fderiv ℝ Vq x‖ ≤ Real.sqrt K ∧
      ‖Wq x‖ ≤ Real.sqrt K ∧ ‖fderiv ℝ Wq x‖ ≤ Real.sqrt K) →
    (∀ x, ‖iteratedFDeriv ℝ 2 Vq x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 ∧
      ‖iteratedFDeriv ℝ 2 Wq x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0) →
    (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter Vq x - symGrad Wq x -
      δ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₁) →
    ∃ (Vq' : EuclideanSpace ℝ (Fin n) → ℝ)
      (Wq' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 2 Vq' ∧ ContDiff ℝ 2 Wq' ∧
      (∀ x, |Vq' x - Vq x| ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
        ‖fderiv ℝ (fun y ↦ Vq' y - Vq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
        ‖Wq' x - Wq x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) ∧
        ‖fderiv ℝ (fun y ↦ Wq' y - Wq y) x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ)) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 Vq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1 ∧
        ‖iteratedFDeriv ℝ 2 Wq' x‖ ≤ K * δ₁ ^ (1 / 2 : ℝ) * lam1) ∧
      (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter Vq' x - symGrad Wq' x -
        δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₂)

/-- Pre-iteration reducing deficit `r` to `δ_1` over `M` stages before the `thm1` loop. -/
lemma pre_iter_prop1 {n : ℕ} (hn : 0 < n) {σ K₀ C_l C_err₀ K β K_A C_err : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 6) (hK₀ : 1 < K₀) (hK : K₀ ≤ K) (hCl : 1 ≤ C_l)
    (hCerr₀ : 1 ≤ C_err₀) (hCerr : C_err₀ * (1 + K_A) ≤ C_err) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hKA : 0 ≤ K_A) (hprop : Prop1Step n σ K₀ C_l C_err₀)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : Continuous A) (hA_symm : ∀ x, (A x).IsSymm)
    (hA_hol : ∀ x y i j, |A x i j - A y i j| ≤ K_A * dist x y ^ β)
    {r γ Λ₀ a b c ε : ℝ} (hr0 : 0 < r) (hr16 : r ≤ 1 / 16) (hrσ : r ≤ σ) (hrCl : r ≤ 1 / C_l)
    (hγ_β : 1 / β < γ) (hΛ₀ : 1 ≤ Λ₀)
    (hΛ₀_β : (σ / (C_l * K * Λ₀)) ^ β ≤ σ ^ 2 * r ^ 2 / C_err)
    (hr_N : K * r ^ (γ - 1 / 2 : ℝ) ≤ (σ * r / C_err) ^ symDim n)
    (ha1 : 1 < a) (_hb1 : 1 < b) (_hbc : b * γ < c) (_hε : 0 < ε)
    (hd1_le : deltaSeq a b 1 ≤ σ * r) (hd1_d0 : deltaSeq a b 1 / (σ * r) ≤ deltaSeq a b 0)
    (hpre_M : K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * a ^ (b * γ - c) ≤
      min ((σ ^ 2 * r / C_err) ^ symDim n) ((σ / C_l) ^ symDim n))
    (hr_eps : 2 * K * r ^ (1 / 2 : ℝ) ≤ min (Real.sqrt K / 4) (ε / 4))
    {v_bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_bar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_cd : ContDiff ℝ 2 v_bar) (hw_cd : ContDiff ℝ 2 w_bar)
    (hvw_1 : ∀ x, |v_bar x| ≤ Real.sqrt K / 4 ∧ ‖fderiv ℝ v_bar x‖ ≤ Real.sqrt K / 4 ∧
      ‖w_bar x‖ ≤ Real.sqrt K / 4 ∧ ‖fderiv ℝ w_bar x‖ ≤ Real.sqrt K / 4)
    (hvw_2 : ∀ x, ‖iteratedFDeriv ℝ 2 v_bar x‖ ≤ Λ₀ ∧ ‖iteratedFDeriv ℝ 2 w_bar x‖ ≤ Λ₀)
    (hvw_def : ∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter v_bar x - symGrad w_bar x - r • 1) i j| ≤
      σ * r) :
    ∃ (V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (W₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 2 V₀ ∧ ContDiff ℝ 2 W₀ ∧
      (∀ x, |V₀ x| ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ V₀ x‖ ≤ Real.sqrt K / 2 ∧
        ‖W₀ x‖ ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ W₀ x‖ ≤ Real.sqrt K / 2) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 V₀ x‖ ≤ K * (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0 ∧
        ‖iteratedFDeriv ℝ 2 W₀ x‖ ≤ K * (deltaSeq a b 0) ^ (1 / 2 : ℝ) * lambdaSeq a b c 0) ∧
      (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
        deltaSeq a b 1 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * deltaSeq a b 1) ∧
      (∀ x, |V₀ x - v_bar x| ≤ ε / 4 ∧ ‖W₀ x - w_bar x‖ ≤ ε / 4) := by
  classical
  have hK1 : 1 < K := hK₀.trans_le hK; have hCerr1 : 1 ≤ C_err := le_trans (by nlinarith) hCerr
  have hr1 : r ≤ 1 := hr16.trans (by norm_num); have hN_pos := symDim_pos hn
  have hγ_pos : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr hβ0) hγ_β.le
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hd1_pos : 0 < deltaSeq a b 1 := deltaSeq_pos ha0 b 1
  have hten : Tendsto (fun m : ℕ ↦ σ * r ^ (m + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le
      (by linarith)).comp (tendsto_add_atTop_nat 1))
  have hex_lt : ∃ m : ℕ, σ * r ^ (m + 1) < deltaSeq a b 1 :=
    (hten.eventually (gt_mem_nhds hd1_pos)).exists
  let k₀ := Nat.find hex_lt
  have hk0_pos : 0 < k₀ := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
    have hlt := Nat.find_spec hex_lt; simp only [k₀, h0, zero_add, pow_one] at hlt; linarith
  let M := k₀ - 1
  have hM_lt : σ * r ^ (M + 2) < deltaSeq a b 1 := by
    rw [show M + 2 = k₀ + 1 by omega]; exact Nat.find_spec hex_lt
  have hM_le : deltaSeq a b 1 ≤ σ * r ^ (M + 1) := by
    by_contra hlt; push Not at hlt; exact (Nat.find_min hex_lt (show M < k₀ by omega)) hlt
  have hsum_geom : ∀ m : ℕ, (∑ k ∈ Finset.range m, K * (r ^ (k + 1)) ^ (1 / 2 : ℝ)) ≤
      2 * K * r ^ (1 / 2 : ℝ) := fun m ↦ by
    have hterm : ∀ k : ℕ, (r ^ (k + 1)) ^ (1 / 2 : ℝ) ≤ r ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      fun k ↦ by
        rw [pow_succ', Real.mul_rpow hr0.le (pow_nonneg hr0.le k), ← Real.rpow_natCast r k,
          ← Real.rpow_mul hr0.le, mul_comm (k : ℝ), Real.rpow_mul hr0.le, Real.rpow_natCast]
        have hr2 : r ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
          calc r ^ (1 / 2 : ℝ) ≤ ((1 / 4 : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hr0.le (by linarith) (by positivity)
            _ ≤ 1 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr2 k) (by positivity)
    calc (∑ k ∈ Finset.range m, K * (r ^ (k + 1)) ^ (1 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.range m, (K * r ^ (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hterm k) (by positivity)
      _ = K * r ^ (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ K * r ^ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
              (Finset.range m) fun _ _ ↦ by positivity).trans_eq tsum_geometric_two) (by positivity)
      _ = 2 * K * r ^ (1 / 2 : ℝ) := by ring
  let CloseB (B : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
      (Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
    ∀ x, |U x - v_bar x| ≤ B ∧ ‖fderiv ℝ (fun y ↦ U y - v_bar y) x‖ ≤ B ∧
      ‖Z x - w_bar x‖ ≤ B ∧ ‖fderiv ℝ (fun y ↦ Z y - w_bar y) x‖ ≤ B
  have hmu0_simp : ∀ m : ℕ, K * (r ^ (m + 1)) ^ (-(1 / 2 : ℝ)) * (r ^ m) ^ (1 / 2 : ℝ) *
      (Λ₀ * r ^ (-γ * (m : ℝ))) = K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ)) := fun m ↦ by
    rw [← Real.rpow_natCast r (m + 1), ← Real.rpow_natCast r m, ← Real.rpow_mul hr0.le,
      ← Real.rpow_mul hr0.le, mul_assoc K, mul_assoc K, ← Real.rpow_add hr0]
    push_cast; rw [show ((m : ℝ) + 1) * -(1 / 2 : ℝ) + (m : ℝ) * (1 / 2 : ℝ) =
      -(1 / 2 : ℝ) by ring]; ring
  have hmu0_ge1 : ∀ m : ℕ, 1 ≤ K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ)) := fun m ↦
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK1.le (one_le_rpow_neg_of_pos_of_le_one hr0 hr1
        (by norm_num))) hΛ₀)
      (by rw [show -γ * (m : ℝ) = -(γ * (m : ℝ)) by ring]
          exact one_le_rpow_neg_of_pos_of_le_one hr0 hr1 (by positivity))
  have hl_β_bnd : ∀ m : ℕ, (σ / (C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))))) ^ β ≤
      σ ^ 2 * r ^ (m + 2) / C_err := fun m ↦ by
    have hr12 := one_le_rpow_neg_of_pos_of_le_one hr0 hr1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hinv_m : (r ^ (-γ * (m : ℝ)))⁻¹ = r ^ (γ * (m : ℝ)) := by
      rw [show -γ * (m : ℝ) = -(γ * (m : ℝ)) by ring, Real.rpow_neg hr0.le, inv_inv]
    have hbase : σ / (C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ)))) ≤
        (σ / (C_l * K * Λ₀)) * r ^ (γ * (m : ℝ)) := by
      rw [show C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))) =
        (C_l * K * Λ₀) * r ^ (-(1 / 2 : ℝ)) * r ^ (-γ * (m : ℝ)) by ring, div_mul_eq_div_div,
        div_mul_eq_div_div, div_eq_mul_inv _ (r ^ (-γ * (m : ℝ))), hinv_m]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hr12) (by positivity)
    calc _ ≤ ((σ / (C_l * K * Λ₀)) * r ^ (γ * (m : ℝ))) ^ β :=
          Real.rpow_le_rpow (by positivity) hbase hβ0.le
      _ = (σ / (C_l * K * Λ₀)) ^ β * r ^ (β * γ * (m : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr0.le]; ring_nf
      _ ≤ (σ ^ 2 * r ^ 2 / C_err) * r ^ (m : ℝ) := by
          refine mul_le_mul hΛ₀_β ?_ (Real.rpow_nonneg hr0.le _) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1
            (by nlinarith [show 1 ≤ β * γ from by linarith [(div_lt_iff₀ hβ0).mp hγ_β]])
      _ = σ ^ 2 * r ^ (m + 2) / C_err := by rw [Real.rpow_natCast, pow_add]; ring
  have hstep_common : ∀ (m : ℕ) (δ₂ lam1 : ℝ), 0 < δ₂ → δ₂ ≤ σ * r ^ (m + 1) →
      (σ / (C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))))) ^ β ≤ σ * δ₂ / C_err →
      (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))) / lam1 ≤
        min ((σ * δ₂ / (C_err * r ^ (m + 1))) ^ symDim n) ((σ / C_l) ^ symDim n) →
      0 < lam1 →
      ∀ (U : EuclideanSpace ℝ (Fin n) → ℝ)
        (Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ 2 U → ContDiff ℝ 2 Z →
      CloseB (∑ k ∈ Finset.range m, K * (r ^ (k + 1)) ^ (1 / 2 : ℝ)) U Z →
      (∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ K * (r ^ m) ^ (1 / 2 : ℝ) * (Λ₀ * r ^ (-γ * (m : ℝ))) ∧
        ‖iteratedFDeriv ℝ 2 Z x‖ ≤ K * (r ^ m) ^ (1 / 2 : ℝ) * (Λ₀ * r ^ (-γ * (m : ℝ)))) →
      (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter U x - symGrad Z x -
        (r ^ (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * r ^ (m + 1)) →
      ∃ U' Z', ContDiff ℝ 2 U' ∧ ContDiff ℝ 2 Z' ∧
        CloseB (∑ k ∈ Finset.range (m + 1), K * (r ^ (k + 1)) ^ (1 / 2 : ℝ)) U' Z' ∧
        (∀ x, ‖iteratedFDeriv ℝ 2 U' x‖ ≤ K * (r ^ (m + 1)) ^ (1 / 2 : ℝ) * lam1 ∧
          ‖iteratedFDeriv ℝ 2 Z' x‖ ≤ K * (r ^ (m + 1)) ^ (1 / 2 : ℝ) * lam1) ∧
        (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter U' x - symGrad Z' x -
          δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₂) := by
    intro m δ₂ lam1 hδ₂_pos hδ₂_le hl_β hrat_min hlam1 U Z hU hZ hdiff hU2 hdef
    let mu0 := K * (r ^ (m + 1)) ^ (-(1 / 2 : ℝ)) * (r ^ m) ^ (1 / 2 : ℝ) *
      (Λ₀ * r ^ (-γ * (m : ℝ)))
    have hmu0_1 : 1 ≤ mu0 := by rw [show mu0 = _ from hmu0_simp m]; exact hmu0_ge1 m
    have hl_β' : (σ / (C_l * mu0)) ^ β ≤ σ * δ₂ / C_err := by
      rw [show mu0 = _ from hmu0_simp m]; exact hl_β
    have hrat' : mu0 / lam1 ≤
        min ((σ * δ₂ / (C_err * r ^ (m + 1))) ^ symDim n) ((σ / C_l) ^ symDim n) := by
      rw [show mu0 = _ from hmu0_simp m]; exact hrat_min
    have hU1 : ∀ x, |U x| ≤ Real.sqrt K ∧ ‖fderiv ℝ U x‖ ≤ Real.sqrt K ∧
        ‖Z x‖ ≤ Real.sqrt K ∧ ‖fderiv ℝ Z x‖ ≤ Real.sqrt K := fun x ↦ by
      have hsum_le := (hsum_geom m).trans (hr_eps.trans (min_le_left _ _))
      have hsq_nn := Real.sqrt_nonneg K
      exact pair_c1_tri (v := U) (w := Z) (fun _ ↦ rfl) (fun _ ↦ rfl) ((hU.sub hv_cd).of_le
        one_le_two) ((hZ.sub hw_cd).of_le one_le_two) (hv_cd.of_le one_le_two)
        (hw_cd.of_le one_le_two) (hdiff x) (hvw_1 x) (by linarith)
    have hl1 : σ / (C_l * mu0) ≤ 1 := (div_le_one (by positivity)).mpr
      ((hσ.trans (by norm_num)).trans (one_le_mul_of_one_le_of_one_le hCl hmu0_1))
    have hmu0_lam1 : mu0 ≤ lam1 := (div_le_one hlam1).mp (hrat'.trans ((min_le_right _ _).trans
      (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))))
    have hsf := stepFreq_one_ge_of_ratio hN_pos hσ0 (by linarith)
      (zero_lt_one.trans_le hmu0_1) hlam1
      (hrat'.trans (min_le_right _ _))
    obtain ⟨U', Z', hU', hZ', hstep_d, hstep_2, hstep_def⟩ := hprop K hK β hβ0 hβ1 K_A hKA C_err
      hCerr A hA_cont hA_symm hA_hol (r ^ m) (r ^ (m + 1)) δ₂ (Λ₀ * r ^ (-γ * (m : ℝ))) lam1
      (pow_pos hr0 _) (pow_pos hr0 _) (pow_le_one₀ hr0.le hr1) hδ₂_pos hδ₂_le
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hr0 _)) hlam1 hmu0_1 hmu0_lam1 hl1 hl_β' hsf
      (hrat'.trans (min_le_left _ _)) U Z hU hZ hU1 hU2 hdef
    refine ⟨U', Z', hU', hZ', fun x ↦ ?_, hstep_2, hstep_def⟩
    rw [Finset.sum_range_succ]
    exact pair_c1_tri (v := fun y ↦ U' y - v_bar y) (w := fun y ↦ Z' y - w_bar y)
      (fun _ ↦ by ring) (fun _ ↦ by abel) ((hU'.sub hU).of_le one_le_two)
      ((hZ'.sub hZ).of_le one_le_two) ((hU.sub hv_cd).of_le one_le_two)
      ((hZ.sub hw_cd).of_le one_le_two) (hstep_d x) (hdiff x) (add_comm _ _).le
  have hloop : ∀ m : ℕ, ∃ U Z, ContDiff ℝ 2 U ∧ ContDiff ℝ 2 Z ∧
      CloseB (∑ k ∈ Finset.range m, K * (r ^ (k + 1)) ^ (1 / 2 : ℝ)) U Z ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 U x‖ ≤ K * (r ^ m) ^ (1 / 2 : ℝ) * (Λ₀ * r ^ (-γ * (m : ℝ))) ∧
        ‖iteratedFDeriv ℝ 2 Z x‖ ≤ K * (r ^ m) ^ (1 / 2 : ℝ) * (Λ₀ * r ^ (-γ * (m : ℝ)))) ∧
      (∀ x i j, |(A x - (1 / 2 : ℝ) • gradOuter U x - symGrad Z x -
        (r ^ (m + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * r ^ (m + 1)) := by
    intro m; induction m with
    | zero =>
      refine ⟨v_bar, w_bar, hv_cd, hw_cd, fun x ↦ by simp, fun x ↦ ?_, by simpa using hvw_def⟩
      simp only [pow_zero, Real.one_rpow, mul_one, Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact ⟨(hvw_2 x).1.trans (le_mul_of_one_le_left (by positivity) hK1.le),
        (hvw_2 x).2.trans (le_mul_of_one_le_left (by positivity) hK1.le)⟩
    | succ m ih =>
      rcases ih with ⟨U, Z, hU, hZ, hdiff, hU2, hdef⟩
      have hrat : (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))) /
          (Λ₀ * r ^ (-γ * ((m + 1 : ℕ) : ℝ))) ≤
          min ((σ * r ^ (m + 2) / (C_err * r ^ (m + 1))) ^ symDim n) ((σ / C_l) ^ symDim n) := by
        have heq : (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))) /
            (Λ₀ * r ^ (-γ * ((m + 1 : ℕ) : ℝ))) = K * r ^ (γ - 1 / 2 : ℝ) := by
          have hL0 : Λ₀ ≠ 0 := (zero_lt_one.trans_le hΛ₀).ne'
          calc _ = K * (Λ₀ / Λ₀) * (r ^ (-(1 / 2 : ℝ)) *
                  (r ^ (-γ * (m : ℝ)) / r ^ (-γ * ((m + 1 : ℕ) : ℝ)))) := by ring
            _ = K * 1 * (r ^ (-(1 / 2 : ℝ)) * r ^ (-γ * (m : ℝ) - -γ * ((m + 1 : ℕ) : ℝ))) := by
                  rw [div_self hL0, ← Real.rpow_sub hr0]
            _ = K * r ^ (-(1 / 2 : ℝ) + (-γ * (m : ℝ) - -γ * ((m + 1 : ℕ) : ℝ))) := by
                  rw [mul_one, ← Real.rpow_add hr0]
            _ = K * r ^ (γ - 1 / 2 : ℝ) := by congr 2; push_cast; ring
        have hsr_eq : σ * r ^ (m + 2) / (C_err * r ^ (m + 1)) = σ * r / C_err := by
          rw [pow_succ r (m + 1)]; field_simp [(pow_pos hr0 (m + 1)).ne']
        rw [heq, hsr_eq]
        refine le_min hr_N (hr_N.trans (pow_le_pow_left₀ (by positivity) ?_ _))
        calc σ * r / C_err ≤ σ * (1 / C_l) / 1 := by gcongr
          _ = σ / C_l := by rw [mul_one_div, div_one]
      have hl_b : (σ / (C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (m : ℝ))))) ^ β ≤
          σ * r ^ (m + 2) / C_err := (hl_β_bnd m).trans (by
        have h1 : σ ^ 2 ≤ σ := by nlinarith
        gcongr)
      exact hstep_common m (r ^ (m + 2)) (Λ₀ * r ^ (-γ * ((m + 1 : ℕ) : ℝ))) (pow_pos hr0 _)
        (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hrσ (pow_nonneg hr0.le _))
        hl_b hrat (mul_pos (by positivity) (Real.rpow_pos_of_pos hr0 _)) U Z hU hZ hdiff hU2 hdef
  rcases hloop M with ⟨UM, ZM, hUM, hZM, hdiffM, hUM2, hdefM⟩
  have hrat_M : (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (M : ℝ))) / lambdaSeq a b c 0 ≤
      min ((σ * deltaSeq a b 1 / (C_err * r ^ (M + 1))) ^ symDim n) ((σ / C_l) ^ symDim n) := by
    have hrm_le : r ^ (-γ * (M : ℝ)) ≤ a ^ (b * γ) := by
      have h1 : r ^ (M + 1) ≤ r ^ M := pow_le_pow_of_le_one hr0.le hr1 (Nat.le_succ M)
      have h2 : a ^ (-b) ≤ σ * r ^ M :=
        (by simp [deltaSeq_apply] : a ^ (-b) = deltaSeq a b 1).symm ▸
          hM_le.trans (mul_le_mul_of_nonneg_left h1 hσ0.le)
      have h2' : (a ^ b)⁻¹ ≤ r ^ M := by
        rw [← Real.rpow_neg ha0.le]
        exact h2.trans (mul_le_of_le_one_left (pow_nonneg hr0.le M) (by linarith))
      have h3 : r ^ (-(M : ℝ)) ≤ a ^ b := by
        rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
        exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos ha0 b) h2'
      calc r ^ (-γ * (M : ℝ)) = (r ^ (-(M : ℝ))) ^ γ := by
            rw [← Real.rpow_mul hr0.le]; ring_nf
        _ ≤ (a ^ b) ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg hr0.le _) h3 hγ_pos.le
        _ = a ^ (b * γ) := (Real.rpow_mul ha0.le _ _).symm
    have hmul : (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (M : ℝ))) / lambdaSeq a b c 0 ≤
        K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * a ^ (b * γ - c) := by
      rw [lambdaSeq_apply, pow_zero, mul_one, div_eq_mul_inv, ← Real.rpow_neg ha0.le,
        mul_assoc (K * r ^ (-(1 / 2 : ℝ)) * Λ₀)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ K * r ^ (-(1 / 2 : ℝ)) * Λ₀)
      rw [Real.rpow_sub ha0, Real.rpow_neg ha0.le]
      exact mul_le_mul_of_nonneg_right hrm_le (by positivity)
    have hsr_M : σ ^ 2 * r / C_err ≤ σ * deltaSeq a b 1 / (C_err * r ^ (M + 1)) := by
      have hlt : σ * r * r ^ (M + 1) ≤ deltaSeq a b 1 := by
        simpa [pow_succ', mul_assoc] using hM_lt.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc σ ^ 2 * r * (C_err * r ^ (M + 1)) = C_err * σ * (σ * r * r ^ (M + 1)) := by ring
        _ ≤ C_err * σ * deltaSeq a b 1 := mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = σ * deltaSeq a b 1 * C_err := by ring
    exact hmul.trans (hpre_M.trans (le_min
      ((min_le_left _ _).trans (pow_le_pow_left₀ (by positivity) hsr_M _)) (min_le_right _ _)))
  have hl_M : (σ / (C_l * (K * r ^ (-(1 / 2 : ℝ)) * Λ₀ * r ^ (-γ * (M : ℝ))))) ^ β ≤
      σ * deltaSeq a b 1 / C_err := (hl_β_bnd M).trans (by
    have : σ * r ^ (M + 2) ≤ deltaSeq a b 1 := hM_lt.le
    rw [show σ ^ 2 * r ^ (M + 2) / C_err = σ * (σ * r ^ (M + 2)) / C_err by ring]; gcongr)
  obtain ⟨V₀, W₀, hV₀, hW₀, hdiff0, hV₀2, hdef0⟩ := hstep_common M (deltaSeq a b 1)
    (lambdaSeq a b c 0) hd1_pos hM_le hl_M hrat_M (lambdaSeq_pos ha0 b c 0)
    UM ZM hUM hZM hdiffM hUM2 hdefM
  have hsum_m1 := (hsum_geom (M + 1)).trans hr_eps
  refine ⟨V₀, W₀, hV₀, hW₀, fun x ↦ ?_, fun x ↦ ?_, hdef0, fun x ↦ ?_⟩
  · exact pair_c1_tri (v := V₀) (w := W₀) (fun _ ↦ by ring) (fun _ ↦ by abel)
      ((hV₀.sub hv_cd).of_le one_le_two) ((hW₀.sub hw_cd).of_le one_le_two)
      (hv_cd.of_le one_le_two) (hw_cd.of_le one_le_two) (hdiff0 x) (hvw_1 x)
      (by linarith [hsum_m1.trans (min_le_left _ _), Real.sqrt_nonneg K])
  · have hrM_le_d0 : (r ^ (M + 1)) ^ (1 / 2 : ℝ) ≤ (deltaSeq a b 0) ^ (1 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (pow_nonneg hr0.le _) ?_ (by positivity)
      have hrM_lt : r ^ (M + 1) < deltaSeq a b 1 / (σ * r) :=
        (lt_div_iff₀ (mul_pos hσ0 hr0)).mpr (by
          calc r ^ (M + 1) * (σ * r) = σ * r ^ (M + 2) := by rw [pow_succ']; ring
            _ < deltaSeq a b 1 := hM_lt)
      exact hrM_lt.le.trans hd1_d0
    exact ⟨(hV₀2 x).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrM_le_d0
      (by positivity)) (lambdaSeq_pos ha0 b c 0).le),
      (hV₀2 x).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrM_le_d0
        (by positivity)) (lambdaSeq_pos ha0 b c 0).le)⟩
  · exact ⟨(hdiff0 x).1.trans (hsum_m1.trans (min_le_right _ _)),
      (hdiff0 x).2.2.1.trans (hsum_m1.trans (min_le_right _ _))⟩


end Papers.arxiv_2403_09356

end
end
