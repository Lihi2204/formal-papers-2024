module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v3), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.HomogeneousAux
public import PaperLib.Analysis.ODE.CompactExit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NCF Gradient-Flow Convergence, Blowup Rate, and Positive Lower Bounds

Formalization of the Neural Correlation Function (NCF) gradient-flow convergence dichotomy
(Lemma 2) and norm lower-bound/trace lemma (Lemma 19) from
Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks
for Small Initializations"*, `arXiv:2403.08121v3` (2025), verified under standard Lean axioms:
1. **O-minimal definability & KŁ Cauchy bound**: `isDefinableFun_normalizedNCF`,
   `hasDerivWithinAt_normalizedNCF_flow`, `normalizedNCF_flow_deriv`,
   `hasDerivWithinAt_unitDir_flow`, `unitDir_flow_deriv`, `kl_unitDir_cauchy_of_flow`,
   `limit_direction_isNonnegSphereKKTPoint*`.
2. **Positive-NCF finite-time blowup**: `not_global_ncf_flow_of_pos` and `ncf_blowup_rate_of_ico`.
3. **Lemma 2 dichotomy & counterexamples**: `lemma_ncf_convg_ico`, `lemma_ncf_convg_global`,
   `lemma_ncf_convg`, `ncf_convg_zero_limit_nonneg_kkt_counterexample*`.
4. **Lemma 19**: `lemma_low_bd_U_global`, `lemma_low_bd_U_ico`, and `lemma_low_bd_U`.

## Source correspondence & errata

- `\label{ncf_convg}` (`main.tex:184–195`) & Appendix B.1 (`641–888`): `lemma_ncf_convg*`,
  `isDefinableFun_normalizedNCF`, `kl_unitDir_cauchy_of_flow`, `not_global_ncf_flow_of_pos`,
  `ncf_blowup_rate_of_ico`, `limit_direction_isNonnegSphereKKTPoint`.
- `\label{low_bd_U}` (`main.tex:890–936`): `lemma_low_bd_U_global`, `lemma_low_bd_U_ico`,
  `lemma_low_bd_U`.
- **Erratum — Lemma 2(2) (`main.tex:192, 843`)**: The source claims unconditionally that whenever a
  global NCF flow has directional limit `lim_{t→∞} u(t)/‖u(t)‖`, that limit is a non-negative KKT
  point. This fails when `u(t) → 0` (`H(x; w) = -w₀³`, `X = [[1]]`, `z = [1]`,
  `u(t) = (1 + 3t)⁻¹ [1]`), refuted by `ncf_convg_zero_limit_nonneg_kkt_counterexample`.
  `lemma_ncf_convg_global` and `lemma_ncf_convg` prove the repaired dichotomy.
-/

public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Interval

namespace Papers.arxiv_2403_08121

/-! ### 1. Definability of `normalizedNCF`, Flow Derivatives, and KŁ Cauchy Lemma -/

section DefinabilityAndDerivs

private lemma isDefinableFun_finset_sum_local {D : Real.OMinimalStructure} {ι : Type*} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ i ∈ s, D.IsDefinableFun U (F i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Real.OMinimalStructure.IsDefinableFun.const hU 0
  | insert a t ha ih =>
      exact ((hF a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
          simp [Finset.sum_insert ha]

private lemma norm_sq_toLp_local {k : ℕ} (x : Fin k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin k, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma mem_image_ofLp_iff_local {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin k))}
    (x : Fin k → ℝ) : x ∈ WithLp.ofLp '' Ω ↔ WithLp.toLp 2 x ∈ Ω :=
  ⟨fun ⟨_, hz, heq⟩ ↦ heq ▸ hz, fun hx ↦ ⟨WithLp.toLp 2 x, hx, rfl⟩⟩

private lemma isDefinable_exterior_ball (D : Real.OMinimalStructure) (k : ℕ) :
    D.IsDefinable (WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin k) | 1 < ‖x‖}) := by
  refine (Real.OMinimalStructure.IsDefinable.poly_le D
    (∑ i : Fin k, MvPolynomial.X i ^ 2) 1).compl.of_eq ?_
  ext x; rw [mem_compl_iff, mem_ofPred_eq, mem_image_ofLp_iff_local, not_le]
  simp only [map_sum, map_pow, MvPolynomial.eval_X, map_one]
  change 1 < ∑ i, x i ^ 2 ↔ 1 < ‖WithLp.toLp 2 x‖
  rw [← norm_sq_toLp_local]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 x)],
    fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 x)]⟩

private lemma isDefinableFun_log_Ioi_local {D : Real.OMinimalStructure}
    (hD : D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0))) :
    D.IsDefinableFun {t : Fin 1 → ℝ | 0 < t 0} (fun t ↦ Real.log (t 0)) := by
  rw [Real.OMinimalStructure.isDefinableFun_iff] at hD ⊢
  refine (hD.preimage_coord ![(1 : Fin 2), 0]).of_eq ?_
  ext z
  change (Fin.init (z ∘ ![(1 : Fin 2), 0]) ∈ Set.univ ∧
      (z ∘ ![(1 : Fin 2), 0]) (Fin.last 1) =
        Real.exp (Fin.init (z ∘ ![(1 : Fin 2), 0]) 0)) ↔ 0 < z 0 ∧ z 1 = Real.log (z 0)
  have h0 : Fin.init (z ∘ ![(1 : Fin 2), 0]) 0 = z 1 := rfl
  have h1 : (z ∘ ![(1 : Fin 2), 0]) (Fin.last 1) = z 0 := rfl
  rw [h0, h1]; simp only [mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ Real.exp_pos _, by rw [h, Real.log_exp]⟩,
    fun ⟨_, hlog⟩ ↦ by rw [hlog, Real.exp_log ‹_›]⟩

/-- On the exterior domain `Ω = {x | 1 < ‖x‖}`, the shifted normalized NCF
`w ↦ f_bar - normalizedNCF L z X H (WithLp.toLp 2 w)` is definable in an o-minimal structure
`D` expanding `exp` in which `H` is definable. -/
theorem isDefinableFun_normalizedNCF {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (f_bar : ℝ) :
    ∃ D : Real.OMinimalStructure,
      D.IsDefinableFun (WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin k) | 1 < ‖x‖})
        (fun w : Fin k → ℝ ↦ f_bar - normalizedNCF L z X H (WithLp.toLp 2 w)) := by
  obtain ⟨D, hD_exp, hD_H⟩ := hH.definable_exp; refine ⟨D, ?_⟩
  let U : Set (Fin k → ℝ) := WithLp.ofLp '' {x : EuclideanSpace ℝ (Fin k) | 1 < ‖x‖}
  have hU : D.IsDefinable U := isDefinable_exterior_ball D k
  have hsum : D.IsDefinableFun U (fun w : Fin k → ℝ ↦ ∑ i : Fin k, w i ^ 2) :=
    (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial D hU
      (∑ i : Fin k, MvPolynomial.X i ^ 2)).congr fun _ _ ↦ by
        simp only [map_sum, map_pow, MvPolynomial.eval_X]
  have hsum_pos : ∀ w ∈ U, (0 : ℝ) < ∑ i : Fin k, w i ^ 2 := fun w hw ↦ by
    rw [mem_image_ofLp_iff_local] at hw; rw [← norm_sq_toLp_local w]
    exact sq_pos_of_pos (zero_lt_one.trans hw)
  have hlog_sum := ((isDefinableFun_log_Ioi_local hD_exp).comp_map
    (f := fun w : Fin k → ℝ ↦ ![∑ i : Fin k, w i ^ 2])
    ⟨hU, fun i ↦ by fin_cases i; exact hsum⟩ fun w hw ↦ hsum_pos w hw).congr fun _ _ ↦ rfl
  have hexp_arg := (Real.OMinimalStructure.IsDefinableFun.const hU (L / 2)).mul hlog_sum
  have hpow_def := (hD_exp.comp_map
    (f := fun w : Fin k → ℝ ↦ ![(L / 2) * Real.log (∑ i : Fin k, w i ^ 2)])
    ⟨hU, fun i ↦ by fin_cases i; exact hexp_arg⟩ fun _ _ ↦ mem_univ _).congr fun _ _ ↦ rfl
  have hnormL_def : D.IsDefinableFun U (fun w : Fin k → ℝ ↦ ‖WithLp.toLp 2 w‖ ^ L) :=
    hpow_def.congr fun w hw ↦ by
      dsimp only [Function.comp_def]; rw [mem_image_ofLp_iff_local] at hw
      rw [← norm_sq_toLp_local w, Real.log_pow, Real.rpow_def_of_pos (zero_lt_one.trans hw)]
      congr 1; push_cast; ring
  have hncf_univ : D.IsDefinableFun Set.univ (fun w : Fin k → ℝ ↦ ncf z X H (WithLp.toLp 2 w)) :=
    (isDefinableFun_finset_sum_local (Real.OMinimalStructure.IsDefinable.univ D k) Finset.univ
      fun i _ ↦ (Real.OMinimalStructure.IsDefinableFun.const
        (Real.OMinimalStructure.IsDefinable.univ D k) (z.ofLp i)).mul (hD_H (X i))).congr
      fun w _ ↦ (ncf_apply z X H (WithLp.toLp 2 w)).symm
  have hnorm_ncf := ((hncf_univ.mono hU (subset_univ _)).div hnormL_def fun w hw ↦ by
    rw [mem_image_ofLp_iff_local] at hw
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans hw) L).ne').congr
    fun w _ ↦ (normalizedNCF_apply L z X H (WithLp.toLp 2 w)).symm
  exact (Real.OMinimalStructure.IsDefinableFun.const hU f_bar).sub hnorm_ncf

/-- Within-set derivative of `normalizedNCF L z X H ∘ u` along an NCF gradient flow at any
nonzero state `u t ≠ 0`. -/
theorem hasDerivWithinAt_normalizedNCF_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {s : Set ℝ} {t : ℝ} (hut : u t ≠ 0)
    (hu : HasDerivWithinAt u (gradient (ncf z X H) (u t)) s t) :
    HasDerivWithinAt (fun r ↦ normalizedNCF L z X H (u r))
      (‖VariationalAnalysis.sphericalGrad (ncf z X H) (u t)‖ ^ 2 / ‖u t‖ ^ L) s t := by
  have hd := (hasGradientAt_normalizedNCF hH z X hut).hasFDerivAt.comp_hasDerivWithinAt t hu
  refine hd.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
  conv_lhs =>
    rw [VariationalAnalysis.gradient_eq_radialGrad_add_sphericalGrad (ncf z X H) (u t)]
  rw [inner_add_right, show ⟪VariationalAnalysis.sphericalGrad (ncf z X H) (u t),
      VariationalAnalysis.radialGrad (ncf z X H) (u t)⟫_ℝ = 0 from by
    rw [real_inner_comm]; exact VariationalAnalysis.inner_radialGrad_sphericalGrad_eq_zero _ _]
  rw [zero_add, real_inner_self_eq_norm_sq, one_div, inv_mul_eq_div]

/-- Two-sided derivative of `normalizedNCF L z X H ∘ u` along an NCF gradient flow at any
nonzero state `u t ≠ 0`. -/
theorem normalizedNCF_flow_deriv {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hut : u t ≠ 0) (hu : HasDerivAt u (gradient (ncf z X H) (u t)) t) :
    HasDerivAt (fun r ↦ normalizedNCF L z X H (u r))
      (‖VariationalAnalysis.sphericalGrad (ncf z X H) (u t)‖ ^ 2 / ‖u t‖ ^ L) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢; exact hasDerivWithinAt_normalizedNCF_flow hH z X hut hu

/-- Within-set derivative of the unit direction `r ↦ ‖u r‖⁻¹ • u r` along an NCF gradient flow
at any nonzero state `u t ≠ 0`. -/
theorem hasDerivWithinAt_unitDir_flow {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (z : EuclideanSpace ℝ (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {s : Set ℝ} {t : ℝ} (hut : u t ≠ 0)
    (hu : HasDerivWithinAt u (gradient (ncf z X H) (u t)) s t) :
    HasDerivWithinAt (fun r ↦ ‖u r‖⁻¹ • u r)
      (‖u t‖⁻¹ • VariationalAnalysis.sphericalGrad (ncf z X H) (u t)) s t := by
  have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hut
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hut_pos 2).ne').comp_hasDerivWithinAt t hu.norm_sq
  dsimp only [Function.comp_def] at hsqrt; simp_rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hinv : HasDerivWithinAt (fun r ↦ ‖u r‖⁻¹)
      (-(⟪u t, gradient (ncf z X H) (u t)⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2) s t :=
    (hsqrt.inv hut_pos.ne').congr_deriv (by field_simp [hut_pos.ne'])
  refine (hinv.smul hu).congr_deriv ?_
  rw [VariationalAnalysis.sphericalGrad_apply, VariationalAnalysis.radialGrad_apply, smul_sub,
    smul_smul, real_inner_comm (u t),
    show -(⟪u t, gradient (ncf z X H) (u t)⟫_ℝ / ‖u t‖) / ‖u t‖ ^ 2 =
      -(‖u t‖⁻¹ * (⟪u t, gradient (ncf z X H) (u t)⟫_ℝ / ‖u t‖ ^ 2)) by field_simp [hut_pos.ne'],
    neg_smul, ← sub_eq_add_neg]

/-- Two-sided derivative of the unit direction `r ↦ ‖u r‖⁻¹ • u r` along an NCF gradient flow
at any nonzero state `u t ≠ 0`. -/
theorem unitDir_flow_deriv {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (z : EuclideanSpace ℝ (Fin n)) (X : Fin n → EuclideanSpace ℝ (Fin d))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ} (hut : u t ≠ 0)
    (hu : HasDerivAt u (gradient (ncf z X H) (u t)) t) :
    HasDerivAt (fun r ↦ ‖u r‖⁻¹ • u r)
      (‖u t‖⁻¹ • VariationalAnalysis.sphericalGrad (ncf z X H) (u t)) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢; exact hasDerivWithinAt_unitDir_flow z X hut hu

private lemma normalizedNCF_smul {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin k)) :
    normalizedNCF L z X H (c • x) = normalizedNCF L z X H x := by
  rw [normalizedNCF_apply, normalizedNCF_apply, ncf_apply, ncf_apply]
  have hsum : ∑ i : Fin n, z.ofLp i * H (X i) (c • x) =
      c ^ L * ∑ i : Fin n, z.ofLp i * H (X i) x := by
    simp only [hH.homogeneous _ c hc x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg x),
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc L).ne']

private lemma norm_sphericalGrad_ncf_smul {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖VariationalAnalysis.sphericalGrad (ncf z X H) (c • x)‖ =
      c ^ (L - 1) * ‖VariationalAnalysis.sphericalGrad (ncf z X H) x‖ := by
  have hgrad := (lemma_euler hH z X x).2.1 c hc.le
  have hrad : VariationalAnalysis.radialGrad (ncf z X H) (c • x) =
      c ^ (L - 1) • VariationalAnalysis.radialGrad (ncf z X H) x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [VariationalAnalysis.radialGrad_apply, VariationalAnalysis.radialGrad_apply, hgrad,
        inner_smul_left, RCLike.conj_to_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg hc.le, smul_smul, smul_smul]
      congr 1; field_simp [hc.ne', hx_pos.ne']
  rw [VariationalAnalysis.sphericalGrad_apply, VariationalAnalysis.sphericalGrad_apply, hgrad,
    hrad, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]

private lemma continuousOn_sphGrad {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {S : Set ℝ} (hu_cont : ContinuousOn u S) (hu_ne : ∀ s ∈ S, u s ≠ 0) :
    ContinuousOn (fun s ↦ VariationalAnalysis.sphericalGrad (ncf z X H) (u s)) S := by
  have hgrad := (locallyLipschitz_grad_ncf hH z X).continuous.comp_continuousOn hu_cont
  exact hgrad.sub (((ContinuousOn.inner (𝕜 := ℝ) hgrad hu_cont).div (hu_cont.norm.pow 2)
    fun s hs ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne s hs))).smul hu_cont)

private lemma continuousOn_sphericalGrad_norm_sq_div {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {S : Set ℝ} (hu_cont : ContinuousOn u S) (hu_ne : ∀ s ∈ S, u s ≠ 0) :
    ContinuousOn
      (fun s ↦ ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L) S :=
  ((continuousOn_sphGrad hH z X hu_cont hu_ne).norm.pow 2).div
    (hu_cont.norm.rpow continuousOn_const fun s hs ↦ Or.inl (norm_ne_zero_iff.mpr (hu_ne s hs)))
    fun s hs ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hu_ne s hs)) L).ne'

private lemma continuousOn_unitDir_and_sphGrad_div {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {S : Set ℝ}
    (hu_cont : ContinuousOn u S) (hu_ne : ∀ s ∈ S, u s ≠ 0) :
    ContinuousOn (fun s ↦ ‖u s‖⁻¹ • u s) S ∧
      ContinuousOn (fun s ↦ ‖u s‖⁻¹ • VariationalAnalysis.sphericalGrad (ncf z X H) (u s)) S :=
  have hinv := hu_cont.norm.inv₀ fun s hs ↦ norm_ne_zero_iff.mpr (hu_ne s hs)
  ⟨hinv.smul hu_cont, hinv.smul (continuousOn_sphGrad hH z X hu_cont hu_ne)⟩

private lemma monotoneOn_normalizedNCF_of_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {S : Set ℝ}
    (hS_conv : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → Icc a b ⊆ S)
    (hS_nhds : ∀ a ∈ S, ∀ b ∈ S, ∀ s ∈ Ioo a b, S ∈ 𝓝 s)
    (hu_ne : ∀ t ∈ S, u t ≠ 0)
    (hu : ∀ t ∈ S, HasDerivWithinAt u (gradient (ncf z X H) (u t)) S t) :
    MonotoneOn (fun t ↦ normalizedNCF L z X H (u t)) S := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ S := hS_conv a ha b hb hab
  have hu_cont : ContinuousOn u (Icc a b) :=
    fun s hs ↦ ((hu s (hsub hs)).mono hsub).continuousWithinAt
  have hf_cont : ContinuousOn (fun s ↦ normalizedNCF L z X H (u s)) (Icc a b) := fun s hs ↦
    (hasGradientAt_normalizedNCF hH z X (hu_ne s (hsub hs))).continuousAt.comp_continuousWithinAt
      (hu_cont s hs)
  have hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ normalizedNCF L z X H (u r))
      (‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L) s := fun s hs ↦
    normalizedNCF_flow_deriv hH z X (hu_ne s (hsub (Ioo_subset_Icc_self hs)))
      ((hu s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (hS_nhds a ha b hb s hs))
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont
    (fun s hs ↦ (hf_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hf_deriv s hs).deriv]; positivity)
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **KŁ Cauchy convergence for unit directions along an NCF gradient flow**: on any interval
`S` cofinal with a `NeBot` filter `F` on which `‖u t‖ ≥ η > 0` and `normalizedNCF L z X H (u t)`
converges to `f_bar`, the unit direction `‖u t‖⁻¹ • u t` is Cauchy and hence converges along
`F`. -/
theorem kl_unitDir_cauchy_of_flow {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {S : Set ℝ} {F : Filter ℝ} [F.NeBot]
    (hS_conv : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → Icc a b ⊆ S)
    (hS_nhds : ∀ a ∈ S, ∀ b ∈ S, ∀ s ∈ Ioo a b, S ∈ 𝓝 s)
    (hSF : S ∈ F) (hF_cof : ∀ a ∈ S, ∀ᶠ b in F, a ≤ b)
    (hu : ∀ t ∈ S, HasDerivWithinAt u (gradient (ncf z X H) (u t)) S t)
    {η f_bar : ℝ} (hη : 0 < η) (hnorm : ∀ t ∈ S, η ≤ ‖u t‖)
    (hlim : Tendsto (fun t ↦ normalizedNCF L z X H (u t)) F (𝓝 f_bar)) :
    ∃ u_star : EuclideanSpace ℝ (Fin k), Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) F (𝓝 u_star) := by
  have hu_ne : ∀ t ∈ S, u t ≠ 0 := fun t ht ↦ norm_pos_iff.mp (hη.trans_le (hnorm t ht))
  have hmono := monotoneOn_normalizedNCF_of_flow hH z X hS_conv hS_nhds hu_ne hu
  have hSF' : ∀ᶠ b in F, b ∈ S := hSF
  have hle_fbar : ∀ t ∈ S, normalizedNCF L z X H (u t) ≤ f_bar := fun t ht ↦
    ge_of_tendsto hlim ((hSF'.and (hF_cof t ht)).mono fun _ ⟨hb, htb⟩ ↦ hmono ht hb htb)
  by_cases hhit : ∃ t₀ ∈ S, normalizedNCF L z X H (u t₀) = f_bar
  · obtain ⟨t₀, ht₀, hft₀⟩ := hhit
    refine ⟨‖u t₀‖⁻¹ • u t₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hSF, hF_cof t₀ ht₀] with t₁ ht₁ ht₀₁
    rcases eq_or_lt_of_le ht₀₁ with rfl | hlt
    · rfl
    · have hsub : Icc t₀ t₁ ⊆ S := hS_conv t₀ ht₀ t₁ ht₁ hlt.le
      have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
        fun s hs ↦ ((hu s (hsub hs)).mono hsub).continuousWithinAt
      have hsph_cont := continuousOn_sphericalGrad_norm_sq_div hH z X hu_cont
        fun s hs ↦ hu_ne s (hsub hs)
      have hfn_cont : ContinuousOn (fun s ↦ normalizedNCF L z X H (u s)) (Icc t₀ t₁) := fun s hs ↦
        (hasGradientAt_normalizedNCF hH z X
          (hu_ne s (hsub hs))).continuousAt.comp_continuousWithinAt (hu_cont s hs)
      have hftc_N := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hfn_cont
        (fun s hs ↦ normalizedNCF_flow_deriv hH z X (hu_ne s (hsub (Ioo_subset_Icc_self hs)))
          ((hu s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (hS_nhds t₀ ht₀ t₁ ht₁ s hs)))
        ((uIcc_of_le hlt.le ▸ hsph_cont).intervalIntegrable)
      have hdiff0 : normalizedNCF L z X H (u t₁) - normalizedNCF L z X H (u t₀) = 0 := by
        rw [le_antisymm (hle_fbar t₁ ht₁) (hft₀ ▸ hmono ht₀ ht₁ hlt.le), hft₀, sub_self]
      rw [hdiff0] at hftc_N
      have hzero : ∀ s ∈ Icc t₀ t₁,
          ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L = 0 := by
        by_contra hnot; push Not at hnot; obtain ⟨c, hc, hne⟩ := hnot
        have := intervalIntegral.integral_pos hlt hsph_cont (fun _ _ ↦ by positivity)
          ⟨c, hc, lt_of_le_of_ne (by positivity) hne.symm⟩
        linarith
      have hftc_dir := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (continuousOn_unitDir_and_sphGrad_div hH z X hu_cont (fun s hs ↦ hu_ne s (hsub hs))).1
        (fun s hs ↦ by
          have hs_sub := hsub (Ioo_subset_Icc_self hs)
          have hnorm_pos := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hu_ne s hs_sub)) L
          have hsp0 : VariationalAnalysis.sphericalGrad (ncf z X H) (u s) = 0 := norm_eq_zero.mp
            (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
              (hzero s (Ioo_subset_Icc_self hs))).resolve_right hnorm_pos.ne'))
          simpa only [hsp0, smul_zero] using unitDir_flow_deriv z X (hu_ne s hs_sub)
            ((hu s hs_sub).hasDerivAt (hS_nhds t₀ ht₀ t₁ ht₁ s hs)))
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc_dir; exact (sub_eq_zero.mp hftc_dir.symm).symm
  · push Not at hhit
    have hlt_fbar : ∀ t ∈ S, normalizedNCF L z X H (u t) < f_bar := fun t ht ↦
      lt_of_le_of_ne (hle_fbar t ht) (hhit t ht)
    let g : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ f_bar - normalizedNCF L z X H x
    obtain ⟨D, hg_def⟩ := isDefinableFun_normalizedNCF hH z X f_bar
    obtain ⟨ν, hν, Ψ, hΨ_sm, _, hkl⟩ := lemma_desing_func D
      (isOpen_lt continuous_const continuous_norm) (fun _ hx ↦ hx) (f := g) hg_def one_pos one_pos
    let c₀ : ℝ := max 1 (2 / η)
    have hc₀ : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hc₀_norm : ∀ t ∈ S, 1 < ‖c₀ • u t‖ := fun t ht ↦ by
      rw [norm_smul, Real.norm_of_nonneg hc₀.le]
      have h1 : 2 / η * η ≤ c₀ * ‖u t‖ := mul_le_mul (le_max_right _ _) (hnorm t ht) hη.le hc₀.le
      rw [div_mul_cancel₀ _ hη.ne'] at h1; linarith
    have hg_diff : ∀ x : EuclideanSpace ℝ (Fin k), x ≠ 0 → DifferentiableAt ℝ g x := fun x hx ↦
      (hasGradientAt_normalizedNCF hH z X hx).differentiableAt.const_sub f_bar
    have hg_grad : ∀ x : EuclideanSpace ℝ (Fin k), x ≠ 0 →
        gradient g x = -gradient (normalizedNCF L z X H) x := fun x hx ↦ by
      have hfd : HasFDerivAt g (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
          (-((1 / ‖x‖ ^ L) • VariationalAnalysis.sphericalGrad (ncf z X H) x))) x :=
        ((hasFDerivAt_const f_bar x).sub
          (hasGradientAt_normalizedNCF hH z X hx).hasFDerivAt).congr_fderiv
          (by ext v; simp [InnerProductSpace.toDual_apply_apply])
      exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient.trans
        (by rw [(hasGradientAt_normalizedNCF hH z X hx).gradient])
    have hkl_u : ∀ t ∈ S, g (u t) < ν →
        1 ≤ deriv Ψ (g (u t)) * ‖u t‖ * ‖gradient (normalizedNCF L z X H) (u t)‖ := by
      intro t ht hgnu; let y := c₀ • u t
      have hy_ne : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hc₀_norm t ht))
      have hy_g : g y = g (u t) := by dsimp only [g, y]; rw [normalizedNCF_smul hH z X hc₀ (u t)]
      have hrad0 : VariationalAnalysis.radialGrad g y = 0 := by
        rw [VariationalAnalysis.radialGrad_apply, hg_grad y hy_ne, inner_neg_left,
          gradient_normalizedNCF hH z X hy_ne, inner_smul_left, RCLike.conj_to_real,
          VariationalAnalysis.inner_sphericalGrad_self_eq_zero, mul_zero, neg_zero, zero_div,
          zero_smul]
      have hkl_y := hkl y (hc₀_norm t ht) (hg_diff y hy_ne)
        ⟨hy_g ▸ sub_pos.mpr (hlt_fbar t ht), hy_g ▸ hgnu⟩
        (by rw [hrad0, norm_zero, mul_zero]; exact norm_nonneg _)
      have hnorm_prod : ‖y‖ * ‖gradient g y‖ =
          ‖u t‖ * ‖gradient (normalizedNCF L z X H) (u t)‖ := by
        have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr (hu_ne t ht)
        rw [hg_grad y hy_ne, norm_neg, gradient_normalizedNCF hH z X hy_ne,
          gradient_normalizedNCF hH z X (hu_ne t ht), norm_smul, norm_smul,
          norm_sphericalGrad_ncf_smul hH z X hc₀ (u t), norm_smul, Real.norm_of_nonneg hc₀.le,
          Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) L)),
          Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hut_pos.le L)),
          Real.mul_rpow hc₀.le hut_pos.le, Real.rpow_sub hc₀, Real.rpow_one, div_eq_mul_inv]
        field_simp [hc₀.ne', (Real.rpow_pos_of_pos hc₀ L).ne',
          (Real.rpow_pos_of_pos hut_pos L).ne']
      rwa [hy_g, mul_assoc, hnorm_prod, ← mul_assoc] at hkl_y
    have hcauchy_bound : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≤ t₂ → g (u t₁) < ν →
        dist (‖u t₁‖⁻¹ • u t₁) (‖u t₂‖⁻¹ • u t₂) ≤ Ψ (g (u t₁)) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂ hgnu₁
      have hsub : Icc t₁ t₂ ⊆ S := hS_conv t₁ ht₁ t₂ ht₂ ht₁₂
      have hu_cont : ContinuousOn u (Icc t₁ t₂) :=
        fun s hs ↦ ((hu s (hsub hs)).mono hsub).continuousWithinAt
      have hgnu : ∀ s ∈ Icc t₁ t₂, g (u s) ∈ Ioo 0 ν := fun s hs ↦
        ⟨sub_pos.mpr (hlt_fbar s (hsub hs)),
          by have hle := hmono ht₁ (hsub hs) hs.1; dsimp only [g] at hgnu₁ ⊢; linarith⟩
      have hg_cont : ContinuousOn (fun s ↦ g (u s)) (Icc t₁ t₂) := continuousOn_const.sub
        fun s hs ↦ (hasGradientAt_normalizedNCF hH z X
          (hu_ne s (hsub hs))).continuousAt.comp_continuousWithinAt (hu_cont s hs)
      have hPsi_cont : ContinuousOn (fun s ↦ Ψ (g (u s))) (Icc t₁ t₂) :=
        hΨ_sm.continuousOn.comp hg_cont fun s hs ↦ Ioo_subset_Ico_self (hgnu s hs)
      let φ' : ℝ → EuclideanSpace ℝ (Fin k) :=
        fun s ↦ ‖u s‖⁻¹ • VariationalAnalysis.sphericalGrad (ncf z X H) (u s)
      obtain ⟨hdir_cont, hφ'_cont⟩ :=
        continuousOn_unitDir_and_sphGrad_div hH z X hu_cont (fun s hs ↦ hu_ne s (hsub hs))
      have hftc_dir := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hdir_cont
        (fun s hs ↦ unitDir_flow_deriv z X (hu_ne s (hsub (Ioo_subset_Icc_self hs)))
          ((hu s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (hS_nhds t₁ ht₁ t₂ ht₂ s hs)))
        ((uIcc_of_le ht₁₂ ▸ hφ'_cont).intervalIntegrable)
      let ψ' : ℝ → ℝ := fun s ↦ deriv Ψ (g (u s)) *
          (‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L)
      have hψ'_cont : ContinuousOn ψ' (Icc t₁ t₂) :=
        ((hΨ_sm.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp hg_cont
          fun s hs ↦ hgnu s hs).mul
          (continuousOn_sphericalGrad_norm_sq_div hH z X hu_cont fun s hs ↦ hu_ne s (hsub hs))
      have hftc_Psi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hPsi_cont
        (fun s hs ↦ by
          have hs_mem := hsub (Ioo_subset_Icc_self hs)
          have hg_s := ((hasDerivAt_const s f_bar).sub (normalizedNCF_flow_deriv hH z X
            (hu_ne s hs_mem) ((hu s hs_mem).hasDerivAt
              (hS_nhds t₁ ht₁ t₂ ht₂ s hs)))).congr_deriv (zero_sub _)
          exact ((hΨ_sm.differentiableAt (hgnu s
            (Ioo_subset_Icc_self hs))).hasDerivAt.comp s hg_s).congr_deriv
            (by dsimp only [Pi.neg_apply, ψ']; ring))
        ((uIcc_of_le ht₁₂ ▸ hψ'_cont.neg).intervalIntegrable)
      have hnorm_le_psi : ∀ s ∈ Icc t₁ t₂, ‖φ' s‖ ≤ ψ' s := fun s hs ↦ by
        have hs_mem := hsub hs; have hus_pos : 0 < ‖u s‖ := norm_pos_iff.mpr (hu_ne s hs_mem)
        have hnorm_phi : ‖φ' s‖ =
            ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ / ‖u s‖ := by
          dsimp only [φ']
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hus_pos.le), inv_mul_eq_div]
        have hnorm_grad : ‖gradient (normalizedNCF L z X H) (u s)‖ =
            ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ / ‖u s‖ ^ L := by
          rw [gradient_normalizedNCF hH z X (hu_ne s hs_mem), norm_smul,
            Real.norm_of_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hus_pos.le L)),
            one_div, inv_mul_eq_div]
        have hmul := mul_le_mul_of_nonneg_right (hkl_u s hs_mem (hgnu s hs).2)
          (div_nonneg (norm_nonneg (VariationalAnalysis.sphericalGrad (ncf z X H) (u s)))
            hus_pos.le)
        rw [one_mul, ← hnorm_phi] at hmul
        refine hmul.trans_eq ?_; dsimp only [ψ']; rw [hnorm_grad, hnorm_phi]
        field_simp [hus_pos.ne', (Real.rpow_pos_of_pos hus_pos L).ne']
      have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := φ') ht₁₂
      have hint_mono := intervalIntegral.integral_mono_on (μ := volume) ht₁₂
        ((uIcc_of_le ht₁₂ ▸ hφ'_cont.norm).intervalIntegrable)
        ((uIcc_of_le ht₁₂ ▸ hψ'_cont).intervalIntegrable) hnorm_le_psi
      have hpsi_val : ∫ s in t₁..t₂, ψ' s = Ψ (g (u t₁)) - Ψ (g (u t₂)) := by
        simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hftc_Psi; linarith
      have hPsi2_nn := hΨ_sm.nonneg (Ioo_subset_Ico_self (hgnu t₂ ⟨ht₁₂, le_rfl⟩))
      rw [dist_comm, dist_eq_norm, ← hftc_dir]; linarith
    have hg_zero : Tendsto (fun t ↦ g (u t)) F (𝓝 0) := by
      simpa only [g, sub_self] using (tendsto_const_nhds (x := f_bar)).sub hlim
    have hPsi_zero : Tendsto (fun t ↦ Ψ (g (u t))) F (𝓝 0) :=
      (by simpa only [hΨ_sm.map_zero] using (hΨ_sm.continuousOn 0 ⟨le_rfl, hν⟩).tendsto :
        Tendsto Ψ (𝓝[Ico 0 ν] 0) (𝓝 0)).comp (tendsto_nhdsWithin_iff.mpr ⟨hg_zero, by
          filter_upwards [hSF, hg_zero.eventually (Iio_mem_nhds hν)] with t ht hlt
          exact ⟨(sub_pos.mpr (hlt_fbar t ht)).le, hlt⟩⟩)
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    refine ⟨(fun t ↦ ‖u t‖⁻¹ • u t) '' {t | t ∈ S ∧ g (u t) < ν ∧ Ψ (g (u t)) < ε / 2},
      image_mem_map (Filter.inter_mem hSF (Filter.inter_mem (hg_zero.eventually (Iio_mem_nhds hν))
        (hPsi_zero.eventually (Iio_mem_nhds (half_pos hε))))),
      ?_⟩
    rintro _ ⟨t₁, ⟨ht₁S, ht₁ν, _⟩, rfl⟩ _ ⟨t₂, ⟨ht₂S, ht₂ν, _⟩, rfl⟩
    rcases le_total t₁ t₂ with h12 | h21
    · exact (hcauchy_bound t₁ ht₁S t₂ ht₂S h12 ht₁ν).trans_lt (by linarith)
    · rw [dist_comm]; exact (hcauchy_bound t₂ ht₂S t₁ ht₁S h21 ht₂ν).trans_lt (by linarith)

end DefinabilityAndDerivs

/-! ### 2. Positive-NCF Blowup, Rate, and KKT Limit Characterization -/

section BlowupAndKKT

private lemma integral_nonpos_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume a b) (hf_le : ∀ s ∈ Icc a b, f s ≤ 0) :
    ∫ s in a..b, f s ≤ 0 :=
  (intervalIntegral.integral_mono_on hab hf_int intervalIntegrable_const hf_le).trans_eq
    intervalIntegral.integral_zero

private lemma grad_ncf_zero_of_two_lt {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : gradient (ncf z X H) 0 = 0 := by
  have h1 := (lemma_euler hH.toIsSmoothHomogeneousNet z X 0).2.1 0 le_rfl
  simpa [Real.zero_rpow (by linarith [hH.two_lt_deg] : L - 1 ≠ 0)] using h1

private lemma eq_zero_of_ncf_flow_hit_zero {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (gradient (ncf z X H) (u s)) (Icc 0 t) s)
    (hut : u t = 0) : ∀ s ∈ Icc 0 t, u s = 0 := by
  let v := fun w ↦ -gradient (ncf z X H) w
  have hv_lip : LocallyLipschitzOn univ v := fun w _ ↦ by
    obtain ⟨K, s, hs, hK⟩ := locallyLipschitz_grad_ncf hH.toIsSmoothHomogeneousNet z X w
    rw [nhdsWithin_univ]
    exact ⟨K, s, hs, fun x hx y hy ↦ by
      simpa only [v, edist_dist, dist_eq_norm, neg_sub_neg, norm_sub_rev] using hK hx hy⟩
  let w : ℝ → EuclideanSpace ℝ (Fin k) := fun r ↦ u (t - r)
  have hw_sol : ODE.IsLocalForwardODESol v univ 0 t w := by
    refine ⟨ht, by simp [w, hut], fun _ _ ↦ mem_univ _, fun r hr ↦ ?_⟩
    have hmaps : MapsTo (fun s : ℝ ↦ t - s) (Icc 0 t) (Icc 0 t) :=
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa only [w, Function.comp_def, neg_smul, one_smul, v] using
      (hu (t - r) (hmaps hr)).scomp r ((hasDerivAt_id' r).const_sub t).hasDerivWithinAt hmaps
  have hz_sol : ODE.IsLocalForwardODESol v univ 0 t (fun _ ↦ 0) :=
    ⟨ht, rfl, fun _ _ ↦ mem_univ _, fun r _ ↦ by
      rw [(show v 0 = 0 from by simp [v, grad_ncf_zero_of_two_lt hH z X])]
      exact (hasDerivAt_const r (0 : EuclideanSpace ℝ (Fin k))).hasDerivWithinAt⟩
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hw_sol hz_sol
  intro s hs; simpa [w] using heq (x := t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma hasDerivAt_norm_rpow_two_sub {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)} {t : ℝ}
    (hut : u t ≠ 0) (hu : HasDerivAt u (gradient (ncf z X H) (u t)) t) :
    HasDerivAt (fun r ↦ ‖u r‖ ^ (2 - L)) (-L * (L - 2) * normalizedNCF L z X H (u t)) t := by
  have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hut
  have hrpow := (Real.hasDerivAt_rpow_const (p := (2 - L) / 2)
    (Or.inl (pow_pos hut_pos 2).ne')).comp t (hasDerivAt_norm_sq_ncf_flow hH z X hu)
  have hfn : ((fun x : ℝ ↦ x ^ ((2 - L) / 2)) ∘ fun r ↦ ‖u r‖ ^ 2) =
      fun r ↦ ‖u r‖ ^ (2 - L) := funext fun r ↦ by
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast ‖u r‖ 2, ← Real.rpow_mul (norm_nonneg (u r))]; congr 1; push_cast; ring
  rw [hfn] at hrpow; refine hrpow.congr_deriv ?_
  rw [normalizedNCF_apply, ← Real.rpow_natCast ‖u t‖ 2, ← Real.rpow_mul hut_pos.le,
    show ((2 : ℕ) : ℝ) * ((2 - L) / 2 - 1) = -L by push_cast; ring, Real.rpow_neg hut_pos.le]
  field_simp [(Real.rpow_pos_of_pos hut_pos L).ne']; ring

/-- **Impossibility of global forward NCF flows with positive NCF**: under `IsHomogeneousNet L H`
(`2 < L`), no global forward NCF gradient flow can satisfy `0 < ncf z X H (u t₀)` at any time
`t₀ ≥ 0`. -/
theorem not_global_ncf_flow_of_pos {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (gradient (ncf z X H) (u t)) (Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hpos : 0 < ncf z X H (u t₀)) : False := by
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  have hL0 : 0 < L := by linarith [hH.two_lt_deg]
  have hu_ici : ∀ t ∈ Ici t₀, HasDerivWithinAt u (gradient (ncf z X H) (u t)) (Ici t₀) t :=
    fun t ht ↦ (hu t (ht₀.trans ht)).mono (Ici_subset_Ici.mpr ht₀)
  have hpos_ge : ∀ t ≥ t₀, ncf z X H (u t₀) ≤ ncf z X H (u t) ∧ ‖u t₀‖ ≤ ‖u t‖ := fun t ht ↦
    let h := lemma_pos_init_Ici hH.toIsSmoothHomogeneousNet z X ht hu_ici hpos; ⟨h.1, h.2.2⟩
  have hut₀_pos : 0 < ‖u t₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h := (lemma_euler hH.toIsSmoothHomogeneousNet z X 0).1
    rw [inner_zero_right] at h
    rw [h0, (mul_eq_zero.mp h.symm).resolve_left hL0.ne'] at hpos; exact lt_irrefl 0 hpos
  have hu_ne : ∀ t ∈ Ici t₀, u t ≠ 0 :=
    fun t ht ↦ norm_pos_iff.mp (hut₀_pos.trans_le (hpos_ge t ht).2)
  have hmono : MonotoneOn (fun t ↦ normalizedNCF L z X H (u t)) (Ici t₀) :=
    monotoneOn_normalizedNCF_of_flow hH.toIsSmoothHomogeneousNet z X
      (fun _ ha _ _ _ ↦ Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))
      (fun _ (ha : t₀ ≤ _) _ _ _ hs ↦ Ici_mem_nhds (ha.trans_lt hs.1)) hu_ne hu_ici
  let γ : ℝ := normalizedNCF L z X H (u t₀)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; rw [normalizedNCF_apply]; exact div_pos hpos (Real.rpow_pos_of_pos hut₀_pos L)
  have hC_pos : 0 < L * (L - 2) * γ := by positivity
  let t₁ : ℝ := t₀ + (‖u t₀‖ ^ (2 - L) + 1) / (L * (L - 2) * γ)
  have ht₀₁ : t₀ < t₁ := lt_add_of_pos_right t₀ (div_pos (by positivity) hC_pos)
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    fun s hs ↦ ((hu_ici s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hpow_cont : ContinuousOn (fun s ↦ ‖u s‖ ^ (2 - L)) (Icc t₀ t₁) :=
    hu_cont.norm.rpow continuousOn_const fun s hs ↦ Or.inl (norm_ne_zero_iff.mpr (hu_ne s hs.1))
  have hderiv_cont : ContinuousOn (fun s ↦ -L * (L - 2) * normalizedNCF L z X H (u s))
      (Icc t₀ t₁) := continuousOn_const.mul fun s hs ↦
    (hasGradientAt_normalizedNCF hH.toIsSmoothHomogeneousNet z X
      (hu_ne s hs.1)).continuousAt.comp_continuousWithinAt (hu_cont s hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀₁.le hpow_cont
    (fun s hs ↦ hasDerivAt_norm_rpow_two_sub hH.toIsSmoothHomogeneousNet z X
      (hu_ne s hs.1.le) ((hu_ici s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)))
    ((uIcc_of_le ht₀₁.le ▸ hderiv_cont).intervalIntegrable)
  have hint_le : ∫ s in t₀..t₁, -L * (L - 2) * normalizedNCF L z X H (u s) ≤
      ∫ _ in t₀..t₁, (-L * (L - 2) * γ) :=
    intervalIntegral.integral_mono_on ht₀₁.le
      ((uIcc_of_le ht₀₁.le ▸ hderiv_cont).intervalIntegrable)
      intervalIntegrable_const fun _ hs ↦ by have := hmono le_rfl hs.1 hs.1; nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hpos_t₁ := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hu_ne t₁ ht₀₁.le)) (2 - L)
  have hval : (t₁ - t₀) * (-L * (L - 2) * γ) = -(‖u t₀‖ ^ (2 - L) + 1) := by
    dsimp only [t₁]; rw [add_sub_cancel_left]; field_simp [hL0.ne', hL2.ne', hγ_pos.ne']
  linarith

private lemma tendsto_norm_rpow_blowup_inv_mem_ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop) :
    (∀ t ∈ Ico 0 T_star, u t ≠ 0) ∧ ∃ t₀ ∈ Ico 0 T_star, 0 < ncf z X H (u t₀) := by
  have hne : ∀ t ∈ Ico 0 T_star, u t ≠ 0 := fun t ht h0 ↦ by
    have hu_loc := hu.restrict_Icc ht.1 ht.2
    have hu0 : u 0 = 0 := eq_zero_of_ncf_flow_hit_zero hH z X ht.1
      (fun _ hs ↦ hu_loc.hasDerivWithinAt hs) h0 0 ⟨le_rfl, ht.1⟩
    have hz_sol : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star (fun _ ↦ 0) :=
      ⟨hu.pos, hu0.symm.trans hu.apply_zero, fun _ _ ↦ mem_univ _, fun s _ ↦ by
        rw [grad_ncf_zero_of_two_lt hH z X]
        exact (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin k))).hasDerivWithinAt⟩
    have heq := ODE.eqOn_Ico_of_locallyLipschitzOn
      (locallyLipschitz_grad_ncf hH.toIsSmoothHomogeneousNet z X).locallyLipschitzOn hu hz_sol
    exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds.congr' <|
      Filter.Eventually.mono (Ico_mem_nhdsLT hu.pos) fun s hs ↦ by
        rw [heq hs, norm_zero]) hblow
  refine ⟨hne, ?_⟩
  by_contra hnonpos; push Not at hnonpos
  have hle0 : ∀ t ∈ Ico 0 T_star, ‖u t‖ ≤ ‖u 0‖ := fun t ht ↦ by
    have hu_loc := hu.restrict_Icc ht.1 ht.2
    have hsub := norm_sq_ncf_flow_sub_eq_integral hH.toIsSmoothHomogeneousNet z X ht.1
      fun _ hs ↦ hu_loc.hasDerivWithinAt hs
    have hcont : ContinuousOn (fun s ↦ ncf z X H (u s)) (Icc 0 t) :=
      (differentiable_ncf hH.toIsSmoothHomogeneousNet z X).continuous.comp_continuousOn
        hu_loc.continuousOn
    have hint_le : ∫ s in (0 : ℝ)..t, ncf z X H (u s) ≤ 0 :=
      integral_nonpos_of_le ht.1 ((uIcc_of_le ht.1 ▸ hcont).intervalIntegrable)
        fun s hs ↦ hnonpos s ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hL0 : 0 < L := by linarith [hH.two_lt_deg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  obtain ⟨t, ht_ico, ht_gt⟩ := (Filter.Eventually.and (Ico_mem_nhdsLT hu.pos)
    (hblow.eventually (eventually_gt_atTop ‖u 0‖))).exists
  linarith [hle0 t ht_ico]

/-- **Blowup lower-bound rate for finite-time NCF flows**: any maximal forward solution on
`[0, T_star)` with `‖u t‖ → ∞` as `t → T_star⁻` satisfies `u t ≠ 0` on `[0, T_star)` and
`κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖` for some `κ > 0`. -/
theorem ncf_blowup_rate_of_ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop) :
    (∀ t ∈ Ico 0 T_star, u t ≠ 0) ∧
      ∃ κ > (0 : ℝ), ∀ t ∈ Ico 0 T_star, κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖ := by
  obtain ⟨hne, t₀, ht₀, hncf_pos⟩ := tendsto_norm_rpow_blowup_inv_mem_ico hH z X hu hblow
  refine ⟨hne, ?_⟩
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  have hL0 : 0 < L := by linarith [hH.two_lt_deg]
  have hN_t₀ : 0 < normalizedNCF L z X H (u t₀) := by
    rw [normalizedNCF_apply]
    exact div_pos hncf_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t₀ ht₀)) L)
  have hB_pos : 0 < ‖z‖ * sphereOutputSup X H := lt_of_lt_of_le hN_t₀
    ((le_abs_self _).trans (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X _))
  let C : ℝ := L * (L - 2) * (‖z‖ * sphereOutputSup X H)
  have hC_pos : 0 < C := by positivity
  let κ : ℝ := C ^ (-(L - 2)⁻¹)
  refine ⟨κ, Real.rpow_pos_of_pos hC_pos _, fun t ht ↦ ?_⟩
  have hle_diff : ∀ t₁ ∈ Ico t T_star,
      ‖u t‖ ^ (2 - L) ≤ ‖u t₁‖ ^ (2 - L) + C * (t₁ - t) := fun t₁ ht₁ ↦ by
    have hsub : Icc t t₁ ⊆ Ico 0 T_star := fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2.trans_lt ht₁.2⟩
    have hu_cont : ContinuousOn u (Icc t t₁) :=
      fun s hs ↦ ((hu.hasDerivWithinAt (hsub hs)).mono hsub).continuousWithinAt
    have hpow_cont : ContinuousOn (fun s ↦ ‖u s‖ ^ (2 - L)) (Icc t t₁) :=
      hu_cont.norm.rpow continuousOn_const
        fun s hs ↦ Or.inl (norm_ne_zero_iff.mpr (hne s (hsub hs)))
    have hderiv_cont : ContinuousOn (fun s ↦ -L * (L - 2) * normalizedNCF L z X H (u s))
        (Icc t t₁) := continuousOn_const.mul fun s hs ↦
      (hasGradientAt_normalizedNCF hH.toIsSmoothHomogeneousNet z X
        (hne s (hsub hs))).continuousAt.comp_continuousWithinAt (hu_cont s hs)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁.1 hpow_cont
      (fun s hs ↦ hasDerivAt_norm_rpow_two_sub hH.toIsSmoothHomogeneousNet z X
        (hne s (hsub (Ioo_subset_Icc_self hs)))
        ((hu.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Ico_mem_nhds (ht.1.trans_lt hs.1) (hs.2.trans ht₁.2))))
      ((uIcc_of_le ht₁.1 ▸ hderiv_cont).intervalIntegrable)
    have hint_ge : ∫ _ in t..t₁, (-C) ≤
        ∫ s in t..t₁, -L * (L - 2) * normalizedNCF L z X H (u s) :=
      intervalIntegral.integral_mono_on ht₁.1 intervalIntegrable_const
        ((uIcc_of_le ht₁.1 ▸ hderiv_cont).intervalIntegrable) fun s _ ↦ by
          have := (le_abs_self _).trans (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u s))
          dsimp only [C]; nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge; linarith
  have hlim_pow : Tendsto (fun t₁ ↦ ‖u t₁‖ ^ (2 - L) + C * (t₁ - t)) (𝓝[<] T_star)
      (𝓝 (0 + C * (T_star - t))) :=
    (((tendsto_rpow_neg_atTop hL2).comp hblow).congr fun t₁ ↦ by
        dsimp only [Function.comp_def]; rw [neg_sub]).add
      ((tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds)).mono_left nhdsWithin_le_nhds)
  have hbound : ‖u t‖ ^ (2 - L) ≤ C * (T_star - t) := by
    simpa only [zero_add] using ge_of_tendsto hlim_pow
      (Filter.Eventually.mono (Ico_mem_nhdsLT ht.2) fun t₁ ht₁ ↦ hle_diff t₁ ht₁)
  have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr (hne t ht)
  have hT_pos : 0 < T_star - t := sub_pos.mpr ht.2
  have hrpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hut_pos _) hbound
    (neg_nonpos.mpr (inv_nonneg.mpr hL2.le))
  have hlhs : (‖u t‖ ^ (2 - L)) ^ (-(L - 2)⁻¹) = ‖u t‖ := by
    rw [← Real.rpow_mul hut_pos.le, show (2 - L) * -(L - 2)⁻¹ = (L - 2) * (L - 2)⁻¹ by ring,
      mul_inv_cancel₀ hL2.ne', Real.rpow_one]
  have hrhs : (C * (T_star - t)) ^ (-(L - 2)⁻¹) = κ / (T_star - t) ^ (1 / (L - 2)) := by
    rw [Real.mul_rpow hC_pos.le hT_pos.le, one_div, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
  linarith

private lemma ncf_norm_rpow_le_normalizedNCF_deriv_of_not_kkt {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {F : Filter ℝ} {u_star : EuclideanSpace ℝ (Fin k)}
    (hlim : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) F (𝓝 u_star))
    (hne : ∀ᶠ t in F, u t ≠ 0)
    (hnkkt : gradient (ncf z X H) u_star ≠ (L * ncf z X H u_star) • u_star) :
    ∃ c > (0 : ℝ), ∀ᶠ t in F,
      c * ‖u t‖ ^ (L - 2) ≤
        ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u t)‖ ^ 2 / ‖u t‖ ^ L := by
  let v : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ ‖u t‖⁻¹ • u t
  let g_res : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun w ↦ gradient (ncf z X H) w - (L * ncf z X H w) • w
  let γ : ℝ := ‖g_res u_star‖
  have hγ : 0 < γ := norm_pos_iff.mpr (sub_ne_zero.mpr hnkkt)
  have hg_cont : Continuous g_res := (locallyLipschitz_grad_ncf hH z X).continuous.sub
    ((continuous_const.mul (locallyLipschitz_ncf hH z X).continuous).smul continuous_id)
  have hev_ge : ∀ᶠ t in F, γ / 2 ≤ ‖g_res (v t)‖ :=
    (((hg_cont.norm.tendsto u_star).comp hlim).eventually
      (Ioi_mem_nhds (half_lt_self hγ))).mono fun _ ht ↦ ht.le
  refine ⟨(γ / 2) ^ 2, sq_pos_of_pos (half_pos hγ), ?_⟩
  filter_upwards [hne, hev_ge] with t hut hge
  have hut_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hut
  have hu_eq : u t = ‖u t‖ • v t := by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hut_pos.ne', one_smul]
  have hgrad_u : gradient (ncf z X H) (u t) = ‖u t‖ ^ (L - 1) • gradient (ncf z X H) (v t) := by
    conv_lhs => rw [hu_eq]
    exact (lemma_euler hH z X (v t)).2.1 ‖u t‖ hut_pos.le
  have hncf_u : ncf z X H (u t) = ‖u t‖ ^ L * ncf z X H (v t) := by
    have hext : ncf z X H (u t) = normalizedNCF L z X H (u t) * ‖u t‖ ^ L := by
      rw [normalizedNCF_apply, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hut_pos L).ne']
    have hsm : normalizedNCF L z X H (u t) = ncf z X H (v t) := by
      conv_lhs => rw [hu_eq, normalizedNCF_smul hH z X hut_pos (v t)]
      have hv_norm : ‖v t‖ = 1 := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hut_pos.le),
          inv_mul_cancel₀ hut_pos.ne']
      rw [normalizedNCF_apply, hv_norm, Real.one_rpow, div_one]
    rw [hext, hsm, mul_comm]
  have hsp_eq : ‖u t‖ ^ (1 - L) • VariationalAnalysis.sphericalGrad (ncf z X H) (u t) =
      g_res (v t) := by
    have h4 := congrArg (fun x ↦ ‖u t‖ • x)
      ((gradient_normalizedNCF hH z X hut).symm.trans (gradient_normalizedNCF_eq_sub hH z X hut))
    rw [smul_smul, smul_sub, smul_smul, smul_smul, hgrad_u, smul_smul, hncf_u] at h4
    have hc1 : ‖u t‖ * (1 / ‖u t‖ ^ L) = ‖u t‖ ^ (1 - L) := by
      rw [one_div, Real.rpow_sub hut_pos, Real.rpow_one, div_eq_mul_inv]
    have hc2 : ‖u t‖ * ‖u t‖ ^ (-L) * ‖u t‖ ^ (L - 1) = 1 := by
      rw [Real.rpow_neg hut_pos.le, Real.rpow_sub hut_pos, Real.rpow_one]
      field_simp [hut_pos.ne', (Real.rpow_pos_of_pos hut_pos L).ne']
    have hu_term : (‖u t‖ * (L * (‖u t‖ ^ L * ncf z X H (v t)) / ‖u t‖ ^ (L + 2))) • u t =
        (L * ncf z X H (v t)) • v t := by
      conv_lhs => rhs; rw [hu_eq]
      rw [smul_smul, Real.rpow_add hut_pos, Real.rpow_two]; congr 1
      field_simp [hut_pos.ne', (Real.rpow_pos_of_pos hut_pos L).ne']
    rwa [hc1, hc2, one_smul, hu_term] at h4
  have hnorm_sp : ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u t)‖ / ‖u t‖ ^ (L - 1) =
      ‖g_res (v t)‖ := by
    rw [← hsp_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hut_pos.le _),
      show 1 - L = -(L - 1) by ring, Real.rpow_neg hut_pos.le, inv_mul_eq_div]
  have hsq_ge : (γ / 2) ^ 2 ≤
      (‖VariationalAnalysis.sphericalGrad (ncf z X H) (u t)‖ / ‖u t‖ ^ (L - 1)) ^ 2 := by
    rw [hnorm_sp]; exact pow_le_pow_left₀ (half_pos hγ).le hge 2
  refine (mul_le_mul_of_nonneg_right hsq_ge (Real.rpow_nonneg hut_pos.le (L - 2))).trans_eq ?_
  rw [div_pow, ← Real.rpow_natCast (‖u t‖ ^ (L - 1)) 2, ← Real.rpow_mul hut_pos.le,
    show ‖u t‖ ^ ((L - 1) * ((2 : ℕ) : ℝ)) = ‖u t‖ ^ (L - 2) * ‖u t‖ ^ L from by
      rw [← Real.rpow_add hut_pos]; congr 1; push_cast; ring]
  field_simp [(Real.rpow_pos_of_pos hut_pos (L - 2)).ne',
    (Real.rpow_pos_of_pos hut_pos L).ne']

private lemma normalizedNCF_sub_eq_integral {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hu_ne : ∀ s ∈ Icc t₁ t₂, u s ≠ 0)
    (hu_cont : ContinuousOn u (Icc t₁ t₂))
    (hu_deriv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt u (gradient (ncf z X H) (u s)) s) :
    normalizedNCF L z X H (u t₂) - normalizedNCF L z X H (u t₁) =
      ∫ s in t₁..t₂, ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂
    (fun s hs ↦ (hasGradientAt_normalizedNCF hH z X
      (hu_ne s hs)).continuousAt.comp_continuousWithinAt (hu_cont s hs))
    (fun s hs ↦ normalizedNCF_flow_deriv hH z X
      (hu_ne s (Ioo_subset_Icc_self hs)) (hu_deriv s hs))
    ((uIcc_of_le ht₁₂ ▸
      continuousOn_sphericalGrad_norm_sq_div hH z X hu_cont hu_ne).intervalIntegrable)).symm

private lemma norm_sq_eq_one_of_unitDir_tendsto {k : ℕ} {F : Filter ℝ} [F.NeBot]
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {u_star : EuclideanSpace ℝ (Fin k)}
    (hne : ∀ᶠ t in F, u t ≠ 0)
    (hlim : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) F (𝓝 u_star)) : ‖u_star‖ ^ 2 = 1 := by
  refine tendsto_nhds_unique (((continuous_norm.pow 2).tendsto u_star).comp hlim)
    (tendsto_const_nhds.congr' <| hne.mono fun t ht ↦ ?_)
  have hut_pos := norm_pos_iff.mpr ht; dsimp only [Function.comp_def, Pi.pow_apply]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hut_pos.le), inv_mul_cancel₀ hut_pos.ne',
    one_pow]

private lemma tendsto_normalizedNCF_of_unitDir_tendsto {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {F : Filter ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {u_star : EuclideanSpace ℝ (Fin k)}
    (hne : ∀ᶠ t in F, u t ≠ 0)
    (hlim : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) F (𝓝 u_star)) :
    Tendsto (fun t ↦ normalizedNCF L z X H (u t)) F (𝓝 (ncf z X H u_star)) := by
  refine (((differentiable_ncf hH z X).continuous.tendsto u_star).comp hlim).congr'
    (hne.mono fun t ht ↦ ?_)
  have hut_pos := norm_pos_iff.mpr ht; dsimp only [Function.comp_def]
  rw [← normalizedNCF_smul hH z X (inv_pos.mpr hut_pos) (u t), normalizedNCF_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hut_pos.le), inv_mul_cancel₀ hut_pos.ne', Real.one_rpow,
    div_one]

private lemma global_ncf_nonpos_and_normalized_tendsto_zero {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T η : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u)
    (hη : 0 < η) (hnorm : ∀ t ≥ T, η ≤ ‖u t‖) :
    (∀ t ∈ Ici (0 : ℝ), ncf z X H (u t) ≤ 0) ∧
      Tendsto (fun t ↦ normalizedNCF L z X H (u t)) atTop (𝓝 0) := by
  have hL0 : 0 < L := by linarith [hH.two_lt_deg]
  have hncf_nonpos : ∀ t ∈ Ici (0 : ℝ), ncf z X H (u t) ≤ 0 := fun t ht ↦ by
    by_contra hpos
    exact not_global_ncf_flow_of_pos hH z X (fun _ hs ↦ hu.hasDerivWithinAt hs) ht (not_le.mp hpos)
  refine ⟨hncf_nonpos, ?_⟩
  have hncf_mono : MonotoneOn (fun t ↦ ncf z X H (u t)) (Ici 0) := fun a ha _ _ hab ↦ by
    have hsub := ncf_flow_sub_eq_integral hH.toIsSmoothHomogeneousNet z X hab
      fun _ hs ↦ (hu.hasDerivWithinAt (ha.trans hs.1)).mono (fun _ hr ↦ ha.trans hr.1)
    have : 0 ≤ ∫ s in a.._, ‖gradient (ncf z X H) (u s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    linarith
  have hncf_bdd : BddAbove ((fun t ↦ ncf z X H (u t)) '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hncf_nonpos t ht⟩
  have hncf_ne : ((fun t ↦ ncf z X H (u t)) '' Ici 0).Nonempty := ⟨ncf z X H (u 0), 0, le_rfl, rfl⟩
  let ℓ : ℝ := sSup ((fun t ↦ ncf z X H (u t)) '' Ici 0)
  have hℓ_le : ℓ ≤ 0 := csSup_le hncf_ne (by rintro _ ⟨t, ht, rfl⟩; exact hncf_nonpos t ht)
  have hncf_lim_ℓ : Tendsto (fun t ↦ ncf z X H (u t)) atTop (𝓝 ℓ) := by
    rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hyt₀⟩ := exists_lt_of_lt_csSup hncf_ne hy
      exact (eventually_ge_atTop t₀).mono fun t ht ↦ hyt₀.trans_le (hncf_mono ht₀ (ht₀.trans ht) ht)
    · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (le_csSup hncf_bdd ⟨t, ht, rfl⟩).trans_lt hy
  have hℓ_zero : ℓ = 0 := by
    by_contra hne0
    have hℓ_neg : ℓ < 0 := lt_of_le_of_ne hℓ_le hne0
    have hle_ℓ : ∀ t ≥ (0 : ℝ), ncf z X H (u t) ≤ ℓ := fun t ht ↦ le_csSup hncf_bdd ⟨t, ht, rfl⟩
    let t₁ : ℝ := (‖u 0‖ ^ 2 + 1) / (-2 * L * ℓ)
    have hden_pos : 0 < -2 * L * ℓ := by nlinarith
    have ht₁_pos : 0 < t₁ := div_pos (by positivity) hden_pos
    have hsub := norm_sq_ncf_flow_sub_eq_integral hH.toIsSmoothHomogeneousNet z X ht₁_pos.le
      fun _ hs ↦ (hu.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self
    have hint_le : ∫ s in (0 : ℝ)..t₁, ncf z X H (u s) ≤ ∫ _ in (0 : ℝ)..t₁, ℓ :=
      intervalIntegral.integral_mono_on ht₁_pos.le
        ((uIcc_of_le ht₁_pos.le ▸ ((differentiable_ncf hH.toIsSmoothHomogeneousNet z
          X).continuous.comp_continuousOn
            (hu.continuousOn.mono Icc_subset_Ici_self))).intervalIntegrable)
        intervalIntegrable_const fun s hs ↦ hle_ℓ s hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    have hval : 2 * L * (t₁ * ℓ) = -(‖u 0‖ ^ 2 + 1) := by dsimp only [t₁]; field_simp [hden_pos.ne']
    nlinarith [sq_nonneg ‖u t₁‖]
  rw [hℓ_zero] at hncf_lim_ℓ
  have hηL : 0 < η ^ L := Real.rpow_pos_of_pos hη L
  have hbd : Tendsto (fun t ↦ |ncf z X H (u t)| / η ^ L) atTop (𝓝 0) := by
    simpa using (hncf_lim_ℓ.abs).div_const (η ^ L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hbd.neg) hbd ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop T] with t ht
    have hdiv : |normalizedNCF L z X H (u t)| ≤ |ncf z X H (u t)| / η ^ L := by
      rw [normalizedNCF_apply, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos (hη.trans_le (hnorm t ht)) L)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hηL
        (Real.rpow_le_rpow hη.le (hnorm t ht) hL0.le)
    linarith [(abs_le.mp hdiv).1, (abs_le.mp hdiv).2]

private lemma monotoneOn_normalizedNCF_Ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hne : ∀ t ∈ Ico 0 T_star, u t ≠ 0) :
    MonotoneOn (fun t ↦ normalizedNCF L z X H (u t)) (Ico 0 T_star) :=
  monotoneOn_normalizedNCF_of_flow hH z X
    (fun _a ha _b hb _ _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩)
    (fun _a ha _b hb _ hs ↦ Ico_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans hb.2))
    hne (fun _ hs ↦ hu.hasDerivWithinAt hs)

/-- **Non-negative sphere KKT limit (finite-time blowup case)**: if an NCF gradient flow on
`[0, T_star)` satisfies the blowup rate `κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖` and converges
in direction to `u_star`, then `IsNonnegSphereKKTPoint 1 (ncf z X H) u_star`. -/
theorem limit_direction_isNonnegSphereKKTPoint_ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star T κ : ℝ} {u_star : EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hT : T ∈ Ico 0 T_star) (hκ : 0 < κ)
    (hnorm : ∀ t ∈ Ico T T_star, κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖)
    (hlim : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) (𝓝[<] T_star) (𝓝 u_star)) :
    IsNonnegSphereKKTPoint 1 (ncf z X H) u_star := by
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  have hsub_pos : Tendsto (fun t ↦ T_star - t) (𝓝[<] T_star) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((tendsto_const_nhds (x := T_star)).sub tendsto_id).mono_left
            (nhdsWithin_le_nhds : 𝓝[<] T_star ≤ 𝓝 T_star),
       by filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht⟩
  have hpow_gt : Tendsto (fun x : ℝ ↦ (x ^ (1 / (L - 2)))⁻¹) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop (one_div_pos.mpr hL2)).comp tendsto_inv_nhdsGT_zero).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          exact Real.inv_rpow hx.le (1 / (L - 2)))
  have hinv_top : Tendsto (fun t ↦ κ / (T_star - t) ^ (1 / (L - 2))) (𝓝[<] T_star) atTop :=
    (Tendsto.const_mul_atTop hκ (hpow_gt.comp hsub_pos)).congr fun t ↦ (div_eq_mul_inv _ _).symm
  have hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop := tendsto_atTop_mono' _
    (Filter.Eventually.mono (Ico_mem_nhdsLT hT.2) fun t ht ↦ hnorm t ht) hinv_top
  obtain ⟨hne, t₀, ht₀, hncf_pos⟩ := tendsto_norm_rpow_blowup_inv_mem_ico hH z X hu hblow
  have hmono := monotoneOn_normalizedNCF_Ico hH.toIsSmoothHomogeneousNet z X hu hne
  have hN_pos : 0 < normalizedNCF L z X H (u t₀) := by
    rw [normalizedNCF_apply]
    exact div_pos hncf_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t₀ ht₀)) L)
  have hne_lt : ∀ᶠ t in 𝓝[<] T_star, u t ≠ 0 := Eventually.mono (Ico_mem_nhdsLT hu.pos) hne
  have hN_nonneg : 0 ≤ ncf z X H u_star := ge_of_tendsto
    (tendsto_normalizedNCF_of_unitDir_tendsto hH.toIsSmoothHomogeneousNet z X hne_lt hlim)
    (Filter.Eventually.mono (Ico_mem_nhdsLT ht₀.2) fun _ ht ↦
      (hN_pos.trans_le (hmono ht₀ ⟨ht₀.1.trans ht.1, ht.2⟩ ht.1)).le)
  have : (𝓝[<] T_star).NeBot := nhdsWithin_Iio_neBot le_rfl
  rw [isNonnegSphereKKTPoint_iff, isSphereKKTPoint_ncf_iff hH.toIsSmoothHomogeneousNet z X]
  refine ⟨⟨norm_sq_eq_one_of_unitDir_tendsto hne_lt hlim, ?_⟩, hN_nonneg⟩
  by_contra hnkkt
  obtain ⟨c, hc_pos, hev⟩ := ncf_norm_rpow_le_normalizedNCF_deriv_of_not_kkt
    hH.toIsSmoothHomogeneousNet z X hlim hne_lt hnkkt
  obtain ⟨T₁, hT₁_lt, hT₁⟩ :=
    mem_nhdsLT_iff_exists_Ico_subset.mp (Filter.inter_mem hev (Ico_mem_nhdsLT hT.2))
  have hdiff_bound : ∀ t₁ ∈ Ico T₁ T_star,
      c * κ ^ (L - 2) * (Real.log (T_star - T₁) - Real.log (T_star - t₁)) ≤
        2 * (‖z‖ * sphereOutputSup X H) := fun t₁ ht₁ ↦ by
    have hT₁_ge : T ≤ T₁ := (hT₁ ⟨le_rfl, hT₁_lt⟩).2.1
    have hsub : Icc T₁ t₁ ⊆ Ico 0 T_star :=
      fun _ hs ↦ ⟨hT.1.trans (hT₁_ge.trans hs.1), hs.2.trans_lt ht₁.2⟩
    have hu_cont : ContinuousOn u (Icc T₁ t₁) :=
      fun s hs ↦ ((hu.hasDerivWithinAt (hsub hs)).mono hsub).continuousWithinAt
    have hnorm_sub := normalizedNCF_sub_eq_integral hH.toIsSmoothHomogeneousNet z X ht₁.1
      (fun s hs ↦ hne s (hsub hs)) hu_cont
      (fun s hs ↦ (hu.hasDerivWithinAt (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Ico_mem_nhds (hT.1.trans_lt (hT₁_ge.trans_lt hs.1)) (hs.2.trans ht₁.2)))
    have hTs_cont : ContinuousOn (fun s ↦ (T_star - s)⁻¹) (Icc T₁ t₁) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun _ hs ↦
        (sub_pos.mpr (hs.2.trans_lt ht₁.2)).ne'
    have hrhs_cont := continuousOn_sphericalGrad_norm_sq_div hH.toIsSmoothHomogeneousNet z X hu_cont
      fun s hs ↦ hne s (hsub hs)
    have hint_mono : ∫ s in T₁..t₁, c * κ ^ (L - 2) * (T_star - s)⁻¹ ≤
        ∫ s in T₁..t₁, ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L := by
      refine intervalIntegral.integral_mono_on ht₁.1
        ((uIcc_of_le ht₁.1 ▸ (continuousOn_const.mul hTs_cont)).intervalIntegrable)
        ((uIcc_of_le ht₁.1 ▸ hrhs_cont).intervalIntegrable) fun s hs ↦ ?_
      have hs_ico : s ∈ Ico T₁ T_star := ⟨hs.1, hs.2.trans_lt ht₁.2⟩
      have hTs : 0 < T_star - s := sub_pos.mpr hs_ico.2
      have hpow_le : κ ^ (L - 2) * (T_star - s)⁻¹ ≤ ‖u s‖ ^ (L - 2) := by
        refine le_trans ?_
          (Real.rpow_le_rpow (by positivity) (hnorm s ⟨hT₁_ge.trans hs.1, hs_ico.2⟩) hL2.le)
        rw [Real.div_rpow hκ.le (Real.rpow_nonneg hTs.le _), ← Real.rpow_mul hTs.le,
          one_div, inv_mul_cancel₀ hL2.ne', Real.rpow_one, div_eq_mul_inv]
      exact (mul_assoc _ _ _).trans_le
        ((mul_le_mul_of_nonneg_left hpow_le hc_pos.le).trans (hT₁ hs_ico).1)
    have hlog_cont : ContinuousOn (fun s ↦ -Real.log (T_star - s)) (Icc T₁ t₁) :=
      ((continuousOn_const.sub continuousOn_id).log fun s (hs : s ∈ Icc T₁ t₁) ↦
        (sub_pos.mpr (hs.2.trans_lt ht₁.2)).ne').neg
    have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁.1 hlog_cont
      (fun s hs ↦ show HasDerivAt (fun s ↦ -Real.log (T_star - s)) (T_star - s)⁻¹ s from by
        have hTs : T_star - s ≠ 0 := (sub_pos.mpr (hs.2.trans ht₁.2)).ne'
        convert (((hasDerivAt_id' s).const_sub T_star).log hTs).neg using 1; field_simp [hTs])
      ((uIcc_of_le ht₁.1 ▸ hTs_cont).intervalIntegrable)
    have hlog_val : ∫ s in T₁..t₁, c * κ ^ (L - 2) * (T_star - s)⁻¹ =
        c * κ ^ (L - 2) * (Real.log (T_star - T₁) - Real.log (T_star - t₁)) := by
      rw [intervalIntegral.integral_const_mul, hftc_log]; ring
    have hN1 := (abs_le.mp (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u t₁))).2
    have hN0 := (abs_le.mp (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u T₁))).1
    linarith
  have hlog_top := Tendsto.const_mul_atTop (mul_pos hc_pos (Real.rpow_pos_of_pos hκ (L - 2)))
    (((tendsto_const_nhds (x := Real.log (T_star - T₁))).add_atTop
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_pos))).congr
      fun t₁ ↦ (sub_eq_add_neg _ _).symm)
  obtain ⟨t₁, ht₁, hbig⟩ := (Filter.Eventually.and (Ico_mem_nhdsLT hT₁_lt)
    (hlog_top.eventually (eventually_gt_atTop (2 * (‖z‖ * sphereOutputSup X H))))).exists
  dsimp only [Function.comp_def] at hbig; linarith [hdiff_bound t₁ ht₁]

/-- **Non-negative sphere KKT limit (global bounded-away case)**: if a global forward NCF
gradient flow satisfies `‖u t‖ ≥ η > 0` for `t ≥ T` and converges in direction to `u_star`, then
`IsNonnegSphereKKTPoint 1 (ncf z X H) u_star`. -/
theorem limit_direction_isNonnegSphereKKTPoint_global {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T η : ℝ} {u_star : EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u)
    (hT : 0 ≤ T) (hη : 0 < η) (hnorm : ∀ t ≥ T, η ≤ ‖u t‖)
    (hlim : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star)) :
    IsNonnegSphereKKTPoint 1 (ncf z X H) u_star := by
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  have ⟨_, hnormN_zero⟩ := global_ncf_nonpos_and_normalized_tendsto_zero hH z X hu hη hnorm
  have hne_top : ∀ᶠ t in atTop, u t ≠ 0 :=
    (eventually_ge_atTop T).mono fun t ht ↦ norm_pos_iff.mp (hη.trans_le (hnorm t ht))
  have hN_nonneg : 0 ≤ ncf z X H u_star := (tendsto_nhds_unique
    (tendsto_normalizedNCF_of_unitDir_tendsto hH.toIsSmoothHomogeneousNet z X hne_top hlim)
    hnormN_zero).ge
  rw [isNonnegSphereKKTPoint_iff, isSphereKKTPoint_ncf_iff hH.toIsSmoothHomogeneousNet z X]
  refine ⟨⟨norm_sq_eq_one_of_unitDir_tendsto hne_top hlim, ?_⟩, hN_nonneg⟩
  by_contra hnkkt
  obtain ⟨c, hc_pos, hev⟩ := ncf_norm_rpow_le_normalizedNCF_deriv_of_not_kkt
    hH.toIsSmoothHomogeneousNet z X hlim hne_top hnkkt
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop T))
  let δ : ℝ := c * η ^ (L - 2)
  have hδ_pos : 0 < δ := mul_pos hc_pos (Real.rpow_pos_of_pos hη (L - 2))
  let t₁ : ℝ := T₁ + (2 * (‖z‖ * sphereOutputSup X H) + 1) / δ
  have ht₁_ge : T₁ ≤ t₁ := le_add_of_nonneg_right
    (div_nonneg (by have := sphereOutputSup_nonneg X H; positivity) hδ_pos.le)
  have hsub_ne : ∀ s ∈ Icc T₁ t₁, u s ≠ 0 :=
    fun s hs ↦ norm_pos_iff.mp (hη.trans_le (hnorm s ((hT₁ T₁ le_rfl).2.trans hs.1)))
  have hu_cont : ContinuousOn u (Icc T₁ t₁) :=
    hu.continuousOn.mono fun _ hs ↦ hT.trans ((hT₁ T₁ le_rfl).2.trans hs.1)
  have hnorm_sub := normalizedNCF_sub_eq_integral hH.toIsSmoothHomogeneousNet z X ht₁_ge
    hsub_ne hu_cont (fun _ hs ↦ hu.hasDerivAt ((hT.trans ((hT₁ T₁ le_rfl).2)).trans_lt hs.1))
  have hint_ge : ∫ _ in T₁..t₁, δ ≤
      ∫ s in T₁..t₁, ‖VariationalAnalysis.sphericalGrad (ncf z X H) (u s)‖ ^ 2 / ‖u s‖ ^ L :=
    intervalIntegral.integral_mono_on ht₁_ge intervalIntegrable_const
      ((uIcc_of_le ht₁_ge ▸ continuousOn_sphericalGrad_norm_sq_div hH.toIsSmoothHomogeneousNet
        z X hu_cont hsub_ne).intervalIntegrable) fun s hs ↦ (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hη.le (hnorm s (hT₁ s hs.1).2) hL2.le) hc_pos.le).trans (hT₁ s hs.1).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge
  have hval : (t₁ - T₁) * δ = 2 * (‖z‖ * sphereOutputSup X H) + 1 := by
    dsimp only [t₁]; rw [add_sub_cancel_left]; field_simp [hδ_pos.ne']
  have hN1 := (abs_le.mp (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u t₁))).2
  have hN0 := (abs_le.mp (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u T₁))).1
  linarith

/-- **Non-negative sphere KKT limit (unified)**: whenever an NCF gradient flow converges in
direction to `u_star` either before a finite blowup time `T_star` with rate
`κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖` or globally with `η ≤ ‖u t‖` (`η > 0`), `u_star` is
a non-negative sphere KKT point of `ncf z X H`. -/
theorem limit_direction_isNonnegSphereKKTPoint {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {u_star : EuclideanSpace ℝ (Fin k)}
    (hcase :
      (∃ T_star T κ : ℝ, ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u ∧
        T ∈ Ico 0 T_star ∧ 0 < κ ∧
        (∀ t ∈ Ico T T_star, κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖) ∧
        Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) (𝓝[<] T_star) (𝓝 u_star)) ∨
      (∃ T η : ℝ, ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u ∧
        0 ≤ T ∧ 0 < η ∧ (∀ t ≥ T, η ≤ ‖u t‖) ∧
        Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star))) :
    IsNonnegSphereKKTPoint 1 (ncf z X H) u_star := by
  rcases hcase with
    ⟨T_star, T, κ, hu, hT, hκ, hnorm, hlim⟩ | ⟨T, η, hu, hT, hη, hnorm, hlim⟩
  · exact limit_direction_isNonnegSphereKKTPoint_ico hH z X hu hT hκ hnorm hlim
  · exact limit_direction_isNonnegSphereKKTPoint_global hH z X hu hT hη hnorm hlim

end BlowupAndKKT

/-! ### 3. Main Theorem: Lemma 2 (`ncf_convg`) -/

section NCFConvergence

/-- **NCF convergence (Case 1, finite-time blowup)**: any forward solution of the NCF gradient
flow on `[0, T_star)` blowing up in norm as `t → T_star⁻` converges in direction to a
non-negative sphere KKT point `u_star` and satisfies the blowup rate
`κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖`. -/
theorem lemma_ncf_convg_ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop) :
    ∃ u_star : EuclideanSpace ℝ (Fin k),
      IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
      Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) (𝓝[<] T_star) (𝓝 u_star) ∧
      ∃ κ > (0 : ℝ), ∀ t ∈ Ico 0 T_star, κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖ := by
  obtain ⟨hne, κ, hκ, hrate⟩ := ncf_blowup_rate_of_ico hH z X hu hblow
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  let η : ℝ := κ / T_star ^ (1 / (L - 2))
  have hη : 0 < η := div_pos hκ (Real.rpow_pos_of_pos hu.pos _)
  have hnorm_η : ∀ t ∈ Ico 0 T_star, η ≤ ‖u t‖ := fun t ht ↦
    (div_le_div_of_nonneg_left hκ.le (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
      (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])
        (one_div_nonneg.mpr hL2.le))).trans (hrate t ht)
  have hmono := monotoneOn_normalizedNCF_Ico hH.toIsSmoothHomogeneousNet z X hu hne
  have hbdd : BddAbove ((fun t ↦ normalizedNCF L z X H (u t)) '' Ico 0 T_star) :=
    ⟨‖z‖ * sphereOutputSup X H, by
      rintro _ ⟨t, _, rfl⟩
      exact (abs_le.mp (abs_normalizedNCF_le hH.toIsSmoothHomogeneousNet z X (u t))).2⟩
  let f_bar : ℝ := sSup ((fun t ↦ normalizedNCF L z X H (u t)) '' Ico 0 T_star)
  have hne_img : ((fun t ↦ normalizedNCF L z X H (u t)) '' Ico 0 T_star).Nonempty :=
    ⟨normalizedNCF L z X H (u 0), 0, ⟨le_rfl, hu.pos⟩, rfl⟩
  have hlim_fbar : Tendsto (fun t ↦ normalizedNCF L z X H (u t)) (𝓝[<] T_star) (𝓝 f_bar) := by
    rw [tendsto_order]; refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hyt₀⟩ := exists_lt_of_lt_csSup hne_img hy
      exact Filter.Eventually.mono (Ioo_mem_nhdsLT ht₀.2) fun t ht ↦
        hyt₀.trans_le (hmono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)
    · exact Filter.Eventually.mono (Ico_mem_nhdsLT hu.pos) fun t ht ↦
        (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hy
  have : (𝓝[<] T_star).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨u_star, hu_star⟩ := kl_unitDir_cauchy_of_flow hH.toIsSmoothHomogeneousNet z X
    (S := Ico 0 T_star) (F := 𝓝[<] T_star)
    (fun _ ha _ hb _ _ hs ↦ ⟨ha.1.trans hs.1, hs.2.trans_lt hb.2⟩)
    (fun _ ha _ hb _ hs ↦ Ico_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans hb.2))
    (Ico_mem_nhdsLT hu.pos)
    (fun a ha ↦ Filter.Eventually.mono (Ioo_mem_nhdsLT ha.2) fun _ hb ↦ hb.1.le)
    (fun _ hs ↦ hu.hasDerivWithinAt hs) hη hnorm_η hlim_fbar
  exact ⟨u_star, limit_direction_isNonnegSphereKKTPoint_ico hH z X hu ⟨le_rfl, hu.pos⟩ hκ hrate
    hu_star, hu_star, κ, hκ, hrate⟩

private lemma tendsto_sInf_norm_of_antitone {k : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hanti : AntitoneOn (fun t ↦ ‖u t‖) (Ici 0)) :
    let η : ℝ := sInf ((fun t ↦ ‖u t‖) '' Ici 0)
    0 ≤ η ∧ (∀ t ∈ Ici (0 : ℝ), η ≤ ‖u t‖) ∧ Tendsto (fun t ↦ ‖u t‖) atTop (𝓝 η) := by
  let η : ℝ := sInf ((fun t ↦ ‖u t‖) '' Ici 0)
  have hbdd_below : BddBelow ((fun t ↦ ‖u t‖) '' Ici 0) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _⟩
  have hne_img : ((fun t ↦ ‖u t‖) '' Ici 0).Nonempty := ⟨‖u 0‖, 0, le_rfl, rfl⟩
  refine ⟨le_csInf hne_img (by rintro _ ⟨t, _, rfl⟩; exact norm_nonneg _),
    fun t ht ↦ csInf_le hbdd_below ⟨t, ht, rfl⟩, ?_⟩
  rw [tendsto_order]; refine ⟨fun y hy ↦ (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    hy.trans_le (csInf_le hbdd_below ⟨t, ht, rfl⟩), fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀y⟩ := exists_lt_of_csInf_lt hne_img hy
  exact (eventually_ge_atTop t₀).mono fun t ht ↦ (hanti ht₀ (ht₀.trans ht) ht).trans_lt ht₀y

/-- **NCF convergence (Case 2, global forward solution)**: any global forward solution `u` on
`[0, ∞)` remains nonpositive in NCF (`ncf z X H (u t) ≤ 0`), has antitone norm (`‖u t‖ ≤ ‖u₀‖`),
and either converges to `0` or converges in direction to a non-negative sphere KKT point
`u_star`. -/
theorem lemma_ncf_convg_global {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u) :
    (∀ t ∈ Ici (0 : ℝ), ncf z X H (u t) ≤ 0) ∧
      AntitoneOn (fun t ↦ ‖u t‖) (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), ∃ B : ℝ, ‖u t‖ ≤ B) ∧
      (Tendsto u atTop (𝓝 0) ∨
        ∃ u_star : EuclideanSpace ℝ (Fin k),
          IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
          Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star)) := by
  have hncf_nonpos : ∀ t ∈ Ici (0 : ℝ), ncf z X H (u t) ≤ 0 := fun t ht ↦ by
    by_contra hpos
    exact not_global_ncf_flow_of_pos hH z X (fun _ hs ↦ hu.hasDerivWithinAt hs) ht (not_le.mp hpos)
  have hanti : AntitoneOn (fun t ↦ ‖u t‖) (Ici 0) := fun a ha b _ hab ↦ by
    have hsub := norm_sq_ncf_flow_sub_eq_integral hH.toIsSmoothHomogeneousNet z X hab
      fun _ hs ↦ (hu.hasDerivWithinAt (ha.trans hs.1)).mono (fun _ hr ↦ ha.trans hr.1)
    have hcont : ContinuousOn (fun s ↦ ncf z X H (u s)) (Icc a b) :=
      (differentiable_ncf hH.toIsSmoothHomogeneousNet z X).continuous.comp_continuousOn
        (hu.continuousOn.mono fun _ hs ↦ ha.trans hs.1)
    have hint_le := integral_nonpos_of_le hab ((uIcc_of_le hab ▸ hcont).intervalIntegrable)
      fun s hs ↦ hncf_nonpos s (ha.trans hs.1)
    have hL0 : 0 < L := by linarith [hH.two_lt_deg]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  refine ⟨hncf_nonpos, hanti, fun t _ ↦ ⟨‖u t‖, le_rfl⟩, ?_⟩
  obtain ⟨hη_nonneg, hnorm_η, hnorm_lim⟩ := tendsto_sInf_norm_of_antitone hanti
  rcases hη_nonneg.eq_or_lt with hη0 | hη_pos
  · left; rw [← hη0] at hnorm_lim; exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  · right
    have ⟨_, hnormN_zero⟩ := global_ncf_nonpos_and_normalized_tendsto_zero hH z X hu hη_pos hnorm_η
    obtain ⟨u_star, hu_star⟩ := kl_unitDir_cauchy_of_flow hH.toIsSmoothHomogeneousNet z X
      (S := Ici 0) (F := atTop)
      (fun _ ha _ _ _ ↦ Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))
      (fun _ ha _ _ _ hs ↦ Ici_mem_nhds (ha.trans_lt hs.1)) (eventually_ge_atTop 0)
      (fun a _ ↦ eventually_ge_atTop a) (fun _ hs ↦ hu.hasDerivWithinAt hs) hη_pos hnorm_η
      hnormN_zero
    exact ⟨u_star, limit_direction_isNonnegSphereKKTPoint_global hH z X hu le_rfl hη_pos
      hnorm_η hu_star, hu_star⟩

/-- **NCF gradient-flow convergence dichotomy (Lemma 2)**: for any
`IsHomogeneousNet L H`, `z`, `X`, and initialization `u₀`, there exists a unique maximal forward
solution of `du/dt = gradient (ncf z X H) u`, `u 0 = u₀` that either:
1. blows up in finite time `T_star > 0` (`Tendsto (‖u t‖) (𝓝[<] T_star) atTop`) with
   directional convergence to a non-negative sphere KKT point `u_star` and lower-bound rate
   `κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖`, or
2. exists globally on `[0, ∞)` and either converges to `0` or converges in direction to a
   non-negative sphere KKT point `u_star`. -/
theorem lemma_ncf_convg {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin k)) :
    (∃ T_star > (0 : ℝ), ∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.forwardExistenceSet (gradient (ncf z X H)) univ u₀ = Ico 0 T_star ∧
      ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u ∧
      (∀ y, ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star y →
        EqOn y u (Ico 0 T_star)) ∧
      Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop ∧
      ∃ u_star : EuclideanSpace ℝ (Fin k),
        IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
        Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) (𝓝[<] T_star) (𝓝 u_star) ∧
        ∃ κ > (0 : ℝ), ∀ t ∈ Ico 0 T_star, κ / (T_star - t) ^ (1 / (L - 2)) ≤ ‖u t‖) ∨
    (∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u ∧
      (∀ y, ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ y → EqOn y u (Ici 0)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∃ B : ℝ, ‖u t‖ ≤ B) ∧
      (Tendsto u atTop (𝓝 0) ∨
        ∃ u_star : EuclideanSpace ℝ (Fin k),
          IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
          Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star))) := by
  have hv_lip : LocallyLipschitzOn univ (gradient (ncf z X H)) :=
    (locallyLipschitz_grad_ncf hH.toIsSmoothHomogeneousNet z X).locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ u₀) with
    ⟨u, hu, huniq⟩ | ⟨T_star, hT_pos, u, hS_eq, hu, huniq, hexit⟩
  · right; obtain ⟨_, _, hfin, hconv⟩ := lemma_ncf_convg_global hH z X hu
    exact ⟨u, hu, huniq, hfin, hconv⟩
  · left; have hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop :=
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ _)
    obtain ⟨u_star, hkkt, hu_star, κ, hκ, hrate⟩ := lemma_ncf_convg_ico hH z X hu hblow
    exact ⟨T_star, hT_pos, u, hS_eq, hu, huniq, hblow, u_star, hkkt, hu_star, κ, hκ, hrate⟩

/-- **Unconditional counterexample to the second sentence of Lemma 2(2) (`main.tex:192`)**:
for `H(x; w) = -(w₀)³` (`L = 3`), `X = [u₀]`, `z = u₀ = [1]`, the global NCF flow
`u(t) = (1 + 3t)⁻¹ • u₀` converges to `0` and has directional limit `u_star = u₀`, yet
`N(u_star) = -1 < 0`, so `u_star` is not a non-negative sphere KKT point. -/
theorem ncf_convg_zero_limit_nonneg_kkt_counterexample_unconditional :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (z u₀ u_star : EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ x, LocallyLipschitz (H x)) ∧
      (∀ x (c : ℝ), 0 < c → ∀ w, H x (c • w) = c ^ (3 : ℝ) * H x w) ∧
      (∀ x, Differentiable ℝ (H x)) ∧
      (∀ x, LocallyLipschitz (fun w ↦ gradient (H x) w)) ∧
      (∀ D : Real.OMinimalStructure, ∀ x,
        D.IsDefinableFun Set.univ (fun w : Fin 1 → ℝ ↦ H x (WithLp.toLp 2 w))) ∧
      ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u ∧
      Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star) ∧
      ¬ IsNonnegSphereKKTPoint 1 (ncf z X H) u_star := by
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ -(w.ofLp 0) ^ 3
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u₀
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 + 3 * t)⁻¹ • u₀
  let pi₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hu₀_norm : ‖u₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [u₀]
  have hcd : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 1) ↦ -(w.ofLp 0) ^ 3) :=
    (pi₀.contDiff.pow 3).neg
  have hg_cd : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 1) ↦ (-3 * (w.ofLp 0) ^ 2) • u₀) :=
    (contDiff_const.mul (pi₀.contDiff.pow 2)).smul contDiff_const
  have hH_grad_at : ∀ x w : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (H x) ((-3 * (w.ofLp 0) ^ 2) • u₀) w := fun _ w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasDerivAt_id' (w.ofLp 0)).pow 3).neg.comp_hasFDerivAt w
      pi₀.hasFDerivAt).congr_fderiv ?_
    ext v; simp [pi₀, u₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hncf_eq : ncf u₀ X H = H u₀ := by ext w; rw [ncf_apply, Fin.sum_univ_one]; simp [X, u₀]
  have hu_lim0 : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (1 + 3 * t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ (1 : ℝ)
        ((tendsto_id : Tendsto id atTop (atTop : Filter ℝ)).const_mul_atTop (by norm_num)))
    simpa only [zero_smul] using hinv.smul_const u₀
  refine ⟨H, X, u₀, u₀, u₀, u, fun _ ↦ (hcd.of_le (by simp)).locallyLipschitz,
    fun _ c _ w ↦ by dsimp only [H]; rw [PiLp.smul_apply, smul_eq_mul, mul_pow,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
    fun _ ↦ hcd.differentiable (by simp),
    fun x ↦ by simpa only [show (fun w ↦ gradient (H x) w) = _ from funext fun w ↦
      (hH_grad_at x w).gradient] using (hg_cd.of_le (by simp)).locallyLipschitz,
    fun D _ ↦ by
      have p := Real.OMinimalStructure.IsDefinableFun.proj
        (Real.OMinimalStructure.IsDefinable.univ D 1) 0
      exact ((p.mul p).mul p).neg.congr fun _ _ ↦ by dsimp only [H]; simp [pow_succ],
    ⟨by simp [u], fun _ _ ↦ mem_univ _, fun t (ht : 0 ≤ t) ↦ by
      have hpos : (0 : ℝ) < 1 + 3 * t := by linarith
      refine (((((hasDerivAt_id' t).const_mul (3 : ℝ)).const_add (1 : ℝ)).inv hpos.ne').smul_const
        u₀).hasDerivWithinAt.congr_deriv ?_
      rw [hncf_eq, (hH_grad_at u₀ (u t)).gradient]; congr 1
      dsimp only [u]; rw [PiLp.smul_apply, smul_eq_mul, show u₀.ofLp 0 = 1 by rfl, mul_one]
      field_simp [hpos.ne']⟩,
    hu_lim0, tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      have hpos : (0 : ℝ) < (1 + 3 * t)⁻¹ := inv_pos.mpr (by linarith)
      dsimp only [u]; rw [norm_smul, hu₀_norm, mul_one, Real.norm_of_nonneg hpos.le,
        smul_smul, inv_inv, mul_inv_cancel₀ (by linarith : (1 + 3 * t) ≠ 0), one_smul]),
    fun hkkt ↦ by
      have hnn := (isNonnegSphereKKTPoint_iff.mp hkkt).2
      rw [hncf_eq] at hnn; dsimp only [H] at hnn; simp [u₀] at hnn; linarith⟩

/-- **Counterexample to the second sentence of Lemma 2(2) (`main.tex:192`)** packaged with
`IsHomogeneousNet 3 H` for any o-minimal structure `D` expanding `exp`. -/
theorem ncf_convg_zero_limit_nonneg_kkt_counterexample (D : Real.OMinimalStructure)
    (hD_exp : D.IsDefinableFun Set.univ (fun t : Fin 1 → ℝ ↦ Real.exp (t 0))) :
    ∃ (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (z u₀ u_star : EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsHomogeneousNet 3 H ∧
      ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u ∧
      Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) atTop (𝓝 u_star) ∧
      ¬ IsNonnegSphereKKTPoint 1 (ncf z X H) u_star := by
  obtain ⟨H, X, z, u₀, u_star, u, hlip, hhom, hdiff, hgrad_lip, hdef, hsol, h0, hdir, hnkkt⟩ :=
    ncf_convg_zero_limit_nonneg_kkt_counterexample_unconditional
  exact ⟨H, X, z, u₀, u_star, u, ⟨by norm_num, hlip, ⟨D, hD_exp, hdef D⟩, hhom, hdiff, hgrad_lip⟩,
    hsol, h0, hdir, hnkkt⟩

end NCFConvergence

/-! ### 4. Lemma 19: Norm Lower Bound and Directional Approximation Traces (`low_bd_U`) -/

section LowerBoundAndTraces

private lemma unitDir_inner_tendsto_one {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsSmoothHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {F : Filter ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {u_star : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsNonnegSphereKKTPoint 1 (ncf z X H) u_star)
    (hu_star : Tendsto (fun t ↦ ‖u t‖⁻¹ • u t) F (𝓝 u_star)) :
    Tendsto (fun t ↦ ⟪‖u t‖⁻¹ • u t, u_star⟫_ℝ) F (𝓝 1) := by
  have hus_sq : ‖u_star‖ ^ 2 = 1 :=
    (isSphereKKTPoint_ncf_iff hH z X u_star).mp (isNonnegSphereKKTPoint_iff.mp hkkt).1 |>.1
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪x, u_star⟫_ℝ) :=
    continuous_id.inner continuous_const
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, hus_sq] using
    (hcont.tendsto u_star).comp hu_star

/-- **Norm lower bound and directional alignment (Lemma 19, global case)**: for any global
forward NCF gradient flow not converging to `0`, there exist `η > 0`, `T ≥ 0`, and a non-negative
sphere KKT point `u_star` such that `η ≤ ‖u t‖` for `t ≥ T` and for every `ε ∈ (0, 1)` there
exist `T_eps ≥ T` (`0 < T_eps`) and `B_eps > 0` with `⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫ ≥ 1 - ε`
and `‖u t‖ ≤ B_eps` for all `t ∈ [0, T_eps]`. -/
theorem lemma_low_bd_U_global {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u)
    (hne : ¬ Tendsto u atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∃ u_star : EuclideanSpace ℝ (Fin k),
      IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
      (∀ t ≥ T, η ≤ ‖u t‖) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ T_eps ≥ T, ∃ B_eps > (0 : ℝ),
        0 < T_eps ∧
        1 - ε ≤ ⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫_ℝ ∧
        ∀ t ∈ Icc 0 T_eps, ‖u t‖ ≤ B_eps := by
  obtain ⟨_, hanti, _, hconv⟩ := lemma_ncf_convg_global hH z X hu
  rcases hconv with h0 | ⟨u_star, hkkt, hu_star⟩
  · exact absurd h0 hne
  · obtain ⟨hη_nonneg, hnorm_η, hnorm_lim⟩ := tendsto_sInf_norm_of_antitone hanti
    have hη_pos : 0 < sInf ((fun t ↦ ‖u t‖) '' Ici 0) := lt_of_le_of_ne hη_nonneg fun h0 ↦ hne
      (by rw [← h0] at hnorm_lim; exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim)
    have hinner_lim := unitDir_inner_tendsto_one hH.toIsSmoothHomogeneousNet z X hkkt hu_star
    refine ⟨_, hη_pos, 0, le_rfl, u_star, hkkt, hnorm_η, fun ε hε ↦ ?_⟩
    obtain ⟨T_eps, hT_pos, halign⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hinner_lim.eventually (Ioi_mem_nhds (by linarith [hε.1] : 1 - ε < 1)))).exists
    exact ⟨T_eps, (zero_lt_one.trans_le hT_pos).le, ‖u 0‖, hη_pos.trans_le (hnorm_η 0 le_rfl),
      zero_lt_one.trans_le hT_pos, halign.le, fun t ht ↦ hanti le_rfl ht.1 ht.1⟩

/-- **Norm lower bound and directional alignment (Lemma 19, finite-time blowup case)**: for any
half-open NCF gradient flow on `[0, T_star)` blowing up in norm at `T_star`, there exist
`η > 0`, `T ∈ [0, T_star)`, and a non-negative sphere KKT point `u_star` such that `η ≤ ‖u t‖` on
`[T, T_star)` and for every `ε ∈ (0, 1)` there exist `T_eps ∈ [T, T_star)` (`0 < T_eps`) and
`B_eps > 0` with `⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫ ≥ 1 - ε` and `‖u t‖ ≤ B_eps` on
`[0, T_eps]`. -/
theorem lemma_low_bd_U_ico {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {u₀ : EuclideanSpace ℝ (Fin k)}
    {T_star : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsForwardODESolIco (gradient (ncf z X H)) univ u₀ T_star u)
    (hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop) :
    ∃ η > (0 : ℝ), ∃ T ∈ Ico (0 : ℝ) T_star, ∃ u_star : EuclideanSpace ℝ (Fin k),
      IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
      (∀ t ∈ Ico T T_star, η ≤ ‖u t‖) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ T_eps ∈ Ico T T_star, ∃ B_eps > (0 : ℝ),
        0 < T_eps ∧ 0 < ‖u T_eps‖ ∧
        1 - ε ≤ ⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫_ℝ ∧
        ∀ t ∈ Icc 0 T_eps, ‖u t‖ ≤ B_eps := by
  obtain ⟨u_star, hkkt, hu_star, κ, hκ, hrate⟩ := lemma_ncf_convg_ico hH z X hu hblow
  have hL2 : 0 < L - 2 := sub_pos.mpr hH.two_lt_deg
  let η : ℝ := κ / T_star ^ (1 / (L - 2))
  have hη_pos : 0 < η := div_pos hκ (Real.rpow_pos_of_pos hu.pos _)
  have hnorm_η : ∀ t ∈ Ico 0 T_star, η ≤ ‖u t‖ := fun t ht ↦
    (div_le_div_of_nonneg_left hκ.le (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
      (Real.rpow_le_rpow (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])
        (one_div_nonneg.mpr hL2.le))).trans (hrate t ht)
  have hinner_lim := unitDir_inner_tendsto_one hH.toIsSmoothHomogeneousNet z X hkkt hu_star
  refine ⟨η, hη_pos, 0, ⟨le_rfl, hu.pos⟩, u_star, hkkt, hnorm_η, fun ε hε ↦ ?_⟩
  obtain ⟨T_eps, hT_ico, halign⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hu.pos)
    (hinner_lim.eventually (Ioi_mem_nhds (by linarith [hε.1] : 1 - ε < 1)))).exists
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.restrict_Icc hT_ico.1.le hT_ico.2).continuousOn.norm)
  refine ⟨T_eps, ⟨hT_ico.1.le, hT_ico.2⟩, max M η, hη_pos.trans_le (le_max_right _ _), hT_ico.1,
    hη_pos.trans_le (hnorm_η T_eps ⟨hT_ico.1.le, hT_ico.2⟩), halign.le, fun t ht ↦
      (by simpa [Real.norm_eq_abs] using hM t ht : ‖u t‖ ≤ M).trans (le_max_left _ _)⟩

/-- **Norm lower bound and directional alignment (Lemma 19)**: whenever the
maximal forward NCF gradient flow starting at `u₀` does not exist globally and converge to `0`,
there exist a trajectory `u`, constants `η > 0`, `T ≥ 0`, and a non-negative sphere KKT point
`u_star` such that for every `ε ∈ (0, 1)` there exist `T_eps ≥ T` (`0 < T_eps`) and `B_eps > 0`
carrying a local ODE solution on `[0, T_eps]` satisfying `T ≤ t → η ≤ ‖u t‖`, `‖u t‖ ≤ B_eps`,
`u 0 = u₀`, `u T_eps ≠ 0`, `1 - ε ≤ ⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫_ℝ`, and uniqueness against
every local forward solution on `[0, T_eps]`. -/
theorem lemma_low_bd_U {d k n : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsHomogeneousNet L H) (z : EuclideanSpace ℝ (Fin n))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u₀ : EuclideanSpace ℝ (Fin k))
    (hne : ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.IsGlobalForwardODESol (gradient (ncf z X H)) univ u₀ u ∧ Tendsto u atTop (𝓝 0)) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (η T : ℝ) (u_star : EuclideanSpace ℝ (Fin k)),
      (0 < η ∧ 0 ≤ T) ∧
      IsNonnegSphereKKTPoint 1 (ncf z X H) u_star ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ T_eps ≥ T, ∃ B_eps > (0 : ℝ),
        0 < T_eps ∧
        (∀ t ∈ Icc 0 T_eps,
          HasDerivWithinAt u (gradient (ncf z X H) (u t)) (Icc 0 T_eps) t ∧
          (T ≤ t → η ≤ ‖u t‖) ∧
          ‖u t‖ ≤ B_eps) ∧
        u 0 = u₀ ∧
        u T_eps ≠ 0 ∧
        1 - ε ≤ ⟪‖u T_eps‖⁻¹ • u T_eps, u_star⟫_ℝ ∧
        (∀ y : ℝ → EuclideanSpace ℝ (Fin k),
          ODE.IsLocalForwardODESol (gradient (ncf z X H)) univ u₀ T_eps y →
          EqOn y u (Icc 0 T_eps)) := by
  have hv_lip : LocallyLipschitzOn univ (gradient (ncf z X H)) :=
    (locallyLipschitz_grad_ncf hH.toIsSmoothHomogeneousNet z X).locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ u₀) with
    ⟨u, hu, _⟩ | ⟨T_star, _, u, _, hu, _, hexit⟩
  · obtain ⟨η, hη, T, hT, u_star, hkkt, hnorm, halign⟩ :=
      lemma_low_bd_U_global hH z X hu fun h0 ↦ hne ⟨u, hu, h0⟩
    refine ⟨u, η, T, u_star, ⟨hη, hT⟩, hkkt, fun ε hε ↦ ?_⟩
    obtain ⟨T_eps, hT_eps, B_eps, hB_eps, hT_pos, hdot, hbd⟩ := halign ε hε
    have hu_loc := hu.restrict_Icc hT_pos.le
    exact ⟨T_eps, hT_eps, B_eps, hB_eps, hT_pos, fun t ht ↦
      ⟨hu_loc.hasDerivWithinAt ht, fun hTt ↦ hnorm t hTt, hbd t ht⟩, hu.apply_zero,
      norm_pos_iff.mp (hη.trans_le (hnorm T_eps hT_eps)), hdot,
      fun _ hy ↦ ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hy hu_loc⟩
  · have hblow : Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_star) atTop :=
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ _)
    obtain ⟨η, hη, T, hT_ico, u_star, hkkt, hnorm, halign⟩ := lemma_low_bd_U_ico hH z X hu hblow
    refine ⟨u, η, T, u_star, ⟨hη, hT_ico.1⟩, hkkt, fun ε hε ↦ ?_⟩
    obtain ⟨T_eps, hT_eps, B_eps, hB_eps, hT_pos, _, hdot, hbd⟩ := halign ε hε
    have hu_loc := hu.restrict_Icc hT_pos.le hT_eps.2
    exact ⟨T_eps, hT_eps.1, B_eps, hB_eps, hT_pos, fun t ht ↦
      ⟨hu_loc.hasDerivWithinAt ht, fun hTt ↦ hnorm t ⟨hTt, ht.2.trans_lt hT_eps.2⟩, hbd t ht⟩,
      hu.apply_zero, norm_pos_iff.mp (hη.trans_le (hnorm T_eps hT_eps)), hdot,
      fun _ hy ↦ ODE.eqOn_Icc_of_locallyLipschitzOn hv_lip hy hu_loc⟩

end LowerBoundAndTraces

end Papers.arxiv_2403_08121
