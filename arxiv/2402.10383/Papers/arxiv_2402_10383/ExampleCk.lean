module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Peter Schlosser,
   "Interpolation between domains of powers of operators in quaternionic Banach spaces",
   arXiv:2402.10383, https://arxiv.org/abs/2402.10383, DOI: https://doi.org/10.1090/proc/17020.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10383.BoundedContDiff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Interpolation Intermediate Spaces of Bounded Continuously Differentiable Functions

This module completes Example 2.10 from Section 2 of Colombo and Schlosser, *Interpolation between
domains of powers of operators in quaternionic Banach spaces* (`arXiv:2402.10383v1`), under
standard Lean axioms:

1. **Class $K_{1/2}$ membership via iterated coordinate Steklov averages**:
   `boundedContDiffQuat_one_inClassK` proves $C^1_b(\mathbb{R}^n, \mathbb{H}) \in K_{1/2}(C^0_b,
   C^2_b)$ for all $n \in \mathbb{N}$ via $n$-fold coordinate Steklov averages at scale
   $h = \sqrt{t} \in (0, 1]$, paired with `boundedContDiffQuat_one_inClassJ` in
   `boundedContDiffQuat_one_inClassJ_and_inClassK`.
2. **Endpoint separation at $p = \infty$ ($n \ge 1$)**: pulling back $u \mapsto \max(0, 1 - |u|)$
   and its 1D double-Steklov regularizations along the first coordinate yields an element of
   $(C^0_b, C^2_b)_{1/2, \infty} \setminus C^1_b(\mathbb{R}^n, \mathbb{H})$.
3. **Finite-exponent separation for $1 \le p < \infty$ ($n \ge 1$)**: by the closed graph theorem
   and `QuatCompatibleCouple.denseRange_ofInter`, equality with $(C^0_b, C^2_b)_{1/2, p}$ would
   make $C^2_b$ dense in $C^1_b$, forcing uniform continuity of `fderiv ℝ f` for all $f \in C^1_b$,
   refuted by pulling back $\sin(u^3)/(1 + u^2)$.

## Main declarations

- `Papers.arxiv_2402_10383.boundedContDiffQuat_one_inClassK`,
  `Papers.arxiv_2402_10383.boundedContDiffQuat_one_inClassJ_and_inClassK`
- `Papers.arxiv_2402_10383.range_c1ToSumCLM_ne_range_toSum`,
  `Papers.arxiv_2402_10383.ambientRange_boundedContDiffQuat_one_ne_interpSpace`,
  `Papers.arxiv_2402_10383.not_exists_cle_boundedContDiffQuat_one_interpSpace`,
  `Papers.arxiv_2402_10383.boundedContDiffQuat_one_intermediate_not_interpSpace`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.10383v1`), Section 2,
Example 2.10 (lines 259–268; in the paper $\mathbb{N} = \{1, 2, \dots\}$, so `1 ≤ n`):
$C^1(\mathbb{R}^n) \in J_{1/2}(C, C^2) \cap K_{1/2}(C, C^2)$ and
$C^1(\mathbb{R}^n) \neq (C(\mathbb{R}^n), C^2(\mathbb{R}^n))_{1/2, p}$ for all $p \in [1, \infty]$.

## Formalization Notes

None.
-/

public noncomputable section
open Filter MeasureTheory Set Topology
open scoped Quaternion RightActions ENNReal Papers.arxiv_2402_10383

namespace Papers.arxiv_2402_10383

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Iterated Coordinate Steklov Averages and Membership in $K_{1/2}(C^0_b, C^2_b)$ -/

section SteklovK
private theorem norm_inv_smul_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h M : ℝ} (hh : 0 < h) {ψ : ℝ → F} (hb : ∀ s ∈ uIoc (0 : ℝ) h, ‖ψ s‖ ≤ M) :
    ‖h⁻¹ • ∫ s in (0 : ℝ)..h, ψ s‖ ≤ M := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_pos hh] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)).trans_eq
    (by have := hh.ne'; field_simp)
private def avgDir {n : ℕ} (v : Euc n) (h : ℝ) (g : Euc n → ℍ) : Euc n → ℍ :=
  fun x ↦ h⁻¹ • ∫ s in (0 : ℝ)..h, g (x + s • v)
private theorem avgDir_contDiff {n m : ℕ} (v : Euc n) (h : ℝ) {g : Euc n → ℍ}
    (hg : ContDiff ℝ m g) : ContDiff ℝ m (avgDir v h g) := by
  let L : (Euc n × ℝ) →L[ℝ] Euc n :=
    ContinuousLinearMap.fst ℝ (Euc n) ℝ + (ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight v
  have hcomp : ContDiff ℝ (m : ℕ∞) (fun p : Euc n × ℝ ↦ g (L p)) :=
    (hg : ContDiff ℝ (m : ℕ∞) g).comp L.contDiff
  exact (hcomp.parametric_intervalIntegral :
    ContDiff ℝ (m : ℕ∞) (fun x : Euc n ↦ ∫ s in (0 : ℝ)..h, g (L (x, s)))).const_smul h⁻¹
private theorem norm_avgDir_le {n : ℕ} (v : Euc n) {h M₀ : ℝ} (hh : 0 < h) {g : Euc n → ℍ}
    (hg : ∀ x, ‖g x‖ ≤ M₀) (x : Euc n) : ‖avgDir v h g x‖ ≤ M₀ :=
  norm_inv_smul_integral_le hh fun s _ ↦ hg (x + s • v)
private theorem norm_avgDir_sub_le {n : ℕ} (v : Euc n) {h M₁ : ℝ} (hh : 0 < h) (hM₁ : 0 ≤ M₁)
    {g : Euc n → ℍ} (hg : ContDiff ℝ 1 g) (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (x : Euc n) :
    ‖avgDir v h g x - g x‖ ≤ M₁ * h * ‖v‖ := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by simp)
  have hconst : h⁻¹ • (∫ _ in (0 : ℝ)..h, g x) = g x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have hint_g : IntervalIntegrable (fun s : ℝ ↦ g (x + s • v)) volume 0 h :=
    (hg.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 h
  rw [avgDir, ← hconst, ← smul_sub,
    ← intervalIntegral.integral_sub hint_g intervalIntegrable_const]
  refine norm_inv_smul_integral_le hh fun s hs ↦ ?_
  rw [uIoc_of_le hh.le] at hs
  calc ‖g (x + s • v) - g x‖
      ≤ M₁ * ‖(x + s • v) - x‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ hg_diff y) (fun y _ ↦ hg' y) (mem_univ x) (mem_univ (x + s • v))
    _ = M₁ * (s * ‖v‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
    _ ≤ M₁ * h * ‖v‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)) hM₁
private theorem fderiv_avgDir {n : ℕ} (v : Euc n) (h : ℝ) {g : Euc n → ℍ} (hg : ContDiff ℝ 1 g)
    (x : Euc n) : fderiv ℝ (avgDir v h g) x = h⁻¹ • ∫ s in (0 : ℝ)..h, fderiv ℝ g (x + s • v) := by
  let L : (Euc n × ℝ) →L[ℝ] Euc n :=
    ContinuousLinearMap.fst ℝ (Euc n) ℝ + (ContinuousLinearMap.snd ℝ (Euc n) ℝ).smulRight v
  let F : Euc n → ℝ → ℍ := fun y s ↦ g (L (y, s))
  have hhas := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := F) (x₀ := x) (a := 0) (b := h) Filter.univ_mem (hg.comp L.contDiff).contDiffOn).const_smul
    h⁻¹
  have hf_eq (s : ℝ) : fderiv ℝ (fun y ↦ F y s) x = fderiv ℝ g (x + s • v) := by
    have h1 := ((hg.differentiable (by simp)) (x + s • v)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (s • v))
    rw [ContinuousLinearMap.comp_id] at h1; exact h1.fderiv
  have heq_fd := hhas.fderiv; change fderiv ℝ (avgDir v h g) x = _ at heq_fd
  simp_rw [hf_eq] at heq_fd; exact heq_fd
private theorem norm_fderiv_avgDir_le {n : ℕ} (v : Euc n) {h M₁ : ℝ} (hh : 0 < h) {g : Euc n → ℍ}
    (hg : ContDiff ℝ 1 g) (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (x : Euc n) :
    ‖fderiv ℝ (avgDir v h g) x‖ ≤ M₁ := by
  rw [fderiv_avgDir v h hg x]; exact norm_inv_smul_integral_le hh fun s _ ↦ hg' (x + s • v)
private theorem fderiv_avgDir_self {n : ℕ} (v : Euc n) (h : ℝ) {g : Euc n → ℍ}
    (hg : ContDiff ℝ 1 g) (x : Euc n) :
    fderiv ℝ (avgDir v h g) x v = h⁻¹ • (g (x + h • v) - g x) := by
  rw [fderiv_avgDir v h hg x, FunLike.coe_smul, Pi.smul_apply]; congr 1
  have hcont_fd : Continuous (fun s : ℝ ↦ fderiv ℝ g (x + s • v)) :=
    (hg.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  let ev : (Euc n →L[ℝ] ℍ) →L[ℝ] ℍ := ContinuousLinearMap.apply ℝ ℍ v
  have hcomm : ev (∫ s in (0 : ℝ)..h, fderiv ℝ g (x + s • v)) =
      ∫ s in (0 : ℝ)..h, fderiv ℝ g (x + s • v) v :=
    (ev.intervalIntegral_comp_comm (μ := volume) (hcont_fd.intervalIntegrable 0 h)).symm
  rw [show (∫ s in (0 : ℝ)..h, fderiv ℝ g (x + s • v)) v =
    ev (∫ s in (0 : ℝ)..h, fderiv ℝ g (x + s • v)) from rfl, hcomm]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) h,
      HasDerivAt (fun r : ℝ ↦ g (x + r • v)) (fderiv ℝ g (x + s • v) v) s := fun s _ ↦ by
    have h0 := ((hasDerivAt_id s).smul_const v).const_add x; rw [one_smul] at h0
    exact ((hg.differentiable (by simp)) (x + s • v)).hasFDerivAt.comp_hasDerivAt s h0
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((ev.continuous.comp hcont_fd).intervalIntegrable 0 h)
private theorem avgDir_comm {n : ℕ} (v₁ v₂ : Euc n) {h : ℝ} (hh : 0 < h) {g : Euc n → ℍ}
    (hg : Continuous g) : avgDir v₁ h (avgDir v₂ h g) = avgDir v₂ h (avgDir v₁ h g) := by
  funext x; simp only [avgDir, intervalIntegral.integral_smul]; congr 1; congr 1
  simp_rw [intervalIntegral.integral_of_le hh.le]
  let F : ℝ → ℝ → ℍ := fun s r ↦ g (x + s • v₁ + r • v₂)
  have hF_cont : Continuous (Function.uncurry F) :=
    hg.comp ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))
  have hint_rect : IntegrableOn (Function.uncurry F) (Ioc 0 h ×ˢ Ioc 0 h) (volume.prod volume) :=
    (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_prod : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 h)).prod (volume.restrict (Ioc 0 h))) := by
    rwa [Measure.prod_restrict]
  exact (MeasureTheory.integral_integral_swap hint_prod).trans (by simp_rw [F, add_right_comm x])
private def avgList {n : ℕ} (h : ℝ) (l : List (Fin n)) (g : Euc n → ℍ) : Euc n → ℍ :=
  l.foldr (fun i acc ↦ avgDir (EuclideanSpace.single i 1) h acc) g
private theorem avgList_contDiff {n m : ℕ} (h : ℝ) (l : List (Fin n)) {g : Euc n → ℍ}
    (hg : ContDiff ℝ m g) : ContDiff ℝ m (avgList h l g) := by
  induction l with | nil => exact hg | cons _ _ ih => exact avgDir_contDiff _ h ih
private theorem norm_avgList_le {n : ℕ} {h M₀ : ℝ} (hh : 0 < h) (l : List (Fin n))
    {g : Euc n → ℍ} (hb : ∀ x, ‖g x‖ ≤ M₀) (x : Euc n) : ‖avgList h l g x‖ ≤ M₀ := by
  induction l generalizing x with
  | nil => exact hb x | cons _ _ ih => exact norm_avgDir_le _ hh ih x
private theorem norm_fderiv_avgList_le {n : ℕ} {h M₁ : ℝ} (hh : 0 < h) (l : List (Fin n))
    {g : Euc n → ℍ} (hg : ContDiff ℝ 1 g) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (x : Euc n) :
    ‖fderiv ℝ (avgList h l g) x‖ ≤ M₁ := by
  induction l generalizing x with
  | nil => exact hb x
  | cons _ l ih => exact norm_fderiv_avgDir_le _ hh (avgList_contDiff h l hg) ih x
private theorem norm_avgList_sub_le {n : ℕ} {h M₁ : ℝ} (hh : 0 < h) (hM₁ : 0 ≤ M₁)
    (l : List (Fin n)) {g : Euc n → ℍ} (hg : ContDiff ℝ 1 g) (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁)
    (x : Euc n) : ‖avgList h l g x - g x‖ ≤ l.length * h * M₁ := by
  induction l with
  | nil => simp [avgList]
  | cons i l ih =>
    have hstep := norm_avgDir_sub_le (EuclideanSpace.single i (1 : ℝ)) hh hM₁
      (avgList_contDiff h l hg) (norm_fderiv_avgList_le hh l hg hb) x
    rw [show ‖(EuclideanSpace.single i (1 : ℝ) : Euc n)‖ = 1 by simp [PiLp.norm_single],
      mul_one] at hstep
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (avgDir (EuclideanSpace.single i 1) h (avgList h l g) x) (avgList h l g x) (g x)
    change ‖avgDir (EuclideanSpace.single i 1) h (avgList h l g) x - g x‖ ≤
      ↑(i :: l).length * h * M₁
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; nlinarith
private theorem avgList_perm {n : ℕ} {h : ℝ} (hh : 0 < h) {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) {g : Euc n → ℍ} (hg : Continuous g) : avgList h l₁ g = avgList h l₂ g := by
  induction hp with
  | nil => rfl
  | cons i _ ih =>
    change avgDir (EuclideanSpace.single i 1) h (avgList h _ g) =
      avgDir (EuclideanSpace.single i 1) h (avgList h _ g); rw [ih]
  | swap i j l =>
    exact avgDir_comm _ _ hh (contDiff_zero.mp (avgList_contDiff h l (contDiff_zero.mpr hg)))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
private theorem clm_eq_sum_proj_smulRight {n : ℕ} (L : Euc n →L[ℝ] ℍ) :
    L = ∑ i : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (L (EuclideanSpace.single i 1)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ i : Fin n, (v i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [ContinuousLinearMap.smulRight_apply]
private theorem steklov_c2_approx {n : ℕ} (f : BoundedContDiffQuat n 1) {h : ℝ} (hh : 0 < h) :
    ∃ (a : BoundedContDiffQuat n 0) (b : BoundedContDiffQuat n 2),
      ⇑a + ⇑b = ⇑f ∧ ‖a‖ ≤ n * h * ‖f‖ ∧ ‖b‖ ≤ (2 + 2 * n / h) * ‖f‖ := by
  set S : Euc n → ℍ := avgList h (List.finRange n) ⇑f
  have hS_cd1 : ContDiff ℝ 1 S := avgList_contDiff h _ f.contDiff
  have hS_norm (x : Euc n) : ‖S x‖ ≤ ‖f‖ := norm_avgList_le hh _ f.norm_apply_le x
  have hS_fd1 (x : Euc n) : ‖fderiv ℝ S x‖ ≤ ‖f‖ :=
    norm_fderiv_avgList_le hh _ f.contDiff (f.norm_fderiv_le_norm le_rfl) x
  have hS_diff (x : Euc n) : ‖f x - S x‖ ≤ n * h * ‖f‖ := by
    rw [norm_sub_rev]
    simpa [S, List.length_finRange] using norm_avgList_sub_le hh (norm_nonneg f)
      (List.finRange n) f.contDiff (f.norm_fderiv_le_norm le_rfl) x
  let g_rem (i : Fin n) : Euc n → ℍ := avgList h ((List.finRange n).erase i) ⇑f
  let d (i : Fin n) (x : Euc n) : ℍ :=
    h⁻¹ • (g_rem i (x + h • EuclideanSpace.single i 1) - g_rem i x)
  have hg_cd1 (i : Fin n) : ContDiff ℝ 1 (g_rem i) := avgList_contDiff h _ f.contDiff
  have hg_fd (i : Fin n) (y : Euc n) : ‖fderiv ℝ (g_rem i) y‖ ≤ ‖f‖ :=
    norm_fderiv_avgList_le hh _ f.contDiff (f.norm_fderiv_le_norm le_rfl) y
  have hd_eq (i : Fin n) (x : Euc n) : fderiv ℝ S x (EuclideanSpace.single i 1) = d i x := by
    have hS_eq : S = avgDir (EuclideanSpace.single i 1) h (g_rem i) :=
      avgList_perm hh (List.perm_cons_erase (List.mem_finRange i)) f.continuous
    rw [hS_eq, fderiv_avgDir_self _ h (hg_cd1 i) x]
  have hd_cd1 (i : Fin n) : ContDiff ℝ 1 (d i) :=
    (((hg_cd1 i).comp (contDiff_id.add contDiff_const)).sub (hg_cd1 i)).const_smul h⁻¹
  have hd_fderiv_le (i : Fin n) (x : Euc n) : ‖fderiv ℝ (d i) x‖ ≤ (2 / h) * ‖f‖ := by
    have hdiff_gi := (hg_cd1 i).differentiable (by simp)
    have hsh : HasFDerivAt (fun y ↦ g_rem i (y + h • EuclideanSpace.single i 1))
        (fderiv ℝ (g_rem i) (x + h • EuclideanSpace.single i 1)) x := by
      have h0 := (hdiff_gi (x + h • EuclideanSpace.single i 1)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (h • EuclideanSpace.single i 1))
      rwa [ContinuousLinearMap.comp_id] at h0
    have hd_has : HasFDerivAt (d i)
        (h⁻¹ • (fderiv ℝ (g_rem i) (x + h • EuclideanSpace.single i 1) -
          fderiv ℝ (g_rem i) x)) x := (hsh.sub (hdiff_gi x).hasFDerivAt).const_smul h⁻¹
    rw [hd_has.fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    have hsum : ‖fderiv ℝ (g_rem i) (x + h • EuclideanSpace.single i 1) -
        fderiv ℝ (g_rem i) x‖ ≤ 2 * ‖f‖ := by
      have := norm_sub_le (fderiv ℝ (g_rem i) (x + h • EuclideanSpace.single i 1))
        (fderiv ℝ (g_rem i) x)
      linarith [hg_fd i (x + h • EuclideanSpace.single i 1), hg_fd i x]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh.le)).trans_eq
      (by have := hh.ne'; field_simp)
  let SR (i : Fin n) : ℍ →L[ℝ] (Euc n →L[ℝ] ℍ) :=
    ContinuousLinearMap.smulRightL ℝ (Euc n) ℍ (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hSR_norm (i : Fin n) : ‖SR i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun v ↦ ?_
    change ‖(EuclideanSpace.proj (𝕜 := ℝ) i v) • q‖ ≤ ‖q‖ * ‖v‖; rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg q)
  let F' : Euc n → (Euc n →L[ℝ] ℍ) := fun x ↦ ∑ i ∈ Finset.univ, SR i (d i x)
  have hF'_eq : fderiv ℝ S = F' := funext fun x ↦ by
    rw [clm_eq_sum_proj_smulRight (fderiv ℝ S x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hd_eq i x]; rfl
  have hS_cd2 : ContDiff ℝ 2 S := contDiff_succ_iff_hasFDerivAt.mpr
    ⟨F', ContDiff.sum fun i _ ↦ (SR i).contDiff.comp (hd_cd1 i),
      fun x ↦ hF'_eq ▸ ((hS_cd1.differentiable (by simp)) x).hasFDerivAt⟩
  have hS_fd2 (x : Euc n) : ‖fderiv ℝ (fderiv ℝ S) x‖ ≤ (2 * n / h) * ‖f‖ := by
    rw [hF'_eq]
    have hsum_has : HasFDerivAt F' (∑ i ∈ Finset.univ, (SR i).comp (fderiv ℝ (d i) x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (SR i).hasFDerivAt.comp x
        (((hd_cd1 i).differentiable (by simp)) x).hasFDerivAt
    rw [hsum_has.fderiv]; refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ i ∈ Finset.univ, ‖(SR i).comp (fderiv ℝ (d i) x)‖
        ≤ ∑ _i ∈ Finset.univ (α := Fin n), (2 / h) * ‖f‖ := Finset.sum_le_sum fun i _ ↦
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (hSR_norm i) (hd_fderiv_le i x) (norm_nonneg _) zero_le_one)).trans_eq
              (one_mul _)
      _ = (2 * n / h) * ‖f‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  set a := BoundedContDiffQuat.ofContinuousBounded (⇑f - S)
    (f.continuous.sub hS_cd1.continuous) (n * h * ‖f‖) hS_diff
  set b := BoundedContDiffQuat.ofContDiffTwoBounded S hS_cd2
    ‖f‖ ‖f‖ ((2 * n / h) * ‖f‖) hS_norm hS_fd1 hS_fd2
  refine ⟨a, b, ?_, BoundedContDiffQuat.norm_ofContinuousBounded_le _ _ _ _,
    (BoundedContDiffQuat.norm_ofContDiffTwoBounded_le _ _ _ _ _ _ _ _).trans_eq (by ring)⟩
  funext x; simp [a, b, BoundedContDiffQuat.coe_ofContinuousBounded,
    BoundedContDiffQuat.coe_ofContDiffTwoBounded]

/-- **Class $K_{1/2}$ property for $C^1_b(\mathbb{R}^n, \mathbb{H})$**:
$C^1_b(\mathbb{R}^n, \mathbb{H}) \in K_{1/2}\big(C^0_b(\mathbb{R}^n, \mathbb{H}),
C^2_b(\mathbb{R}^n, \mathbb{H})\big)$ for every $n \in \mathbb{N}$. -/
theorem boundedContDiffQuat_one_inClassK (n : ℕ) :
    (ckQuatCouple n).InClassK (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) := by
  refine ⟨ckQuatCouple_isQuatIntermediate n, 3 * n + 2, by positivity, fun t ht f ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · have hk : (ckQuatCouple n).kFunctional t (c1ToSumCLM n f) ≤ ‖f‖ := by
      rw [QuatCompatibleCouple.kFunctional_def, c1ToSumCLM_apply,
        QuatCompatibleCouple.fstToSum_apply]
      exact ((ckQuatCouple n).realCouple.kFunctional_fstToSum_le ht.le _).trans
        (norm_ckLeInclusion_le n (Nat.zero_le 1) f)
    have hrpow : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1 (by positivity)
    have hcoef : 1 ≤ (3 * (n : ℝ) + 2) * t ^ (1 / 2 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hk.trans ((le_mul_of_one_le_left (norm_nonneg f) hcoef).trans_eq (by ring))
  · set h := Real.sqrt t
    have hh_pos : 0 < h := Real.sqrt_pos.mpr ht
    have hh_le_one : h ≤ 1 := Real.sqrt_le_one.mpr ht1.le
    have hh_sq : h * h = t := Real.mul_self_sqrt ht.le
    obtain ⟨a, b, hab_fn, ha_le, hb_le⟩ := steklov_c2_approx f hh_pos
    have hab_sum : (ckQuatCouple n).realCouple.fstToSum a +
        (ckQuatCouple n).realCouple.sndToSum b = c1ToSumCLM n f := by
      refine (ckQuatCouple n).realCouple.sumSpace_ext ?_
      change (ckQuatCouple n).sumSpaceEmbed
        ((ckQuatCouple n).fstToSum a + (ckQuatCouple n).sndToSum b) =
        (ckQuatCouple n).sumSpaceEmbed (c1ToSumCLM n f)
      rw [map_add, QuatCompatibleCouple.sumSpaceEmbed_fstToSum,
        QuatCompatibleCouple.sumSpaceEmbed_sndToSum, ckQuatCouple_embed₀, ckQuatCouple_embed₁,
        sumSpaceEmbed_c1ToSumCLM, hab_fn]
    have hk := TauCeti.CompatibleCouple.kFunctional_le ht.le hab_sum
    rw [← QuatCompatibleCouple.kFunctional_def] at hk
    have hth : t * ((2 + 2 * n / h) * ‖f‖) = (2 * h * h + 2 * n * h) * ‖f‖ := by
      rw [← hh_sq]; have := hh_pos.ne'; field_simp
    have hh2_le : h * h ≤ h := by nlinarith
    rw [← Real.sqrt_eq_rpow]
    calc (ckQuatCouple n).kFunctional t (c1ToSumCLM n f)
        ≤ n * h * ‖f‖ + t * ((2 + 2 * n / h) * ‖f‖) :=
          hk.trans (add_le_add ha_le (mul_le_mul_of_nonneg_left hb_le ht.le))
      _ = (n * h + 2 * h * h + 2 * n * h) * ‖f‖ := by rw [hth]; ring
      _ ≤ (3 * n + 2) * h * ‖f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)

/-- **Combined $J_{1/2} \cap K_{1/2}$ membership for $C^1_b(\mathbb{R}^n, \mathbb{H})$**:
$C^1_b(\mathbb{R}^n, \mathbb{H}) \in J_{1/2}(C^0_b, C^2_b) \cap K_{1/2}(C^0_b, C^2_b)$ for all
$n \in \mathbb{N}$. -/
theorem boundedContDiffQuat_one_inClassJ_and_inClassK (n : ℕ) :
    (ckQuatCouple n).InClassJ (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) ∧
      (ckQuatCouple n).InClassK (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) :=
  ⟨boundedContDiffQuat_one_inClassJ n, boundedContDiffQuat_one_inClassK n⟩
end SteklovK

/-! ### 2. One-Dimensional Pullbacks Along the First Coordinate (`1 ≤ n`) -/

section Pullback1D
private def quatReCLM : ℍ →L[ℝ] ℝ where
  toLinearMap := { toFun := fun q ↦ q.re, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  cont := Quaternion.continuous_re
@[simp] private theorem quatReCLM_apply (q : ℍ) : quatReCLM q = q.re := rfl
private def realToQuatCLM : ℝ →L[ℝ] ℍ := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ)
private def coord0CLM {n : ℕ} (hn : 1 ≤ n) : Euc n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hn⟩
private def embLine {n : ℕ} (hn : 1 ≤ n) : ℝ →L[ℝ] Euc n :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single ⟨0, hn⟩ 1)
@[simp] private theorem coord0CLM_embLine {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    coord0CLM hn (embLine hn r) = r := by simp [embLine, coord0CLM, EuclideanSpace.single]
private def pullback1D {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) : Euc n → ℍ :=
  (⇑realToQuatCLM ∘ ψ) ∘ ⇑(coord0CLM hn)
private theorem pullback1D_apply {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (x : Euc n) :
    pullback1D hn ψ x = ψ (coord0CLM hn x) • (1 : ℍ) := rfl
private theorem norm_pullback1D {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (x : Euc n) :
    ‖pullback1D hn ψ x‖ = |ψ (coord0CLM hn x)| := by simp [pullback1D_apply]
private theorem hasFDerivAt_pullback1D {n : ℕ} (hn : 1 ≤ n) {ψ : ℝ → ℝ} {d : ℝ} (x : Euc n)
    (hd : HasDerivAt ψ d (coord0CLM hn x)) :
    HasFDerivAt (pullback1D hn ψ) ((coord0CLM hn).smulRight (realToQuatCLM d)) x := by
  have h0 := (realToQuatCLM.hasFDerivAt.comp_hasDerivAt (coord0CLM hn x) hd).hasFDerivAt.comp x
    (coord0CLM hn).hasFDerivAt
  rwa [ContinuousLinearMap.toSpanSingleton_comp] at h0
private theorem norm_smulRight_coord0CLM_le {n : ℕ} (hn : 1 ≤ n) (q : ℍ) :
    ‖(coord0CLM hn).smulRight q‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun v ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm ‖q‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v ⟨0, hn⟩) (norm_nonneg q)
private def pullback1D_c0 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (M₀ : ℝ) (hb₀ : ∀ u, |ψ u| ≤ M₀) : BoundedContDiffQuat n 0 :=
  BoundedContDiffQuat.ofContinuousBounded (pullback1D hn ψ)
    (realToQuatCLM.continuous.comp (hψ.comp (coord0CLM hn).continuous)) M₀
    (fun x ↦ by rw [norm_pullback1D]; exact hb₀ _)
@[simp] private theorem coe_pullback1D_c0 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (M₀ : ℝ) (hb₀ : ∀ u, |ψ u| ≤ M₀) : ⇑(pullback1D_c0 hn ψ hψ M₀ hb₀) = pullback1D hn ψ :=
  BoundedContDiffQuat.coe_ofContinuousBounded _ _ _ _
private def pullback1D_c1 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (M₀ M₁ : ℝ)
    (hb₀ : ∀ u, |ψ u| ≤ M₀) (hb₁ : ∀ u, |deriv ψ u| ≤ M₁) : BoundedContDiffQuat n 1 :=
  BoundedContDiffQuat.ofContDiffOneBounded (pullback1D hn ψ)
    ((realToQuatCLM.contDiff.comp hψ).comp (coord0CLM hn).contDiff) M₀ M₁
    (fun x ↦ by rw [norm_pullback1D]; exact hb₀ _)
    (fun x ↦ by
      rw [(hasFDerivAt_pullback1D hn x
        (((hψ.differentiable (by simp)) (coord0CLM hn x)).hasDerivAt)).fderiv]
      exact (norm_smulRight_coord0CLM_le hn _).trans (by simpa [realToQuatCLM] using hb₁ _))
@[simp] private theorem coe_pullback1D_c1 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (M₀ M₁ : ℝ) (hb₀ : ∀ u, |ψ u| ≤ M₀) (hb₁ : ∀ u, |deriv ψ u| ≤ M₁) :
    ⇑(pullback1D_c1 hn ψ hψ M₀ M₁ hb₀ hb₁) = pullback1D hn ψ :=
  BoundedContDiffQuat.coe_ofContDiffOneBounded _ _ _ _ _ _
private def pullback1D_c2 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) (M₀ M₁ M₂ : ℝ)
    (hb₀ : ∀ u, |ψ u| ≤ M₀) (hb₁ : ∀ u, |deriv ψ u| ≤ M₁)
    (hb₂ : ∀ u, |deriv (deriv ψ) u| ≤ M₂) : BoundedContDiffQuat n 2 :=
  let L : ℝ →L[ℝ] (Euc n →L[ℝ] ℍ) :=
    (ContinuousLinearMap.smulRightL ℝ (Euc n) ℍ (coord0CLM hn)).comp realToQuatCLM
  have hL_norm : ∀ r : ℝ, ‖L r‖ ≤ |r| := fun r ↦
    (norm_smulRight_coord0CLM_le hn (realToQuatCLM r)).trans (by simp [realToQuatCLM])
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ' : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have hfd1_eq : fderiv ℝ (pullback1D hn ψ) = (⇑L ∘ deriv ψ) ∘ ⇑(coord0CLM hn) := funext fun x ↦
    (hasFDerivAt_pullback1D hn x
      (((hψ1.differentiable (by simp)) (coord0CLM hn x)).hasDerivAt)).fderiv
  BoundedContDiffQuat.ofContDiffTwoBounded (pullback1D hn ψ)
    ((realToQuatCLM.contDiff.comp hψ).comp (coord0CLM hn).contDiff) M₀ M₁ M₂
    (fun x ↦ by rw [norm_pullback1D]; exact hb₀ _)
    (fun x ↦ by rw [hfd1_eq]; exact (hL_norm _).trans (hb₁ _))
    (fun x ↦ by
      rw [hfd1_eq]
      have hd2 := ((hψ'.differentiable (by simp)) (coord0CLM hn x)).hasDerivAt
      have hhas2 := (L.hasFDerivAt.comp_hasDerivAt (coord0CLM hn x) hd2).hasFDerivAt.comp x
        (coord0CLM hn).hasFDerivAt
      rw [ContinuousLinearMap.toSpanSingleton_comp] at hhas2; rw [hhas2.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _
        ((abs_nonneg _).trans (hb₂ (coord0CLM hn x))) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]; rw [mul_comm]
      exact (mul_le_mul (hL_norm _) (PiLp.norm_apply_le v ⟨0, hn⟩)
        (norm_nonneg _) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hb₂ _) (norm_nonneg v)))
@[simp] private theorem coe_pullback1D_c2 {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (M₀ M₁ M₂ : ℝ) (hb₀ : ∀ u, |ψ u| ≤ M₀) (hb₁ : ∀ u, |deriv ψ u| ≤ M₁)
    (hb₂ : ∀ u, |deriv (deriv ψ) u| ≤ M₂) :
    ⇑(pullback1D_c2 hn ψ hψ M₀ M₁ M₂ hb₀ hb₁ hb₂) = pullback1D hn ψ :=
  BoundedContDiffQuat.coe_ofContDiffTwoBounded _ _ _ _ _ _ _ _
end Pullback1D

/-! ### 3. Separation at $p = \infty$ via Tent Function and Double Steklov Regularization -/

section EndpointTop
private def tent1D (u : ℝ) : ℝ := max 0 (1 - |u|)
private theorem continuous_tent1D : Continuous tent1D :=
  continuous_const.max (continuous_const.sub continuous_abs)
private theorem abs_tent1D_le_one (u : ℝ) : |tent1D u| ≤ 1 := by
  rw [tent1D, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by linarith [abs_nonneg u])
private theorem abs_tent1D_sub_le (u v : ℝ) : |tent1D u - tent1D v| ≤ |u - v| := by
  have hmax (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
    rw [abs_le]; constructor <;>
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;>
        linarith [le_abs_self (a - b), neg_abs_le (a - b)]
  refine (hmax (1 - |u|) (1 - |v|)).trans ?_
  rw [show (1 - |u|) - (1 - |v|) = -(|u| - |v|) by ring, abs_neg]
  exact abs_abs_sub_abs_le_abs_sub u v
private theorem not_differentiableAt_tent1D_zero : ¬ DifferentiableAt ℝ tent1D 0 := by
  intro hd
  have hpos_ev : tent1D =ᶠ[𝓝[>] (0 : ℝ)] fun r : ℝ ↦ 1 - r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    simp [tent1D, abs_of_pos hr.1, max_eq_right (by linarith [hr.2] : 0 ≤ 1 - r)]
  have hneg_ev : tent1D =ᶠ[𝓝[<] (0 : ℝ)] fun r : ℝ ↦ 1 + r := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr zero_lt_one)] with r hr
    simp [tent1D, abs_of_neg hr.2, sub_neg_eq_add, max_eq_right (by linarith [hr.1] : 0 ≤ 1 + r)]
  have hd_right : HasDerivWithinAt tent1D (-1) (Ioi 0) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0); rw [zero_sub] at h0
    exact h0.hasDerivWithinAt.congr_of_eventuallyEq hpos_ev (by simp [tent1D])
  have hd_left : HasDerivWithinAt tent1D 1 (Iio 0) 0 := by
    have h0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0); rw [zero_add] at h0
    exact h0.hasDerivWithinAt.congr_of_eventuallyEq hneg_ev (by simp [tent1D])
  have heq1 : deriv tent1D 0 = -1 :=
    (uniqueDiffWithinAt_Ioi 0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hd_right
  have heq2 : deriv tent1D 0 = 1 :=
    (uniqueDiffWithinAt_Iio 0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hd_left
  linarith
private def steklov1D (h : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ := h⁻¹ * ∫ s in (0 : ℝ)..h, φ (u + s)
private theorem hasDerivAt_steklov1D {h : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (u : ℝ) :
    HasDerivAt (steklov1D h φ) (h⁻¹ * (φ (u + h) - φ u)) u := by
  have heq : steklov1D h φ = fun w ↦ h⁻¹ * ((∫ x in (0 : ℝ)..(w + h), φ x) -
      ∫ x in (0 : ℝ)..w, φ x) := funext fun w ↦ by
    simp only [steklov1D]; congr 1
    have hshift : (∫ s in (0 : ℝ)..h, φ (w + s)) = ∫ x in w..(w + h), φ x := by
      simp_rw [add_comm w]; simp [intervalIntegral.integral_comp_add_right]
    rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 w) (hφ.intervalIntegrable w (w + h)), add_sub_cancel_left]
  rw [heq]
  have hd1 := intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 u)
    (hφ.stronglyMeasurableAtFilter volume (𝓝 u)) hφ.continuousAt
  have hd2 : HasDerivAt (fun w : ℝ ↦ ∫ x in (0 : ℝ)..(w + h), φ x) (φ (u + h)) u := by
    have hbase := (intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 (u + h))
      (hφ.stronglyMeasurableAtFilter volume (𝓝 (u + h))) hφ.continuousAt).comp u
      ((hasDerivAt_id u).add_const h)
    rwa [mul_one] at hbase
  exact (hd2.sub hd1).const_mul h⁻¹
private theorem contDiff_one_steklov1D {h : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ContDiff ℝ 1 (steklov1D h φ) := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun u ↦ (hasDerivAt_steklov1D hφ u).differentiableAt, ?_⟩
  rw [show deriv (steklov1D h φ) = fun u ↦ h⁻¹ * (φ (u + h) - φ u) from
    funext fun u ↦ (hasDerivAt_steklov1D hφ u).deriv]
  exact continuous_const.mul ((hφ.comp (continuous_id.add continuous_const)).sub hφ)
private theorem abs_avg1D_le {h C : ℝ} (hh : 0 < h) {ψ : ℝ → ℝ}
    (hb : ∀ s ∈ uIoc (0 : ℝ) h, |ψ s| ≤ C) : |h⁻¹ * ∫ s in (0 : ℝ)..h, ψ s| ≤ C := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := C)
    (f := ψ) fun s hs ↦ by rw [Real.norm_eq_abs]; exact hb s hs
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hh.le)).trans_eq
    (by have := hh.ne'; field_simp)
private theorem abs_steklov1D_le {h M : ℝ} (hh : 0 < h) {φ : ℝ → ℝ}
    (hb : ∀ u, |φ u| ≤ M) (u : ℝ) : |steklov1D h φ u| ≤ M :=
  abs_avg1D_le hh fun s _ ↦ hb (u + s)
private theorem abs_steklov1D_sub_self_le {h : ℝ} (hh : 0 < h) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hlip : ∀ u v, |φ u - φ v| ≤ |u - v|) (u : ℝ) : |steklov1D h φ u - φ u| ≤ h := by
  have hconst : h⁻¹ * (∫ _ in (0 : ℝ)..h, φ u) = φ u := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
  have hint_φ : IntervalIntegrable (fun s : ℝ ↦ φ (u + s)) volume 0 h :=
    (hφ.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  rw [steklov1D, ← hconst, ← mul_sub,
    ← intervalIntegral.integral_sub hint_φ intervalIntegrable_const]
  exact abs_avg1D_le hh fun s hs ↦ by
    rw [uIoc_of_le hh.le] at hs
    exact (hlip (u + s) u).trans (by rw [add_sub_cancel_left, abs_of_pos hs.1]; exact hs.2)
private theorem abs_steklov1D_lip {h : ℝ} (hh : 0 < h) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hlip : ∀ u v, |φ u - φ v| ≤ |u - v|) (u v : ℝ) :
    |steklov1D h φ u - steklov1D h φ v| ≤ |u - v| := by
  have hint (w : ℝ) : IntervalIntegrable (fun s : ℝ ↦ φ (w + s)) volume 0 h :=
    (hφ.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
  rw [steklov1D, steklov1D, ← mul_sub, ← intervalIntegral.integral_sub (hint u) (hint v)]
  exact abs_avg1D_le hh fun s _ ↦ (hlip (u + s) (v + s)).trans_eq (by congr 1; ring)
private theorem tent1D_double_steklov {h : ℝ} (hh : 0 < h) :
    ∃ g₂ : ℝ → ℝ, ContDiff ℝ 2 g₂ ∧ (∀ u, |tent1D u - g₂ u| ≤ 2 * h) ∧ (∀ u, |g₂ u| ≤ 1) ∧
      (∀ u, |deriv g₂ u| ≤ 1) ∧ (∀ u, |deriv (deriv g₂) u| ≤ 2 / h) := by
  set g₁ := steklov1D h tent1D; set g₂ := steklov1D h g₁
  have hg₁_cd : ContDiff ℝ 1 g₁ := contDiff_one_steklov1D continuous_tent1D
  have hg₁_lip : ∀ u v, |g₁ u - g₁ v| ≤ |u - v| :=
    abs_steklov1D_lip hh continuous_tent1D abs_tent1D_sub_le
  have hg₁_der_eq : deriv g₁ = fun u ↦ h⁻¹ * (tent1D (u + h) - tent1D u) :=
    funext fun u ↦ (hasDerivAt_steklov1D continuous_tent1D u).deriv
  have hg₁_der_le (u : ℝ) : |deriv g₁ u| ≤ 1 := by
    rw [hg₁_der_eq, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hl := abs_tent1D_sub_le (u + h) u; rw [add_sub_cancel_left, abs_of_pos hh] at hl
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hh.le)).trans_eq (inv_mul_cancel₀ hh.ne')
  have hg₂_cd1 : ContDiff ℝ 1 g₂ := contDiff_one_steklov1D hg₁_cd.continuous
  have hg₂_der_eq : deriv g₂ = fun u ↦ h⁻¹ * (g₁ (u + h) - g₁ u) :=
    funext fun u ↦ (hasDerivAt_steklov1D hg₁_cd.continuous u).deriv
  have hg₂_der_cd1 : ContDiff ℝ 1 (deriv g₂) := by
    rw [hg₂_der_eq]
    exact ((hg₁_cd.comp (contDiff_id.add contDiff_const)).sub hg₁_cd).const_smul h⁻¹
  have hg₂_cd2 : ContDiff ℝ 2 g₂ :=
    contDiff_succ_iff_deriv.mpr ⟨hg₂_cd1.differentiable (by simp), by simp, hg₂_der_cd1⟩
  refine ⟨g₂, hg₂_cd2, fun u ↦ ?_, abs_steklov1D_le hh (abs_steklov1D_le hh abs_tent1D_le_one),
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have h1 := abs_steklov1D_sub_self_le hh continuous_tent1D abs_tent1D_sub_le u
    have h2 := abs_steklov1D_sub_self_le hh hg₁_cd.continuous hg₁_lip u
    have htri : |tent1D u - g₂ u| ≤ |g₁ u - tent1D u| + |g₂ u - g₁ u| := by
      rw [show tent1D u - g₂ u = -(g₁ u - tent1D u) - (g₂ u - g₁ u) by ring]
      exact (abs_sub _ _).trans (by rw [abs_neg])
    linarith
  · rw [hg₂_der_eq, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hl := hg₁_lip (u + h) u; rw [add_sub_cancel_left, abs_of_pos hh] at hl
    exact (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hh.le)).trans_eq (inv_mul_cancel₀ hh.ne')
  · rw [hg₂_der_eq]
    have hd_sub : HasDerivAt (fun w : ℝ ↦ h⁻¹ * (g₁ (w + h) - g₁ w))
        (h⁻¹ * (deriv g₁ (u + h) - deriv g₁ u)) u := by
      have h1 := (((hg₁_cd.differentiable (by simp)) (u + h)).hasDerivAt).comp u
        ((hasDerivAt_id u).add_const h)
      rw [mul_one] at h1
      exact (h1.sub (((hg₁_cd.differentiable (by simp)) u).hasDerivAt)).const_mul h⁻¹
    rw [hd_sub.deriv, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hsum : |deriv g₁ (u + h) - deriv g₁ u| ≤ 2 := by
      have := abs_sub (deriv g₁ (u + h)) (deriv g₁ u); linarith [hg₁_der_le (u + h), hg₁_der_le u]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hh.le)).trans_eq
      (by have := hh.ne'; field_simp)
private theorem range_c1ToSumCLM_ne_range_toSum_top {n : ℕ} (hn : 1 ≤ n) :
    Set.range (c1ToSumCLM n) ≠ Set.range ((ckQuatCouple n).toSum (1 / 2) ∞) := by
  intro hrange
  set f₀ : BoundedContDiffQuat n 0 := pullback1D_c0 hn tent1D continuous_tent1D 1 abs_tent1D_le_one
  set u₀ : (ckQuatCouple n).SumSpace := (ckQuatCouple n).fstToSum f₀
  have hf₀_norm : ‖f₀‖ ≤ 1 := BoundedContDiffQuat.norm_ofContinuousBounded_le _ _ _ _
  have hk_bound : ∀ t > 0,
      t ^ (-(1 / 2 : ℝ)) * (ckQuatCouple n).realCouple.kFunctional t u₀ ≤ 6 := by
    intro t ht; rcases le_or_gt 1 t with ht1 | ht1
    · have hk : (ckQuatCouple n).realCouple.kFunctional t u₀ ≤ 1 := by
        rw [show u₀ = (ckQuatCouple n).realCouple.fstToSum f₀ from
          QuatCompatibleCouple.fstToSum_apply _ _]
        exact ((ckQuatCouple n).realCouple.kFunctional_fstToSum_le ht.le f₀).trans hf₀_norm
      have hr : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
      nlinarith [Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)),
        TauCeti.CompatibleCouple.kFunctional_nonneg (C := (ckQuatCouple n).realCouple)
          (u := u₀) ht.le]
    · set h := Real.sqrt t
      have hh_pos : 0 < h := Real.sqrt_pos.mpr ht
      have hh_le_one : h ≤ 1 := Real.sqrt_le_one.mpr ht1.le
      have hh_sq : h * h = t := Real.mul_self_sqrt ht.le
      obtain ⟨g₂, hg₂_cd, hg₂_diff, hg₂_0, hg₂_1, hg₂_2⟩ := tent1D_double_steklov hh_pos
      set a := pullback1D_c0 hn (fun u ↦ tent1D u - g₂ u)
        (continuous_tent1D.sub hg₂_cd.continuous) (2 * h) hg₂_diff
      set b := pullback1D_c2 hn g₂ hg₂_cd 1 1 (2 / h) hg₂_0 hg₂_1 hg₂_2
      have ha_le : ‖a‖ ≤ 2 * h := BoundedContDiffQuat.norm_ofContinuousBounded_le _ _ _ _
      have hb_le : ‖b‖ ≤ 2 + 2 / h :=
        (BoundedContDiffQuat.norm_ofContDiffTwoBounded_le _ _ _ _ _ _ _ _).trans_eq (by ring)
      have hab : (ckQuatCouple n).realCouple.fstToSum a +
          (ckQuatCouple n).realCouple.sndToSum b = u₀ := by
        refine (ckQuatCouple n).realCouple.sumSpace_ext ?_
        change (ckQuatCouple n).sumSpaceEmbed
          ((ckQuatCouple n).fstToSum a + (ckQuatCouple n).sndToSum b) =
          (ckQuatCouple n).sumSpaceEmbed ((ckQuatCouple n).fstToSum f₀)
        rw [map_add, QuatCompatibleCouple.sumSpaceEmbed_fstToSum,
          QuatCompatibleCouple.sumSpaceEmbed_sndToSum, QuatCompatibleCouple.sumSpaceEmbed_fstToSum,
          ckQuatCouple_embed₀, ckQuatCouple_embed₁, ckQuatCouple_embed₀]
        funext x; simp only [a, b, f₀, coe_pullback1D_c0, coe_pullback1D_c2, Pi.add_apply,
          pullback1D_apply, sub_smul, sub_add_cancel]
      have hk := (TauCeti.CompatibleCouple.kFunctional_le ht.le hab).trans
        (add_le_add ha_le (mul_le_mul_of_nonneg_left hb_le ht.le))
      have hcalc : 2 * h + t * (2 + 2 / h) ≤ 6 * h := by
        have h1 : t * (2 + 2 / h) = 2 * h * h + 2 * h := by
          rw [← hh_sq]; have := hh_pos.ne'; field_simp
        have h2 : h * h ≤ h := by nlinarith
        linarith
      have hk6 : (ckQuatCouple n).realCouple.kFunctional t u₀ ≤ 6 * t ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact hk.trans hcalc
      calc t ^ (-(1 / 2 : ℝ)) * (ckQuatCouple n).realCouple.kFunctional t u₀
          ≤ t ^ (-(1 / 2 : ℝ)) * (6 * t ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hk6 (Real.rpow_nonneg ht.le _)
        _ = 6 * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
        _ = 6 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]
  have hu₀_mem : u₀ ∈ (ckQuatCouple n).realCouple.kMethod (1 / 2) ∞ := by
    rw [TauCeti.CompatibleCouple.mem_kMethod_iff, TauCeti.CompatibleCouple.kMethodENorm_def,
      eLpNorm_exponent_top
        (TauCeti.CompatibleCouple.aestronglyMeasurable_rpow_neg_mul_kFunctional _ _)]
    refine eLpNormEssSup_lt_top_of_ae_bound (C := 6) ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
      (TauCeti.CompatibleCouple.kFunctional_nonneg ht.le))]
    exact hk_bound t ht
  have hv_range : u₀ ∈ Set.range ((ckQuatCouple n).toSum (1 / 2) ∞) :=
    ⟨TauCeti.CompatibleCouple.KMethodSpace.mk u₀ hu₀_mem,
      by rw [QuatCompatibleCouple.toSum_apply, TauCeti.CompatibleCouple.KMethodSpace.toSumₗ_mk]⟩
  rw [← hrange] at hv_range; obtain ⟨F, hF⟩ := hv_range
  have hF_fn : ⇑F = pullback1D hn tent1D := by
    simpa [u₀, sumSpaceEmbed_c1ToSumCLM, QuatCompatibleCouple.sumSpaceEmbed_fstToSum,
      ckQuatCouple_embed₀, f₀] using congrArg (ckQuatCouple n).sumSpaceEmbed hF
  have hdiff_F : DifferentiableAt ℝ (quatReCLM ∘ ⇑F ∘ embLine hn) 0 :=
    quatReCLM.differentiableAt.comp 0
      ((F.differentiable le_rfl (embLine hn 0)).comp 0 (embLine hn).differentiableAt)
  have hfun_eq : quatReCLM ∘ ⇑F ∘ embLine hn = tent1D := funext fun r ↦ by
    simp [Function.comp_apply, congrFun hF_fn (embLine hn r), pullback1D_apply]
  rw [hfun_eq] at hdiff_F; exact not_differentiableAt_tent1D_zero hdiff_F
end EndpointTop

/-! ### 4. Separation for Finite Exponents $1 \le p < \infty$ via Closed Graph and Smooth Chirp -/

section FiniteExponent
private theorem denseRange_c2ToC1CLM_of_range_eq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hrange : Set.range (c1ToSumCLM n) = Set.range ((ckQuatCouple n).toSum (1 / 2) p)) :
    DenseRange (c2ToC1CLM n) := by
  have hex (u : (ckQuatCouple n).InterpSpace (1 / 2) p) :
      ∃ f : BoundedContDiffQuat n 1, c1ToSumCLM n f = (ckQuatCouple n).toSum (1 / 2) p u := by
    change (ckQuatCouple n).toSum (1 / 2) p u ∈ Set.range (c1ToSumCLM n)
    rw [hrange]; exact ⟨u, rfl⟩
  let LFun (u : (ckQuatCouple n).InterpSpace (1 / 2) p) := Classical.choose (hex u)
  have hLFun (u : (ckQuatCouple n).InterpSpace (1 / 2) p) :
      c1ToSumCLM n (LFun u) = (ckQuatCouple n).toSum (1 / 2) p u := Classical.choose_spec (hex u)
  let L : (ckQuatCouple n).InterpSpace (1 / 2) p →ₗ[ℝ] BoundedContDiffQuat n 1 :=
    { toFun := LFun
      map_add' := fun u v ↦ c1ToSumCLM_injective n <| by
        rw [map_add, hLFun (u + v), hLFun u, hLFun v, map_add]
      map_smul' := fun r u ↦ c1ToSumCLM_injective n <| by
        rw [RingHom.id_apply, hLFun (r • u), ← op_smul_coe_real u r, clm_map_op_smul,
          ← hLFun u, ← clm_map_op_smul, op_smul_coe_real] }
  have hclosed : IsClosed
      (L.graph : Set ((ckQuatCouple n).InterpSpace (1 / 2) p × BoundedContDiffQuat n 1)) := by
    have hgraph_eq :
        (L.graph : Set ((ckQuatCouple n).InterpSpace (1 / 2) p × BoundedContDiffQuat n 1)) =
          {q | c1ToSumCLM n q.2 = (ckQuatCouple n).toSum (1 / 2) p q.1} := by
      ext ⟨u, f⟩; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h]; exact hLFun u,
        fun h ↦ c1ToSumCLM_injective n (h.trans (hLFun u).symm)⟩
    rw [hgraph_eq]; exact isClosed_eq ((c1ToSumCLM n).continuous.comp continuous_snd)
      (((ckQuatCouple n).toSum (1 / 2) p).continuous.comp continuous_fst)
  let Φ : (ckQuatCouple n).InterpSpace (1 / 2) p →L[ℝ] BoundedContDiffQuat n 1 :=
    ContinuousLinearMap.ofIsClosedGraph hclosed
  have hΦ_apply (u : (ckQuatCouple n).InterpSpace (1 / 2) p) :
      c1ToSumCLM n (Φ u) = (ckQuatCouple n).toSum (1 / 2) p u := by
    rw [ContinuousLinearMap.coeFn_ofIsClosedGraph]; exact hLFun u
  have hΦ_surj : Function.Surjective Φ := fun f ↦ by
    have hm : c1ToSumCLM n f ∈ Set.range ((ckQuatCouple n).toSum (1 / 2) p) := by
      rw [← hrange]; exact ⟨f, rfl⟩
    obtain ⟨u, hu⟩ := hm; exact ⟨u, c1ToSumCLM_injective n ((hΦ_apply u).trans hu)⟩
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcomp_eq : ⇑(c2ToC1CLM n) = Φ ∘ ⇑((ckQuatCouple n).ofInter (1 / 2) p hθ) := funext fun w ↦
    c1ToSumCLM_injective n <| by
      rw [Function.comp_apply, hΦ_apply, QuatCompatibleCouple.toSum_ofInter,
        (ckQuatCouple_isQuatIntermediate n).2 w]
  rw [show DenseRange (c2ToC1CLM n) ↔ DenseRange ⇑(c2ToC1CLM n) from Iff.rfl, hcomp_eq]
  exact hΦ_surj.denseRange.comp ((ckQuatCouple n).denseRange_ofInter hθ hp_top) Φ.continuous
private theorem uniformContinuous_fderiv_of_denseRange_c2ToC1CLM {n : ℕ}
    (hdense : DenseRange (c2ToC1CLM n)) (f : BoundedContDiffQuat n 1) :
    UniformContinuous (fderiv ℝ f) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hdense f (ε / 3) (by positivity)
  rw [dist_comm, dist_eq_norm] at hw
  set u : BoundedContDiffQuat n 2 := (ckQuatCouple n).interSnd w
  have hdiff_close (x : Euc n) : ‖fderiv ℝ u x - fderiv ℝ f x‖ < ε / 3 := by
    have hfn : ⇑(c2ToC1CLM n w - f) = ⇑u - ⇑f := by rw [BoundedContDiffQuat.coe_sub, coe_c2ToC1CLM]
    rw [← fderiv_sub (u.differentiable (by omega) x) (f.differentiable le_rfl x), ← hfn]
    exact ((c2ToC1CLM n w - f).norm_fderiv_le_norm le_rfl x).trans_lt hw
  obtain ⟨u', hu'cd, hu'has⟩ := contDiff_succ_iff_hasFDerivAt.mp u.contDiff
  have hdiff_u' : Differentiable ℝ (fderiv ℝ ⇑u) :=
    (funext fun z ↦ (hu'has z).fderiv : fderiv ℝ ⇑u = u') ▸ hu'cd.differentiable (by simp)
  have hlip_u (x y : Euc n) : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ (‖u‖ + 1) * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff_u' z)
      (fun z _ ↦ (u.norm_fderiv_fderiv_le_norm le_rfl z).trans (by linarith))
      (mem_univ y) (mem_univ x)
  have hM_pos : 0 < ‖u‖ + 1 := by positivity
  refine ⟨(ε / 3) / (‖u‖ + 1), div_pos (by positivity) hM_pos, fun x y hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hmid : ‖fderiv ℝ u x - fderiv ℝ u y‖ < ε / 3 :=
    (hlip_u x y).trans_lt ((lt_div_iff₀' hM_pos).mp hxy)
  have h1 := norm_add_le ((fderiv ℝ f x - fderiv ℝ u x) + (fderiv ℝ u x - fderiv ℝ u y))
    (fderiv ℝ u y - fderiv ℝ f y)
  have h2 := norm_add_le (fderiv ℝ f x - fderiv ℝ u x) (fderiv ℝ u x - fderiv ℝ u y)
  rw [norm_sub_rev (fderiv ℝ f x)] at h2
  rw [show ((fderiv ℝ f x - fderiv ℝ u x) + (fderiv ℝ u x - fderiv ℝ u y)) +
      (fderiv ℝ u y - fderiv ℝ f y) = fderiv ℝ f x - fderiv ℝ f y by abel] at h1
  linarith [hdiff_close x, hdiff_close y]
private def chirp1D (u : ℝ) : ℝ := Real.sin (u ^ 3) / (1 + u ^ 2)
private theorem contDiff_chirp1D : ContDiff ℝ 1 chirp1D :=
  (Real.contDiff_sin.comp (contDiff_id.pow 3)).div
    (contDiff_const.add (contDiff_id.pow 2)) (fun _ ↦ by positivity)
private theorem abs_chirp1D_le_one (u : ℝ) : |chirp1D u| ≤ 1 := by
  rw [chirp1D, abs_div, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
  exact (div_le_one (by positivity)).mpr ((Real.abs_sin_le_one _).trans (by nlinarith))
private theorem deriv_chirp1D (u : ℝ) :
    deriv chirp1D u = (Real.cos (u ^ 3) * (3 * u ^ 2) * (1 + u ^ 2) - Real.sin (u ^ 3) * (2 * u)) /
      (1 + u ^ 2) ^ 2 := by
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
  have hd_den : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u) using 1; ring
  exact (hpow.sin.div hd_den (by positivity)).deriv
private theorem abs_deriv_chirp1D_le_five (u : ℝ) : |deriv chirp1D u| ≤ 5 := by
  rw [deriv_chirp1D, abs_div, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2),
    div_le_iff₀ (by positivity)]
  have h1 : |Real.cos (u ^ 3) * (3 * u ^ 2) * (1 + u ^ 2)| ≤ 3 * (1 + u ^ 2) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * u ^ 2),
      abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
    have := mul_le_mul (Real.abs_cos_le_one (u ^ 3)) (show 3 * u ^ 2 ≤ 3 * (1 + u ^ 2) by nlinarith)
      (by positivity) zero_le_one
    nlinarith
  have h2 : |Real.sin (u ^ 3) * (2 * u)| ≤ 2 * (1 + u ^ 2) ^ 2 := by
    rw [abs_mul, abs_mul]; simp only [abs_two]
    have hu : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have := mul_le_mul (Real.abs_sin_le_one (u ^ 3)) hu (by positivity) zero_le_one
    nlinarith [sq_nonneg (u ^ 2)]
  linarith [abs_sub (Real.cos (u ^ 3) * (3 * u ^ 2) * (1 + u ^ 2)) (Real.sin (u ^ 3) * (2 * u))]
private theorem not_uniformContinuous_deriv_chirp1D : ¬ UniformContinuous (deriv chirp1D) := by
  intro huc; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  set K : ℝ := max 1 (Real.pi / δ + 1)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_gt : Real.pi / δ < K := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (K ^ 3 / (2 * Real.pi))
  have hm_pos : 0 < (m : ℝ) := (div_pos (by positivity) (mul_pos two_pos Real.pi_pos)).trans hm_gt
  have hK3_le : K ^ 3 ≤ 2 * Real.pi * m := by
    have h0 := ((div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp hm_gt).le; linarith
  set A : ℝ := 2 * Real.pi * m; set B : ℝ := 2 * Real.pi * m + Real.pi
  have hA_pos : 0 < A := mul_pos (mul_pos two_pos Real.pi_pos) hm_pos
  have hB_pos : 0 < B := add_pos hA_pos Real.pi_pos
  set t := A ^ (1 / 3 : ℝ); set s := B ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hA_pos _
  have ht_le_s : t ≤ s := Real.rpow_le_rpow hA_pos.le (by linarith [Real.pi_pos]) (by positivity)
  have ht3 : t ^ 3 = A := by rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hA_pos.le]; norm_num
  have hs3 : s ^ 3 = B := by rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hB_pos.le]; norm_num
  have hK_le_t : K ≤ t := by
    by_contra hlt; linarith [pow_lt_pow_left₀ (lt_of_not_ge hlt) ht_pos.le (by decide : 3 ≠ 0)]
  have ht_ge1 : 1 ≤ t := hK_ge1.trans hK_le_t
  have hs_ge1 : 1 ≤ s := ht_ge1.trans ht_le_s
  have hK_le_t2 : K ≤ t ^ 2 := by nlinarith
  have hdiff_lt : dist t s < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le_s)]
    have hcube : (s - t) * t ^ 2 ≤ Real.pi := by
      have hid : (s - t) * (s ^ 2 + s * t + t ^ 2) = Real.pi := by
        calc (s - t) * (s ^ 2 + s * t + t ^ 2) = s ^ 3 - t ^ 3 := by ring
          _ = Real.pi := by rw [hs3, ht3]; dsimp [A, B]; ring
      exact (mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr ht_le_s)).trans_eq hid
    rcases eq_or_lt_of_le ht_le_s with heq | hlt_ts
    · linarith
    · have hm1 := mul_lt_mul_of_pos_right
        ((mul_lt_mul_of_pos_left (hK_gt.trans_le hK_le_t2) (sub_pos.mpr hlt_ts)).trans_le hcube)
        hδ_pos
      rw [show (s - t) * (Real.pi / δ) * δ = (s - t) * Real.pi by
        have := hδ_pos.ne'; field_simp, mul_comm Real.pi δ] at hm1
      exact lt_of_mul_lt_mul_right hm1 Real.pi_pos.le
  have hsinA : Real.sin A = 0 := by
    rw [show A = ((2 * m : ℕ) : ℤ) * Real.pi by push_cast [A]; ring, Real.sin_int_mul_pi]
  have hcosA : Real.cos A = 1 := by
    rw [show A = ((m : ℕ) : ℤ) * (2 * Real.pi) by push_cast [A]; ring, Real.cos_int_mul_two_pi]
  have hdt : 3 / 2 ≤ deriv chirp1D t := by
    rw [deriv_chirp1D, ht3, hsinA, hcosA, le_div_iff₀ (by positivity)]; nlinarith
  have hds : deriv chirp1D s ≤ -(3 / 2) := by
    rw [deriv_chirp1D, hs3, show Real.sin B = 0 by dsimp [B]; rw [Real.sin_add_pi, hsinA, neg_zero],
      show Real.cos B = -1 by dsimp [B]; rw [Real.cos_add_pi, hcosA], div_le_iff₀ (by positivity)]
    nlinarith
  have hfar := hδ hdiff_lt; rw [Real.dist_eq] at hfar
  linarith [le_abs_self (deriv chirp1D t - deriv chirp1D s)]
private theorem range_c1ToSumCLM_ne_range_toSum_of_ne_top {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Set.range (c1ToSumCLM n) ≠ Set.range ((ckQuatCouple n).toSum (1 / 2) p) := by
  intro hrange
  set f : BoundedContDiffQuat n 1 :=
    pullback1D_c1 hn chirp1D contDiff_chirp1D 1 5 abs_chirp1D_le_one abs_deriv_chirp1D_le_five
  have huc_f := uniformContinuous_fderiv_of_denseRange_c2ToC1CLM
    (denseRange_c2ToC1CLM_of_range_eq hp_top hrange) f
  let e₀ : Euc n := EuclideanSpace.single ⟨0, hn⟩ 1
  let evalRe : (Euc n →L[ℝ] ℍ) →L[ℝ] ℝ := quatReCLM.comp (ContinuousLinearMap.apply ℝ ℍ e₀)
  have huc_comp : UniformContinuous (evalRe ∘ fderiv ℝ f ∘ embLine hn) :=
    evalRe.uniformContinuous.comp (huc_f.comp (embLine hn).uniformContinuous)
  have heq : evalRe ∘ fderiv ℝ f ∘ embLine hn = deriv chirp1D := funext fun u ↦ by
    have hd := ((contDiff_chirp1D.differentiable (by simp))
      (coord0CLM hn (embLine hn u))).hasDerivAt
    have hf_fd : fderiv ℝ f (embLine hn u) =
        (coord0CLM hn).smulRight (realToQuatCLM (deriv chirp1D (coord0CLM hn (embLine hn u)))) := by
      rw [show ⇑f = pullback1D hn chirp1D from coe_pullback1D_c1 _ _ _ _ _ _ _]
      exact (hasFDerivAt_pullback1D hn (embLine hn u) hd).fderiv
    have he₀ : coord0CLM hn e₀ = 1 := by simp [coord0CLM, e₀, EuclideanSpace.single]
    simp [Function.comp_apply, hf_fd, evalRe, realToQuatCLM, he₀]
  rw [heq] at huc_comp; exact not_uniformContinuous_deriv_chirp1D huc_comp
end FiniteExponent

/-! ### 5. Main Non-Representation Theorems for Example 2.10 -/

/-- **Non-representation in $C^0_b + C^2_b$**: for $n \ge 1$ and $p \in [1, \infty]$, the image of
$C^1_b(\mathbb{R}^n, \mathbb{H})$ inside $(C^0_b + C^2_b)(\mathbb{R}^n, \mathbb{H})$ is distinct
from that of $(C^0_b(\mathbb{R}^n, \mathbb{H}), C^2_b(\mathbb{R}^n, \mathbb{H}))_{1/2, p}$. -/
theorem range_c1ToSumCLM_ne_range_toSum {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set.range (c1ToSumCLM n) ≠ Set.range ((ckQuatCouple n).toSum (1 / 2) p) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact range_c1ToSumCLM_ne_range_toSum_top hn
  · exact range_c1ToSumCLM_ne_range_toSum_of_ne_top hn hp_top

/-- **Ambient function-space non-representation**: for $n \ge 1$ and $p \in [1, \infty]$, the
subspace $C^1_b(\mathbb{R}^n, \mathbb{H})$ inside $\mathbb{R}^n \to \mathbb{H}$ does not coincide
with the ambient realization of
$\big(C^0_b(\mathbb{R}^n, \mathbb{H}), C^2_b(\mathbb{R}^n, \mathbb{H})\big)_{1/2, p}$. -/
theorem ambientRange_boundedContDiffQuat_one_ne_interpSpace {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set.range (ckToAmbientCLM n 1) ≠
      Set.range ((ckQuatCouple n).sumSpaceEmbed ∘ (ckQuatCouple n).toSum (1 / 2) p) := by
  intro heq
  have h1 : Set.range (ckToAmbientCLM n 1) =
      (ckQuatCouple n).sumSpaceEmbed '' Set.range (c1ToSumCLM n) := by
    rw [← Set.range_comp]; congr 1; funext f
    rw [Function.comp_apply, sumSpaceEmbed_c1ToSumCLM, ckToAmbientCLM_apply]
  rw [h1, Set.range_comp, Set.image_eq_image (ckQuatCouple n).sumSpaceEmbed_injective] at heq
  exact range_c1ToSumCLM_ne_range_toSum hn p heq

/-- **No couple-compatible quaternionic Banach isomorphism**: for $n \ge 1$ and $p \in [1, \infty]$,
no continuous right $\mathbb{H}$-linear equivalence between $C^1_b(\mathbb{R}^n, \mathbb{H})$ and
$\big(C^0_b(\mathbb{R}^n, \mathbb{H}), C^2_b(\mathbb{R}^n, \mathbb{H})\big)_{1/2, p}$ commutes with
the canonical embeddings into $(C^0_b + C^2_b)(\mathbb{R}^n, \mathbb{H})$. -/
theorem not_exists_cle_boundedContDiffQuat_one_interpSpace {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ ∃ e : BoundedContDiffQuat n 1 ≃L[ℍᵐᵒᵖ] (ckQuatCouple n).InterpSpace (1 / 2) p,
      ∀ f : BoundedContDiffQuat n 1,
        (ckQuatCouple n).toSum (1 / 2) p (e f) = c1ToSumCLM n f := by
  rintro ⟨e, he⟩; refine range_c1ToSumCLM_ne_range_toSum hn p ?_
  ext y; simp only [Set.mem_range]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨e f, (he f).trans hf⟩, fun ⟨u, hu⟩ ↦ ⟨e.symm u, ?_⟩⟩
  rw [← he (e.symm u), e.apply_symm_apply, hu]

/-- **Example 2.10** (Colombo–Schlosser, following Lunardi, *Interpolation Theory*, Example 1.3.3):
for every $n \ge 1$, $C^1_b(\mathbb{R}^n, \mathbb{H}) \in J_{1/2}(C^0_b, C^2_b) \cap
K_{1/2}(C^0_b, C^2_b)$, yet for every $p \in [1, \infty]$ it is not equal to
$\big(C^0_b(\mathbb{R}^n, \mathbb{H}), C^2_b(\mathbb{R}^n, \mathbb{H})\big)_{1/2, p}$ (in
$C^0_b + C^2_b$, in $\mathbb{R}^n \to \mathbb{H}$, or via any couple-compatible continuous right
$\mathbb{H}$-linear isomorphism). -/
theorem boundedContDiffQuat_one_intermediate_not_interpSpace {n : ℕ} (hn : 1 ≤ n) :
    (ckQuatCouple n).InClassJ (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) ∧
      (ckQuatCouple n).InClassK (1 / 2) (c2ToC1CLM n) (c1ToSumCLM n) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        Set.range (c1ToSumCLM n) ≠ Set.range ((ckQuatCouple n).toSum (1 / 2) p) ∧
        Set.range (ckToAmbientCLM n 1) ≠
          Set.range ((ckQuatCouple n).sumSpaceEmbed ∘ (ckQuatCouple n).toSum (1 / 2) p) ∧
        ¬ ∃ e : BoundedContDiffQuat n 1 ≃L[ℍᵐᵒᵖ] (ckQuatCouple n).InterpSpace (1 / 2) p,
          ∀ f : BoundedContDiffQuat n 1,
            (ckQuatCouple n).toSum (1 / 2) p (e f) = c1ToSumCLM n f :=
  ⟨boundedContDiffQuat_one_inClassJ n, boundedContDiffQuat_one_inClassK n, fun p _ ↦
    ⟨range_c1ToSumCLM_ne_range_toSum hn p,
      ambientRange_boundedContDiffQuat_one_ne_interpSpace hn p,
      not_exists_cle_boundedContDiffQuat_one_interpSpace hn p⟩⟩

end Papers.arxiv_2402_10383
