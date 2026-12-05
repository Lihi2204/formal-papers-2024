module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661, https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2407_06661.StarSpectralPseudoEq
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Pseudo-Eigenfunction Evolution Semigroup and Group on Equilateral Star Networks

Formalization of Remarks `\label{evolsyst2}` (`L1185--1204`, `\eqref{system_sch}`) and
`\label{evolsyst2_bis}` (`L1207--1221`, `\eqref{system_heat}`) of Ammari--Bonnetier--Duca
(`arXiv:2407.06661v1`) under standard Lean axioms for the non-self-adjoint operator `Ã`
(`starAltOperator`) on equilateral star networks (`L j = 1`, `1 ≤ D < N`, `kMinus ≠ 0`,
`D + kMinus * (N - D) ≠ 0`). Includes the L1197--1198 orthogonal-projection dual formula and
the L1202 non-unitarity counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Topology

private abbrev starStdEq1 (N D : ℕ) : StarEqL2 N →ₗ.[ℝ] StarEqL2 N :=
  starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1

private abbrev starAltEqP (N D : ℕ) (kMinus : ℝ) : StarEqL2 N →ₗ.[ℝ] StarEqL2 N :=
  starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus

/-! ### 1. Diagonal basis calculus and `A₀` resolvent infrastructure -/

section Helpers

private lemma isResolventAt_complexifyL2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E →ₗ.[ℝ] E} {μ : ℝ} {R : E →L[ℝ] E} (hR : A.IsResolventAt μ R) :
    A.complexifyL2.IsResolventAt (μ : ℂ) R.complexifyL2 where
  mem_domain y := by rw [LinearPMap.mem_complexifyL2_domain]; simp [hR.mem_domain]
  smul_sub_apply y := WithLp.ofLp_injective 2 <| Complexification.ext
    (by simpa [Complexification.smul_re] using hR.smul_sub_apply y.ofLp.re)
    (by simpa [Complexification.smul_im] using hR.smul_sub_apply y.ofLp.im)
  apply_smul_sub x := by
    have hx := (A.mem_complexifyL2_domain x.1).1 x.2
    exact WithLp.ofLp_injective 2 <| Complexification.ext
      (by simpa [Complexification.smul_re] using hR.apply_smul_sub ⟨x.1.ofLp.re, hx.1⟩)
      (by simpa [Complexification.smul_im] using hR.apply_smul_sub ⟨x.1.ofLp.im, hx.2⟩)

private lemma is_const_of_hasDerivWithinAt_Ici_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), g t = g 0 := fun t ht ↦
  (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hg x hx).differentiableWithinAt) (fun x hx ↦ by
      rw [(hg x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)]; ext; simp)
    ht (mem_Ici.mpr le_rfl)

private lemma eq_cexp_mul_of_deriv {u : ℝ → ℂ} {c : ℂ}
    (hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (c * u s) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : u t = Complex.exp (c * t) * u 0 := by
  have hg : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ Complex.exp (-c * r) * u r) 0 (Ici 0) s := fun s hs ↦ by
    have he : HasDerivWithinAt (fun r : ℝ ↦ Complex.exp (-c * r)) (-c * Complex.exp (-c * s))
        (Ici 0) s := ((Complex.hasDerivAt_exp _).scomp s
      (Complex.ofRealCLM.hasDerivAt.const_mul (-c))).congr_deriv (by simp) |>.hasDerivWithinAt
    exact (he.mul (hu s hs)).congr_deriv (by ring)
  have h0 := is_const_of_hasDerivWithinAt_Ici_zero hg t ht
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
  rw [← h0, ← mul_assoc, ← Complex.exp_add]; simp

private lemma eq_rexp_mul_of_deriv {v : ℝ → ℝ} {c : ℝ}
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (c * v s) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : v t = Real.exp (c * t) * v 0 := by
  have hg : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-c * r) * v r) 0 (Ici 0) s := fun s hs ↦ by
    have he : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) (Ici 0)
        s := (((hasDerivAt_id' s).const_mul (-c)).exp.congr_deriv (by ring)).hasDerivWithinAt
    exact (he.mul (hv s hs)).congr_deriv (by ring)
  have h0 := is_const_of_hasDerivWithinAt_Ici_zero hg t ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h0
  rw [← h0, ← mul_assoc, ← Real.exp_add]; simp

section PolyDiag

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (b : HilbertBasis ℕ 𝕜 H)

private lemma tsum_diag_sq_le (d : ℕ → 𝕜) {M : ℝ} (hbd : ∀ n, ‖d n‖ ≤ M) (x : H) :
    Summable (fun n ↦ ‖d n * b.repr x n‖ ^ 2) ∧ ∑' n, ‖d n * b.repr x n‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
  have hle (n : ℕ) : ‖d n * b.repr x n‖ ^ 2 ≤ M ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2 := by
    rw [← b.repr_apply_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd n) 2) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
    ((b.summable_norm_sq_inner x).mul_left _)
  refine ⟨hs, ?_⟩; rw [mul_pow, ← b.tsum_norm_sq_inner x, ← tsum_mul_left]
  exact hs.tsum_le_tsum hle ((b.summable_norm_sq_inner x).mul_left _)

private def diagHilbertMap (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) : H →L[𝕜] H :=
  have hmem (x : H) : Memℓp (fun n ↦ d n * b.repr x n) 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (tsum_diag_sq_le b d hd.choose_spec x).1)
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ b.repr.symm (⟨fun n ↦ d n * b.repr x n, hmem x⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)
       map_add' := fun x y ↦ by rw [← map_add]; congr 1; exact Subtype.ext (funext fun n ↦ by
         simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add])
       map_smul' := fun c x ↦ by
         rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (funext fun n ↦ by
           simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_smul]; ring) } : H →ₗ[𝕜] H)
    (max 0 hd.choose) fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hts := b.tsum_norm_sq_inner (b.repr.symm ⟨fun n ↦ d n * b.repr x n, hmem x⟩)
      simp_rw [← b.repr_apply_apply, b.repr.apply_symm_apply] at hts
      exact hts.symm ▸ (tsum_diag_sq_le b d
        (fun n ↦ (hd.choose_spec n).trans (le_max_right 0 hd.choose)) x).2

private lemma diagHilbertMap_repr (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    b.repr (diagHilbertMap b d hd x) n = d n * b.repr x n := by
  change b.repr (b.repr.symm (⟨fun k ↦ d k * b.repr x k, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)) n = _
  rw [b.repr.apply_symm_apply]

private lemma diagHilbertMap_inner (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    ⟪b n, diagHilbertMap b d hd x⟫_𝕜 = d n * ⟪b n, x⟫_𝕜 := by
  rw [← b.repr_apply_apply, diagHilbertMap_repr, b.repr_apply_apply]

private lemma norm_diagHilbertMap_le (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ n, ‖d n‖ ≤ M) (x : H) : ‖diagHilbertMap b d hd x‖ ≤ M * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hM (norm_nonneg x)) ?_
  have hts := b.tsum_norm_sq_inner (diagHilbertMap b d hd x)
  simp_rw [diagHilbertMap_inner, ← b.repr_apply_apply] at hts
  exact hts.symm ▸ (tsum_diag_sq_le b d hbd x).2

private lemma continuousOn_diagHilbertMap (c : ℝ → ℕ → 𝕜) (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C)
    {D : Set ℝ} (hcont : ∀ n, ContinuousOn (fun r ↦ c r n) D) {M : ℝ}
    (hbd : ∀ r ∈ D, ∀ n, ‖c r n‖ ≤ M) (x : H) :
    ContinuousOn (fun r ↦ diagHilbertMap b (c r) (hc r) x) D := by
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hts (r : ℝ) : ‖diagHilbertMap b (c r) (hc r) x - diagHilbertMap b (c t₀) (hc t₀) x‖ ^ 2 =
      ∑' n, ‖(c r n - c t₀ n) * ⟪b n, x⟫_𝕜‖ ^ 2 := by
    have hd : diagHilbertMap b (c r) (hc r) x - diagHilbertMap b (c t₀) (hc t₀) x =
        diagHilbertMap b (fun n ↦ c r n - c t₀ n) ⟨(hc r).choose + (hc t₀).choose, fun n ↦
          (norm_sub_le _ _).trans (add_le_add ((hc r).choose_spec n) ((hc t₀).choose_spec n))⟩
          x := by apply b.repr.injective; ext n; simp [map_sub, diagHilbertMap_repr, sub_mul]
    rw [hd, ← b.tsum_norm_sq_inner]; simp_rw [diagHilbertMap_inner]
  have hsq0 : Tendsto (fun r ↦ ‖diagHilbertMap b (c r) (hc r) x -
      diagHilbertMap b (c t₀) (hc t₀) x‖ ^ 2) (nhdsWithin t₀ D) (nhds 0) := by
    simp_rw [hts]; rw [show (0 : ℝ) = ∑' _ : ℕ, 0 from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence
      ((b.summable_norm_sq_inner x).mul_left ((2 * M) ^ 2)) (fun n ↦ by
        simpa using ((((hcont n t₀ ht₀).tendsto.sub
          (tendsto_const_nhds (x := c t₀ n))).mul_const ⟪b n, x⟫_𝕜).norm.pow 2)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr n
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [hbd r hr n, hbd t₀ ht₀ n])) 2) (sq_nonneg _)
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

private lemma hasDerivWithinAt_diagHilbertMap [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    (c : ℝ → ℕ → 𝕜) (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C) (c' : ℕ → 𝕜) {D : Set ℝ} {t₀ : ℝ}
    (w : ℕ → ℝ) (x y y' : H) (hy : ∀ n, ⟪b n, y⟫_𝕜 = ((w n : ℝ) : 𝕜) * ⟪b n, x⟫_𝕜)
    (hy' : ∀ n, ⟪b n, y'⟫_𝕜 = c' n * ⟪b n, x⟫_𝕜)
    (hderiv : ∀ n, HasDerivWithinAt (fun r ↦ c r n) (c' n) D t₀) {K : ℝ}
    (hslope : ∀ᶠ r in nhdsWithin t₀ (D \ {t₀}), ∀ n,
      ‖slope (fun s ↦ c s n) t₀ r - c' n‖ ≤ K * |w n|) :
    HasDerivWithinAt (fun r ↦ diagHilbertMap b (c r) (hc r) x) y' D t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hts (r : ℝ) : ‖slope (fun s ↦ diagHilbertMap b (c s) (hc s) x) t₀ r - y'‖ ^ 2 =
      ∑' n, ‖(slope (fun s ↦ c s n) t₀ r - c' n) * ⟪b n, x⟫_𝕜‖ ^ 2 := by
    rw [← b.tsum_norm_sq_inner]; refine tsum_congr fun n ↦ ?_
    rw [inner_sub_right, hy' n, slope_def_module, ← algebraMap_smul 𝕜 (r - t₀)⁻¹,
      inner_smul_right, inner_sub_right, diagHilbertMap_inner, diagHilbertMap_inner,
      RCLike.algebraMap_eq_ofReal, slope_def_module]; congr 1; apply congrArg (‖·‖)
    rw [← algebraMap_smul 𝕜 (r - t₀)⁻¹ (c r n - c t₀ n), RCLike.algebraMap_eq_ofReal, smul_eq_mul]
    ring
  have hsq0 : Tendsto (fun r ↦ ‖slope (fun s ↦ diagHilbertMap b (c s) (hc s) x) t₀ r - y'‖ ^ 2)
      (nhdsWithin t₀ (D \ {t₀})) (nhds 0) := by
    simp_rw [hts]; rw [show (0 : ℝ) = ∑' _ : ℕ, 0 from tsum_zero.symm]
    refine tendsto_tsum_of_dominated_convergence ((b.summable_norm_sq_inner y).mul_left (K ^ 2))
      (fun n ↦ by simpa using (((hasDerivWithinAt_iff_tendsto_slope.mp (hderiv n)).sub_const
        (c' n)).mul_const ⟪b n, x⟫_𝕜).norm.pow 2) (hslope.mono fun r hr n ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hw : |w n| * ‖⟪b n, x⟫_𝕜‖ = ‖⟪b n, y⟫_𝕜‖ := by rw [hy n, norm_mul, RCLike.norm_ofReal]
    calc ‖slope (fun s ↦ c s n) t₀ r - c' n‖ ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2
        ≤ (K * |w n|) ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr n) 2) (sq_nonneg _)
      _ = K ^ 2 * ‖⟪b n, y⟫_𝕜‖ ^ 2 := by rw [mul_pow, mul_assoc, ← mul_pow, hw]
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

private lemma inner_resolvent_eigenbasis {A : H →ₗ.[𝕜] H}
    (hsym : A.IsFormalAdjoint A) {μ : 𝕜} {R : H →L[𝕜] H} (hR : A.IsResolventAt μ R) (eig : ℕ → 𝕜)
    (heig : ∀ n : ℕ, ∃ h : b n ∈ A.domain, A ⟨b n, h⟩ = eig n • b n) (y : H) (n : ℕ) :
    μ - eig n ≠ 0 ∧ ⟪b n, R y⟫_𝕜 = (μ - eig n)⁻¹ * ⟪b n, y⟫_𝕜 := by
  obtain ⟨hbn, hAb⟩ := heig n
  have hreal : starRingEnd 𝕜 (eig n) = eig n := by
    have h1 := hsym ⟨b n, hbn⟩ ⟨b n, hbn⟩
    rw [hAb, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n] at h1
    simpa using h1
  have hne : μ - eig n ≠ 0 := fun h0 ↦ by
    have hsub := hR.apply_smul_sub ⟨b n, hbn⟩
    rw [show μ • b n - A ⟨b n, hbn⟩ = 0 by rw [hAb, ← sub_smul, h0, zero_smul], map_zero] at hsub
    exact b.orthonormal.ne_zero n hsub.symm
  refine ⟨hne, eq_inv_mul_iff_mul_eq₀ hne |>.mpr ?_⟩
  calc (μ - eig n) * ⟪b n, R y⟫_𝕜 = ⟪b n, μ • R y - A ⟨R y, hR.mem_domain y⟩⟫_𝕜 := by
        rw [inner_sub_right, inner_smul_right, ← hsym ⟨b n, hbn⟩ ⟨R y, hR.mem_domain y⟩, hAb,
          inner_smul_left, hreal]; ring
    _ = ⟪b n, y⟫_𝕜 := by rw [hR.smul_sub_apply]

private lemma diagHilbertMap_mem_domain_and_comm_of_isResolventAt {A : H →ₗ.[𝕜] H}
    (hsym : A.IsFormalAdjoint A) {μ : 𝕜} {R : H →L[𝕜] H} (hR : A.IsResolventAt μ R) (eig : ℕ → 𝕜)
    (heig : ∀ n : ℕ, ∃ h : b n ∈ A.domain, A ⟨b n, h⟩ = eig n • b n)
    (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (w : A.domain) :
    ∃ hmem : diagHilbertMap b d hd w.1 ∈ A.domain,
      A ⟨diagHilbertMap b d hd w.1, hmem⟩ = diagHilbertMap b d hd (A w) := by
  let T := diagHilbertMap b d hd
  have hcomm (x : H) : T (R x) = R (T x) := by
    apply b.repr.injective; ext n
    simp only [HilbertBasis.repr_apply_apply, T, diagHilbertMap_inner]
    rw [(inner_resolvent_eigenbasis b hsym hR eig heig x n).2,
      (inner_resolvent_eigenbasis b hsym hR eig heig (T x) n).2, diagHilbertMap_inner]; ring
  let y := μ • w.1 - A w
  have hTw : T w.1 = R (T y) := (congrArg T (hR.apply_smul_sub w)).symm.trans (hcomm y)
  have hmem : T w.1 ∈ A.domain := hTw ▸ hR.mem_domain (T y)
  refine ⟨hmem, ?_⟩; have hsmul := hR.smul_sub_apply (T y)
  rw [← show (⟨T w.1, hmem⟩ : A.domain) = ⟨R (T y), hR.mem_domain (T y)⟩ from Subtype.ext hTw,
    ← hTw, show T y = μ • T w.1 - T (A w) by simp [y, map_sub, map_smul]] at hsmul
  calc A ⟨T w.1, hmem⟩ = μ • T w.1 - (μ • T w.1 - A ⟨T w.1, hmem⟩) := by abel
    _ = μ • T w.1 - (μ • T w.1 - T (A w)) := by rw [hsmul]
    _ = T (A w) := by abel

end PolyDiag

end Helpers

private lemma exists_isResolventAt_zero_starStdEq_one (N D : ℕ) :
    ∃ R₀ : StarEqL2 N →L[ℝ] StarEqL2 N, (starStdEq1 N D).IsResolventAt 0 R₀ := by
  let a₀ := starDirichletFormConst (equilateralLen N) (equilateralLen_pos N)
    (twoPhaseConductivity D 1)
  have ha₀ : IsCoercive a₀ := ⟨1 / 2, by norm_num, fun u ↦ by
    have hp := norm_starH10_sq_le_sum_edgeDerivL2_sq (L := equilateralLen N)
      (hL := equilateralLen_pos N) (M := 1) (fun _ ↦ le_rfl) u
    have ha : a₀ u u = ∑ j : Fin N, ‖edgeDerivL2 1 (u.1 j)‖ ^ 2 := by
      simp only [a₀, starDirichletFormConst_apply, twoPhaseConductivity_apply, ite_self,
        one_mul, real_inner_self_eq_norm_sq]
    rw [ha, mul_assoc, ← sq]; linarith⟩
  let H10 := starH10Submodule (equilateralLen N) (equilateralLen_pos N)
  let ι : H10 →L[ℝ] StarEqL2 N := (starH1HatToL2 (equilateralLen N)).comp
    (LinearMap.mkContinuous H10.subtype 1 fun u ↦ by simp)
  have hT : IsTCoercive (shiftedBilinearForm a₀ ι 0) := by
    rw [show shiftedBilinearForm a₀ ι 0 = a₀ by ext u φ; simp]; exact isTCoercive_of_isCoercive ha₀
  refine ⟨tCoerciveResolventCLM hT, isResolventAt_tCoerciveResolventCLM
    (isFormalAdjoint_starStdOperator _ _ D 1) (fun u g hsol ↦ ?_) hT⟩
  obtain ⟨hu, hAu⟩ := exists_mem_domain_starStdOperator_eq_of_variational
    (equilateralLen N) (equilateralLen_pos N) D 1 one_ne_zero u g fun φ ↦ by
      have h := hsol φ; rw [show ι φ = starH1HatToL2 _ φ.1 from rfl] at h; simpa [a₀] using h
  exact ⟨hu, by
    rw [show (⟨ι u, hu⟩ : (starStdEq1 N D).domain) = ⟨starH1HatToL2 _ u.1, hu⟩ from
      Subtype.ext rfl, hAu, zero_smul, sub_zero]⟩

private lemma starStdModeBasis_mem_domain_and_eig {N D : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∃ hmem : starStdModeBasis hN n ∈ (starStdEq1 N D).domain,
      starStdEq1 N D ⟨starStdModeBasis hN n, hmem⟩ =
        starPseudoEigval N n • starStdModeBasis hN n := by
  have hN0 : 0 < N := by omega
  have hstd (w : EuclideanSpace ℝ (Fin N)) (g : EdgeL2 1) (lam : ℝ)
      (h : ∃ hm : starTensor w g ∈ (starAltEqP N D 1).domain,
        starAltEqP N D 1 ⟨starTensor w g, hm⟩ = lam • starTensor w g) :
      ∃ hm : starTensor w g ∈ (starStdEq1 N D).domain,
        starStdEq1 N D ⟨starTensor w g, hm⟩ = lam • starTensor w g :=
    ⟨(starStdOperator_domain _ _ D 1).symm ▸ (starAltOperator_domain _ _ D 1 ▸ h.1),
      PiLp.ext fun j ↦ by
        rw [starStdOperator_apply_coe_eq, twoPhaseConductivity_apply, ite_self, one_smul]
        simpa [starAltOperator_apply_coe_eq] using congrArg (fun x : StarEqL2 N ↦ x j) h.2⟩
  let m := n / N; rcases Nat.eq_zero_or_pos (n % N) with h0 | hpos
  · rw [show starPseudoEigval N n = starPseudoHalfEigval m by simp [starPseudoEigval_def, h0, m],
      congrArg (starStdModeBasis hN) (by rw [mul_comm, ← Nat.div_add_mod n N, h0, add_zero] :
        m * N = n).symm, starStdModeBasis_inl]
    exact hstd _ _ _ (starUnitConstVec_def N ▸
      mem_domain_and_starAltOperator_const_halfSine (N := N) (D := D) 1 (1 / Real.sqrt N) m)
  · let k : Fin (N - 1) := ⟨n % N - 1, by have := Nat.mod_lt n hN0; omega⟩
    have hmn : m * N + (k.val + 1) = n := by
      have := Nat.div_add_mod n N; rw [mul_comm] at this; dsimp [m, k]; omega
    rw [show starPseudoEigval N n = starPseudoSineEigval m by
        simp [starPseudoEigval_def, hpos.ne', m], congrArg (starStdModeBasis hN) hmn.symm,
      starStdModeBasis_inr]
    exact hstd _ _ _ ((PiLp.ext fun j ↦ by simp [phaseScaleVec_apply] :
        phaseScaleVec D 1 (starZeroSumBasis N hN0 k) = starZeroSumBasis N hN0 k) ▸
      mem_domain_and_starAltOperator_phaseScale_sine (N := N) (D := D) 1
        (sum_starZeroSumBasis hN0 k) m)

/-! ### 2. Complexification of `Q_star`, `(ψ_ℂ^n)`, `(σ_ℂ^n)`, L1197 projection, and intertwining -/

section ComplexRiesz

private def complexifyHilbertBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) :
    HilbertBasis ℕ ℂ (WithLp 2 (Complexification H)) :=
  let v : ℕ → WithLp 2 (Complexification H) := fun j ↦ WithLp.toLp 2 (.ofReal (b j))
  have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [v, b.orthonormal.1 i]
    · have h0 : ⟪b i, b j⟫_ℝ = 0 := by simpa [hij] using orthonormal_iff_ite.mp b.orthonormal i j
      simp only [hij, ↓reduceIte]; exact Complex.ext (by simp [v, h0]) (by simp [v])
  HilbertBasis.mkOfOrthogonalEqBot hv (by
    rw [Submodule.eq_bot_iff]; intro z hz
    have hc (p : H) (hp : ∀ i, ⟪b i, p⟫_ℝ = 0) : p = 0 :=
      b.repr.injective (by ext i; simpa [b.repr_apply_apply] using hp i)
    have hi (i : ℕ) : ⟪v i, z⟫_ℂ = 0 := hz _ (Submodule.subset_span ⟨i, rfl⟩)
    exact WithLp.ofLp_injective 2 (Complexification.ext
      (hc _ fun i ↦ by simpa [v] using congrArg Complex.re (hi i))
      (hc _ fun i ↦ by simpa [v] using congrArg Complex.im (hi i))))

/-- Complexified reference orthonormal basis `(b₀_ℂ n)` of `StarEqComplexL2 N` (`2 ≤ N`). -/
def starStdModeBasisℂ {N : ℕ} (hN : 2 ≤ N) : HilbertBasis ℕ ℂ (StarEqComplexL2 N) :=
  complexifyHilbertBasis (starStdModeBasis hN)

@[simp] theorem starStdModeBasisℂ_apply {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    starStdModeBasisℂ hN n =
      WithLp.toLp 2 (Complexification.ofReal (starStdModeBasis hN n)) := by
  dsimp [starStdModeBasisℂ, complexifyHilbertBasis]; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem starStdModeBasisℂ_mem_domain_and_eig {N D : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    ∃ hm : starStdModeBasisℂ hN n ∈
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).complexifyL2.domain,
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).complexifyL2
          ⟨starStdModeBasisℂ hN n, hm⟩ =
        (starPseudoEigval N n : ℂ) • starStdModeBasisℂ hN n := by
  obtain ⟨hm₀, hA₀⟩ := starStdModeBasis_mem_domain_and_eig hN (D := D) n
  have hmem0 : WithLp.toLp 2 (.ofReal (starStdModeBasis hN n)) ∈
      (starStdEq1 N D).complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, WithLp.ofLp_toLp, Complexification.ofReal_re,
      Complexification.ofReal_im]; exact ⟨hm₀, (starStdEq1 N D).domain.zero_mem⟩
  refine ⟨(starStdModeBasisℂ_apply hN n).symm ▸ hmem0, ?_⟩
  rw [show (⟨starStdModeBasisℂ hN n, _⟩ : (starStdEq1 N D).complexifyL2.domain) = ⟨_, hmem0⟩ from
      Subtype.ext (starStdModeBasisℂ_apply hN n),
    LinearPMap.complexifyL2_ofReal (starStdEq1 N D) ⟨_, hm₀⟩, hA₀, starStdModeBasisℂ_apply]
  exact WithLp.ofLp_injective 2 (Complexification.ext (by simp) (by simp))

private lemma cle_opNorm_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (e : H ≃L[ℂ] H) : 0 < ‖(e : H →L[ℂ] H)‖ := by
  by_contra hle; have h0 : (e : H →L[ℂ] H) = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
  exact b.orthonormal.ne_zero 0 (by
    have h1 : (e : H →L[ℂ] H) (e.symm (b 0)) = 0 := by rw [h0, zero_apply]
    simpa using h1)

private lemma dense_span_range_comp_cle_complex {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (e : H ≃L[ℂ] H) :
    Dense (Submodule.span ℂ (Set.range fun i ↦ e (b i)) : Set H) := by
  rw [show Set.range (fun i ↦ e (b i)) = (e : H →ₗ[ℂ] H) '' Set.range b by ext x; simp,
    ← LinearMap.map_span]
  exact e.surjective.denseRange.dense_image e.continuous
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)

section ParamRiesz

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
  (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)

/-- Complexified Riesz isomorphism `Q_ℂ : StarEqComplexL2 N ≃L[ℂ] StarEqComplexL2 N` lifting
`starPseudoBasisEquiv`. -/
def starPseudoBasisEquivComplex : StarEqComplexL2 N ≃L[ℂ] StarEqComplexL2 N :=
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  let QL : StarEqL2 N →L[ℝ] StarEqL2 N := Q; let QsL : StarEqL2 N →L[ℝ] StarEqL2 N := Q.symm
  ContinuousLinearEquiv.equivOfInverse QL.complexifyL2 QsL.complexifyL2
    (fun z ↦ by change (QsL.complexifyL2.comp QL.complexifyL2) z = z
                rw [← ContinuousLinearMap.complexifyL2_comp, show QsL.comp QL =
                  ContinuousLinearMap.id ℝ _ from by ext1 x; simp [QL, QsL],
                  ContinuousLinearMap.complexifyL2_id]; rfl)
    (fun z ↦ by change (QL.complexifyL2.comp QsL.complexifyL2) z = z
                rw [← ContinuousLinearMap.complexifyL2_comp, show QL.comp QsL =
                  ContinuousLinearMap.id ℝ _ from by ext1 x; simp [QL, QsL],
                  ContinuousLinearMap.complexifyL2_id]; rfl)

@[simp] theorem starPseudoBasisEquivComplex_coe :
    (starPseudoBasisEquivComplex hD hDN hkM hΔ : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) =
      (starPseudoBasisEquiv hD hDN hkM hΔ : StarEqL2 N →L[ℝ] StarEqL2 N).complexifyL2 := by
  ext1 z; rfl

@[simp] theorem starPseudoBasisEquivComplex_symm_coe :
    ((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm :
        StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) =
      ((starPseudoBasisEquiv hD hDN hkM hΔ).symm : StarEqL2 N →L[ℝ] StarEqL2 N).complexifyL2 := by
  ext1 z; rfl

private lemma starPseudoBasisEquivComplex_ofLp_re (z : StarEqComplexL2 N) :
    (starPseudoBasisEquivComplex hD hDN hkM hΔ z).ofLp.re =
      starPseudoBasisEquiv hD hDN hkM hΔ z.ofLp.re := by
  rw [← ContinuousLinearEquiv.coe_coe, starPseudoBasisEquivComplex_coe,
    ContinuousLinearMap.ofLp_complexifyL2_apply]; simp

private lemma starPseudoBasisEquivComplex_ofLp_im (z : StarEqComplexL2 N) :
    (starPseudoBasisEquivComplex hD hDN hkM hΔ z).ofLp.im =
      starPseudoBasisEquiv hD hDN hkM hΔ z.ofLp.im := by
  rw [← ContinuousLinearEquiv.coe_coe, starPseudoBasisEquivComplex_coe,
    ContinuousLinearMap.ofLp_complexifyL2_apply]; simp

@[simp] theorem starPseudoBasisEquivComplex_toLp_ofReal (x : StarEqL2 N) :
    starPseudoBasisEquivComplex hD hDN hkM hΔ (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal (starPseudoBasisEquiv hD hDN hkM hΔ x)) := by
  rw [← ContinuousLinearEquiv.coe_coe, starPseudoBasisEquivComplex_coe,
    ContinuousLinearMap.complexifyL2_toLp_ofReal]; rfl

@[simp] theorem starPseudoBasisEquivComplex_symm_toLp_ofReal (x : StarEqL2 N) :
    (starPseudoBasisEquivComplex hD hDN hkM hΔ).symm
        (WithLp.toLp 2 (Complexification.ofReal x)) =
      WithLp.toLp 2 (Complexification.ofReal ((starPseudoBasisEquiv hD hDN hkM hΔ).symm x)) := by
  rw [← ContinuousLinearEquiv.coe_coe, starPseudoBasisEquivComplex_symm_coe,
    ContinuousLinearMap.complexifyL2_toLp_ofReal]; rfl

/-- Complexified pseudo-eigenbasis `(ψ_ℂ^n)_{n : ℕ}` in `StarEqComplexL2 N`. -/
def starPseudoEigenbasisℂ (n : ℕ) : StarEqComplexL2 N :=
  starPseudoBasisEquivComplex hD hDN hkM hΔ (starStdModeBasisℂ (by omega : 2 ≤ N) n)

theorem starPseudoEigenbasisℂ_eq_ofReal (n : ℕ) :
    starPseudoEigenbasisℂ hD hDN hkM hΔ n =
      WithLp.toLp 2 (Complexification.ofReal (starPseudoEigenbasis hD hDN hkM hΔ n)) := by
  rw [starPseudoEigenbasisℂ, starStdModeBasisℂ_apply, starPseudoBasisEquivComplex_toLp_ofReal,
    ← starPseudoEigenbasis_def]

/-- Biorthogonal dual family `(σ_ℂ^n)_{n : ℕ}` of `starPseudoEigenbasisℂ` in `StarEqComplexL2 N`.
-/
def starPseudoDualFamilyℂ (n : ℕ) : StarEqComplexL2 N :=
  ((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm :
    StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).adjoint (starStdModeBasisℂ (by omega : 2 ≤ N) n)

private lemma starPseudoDualFamily_eq_adjoint :
    (fun j ↦ ((starPseudoBasisEquiv hD hDN hkM hΔ).symm :
        StarEqL2 N →L[ℝ] StarEqL2 N).adjoint (starStdModeBasis (by omega : 2 ≤ N) j)) =
      starPseudoDualFamily hD hDN hkM hΔ :=
  starPseudoDualFamily_unique hD hDN hkM hΔ fun i j ↦ by
    rw [starPseudoEigenbasis_def, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    exact orthonormal_iff_ite.mp (starStdModeBasis (by omega : 2 ≤ N)).orthonormal i j

theorem starPseudoDualFamilyℂ_eq_ofReal (n : ℕ) :
    starPseudoDualFamilyℂ hD hDN hkM hΔ n =
      WithLp.toLp 2 (Complexification.ofReal (starPseudoDualFamily hD hDN hkM hΔ n)) := by
  rw [← starPseudoDualFamily_eq_adjoint hD hDN hkM hΔ]
  simp only [starPseudoDualFamilyℂ, starPseudoBasisEquivComplex_symm_coe,
    ContinuousLinearMap.adjoint_complexifyL2, starStdModeBasisℂ_apply,
    ContinuousLinearMap.complexifyL2_toLp_ofReal]

theorem isRieszBasis_starPseudoEigenbasisℂ :
    InnerProductSpace.IsRieszBasis ℂ (starPseudoEigenbasisℂ hD hDN hkM hΔ)
      (‖((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm :
        StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖⁻¹ ^ 2)
      (‖(starPseudoBasisEquivComplex hD hDN hkM hΔ :
        StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ ^ 2) := by
  let e := starPseudoBasisEquivComplex hD hDN hkM hΔ; let b := starStdModeBasisℂ (by omega : 2 ≤ N)
  have he_pos := cle_opNorm_pos b e.symm
  have hinv_le : ‖(e.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖⁻¹ ≤
      ‖(e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ := by
    rw [inv_le_iff_one_le_mul₀' he_pos, mul_comm]
    refine (le_mul_iff_one_le_left (norm_pos_iff.mpr (b.orthonormal.ne_zero 0))).mp ?_
    calc ‖b 0‖ = ‖(e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)
          ((e.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) (b 0))‖ := by simp
      _ ≤ _ := ((e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((e.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm
            _) (norm_nonneg _))
      _ = _ := by ring
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨InnerProductSpace.isRieszSequence_iff_finset.mpr
    ⟨pow_pos (inv_pos.mpr he_pos) 2, pow_le_pow_left₀ (by positivity) hinv_le 2,
      fun s c ↦ ?_⟩, dense_span_range_comp_cle_complex b e⟩
  set w : StarEqComplexL2 N := ∑ i ∈ s, c i • b i
  have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    simpa [w, LinearIsometry.toSpanSingleton_apply] using
      b.orthonormal.orthogonalFamily.norm_sum c s
  have hew : ∑ i ∈ s, c i • starPseudoEigenbasisℂ hD hDN hkM hΔ i =
      (e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) w := by
    simp [w, starPseudoEigenbasisℂ, e, b, map_sum, map_smul]
  rw [hew, ← hw_sq]; refine ⟨?_, (pow_le_pow_left₀ (norm_nonneg _)
    ((e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm w) 2).trans_eq (by ring)⟩
  have hlow : ‖(e.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖⁻¹ * ‖w‖ ≤
      ‖(e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) w‖ := by
    rw [inv_mul_le_iff₀ he_pos]
    simpa using (e.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm
      ((e : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N) w)
  exact (pow_le_pow_left₀ (by positivity) hlow 2).trans_eq' (by ring)

theorem inner_starPseudoEigenbasisℂ_dualFamilyℂ (i j : ℕ) :
    ⟪starPseudoEigenbasisℂ hD hDN hkM hΔ i, starPseudoDualFamilyℂ hD hDN hkM hΔ j⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [starPseudoEigenbasisℂ, starPseudoDualFamilyℂ, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  exact orthonormal_iff_ite.mp (starStdModeBasisℂ (by omega : 2 ≤ N)).orthonormal i j

theorem starPseudoDualFamilyℂ_unique {σ : ℕ → StarEqComplexL2 N}
    (hσ : ∀ i j : ℕ, ⟪starPseudoEigenbasisℂ hD hDN hkM hΔ i, σ j⟫_ℂ = if i = j then 1 else 0) :
    σ = starPseudoDualFamilyℂ hD hDN hkM hΔ := by
  funext j; apply sub_eq_zero.mp
  have hbot : (Submodule.span ℂ (Set.range (starPseudoEigenbasisℂ hD hDN hkM hΔ)))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_range_comp_cle_complex (starStdModeBasisℂ (by omega : 2 ≤ N))
        (starPseudoBasisEquivComplex hD hDN hkM hΔ)))
  have hmem : σ j - starPseudoDualFamilyℂ hD hDN hkM hΔ j ∈
      (Submodule.span ℂ (Set.range (starPseudoEigenbasisℂ hD hDN hkM hΔ)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : Submodule.span ℂ (Set.range (starPseudoEigenbasisℂ hD hDN hkM hΔ)) ≤
        LinearMap.ker (innerSL ℂ (σ j - starPseudoDualFamilyℂ hD hDN hkM hΔ j)).toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      change ⟪σ j - starPseudoDualFamilyℂ hD hDN hkM hΔ j,
        starPseudoEigenbasisℂ hD hDN hkM hΔ i⟫_ℂ = 0
      rw [← inner_conj_symm, inner_sub_right, hσ i j,
        inner_starPseudoEigenbasisℂ_dualFamilyℂ hD hDN hkM hΔ i j, sub_self, map_zero]
    have h0 : ⟪σ j - starPseudoDualFamilyℂ hD hDN hkM hΔ j, u⟫_ℂ = 0 := hle hu
    rw [← inner_conj_symm, h0, map_zero]
  rwa [hbot, Submodule.mem_bot] at hmem

theorem hasSum_starPseudoEigenbasisℂ_expansion (f : StarEqComplexL2 N) :
    HasSum (fun n : ℕ ↦ ⟪starPseudoDualFamilyℂ hD hDN hkM hΔ n, f⟫_ℂ •
      starPseudoEigenbasisℂ hD hDN hkM hΔ n) f := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ; let b := starStdModeBasisℂ (by omega : 2 ≤ N)
  have hrepr (n : ℕ) : ⟪starPseudoDualFamilyℂ hD hDN hkM hΔ n, f⟫_ℂ = b.repr (Q.symm f) n := by
    rw [starPseudoDualFamilyℂ, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearEquiv.coe_coe, b.repr_apply_apply]
  have hmap := (Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).hasSum (b.hasSum_repr (Q.symm f))
  rw [ContinuousLinearEquiv.coe_coe, Q.apply_symm_apply] at hmap
  refine hmap.congr_fun fun n ↦ ?_
  have hq : Q (b.repr (Q.symm f) n • b n) = b.repr (Q.symm f) n • Q (b n) := map_smul Q _ _
  rw [hrepr, hq]; rfl

/-- Orthogonal-projection formula for the biorthogonal dual family (L1197--1198):
with `π_k` the orthogonal projection onto `K_k := closure (span {ψ^j | j ≠ k})`,
`v_k := ψ^k - π_k ψ^k` is nonzero and `σ^k = (‖v_k‖ ^ 2)⁻¹ • v_k`. -/
theorem starPseudoDualFamily_eq_orthogonalProjection (k : ℕ) :
    let K : Submodule ℝ (StarEqL2 N) := (Submodule.span ℝ
      {starPseudoEigenbasis hD hDN hkM hΔ j | j ≠ k}).topologicalClosure
    let v : StarEqL2 N :=
      starPseudoEigenbasis hD hDN hkM hΔ k - K.starProjection (starPseudoEigenbasis hD hDN hkM hΔ k)
    v ≠ 0 ∧ starPseudoDualFamily hD hDN hkM hΔ k = (‖v‖ ^ 2)⁻¹ • v := by
  intro K v; let ψ := starPseudoEigenbasis hD hDN hkM hΔ
  let σ := starPseudoDualFamily hD hDN hkM hΔ
  have hσ_orth : σ k ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : K ≤ LinearMap.ker (innerSL ℝ (σ k)).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (isClosed_singleton.preimage (innerSL ℝ (σ k)).continuous)
      rintro _ ⟨j, hj, rfl⟩; change ⟪σ k, ψ j⟫_ℝ = 0
      rw [real_inner_comm, inner_starPseudoEigenbasis_dualFamily hD hDN hkM hΔ j k]; simp [hj]
    rw [real_inner_comm]; exact hle hu
  have hproj_mem : K.starProjection (ψ k) ∈ K := Submodule.starProjection_apply_mem K (ψ k)
  have hv_inner : ⟪v, σ k⟫_ℝ = 1 := by
    dsimp [v]; rw [inner_sub_left, hσ_orth _ hproj_mem, sub_zero]
    simpa [ψ, σ] using inner_starPseudoEigenbasis_dualFamily hD hDN hkM hΔ k k
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at hv_inner; norm_num at hv_inner
  refine ⟨hv_ne, ?_⟩; have hv_orth : v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (ψ k)
  have hmatch (i : ℕ) : ⟪ψ i, (‖v‖ ^ 2)⁻¹ • v⟫_ℝ = ⟪ψ i, σ k⟫_ℝ := by
    rw [inner_smul_right, inner_starPseudoEigenbasis_dualFamily hD hDN hkM hΔ i k]
    by_cases hik : i = k
    · subst hik; have hψv : ⟪ψ i, v⟫_ℝ = ‖v‖ ^ 2 := by
        rw [show ψ i = v + K.starProjection (ψ i) by dsimp [v]; abel, inner_add_left,
          hv_orth _ hproj_mem, add_zero, real_inner_self_eq_norm_sq]
      simp only [↓reduceIte, hψv]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne))
    · have h0 : ⟪ψ i, v⟫_ℝ = 0 :=
        hv_orth _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, hik, rfl⟩))
      simp [h0, hik]
  have hbot : (Submodule.span ℝ (Set.range ψ))ᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (InnerProductSpace.isRieszBasis_iff.mp (isRieszBasis_starPseudoEigenbasis hD hDN hkM hΔ)).2)
  have hdiff : σ k - (‖v‖ ^ 2)⁻¹ • v ∈ (Submodule.span ℝ (Set.range ψ))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hle : Submodule.span ℝ (Set.range ψ) ≤
        LinearMap.ker (innerSL ℝ (σ k - (‖v‖ ^ 2)⁻¹ • v)).toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        change ⟪σ k - (‖v‖ ^ 2)⁻¹ • v, ψ i⟫_ℝ = 0
        rw [real_inner_comm, inner_sub_right, hmatch i, sub_self])
    rw [real_inner_comm]; exact hle hu
  rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hdiff

theorem mem_domain_starStdOperator_complexify_iff (u : StarEqComplexL2 N) :
    u ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).complexifyL2.domain ↔
      starPseudoBasisEquivComplex hD hDN hkM hΔ u ∈
        (starAltOperator (equilateralLen N)
          (equilateralLen_pos N) D kMinus).complexifyL2.domain := by
  rw [LinearPMap.mem_complexifyL2_domain, LinearPMap.mem_complexifyL2_domain,
    starPseudoBasisEquivComplex_ofLp_re, starPseudoBasisEquivComplex_ofLp_im,
    mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ u.ofLp.re,
    mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ u.ofLp.im]

theorem starAltOperator_complexify_starPseudoBasisEquivComplex
    (u : (starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).complexifyL2.domain) :
    (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨starPseudoBasisEquivComplex hD hDN hkM hΔ u.1,
          (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ u.1).mp u.2⟩ =
      starPseudoBasisEquivComplex hD hDN hkM hΔ
        ((starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1).complexifyL2 u) := by
  have hu := ((starStdEq1 N D).mem_complexifyL2_domain u.1).1 u.2
  have hQre := starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨u.1.ofLp.re, hu.1⟩
  have hQim := starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨u.1.ofLp.im, hu.2⟩
  let A := starAltEqP N D kMinus
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [LinearPMap.complexifyL2_apply_re, show (⟨_, ((A.mem_complexifyL2_domain _).1
        ((mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ u.1).mp u.2)).1⟩ : A.domain) =
        ⟨starPseudoBasisEquiv hD hDN hkM hΔ u.1.ofLp.re,
          (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hu.1⟩ from
        Subtype.ext (starPseudoBasisEquivComplex_ofLp_re hD hDN hkM hΔ u.1),
      hQre, starPseudoBasisEquivComplex_ofLp_re, LinearPMap.complexifyL2_apply_re]
  · rw [LinearPMap.complexifyL2_apply_im, show (⟨_, ((A.mem_complexifyL2_domain _).1
        ((mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ u.1).mp u.2)).2⟩ : A.domain) =
        ⟨starPseudoBasisEquiv hD hDN hkM hΔ u.1.ofLp.im,
          (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hu.2⟩ from
        Subtype.ext (starPseudoBasisEquivComplex_ofLp_im hD hDN hkM hΔ u.1),
      hQim, starPseudoBasisEquivComplex_ofLp_im, LinearPMap.complexifyL2_apply_im]

theorem mem_domain_and_starAltOperator_complexify_starPseudoEigenbasisℂ (n : ℕ) :
    ∃ hmem : starPseudoEigenbasisℂ hD hDN hkM hΔ n ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨starPseudoEigenbasisℂ hD hDN hkM hΔ n, hmem⟩ =
        (starPseudoEigval N n : ℂ) • starPseudoEigenbasisℂ hD hDN hkM hΔ n := by
  obtain ⟨h0, hA0⟩ := starStdModeBasisℂ_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) n
  exact ⟨(mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ _).mp h0,
    (starAltOperator_complexify_starPseudoBasisEquivComplex hD hDN hkM hΔ ⟨_, h0⟩).trans
      (by rw [hA0, map_smul]; rfl)⟩

end ParamRiesz

end ComplexRiesz

/-! ### 3. Remark `\label{evolsyst2}` (`\eqref{system_sch}`) and L1202 Unitarity Erratum -/

section PseudoSchrodinger

private lemma norm_exp_neg_I_real_mul (lam t : ℝ) :
    ‖Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (lam : ℂ) * (t : ℂ) = ((-(lam * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-(lam * t))

private lemma hasDerivAt_complex_exp_neg_I_real_mul (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ)))
      (-Complex.I * (lam : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))) t :=
  ((Complex.hasDerivAt_exp _).scomp t
    ((Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I * (lam : ℂ)))).congr_deriv (by simp)

private lemma norm_slope_exp_neg_I_sub_le (lam t₀ r : ℝ) (hr : r ≠ t₀) :
    ‖slope (fun s : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ))) t₀ r -
        (-Complex.I * (lam : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (t₀ : ℂ)))‖ ≤
      2 * |lam| := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (lam : ℂ) * (s : ℂ))
  let g' : ℂ := -Complex.I * (lam : ℂ) * g t₀
  have hn (s : ℝ) : ‖-Complex.I * (lam : ℂ) * g s‖ = |lam| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_exp_neg_I_real_mul, mul_one]
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖-Complex.I * (lam : ℂ) * g u - g'‖ ≤ 2 * |lam| :=
    fun u _ ↦ (norm_sub_le _ _).trans_eq (by
      rw [hn u]; change |lam| + ‖-Complex.I * (lam : ℂ) * g t₀‖ = _; rw [hn t₀]; ring)
  let h : ℝ → ℂ := fun s ↦ g s - (s : ℂ) * g'
  have hderiv : ∀ u : ℝ, HasDerivAt h (-Complex.I * (lam : ℂ) * g u - g') u := fun u ↦
    (hasDerivAt_complex_exp_neg_I_real_mul lam u).sub
      ((Complex.ofRealCLM.hasDerivAt.mul_const g').congr_deriv (by simp))
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) hbound trivial trivial (x := t₀) (y := r)
  rw [show h r - h t₀ = (g r - g t₀) - (r - t₀) • g' by dsimp [h]; push_cast; ring,
    Real.norm_eq_abs] at hmvt
  have hne : r - t₀ ≠ 0 := sub_ne_zero.2 hr
  have hslope_eq : slope g t₀ r - g' = (r - t₀)⁻¹ • ((g r - g t₀) - (r - t₀) • g') := by
    rw [slope_def_module, smul_sub (r - t₀)⁻¹ (g r - g t₀), smul_smul, inv_mul_cancel₀ hne,
      one_smul]
  calc ‖slope g t₀ r - g'‖ = |r - t₀|⁻¹ * ‖(g r - g t₀) - (r - t₀) • g'‖ := by
        rw [hslope_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |r - t₀|⁻¹ * (2 * |lam| * |r - t₀|) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg _))
    _ = 2 * |lam| := by field_simp [abs_ne_zero.2 hne]

private noncomputable def starPseudoRefSchrodingerGroup {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N :=
  diagHilbertMap (starStdModeBasisℂ hN)
    (fun n ↦ Complex.exp (-Complex.I * (starPseudoEigval N n : ℂ) * (t : ℂ)))
    ⟨1, fun n ↦ (norm_exp_neg_I_real_mul (starPseudoEigval N n) t).le⟩

private lemma refSchrodinger_mem_domain_and_comm {N D : ℕ} (hN : 2 ≤ N) (t : ℝ)
    {g : StarEqComplexL2 N} (hg : g ∈ (starStdEq1 N D).complexifyL2.domain) :
    ∃ hmem : starPseudoRefSchrodingerGroup hN t g ∈ (starStdEq1 N D).complexifyL2.domain,
      (starStdEq1 N D).complexifyL2 ⟨starPseudoRefSchrodingerGroup hN t g, hmem⟩ =
        starPseudoRefSchrodingerGroup hN t ((starStdEq1 N D).complexifyL2 ⟨g, hg⟩) := by
  obtain ⟨R₀, hR₀⟩ := exists_isResolventAt_zero_starStdEq_one N D
  exact diagHilbertMap_mem_domain_and_comm_of_isResolventAt (starStdModeBasisℂ hN)
    (isFormalAdjoint_starStdOperator _ _ D 1).complexifyL2 (isResolventAt_complexifyL2 hR₀)
    (fun n ↦ (starPseudoEigval N n : ℂ)) (starStdModeBasisℂ_mem_domain_and_eig hN)
    (fun n ↦ Complex.exp (-Complex.I * (starPseudoEigval N n : ℂ) * (t : ℂ)))
    ⟨1, fun n ↦ (norm_exp_neg_I_real_mul (starPseudoEigval N n) t).le⟩ ⟨g, hg⟩

private lemma hasDerivAt_starPseudoRefSchrodingerGroup {N D : ℕ} (hN : 2 ≤ N)
    {g : StarEqComplexL2 N} (hg : g ∈ (starStdEq1 N D).complexifyL2.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ starPseudoRefSchrodingerGroup hN s g)
      (-Complex.I • (starStdEq1 N D).complexifyL2
        ⟨starPseudoRefSchrodingerGroup hN t g,
          (refSchrodinger_mem_domain_and_comm hN t hg).1⟩) t := by
  let b := starStdModeBasisℂ hN; let eig := starPseudoEigval N
  let A₀ℂ := (starStdEq1 N D).complexifyL2
  have hsym := (isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N)
    D 1).complexifyL2
  have hcomm := refSchrodinger_mem_domain_and_comm hN t hg
  have hy (n : ℕ) : ⟪b n, A₀ℂ ⟨g, hg⟩⟫_ℂ = ((eig n : ℝ) : ℂ) * ⟪b n, g⟫_ℂ := by
    obtain ⟨hbn, hAb⟩ := starStdModeBasisℂ_mem_domain_and_eig hN (D := D) n
    rw [← hsym ⟨b n, hbn⟩ ⟨g, hg⟩, hAb, inner_smul_left]; dsimp only [b, eig]; simp
  have hy' (n : ℕ) : ⟪b n, -Complex.I • A₀ℂ ⟨starPseudoRefSchrodingerGroup hN t g,
      hcomm.1⟩⟫_ℂ = (-Complex.I * (eig n : ℂ) * Complex.exp (-Complex.I * (eig n : ℂ) *
      (t : ℂ))) * ⟪b n, g⟫_ℂ := by
    rw [hcomm.2, inner_smul_right, starPseudoRefSchrodingerGroup, diagHilbertMap_inner, hy n]; ring
  rw [← hasDerivWithinAt_univ]
  refine hasDerivWithinAt_diagHilbertMap b _ _ _ eig g (A₀ℂ ⟨g, hg⟩) _ hy hy'
    (fun n ↦ (hasDerivAt_complex_exp_neg_I_real_mul (eig n) t).hasDerivWithinAt) (K := 2) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr n
  exact norm_slope_exp_neg_I_sub_le (eig n) t r hr.2

section ParamSchrodinger

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
  (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)

/-- Schrödinger evolution group `T(t) = Q_ℂ S₀(t) Q_ℂ⁻¹` (`t : ℝ`) generated by `-i Ã_ℂ` on
`StarEqComplexL2 N` (Remark `\label{evolsyst2}`, `\eqref{system_sch}`). -/
def starPseudoSchrodingerGroup (t : ℝ) : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N :=
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  (Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).comp
    ((starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t).comp
      (Q.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N))

private lemma starPseudoSchrodingerGroup_apply (t : ℝ) (f : StarEqComplexL2 N) :
    starPseudoSchrodingerGroup hD hDN hkM hΔ t f =
      starPseudoBasisEquivComplex hD hDN hkM hΔ
        (starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t
          ((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm f)) := by
  simp only [starPseudoSchrodingerGroup, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem starPseudoSchrodingerGroup_zero :
    starPseudoSchrodingerGroup hD hDN hkM hΔ 0 = ContinuousLinearMap.id ℂ (StarEqComplexL2 N) := by
  ext1 f; let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  have hS0 : starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) 0 (Q.symm f) = Q.symm f := by
    apply (starStdModeBasisℂ (by omega : 2 ≤ N)).repr.injective; ext n
    simp [starPseudoRefSchrodingerGroup, diagHilbertMap_repr]
  rw [starPseudoSchrodingerGroup_apply, ContinuousLinearMap.id_apply, hS0, Q.apply_symm_apply]

theorem starPseudoSchrodingerGroup_add (t₁ t₂ : ℝ) :
    starPseudoSchrodingerGroup hD hDN hkM hΔ (t₁ + t₂) =
      (starPseudoSchrodingerGroup hD hDN hkM hΔ t₁).comp
        (starPseudoSchrodingerGroup hD hDN hkM hΔ t₂) := by
  ext1 f; simp only [starPseudoSchrodingerGroup, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  apply congrArg (starPseudoBasisEquivComplex hD hDN hkM hΔ)
  apply (starStdModeBasisℂ (by omega : 2 ≤ N)).repr.injective; ext n
  simp only [starPseudoRefSchrodingerGroup, diagHilbertMap_repr, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem continuous_starPseudoSchrodingerGroup (f : StarEqComplexL2 N) :
    Continuous (fun t : ℝ ↦ starPseudoSchrodingerGroup hD hDN hkM hΔ t f) := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  simp_rw [starPseudoSchrodingerGroup_apply]
  refine Q.continuous.comp (continuousOn_univ.mp ?_)
  exact continuousOn_diagHilbertMap (starStdModeBasisℂ (by omega : 2 ≤ N)) _ _
    (fun n ↦ (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-Complex.I * (starPseudoEigval N n : ℂ) * (r : ℂ))).continuousOn)
    (fun r _ n ↦ (norm_exp_neg_I_real_mul _ r).le) (Q.symm f)

theorem norm_starPseudoSchrodingerGroup_bounds (t : ℝ) (f : StarEqComplexL2 N) :
    (‖(starPseudoBasisEquivComplex hD hDN hkM hΔ : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ *
      ‖((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm :
        StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖)⁻¹ * ‖f‖ ≤
      ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ ∧
    ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ ≤
      ‖(starPseudoBasisEquivComplex hD hDN hkM hΔ : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ *
        ‖((starPseudoBasisEquivComplex hD hDN hkM hΔ).symm :
          StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖f‖ := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  let S := starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t
  have hS (g : StarEqComplexL2 N) : ‖S g‖ = ‖g‖ := by
    have hsq : ‖S g‖ ^ 2 = ‖g‖ ^ 2 := by
      dsimp only [S]; rw [starPseudoRefSchrodingerGroup,
        ← (starStdModeBasisℂ (by omega : 2 ≤ N)).tsum_norm_sq_inner,
        ← (starStdModeBasisℂ (by omega : 2 ≤ N)).tsum_norm_sq_inner g]
      simp_rw [diagHilbertMap_inner, norm_mul, norm_exp_neg_I_real_mul, one_mul]
    nlinarith [norm_nonneg (S g), norm_nonneg g]
  have hup : ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ ≤
      ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ *
        ‖(Q.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖f‖ := by
    calc ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ = ‖Q (S (Q.symm f))‖ := by
          rw [starPseudoSchrodingerGroup_apply]
      _ ≤ ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖S (Q.symm f)‖ :=
          (Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm _
      _ = ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖Q.symm f‖ := by rw [hS]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Q.symm : StarEqComplexL2 N →L[ℂ]
          StarEqComplexL2 N).le_opNorm f) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨?_, hup⟩
  rw [inv_mul_le_iff₀ (mul_pos (cle_opNorm_pos (starStdModeBasisℂ (by omega : 2 ≤ N)) Q)
    (cle_opNorm_pos (starStdModeBasisℂ (by omega : 2 ≤ N)) Q.symm)),
    starPseudoSchrodingerGroup_apply]
  calc ‖f‖ = ‖Q (Q.symm f)‖ := by simp
    _ ≤ ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖Q.symm f‖ :=
        (Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).le_opNorm _
    _ = ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖Q.symm (Q (S (Q.symm f)))‖ := by
        rw [Q.symm_apply_apply, hS]
    _ ≤ ‖(Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ *
        (‖(Q.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N)‖ * ‖Q (S (Q.symm f))‖) :=
        mul_le_mul_of_nonneg_left ((Q.symm : StarEqComplexL2 N →L[ℂ]
          StarEqComplexL2 N).le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

theorem hasSum_starPseudoSchrodingerGroup (t : ℝ) (f : StarEqComplexL2 N) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-Complex.I * (starPseudoEigval N n : ℂ) * (t : ℂ)) *
        ⟪starPseudoDualFamilyℂ hD hDN hkM hΔ n, f⟫_ℂ) •
          starPseudoEigenbasisℂ hD hDN hkM hΔ n)
      (starPseudoSchrodingerGroup hD hDN hkM hΔ t f) := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ; let b := starStdModeBasisℂ (by omega : 2 ≤ N)
  rw [starPseudoSchrodingerGroup_apply]
  refine ((Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).hasSum
    (b.hasSum_repr (starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t (Q.symm f)))).congr_fun
      fun n ↦ ?_
  rw [b.repr_apply_apply, starPseudoRefSchrodingerGroup, diagHilbertMap_inner,
    show ⟪b n, Q.symm f⟫_ℂ = ⟪starPseudoDualFamilyℂ hD hDN hkM hΔ n, f⟫_ℂ from by
      rw [starPseudoDualFamilyℂ, ContinuousLinearMap.adjoint_inner_left]; rfl,
    map_smul, ContinuousLinearEquiv.coe_coe]; rfl

theorem starPseudoSchrodingerGroup_mem_domain {f : StarEqComplexL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    ∃ hmem : starPseudoSchrodingerGroup hD hDN hkM hΔ t f ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f, hmem⟩ =
        starPseudoSchrodingerGroup hD hDN hkM hΔ t
          ((starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
            ⟨f, hf⟩) := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  have hqf : Q.symm f ∈ (starStdEq1 N D).complexifyL2.domain := by
    rw [mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ, Q.apply_symm_apply]; exact hf
  obtain ⟨hSmem, hScomm⟩ := refSchrodinger_mem_domain_and_comm (by omega : 2 ≤ N) t hqf
  have hmem : starPseudoSchrodingerGroup hD hDN hkM hΔ t f ∈
      (starAltEqP N D kMinus).complexifyL2.domain := by
    rw [starPseudoSchrodingerGroup_apply]
    exact (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ _).mp hSmem
  refine ⟨hmem, ?_⟩
  have hsub1 : (⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f, hmem⟩ :
      (starAltEqP N D kMinus).complexifyL2.domain) =
      ⟨Q (starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t (Q.symm f)),
        (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ _).mp hSmem⟩ :=
    Subtype.ext (starPseudoSchrodingerGroup_apply hD hDN hkM hΔ t f)
  have hsub2 : (⟨Q (Q.symm f), (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ
      (Q.symm f)).mp hqf⟩ : (starAltEqP N D kMinus).complexifyL2.domain) = ⟨f, hf⟩ :=
    Subtype.ext (Q.apply_symm_apply f)
  have hQAf : Q.symm ((starAltEqP N D kMinus).complexifyL2 ⟨f, hf⟩) =
      (starStdEq1 N D).complexifyL2 ⟨Q.symm f, hqf⟩ := by
    have hI := starAltOperator_complexify_starPseudoBasisEquivComplex hD hDN hkM hΔ ⟨Q.symm f, hqf⟩
    rw [hsub2] at hI; rw [hI, Q.symm_apply_apply]
  rw [hsub1, starAltOperator_complexify_starPseudoBasisEquivComplex hD hDN hkM hΔ ⟨_, hSmem⟩,
    hScomm, starPseudoSchrodingerGroup_apply, hQAf]

theorem continuous_starAltOperator_complexify_starPseudoSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) :
    Continuous (fun t : ℝ ↦
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f,
          (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).1⟩) := by
  rw [show (fun t : ℝ ↦ (starAltEqP N D kMinus).complexifyL2
      ⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f,
        (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).1⟩) =
      fun t : ℝ ↦ starPseudoSchrodingerGroup hD hDN hkM hΔ t
        ((starAltEqP N D kMinus).complexifyL2 ⟨f, hf⟩) from
    funext fun t ↦ (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).2]
  exact continuous_starPseudoSchrodingerGroup hD hDN hkM hΔ _

/-- For `f ∈ D(Ã_ℂ)`, `t ↦ T(t) f` is `C¹` on `ℝ` with `∂_t T(t) f = -i Ã_ℂ T(t) f`. -/
theorem hasDerivAt_starPseudoSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ starPseudoSchrodingerGroup hD hDN hkM hΔ s f)
      (-Complex.I •
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f,
            (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).1⟩) t := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  have hqf : Q.symm f ∈ (starStdEq1 N D).complexifyL2.domain := by
    rw [mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ, Q.apply_symm_apply]; exact hf
  have hSmem := (refSchrodinger_mem_domain_and_comm (by omega : 2 ≤ N) t hqf).1
  have hQ_apply (z : StarEqComplexL2 N) :
      ((Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).restrictScalars ℝ) z = Q z := rfl
  refine ((((Q : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_starPseudoRefSchrodingerGroup
        (by omega : 2 ≤ N) hqf t)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          rw [Function.comp_apply, hQ_apply, starPseudoSchrodingerGroup_apply])).congr_deriv ?_
  have hsub : (⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f,
      (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).1⟩ :
      (starAltEqP N D kMinus).complexifyL2.domain) =
      ⟨Q (starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t (Q.symm f)),
        (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ _).mp hSmem⟩ :=
    Subtype.ext (starPseudoSchrodingerGroup_apply hD hDN hkM hΔ t f)
  rw [hQ_apply, map_smul, hsub,
    starAltOperator_complexify_starPseudoBasisEquivComplex hD hDN hkM hΔ ⟨_, hSmem⟩]

theorem I_smul_deriv_starPseudoSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    Complex.I • deriv (fun s : ℝ ↦ starPseudoSchrodingerGroup hD hDN hkM hΔ s f) t =
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨starPseudoSchrodingerGroup hD hDN hkM hΔ t f,
          (starPseudoSchrodingerGroup_mem_domain hD hDN hkM hΔ hf t).1⟩ := by
  rw [(hasDerivAt_starPseudoSchrodingerGroup hD hDN hkM hΔ hf t).deriv, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- Uniqueness for Remark `\label{evolsyst2}`: any `C¹([0, ∞); L²(𝒮, ℂ))` solution taking values
in `D(Ã_ℂ)` with `∂_t v = -i Ã_ℂ v` on `[0, ∞)` and `v(0) = f` equals `T(t) f`. -/
theorem eq_starPseudoSchrodingerGroup_of_hasDerivWithinAt {f : StarEqComplexL2 N}
    {v : ℝ → StarEqComplexL2 N}
    (hdom : ∀ t ∈ Ici (0 : ℝ), v t ∈
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain)
    (hderiv : ∀ t (ht : t ∈ Ici (0 : ℝ)), HasDerivWithinAt v (-Complex.I •
      (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨v t, hdom t ht⟩) (Ici 0) t) (h0 : v 0 = f) :
    ∀ t ∈ Ici (0 : ℝ), v t = starPseudoSchrodingerGroup hD hDN hkM hΔ t f := by
  let Q := starPseudoBasisEquivComplex hD hDN hkM hΔ
  let b := starStdModeBasisℂ (by omega : 2 ≤ N); let eig := starPseudoEigval N
  let A₀ℂ := (starStdEq1 N D).complexifyL2
  have hsym := (isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N)
    D 1).complexifyL2
  let z : ℝ → StarEqComplexL2 N := fun s ↦ Q.symm (v s)
  have hz_dom (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : z s ∈ A₀ℂ.domain := by
    rw [mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ, Q.apply_symm_apply]
    exact hdom s hs
  intro t ht
  have hz_eq : z t = starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t (Q.symm f) := by
    apply b.repr.injective; ext n
    rw [b.repr_apply_apply, b.repr_apply_apply, starPseudoRefSchrodingerGroup, diagHilbertMap_inner]
    have hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ ⟪b n, z r⟫_ℂ)
        ((-Complex.I * (eig n : ℂ)) * ⟪b n, z s⟫_ℂ) (Ici 0) s := fun s hs ↦ by
      have hz_d : HasDerivWithinAt z (-Complex.I • A₀ℂ ⟨z s, hz_dom s hs⟩) (Ici 0) s := by
        refine (((Q.symm : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N).restrictScalars
          ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)).congr_deriv ?_
        have hI := starAltOperator_complexify_starPseudoBasisEquivComplex hD hDN hkM hΔ
          ⟨z s, hz_dom s hs⟩
        rw [show (⟨Q (z s), (mem_domain_starStdOperator_complexify_iff hD hDN hkM hΔ
          (z s)).mp (hz_dom s hs)⟩ : (starAltEqP N D kMinus).complexifyL2.domain) =
          ⟨v s, hdom s hs⟩ from Subtype.ext (Q.apply_symm_apply (v s))] at hI
        change Q.symm (-Complex.I • (starAltEqP N D kMinus).complexifyL2 ⟨v s, hdom s hs⟩) = _
        rw [map_smul, hI, Q.symm_apply_apply]
      obtain ⟨hbn, hAb⟩ := starStdModeBasisℂ_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) n
      have hA : ⟪b n, A₀ℂ ⟨z s, hz_dom s hs⟩⟫_ℂ = (eig n : ℂ) * ⟪b n, z s⟫_ℂ := by
        rw [← hsym ⟨b n, hbn⟩ ⟨z s, hz_dom s hs⟩, hAb, inner_smul_left]; dsimp only [b, eig]; simp
      exact (((innerSL ℂ (b n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        hz_d).congr_deriv (by
          change ⟪b n, -Complex.I • A₀ℂ ⟨z s, hz_dom s hs⟩⟫_ℂ = _; rw [inner_smul_right, hA]; ring)
    simpa [z, h0, mul_assoc] using eq_cexp_mul_of_deriv hu ht
  calc v t = Q (z t) := (Q.apply_symm_apply (v t)).symm
    _ = starPseudoSchrodingerGroup hD hDN hkM hΔ t f := by rw [hz_eq]; rfl

end ParamSchrodinger

private lemma inner_halfSine0_sine0 :
    ⟪intervalHalfSineHilbertBasis zero_lt_one 0, intervalSineHilbertBasis zero_lt_one 0⟫_ℝ =
      8 / (3 * Real.pi) := by
  rw [L2.inner_def, show ∫ x in Ioo 0 1, ⟪intervalHalfSineHilbertBasis zero_lt_one 0 x,
      intervalSineHilbertBasis zero_lt_one 0 x⟫_ℝ =
      ∫ x in (0 : ℝ)..1, (Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2)) from by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_intervalHalfSineHilbertBasis zero_lt_one 0,
      coeFn_intervalSineHilbertBasis zero_lt_one 0] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul, mul_one, div_one]
    have htrig : 2 * Real.sin (Real.pi * x / 2) * Real.sin (Real.pi * x) =
        Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2) := by
      rw [show Real.pi * x / 2 = Real.pi * x - Real.pi * x / 2 by ring,
        show 3 * Real.pi * x / 2 = Real.pi * x + Real.pi * x / 2 by ring,
        Real.cos_sub, Real.cos_add]; ring
    calc Real.sqrt 2 * Real.sin (Real.pi * x) * (Real.sqrt 2 * Real.sin (Real.pi * x / 2))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (Real.pi * x / 2) * Real.sin (Real.pi * x) := by
            ring
      _ = Real.cos (Real.pi * x / 2) - Real.cos (3 * Real.pi * x / 2) := by rw [hsq]; exact htrig]
  let F : ℝ → ℝ := fun x ↦ (2 / Real.pi) * Real.sin ((Real.pi / 2) * x) -
    (2 / (3 * Real.pi)) * Real.sin ((3 * Real.pi / 2) * x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ (Real.pi / 2) * y) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (Real.pi / 2)
      have hd2 : HasDerivAt (fun y : ℝ ↦ (3 * Real.pi / 2) * y) (3 * Real.pi / 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (3 * Real.pi / 2)
      have hs1 := (hd1.sin).const_mul (2 / Real.pi)
      have hs2 := (hd2.sin).const_mul (2 / (3 * Real.pi))
      exact (hs1.sub hs2).congr_deriv (by
        rw [show Real.pi / 2 * x = Real.pi * x / 2 by ring,
          show 3 * Real.pi / 2 * x = 3 * Real.pi * x / 2 by ring]
        field_simp [Real.pi_ne_zero]))
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hsin3 : Real.sin ((3 * Real.pi / 2) * 1) = -1 := by
    rw [mul_one, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  dsimp [F]; rw [mul_one, hsin3, Real.sin_pi_div_two]
  simp only [mul_zero, Real.sin_zero, sub_zero]; field_simp [Real.pi_ne_zero]; ring

/-- **Erratum to Remark `\label{evolsyst2}` (L1202 unitarity)**: for every `1 ≤ D < N` and
every `kMinus ∉ {0, 1}` with `D + kMinus * (N - D) ≠ 0`, `starPseudoSchrodingerGroup` is NOT
isometric on `D(Ã_ℂ)`: on an explicit two-mode superposition `f ∈ D(Ã_ℂ)`, `‖T(4/(3π)) f‖ ≠ ‖f‖`.
-/
theorem exists_ne_norm_starPseudoSchrodingerGroup {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus ≠ 0) (hk1 : kMinus ≠ 1)
    (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0) :
    ∃ f ∈ (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      f ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧
        ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ ≠ ‖f‖ := by
  have hN0 : 0 < N := by omega
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  let Qℂ := starPseudoBasisEquivComplex hD hDN hkM hΔ
  let jPos : Fin N := ⟨0, lt_of_lt_of_le hD hDN.le⟩; let jNeg : Fin N := ⟨D, hDN⟩
  let w : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single jPos 1 - EuclideanSpace.single jNeg 1
  have hw_sum : ∑ j : Fin N, w j = 0 := by simp [w, PiLp.sub_apply, PiLp.single_apply]
  let a : StarEqL2 N := starTensor (starUnitConstVec N) (intervalHalfSineHilbertBasis zero_lt_one 0)
  let b : StarEqL2 N := starTensor w (intervalSineHilbertBasis zero_lt_one 0)
  have ha_eq : a = starStdModeBasis (by omega : 2 ≤ N) 0 := by
    simpa [a] using (starStdModeBasis_inl (by omega : 2 ≤ N) 0).symm
  obtain ⟨ha_dom0, _⟩ := starStdModeBasis_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) 0
  have ha_dom : a ∈ (starStdEq1 N D).domain := ha_eq ▸ ha_dom0
  have hp_w : phaseScaleVec D 1 w = w := PiLp.ext fun j ↦ by simp [phaseScaleVec_apply]
  obtain ⟨hb_alt, hb_eig⟩ := hp_w ▸ mem_domain_and_starAltOperator_phaseScale_sine
    (N := N) (D := D) 1 hw_sum 0
  have hb_dom : b ∈ (starStdEq1 N D).domain :=
    (starStdOperator_domain _ _ D 1).symm ▸ (starAltOperator_domain _ _ D 1 ▸ hb_alt)
  have hb_std : starStdEq1 N D ⟨b, hb_dom⟩ = (Real.pi ^ 2) • b := PiLp.ext fun j ↦ by
    have h1 := congrArg (fun x : StarEqL2 N ↦ x j) hb_eig
    rw [starAltOperator_apply_coe_eq, starPseudoSineEigval_def] at h1
    rw [starStdOperator_apply_coe_eq, twoPhaseConductivity_apply, ite_self, one_smul]
    simpa only [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, one_mul] using h1
  let f₀ : StarEqL2 N := Q (a + b); let f : StarEqComplexL2 N := WithLp.toLp 2 (.ofReal f₀)
  have hf_dom : f ∈ (starAltEqP N D kMinus).complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, WithLp.ofLp_toLp, Complexification.ofReal_re,
      Complexification.ofReal_im]
    exact ⟨(mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ (a + b)).mp
      ((starStdEq1 N D).domain.add_mem ha_dom hb_dom), (starAltEqP N D kMinus).domain.zero_mem⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hin : ⟪a, a + b⟫_ℝ = 1 := by
      have ha1 : ‖a‖ = 1 := ha_eq ▸ (starStdModeBasis (by omega : 2 ≤ N)).orthonormal.1 0
      rw [inner_add_right, real_inner_self_eq_norm_sq, ha1, one_pow, inner_starTensor,
        inner_starUnitConstVec_left, hw_sum, mul_zero, zero_mul, add_zero]
    have hab0 : a + b = 0 := Q.injective <| by
      simpa [f, f₀] using congrArg (fun z : StarEqComplexL2 N ↦ z.ofLp.re) h0
    rw [hab0, inner_zero_right] at hin; norm_num at hin
  let t : ℝ := 4 / (3 * Real.pi)
  refine ⟨f, hf_dom, hf_ne, t, by positivity [Real.pi_pos], fun hnorm_eq ↦ ?_⟩
  let b₀ℂ := starStdModeBasisℂ (by omega : 2 ≤ N)
  let S₀ := starPseudoRefSchrodingerGroup (by omega : 2 ≤ N) t
  have hS₀a : S₀ (WithLp.toLp 2 (.ofReal a)) =
      Complex.exp (-Complex.I * ((Real.pi ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ)) •
        WithLp.toLp 2 (.ofReal a) := by
    apply b₀ℂ.repr.injective; ext n; dsimp only [S₀]
    rw [b₀ℂ.repr_apply_apply, b₀ℂ.repr_apply_apply, starPseudoRefSchrodingerGroup,
      diagHilbertMap_inner, inner_smul_right]
    by_cases hn0 : n = 0
    · subst hn0; simp [starPseudoEigval_def, starPseudoHalfEigval_def]
    · have hre : ⟪starStdModeBasis (by omega : 2 ≤ N) n, a⟫_ℝ = 0 := by
        rw [ha_eq]; exact (starStdModeBasis (by omega : 2 ≤ N)).orthonormal.2 hn0
      rw [show ⟪b₀ℂ n, WithLp.toLp 2 (.ofReal a)⟫_ℂ = 0 from
        Complex.ext (by simp [b₀ℂ, hre]) (by simp [b₀ℂ]), mul_zero, mul_zero]
  have hS₀b : S₀ (WithLp.toLp 2 (.ofReal b)) =
      Complex.exp (-Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)) •
        WithLp.toLp 2 (.ofReal b) := by
    apply b₀ℂ.repr.injective; ext n; dsimp only [S₀]
    rw [b₀ℂ.repr_apply_apply, b₀ℂ.repr_apply_apply, starPseudoRefSchrodingerGroup,
      diagHilbertMap_inner, inner_smul_right]
    by_cases heig : starPseudoEigval N n = Real.pi ^ 2
    · rw [heig]
    · obtain ⟨hbn, hAb⟩ := starStdModeBasis_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) n
      have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N)
        D 1 ⟨starStdModeBasis (by omega : 2 ≤ N) n, hbn⟩ ⟨b, hb_dom⟩
      rw [hAb, hb_std, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      have h0 : ⟪starStdModeBasis (by omega : 2 ≤ N) n, b⟫_ℝ = 0 :=
        (mul_eq_zero.mp (by rw [sub_mul]; exact sub_eq_zero.mpr hsym)).resolve_left
          (sub_ne_zero.mpr heig)
      rw [show ⟪b₀ℂ n, WithLp.toLp 2 (.ofReal b)⟫_ℂ = 0 from
        Complex.ext (by simp [b₀ℂ, h0]) (by simp [b₀ℂ]), mul_zero, mul_zero]
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ)) =
      -Complex.exp (-Complex.I * ((Real.pi ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ)) := by
    rw [show -Complex.I * ((Real.pi ^ 2 : ℝ) : ℂ) * (t : ℂ) =
      -Complex.I * ((Real.pi ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ) + -((Real.pi : ℂ) * Complex.I) by
        dsimp [t]; push_cast; field_simp [Real.pi_ne_zero]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hTf : starPseudoSchrodingerGroup hD hDN hkM hΔ t f =
      Complex.exp (-Complex.I * ((Real.pi ^ 2 / 4 : ℝ) : ℂ) * (t : ℂ)) •
        WithLp.toLp 2 (.ofReal (Q a - Q b)) := by
    rw [starPseudoSchrodingerGroup_apply, show f = Qℂ (WithLp.toLp 2 (.ofReal (a + b))) from
        (starPseudoBasisEquivComplex_toLp_ofReal hD hDN hkM hΔ (a + b)).symm,
      Qℂ.symm_apply_apply, show WithLp.toLp 2 (Complexification.ofReal (a + b)) =
        WithLp.toLp 2 (.ofReal a) + WithLp.toLp 2 (.ofReal b) from
          WithLp.ofLp_injective 2 (Complexification.ext (by simp) (by simp)),
      map_add, hS₀a, hS₀b, hexp_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub, map_smul, map_sub,
      starPseudoBasisEquivComplex_toLp_ofReal, starPseudoBasisEquivComplex_toLp_ofReal]
    congr 1; exact WithLp.ofLp_injective 2 (Complexification.ext (by simp [Q]) (by simp [Q]))
  rw [show ‖starPseudoSchrodingerGroup hD hDN hkM hΔ t f‖ = ‖Q a - Q b‖ by
      rw [hTf, norm_smul, norm_exp_neg_I_real_mul, one_mul,
        WithLp.complexification_norm_toLp_ofReal],
    show ‖f‖ = ‖Q a + Q b‖ by dsimp [f, f₀]; rw [WithLp.complexification_norm_toLp_ofReal, map_add]]
    at hnorm_eq
  have hsq := congrArg (· ^ 2) hnorm_eq; rw [norm_sub_sq_real, norm_add_sq_real] at hsq
  have horth : ⟪Q a, Q b⟫_ℝ = 0 := by linarith
  have hQa : Q a = a := by
    rw [starPseudoBasisEquiv_apply, show a = starTensor (starUnitConstVec N)
      (intervalHalfSineHilbertBasis zero_lt_one 0) from rfl, liftEuclideanCLM_starTensor]
    exact congrArg (starTensor · _) (starPseudoCoeffEquiv_unitConstVec hD hDN hkM hΔ)
  have hQb : Q b = starTensor (phaseScaleVec D kMinus w)
      (intervalSineHilbertBasis zero_lt_one 0) := by
    rw [starPseudoBasisEquiv_apply, show b = starTensor w (intervalSineHilbertBasis zero_lt_one 0)
      from rfl, liftEuclideanCLM_starTensor]
    exact congrArg (starTensor · _) (starPseudoCoeffEquiv_mem_zeroSum hD hDN hkM hΔ hw_sum)
  have hjne : jPos ≠ jNeg := Fin.ne_of_val_ne (by dsimp [jPos, jNeg]; omega)
  have hsum_ps : ∑ j : Fin N, phaseScaleVec D kMinus w j = kMinus - 1 := by
    rw [Finset.sum_eq_add jPos jNeg hjne]
    · have h0D : 0 < D := hD; simp [w, jPos, jNeg, h0D, h0D.ne']; ring
    · intro j _ hj; simp [w, hj.1, hj.2]
    · intro h; exact absurd (Finset.mem_univ jPos) h
    · intro h; exact absurd (Finset.mem_univ jNeg) h
  rw [show ⟪Q a, Q b⟫_ℝ = ((1 / Real.sqrt N) * (kMinus - 1)) * (8 / (3 * Real.pi)) by
    rw [hQa, hQb, inner_starTensor, inner_starUnitConstVec_left, hsum_ps, inner_halfSine0_sine0]]
    at horth
  exact mul_ne_zero (mul_ne_zero (one_div_ne_zero (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr hN0)).ne') (sub_ne_zero.mpr hk1))
    (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)) horth

/-- Concrete witness for the L1202 unitarity counterexample at `N = 2`, `D = 1`, `kMinus = -2`. -/
theorem exists_ne_norm_starPseudoSchrodingerGroup_two :
    ∃ f ∈ (starAltOperator (equilateralLen 2)
        (equilateralLen_pos 2) 1 (-2 : ℝ)).complexifyL2.domain,
      f ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧
        ‖starPseudoSchrodingerGroup (N := 2) (D := 1) le_rfl (by omega)
          (kMinus := (-2 : ℝ)) (by norm_num) (by norm_num) t f‖ ≠ ‖f‖ :=
  exists_ne_norm_starPseudoSchrodingerGroup (N := 2) (D := 1) le_rfl (by omega)
    (kMinus := (-2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

end PseudoSchrodinger

/-! ### 4. Remark `\label{evolsyst2_bis}` (`\eqref{system_heat}`): Heat Semigroup -/

section PseudoHeat

private lemma exp_neg_starPseudoEigval_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (-starPseudoEigval N n * t) ≤ Real.exp (-(Real.pi ^ 2 / 4) * t) :=
  Real.exp_le_exp.mpr (by nlinarith [pi_sq_div_four_le_starPseudoEigval N n])

private noncomputable def starPseudoRefHeatSemigroup {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    StarEqL2 N →L[ℝ] StarEqL2 N :=
  diagHilbertMap (starStdModeBasis hN) (fun n ↦ Real.exp (-starPseudoEigval N n * max t 0))
    ⟨Real.exp (-(Real.pi ^ 2 / 4) * max t 0), fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_starPseudoEigval_le N (le_max_right t 0) n⟩

private lemma refHeat_mem_domain_and_comm {N D : ℕ} (hN : 2 ≤ N) (t : ℝ)
    {g : StarEqL2 N} (hg : g ∈ (starStdEq1 N D).domain) :
    ∃ hmem : starPseudoRefHeatSemigroup hN t g ∈ (starStdEq1 N D).domain,
      starStdEq1 N D ⟨starPseudoRefHeatSemigroup hN t g, hmem⟩ =
        starPseudoRefHeatSemigroup hN t (starStdEq1 N D ⟨g, hg⟩) := by
  obtain ⟨R₀, hR₀⟩ := exists_isResolventAt_zero_starStdEq_one N D
  exact diagHilbertMap_mem_domain_and_comm_of_isResolventAt (starStdModeBasis hN)
    (isFormalAdjoint_starStdOperator _ _ D 1) hR₀ (starPseudoEigval N)
    (starStdModeBasis_mem_domain_and_eig hN)
    (fun n ↦ Real.exp (-starPseudoEigval N n * max t 0))
    ⟨Real.exp (-(Real.pi ^ 2 / 4) * max t 0), fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_neg_starPseudoEigval_le N (le_max_right t 0) n⟩ ⟨g, hg⟩

private lemma mul_exp_neg_mul_le_inv {x t : ℝ} (ht : 0 < t) : x * Real.exp (-x * t) ≤ t⁻¹ := by
  have h1 : x * t ≤ Real.exp (x * t) := by linarith [Real.add_one_le_exp (x * t)]
  have h2 : x * t * Real.exp (-x * t) ≤ 1 := by
    calc x * t * Real.exp (-x * t) ≤ Real.exp (x * t) * Real.exp (-(x * t)) := by
          rw [neg_mul]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← mul_one (t⁻¹), le_inv_mul_iff₀ ht]; linarith

private lemma exists_slope_exp_neg_mul (a t₀ r : ℝ) (hr : r ≠ t₀) :
    ∃ ξ ∈ Ioo (min t₀ r) (max t₀ r),
      slope (fun s : ℝ ↦ Real.exp (-a * s)) t₀ r = -a * Real.exp (-a * ξ) := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * s)) s :=
    (((hasDerivAt_id s).const_mul (-a)).exp).congr_deriv (by dsimp; ring)
  rcases lt_or_gt_of_ne hr with hrt | htr
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope _ _ hrt (by fun_prop) fun s _ ↦ hd s
    exact ⟨ξ, by simpa [min_eq_right hrt.le, max_eq_left hrt.le] using hξ,
      by rw [slope_comm, slope_def_field]; exact hξeq.symm⟩
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope _ _ htr (by fun_prop) fun s _ ↦ hd s
    exact ⟨ξ, by simpa [min_eq_left htr.le, max_eq_right htr.le] using hξ,
      by rw [slope_def_field]; exact hξeq.symm⟩

section ParamHeat

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus ≠ 0)
  (hΔ : (D : ℝ) + kMinus * ((N : ℝ) - (D : ℝ)) ≠ 0)

/-- Heat evolution semigroup `R(t) = Q_star R₀(t) Q_star⁻¹` (`t ≥ 0`) generated by `-Ã` on
`StarEqL2 N` (Remark `\label{evolsyst2_bis}`, `\eqref{system_heat}`). -/
def starPseudoHeatSemigroup (t : ℝ) : StarEqL2 N →L[ℝ] StarEqL2 N :=
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  (Q : StarEqL2 N →L[ℝ] StarEqL2 N).comp
    ((starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t).comp
      (Q.symm : StarEqL2 N →L[ℝ] StarEqL2 N))

private lemma starPseudoHeatSemigroup_apply (t : ℝ) (f : StarEqL2 N) :
    starPseudoHeatSemigroup hD hDN hkM hΔ t f =
      starPseudoBasisEquiv hD hDN hkM hΔ
        (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t
          ((starPseudoBasisEquiv hD hDN hkM hΔ).symm f)) := by
  simp only [starPseudoHeatSemigroup, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem starPseudoHeatSemigroup_zero :
    starPseudoHeatSemigroup hD hDN hkM hΔ 0 = ContinuousLinearMap.id ℝ (StarEqL2 N) := by
  ext1 f; let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  have hR0 : starPseudoRefHeatSemigroup (by omega : 2 ≤ N) 0 (Q.symm f) = Q.symm f := by
    apply (starStdModeBasis (by omega : 2 ≤ N)).repr.injective; ext n
    simp [starPseudoRefHeatSemigroup, diagHilbertMap_repr]
  rw [starPseudoHeatSemigroup_apply, ContinuousLinearMap.id_apply, hR0, Q.apply_symm_apply]

theorem starPseudoHeatSemigroup_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    starPseudoHeatSemigroup hD hDN hkM hΔ (t₁ + t₂) =
      (starPseudoHeatSemigroup hD hDN hkM hΔ t₁).comp
        (starPseudoHeatSemigroup hD hDN hkM hΔ t₂) := by
  ext1 f; simp only [starPseudoHeatSemigroup, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  apply congrArg (starPseudoBasisEquiv hD hDN hkM hΔ)
  apply (starStdModeBasis (by omega : 2 ≤ N)).repr.injective; ext n
  simp only [starPseudoRefHeatSemigroup, diagHilbertMap_repr, max_eq_left (add_nonneg ht₁ ht₂),
    max_eq_left ht₁, max_eq_left ht₂, ← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem continuousOn_starPseudoHeatSemigroup (f : StarEqL2 N) :
    ContinuousOn (fun t : ℝ ↦ starPseudoHeatSemigroup hD hDN hkM hΔ t f) (Ici 0) := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ; simp_rw [starPseudoHeatSemigroup_apply]
  have hle (r : ℝ) (n : ℕ) : ‖Real.exp (-starPseudoEigval N n * max r 0)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (starPseudoEigval_pos N n).le) (le_max_right r 0))
  exact Q.continuous.comp_continuousOn <| continuousOn_diagHilbertMap
    (starStdModeBasis (by omega : 2 ≤ N)) (fun r n ↦ Real.exp (-starPseudoEigval N n * max r 0))
    (fun r ↦ ⟨1, hle r⟩) (fun n ↦ (by fun_prop : Continuous fun r : ℝ ↦
      Real.exp (-starPseudoEigval N n * max r 0)).continuousOn)
    (M := 1) (fun r _ n ↦ hle r n) (Q.symm f)

theorem norm_starPseudoHeatSemigroup_le {t : ℝ} (ht : 0 ≤ t) (f : StarEqL2 N) :
    ‖starPseudoHeatSemigroup hD hDN hkM hΔ t f‖ ≤
      ‖(starPseudoBasisEquiv hD hDN hkM hΔ : StarEqL2 N →L[ℝ] StarEqL2 N)‖ *
        ‖((starPseudoBasisEquiv hD hDN hkM hΔ).symm : StarEqL2 N →L[ℝ] StarEqL2 N)‖ *
        Real.exp (-(Real.pi ^ 2 / 4) * t) * ‖f‖ := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  have hR0 : ‖starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f)‖ ≤
      Real.exp (-(Real.pi ^ 2 / 4) * t) * ‖Q.symm f‖ := by
    rw [starPseudoRefHeatSemigroup]
    exact norm_diagHilbertMap_le (starStdModeBasis (by omega : 2 ≤ N)) _ _ (Real.exp_pos _).le
      (fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), max_eq_left ht]
        exact exp_neg_starPseudoEigval_le N ht n) (Q.symm f)
  calc ‖starPseudoHeatSemigroup hD hDN hkM hΔ t f‖ =
        ‖Q (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f))‖ := by
          rw [starPseudoHeatSemigroup_apply]
    _ ≤ ‖(Q : StarEqL2 N →L[ℝ] StarEqL2 N)‖ *
          ‖starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f)‖ :=
        (Q : StarEqL2 N →L[ℝ] StarEqL2 N).le_opNorm _
    _ ≤ ‖(Q : StarEqL2 N →L[ℝ] StarEqL2 N)‖ * (Real.exp (-(Real.pi ^ 2 / 4) * t) *
          (‖(Q.symm : StarEqL2 N →L[ℝ] StarEqL2 N)‖ * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (hR0.trans (mul_le_mul_of_nonneg_left
          ((Q.symm : StarEqL2 N →L[ℝ] StarEqL2 N).le_opNorm f) (Real.exp_pos _).le))
          (norm_nonneg _)
    _ = _ := by ring

theorem hasSum_starPseudoHeatSemigroup {t : ℝ} (ht : 0 ≤ t) (f : StarEqL2 N) :
    HasSum (fun n : ℕ ↦
      (Real.exp (-starPseudoEigval N n * t) *
        ⟪starPseudoDualFamily hD hDN hkM hΔ n, f⟫_ℝ) • starPseudoEigenbasis hD hDN hkM hΔ n)
      (starPseudoHeatSemigroup hD hDN hkM hΔ t f) := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ; let b := starStdModeBasis (by omega : 2 ≤ N)
  rw [starPseudoHeatSemigroup_apply]
  refine ((Q : StarEqL2 N →L[ℝ] StarEqL2 N).hasSum
    (b.hasSum_repr (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f)))).congr_fun
      fun n ↦ ?_
  rw [b.repr_apply_apply, starPseudoRefHeatSemigroup, diagHilbertMap_inner, max_eq_left ht,
    ← starPseudoDualFamily_eq_adjoint hD hDN hkM hΔ]; dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left, map_smul, ContinuousLinearEquiv.coe_coe,
    starPseudoEigenbasis_def]; rfl

/-- Analytic regularization: for EVERY `f : StarEqL2 N` and `0 < t`, `R(t) f` lies in `D(Ã)`. -/
theorem starPseudoHeatSemigroup_mem_domain_of_pos (f : StarEqL2 N) {t : ℝ} (ht : 0 < t) :
    ∃ hmem : starPseudoHeatSemigroup hD hDN hkM hΔ t f ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      ∀ n : ℕ, ⟪starPseudoDualFamily hD hDN hkM hΔ n,
          starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
            ⟨starPseudoHeatSemigroup hD hDN hkM hΔ t f, hmem⟩⟫_ℝ =
        starPseudoEigval N n * Real.exp (-starPseudoEigval N n * t) *
          ⟪starPseudoDualFamily hD hDN hkM hΔ n, f⟫_ℝ := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ; let b := starStdModeBasis (by omega : 2 ≤ N)
  obtain ⟨R₀, hR₀⟩ := exists_isResolventAt_zero_starStdEq_one N D
  have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1
  let g := diagHilbertMap b (fun n ↦ -starPseudoEigval N n * Real.exp (-starPseudoEigval N n * t))
    ⟨t⁻¹, fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (starPseudoEigval_pos N n),
        abs_of_pos (Real.exp_pos _)]
      exact mul_exp_neg_mul_le_inv ht⟩ (Q.symm f)
  have hR0_eq : starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f) = R₀ g := by
    apply b.repr.injective; ext n
    rw [b.repr_apply_apply, b.repr_apply_apply, starPseudoRefHeatSemigroup, diagHilbertMap_inner,
      max_eq_left ht.le]
    obtain ⟨_, hres⟩ := inner_resolvent_eigenbasis b hsym hR₀ (starPseudoEigval N)
      (starStdModeBasis_mem_domain_and_eig (by omega : 2 ≤ N)) g n
    rw [hres, diagHilbertMap_inner, zero_sub]; field_simp [(starPseudoEigval_pos N n).ne']
  have hSmem : starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f) ∈
      (starStdEq1 N D).domain := hR0_eq ▸ hR₀.mem_domain g
  have hmem : starPseudoHeatSemigroup hD hDN hkM hΔ t f ∈ (starAltEqP N D kMinus).domain := by
    rw [starPseudoHeatSemigroup_apply]
    exact (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hSmem
  refine ⟨hmem, fun n ↦ ?_⟩
  have hA0 : starStdEq1 N D ⟨starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f),
      hSmem⟩ = -g := by
    have hsm := hR₀.smul_sub_apply g; rw [zero_smul, zero_sub] at hsm
    rw [show (⟨starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f), hSmem⟩ :
      (starStdEq1 N D).domain) = ⟨R₀ g, hR₀.mem_domain g⟩ from Subtype.ext hR0_eq]
    exact neg_eq_iff_eq_neg.mp hsm
  have hsub : (⟨starPseudoHeatSemigroup hD hDN hkM hΔ t f, hmem⟩ : (starAltEqP N D kMinus).domain) =
      ⟨Q (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f)),
        (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hSmem⟩ :=
    Subtype.ext (starPseudoHeatSemigroup_apply hD hDN hkM hΔ t f)
  have hAlt := starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨_, hSmem⟩
  rw [hA0, map_neg] at hAlt
  rw [hsub, hAlt, ← starPseudoDualFamily_eq_adjoint hD hDN hkM hΔ]; dsimp only [Q, b, g]
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe, diagHilbertMap_inner]; ring

theorem starPseudoHeatSemigroup_mem_domain {f : StarEqL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    (t : ℝ) :
    ∃ hmem : starPseudoHeatSemigroup hD hDN hkM hΔ t f ∈
        (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
          ⟨starPseudoHeatSemigroup hD hDN hkM hΔ t f, hmem⟩ =
        starPseudoHeatSemigroup hD hDN hkM hΔ t
          (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ⟨f, hf⟩) := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ
  have hqf : Q.symm f ∈ (starStdEq1 N D).domain := by
    rw [mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ, Q.apply_symm_apply]
    exact hf
  obtain ⟨hSmem, hScomm⟩ := refHeat_mem_domain_and_comm (by omega : 2 ≤ N) t hqf
  have hmem : starPseudoHeatSemigroup hD hDN hkM hΔ t f ∈ (starAltEqP N D kMinus).domain := by
    rw [starPseudoHeatSemigroup_apply]
    exact (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hSmem
  refine ⟨hmem, ?_⟩
  have hsub1 : (⟨starPseudoHeatSemigroup hD hDN hkM hΔ t f, hmem⟩ :
      (starAltEqP N D kMinus).domain) =
      ⟨Q (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f)),
        (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hSmem⟩ :=
    Subtype.ext (starPseudoHeatSemigroup_apply hD hDN hkM hΔ t f)
  have hsub2 : (⟨Q (Q.symm f), (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ
      (Q.symm f)).mp hqf⟩ : (starAltEqP N D kMinus).domain) = ⟨f, hf⟩ :=
    Subtype.ext (Q.apply_symm_apply f)
  have hQAf : Q.symm (starAltEqP N D kMinus ⟨f, hf⟩) = starStdEq1 N D ⟨Q.symm f, hqf⟩ := by
    have hI := starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨Q.symm f, hqf⟩
    rw [hsub2] at hI; rw [hI, Q.symm_apply_apply]
  rw [hsub1, starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨_, hSmem⟩,
    hScomm, starPseudoHeatSemigroup_apply, hQAf]

theorem continuousOn_starAltOperator_starPseudoHeatSemigroup {f : StarEqL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain) :
    ContinuousOn (fun t : ℝ ↦ if _ : 0 ≤ t then
      starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starPseudoHeatSemigroup hD hDN hkM hΔ t f,
          (starPseudoHeatSemigroup_mem_domain hD hDN hkM hΔ hf t).1⟩ else 0) (Ici 0) := by
  refine (continuousOn_starPseudoHeatSemigroup hD hDN hkM hΔ
    (starAltEqP N D kMinus ⟨f, hf⟩)).congr fun t ht ↦ ?_
  simp only [show 0 ≤ t from ht, ↓reduceDIte]
  exact (starPseudoHeatSemigroup_mem_domain hD hDN hkM hΔ hf t).2

theorem hasDerivWithinAt_starPseudoHeatSemigroup {f : StarEqL2 N}
    (hf : f ∈ (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ starPseudoHeatSemigroup hD hDN hkM hΔ t f)
      (-(starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starPseudoHeatSemigroup hD hDN hkM hΔ t₀ f,
          (starPseudoHeatSemigroup_mem_domain hD hDN hkM hΔ hf t₀).1⟩)) (Ici 0) t₀ := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ; let b := starStdModeBasis (by omega : 2 ≤ N)
  let eig := starPseudoEigval N
  have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1
  have hqf : Q.symm f ∈ (starStdEq1 N D).domain := by
    rw [mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ, Q.apply_symm_apply]
    exact hf
  have hcomm := refHeat_mem_domain_and_comm (by omega : 2 ≤ N) t₀ hqf
  have hy (n : ℕ) : ⟪b n, starStdEq1 N D ⟨Q.symm f, hqf⟩⟫_ℝ = eig n * ⟪b n, Q.symm f⟫_ℝ := by
    obtain ⟨hbn, hAb⟩ := starStdModeBasis_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) n
    rw [← hsym ⟨b n, hbn⟩ ⟨Q.symm f, hqf⟩, hAb, inner_smul_left, RCLike.conj_to_real]
  have hy' (n : ℕ) : ⟪b n, -starStdEq1 N D ⟨starPseudoRefHeatSemigroup (by omega : 2 ≤ N)
      t₀ (Q.symm f), hcomm.1⟩⟫_ℝ = (-eig n * Real.exp (-eig n * max t₀ 0)) * ⟪b n, Q.symm f⟫_ℝ := by
    rw [inner_neg_right, hcomm.2, starPseudoRefHeatSemigroup, diagHilbertMap_inner, hy n]; ring
  have hR_deriv : HasDerivWithinAt (fun r : ℝ ↦ starPseudoRefHeatSemigroup (by omega : 2 ≤ N) r
      (Q.symm f)) (-starStdEq1 N D ⟨starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t₀ (Q.symm f),
      hcomm.1⟩) (Ici 0) t₀ := by
    refine hasDerivWithinAt_diagHilbertMap b _ _ _ eig (Q.symm f) (starStdEq1 N D ⟨Q.symm f, hqf⟩)
      _ hy hy' (fun n ↦ ((((hasDerivAt_id t₀).const_mul (-eig n)).exp.congr_deriv
        (by simp [max_eq_left (ht₀ : 0 ≤ t₀)]; ring)).hasDerivWithinAt).congr_of_eventuallyEq_of_mem
        (eventuallyEq_nhdsWithin_of_eqOn fun r (hr : 0 ≤ r) ↦ by dsimp; rw [max_eq_left hr]) ht₀)
      (K := 2) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr n
    have hseq : slope (fun s ↦ Real.exp (-eig n * max s 0)) t₀ r =
        slope (fun s ↦ Real.exp (-eig n * s)) t₀ r := by
      simp only [slope_def_module, max_eq_left (ht₀ : 0 ≤ t₀), max_eq_left (hr.1 : 0 ≤ r)]
    obtain ⟨ξ, hξ, hξeq⟩ := exists_slope_exp_neg_mul (eig n) t₀ r hr.2
    have hξ0 : 0 ≤ ξ := le_trans (le_min ht₀ hr.1) hξ.1.le
    have heig0 : 0 ≤ eig n := (starPseudoEigval_pos N n).le
    have hbnd (s : ℝ) (hs : 0 ≤ s) : |-eig n * Real.exp (-eig n * s)| ≤ |eig n| := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg heig0]
      exact mul_le_of_le_one_right heig0 (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [hseq, hξeq, max_eq_left (ht₀ : 0 ≤ t₀), Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hbnd ξ hξ0, hbnd t₀ ht₀])
  have hd := ((Q : StarEqL2 N →L[ℝ] StarEqL2 N).hasFDerivAt.comp_hasDerivWithinAt t₀
    hR_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (starPseudoHeatSemigroup_apply hD hDN hkM hΔ s f).symm)
      (starPseudoHeatSemigroup_apply hD hDN hkM hΔ t₀ f).symm
  refine hd.congr_deriv ?_
  have hsub : (⟨starPseudoHeatSemigroup hD hDN hkM hΔ t₀ f,
      (starPseudoHeatSemigroup_mem_domain hD hDN hkM hΔ hf t₀).1⟩ :
      (starAltEqP N D kMinus).domain) =
      ⟨Q (starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t₀ (Q.symm f)),
        (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ _).mp hcomm.1⟩ :=
    Subtype.ext (starPseudoHeatSemigroup_apply hD hDN hkM hΔ t₀ f)
  simp only [ContinuousLinearEquiv.coe_coe, map_neg]
  rw [hsub, starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨_, hcomm.1⟩]

/-- Uniqueness for Remark `\label{evolsyst2_bis}`: any `C¹([0, ∞); StarEqL2 N)` solution taking
values in `D(Ã)` with `∂_t u + Ã u = 0` on `[0, ∞)` and `u(0) = f` equals `R(t) f`. -/
theorem eq_starPseudoHeatSemigroup_of_hasDerivWithinAt {f : StarEqL2 N} {u : ℝ → StarEqL2 N}
    (hdom : ∀ t ∈ Ici (0 : ℝ),
      u t ∈ (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    (hderiv : ∀ t (ht : t ∈ Ici (0 : ℝ)), HasDerivWithinAt u
      (-(starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ⟨u t, hdom t ht⟩))
      (Ici 0) t) (h0 : u 0 = f) :
    ∀ t ∈ Ici (0 : ℝ), u t = starPseudoHeatSemigroup hD hDN hkM hΔ t f := by
  let Q := starPseudoBasisEquiv hD hDN hkM hΔ; let b := starStdModeBasis (by omega : 2 ≤ N)
  let eig := starPseudoEigval N
  have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D 1
  let z : ℝ → StarEqL2 N := fun s ↦ Q.symm (u s)
  have hz_dom (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : z s ∈ (starStdEq1 N D).domain := by
    rw [mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ, Q.apply_symm_apply]
    exact hdom s hs
  intro t ht
  have hz_eq : z t = starPseudoRefHeatSemigroup (by omega : 2 ≤ N) t (Q.symm f) := by
    apply b.repr.injective; ext n
    rw [b.repr_apply_apply, b.repr_apply_apply, starPseudoRefHeatSemigroup, diagHilbertMap_inner,
      max_eq_left (ht : 0 ≤ t)]
    have hv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ ⟪b n, z r⟫_ℝ)
        (-eig n * ⟪b n, z s⟫_ℝ) (Ici 0) s := fun s hs ↦ by
      have hz_d : HasDerivWithinAt z (-(starStdEq1 N D ⟨z s, hz_dom s hs⟩)) (Ici 0) s := by
        refine ((Q.symm : StarEqL2 N →L[ℝ] StarEqL2 N).hasFDerivAt.comp_hasDerivWithinAt s
          (hderiv s hs)).congr_deriv ?_
        have hI := starAltOperator_starPseudoBasisEquiv hD hDN hkM hΔ ⟨z s, hz_dom s hs⟩
        rw [show (⟨Q (z s), (mem_domain_starStdOperator_iff_starPseudoBasisEquiv hD hDN hkM hΔ
          (z s)).mp (hz_dom s hs)⟩ : (starAltEqP N D kMinus).domain) = ⟨u s, hdom s hs⟩ from
          Subtype.ext (Q.apply_symm_apply (u s))] at hI
        change Q.symm (-(starAltEqP N D kMinus ⟨u s, hdom s hs⟩)) = _
        rw [map_neg, hI, Q.symm_apply_apply]
      obtain ⟨hbn, hAb⟩ := starStdModeBasis_mem_domain_and_eig (by omega : 2 ≤ N) (D := D) n
      have hA : ⟪b n, starStdEq1 N D ⟨z s, hz_dom s hs⟩⟫_ℝ = eig n * ⟪b n, z s⟫_ℝ := by
        rw [← hsym ⟨b n, hbn⟩ ⟨z s, hz_dom s hs⟩, hAb, inner_smul_left, RCLike.conj_to_real]
      exact ((innerSL ℝ (b n)).hasFDerivAt.comp_hasDerivWithinAt s hz_d).congr_deriv (by
        change ⟪b n, -(starStdEq1 N D ⟨z s, hz_dom s hs⟩)⟫_ℝ = _; rw [inner_neg_right, hA]; ring)
    simpa [z, h0] using eq_rexp_mul_of_deriv hv ht
  calc u t = Q (z t) := (Q.apply_symm_apply (u t)).symm
    _ = starPseudoHeatSemigroup hD hDN hkM hΔ t f := by rw [hz_eq]; rfl

end ParamHeat

end PseudoHeat

end Papers.arxiv_2407_06661
