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
public import Papers.arxiv_2407_06661.StarSpectralEquilateral
public import Papers.arxiv_2407_06661.StarSpectralPseudoEq
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Evolution Semigroups and Groups for Equilateral Star Networks

Formalization of Remarks `\label{evolsyst1}` (`L1066--1079`) and `\label{evolsyst1_bis}`
(`L1080--1095`) of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`) under standard Lean axioms for
`A` (`starStdOperator`) on equilateral star networks (`L j = 1`, `1 ≤ D < N`, `kMinus < 0`).
Errata formalized: L1084 writes `∂_t u + \widetilde A u = 0` instead of `∂_t u + A u = 0`, and
L1090--1093 omit the `n = 0` fundamental mode `ψ_fund`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Topology

private abbrev starStdEq (N D : ℕ) (kMinus : ℝ) : StarEqL2 N →ₗ.[ℝ] StarEqL2 N :=
  starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus

private abbrev starAltEq' (N D : ℕ) (kMinus : ℝ) : StarEqL2 N →ₗ.[ℝ] StarEqL2 N :=
  starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus

/-! ### 1. Complexified equilateral Hilbert basis, diagonal calculus, and resolvent commutation -/

section ComplexBasis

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

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)

/-- Complexified equilateral eigenbasis `(b_ℂ j)_{j : ℕ}` of `StarEqComplexL2 N`. -/
def starEqComplexHilbertBasis : HilbertBasis ℕ ℂ (StarEqComplexL2 N) :=
  complexifyHilbertBasis (starEquilateralHilbertBasis hD hDN hkM)

@[simp] theorem starEqComplexHilbertBasis_apply (j : ℕ) :
    starEqComplexHilbertBasis hD hDN hkM j =
      WithLp.toLp 2 (.ofReal (starEquilateralHilbertBasis hD hDN hkM j)) := by
  dsimp [starEqComplexHilbertBasis, complexifyHilbertBasis]
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Every `starEqComplexHilbertBasis hD hDN hkM j` lies in `D(A_ℂ)` with real eigenvalue
`starEquilateralEig hD hDN hkM j`. -/
theorem starEqComplexHilbertBasis_mem_domain_and_eig (j : ℕ) :
    ∃ hm : starEqComplexHilbertBasis hD hDN hkM j ∈
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨starEqComplexHilbertBasis hD hDN hkM j, hm⟩ =
        (starEquilateralEig hD hDN hkM j : ℂ) • starEqComplexHilbertBasis hD hDN hkM j := by
  obtain ⟨hm₀, hA₀⟩ := starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM j
  have hmem0 : WithLp.toLp 2 (.ofReal (starEquilateralHilbertBasis hD hDN hkM j)) ∈
      (starStdEq N D kMinus).complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, WithLp.ofLp_toLp, Complexification.ofReal_re,
      Complexification.ofReal_im]; exact ⟨hm₀, (starStdEq N D kMinus).domain.zero_mem⟩
  refine ⟨(starEqComplexHilbertBasis_apply hD hDN hkM j).symm ▸ hmem0, ?_⟩
  rw [show (⟨starEqComplexHilbertBasis hD hDN hkM j, _⟩ :
      (starStdEq N D kMinus).complexifyL2.domain) = ⟨_, hmem0⟩ from
      Subtype.ext (starEqComplexHilbertBasis_apply hD hDN hkM j),
    LinearPMap.complexifyL2_ofReal (starStdEq N D kMinus) ⟨_, hm₀⟩, hA₀,
    starEqComplexHilbertBasis_apply]
  exact WithLp.ofLp_injective 2 (Complexification.ext (by simp) (by simp))

end ComplexBasis

section DiagHilbertMap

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

/-- Bounded diagonal multiplier on a Hilbert space `H` with respect to an orthonormal basis `b`,
mapping each basis vector `b n` to `d n • b n`. -/
def diagHilbertMap (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) : H →L[𝕜] H :=
  have hmem (x : H) : Memℓp (fun n ↦ d n * b.repr x n) 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (tsum_diag_sq_le b d hd.choose_spec x).1)
  LinearMap.mkContinuous
    { toFun := fun x ↦ b.repr.symm (⟨fun n ↦ d n * b.repr x n, hmem x⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)
      map_add' := fun x y ↦ by rw [← map_add]; congr 1; exact Subtype.ext (funext fun n ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add])
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (funext fun n ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_smul]; ring) }
    (max 0 hd.choose) fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; refine le_of_pow_le_pow_left₀ two_ne_zero
        (by positivity) ?_
      have hts := b.tsum_norm_sq_inner (b.repr.symm ⟨fun n ↦ d n * b.repr x n, hmem x⟩)
      simp_rw [← b.repr_apply_apply, b.repr.apply_symm_apply] at hts
      exact hts.symm ▸ (tsum_diag_sq_le b d
        (fun n ↦ (hd.choose_spec n).trans (le_max_right 0 hd.choose)) x).2

theorem diagHilbertMap_repr (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    b.repr (diagHilbertMap b d hd x) n = d n * b.repr x n := by
  change b.repr (b.repr.symm (⟨fun k ↦ d k * b.repr x k, _⟩ : lp (fun _ : ℕ ↦ 𝕜) 2)) n = _
  rw [b.repr.apply_symm_apply]

theorem diagHilbertMap_inner (d : ℕ → 𝕜) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : H) (n : ℕ) :
    ⟪b n, diagHilbertMap b d hd x⟫_𝕜 = d n * ⟪b n, x⟫_𝕜 := by
  rw [← b.repr_apply_apply, diagHilbertMap_repr, b.repr_apply_apply]

theorem norm_diagHilbertMap_le (d : ℕ → 𝕜) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ n, ‖d n‖ ≤ M) (x : H) :
    ‖diagHilbertMap b d ⟨M, hbd⟩ x‖ ≤ M * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [← b.tsum_norm_sq_inner]; simp_rw [diagHilbertMap_inner, ← b.repr_apply_apply]
  exact (tsum_diag_sq_le b d hbd x).2

theorem continuousOn_diagHilbertMap (c : ℝ → ℕ → 𝕜) (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C)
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
    refine tendsto_tsum_of_dominated_convergence ((b.summable_norm_sq_inner x).mul_left
      ((2 * M) ^ 2)) (fun n ↦ by
        simpa using ((((hcont n t₀ ht₀).tendsto.sub
          (tendsto_const_nhds (x := c t₀ n))).mul_const ⟪b n, x⟫_𝕜).norm.pow 2)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr n
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (by linarith [hbd r hr n, hbd t₀ ht₀ n])) 2) (sq_nonneg _)
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

theorem hasDerivWithinAt_diagHilbertMap [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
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
        ≤ (K * |w n|) ^ 2 * ‖⟪b n, x⟫_𝕜‖ ^ 2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hr n) 2) (sq_nonneg _)
      _ = K ^ 2 * ‖⟪b n, y⟫_𝕜‖ ^ 2 := by rw [mul_pow, mul_assoc, ← mul_pow, hw]
  simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hsq0).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

theorem inner_resolvent_eigenbasis {A : H →ₗ.[𝕜] H}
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

theorem diagHilbertMap_mem_domain_and_comm_of_isResolventAt {A : H →ₗ.[𝕜] H}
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
  have hmem : T w.1 ∈ A.domain := hTw ▸ hR.mem_domain (T y); refine ⟨hmem, ?_⟩
  have hsmul := hR.smul_sub_apply (T y)
  rw [← show (⟨T w.1, hmem⟩ : A.domain) = ⟨R (T y), hR.mem_domain (T y)⟩ from Subtype.ext hTw,
    ← hTw, show T y = μ • T w.1 - T (A w) by simp [y, map_sub, map_smul]] at hsmul
  calc A ⟨T w.1, hmem⟩ = μ • T w.1 - (μ • T w.1 - A ⟨T w.1, hmem⟩) := by abel
    _ = μ • T w.1 - (μ • T w.1 - T (A w)) := by rw [hsmul]
    _ = T (A w) := by abel

end PolyDiag

section PublicDiag

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Bounded diagonal multiplier operator `f ↦ ∑' n, (d n * ⟪b n, f⟫_ℂ) • b n`. -/
def diagHilbertMapℂ (b : HilbertBasis ℕ ℂ G) (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) :
    G →L[ℂ] G := diagHilbertMap b d hd

@[simp] theorem diagHilbertMapℂ_repr (b : HilbertBasis ℕ ℂ G) (d : ℕ → ℂ)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : G) (n : ℕ) :
    b.repr (diagHilbertMapℂ b d hd x) n = d n * b.repr x n := diagHilbertMap_repr b d hd x n

@[simp] theorem diagHilbertMapℂ_inner (b : HilbertBasis ℕ ℂ G) (d : ℕ → ℂ)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (x : G) (n : ℕ) :
    ⟪b n, diagHilbertMapℂ b d hd x⟫_ℂ = d n * ⟪b n, x⟫_ℂ := diagHilbertMap_inner b d hd x n

theorem norm_diagHilbertMapℂ_eq_of_norm_eq_one (b : HilbertBasis ℕ ℂ G) (d : ℕ → ℂ)
    (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C) (hd1 : ∀ n, ‖d n‖ = 1) (x : G) :
    ‖diagHilbertMapℂ b d hd x‖ = ‖x‖ := by
  have hsq : ‖diagHilbertMapℂ b d hd x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [diagHilbertMapℂ, ← b.tsum_norm_sq_inner, ← b.tsum_norm_sq_inner x]
    simp_rw [diagHilbertMap_inner, norm_mul, hd1, one_mul]
  nlinarith [norm_nonneg (diagHilbertMapℂ b d hd x), norm_nonneg x]

theorem continuousOn_diagHilbertMapℂ (b : HilbertBasis ℕ ℂ G) (c : ℝ → ℕ → ℂ)
    (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C) {D : Set ℝ} (hcont : ∀ n, ContinuousOn (fun r ↦ c r n) D)
    {M : ℝ} (hbd : ∀ r ∈ D, ∀ n, ‖c r n‖ ≤ M) (x : G) :
    ContinuousOn (fun r ↦ diagHilbertMapℂ b (c r) (hc r) x) D :=
  continuousOn_diagHilbertMap b c hc hcont hbd x

theorem hasDerivWithinAt_diagHilbertMapℂ (b : HilbertBasis ℕ ℂ G) (c : ℝ → ℕ → ℂ)
    (hc : ∀ r, ∃ C : ℝ, ∀ n, ‖c r n‖ ≤ C) (c' : ℕ → ℂ) {D : Set ℝ} {t₀ : ℝ} (w : ℕ → ℝ)
    (x y y' : G) (hy : ∀ n, ⟪b n, y⟫_ℂ = ((w n : ℝ) : ℂ) * ⟪b n, x⟫_ℂ)
    (hy' : ∀ n, ⟪b n, y'⟫_ℂ = c' n * ⟪b n, x⟫_ℂ)
    (hderiv : ∀ n, HasDerivWithinAt (fun r ↦ c r n) (c' n) D t₀) {K : ℝ}
    (hslope : ∀ᶠ r in nhdsWithin t₀ (D \ {t₀}), ∀ n,
      ‖slope (fun s ↦ c s n) t₀ r - c' n‖ ≤ K * |w n|) :
    HasDerivWithinAt (fun r ↦ diagHilbertMapℂ b (c r) (hc r) x) y' D t₀ :=
  hasDerivWithinAt_diagHilbertMap b c hc c' w x y y' hy hy' hderiv hslope

end PublicDiag

/-- Any bounded multiplier `diagHilbertMapℂ` in `starEqComplexHilbertBasis` preserves `D(A_ℂ)`
and commutes with `A_ℂ := (starStdOperator ...).complexifyL2`. -/
theorem diagHilbertMapℂ_mem_domain_and_comm_starStdOperator {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N)
    {kMinus : ℝ} (hkM : kMinus < 0) (d : ℕ → ℂ) (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C)
    (w : (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain)
    : ∃ hmem : diagHilbertMapℂ (starEqComplexHilbertBasis hD hDN hkM) d hd w.1 ∈
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨diagHilbertMapℂ (starEqComplexHilbertBasis hD hDN hkM) d hd w.1, hmem⟩ =
        diagHilbertMapℂ (starEqComplexHilbertBasis hD hDN hkM) d hd
          ((starStdOperator (equilateralLen N)
            (equilateralLen_pos N) D kMinus).complexifyL2 w) := by
  obtain ⟨μ, R, hR, -⟩ := exists_isResolventAt_isCompactOperator_starStdOperator
    (Nat.le_trans hD hDN.le) (equilateralLen N) (equilateralLen_pos N) D hkM
  exact diagHilbertMap_mem_domain_and_comm_of_isResolventAt (starEqComplexHilbertBasis hD hDN hkM)
    (isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N)
      D kMinus).complexifyL2 (isResolventAt_complexifyL2 hR)
    (fun n ↦ (starEquilateralEig hD hDN hkM n : ℂ))
    (starEqComplexHilbertBasis_mem_domain_and_eig hD hDN hkM) d hd w

end DiagHilbertMap

/-! ### 2. Remark `\label{evolsyst1}` (`\eqref{system}`): Schrödinger unitary group -/

section SchrodingerGroup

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
  calc u t = Complex.exp (c * t) * (Complex.exp (-c * t) * u t) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (c * t) * u 0 := by rw [h0]

private lemma inner_starStdEqℂ_basis {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ}
    (hkM : kMinus < 0) {w : StarEqComplexL2 N}
    (hw : w ∈ (starStdEq N D kMinus).complexifyL2.domain) (n : ℕ) :
    ⟪starEqComplexHilbertBasis hD hDN hkM n, (starStdEq N D kMinus).complexifyL2 ⟨w, hw⟩⟫_ℂ =
      (starEquilateralEig hD hDN hkM n : ℂ) * ⟪starEqComplexHilbertBasis hD hDN hkM n, w⟫_ℂ := by
  obtain ⟨hbn, hAb⟩ := starEqComplexHilbertBasis_mem_domain_and_eig hD hDN hkM n
  have hsym := (isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N)
    D kMinus).complexifyL2
  rw [← hsym ⟨_, hbn⟩ ⟨w, hw⟩, hAb, inner_smul_left, Complex.conj_ofReal]

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)

/-- Unitary Schrödinger evolution group `S(t) = exp(-i t A)` (`t : ℝ`) on `StarEqComplexL2 N`. -/
def starEqSchrodingerGroup (t : ℝ) : StarEqComplexL2 N →L[ℂ] StarEqComplexL2 N :=
  diagHilbertMapℂ (starEqComplexHilbertBasis hD hDN hkM)
    (fun n ↦ Complex.exp (-Complex.I * (starEquilateralEig hD hDN hkM n : ℂ) * (t : ℂ)))
    ⟨1, fun n ↦ (norm_exp_neg_I_real_mul (starEquilateralEig hD hDN hkM n) t).le⟩

theorem starEqSchrodingerGroup_zero :
    starEqSchrodingerGroup hD hDN hkM 0 = ContinuousLinearMap.id ℂ (StarEqComplexL2 N) := by
  ext1 x; apply (starEqComplexHilbertBasis hD hDN hkM).repr.injective; ext n
  simp [starEqSchrodingerGroup, diagHilbertMapℂ_repr]

theorem starEqSchrodingerGroup_add (t₁ t₂ : ℝ) :
    starEqSchrodingerGroup hD hDN hkM (t₁ + t₂) =
      (starEqSchrodingerGroup hD hDN hkM t₁).comp (starEqSchrodingerGroup hD hDN hkM t₂) := by
  ext1 x; apply (starEqComplexHilbertBasis hD hDN hkM).repr.injective; ext n
  simp only [starEqSchrodingerGroup, ContinuousLinearMap.comp_apply, diagHilbertMapℂ_repr,
    ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem norm_starEqSchrodingerGroup (t : ℝ) (f : StarEqComplexL2 N) :
    ‖starEqSchrodingerGroup hD hDN hkM t f‖ = ‖f‖ :=
  norm_diagHilbertMapℂ_eq_of_norm_eq_one (starEqComplexHilbertBasis hD hDN hkM) _ _
    (fun _ ↦ norm_exp_neg_I_real_mul _ t) f

theorem continuous_starEqSchrodingerGroup (f : StarEqComplexL2 N) :
    Continuous (fun t : ℝ ↦ starEqSchrodingerGroup hD hDN hkM t f) := by
  rw [← continuousOn_univ]
  exact continuousOn_diagHilbertMapℂ (starEqComplexHilbertBasis hD hDN hkM) _ _
    (fun n ↦ (by fun_prop : Continuous fun r : ℝ ↦
      Complex.exp (-Complex.I * (starEquilateralEig hD hDN hkM n : ℂ) * (r : ℂ))).continuousOn)
    (fun r _ n ↦ (norm_exp_neg_I_real_mul _ r).le) f

theorem hasSum_starEqSchrodingerGroup (t : ℝ) (f : StarEqComplexL2 N) :
    HasSum (fun n : ℕ ↦ (Complex.exp (-Complex.I * (starEquilateralEig hD hDN hkM n : ℂ) *
        (t : ℂ)) * ⟪starEqComplexHilbertBasis hD hDN hkM n, f⟫_ℂ) •
      starEqComplexHilbertBasis hD hDN hkM n) (starEqSchrodingerGroup hD hDN hkM t f) := by
  let b := starEqComplexHilbertBasis hD hDN hkM
  refine (b.hasSum_repr (starEqSchrodingerGroup hD hDN hkM t f)).congr_fun fun n ↦ ?_
  rw [b.repr_apply_apply, starEqSchrodingerGroup, diagHilbertMapℂ_inner]

theorem starEqSchrodingerGroup_mem_domain {f : StarEqComplexL2 N}
    (hf : f ∈ (starStdOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    ∃ hmem : starEqSchrodingerGroup hD hDN hkM t f ∈
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain,
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
          ⟨starEqSchrodingerGroup hD hDN hkM t f, hmem⟩ =
        starEqSchrodingerGroup hD hDN hkM t
          ((starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
            ⟨f, hf⟩) :=
  diagHilbertMapℂ_mem_domain_and_comm_starStdOperator hD hDN hkM _ _ ⟨f, hf⟩

theorem continuous_starStdOperator_complexify_starEqSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starStdOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) :
    Continuous (fun t : ℝ ↦
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨starEqSchrodingerGroup hD hDN hkM t f,
          (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).1⟩) := by
  rw [show (fun t : ℝ ↦ (starStdEq N D kMinus).complexifyL2 ⟨starEqSchrodingerGroup hD hDN hkM
      t f, (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).1⟩) = fun t : ℝ ↦
      starEqSchrodingerGroup hD hDN hkM t ((starStdEq N D kMinus).complexifyL2 ⟨f, hf⟩) from
    funext fun t ↦ (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).2]
  exact continuous_starEqSchrodingerGroup hD hDN hkM _

/-- For `f ∈ D(A_ℂ)`, `t ↦ S(t) f` is `C¹` on `ℝ` with `∂_t S(t) f = -i A_ℂ S(t) f`. -/
theorem hasDerivAt_starEqSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starStdOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ starEqSchrodingerGroup hD hDN hkM s f)
      (-Complex.I • (starStdOperator (equilateralLen N)
        (equilateralLen_pos N) D kMinus).complexifyL2 ⟨starEqSchrodingerGroup hD hDN hkM t f,
          (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).1⟩) t := by
  let b := starEqComplexHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  let Aℂ := (starStdEq N D kMinus).complexifyL2
  have hy (n : ℕ) : ⟪b n, Aℂ ⟨f, hf⟩⟫_ℂ = ((eig n : ℝ) : ℂ) * ⟪b n, f⟫_ℂ :=
    inner_starStdEqℂ_basis hD hDN hkM hf n
  have hy' (n : ℕ) : ⟪b n, -Complex.I • Aℂ ⟨starEqSchrodingerGroup hD hDN hkM t f,
      (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).1⟩⟫_ℂ =
      (-Complex.I * (eig n : ℂ) * Complex.exp (-Complex.I * (eig n : ℂ) * (t : ℂ))) *
        ⟪b n, f⟫_ℂ := by
    rw [(starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).2, inner_smul_right,
      starEqSchrodingerGroup, diagHilbertMapℂ_inner, hy n]; ring
  rw [← hasDerivWithinAt_univ]
  refine hasDerivWithinAt_diagHilbertMapℂ b _ _ _ eig f (Aℂ ⟨f, hf⟩) _ hy hy'
    (fun n ↦ (hasDerivAt_complex_exp_neg_I_real_mul (eig n) t).hasDerivWithinAt) (K := 2) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr n
  exact norm_slope_exp_neg_I_sub_le (eig n) t r hr.2

/-- Equivalent Schrödinger equation `i ∂_t (S(t) f) = A_ℂ S(t) f` for `f ∈ D(A_ℂ)`. -/
theorem I_smul_deriv_starEqSchrodingerGroup {f : StarEqComplexL2 N}
    (hf : f ∈ (starStdOperator (equilateralLen N)
      (equilateralLen_pos N) D kMinus).complexifyL2.domain) (t : ℝ) :
    Complex.I • deriv (fun s : ℝ ↦ starEqSchrodingerGroup hD hDN hkM s f) t =
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨starEqSchrodingerGroup hD hDN hkM t f,
          (starEqSchrodingerGroup_mem_domain hD hDN hkM hf t).1⟩ := by
  rw [(hasDerivAt_starEqSchrodingerGroup hD hDN hkM hf t).deriv, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

/-- Uniqueness for Remark `\label{evolsyst1}`: any `C¹([0, ∞); L²(𝒮, ℂ))` solution taking values
in `D(A_ℂ)` with `∂_t φ = -i A_ℂ φ` on `[0, ∞)` and `φ(0) = f` coincides with `S(t) f`. -/
theorem eq_starEqSchrodingerGroup_of_hasDerivWithinAt {f : StarEqComplexL2 N}
    {φ : ℝ → StarEqComplexL2 N}
    (hdom : ∀ t ∈ Ici (0 : ℝ), φ t ∈
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2.domain)
    (hderiv : ∀ t (ht : t ∈ Ici (0 : ℝ)), HasDerivWithinAt φ (-Complex.I •
      (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).complexifyL2
        ⟨φ t, hdom t ht⟩) (Ici 0) t) (h0 : φ 0 = f) :
    ∀ t ∈ Ici (0 : ℝ), φ t = starEqSchrodingerGroup hD hDN hkM t f := by
  let b := starEqComplexHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  intro t ht; apply b.repr.injective; ext n
  rw [b.repr_apply_apply, b.repr_apply_apply, starEqSchrodingerGroup, diagHilbertMapℂ_inner]
  have hu : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ ⟪b n, φ r⟫_ℂ)
      ((-Complex.I * (eig n : ℂ)) * ⟪b n, φ s⟫_ℂ) (Ici 0) s := fun s hs ↦
    (((innerSL ℂ (b n)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hderiv s hs)).congr_deriv (by
        change ⟪b n, -Complex.I • (starStdEq N D kMinus).complexifyL2 ⟨φ s, hdom s hs⟩⟫_ℂ = _
        rw [inner_smul_right, inner_starStdEqℂ_basis hD hDN hkM (hdom s hs) n]; ring)
  simpa [h0, mul_assoc] using eq_cexp_mul_of_deriv hu ht

end SchrodingerGroup

/-! ### 3. Remark `\label{evolsyst1_bis}` (`\eqref{system_heat_half}`): Repaired Heat Evolution -/

section HeatEvolution

private lemma tsum_sum_five {α β γ δ E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : α ⊕ β ⊕ γ ⊕ δ ⊕ Unit → E) (hg : Summable g) :
    ∑' x, g x = (∑' a, g (.inl a)) + (∑' b, g (.inr (.inl b))) +
      (∑' c, g (.inr (.inr (.inl c)))) + (∑' d, g (.inr (.inr (.inr (.inl d))))) +
      g (.inr (.inr (.inr (.inr ())))) := by
  have s2 : Summable (fun x ↦ g (.inr x)) := hg.comp_injective Sum.inr_injective
  have s3 : Summable (fun x ↦ g (.inr (.inr x))) := s2.comp_injective Sum.inr_injective
  have s4 : Summable (fun x ↦ g (.inr (.inr (.inr x)))) := s3.comp_injective Sum.inr_injective
  have s5 : Summable (fun i : Unit ↦ g (.inr (.inr (.inr (.inr i))))) :=
    s4.comp_injective Sum.inr_injective
  have h5 : ∑' i : Unit, g (.inr (.inr (.inr (.inr i)))) = g (.inr (.inr (.inr (.inr ())))) := by
    rw [tsum_fintype, Fintype.sum_unique]
  rw [(hg.comp_injective Sum.inl_injective).tsum_sum s2,
    (s2.comp_injective Sum.inl_injective).tsum_sum s3,
    (s3.comp_injective Sum.inl_injective).tsum_sum s4,
    (s4.comp_injective Sum.inl_injective).tsum_sum s5, h5]
  simp only [← add_assoc]

private lemma exp_neg_mul_le_cutoff_sum (eig : ℕ → ℝ) (K : ℕ) {T s : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T) {j : ℕ} (hj : j < K ∨ 0 ≤ eig j) :
    Real.exp (-eig j * s) ≤ 1 + ∑ i ∈ Finset.range K, Real.exp (|eig i| * T) := by
  have hs_nn : 0 ≤ ∑ i ∈ Finset.range K, Real.exp (|eig i| * T) :=
    Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  rcases hj with hjK | hnn
  · have hexp := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (neg_le_abs (eig j)) hs0).trans
      (mul_le_mul_of_nonneg_left hsT (abs_nonneg (eig j))))
    have hsum := Finset.single_le_sum (f := fun i ↦ Real.exp (|eig i| * T))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_range.2 hjK); linarith
  · have hexp : Real.exp (-eig j * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith); linarith

private lemma mul_exp_neg_mul_le_inv {x t : ℝ} (ht : 0 < t) : x * Real.exp (-x * t) ≤ t⁻¹ := by
  have h1 : x * t ≤ Real.exp (x * t) := by linarith [Real.add_one_le_exp (x * t)]
  have h2 : x * t * Real.exp (-x * t) ≤ 1 := (mul_le_mul_of_nonneg_right h1
    (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add, show x * t + -x * t = 0 by ring, Real.exp_zero])
  rw [← mul_one (t⁻¹), le_inv_mul_iff₀ ht]; linarith

private lemma exists_slope_exp_neg_mul (a t₀ r : ℝ) (hr : r ≠ t₀) :
    ∃ ξ ∈ Ioo (min t₀ r) (max t₀ r),
      slope (fun s : ℝ ↦ Real.exp (-a * s)) t₀ r = -a * Real.exp (-a * ξ) := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * s)) s :=
    (((hasDerivAt_id' s).const_mul (-a)).exp).congr_deriv (by ring)
  rcases lt_or_gt_of_ne hr with hrt | htr
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope _ _ hrt (by fun_prop) fun s _ ↦ hd s
    exact ⟨ξ, by simpa [min_eq_right hrt.le, max_eq_left hrt.le] using hξ,
      by rw [slope_comm, slope_def_field]; exact hξeq.symm⟩
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope _ _ htr (by fun_prop) fun s _ ↦ hd s
    exact ⟨ξ, by simpa [min_eq_left htr.le, max_eq_right htr.le] using hξ,
      by rw [slope_def_field]; exact hξeq.symm⟩

private lemma eq_rexp_mul_of_deriv {v : ℝ → ℝ} {c : ℝ}
    (hv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (c * v s) (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : v t = Real.exp (c * t) * v 0 := by
  have hg : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-c * r) * v r) 0 (Ici 0) s := fun s hs ↦ by
    have he : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * s)) (Ici 0)
        s := (((hasDerivAt_id' s).const_mul (-c)).exp.congr_deriv (by ring)).hasDerivWithinAt
    exact (he.mul (hv s hs)).congr_deriv (by ring)
  have h0 := is_const_of_hasDerivWithinAt_Ici_zero hg t ht; simp only [mul_zero, Real.exp_zero,
    one_mul] at h0
  calc v t = Real.exp (c * t) * (Real.exp (-c * t) * v t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (c * t) * v 0 := by rw [h0]

section ParamHeat

variable {N D : ℕ} (hD : 1 ≤ D) (hDN : D < N) {kMinus : ℝ} (hkM : kMinus < 0)

/-- Repaired dense spectral subspace for `\eqref{system_heat_half}`: vectors in `StarEqL2 N` whose
projections onto all negative-eigenvalue modes (including `n = 0` when `D / (N - D) < |kMinus|`)
vanish above some basis cutoff `K : ℕ`. -/
def starEqHeatSubspace : Submodule ℝ (StarEqL2 N) where
  carrier := {u | ∃ K : ℕ, ∀ j : ℕ, K ≤ j → starEquilateralEig hD hDN hkM j < 0 →
    ⟪starEquilateralHilbertBasis hD hDN hkM j, u⟫_ℝ = 0}
  zero_mem' := ⟨0, fun _ _ _ ↦ inner_zero_right _⟩
  add_mem' {u v} := fun ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ ↦ ⟨max K₁ K₂, fun j hj hlam ↦ by
    rw [inner_add_right, h₁ j (le_trans (le_max_left _ _) hj) hlam,
      h₂ j (le_trans (le_max_right _ _) hj) hlam, add_zero]⟩
  smul_mem' c {u} := fun ⟨K, h⟩ ↦ ⟨K, fun j hj hlam ↦ by
    rw [inner_smul_right, h j hj hlam, mul_zero]⟩

/-- The repaired spectral heat subspace `starEqHeatSubspace` is dense in `StarEqL2 N`. -/
theorem dense_starEqHeatSubspace : Dense (starEqHeatSubspace hD hDN hkM : Set (StarEqL2 N)) := by
  let b := starEquilateralHilbertBasis hD hDN hkM
  have hle : Submodule.span ℝ (Set.range b) ≤ starEqHeatSubspace hD hDN hkM := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, fun j hj _ ↦ b.orthonormal.2 (by omega)⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact top_le_iff.1 (b.dense_span.symm.le.trans (Submodule.topologicalClosure_mono hle))

/-- Repaired spectral heat evolution `u(t) = ∑' j, exp(-λ_j t) ⟪b j, f⟫ b j` for `A`. -/
def starEqHeatEvolution (f : StarEqL2 N) (t : ℝ) : StarEqL2 N :=
  ∑' j : ℕ, (Real.exp (-starEquilateralEig hD hDN hkM j * t) *
    ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ) • starEquilateralHilbertBasis hD hDN hkM j

private noncomputable def heatCutoffMultiplier (K : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  if j < K ∨ 0 ≤ starEquilateralEig hD hDN hkM j then
    Real.exp (-starEquilateralEig hD hDN hkM j * t) else 0

private lemma heatCutoffMultiplier_bound (K : ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ j : ℕ,
      ‖heatCutoffMultiplier hD hDN hkM K t j‖ ≤ M := by
  let eig := starEquilateralEig hD hDN hkM
  refine ⟨1 + ∑ i ∈ Finset.range K, Real.exp (|eig i| * T), by positivity, fun t ht j ↦ ?_⟩
  rw [heatCutoffMultiplier]; split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_mul_le_cutoff_sum eig K ht.1 ht.2 h
  · rw [norm_zero]; positivity

private lemma heatCutoffMultiplier_bdd (K : ℕ) (r : ℝ) :
    ∃ C : ℝ, ∀ n, ‖heatCutoffMultiplier hD hDN hkM K (max r 0) n‖ ≤ C :=
  let ⟨M, _, hM⟩ := heatCutoffMultiplier_bound hD hDN hkM K (max r 0)
  ⟨M, fun j ↦ hM (max r 0) ⟨le_max_right r 0, le_rfl⟩ j⟩

private lemma inner_starStdEq_basis {f : StarEqL2 N}
    (hfA : f ∈ (starStdEq N D kMinus).domain) (j : ℕ) :
    ⟪starEquilateralHilbertBasis hD hDN hkM j, starStdEq N D kMinus ⟨f, hfA⟩⟫_ℝ =
      starEquilateralEig hD hDN hkM j * ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ := by
  have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
  obtain ⟨hbn, hAb⟩ := starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM j
  rw [← hsym ⟨_, hbn⟩ ⟨f, hfA⟩, hAb, inner_smul_left, RCLike.conj_to_real]

private lemma starEqHeatEvolution_eq_diagHilbertMap {f : StarEqL2 N} {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → starEquilateralEig hD hDN hkM j < 0 →
      ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ = 0) {t : ℝ} (ht : 0 ≤ t) :
    starEqHeatEvolution hD hDN hkM f t =
      diagHilbertMap (starEquilateralHilbertBasis hD hDN hkM)
        (heatCutoffMultiplier hD hDN hkM K (max t 0))
        (heatCutoffMultiplier_bdd hD hDN hkM K t) f ∧
      HasSum (fun j : ℕ ↦ (Real.exp (-starEquilateralEig hD hDN hkM j * t) *
        ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ) • starEquilateralHilbertBasis hD hDN hkM j)
        (starEqHeatEvolution hD hDN hkM f t) := by
  let b := starEquilateralHilbertBasis hD hDN hkM
  have hs := b.hasSum_repr (diagHilbertMap b (heatCutoffMultiplier hD hDN hkM K (max t 0))
    (heatCutoffMultiplier_bdd hD hDN hkM K t) f)
  have hcongr : (fun j : ℕ ↦ b.repr (diagHilbertMap b
      (heatCutoffMultiplier hD hDN hkM K (max t 0))
      (heatCutoffMultiplier_bdd hD hDN hkM K t) f) j • b j) =
      fun j : ℕ ↦ (Real.exp (-starEquilateralEig hD hDN hkM j * t) * ⟪b j, f⟫_ℝ) • b j := by
    ext j; rw [b.repr_apply_apply, diagHilbertMap_inner]; dsimp [heatCutoffMultiplier]
    rw [max_eq_left ht]; split_ifs with h
    · rfl
    · push Not at h; rw [hK j h.1 h.2, zero_mul, mul_zero]
  rw [hcongr] at hs; refine ⟨hs.tsum_eq, ?_⟩; rw [starEqHeatEvolution, hs.tsum_eq]; exact hs

theorem hasSum_starEqHeatEvolution {f : StarEqL2 N} (hf : f ∈ starEqHeatSubspace hD hDN hkM)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ (Real.exp (-starEquilateralEig hD hDN hkM j * t) *
      ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ) • starEquilateralHilbertBasis hD hDN hkM j)
      (starEqHeatEvolution hD hDN hkM f t) :=
  (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hf.choose_spec ht).2

theorem starEqHeatEvolution_zero {f : StarEqL2 N} (hf : f ∈ starEqHeatSubspace hD hDN hkM) :
    starEqHeatEvolution hD hDN hkM f 0 = f :=
  (hasSum_starEqHeatEvolution hD hDN hkM hf le_rfl).unique <| by
    simpa [(starEquilateralHilbertBasis hD hDN hkM).repr_apply_apply] using
      (starEquilateralHilbertBasis hD hDN hkM).hasSum_repr f

private lemma starEquilateralEig_eq (j : ℕ) :
    starEquilateralEig hD hDN hkM j =
      starEquilateralModeEig hD hDN hkM ((starEquilateralIdxEquiv N D).symm j) := by
  obtain ⟨hm1, hA1⟩ := starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM j
  obtain ⟨hnorm, hm2, hA2⟩ := starEquilateralModeFamily_mem_domain_and_eig hD hDN hkM
    ((starEquilateralIdxEquiv N D).symm j)
  have hb := starEquilateralHilbertBasis_apply hD hDN hkM j
  have heq := congrArg
    (fun x : (starStdEq N D kMinus).domain ↦ (starStdEq N D kMinus x : StarEqL2 N))
    (Subtype.ext hb : (⟨_, hm1⟩ : (starStdEq N D kMinus).domain) = ⟨_, hm2⟩)
  rw [hA1, hA2, hb] at heq
  have hsub : (starEquilateralEig hD hDN hkM j -
      starEquilateralModeEig hD hDN hkM ((starEquilateralIdxEquiv N D).symm j)) •
      starEquilateralModeFamily hD hDN hkM ((starEquilateralIdxEquiv N D).symm j) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right
    (norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)))

/-- Explicit 5-family `HasSum` decomposition (`φ^{r,n}`, `ρ^{r,n}`, `φ^{2n}`, `φ^{2n+1}`,
`ψ_fund`) of the repaired heat evolution for `f ∈ starEqHeatSubspace` and `0 ≤ t`. -/
theorem hasSum_starEqHeatEvolution_five_families {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM) {t : ℝ} (ht : 0 ≤ t) :
    let term : StarEquilateralIdx N D → StarEqL2 N := fun i ↦
      (Real.exp (-starEquilateralModeEig hD hDN hkM i * t) *
        ⟪starEquilateralModeFamily hD hDN hkM i, f⟫_ℝ) • starEquilateralModeFamily hD hDN hkM i
    HasSum term (starEqHeatEvolution hD hDN hkM f t) ∧
      (∃ K : ℕ, ∀ i : StarEquilateralIdx N D, K ≤ starEquilateralIdxEquiv N D i →
        starEquilateralModeEig hD hDN hkM i < 0 →
        ⟪starEquilateralModeFamily hD hDN hkM i, f⟫_ℝ = 0) ∧
      starEqHeatEvolution hD hDN hkM f t =
        (∑' p : Fin (Module.finrank ℝ (posZeroSumSubspace N D)) × ℕ, term (Sum.inl p)) +
        (∑' p : Fin (Module.finrank ℝ (negZeroSumSubspace N D)) × ℕ, term (Sum.inr (Sum.inl p))) +
        (∑' n : ℕ+, term (Sum.inr (Sum.inr (Sum.inl n)))) +
        (∑' n : ℕ+, term (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))) +
        term (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  intro term; obtain ⟨K, hK⟩ := hf; have hsN := hasSum_starEqHeatEvolution hD hDN hkM ⟨K, hK⟩ ht
  have heq_idx : (fun j : ℕ ↦ (Real.exp (-starEquilateralEig hD hDN hkM j * t) *
      ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ) •
        starEquilateralHilbertBasis hD hDN hkM j) = term ∘ (starEquilateralIdxEquiv N D).symm := by
    ext1 j; simp only [Function.comp_apply, term, starEquilateralHilbertBasis_apply,
      starEquilateralEig_eq]
  rw [heq_idx, Equiv.hasSum_iff] at hsN
  refine ⟨hsN, ⟨K, fun i hi hneg ↦ ?_⟩, hsN.tsum_eq.symm.trans (tsum_sum_five term hsN.summable)⟩
  rw [show starEquilateralModeFamily hD hDN hkM i =
      starEquilateralHilbertBasis hD hDN hkM (starEquilateralIdxEquiv N D i) by
    rw [starEquilateralHilbertBasis_apply, (starEquilateralIdxEquiv N D).symm_apply_apply]]
  exact hK _ hi ((by rw [starEquilateralEig_eq, (starEquilateralIdxEquiv N D).symm_apply_apply] :
    starEquilateralModeEig hD hDN hkM i =
      starEquilateralEig hD hDN hkM (starEquilateralIdxEquiv N D i)) ▸ hneg)

theorem continuousOn_starEqHeatEvolution {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM) :
    ContinuousOn (starEqHeatEvolution hD hDN hkM f) (Ici 0) := by
  obtain ⟨K, hK⟩ := hf; let b := starEquilateralHilbertBasis hD hDN hkM
  let eig := starEquilateralEig hD hDN hkM; intro t₀ ht₀; have ht₀' : 0 ≤ t₀ := ht₀
  obtain ⟨M, _, hM⟩ := heatCutoffMultiplier_bound hD hDN hkM K (t₀ + 1)
  have hcont_diag : ContinuousOn (fun r : ℝ ↦ diagHilbertMap b
      (heatCutoffMultiplier hD hDN hkM K (max r 0))
      (heatCutoffMultiplier_bdd hD hDN hkM K r) f) (Icc 0 (t₀ + 1)) :=
    continuousOn_diagHilbertMap b _ _ (fun j ↦ by
      dsimp [heatCutoffMultiplier]; split_ifs
      · exact (by fun_prop : Continuous fun r : ℝ ↦ Real.exp (-eig j * max r 0)).continuousOn
      · exact continuousOn_const) (M := M) (fun r hr j ↦ by
        simpa [max_eq_left hr.1] using hM r hr j) f
  have hcongr : EqOn (fun r : ℝ ↦ diagHilbertMap b (heatCutoffMultiplier hD hDN hkM K (max r 0))
      (heatCutoffMultiplier_bdd hD hDN hkM K r) f) (starEqHeatEvolution hD hDN hkM f)
      (Ico 0 (t₀ + 1)) := fun r hr ↦
    (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK hr.1).1.symm
  exact (((hcont_diag.mono Ico_subset_Icc_self) t₀ ⟨ht₀', by linarith⟩).congr
    (fun _ hr ↦ (hcongr hr).symm) (hcongr ⟨ht₀', by linarith⟩).symm).mono_left
    (nhdsWithin_le_iff.2 (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun _ hr ↦ ⟨hr.2, hr.1⟩⟩))

private lemma real_heat_deriv_mult_bdd (K : ℕ) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ j : ℕ, ‖(μ - starEquilateralEig hD hDN hkM j) *
      heatCutoffMultiplier hD hDN hkM K t j‖ ≤ C := by
  let eig := starEquilateralEig hD hDN hkM
  let C₀ : ℝ := ∑ i ∈ Finset.range K, |μ - eig i| * Real.exp (|eig i| * t)
  refine ⟨|μ| + t⁻¹ + C₀, fun j ↦ ?_⟩; rw [heatCutoffMultiplier]; split_ifs with h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rcases h with hjK | hnn
    · have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_abs (eig j)) ht.le)
      have hterm := mul_le_mul_of_nonneg_left hexp (abs_nonneg (μ - eig j))
      have hsum := Finset.single_le_sum (f := fun i ↦ |μ - eig i| * Real.exp (|eig i| * t))
        (fun i _ ↦ by positivity) (Finset.mem_range.2 hjK)
      linarith [show 0 ≤ |μ| + t⁻¹ by positivity]
    · have hexp1 : Real.exp (-eig j * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      calc |μ - eig j| * Real.exp (-eig j * t)
          ≤ (|μ| + |eig j|) * Real.exp (-eig j * t) :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
        _ = |μ| * Real.exp (-eig j * t) + eig j * Real.exp (-eig j * t) := by
            rw [abs_of_nonneg hnn]; ring
        _ ≤ |μ| * 1 + t⁻¹ := add_le_add (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _))
            (mul_exp_neg_mul_le_inv ht)
        _ ≤ |μ| + t⁻¹ + C₀ := by
            linarith [show 0 ≤ C₀ from Finset.sum_nonneg fun i _ ↦ by positivity]
  · rw [mul_zero, norm_zero]; positivity

/-- For `f ∈ starEqHeatSubspace` and `0 < t`, `starEqHeatEvolution f t ∈ D(A)` and satisfies
`⟪b j, A u(t)⟫ = λ_j exp(-λ_j t) ⟪b j, f⟫`. -/
theorem starEqHeatEvolution_mem_domain_of_pos {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM) {t : ℝ} (ht : 0 < t) :
    ∃ hm : starEqHeatEvolution hD hDN hkM f t ∈
        (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      ∀ j : ℕ, ⟪starEquilateralHilbertBasis hD hDN hkM j,
          starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
            ⟨starEqHeatEvolution hD hDN hkM f t, hm⟩⟫_ℝ =
        starEquilateralEig hD hDN hkM j *
          Real.exp (-starEquilateralEig hD hDN hkM j * t) *
            ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨μ, R, hR, -⟩ := exists_isResolventAt_isCompactOperator_starStdOperator
    (Nat.le_trans hD hDN.le) (equilateralLen N) (equilateralLen_pos N) D hkM
  let b := starEquilateralHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  have hsym := isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
  let g := diagHilbertMap b (fun j ↦ (μ - eig j) * heatCutoffMultiplier hD hDN hkM K t j)
    (real_heat_deriv_mult_bdd hD hDN hkM K μ ht) f
  have hu_eq : starEqHeatEvolution hD hDN hkM f t = R g := by
    rw [(starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK ht.le).1]; apply b.repr.injective
    ext j; rw [b.repr_apply_apply, b.repr_apply_apply, diagHilbertMap_inner, max_eq_left ht.le]
    obtain ⟨hne, hres⟩ := inner_resolvent_eigenbasis b hsym hR eig
      (starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM) g j
    rw [hres, diagHilbertMap_inner]; field_simp [hne]
  have hm : starEqHeatEvolution hD hDN hkM f t ∈ (starStdEq N D kMinus).domain :=
    hu_eq ▸ hR.mem_domain g
  refine ⟨hm, fun j ↦ ?_⟩
  have hA : starStdEq N D kMinus ⟨starEqHeatEvolution hD hDN hkM f t, hm⟩ =
      μ • starEqHeatEvolution hD hDN hkM f t - g := by
    have hsm := hR.smul_sub_apply g
    rw [← show (⟨_, hm⟩ : (starStdEq N D kMinus).domain) =
      ⟨R g, hR.mem_domain g⟩ from Subtype.ext hu_eq, ← hu_eq] at hsm
    calc starStdEq N D kMinus ⟨_, hm⟩ =
          μ • starEqHeatEvolution hD hDN hkM f t -
            (μ • starEqHeatEvolution hD hDN hkM f t - starStdEq N D kMinus ⟨_, hm⟩) :=
          (sub_sub_cancel _ _).symm
      _ = μ • starEqHeatEvolution hD hDN hkM f t - g := by rw [hsm]
  rw [hA, inner_sub_right, inner_smul_right,
    (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK ht.le).1,
    diagHilbertMap_inner, diagHilbertMap_inner]; dsimp [heatCutoffMultiplier]
  rw [max_eq_left ht.le]; split_ifs with h
  · ring
  · push Not at h; rw [hK j h.1 h.2]; ring

private lemma hasDerivWithinAt_heatCutoff {f : StarEqL2 N} {K : ℕ}
    (hK : ∀ j : ℕ, K ≤ j → starEquilateralEig hD hDN hkM j < 0 →
      ⟪starEquilateralHilbertBasis hD hDN hkM j, f⟫_ℝ = 0)
    {S : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ S) (hS0 : ∀ r ∈ S, 0 ≤ r) (w : ℕ → ℝ) (y : StarEqL2 N)
    (hy : ∀ n, ⟪starEquilateralHilbertBasis hD hDN hkM n, y⟫_ℝ =
      w n * ⟪starEquilateralHilbertBasis hD hDN hkM n, f⟫_ℝ)
    {hm : starEqHeatEvolution hD hDN hkM f t₀ ∈ (starStdEq N D kMinus).domain}
    (hAeig : ∀ n, ⟪starEquilateralHilbertBasis hD hDN hkM n,
        starStdEq N D kMinus ⟨starEqHeatEvolution hD hDN hkM f t₀, hm⟩⟫_ℝ =
      starEquilateralEig hD hDN hkM n * Real.exp (-starEquilateralEig hD hDN hkM n * t₀) *
        ⟪starEquilateralHilbertBasis hD hDN hkM n, f⟫_ℝ)
    {K_bd : ℝ} (hKbd : 0 ≤ K_bd)
    (hslope : ∀ r ∈ S, r ≠ t₀ → ∀ n, n < K ∨ 0 ≤ starEquilateralEig hD hDN hkM n →
      ‖slope (fun s : ℝ ↦ Real.exp (-starEquilateralEig hD hDN hkM n * s)) t₀ r -
        (-starEquilateralEig hD hDN hkM n * Real.exp (-starEquilateralEig hD hDN hkM n * t₀))‖ ≤
        K_bd * |w n|) :
    HasDerivWithinAt (starEqHeatEvolution hD hDN hkM f)
      (-(starStdEq N D kMinus ⟨starEqHeatEvolution hD hDN hkM f t₀, hm⟩)) S t₀ := by
  let b := starEquilateralHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  let y' := -(starStdEq N D kMinus ⟨starEqHeatEvolution hD hDN hkM f t₀, hm⟩)
  let c : ℝ → ℕ → ℝ := fun r ↦ heatCutoffMultiplier hD hDN hkM K (max r 0)
  let c' : ℕ → ℝ := fun j ↦ if j < K ∨ 0 ≤ eig j then -eig j * Real.exp (-eig j * t₀) else 0
  have hy' (n : ℕ) : ⟪b n, y'⟫_ℝ = c' n * ⟪b n, f⟫_ℝ := by
    rw [inner_neg_right, hAeig n]; dsimp [c']; split_ifs with h
    · ring
    · push Not at h; rw [hK n h.1 h.2]; ring
  have hderiv : HasDerivWithinAt (fun r ↦ diagHilbertMap b (c r)
      (heatCutoffMultiplier_bdd hD hDN hkM K r) f) y' S t₀ := by
    refine hasDerivWithinAt_diagHilbertMap b c (heatCutoffMultiplier_bdd hD hDN hkM K) c'
      w f y y' hy hy' (fun n ↦ ?_) (K := K_bd) ?_
    · dsimp [c, c', heatCutoffMultiplier]; split_ifs
      · exact ((((hasDerivAt_id' t₀).const_mul (-eig n)).exp).congr_deriv
          (by ring)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          (eventuallyEq_nhdsWithin_of_eqOn fun r hr ↦ by rw [max_eq_left (hS0 r hr)]) ht₀
      · exact hasDerivWithinAt_const _ _ _
    · filter_upwards [self_mem_nhdsWithin] with r hr n
      dsimp [c, c', heatCutoffMultiplier]; split_ifs with h
      · have hseq : slope (fun s : ℝ ↦ Real.exp (-eig n * max s 0)) t₀ r =
            slope (fun s : ℝ ↦ Real.exp (-eig n * s)) t₀ r := by
          simp only [slope_def_module, max_eq_left (hS0 t₀ ht₀), max_eq_left (hS0 r hr.1)]
        exact hseq ▸ hslope r hr.1 hr.2 n h
      · simp only [slope_def_module, sub_self, smul_zero, abs_zero]; positivity
  exact hderiv.congr (fun r hr ↦ (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK
    (hS0 r hr)).1) (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK (hS0 t₀ ht₀)).1

/-- For `f ∈ starEqHeatSubspace` and `0 < t₀`, `t ↦ starEqHeatEvolution f t` is differentiable
at `t₀` and solves `∂_t u(t₀) = -A u(t₀)`. -/
theorem hasDerivAt_starEqHeatEvolution_of_pos {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (starEqHeatEvolution hD hDN hkM f)
      (-(starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starEqHeatEvolution hD hDN hkM f t₀,
          (starEqHeatEvolution_mem_domain_of_pos hD hDN hkM hf ht₀).1⟩)) t₀ := by
  obtain ⟨K, hK⟩ := hf; let eig := starEquilateralEig hD hDN hkM
  let M_K : ℝ := ∑ i ∈ Finset.range K, |eig i| * Real.exp (|eig i| * (t₀ + 1))
  let K_bd : ℝ := 3 / t₀ + 2 * M_K
  refine (hasDerivWithinAt_heatCutoff hD hDN hkM hK (S := Ioo (t₀ / 2) (t₀ + 1))
    ⟨by linarith, by linarith⟩ (fun _ hr ↦ by linarith [hr.1]) (fun _ ↦ 1) f
    (fun n ↦ by simp) (starEqHeatEvolution_mem_domain_of_pos hD hDN hkM ⟨K, hK⟩ ht₀).2
    (K_bd := K_bd) (by positivity) fun r hr hrne n hn ↦ ?_).hasDerivAt
    (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ξ, hξ, hξeq⟩ := exists_slope_exp_neg_mul (eig n) t₀ r hrne
  rw [hξeq, Real.norm_eq_abs, abs_one, mul_one]
  have hξ_lo : t₀ / 2 < ξ := lt_of_le_of_lt (le_min (by linarith) hr.1.le) hξ.1
  have hξ_hi : ξ < t₀ + 1 := lt_of_lt_of_le hξ.2 (max_le (by linarith) hr.2.le)
  rcases hn with hnK | hnn
  · have hexp_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (t₀ + 1)) :
        |-eig n * Real.exp (-eig n * s)| ≤ M_K := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have he := Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (neg_le_abs (eig n)) hs.1).trans
        (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg (eig n))))
      exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
        (Finset.single_le_sum (f := fun i ↦ |eig i| * Real.exp (|eig i| * (t₀ + 1)))
          (fun i _ ↦ by positivity) (Finset.mem_range.2 hnK))
    have h1 := hexp_le ξ ⟨by linarith, hξ_hi.le⟩; have h2 := hexp_le t₀ ⟨ht₀.le, by linarith⟩
    exact (abs_sub _ _).trans (by dsimp [K_bd]; linarith [show 0 ≤ 3 / t₀ by positivity])
  · have h1 : |-eig n * Real.exp (-eig n * ξ)| ≤ 2 / t₀ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
      refine (mul_exp_neg_mul_le_inv (by linarith)).trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) ht₀]; linarith
    have h2 : |-eig n * Real.exp (-eig n * t₀)| ≤ 1 / t₀ := by
      rw [abs_mul, abs_neg, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
      exact (mul_exp_neg_mul_le_inv ht₀).trans_eq (one_div t₀).symm
    have hM0 : 0 ≤ M_K := Finset.sum_nonneg fun i _ ↦ by positivity
    rw [show K_bd = (2 / t₀ + 1 / t₀) + 2 * M_K by dsimp [K_bd]; ring]
    exact (abs_sub _ _).trans (by dsimp [eig] at h1 h2 ⊢; linarith)

/-- For `f ∈ starEqHeatSubspace ∩ D(A)`, `starEqHeatEvolution f t ∈ D(A)` for all `t ≥ 0` and
commutes with `A`. -/
theorem starEqHeatEvolution_mem_domain_of_mem_domain {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM)
    (hfA : f ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    {t : ℝ} (ht : 0 ≤ t) :
    (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ⟨f, hfA⟩ ∈
        starEqHeatSubspace hD hDN hkM) ∧
      ∃ hm : starEqHeatEvolution hD hDN hkM f t ∈
          (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
        starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
            ⟨starEqHeatEvolution hD hDN hkM f t, hm⟩ =
          starEqHeatEvolution hD hDN hkM
            (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ⟨f, hfA⟩) t := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨μ, R, hR, -⟩ := exists_isResolventAt_isCompactOperator_starStdOperator
    (Nat.le_trans hD hDN.le) (equilateralLen N) (equilateralLen_pos N) D hkM
  have hAf_inner := inner_starStdEq_basis hD hDN hkM hfA
  have hAf_sub : starStdEq N D kMinus ⟨f, hfA⟩ ∈ starEqHeatSubspace hD hDN hkM :=
    ⟨K, fun j hj hlam ↦ by rw [hAf_inner j, hK j hj hlam, mul_zero]⟩
  have hdiag := diagHilbertMap_mem_domain_and_comm_of_isResolventAt
    (starEquilateralHilbertBasis hD hDN hkM)
    (isFormalAdjoint_starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus) hR
    (starEquilateralEig hD hDN hkM) (starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM)
    (heatCutoffMultiplier hD hDN hkM K (max t 0))
    (heatCutoffMultiplier_bdd hD hDN hkM K t) ⟨f, hfA⟩
  rw [← (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK ht).1] at hdiag
  exact ⟨hAf_sub, hdiag.1, hdiag.2.trans (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM
    (fun j hj hlam ↦ by rw [hAf_inner j, hK j hj hlam, mul_zero]) ht).1.symm⟩

/-- For `f ∈ starEqHeatSubspace ∩ D(A)`, `t ↦ A u(t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_starStdOperator_starEqHeatEvolution {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM)
    (hfA : f ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain) :
    ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then
      starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starEqHeatEvolution hD hDN hkM f t,
          (starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM hf hfA ht).2.1⟩
      else 0) (Ici 0) := by
  have hAf_sub := (starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM hf hfA le_rfl).1
  refine (continuousOn_starEqHeatEvolution hD hDN hkM hAf_sub).congr fun t ht ↦ ?_
  simp only [show 0 ≤ t from ht, ↓reduceDIte]
  exact (starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM hf hfA ht).2.2

/-- For `f ∈ starEqHeatSubspace ∩ D(A)`, `starEqHeatEvolution f` is `C¹([0, ∞); StarEqL2 N)`. -/
theorem hasDerivWithinAt_starEqHeatEvolution {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM)
    (hfA : f ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (starEqHeatEvolution hD hDN hkM f)
      (-(starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
        ⟨starEqHeatEvolution hD hDN hkM f t₀,
          (starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM hf hfA ht₀).2.1⟩))
      (Ici 0) t₀ := by
  obtain ⟨K, hK⟩ := hf; have ht₀' : 0 ≤ t₀ := ht₀
  let b := starEquilateralHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  have hy := inner_starStdEq_basis hD hDN hkM hfA
  have hAeig (n : ℕ) : ⟪b n, starStdEq N D kMinus ⟨starEqHeatEvolution hD hDN hkM f t₀,
      (starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM ⟨K, hK⟩ hfA ht₀).2.1⟩⟫_ℝ =
      eig n * Real.exp (-eig n * t₀) * ⟪b n, f⟫_ℝ := by
    rw [(starEqHeatEvolution_mem_domain_of_mem_domain hD hDN hkM ⟨K, hK⟩ hfA ht₀).2.2,
      (starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM
        (fun j hj hlam ↦ by rw [hy j, hK j hj hlam, mul_zero]) ht₀).1,
      diagHilbertMap_inner, hy n]
    dsimp [heatCutoffMultiplier]; rw [max_eq_left ht₀']; split_ifs with h
    · ring
    · push Not at h; rw [hK n h.1 h.2]; ring
  let K_bd : ℝ := 2 + 2 * ∑ i ∈ Finset.range K, Real.exp (|eig i| * (t₀ + 1))
  refine (hasDerivWithinAt_heatCutoff hD hDN hkM hK (S := Ico 0 (t₀ + 1))
    ⟨ht₀', by linarith⟩ (fun _ hr ↦ hr.1) eig (starStdEq N D kMinus ⟨f, hfA⟩) hy hAeig
    (K_bd := K_bd) (by positivity) fun r hr hrne n hn ↦ ?_).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
        ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun _ hr ↦ ⟨hr.2, hr.1⟩⟩)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_slope_exp_neg_mul (eig n) t₀ r hrne; rw [hξeq, Real.norm_eq_abs]
  have hexp_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ t₀ + 1) : Real.exp (-eig n * s) ≤ K_bd / 2 :=
    (exp_neg_mul_le_cutoff_sum eig K hs0 hs1 hn).trans_eq (by dsimp [K_bd]; ring)
  calc |-eig n * Real.exp (-eig n * ξ) - -eig n * Real.exp (-eig n * t₀)|
      ≤ |eig n| * Real.exp (-eig n * ξ) + |eig n| * Real.exp (-eig n * t₀) :=
        (abs_sub _ _).trans_eq (by simp only [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)])
    _ ≤ |eig n| * (K_bd / 2) + |eig n| * (K_bd / 2) := add_le_add
        (mul_le_mul_of_nonneg_left (hexp_le ξ (le_trans (le_min ht₀' hr.1) hξ.1.le)
          (le_trans hξ.2.le (max_le (by linarith) hr.2.le))) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hexp_le t₀ ht₀' (by linarith)) (abs_nonneg _))
    _ = K_bd * |eig n| := by ring

/-- Uniqueness for repaired Remark `\label{evolsyst1_bis}` on `starEqHeatSubspace`. -/
theorem eq_starEqHeatEvolution_of_hasDerivWithinAt {f : StarEqL2 N}
    (hf : f ∈ starEqHeatSubspace hD hDN hkM) {u : ℝ → StarEqL2 N}
    (hdom : ∀ t ∈ Ici (0 : ℝ),
      u t ∈ (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain)
    (hderiv : ∀ t (ht : t ∈ Ici (0 : ℝ)), HasDerivWithinAt u
      (-(starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus ⟨u t, hdom t ht⟩))
      (Ici 0) t) (h0 : u 0 = f) :
    ∀ t ∈ Ici (0 : ℝ), u t = starEqHeatEvolution hD hDN hkM f t := by
  let b := starEquilateralHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  obtain ⟨K, hK⟩ := hf; intro t ht; apply b.repr.injective; ext n
  rw [b.repr_apply_apply, b.repr_apply_apply]
  have hinner_heat : ⟪b n, starEqHeatEvolution hD hDN hkM f t⟫_ℝ =
      Real.exp (-eig n * t) * ⟪b n, f⟫_ℝ := by
    rw [(starEqHeatEvolution_eq_diagHilbertMap hD hDN hkM hK ht).1, diagHilbertMap_inner]
    dsimp [heatCutoffMultiplier]; rw [max_eq_left ht]; split_ifs with h
    · rfl
    · push Not at h; rw [hK n h.1 h.2, mul_zero]; simp
  have hv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ ⟪b n, u r⟫_ℝ) (-eig n * ⟪b n, u s⟫_ℝ) (Ici 0) s := fun s hs' ↦
    ((innerSL ℝ (b n)).hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs')).congr_deriv (by
      change ⟪b n, -(starStdEq N D kMinus ⟨u s, hdom s hs'⟩)⟫_ℝ = _
      rw [inner_neg_right, inner_starStdEq_basis hD hDN hkM (hdom s hs') n]; ring)
  simpa [hinner_heat, h0] using eq_rexp_mul_of_deriv hv ht

/-- **Erratum to Remark `\label{evolsyst1_bis}` (L1084 `\widetilde A` vs `A`)**: for every
`1 ≤ D < N` and `kMinus < 0`, there exists a basis mode `b j ∈ starEqHeatSubspace ∩ D(A) ∩ D(Ã)`
with `Ã (b j) ≠ A (b j)`. -/
theorem exists_starEqHeatSubspace_basis_starAltOperator_ne_starStdOperator :
    ∃ j : ℕ, starEquilateralHilbertBasis hD hDN hkM j ∈ starEqHeatSubspace hD hDN hkM ∧
      ∃ hm : starEquilateralHilbertBasis hD hDN hkM j ∈
          (starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
      ∃ hm' : starEquilateralHilbertBasis hD hDN hkM j ∈
          (starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus).domain,
        starAltOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
            ⟨starEquilateralHilbertBasis hD hDN hkM j, hm'⟩ ≠
          starStdOperator (equilateralLen N) (equilateralLen_pos N) D kMinus
            ⟨starEquilateralHilbertBasis hD hDN hkM j, hm⟩ := by
  let b := starEquilateralHilbertBasis hD hDN hkM; let eig := starEquilateralEig hD hDN hkM
  by_contra hnone; push Not at hnone
  have hall_eq (j : ℕ) :
      let hm := (starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM j).1
      let hm' : b j ∈ (starAltEq' N D kMinus).domain :=
        (starAltOperator_domain _ _ D kMinus).symm ▸ (starStdOperator_domain _ _ D kMinus ▸ hm)
      starAltEq' N D kMinus ⟨b j, hm'⟩ = starStdEq N D kMinus ⟨b j, hm⟩ :=
    hnone j ⟨j + 1, fun i hi _ ↦ b.orthonormal.2 (by omega)⟩ _ _
  let jNeg : Fin N := ⟨D, hDN⟩
  let aAff : EdgeL2 1 := edgeValueL2 1 (edgeH2ToH1 1 (w22Affine zero_lt_one 1 0))
  let s₀ := intervalSineHilbertBasis zero_lt_one 0; let s₁ := intervalSineHilbertBasis zero_lt_one 1
  let g : EdgeL2 1 := if ⟪aAff, s₀⟫_ℝ = 0 then s₀ else if ⟪aAff, s₁⟫_ℝ = 0 then s₁ else
    ⟪aAff, s₁⟫_ℝ • s₀ - ⟪aAff, s₀⟫_ℝ • s₁
  have hg_orth : ⟪aAff, g⟫_ℝ = 0 := by
    dsimp [g]; split_ifs with h0 h1 <;> [exact h0; exact h1;
      (rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring)]
  have hg_ne : g ≠ 0 := by
    dsimp [g]; split_ifs with h0 h1
    · exact (intervalSineHilbertBasis zero_lt_one).orthonormal.ne_zero 0
    · exact (intervalSineHilbertBasis zero_lt_one).orthonormal.ne_zero 1
    · intro hsub; have hlin := congrArg (⟪s₀, ·⟫_ℝ) hsub
      rw [inner_zero_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, (intervalSineHilbertBasis zero_lt_one).orthonormal.1 0,
        (intervalSineHilbertBasis zero_lt_one).orthonormal.2 (by decide)] at hlin
      simp [h1] at hlin
  let f : StarEqL2 N := WithLp.toLp 2 fun j : Fin N ↦ if _ : j = jNeg then g else 0
  have hf_ne : f ≠ 0 := fun hf0 ↦
    hg_ne <| by simpa [f] using congrArg (fun x : StarEqL2 N ↦ x jNeg) hf0
  have hf_orth (j : ℕ) : ⟪b j, f⟫_ℝ = 0 := by
    have hin : ⟪b j, f⟫_ℝ = ⟪b j jNeg, g⟫_ℝ := by
      rw [inner_starL2_eq_sum, Finset.sum_eq_single jNeg]
      · simp [f]
      · intro i _ hi; simp [f, hi]
      · intro hi; exact absurd (Finset.mem_univ jNeg) hi
    rw [hin]; obtain ⟨hm, hAb⟩ := starEquilateralHilbertBasis_mem_domain_and_eig hD hDN hkM j
    let bj' : starOperatorDomainSubmodule (equilateralLen N) (equilateralLen_pos N) D kMinus :=
      ⟨b j, le_of_eq (starStdOperator_domain _ _ D kMinus) hm⟩
    by_cases heig0 : eig j = 0
    · have hU0 : edgeSecondDerivL2 1 (starOperatorLift bj' jNeg) = 0 := by
        have hcomp := congrArg (fun x : StarEqL2 N ↦ x jNeg) hAb; dsimp [eig] at heig0
        rw [starStdOperator_apply_coe_eq, heig0, zero_smul, PiLp.zero_apply,
          twoPhaseConductivity_apply, ite_eq_right (fun h ↦ by simp [jNeg] at h),
          neg_eq_zero, smul_eq_zero] at hcomp
        exact hcomp.resolve_left hkM.ne
      have haff := eq_w22Affine zero_lt_one hU0
      have htr0 := (mem_starH10Submodule_iff.mp (starOperatorLift_mem_starH10 bj')).2 jNeg
      rw [starH2HatToH1Hat_apply] at htr0; change edgeTrace0 zero_lt_one _ = 0 at htr0
      rw [htr0] at haff; set c := edgeH2DerivTrace0 zero_lt_one (starOperatorLift bj' jNeg)
      have hb_aff : b j jNeg = c • aAff := by
        have hbj_eq : b j = starH2HatToL2 (equilateralLen N) (starOperatorLift bj') :=
          (starH2HatToL2_starOperatorLift bj').symm
        rw [hbj_eq, starH2HatToL2_apply]
        change edgeValueL2 1 (edgeH2ToH1 1 (starOperatorLift bj' jNeg)) = _; rw [haff]; apply Lp.ext
        filter_upwards [edgeValueL2_ae_eq_edgeRepC0 zero_lt_one _, Lp.coeFn_smul c aAff,
          edgeValueL2_ae_eq_edgeRepC0 zero_lt_one (edgeH2ToH1 1 (w22Affine zero_lt_one 1 0)),
          ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hxIoo
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, edgeH2ToH1_w22Affine, edgeH2ToH1_w22Affine,
          projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxIoo), edgeRepC0_w1pAffine,
          edgeRepC0_w1pAffine]; ring
      rw [hb_aff, inner_smul_left, RCLike.conj_to_real, hg_orth, mul_zero]
    · let hm' : b j ∈ (starAltEq' N D kMinus).domain :=
        (starAltOperator_domain _ _ D kMinus).symm ▸ (starStdOperator_domain _ _ D kMinus ▸ hm)
      have h1 : (starAltEq' N D kMinus ⟨b j, hm'⟩) jNeg =
          (starStdEq N D kMinus ⟨b j, hm⟩) jNeg :=
        congrArg (fun x : StarEqL2 N ↦ x jNeg) (hall_eq j)
      have h2 : kMinus • (starAltEq' N D kMinus ⟨b j, hm'⟩) jNeg =
          (starStdEq N D kMinus ⟨b j, hm⟩) jNeg := by
        rw [starAltOperator_apply_coe_eq, starStdOperator_apply_coe_eq, twoPhaseConductivity_apply,
          ite_eq_right (fun h ↦ by simp [jNeg] at h), smul_neg]
      have h0 : (starStdEq N D kMinus ⟨b j, hm⟩) jNeg = 0 := by
        have hkm : (kMinus - 1) • (starAltEq' N D kMinus ⟨b j, hm'⟩) jNeg = 0 := by
          rw [sub_smul, one_smul, h2, ← h1, sub_self]
        rw [← h1]; exact (smul_eq_zero.1 hkm).resolve_left (by linarith)
      have hbj0 : b j jNeg = 0 := by
        rw [hAb, PiLp.smul_apply] at h0; exact (smul_eq_zero.1 h0).resolve_left heig0
      rw [hbj0, inner_zero_left]
  exact hf_ne (b.repr.injective (by ext j; simp [b.repr_apply_apply, hf_orth j]))

/-- **Erratum to Remark `\label{evolsyst1_bis}` (L1090--1093 omitted `n = 0` mode)**: for every
`1 ≤ D < N` and `kMinus < 0`, there is a nonzero mode `ψ` whose inner products with every `n ≥ 1`
mode `paperEquilateralSubmode` vanish identically. -/
theorem exists_ne_zero_forall_inner_paperEquilateralSubmode_eq_zero :
    ∃ ψ : StarEqL2 N, ψ ≠ 0 ∧ ∀ i : PaperEquilateralIdx N D,
      ⟪paperEquilateralSubmode hD hDN hkM i, ψ⟫_ℝ = 0 := by
  obtain ⟨ψ, hψ_ne, hψ_orth⟩ := exists_ne_zero_ortho_paperEquilateralSubmodes hD hDN hkM
  exact ⟨ψ, hψ_ne, fun i ↦
    (Submodule.mem_orthogonal _ _).1 hψ_orth _ (Submodule.subset_span ⟨i, rfl⟩)⟩

end ParamHeat

/-- Concrete supercritical negative-eigenvalue witness (`N = 2, D = 1, kMinus = -2`) annihilated by
every `n ≥ 1` mode `paperEquilateralSubmode`. -/
theorem exists_ne_zero_neg_eig_forall_inner_paperEquilateralSubmode_eq_zero_two :
    ∃ ψ : StarEqL2 2, ψ ≠ 0 ∧
      (∀ i : PaperEquilateralIdx 2 1,
        ⟪paperEquilateralSubmode (N := 2) (D := 1) le_rfl (by omega)
          (kMinus := (-2 : ℝ)) (by norm_num) i, ψ⟫_ℝ = 0) ∧
      ∃ lam < (0 : ℝ), ∃ hm : ψ ∈ (starStdOperator (equilateralLen 2)
          (equilateralLen_pos 2) 1 (-2 : ℝ)).domain,
        starStdOperator (equilateralLen 2) (equilateralLen_pos 2) 1 (-2 : ℝ) ⟨ψ, hm⟩ =
          lam • ψ := by
  obtain ⟨ψ, hψ_ne, hψ_orth, hrest⟩ :=
    exists_ne_zero_ortho_paperEquilateralSubmodes_supercritical_two
  exact ⟨ψ, hψ_ne, fun i ↦
    (Submodule.mem_orthogonal _ _).1 hψ_orth _ (Submodule.subset_span ⟨i, rfl⟩), hrest⟩

end HeatEvolution

end Papers.arxiv_2407_06661
