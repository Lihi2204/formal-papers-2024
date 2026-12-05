module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.ParallelBodyMorse
public import TauCeti.Geometry.Manifold.Morse.Inequalities

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Morse Smoothing on $S^{n-1}$ and the Morse Inequalities for Concurrent Normals

Formalization of Proposition `\label{PropMorseCount}` and the generic parity claim from Section 2
(`\label{SectionMorseTheor}`, lines 285–303 and line 332) of Nasonov–Panina–Siersma, *Concurrent
normals problem for convex polytopes and Euclidean distance degree* (`arXiv:2406.01773v1`), under
standard Lean axioms:

- **Morse smoothing preserving critical points (`exists_isMorse_same_criticalPoints_sqdRadial`)**:
  for a convex polytope $P \subset \mathbb{R}^{m+1}$, a generic interior point
  $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and $\varepsilon > 0$, smoothly truncating
  `sqdHomog P y ε` away from $0$ and $\infty$, mollifying by normalized shrinking bumps, and
  blending with a cutoff supported in small neighborhoods of the finitely many critical points
  yields a global $C^\infty$ Morse function $g : S^m \to \mathbb{R}$ with the exact same critical
  points and local germs (hence identical critical counts in every index).
- **Euler characteristic, strong and weak Morse inequalities, and parity**:
  `sum_neg_one_pow_mul_criticalCountOfIndex` ($\sum_{i=0}^{n-1} (-1)^i m_i = 1 + (-1)^{n-1}$),
  `strong_morse_inequality_criticalCountOfIndex`, `weak_morse_inequality_criticalCountOfIndex`,
  `criticalCountOfIndex_one_ge_zero_sub_one` ($m_1 \ge m_0 - 1$ for $n \ge 2$), and
  `even_normalCount_of_isGeneric` ($n(P, y)$ even for all $n \ge 1$).
- **One-dimensional sharpness witness**: `morse_inequality_dim_one_counterexample` on $[0, 1]$ with
  $y = 1/2$, where $m_0 = 2$ and $m_1 = 0$, showing why $n \ge 2$ is required in $m_1 \ge m_0 - 1$.

## Main declarations

- `Papers.arxiv_2406_01773.exists_isMorse_same_criticalPoints_sqdRadial`,
  `Papers.arxiv_2406_01773.criticalCount_eq_criticalCountOfIndex_of_eventuallyEq`
- `Papers.arxiv_2406_01773.bettiNumber_sphere_euclideanSpace`,
  `Papers.arxiv_2406_01773.sum_neg_one_pow_mul_criticalCountOfIndex`,
  `Papers.arxiv_2406_01773.strong_morse_inequality_criticalCountOfIndex`,
  `Papers.arxiv_2406_01773.weak_morse_inequality_criticalCountOfIndex`,
  `Papers.arxiv_2406_01773.criticalCountOfIndex_one_ge_zero_sub_one`,
  `Papers.arxiv_2406_01773.even_normalCount_of_isGeneric`,
  `Papers.arxiv_2406_01773.morse_inequality_dim_one_counterexample`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`), Section 2:
- Lines 285–303: Proposition `\label{PropMorseCount}`
  (`exists_isMorse_same_criticalPoints_sqdRadial`, `sum_neg_one_pow_mul_criticalCountOfIndex`,
  `strong_morse_inequality_criticalCountOfIndex`, `weak_morse_inequality_criticalCountOfIndex`,
  `criticalCountOfIndex_one_ge_zero_sub_one`).
- Line 332: parity of $n(P, y)$ for generic $y$ (`even_normalCount_of_isGeneric`).

## Formalization Notes

None. Note that Proposition `\label{PropMorseCount}`(3) ($m_1 \ge m_0 - 1$) requires $n \ge 2$; for
$n = 1$, $P = [0, 1]$ and $y = 1/2$ have $m_0 = 2$ and $m_1 = 0$
(`morse_inequality_dim_one_counterexample`).
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace ContDiff Manifold Topology Convolution

namespace Papers.arxiv_2406_01773

section SmoothCutoffAndMollifier

private lemma exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ x ∈ ball (0 : E) (1 / 3), η x = 0) ∧
      (∀ x : E, 1 / 2 ≤ ‖x‖ → ‖x‖ ≤ 2 → η x = 1) ∧
      (∀ x : E, x ∉ ball (0 : E) 3 → η x = 0) := by
  let β₁ : ContDiffBump (0 : E) :=
    { rIn := 1 / 3
      rOut := 1 / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let β₂ : ContDiffBump (0 : E) :=
    { rIn := 2
      rOut := 3
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let η : E → ℝ := fun x ↦ (1 - β₁ x) * β₂ x
  refine ⟨η, (contDiff_const.sub β₁.contDiff).mul β₂.contDiff, fun x hx ↦ ?_,
    fun x hxlo hxhi ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : β₁ x = 1 := β₁.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [η, h1]
  · have h1 : β₁ x = 0 := β₁.zero_of_le_dist (by simpa [β₁, dist_zero_right] using hxlo)
    have h2 : β₂ x = 1 :=
      β₂.one_of_mem_closedBall (by simpa [β₂, mem_closedBall, dist_zero_right] using hxhi)
    simp [η, h1, h2]
  · have h2 : β₂ x = 0 := β₂.zero_of_le_dist (by simpa [β₂, mem_ball, not_lt] using hx)
    simp [η, h2]

private lemma sqdHomog_cutoff_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ w : E, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 2 → F w = sqdHomog P y ε w := by
  obtain ⟨η, hη_cd, hη_zero, hη_one, hη_out⟩ := exists_smooth_cutoff (E := E)
  let F : E → ℝ := fun w ↦ η w * sqdHomog P y ε w
  have hcd : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 3)] with u hu
      simp [F, hη_zero u hu]
    · exact (hη_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
        (contDiffAt_one_sqdHomog hP.isCompact hP.convex (interior_subset hy) hε hw)
  have hcs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 3)
      fun w hw ↦ ball_subset_closedBall ?_
    by_contra hnot
    simp [F, hη_out w hnot] at hw
  exact ⟨F, hcd, hcs, fun w hlo hhi ↦ by simp [F, hη_one w hlo hhi]⟩

private lemma precompR_lsmul_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR E :
      ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) = ContinuousLinearMap.lsmul ℝ ℝ :=
  ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun L ↦
    ContinuousLinearMap.ext fun v ↦ by simp

private lemma exists_smooth_mollified_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {F : E → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hF_cs : HasCompactSupport F)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧
      (∀ x ∈ Metric.sphere (0 : E) 1, |G x - F x| < δ₁) ∧
      (∀ x ∈ Metric.sphere (0 : E) 1, ‖fderiv ℝ G x - fderiv ℝ F x‖ < δ₂) := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let Fn : ℕ → E → ℝ := fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] F
  have hthick : thickening 1 (Metric.sphere (0 : E) 1) ⊆ closedBall (0 : E) 2 := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.mp hy
    rw [mem_closedBall, dist_zero_right]
    rw [mem_sphere_zero_iff_norm] at hx
    have htri : ‖y‖ ≤ dist y x + ‖x‖ := by
      have hsub : y = (y - x) + x := by abel
      calc ‖y‖ = ‖(y - x) + x‖ := congrArg norm hsub
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = dist y x + ‖x‖ := by rw [dist_eq_norm]
    linarith
  have hF_unif : UniformContinuousOn F (thickening 1 (Metric.sphere (0 : E) 1)) :=
    ((isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous
      hF_c1.continuous.continuousOn).mono hthick
  have hDF_cont : Continuous (fderiv ℝ F) := hF_c1.continuous_fderiv one_ne_zero
  have hDF_unif : UniformContinuousOn (fderiv ℝ F) (thickening 1 (Metric.sphere (0 : E) 1)) :=
    ((isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous
      hDF_cont.continuousOn).mono hthick
  have hconv_F : TendstoUniformlyOn Fn F atTop (Metric.sphere (0 : E) 1) :=
    ContDiffBump.tendstoUniformlyOn_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      one_pos hF_unif hF_c1.continuous.aestronglyMeasurable
  have hconv_DF :
      TendstoUniformlyOn (fun n ↦ fderiv ℝ (Fn n)) (fderiv ℝ F)
        atTop (Metric.sphere (0 : E) 1) := by
    have heq : (fun n ↦ fderiv ℝ (Fn n)) =
        fun n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ F := by
      funext n x
      have hfd := (hF_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (Continuous.locallyIntegrable (μ := μ) ((φ n).continuous_normed (μ := μ)))
        hF_c1 x).fderiv
      rwa [precompR_lsmul_eq] at hfd
    rw [heq]
    exact ContDiffBump.tendstoUniformlyOn_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos) one_pos hDF_unif
      hDF_cont.aestronglyMeasurable
  have hev₁ : ∀ᶠ n in atTop, ∀ x ∈ Metric.sphere (0 : E) 1, |Fn n x - F x| < δ₁ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv_F) δ₁ hδ₁] with n hn x hx
    simpa [Real.dist_eq, abs_sub_comm] using hn x hx
  have hev₂ : ∀ᶠ n in atTop, ∀ x ∈ Metric.sphere (0 : E) 1,
      ‖fderiv ℝ (Fn n) x - fderiv ℝ F x‖ < δ₂ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv_DF) δ₂ hδ₂] with n hn x hx
    simpa [dist_eq_norm, norm_sub_rev] using hn x hx
  obtain ⟨N, hN₁, hN₂⟩ := (hev₁.and hev₂).exists
  refine ⟨Fn N, ?_, hN₁, hN₂⟩
  exact (φ N).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ N).contDiff_normed hF_c1.continuous.locallyIntegrable

private noncomputable def tanFDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (L : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  L - (L x) • innerSL ℝ x

private lemma tanFDeriv_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (L₁ L₂ : E →L[ℝ] ℝ) :
    tanFDeriv x L₁ - tanFDeriv x L₂ = tanFDeriv x (L₁ - L₂) := by
  ext v
  simp [tanFDeriv]
  ring

private lemma norm_tanFDeriv_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (L : E →L[ℝ] ℝ) :
    ‖tanFDeriv x L‖ ≤ 2 * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : |L v| ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
  have h2 : |L x| ≤ ‖L‖ := by simpa [hx] using L.le_opNorm x
  have h3 : |⟪x, v⟫| ≤ ‖v‖ := by simpa [hx] using abs_real_inner_le_norm x v
  calc ‖tanFDeriv x L v‖ = |L v - L x * ⟪x, v⟫| := by simp [tanFDeriv, Real.norm_eq_abs]
    _ ≤ |L v| + |L x * ⟪x, v⟫| := abs_sub _ _
    _ = |L v| + |L x| * |⟪x, v⟫| := by rw [abs_mul]
    _ ≤ ‖L‖ * ‖v‖ + ‖L‖ * ‖v‖ := add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg L))
    _ = 2 * ‖L‖ * ‖v‖ := by ring

private lemma tanFDeriv_eq_zero_iff_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (θ : Metric.sphere (0 : E) 1) (L : E →L[ℝ] ℝ) :
    tanFDeriv (θ : E) L = 0 ↔ ∀ v ∈ (ℝ ∙ (θ : E))ᗮ, L v = 0 := by
  refine ⟨fun h0 v hv ↦ ?_, fun horth ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hθv : ⟪(θ : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    have := DFunLike.congr_fun h0 v
    simpa [tanFDeriv, hθv] using this
  · let w : E := v - ⟪(θ : E), v⟫ • (θ : E)
    have hw : w ∈ (ℝ ∙ (θ : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, one_pow,
        mul_one, sub_self]
    have h0 := horth w hw
    simp only [w, map_sub, map_smul, smul_eq_mul] at h0
    rw [mul_comm] at h0
    simpa [tanFDeriv] using h0

private lemma finite_criticalPoints_sqdRadial {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P) {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)).Finite := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  let e := normalBasesCriticalPointsEquiv (m := m) hP.isCompact hP.convex hy hε
  have hfin_nb : (normalBases P y).Finite := finite_normalBases hP hy
  have himg : TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) =
      Set.range (fun z : normalBases P y ↦ (e z).1) := by
    ext θ
    refine ⟨fun hθ ↦ ⟨e.symm ⟨θ, hθ⟩, congrArg Subtype.val (e.right_inv ⟨θ, hθ⟩)⟩, ?_⟩
    rintro ⟨z, rfl⟩
    exact (e z).2
  rw [himg]
  have : Finite (normalBases P y) := hfin_nb.to_subtype
  exact Set.finite_range _

/-- **Morse smoothing preserving critical points and local germs**: for a convex polytope
$P \subset \mathbb{R}^{m+1}$, a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and $\varepsilon > 0$, there exists a global
$C^\infty$ Morse function $g : S^m \to \mathbb{R}$ having the exact same critical points as
`sqdRadial P y ε` and agreeing with `sqdRadial P y ε` in a neighborhood of each critical point. -/
theorem exists_isMorse_same_criticalPoints_sqdRadial {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ,
      TauCeti.IsMorse (𝓡 m) g ∧
        TauCeti.criticalPoints (𝓡 m) g = TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) ∧
        ∀ θ ∈ TauCeti.criticalPoints (𝓡 m) g, g =ᶠ[𝓝 θ] sqdRadial P y ε := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let C := TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)
  have hC_fin : C.Finite := finite_criticalPoints_sqdRadial hP hy.1 hε
  let Cfin : Finset (Metric.sphere (0 : E) 1) := hC_fin.toFinset
  have hCfin_mem (c : Metric.sphere (0 : E) 1) : c ∈ Cfin ↔ c ∈ C := hC_fin.mem_toFinset
  have hev_cd : ∀ c ∈ Cfin, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ w ∈ ball (c : E) r, ContDiffAt ℝ ∞ (sqdHomog P y ε) w := by
    intro c hc
    have hnhds := eventually_contDiffAt_infty_sqdHomog_of_isGeneric hP hy hε ((hCfin_mem c).mp hc)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hnhds
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with r hr w hw
    exact hρ ((mem_ball.mp hw).trans hr.2)
  have hev_sep : ∀ p ∈ Cfin ×ˢ Cfin, p.1 ≠ p.2 →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 3 * r ≤ dist (p.1 : E) (p.2 : E) := by
    intro p _ hpne
    have hdist : 0 < dist (p.1 : E) (p.2 : E) := dist_pos.mpr fun h ↦ hpne (Subtype.ext h)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hdist (by norm_num : (0 : ℝ) < 3))] with r hr
    linarith [hr.2]
  have hev_r₀ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r ≤ 1 / 4 ∧
        (∀ c ∈ Cfin, ∀ w ∈ ball (c : E) r, ContDiffAt ℝ ∞ (sqdHomog P y ε) w) ∧
        (∀ c₁ ∈ Cfin, ∀ c₂ ∈ Cfin, c₁ ≠ c₂ → 3 * r ≤ dist (c₁ : E) (c₂ : E)) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 / 4 :=
      Filter.Eventually.mono (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun _ h ↦ h.2
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ c ∈ Cfin, ∀ w ∈ ball (c : E) r, ContDiffAt ℝ ∞ (sqdHomog P y ε) w :=
      (Filter.eventually_all_finite Cfin.finite_toSet).mpr hev_cd
    have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ p ∈ Cfin ×ˢ Cfin, p.1 ≠ p.2 → 3 * r ≤ dist (p.1 : E) (p.2 : E) :=
      (Filter.eventually_all_finite (Cfin ×ˢ Cfin).finite_toSet).mpr fun p hp ↦ by
        by_cases hne : p.1 ≠ p.2
        · exact (hev_sep p hp hne).mono fun r hr _ ↦ hr
        · exact Eventually.of_forall fun _ h ↦ absurd h hne
    filter_upwards [h1, h2, h3, h4] with r hr1 hr2 hr3 hr4
    exact ⟨hr1, hr2, hr3, fun c₁ hc₁ c₂ hc₂ hne ↦ hr4 (c₁, c₂) (Finset.mk_mem_product hc₁ hc₂) hne⟩
  obtain ⟨r₀, hr₀_pos, hr₀_le, hr₀_cd, hr₀_sep⟩ := hev_r₀.exists
  let ψ : ∀ c : Metric.sphere (0 : E) 1, ContDiffBump (c : E) := fun _ ↦
    { rIn := r₀ / 3
      rOut := 2 * r₀ / 3
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let χ : E → ℝ := fun w ↦ ∑ c ∈ Cfin, (ψ c) w
  have hχ_cd : ContDiff ℝ ∞ χ := ContDiff.sum fun c _ ↦ (ψ c).contDiff
  have hψ_disj : ∀ c₁ ∈ Cfin, ∀ c₂ ∈ Cfin, c₁ ≠ c₂ →
      ∀ w ∈ ball (c₁ : E) r₀, (ψ c₂) w = 0 := by
    intro c₁ hc₁ c₂ hc₂ hne w hw
    apply (ψ c₂).zero_of_le_dist
    have hsep := hr₀_sep c₁ hc₁ c₂ hc₂ hne
    have htri := dist_triangle (c₁ : E) w (c₂ : E)
    have hw' : dist (c₁ : E) w < r₀ := by simpa [dist_comm] using mem_ball.mp hw
    change 2 * r₀ / 3 ≤ dist w (c₂ : E)
    linarith
  have hχ_eq_of_ball : ∀ c ∈ Cfin, ∀ w ∈ ball (c : E) r₀, χ w = (ψ c) w := by
    intro c hc w hw
    refine Finset.sum_eq_single c (fun c' hc' hne ↦ hψ_disj c hc c' hc' hne.symm w hw) ?_
    intro hnot; exact absurd hc hnot
  have hχ_one : ∀ c ∈ Cfin, ∀ w ∈ ball (c : E) (r₀ / 3), χ w = 1 := by
    intro c hc w hw
    rw [hχ_eq_of_ball c hc w (ball_subset_ball (by linarith) hw)]
    exact (ψ c).one_of_mem_closedBall (ball_subset_closedBall hw)
  have hχ_zero_out : ∀ w : E, (∀ c ∈ Cfin, 2 * r₀ / 3 ≤ dist w (c : E)) → χ w = 0 := by
    intro w hw
    exact Finset.sum_eq_zero fun c hc ↦ (ψ c).zero_of_le_dist (hw c hc)
  have hχ_Icc : ∀ w : E, 0 ≤ χ w ∧ χ w ≤ 1 := by
    intro w
    by_cases hw : ∃ c ∈ Cfin, w ∈ ball (c : E) r₀
    · obtain ⟨c, hc, hwc⟩ := hw
      rw [hχ_eq_of_ball c hc w hwc]
      exact ⟨(ψ c).nonneg, (ψ c).le_one⟩
    · push Not at hw
      rw [hχ_zero_out w fun c hc ↦
        le_trans (by linarith [hr₀_pos] : 2 * r₀ / 3 ≤ r₀) (not_lt.mp (mem_ball.not.mp (hw c hc)))]
      exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Fcut, hFcut_c1, hFcut_cs, hFcut_eq⟩ := sqdHomog_cutoff_props hP hy.1 hε
  have hFcut_ann : ∀ w : E, 1 / 2 < ‖w‖ → ‖w‖ < 2 → Fcut =ᶠ[𝓝 w] sqdHomog P y ε := by
    intro w hlo hhi
    have hopen : IsOpen {u : E | 1 / 2 < ‖u‖ ∧ ‖u‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with u hu
    exact hFcut_eq u hu.1.le hu.2.le
  have hball_ann : ∀ c ∈ Cfin, ∀ w ∈ ball (c : E) r₀, 1 / 2 < ‖w‖ ∧ ‖w‖ < 2 := by
    intro c _ w hw
    have hcw : ‖w - (c : E)‖ < r₀ := by simpa [dist_eq_norm] using mem_ball.mp hw
    have hc1 : ‖(c : E)‖ = 1 := norm_eq_of_mem_sphere c
    have hup : ‖w‖ < 2 := by
      have h1 : ‖w‖ ≤ ‖w - (c : E)‖ + ‖(c : E)‖ := by
        calc ‖w‖ = ‖(w - (c : E)) + (c : E)‖ := by abel_nf
          _ ≤ ‖w - (c : E)‖ + ‖(c : E)‖ := norm_add_le _ _
      linarith
    have hlo : 1 / 2 < ‖w‖ := by
      have h1 : ‖(c : E)‖ ≤ ‖w‖ + ‖w - (c : E)‖ := by
        calc ‖(c : E)‖ = ‖w - (w - (c : E))‖ := by abel_nf
          _ ≤ ‖w‖ + ‖w - (c : E)‖ := norm_sub_le _ _
      linarith
    exact ⟨hlo, hup⟩
  let K : Set E := Metric.sphere (0 : E) 1 \ ⋃ c ∈ Cfin, ball (c : E) (r₀ / 3)
  have hK_cpt : IsCompact K :=
    (isCompact_sphere (0 : E) 1).diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hK_pos : ∀ x ∈ K, 0 < ‖tanFDeriv x (fderiv ℝ Fcut x)‖ := by
    intro x hx
    have hx_sph : x ∈ Metric.sphere (0 : E) 1 := hx.1
    let θ : Metric.sphere (0 : E) 1 := ⟨x, hx_sph⟩
    have hx_not_C : θ ∉ C := fun hθ ↦ hx.2 <| mem_iUnion₂.mpr
      ⟨θ, (hCfin_mem θ).mpr hθ, mem_ball_self (by positivity)⟩
    have hFcut_nhds : Fcut =ᶠ[𝓝 x] sqdHomog P y ε :=
      hFcut_ann x (by rw [mem_sphere_zero_iff_norm.mp hx_sph]; norm_num)
        (by rw [mem_sphere_zero_iff_norm.mp hx_sph]; norm_num)
    have hfd_eq : fderiv ℝ Fcut x = fderiv ℝ (sqdHomog P y ε) x := hFcut_nhds.fderiv_eq
    refine norm_pos_iff.mpr fun h0 ↦ hx_not_C ?_
    have hsqd_d : DifferentiableAt ℝ (sqdHomog P y ε) (θ : E) :=
      (contDiffAt_one_sqdHomog hP.isCompact hP.convex (interior_subset hy.1) hε
        (ne_zero_of_mem_unit_sphere θ)).differentiableAt one_ne_zero
    have hsqd_eq : sqdRadial P y ε = sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) :=
      funext fun u ↦ (sqdHomog_coe_sphere P y ε u).symm
    dsimp only [C]
    rw [hsqd_eq, mem_criticalPoints_comp_coe_sphere_iff hsqd_d,
      ← tanFDeriv_eq_zero_iff_orthogonal θ]
    simpa [θ, hfd_eq] using h0
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, η ≤ ‖tanFDeriv x (fderiv ℝ Fcut x)‖ := by
    by_cases hKne : K.Nonempty
    · have hcont_tan : Continuous fun x : E ↦ ‖tanFDeriv x (fderiv ℝ Fcut x)‖ := by
        have h1 : Continuous (fderiv ℝ Fcut) := hFcut_c1.continuous_fderiv one_ne_zero
        have h2 : Continuous fun x : E ↦ fderiv ℝ Fcut x x := h1.clm_apply continuous_id
        have h3 : Continuous fun x : E ↦ tanFDeriv x (fderiv ℝ Fcut x) :=
          h1.sub (h2.smul (innerSL ℝ).continuous)
        exact h3.norm
      obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_cpt.exists_isMinOn hKne hcont_tan.continuousOn
      exact ⟨‖tanFDeriv x₀ (fderiv ℝ Fcut x₀)‖, hK_pos x₀ hx₀K, fun x hx ↦ hx₀min hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hKne] at hx⟩
  obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Metric.sphere (0 : E) 1, ‖fderiv ℝ χ x‖ ≤ M := by
    have hcont_χ : Continuous fun x : E ↦ ‖fderiv ℝ χ x‖ :=
      (hχ_cd.continuous_fderiv (by simp)).norm
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (m + 1))).mpr zero_le_one
    obtain ⟨x₁, _, hx₁max⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMaxOn hsph_ne hcont_χ.continuousOn
    exact ⟨max ‖fderiv ℝ χ x₁‖ 1, le_max_right _ _,
      fun x hx ↦ (hx₁max hx).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_ge, hM_le⟩ := hM_ex
  obtain ⟨Fδ, hFδ_cd, hFδ_val, hFδ_df⟩ :=
    exists_smooth_mollified_approx (μ := volume) hFcut_c1 hFcut_cs
      (by positivity : 0 < η / (8 * M)) (by positivity : 0 < η / 8)
  let G : E → ℝ := fun w ↦ χ w * Fcut w + (1 - χ w) * Fδ w
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ∃ c ∈ Cfin, w ∈ ball (c : E) r₀
    · obtain ⟨c, hc, hwc⟩ := hw
      have hev : Fcut =ᶠ[𝓝 w] sqdHomog P y ε := by
        filter_upwards [isOpen_ball.mem_nhds hwc] with u hu
        have hann := hball_ann c hc u hu
        exact hFcut_eq u hann.1.le hann.2.le
      have hFcut_cdw : ContDiffAt ℝ ∞ Fcut w := (hr₀_cd c hc w hwc).congr_of_eventuallyEq hev
      exact ((hχ_cd.contDiffAt.mul hFcut_cdw).add
        ((contDiffAt_const.sub hχ_cd.contDiffAt).mul hFδ_cd.contDiffAt))
    · push Not at hw
      let U : Set E := (⋃ c ∈ Cfin, closedBall (c : E) (2 * r₀ / 3))ᶜ
      have hU_open : IsOpen U :=
        (Cfin.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall).isOpen_compl
      have hwU : w ∈ U := by
        simp only [U, mem_compl_iff, mem_iUnion, mem_closedBall, not_exists]
        intro c hc hle
        have hlt : dist w (c : E) < r₀ := hle.trans_lt (by linarith)
        exact hw c hc (mem_ball.mpr hlt)
      have hev : G =ᶠ[𝓝 w] Fδ := by
        filter_upwards [hU_open.mem_nhds hwU] with u hu
        have hzero : χ u = 0 := hχ_zero_out u fun c hc ↦ by
          simp only [U, mem_compl_iff, mem_iUnion, mem_closedBall, not_exists, not_le] at hu
          exact (hu c hc).le
        simp [G, hzero]
      exact hFδ_cd.contDiffAt.congr_of_eventuallyEq hev
  let g : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦ G (θ : E)
  have hg_md : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ g := fun θ ↦
    hG_cd.contDiffAt.contMDiffAt.comp θ (contMDiff_coe_sphere θ)
  have hg_local : ∀ c ∈ Cfin, ∀ θ : Metric.sphere (0 : E) 1,
      (θ : E) ∈ ball (c : E) (r₀ / 3) → g =ᶠ[𝓝 θ] sqdRadial P y ε := by
    intro c hc θ hθ
    have hball_nhds : ∀ᶠ θ' : Metric.sphere (0 : E) 1 in 𝓝 θ, (θ' : E) ∈ ball (c : E) (r₀ / 3) :=
      continuous_subtype_val.continuousAt.eventually (isOpen_ball.mem_nhds hθ)
    filter_upwards [hball_nhds] with θ' hθ'
    have hχ1 : χ (θ' : E) = 1 := hχ_one c hc (θ' : E) hθ'
    have hnorm1 : ‖(θ' : E)‖ = 1 := norm_eq_of_mem_sphere θ'
    have hFcut1 : Fcut (θ' : E) = sqdHomog P y ε (θ' : E) :=
      hFcut_eq (θ' : E) (by rw [hnorm1]; norm_num) (by rw [hnorm1]; norm_num)
    simp [g, G, hχ1, hFcut1, sqdHomog_coe_sphere]
  have hcrit_not_K : ∀ θ ∈ TauCeti.criticalPoints (𝓡 m) g, (θ : E) ∉ K := by
    intro θ hθ_crit hθ_K
    have hx_sph : (θ : E) ∈ Metric.sphere (0 : E) 1 := θ.2
    have hG_fd : fderiv ℝ G (θ : E) =
        χ (θ : E) • fderiv ℝ Fcut (θ : E) + Fcut (θ : E) • fderiv ℝ χ (θ : E) +
          ((1 - χ (θ : E)) • fderiv ℝ Fδ (θ : E) +
            Fδ (θ : E) • (0 - fderiv ℝ χ (θ : E))) := by
      have h1 := (hχ_cd.contDiffAt (x := (θ : E))).differentiableAt (by simp) |>.hasFDerivAt
      have h2 := (hFcut_c1.contDiffAt (x := (θ : E))).differentiableAt (by simp) |>.hasFDerivAt
      have h3 := (hFδ_cd.contDiffAt (x := (θ : E))).differentiableAt (by simp) |>.hasFDerivAt
      have h4 := (hasFDerivAt_const (1 : ℝ) (θ : E)).sub h1
      exact ((h1.mul h2).add (h4.mul h3)).fderiv
    have hfd_diff : fderiv ℝ G (θ : E) - fderiv ℝ Fcut (θ : E) =
        (1 - χ (θ : E)) • (fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E)) +
          (Fcut (θ : E) - Fδ (θ : E)) • fderiv ℝ χ (θ : E) := by
      rw [hG_fd]
      ext v
      simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
      ring
    have hχ_bd := hχ_Icc (θ : E)
    have h1mχ_norm : |1 - χ (θ : E)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hχ_bd.2])]
      linarith [hχ_bd.1]
    have hval_bd : |Fcut (θ : E) - Fδ (θ : E)| < η / (8 * M) := by
      rw [abs_sub_comm]; exact hFδ_val (θ : E) hx_sph
    have hdf_bd : ‖fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E)‖ < η / 8 := hFδ_df (θ : E) hx_sph
    have hM_bd : ‖fderiv ℝ χ (θ : E)‖ ≤ M := hM_le (θ : E) hx_sph
    have hdiff_bd : ‖fderiv ℝ G (θ : E) - fderiv ℝ Fcut (θ : E)‖ ≤ η / 4 := by
      rw [hfd_diff]
      have h1 : ‖(1 - χ (θ : E)) • (fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E))‖ ≤ η / 8 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |1 - χ (θ : E)| * ‖fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E)‖
            ≤ 1 * (η / 8) := mul_le_mul h1mχ_norm hdf_bd.le (norm_nonneg _) zero_le_one
          _ = η / 8 := one_mul _
      have h2 : ‖(Fcut (θ : E) - Fδ (θ : E)) • fderiv ℝ χ (θ : E)‖ ≤ η / 8 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |Fcut (θ : E) - Fδ (θ : E)| * ‖fderiv ℝ χ (θ : E)‖
            ≤ (η / (8 * M)) * M := mul_le_mul hval_bd.le hM_bd (norm_nonneg _) (by positivity)
          _ = η / 8 := by field_simp [show M ≠ 0 by linarith]
      calc ‖(1 - χ (θ : E)) • (fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E)) +
            (Fcut (θ : E) - Fδ (θ : E)) • fderiv ℝ χ (θ : E)‖
          ≤ ‖(1 - χ (θ : E)) • (fderiv ℝ Fδ (θ : E) - fderiv ℝ Fcut (θ : E))‖ +
            ‖(Fcut (θ : E) - Fδ (θ : E)) • fderiv ℝ χ (θ : E)‖ := norm_add_le _ _
        _ ≤ η / 8 + η / 8 := add_le_add h1 h2
        _ = η / 4 := by ring
    have htan_diff : ‖tanFDeriv (θ : E) (fderiv ℝ G (θ : E)) -
        tanFDeriv (θ : E) (fderiv ℝ Fcut (θ : E))‖ ≤ η / 2 := by
      rw [tanFDeriv_sub]
      calc ‖tanFDeriv (θ : E) (fderiv ℝ G (θ : E) - fderiv ℝ Fcut (θ : E))‖
          ≤ 2 * ‖fderiv ℝ G (θ : E) - fderiv ℝ Fcut (θ : E)‖ :=
            norm_tanFDeriv_le (norm_eq_of_mem_sphere θ) _
        _ ≤ 2 * (η / 4) := by gcongr
        _ = η / 2 := by ring
    have htan_G_zero : tanFDeriv (θ : E) (fderiv ℝ G (θ : E)) = 0 := by
      rw [tanFDeriv_eq_zero_iff_orthogonal θ]
      have hG_diff : DifferentiableAt ℝ G (θ : E) := hG_cd.contDiffAt.differentiableAt (by simp)
      exact (mem_criticalPoints_comp_coe_sphere_iff hG_diff).mp hθ_crit
    have hη_le_θ := hη_le (θ : E) hθ_K
    rw [htan_G_zero, zero_sub, norm_neg] at htan_diff
    linarith
  have hcrit_eq : TauCeti.criticalPoints (𝓡 m) g = C := by
    ext θ
    refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
    · have hnotK := hcrit_not_K θ hθ
      have hmem : (θ : E) ∈ ⋃ c ∈ Cfin, ball (c : E) (r₀ / 3) := by
        by_contra hnot
        exact hnotK ⟨θ.2, hnot⟩
      obtain ⟨c, hc, hθc⟩ := mem_iUnion₂.mp hmem
      have hev := hg_local c hc θ hθc
      rw [TauCeti.mem_criticalPoints, ← hev.mvfderiv_eq]
      exact TauCeti.mem_criticalPoints.mp hθ
    · have hc : θ ∈ Cfin := (hCfin_mem θ).mpr hθ
      have hev := hg_local θ hc θ (mem_ball_self (by positivity))
      rw [TauCeti.mem_criticalPoints, hev.mvfderiv_eq]
      exact TauCeti.mem_criticalPoints.mp hθ
  have hev_crit : ∀ θ ∈ TauCeti.criticalPoints (𝓡 m) g, g =ᶠ[𝓝 θ] sqdRadial P y ε := by
    intro θ hθ
    rw [hcrit_eq] at hθ
    exact hg_local θ ((hCfin_mem θ).mpr hθ) θ (mem_ball_self (by positivity))
  have hmorse : TauCeti.IsMorse (𝓡 m) g := by
    rw [TauCeti.isMorse_iff]
    refine ⟨hg_md, fun θ hcrit ↦ ?_⟩
    have hθ_crit : θ ∈ TauCeti.criticalPoints (𝓡 m) g :=
      TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mpr hcrit
    have hθ_C : θ ∈ C := hcrit_eq ▸ hθ_crit
    exact (isManifoldNondegenerateCriticalPoint_sqdRadial hP hy hε hθ_C).congr_of_eventuallyEq
      (hev_crit θ hθ_crit).symm
  exact ⟨g, hmorse, hcrit_eq, hev_crit⟩

/-- If a smooth function `g : S^m → ℝ` has the same critical set as `sqdRadial P y ε` and agrees
with `sqdRadial P y ε` in a neighborhood of every critical point, then its critical count in every
index `i` equals `(criticalCountOfIndex P y i : ℕ∞)`. -/
theorem criticalCount_eq_criticalCountOfIndex_of_eventuallyEq {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ}
    (hcrit : TauCeti.criticalPoints (𝓡 m) g = TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε))
    (hev : ∀ θ ∈ TauCeti.criticalPoints (𝓡 m) g, g =ᶠ[𝓝 θ] sqdRadial P y ε) (i : ℕ) :
    TauCeti.criticalCount (𝓡 m) g i = (criticalCountOfIndex P y i : ℕ∞) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  rw [← criticalCount_sqdRadial_eq_criticalCountOfIndex hP hy hε i,
    TauCeti.criticalCount_def, TauCeti.criticalCount_def]
  congr 1
  ext θ
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hcrit ▸ h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hcrit.symm ▸ h1, ?_⟩⟩
  · rwa [← TauCeti.manifoldMorseIndex_congr_of_eventuallyEq (hev θ h1)]
  · have h1' : θ ∈ TauCeti.criticalPoints (𝓡 m) g := hcrit.symm ▸ h1
    rwa [TauCeti.manifoldMorseIndex_congr_of_eventuallyEq (hev θ h1')]

end SmoothCutoffAndMollifier

section MorseInequalitiesProp

/-- The `i`-th real singular Betti number of the unit sphere $S^{n-1} \subset \mathbb{R}^n$
for $n \ge 1$. -/
theorem bettiNumber_sphere_euclideanSpace {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    TauCeti.bettiNumber ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) i =
      (if i = n - 1 then 1 else 0) + (if i = 0 then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [TauCeti.bettiNumber_def, ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (M := ModuleCat.of ℝ ℝ) (d := m) (finrank_euclideanSpace_fin)]
  simp [Module.finrank_self]

/-- **Euler-characteristic identity** (Proposition `\label{PropMorseCount}` (2)):
for any convex polytope $P \subset \mathbb{R}^n$ ($n \ge 1$) and generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$,
$$\sum_{i=0}^{n-1} (-1)^i m_i = 1 + (-1)^{n-1}.$$ -/
theorem sum_neg_one_pow_mul_criticalCountOfIndex {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (criticalCountOfIndex P y i : ℤ) =
      1 + (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨g, hmorse, hcrit, hev⟩ :=
    exists_isMorse_same_criticalPoints_sqdRadial hP hy zero_lt_one
  have hc (i : ℕ) :
      (TauCeti.criticalCount (𝓡 m) g i).toNat = criticalCountOfIndex P y i := by
    rw [criticalCount_eq_criticalCountOfIndex_of_eventuallyEq hP hy zero_lt_one hcrit hev i,
      ENat.toNat_natCast]
  have heuler := TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_eq
    (k := ℝ) (V := ModuleCat.of ℝ ℝ) hmorse (n := m) (by simp)
  have hV : Module.finrank ℝ (ModuleCat.of ℝ ℝ) = 1 := by simp
  have hbetti (i : ℕ) :
      Module.finrank ℝ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
            (ModuleCat.of ℝ ℝ)).obj
              (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))) =
        (if i = m then 1 else 0) + (if i = 0 then 1 else 0) := by
    rw [← TauCeti.bettiNumber_def ℝ _ i]
    simpa only [Nat.add_sub_cancel] using
      bettiNumber_sphere_euclideanSpace (by omega : 1 ≤ m + 1) i
  simp only [hc, hV, Nat.cast_one, one_mul, hbetti] at heuler
  have hsum_betti :
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
          (((if i = m then 1 else 0) + if i = 0 then 1 else 0 : ℕ) : ℤ) =
        1 + (-1 : ℤ) ^ m := by
    have hsplit :
        ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i *
            (((if i = m then 1 else 0) + if i = 0 then 1 else 0 : ℕ) : ℤ) =
          (∑ i ∈ Finset.range (m + 1), (if i = m then (-1 : ℤ) ^ i else 0)) +
            ∑ i ∈ Finset.range (m + 1), (if i = 0 then (-1 : ℤ) ^ i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h,
      pow_zero, add_comm]
  rw [hsum_betti] at heuler
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using heuler.symm

/-- **Strong Morse inequalities** (in Betti-number form) for concurrent normals of a convex
polytope $P \subset \mathbb{R}^n$ at a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$. -/
theorem strong_morse_inequality_bettiNumber_criticalCountOfIndex {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) *
        (TauCeti.bettiNumber ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) i : ℤ) ≤
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (criticalCountOfIndex P y i : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨g, hmorse, hcrit, hev⟩ :=
    exists_isMorse_same_criticalPoints_sqdRadial hP hy zero_lt_one
  have hc (i : ℕ) :
      (TauCeti.criticalCount (𝓡 m) g i).toNat = criticalCountOfIndex P y i := by
    rw [criticalCount_eq_criticalCountOfIndex_of_eventuallyEq hP hy zero_lt_one hcrit hev i,
      ENat.toNat_natCast]
  have hstrong := TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le
    (k := ℝ) (V := ModuleCat.of ℝ ℝ) hmorse k
  have hV : Module.finrank ℝ (ModuleCat.of ℝ ℝ) = 1 := by simp
  simp only [hc, hV, Nat.cast_one, one_mul] at hstrong
  simpa only [TauCeti.bettiNumber_def] using hstrong

/-- **Strong Morse inequalities** (Proposition `\label{PropMorseCount}` (3)):
for every convex polytope $P \subset \mathbb{R}^n$ ($n \ge 1$), generic
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and degree $k \in \mathbb{N}$,
$$\sum_{i=0}^k (-1)^{k-i} b_i(S^{n-1}) \le \sum_{i=0}^k (-1)^{k-i} m_i.$$ -/
theorem strong_morse_inequality_criticalCountOfIndex {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) *
        ((if i = n - 1 then (1 : ℤ) else 0) + if i = 0 then 1 else 0) ≤
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * (criticalCountOfIndex P y i : ℤ) := by
  have h := strong_morse_inequality_bettiNumber_criticalCountOfIndex hn hP hy k
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h
  rw [bettiNumber_sphere_euclideanSpace hn i]
  push_cast
  rfl

/-- **Weak Morse inequalities** (in Betti-number form) for concurrent normals of a convex polytope
$P \subset \mathbb{R}^n$ at a generic interior point. -/
theorem weak_morse_inequality_bettiNumber_criticalCountOfIndex {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) (i : ℕ) :
    TauCeti.bettiNumber ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) i ≤
      criticalCountOfIndex P y i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨g, hmorse, hcrit, hev⟩ :=
    exists_isMorse_same_criticalPoints_sqdRadial hP hy zero_lt_one
  have hc : (TauCeti.criticalCount (𝓡 m) g i).toNat = criticalCountOfIndex P y i := by
    rw [criticalCount_eq_criticalCountOfIndex_of_eventuallyEq hP hy zero_lt_one hcrit hev i,
      ENat.toNat_natCast]
  have hweak := hmorse.finrank_singularHomology_le (ModuleCat.of ℝ ℝ) i
  have hV : Module.finrank ℝ (ModuleCat.of ℝ ℝ) = 1 := by simp
  rw [hc, hV, mul_one] at hweak
  simpa only [TauCeti.bettiNumber_def] using hweak

/-- **Weak Morse inequalities** (Proposition `\label{PropMorseCount}` (3)):
for every convex polytope $P \subset \mathbb{R}^n$ ($n \ge 1$), generic
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and index $i \in \mathbb{N}$,
$b_i(S^{n-1}) \le m_i$. -/
theorem weak_morse_inequality_criticalCountOfIndex {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) (i : ℕ) :
    (if i = n - 1 then 1 else 0) + (if i = 0 then 1 else 0) ≤ criticalCountOfIndex P y i := by
  simpa only [bettiNumber_sphere_euclideanSpace hn i] using
    weak_morse_inequality_bettiNumber_criticalCountOfIndex hn hP hy i

/-- Every generic interior point has at least one local minimum ($m_0 \ge 1$). -/
theorem one_le_criticalCountOfIndex_zero {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    1 ≤ criticalCountOfIndex P y 0 := by
  have h := weak_morse_inequality_criticalCountOfIndex hn hP hy 0
  split_ifs at h <;> omega

/-- Every generic interior point has at least one critical point of top index ($m_{n-1} \ge 1$). -/
theorem one_le_criticalCountOfIndex_sub_one {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    1 ≤ criticalCountOfIndex P y (n - 1) := by
  have h := weak_morse_inequality_criticalCountOfIndex hn hP hy (n - 1)
  split_ifs at h <;> omega

/-- In dimension $n = 1$, every generic interior point has at least two local minima
($m_0 \ge 2$). -/
theorem two_le_criticalCountOfIndex_zero_of_dim_one
    {P : Set (EuclideanSpace ℝ (Fin 1))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ interior P \ bifurcationSet P) :
    2 ≤ criticalCountOfIndex P y 0 := by
  have h := weak_morse_inequality_criticalCountOfIndex le_rfl hP hy 0
  split_ifs at h <;> omega

/-- **First-to-zero Morse inequality** (Proposition `\label{PropMorseCount}` (3)):
for $n \ge 2$, a convex polytope $P \subset \mathbb{R}^n$, and a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, $m_1 \ge m_0 - 1$ (written $m_0 \le m_1 + 1$). -/
theorem criticalCountOfIndex_one_ge_zero_sub_one {n : ℕ} (hn : 2 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    criticalCountOfIndex P y 0 ≤ criticalCountOfIndex P y 1 + 1 := by
  have hstrong := strong_morse_inequality_criticalCountOfIndex (by omega : 1 ≤ n) hP hy 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hstrong
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hstrong
  simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, one_mul, neg_one_mul] at hstrong
  split_ifs at hstrong <;> omega

/-- **Parity of concurrent normals for generic interior points** (`ConcNormals.tex`, line 332):
for every $n \ge 1$, convex polytope $P \subset \mathbb{R}^n$, and generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, $n(P, y)$ is even. -/
theorem even_normalCount_of_isGeneric {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P \ bifurcationSet P) :
    Even (normalCount P y) := by
  have hsum : (normalCount P y : ℤ) =
      ∑ i ∈ Finset.range n, (criticalCountOfIndex P y i : ℤ) := by
    exact_mod_cast normalCount_eq_sum_criticalCountOfIndex hn hP hy.1
  have heuler := sum_neg_one_pow_mul_criticalCountOfIndex hn hP hy
  have hdiff : (normalCount P y : ℤ) =
      (1 + (-1 : ℤ) ^ (n - 1)) +
        ∑ i ∈ Finset.range n, (1 - (-1 : ℤ) ^ i) * (criticalCountOfIndex P y i : ℤ) := by
    rw [hsum, ← heuler, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heven_pow (k : ℕ) : Even (1 + (-1 : ℤ) ^ k) := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]; exact ⟨1, rfl⟩
    · rw [hk.neg_one_pow]; exact ⟨0, rfl⟩
  have heven_sub (k : ℕ) : Even (1 - (-1 : ℤ) ^ k) := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]; exact ⟨0, rfl⟩
    · rw [hk.neg_one_pow]; exact ⟨1, by ring⟩
  have heven_int : Even (normalCount P y : ℤ) := by
    rw [hdiff]
    exact (heven_pow (n - 1)).add (Finset.even_sum _ fun i _ ↦ (heven_sub i).mul_right _)
  exact (Int.even_natCast (normalCount P y)).mp heven_int

end MorseInequalitiesProp

section DimOneCounterexample

/-- **Dimension-one sharpness witness for Proposition `\label{PropMorseCount}`(3)**:
for $P = [0, 1] \subset \mathbb{R}^1$ and $y = 1/2$, $P$ is a convex polytope,
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$ is generic, $m_0 = 2$, and $m_1 = 0$, so
$m_1 + 1 < m_0$ (demonstrating that $n \ge 2$ is essential for $m_1 \ge m_0 - 1$). -/
theorem morse_inequality_dim_one_counterexample :
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    Convex.IsPolytope P ∧ y ∈ interior P \ bifurcationSet P ∧
      criticalCountOfIndex P y 0 = 2 ∧ criticalCountOfIndex P y 1 = 0 ∧
      criticalCountOfIndex P y 1 + 1 < criticalCountOfIndex P y 0 := by
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let v₀ : EuclideanSpace ℝ (Fin 1) := 0
  let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv₀_ne_v₁ : v₀ ≠ v₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [v₀, v₁] at this
  have hP_seg : P = segment ℝ v₀ v₁ := by
    ext x
    simp only [P, Set.mem_ofPred_eq, Set.mem_Icc, segment_eq_image, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, ?_⟩
    · ext i; fin_cases i; simp [v₀, v₁]
    · rintro ⟨t, ht, rfl⟩
      simp [v₀, v₁, ht.1, ht.2]
  have hP_poly : Convex.IsPolytope P := by
    rw [hP_seg]
    exact Convex.isPolytope_segment v₀ v₁
  have hy_int : y ∈ interior P := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    refine mem_interior.mpr ⟨{x | 0 < x 0 ∧ x 0 < 1}, ?_, ?_, ?_⟩
    · rintro x ⟨h0, h1⟩; exact ⟨h0.le, h1.le⟩
    · exact (isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)
    · simp only [Set.mem_ofPred_eq, y]; norm_num
  have hfront : frontier P = {v₀, v₁} := by
    ext x
    rw [frontier, hP_poly.isCompact.isClosed.closure_eq, Set.mem_sdiff]
    refine ⟨fun ⟨hxP, hx_ni⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hnot : ¬ (0 < x 0 ∧ x 0 < 1) := by
        intro hlt
        have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 :=
          PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
        exact hx_ni (mem_interior.mpr ⟨{z | 0 < z 0 ∧ z 0 < 1},
          fun _ h ↦ ⟨h.1.le, h.2.le⟩,
          (isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const), hlt⟩)
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by
        rcases hxP with ⟨h0, h1⟩
        by_contra hne
        push Not at hne
        exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
      rcases hx0 with hx0 | hx1
      · left; ext i; fin_cases i; simp [v₀, hx0]
      · right; ext i; fin_cases i; simp [v₁, hx1]
    · rcases hx with rfl | rfl
      · refine ⟨by simp [P, v₀], fun hv₀ ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀
        let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(r / 2))
        have hwP : w ∈ P := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
          simp only [Real.norm_eq_abs, w, abs_neg]
          rw [Real.sqrt_sq (by positivity), abs_div, abs_of_pos hr]
          norm_num
          linarith
        have := hwP.1
        simp [w] at this
        linarith
      · refine ⟨by simp [P, v₁], fun hv₁ ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v₁ hv₁
        let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1 + r / 2)
        have hwP : w ∈ P := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
          simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hwv₁ : w.ofLp 0 - v₁.ofLp 0 = r / 2 := by dsimp [w, v₁]; ring
          rw [hwv₁, Real.sqrt_sq (by positivity)]
          linarith
        have := hwP.2
        simp [w] at this
        linarith
  have hinner_eq (a b : EuclideanSpace ℝ (Fin 1)) : ⟪a, b⟫ = a 0 * b 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      mul_comm]
  have hy0 : y 0 = 1 / 2 := rfl
  have hv₀0 : v₀ 0 = 0 := rfl
  have hv₁0 : v₁ 0 = 1 := rfl
  have hv₀_sub_y : (v₀ - y) 0 = -(1 / 2 : ℝ) := by
    change v₀ 0 - y 0 = _
    rw [hv₀0, hy0]
    ring
  have hv₁_sub_y : (v₁ - y) 0 = 1 / 2 := by
    change v₁ 0 - y 0 = _
    rw [hv₁0, hy0]
    norm_num
  have hy_sub_v₀ : (y - v₀) 0 = 1 / 2 := by
    change y 0 - v₀ 0 = _
    rw [hy0, hv₀0, sub_zero]
  have hy_sub_v₁ : (y - v₁) 0 = -(1 / 2 : ℝ) := by
    change y 0 - v₁ 0 = _
    rw [hy0, hv₁0]
    norm_num
  have hnb : normalBases P y = {v₀, v₁} := by
    ext z
    rw [mem_normalBases_iff, isNormalBase_def]
    refine ⟨fun ⟨hzf, _⟩ ↦ hfront ▸ hzf, fun hz ↦ ?_⟩
    have hzf : z ∈ frontier P := hfront ▸ hz
    refine ⟨hzf, fun hzy ↦ hzf.2 (hzy ▸ hy_int), ?_⟩
    rw [mem_innerNormalCone_iff
      (Set.singleton_subset_iff.mpr (hP_poly.isCompact.isClosed.closure_eq ▸ hzf.1))]
    intro u hu p hp
    rw [Set.mem_singleton_iff] at hu
    subst hu
    rcases hz with rfl | rfl
    · rw [hinner_eq]
      have hp0 : 0 ≤ p 0 := hp.1
      have hsub : (p - v₀) 0 = p 0 := by change p 0 - v₀ 0 = p 0; rw [hv₀0, sub_zero]
      rw [hsub, hy_sub_v₀]
      linarith
    · rw [hinner_eq]
      have hp1 : p 0 ≤ 1 := hp.2
      have hsub : (p - v₁) 0 = p 0 - 1 := by change p 0 - v₁ 0 = p 0 - 1; rw [hv₁0]
      rw [hsub, hy_sub_v₁]
      linarith
  have hmin_v₀ : Convex.minimalFace P v₀ = {v₀} ∧
      Convex.minimalFace P v₀ = Convex.supportFaceSet P (v₀ - y) := by
    have hsupp : Convex.supportFaceSet P (v₀ - y) = {v₀} := by
      ext x
      rw [Convex.mem_supportFaceSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxP, hmax⟩ ↦ ?_, ?_⟩
      · have hle := hmax v₀ (by simp [P, v₀])
        rw [hinner_eq, hinner_eq, hv₀0, hv₀_sub_y] at hle
        have hx0 : x 0 = 0 := by linarith [hxP.1]
        ext i; fin_cases i; exact hx0
      · rintro rfl
        refine ⟨by simp [P, v₀], fun p hp ↦ ?_⟩
        rw [hinner_eq, hinner_eq, hv₀0, hv₀_sub_y]
        linarith [hp.1]
    have hface : Convex.IsFace P ({v₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
      hsupp ▸ Convex.isFace_supportFaceSet P (v₀ - y)
    have hmin_eq : Convex.minimalFace P v₀ = {v₀} :=
      Subset.antisymm (Convex.minimalFace_subset hface rfl)
        (Set.singleton_subset_iff.mpr (Convex.mem_minimalFace P v₀))
    exact ⟨hmin_eq, hmin_eq.trans hsupp.symm⟩
  have hmin_v₁ : Convex.minimalFace P v₁ = {v₁} ∧
      Convex.minimalFace P v₁ = Convex.supportFaceSet P (v₁ - y) := by
    have hsupp : Convex.supportFaceSet P (v₁ - y) = {v₁} := by
      ext x
      rw [Convex.mem_supportFaceSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxP, hmax⟩ ↦ ?_, ?_⟩
      · have hle := hmax v₁ (by simp [P, v₁])
        rw [hinner_eq, hinner_eq, hv₁0, hv₁_sub_y] at hle
        have hx1 : x 0 = 1 := by linarith [hxP.2]
        ext i; fin_cases i; exact hx1
      · rintro rfl
        refine ⟨by simp [P, v₁], fun p hp ↦ ?_⟩
        rw [hinner_eq, hinner_eq, hv₁0, hv₁_sub_y]
        linarith [hp.2]
    have hface : Convex.IsFace P ({v₁} : Set (EuclideanSpace ℝ (Fin 1))) :=
      hsupp ▸ Convex.isFace_supportFaceSet P (v₁ - y)
    have hmin_eq : Convex.minimalFace P v₁ = {v₁} :=
      Subset.antisymm (Convex.minimalFace_subset hface rfl)
        (Set.singleton_subset_iff.mpr (Convex.mem_minimalFace P v₁))
    exact ⟨hmin_eq, hmin_eq.trans hsupp.symm⟩
  have hy_not_bif : y ∉ bifurcationSet P := by
    rw [← isGenericInteriorPoint_iff_notMem_bifurcationSet hP_poly hy_int,
      isGenericInteriorPoint_def]
    refine ⟨hy_int, fun z hz ↦ ?_⟩
    rw [hnb] at hz
    rcases hz with rfl | rfl
    · exact ⟨by rw [hmin_v₀.1]; simp, hmin_v₀.2⟩
    · exact ⟨by rw [hmin_v₁.1]; simp, hmin_v₁.2⟩
  have hidx_v₀ : morseIndexOfFace 1 (Convex.minimalFace P v₀) = 0 := by
    rw [morseIndexOfFace_def, hmin_v₀.1, vectorSpan_singleton, finrank_bot]
  have hidx_v₁ : morseIndexOfFace 1 (Convex.minimalFace P v₁) = 0 := by
    rw [morseIndexOfFace_def, hmin_v₁.1, vectorSpan_singleton, finrank_bot]
  have hm0 : criticalCountOfIndex P y 0 = 2 := by
    have hset : criticalBasesOfIndex P y 0 = {v₀, v₁} := by
      ext z
      rw [mem_criticalBasesOfIndex_iff, hnb]
      refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
      rcases hz with rfl | rfl
      · exact hidx_v₀
      · exact hidx_v₁
    rw [criticalCountOfIndex_def, hset, Set.ncard_pair hv₀_ne_v₁]
  have hm1 : criticalCountOfIndex P y 1 = 0 := by
    have hset : criticalBasesOfIndex P y 1 = ∅ := by
      ext z
      rw [mem_criticalBasesOfIndex_iff, hnb]
      simp only [Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl)
      · rw [hidx_v₀]; exact zero_ne_one
      · rw [hidx_v₁]; exact zero_ne_one
    rw [criticalCountOfIndex_def, hset, Set.ncard_empty]
  have hlt : criticalCountOfIndex P y 1 + 1 < criticalCountOfIndex P y 0 := by
    rw [hm0, hm1]
    decide
  exact ⟨hP_poly, ⟨hy_int, hy_not_bif⟩, hm0, hm1, hlt⟩

end DimOneCounterexample

end Papers.arxiv_2406_01773
