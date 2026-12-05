module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meshal Abuqrais, Davide Pigoli, "A
   Riemannian covariance for manifold-valued data", arXiv:2410.06164v1 (arXiv:2410.06164),
   https://arxiv.org/abs/2410.06164. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06164.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Strong Consistency of Sample Riemannian Covariance and Correlation

This module formalizes Lemma 4.2, Theorem 4.3, and Corollary 4.4 of Meshal Abuqrais and Davide
Pigoli, *"A Riemannian covariance for manifold-valued data"* (`arXiv:2410.06164v1`), under
standard Lean axioms:

* **Lemma 4.2 (`ae_eventually_mem_eball_and_tendsto_riemannianBallLog`,
  `ae_tendsto_orthonormalBasis_riemannianBallLog`,
  `ae_tendsto_normalOrthonormalBasis_riemannianBallLog`)**: for an `M`-valued random variable `X`
  compactly supported in an open geodesic ball `Metric.ball p r` with
  `ENNReal.ofReal r < injectivityRadiusAt I M p` and a random base-point sequence `pSeq n`
  converging almost surely to `p`, `X` eventually lies in the open injectivity ball at `pSeq n`
  almost surely and the variable-base logarithm `riemannianBallLog I M (pSeq n a) (X a)` converges
  almost surely to `riemannianBallLog I M p (X a)` both in `TangentBundle I M` and in coordinates
  with respect to any smooth local orthonormal frame (in particular, the normal orthonormal frame
  induced by an orthonormal basis of `TangentSpace I p`).
* **Theorem 4.3 (`ae_tendsto_sampleCrossCovMatrix`,
  `ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis`, `ae_tendsto_sampleRcov`)**: for an
  independent and identically distributed paired sample `(X k, Y k)` compactly supported in
  `Metric.ball p r` (`r < \mathrm{inj}(p)`) on a compact smooth Riemannian manifold `M` and a
  random base-point sequence `pSeq N` converging almost surely to `p`, the empirical
  cross-covariance matrix `sampleCrossCovMatrix` converges almost surely to
  `riemannianCrossCovMatrix`, and its coordinate-free trace `sampleRcov` converges almost surely to
  `rcov`. The proof follows the paper's two-step decomposition combining Etemadi's strong law of
  large numbers at fixed base `p` with uniform-in-`k` variable-base Cesàro perturbation bounds on
  compact product balls.
* **Corollary 4.4 (`ae_tendsto_sampleCrossCorrMatrix`,
  `ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis`, `ae_tendsto_sampleRcorr`)**: under
  non-degenerate population self-covariances `0 < rcov I M P (X 0) (X 0) p` and
  `0 < rcov I M P (Y 0) (Y 0) p`, the empirical cross-correlation matrix `sampleCrossCorrMatrix`
  and coordinate-free correlation `sampleRcorr` converge almost surely to
  `riemannianCrossCorrMatrix` and `rcorr`.
-/

public section

open Bundle Filter Finset Function Manifold MeasureTheory Metric ProbabilityTheory
open RiemannianGeometry Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2410_06164

/-! ### 1. Lemma 4.2: Almost-Sure Convergence of the Variable-Base Logarithm -/

section VariableBaseLogConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- **Lemma 4.2 (Tangent-bundle form)**: if `X` is compactly supported in a sub-injectivity
geodesic ball `Metric.ball p r` (`ENNReal.ofReal r < injectivityRadiusAt I M p`) and `pSeq n`
converges almost surely to `p`, then almost surely `X` eventually belongs to the open injectivity
ball at `pSeq n` and `⟨pSeq n a, riemannianBallLog I M (pSeq n a) (X a)⟩` converges to
`⟨p, riemannianBallLog I M p (X a)⟩` in `TangentBundle I M`. -/
theorem ae_eventually_mem_eball_and_tendsto_riemannianBallLog
    {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X : α → M} {p : M} {r : ℝ}
    (hsupp : IsCompactlySupportedInBall I M P X p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun n ↦ pSeq n a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      (∀ᶠ n in atTop, X a ∈ Metric.eball (pSeq n a) (injectivityRadiusAt I M (pSeq n a))) ∧
      Tendsto
        (fun n ↦ (⟨pSeq n a, riemannianBallLog I M (pSeq n a) (X a)⟩ : TangentBundle I M))
        atTop (𝓝 (⟨p, riemannianBallLog I M p (X a)⟩ : TangentBundle I M)) := by
  obtain ⟨hr, hlt, hX_ball⟩ := isCompactlySupportedInBall_iff.mp hsupp
  obtain ⟨_, _, U, hUo, hpU, hU, _⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog hr hlt
  filter_upwards [hX_ball, hp_seq] with a ha hp_a
  have hp_U : ∀ᶠ n in atTop, pSeq n a ∈ U := hp_a.eventually (hUo.mem_nhds hpU)
  refine ⟨?_, ?_⟩
  · filter_upwards [hp_U] with n hn
    exact (hU (pSeq n a) hn).2.2 ha
  · have ha_eb : X a ∈ Metric.eball p (injectivityRadiusAt I M p) := (hU p hpU).2.2 ha
    have hcont := continuousAt_riemannianBallLog_prod (I := I) (M := M) ha_eb
    exact hcont.tendsto.comp (hp_a.prodMk_nhds tendsto_const_nhds)

/-- **Lemma 4.2 (Orthonormal-frame coordinate form)**: if `e` is a smooth local orthonormal frame
on an open neighborhood `V` of `p`, `X` is compactly supported in `Metric.ball p r` with
`ENNReal.ofReal r < injectivityRadiusAt I M p`, and `pSeq n` converges almost surely to `p`, then
the coordinate vector `(e (pSeq n a)).repr (riemannianBallLog I M (pSeq n a) (X a))` converges
almost surely to `(e p).repr (riemannianBallLog I M p (X a))`. -/
theorem ae_tendsto_orthonormalBasis_riemannianBallLog
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α}
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    {X : α → M} {p : M} (hpV : p ∈ V) {r : ℝ}
    (hsupp : IsCompactlySupportedInBall I M P X p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun n ↦ pSeq n a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto (fun n ↦ (e (pSeq n a)).repr (riemannianBallLog I M (pSeq n a) (X a)))
        atTop (𝓝 ((e p).repr (riemannianBallLog I M p (X a)))) := by
  obtain ⟨hr, hlt, hX_ball⟩ := isCompactlySupportedInBall_iff.mp hsupp
  obtain ⟨_, _, U, _, hpU, hU, _⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog hr hlt
  filter_upwards [hX_ball, hp_seq] with a ha hp_a
  have ha_eb : X a ∈ Metric.eball p (injectivityRadiusAt I M p) := (hU p hpU).2.2 ha
  have hcont := continuousAt_orthonormalBasis_riemannianBallLog_prod hV he hpV ha_eb
  exact hcont.tendsto.comp (hp_a.prodMk_nhds tendsto_const_nhds)

/-- **Lemma 4.2 (Normal orthonormal frame specialization)**: for any orthonormal basis `b` of
`TangentSpace I p`, coordinates of `riemannianBallLog I M (pSeq n a) (X a)` in the normal
orthonormal frame `(isNormalDomain_injectivityBall p).normalOrthonormalBasis b` converge almost
surely to `b.repr (riemannianBallLog I M p (X a))`. -/
theorem ae_tendsto_normalOrthonormalBasis_riemannianBallLog
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} {X : α → M} {p : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {r : ℝ}
    (hsupp : IsCompactlySupportedInBall I M P X p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun n ↦ pSeq n a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun n ↦
          ((isNormalDomain_injectivityBall p).normalOrthonormalBasis b (pSeq n a)).repr
            (riemannianBallLog I M (pSeq n a) (X a)))
        atTop (𝓝 (b.repr (riemannianBallLog I M p (X a)))) := by
  have hN := isNormalDomain_injectivityBall (I := I) (M := M) p
  have htend := ae_tendsto_orthonormalBasis_riemannianBallLog hN.isOpen_image
    (hN.isLocalFrameOn_normalOrthonormalBasis b) hN.self_mem_image hsupp hp_seq
  rwa [hN.normalOrthonormalBasis_self b] at htend

end VariableBaseLogConvergence

/-! ### 2. Theorem 4.3: Strong Consistency of Sample Cross-Covariance and `sampleRcov` -/

section StrongConsistencyCovariance

/-- Indicator extension of a real-valued function continuous on an open set is measurable. -/
private theorem measurable_indicator_of_continuousOn_isOpen
    {X₀ : Type*} [TopologicalSpace X₀] [MeasurableSpace X₀] [OpensMeasurableSpace X₀]
    {B : Set X₀} (hB : IsOpen B) {f : X₀ → ℝ} (hf : ContinuousOn f B) :
    Measurable (B.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hpre : (B.indicator f) ⁻¹' U = (B ∩ f ⁻¹' U) ∪ Bᶜ := by
      ext x
      by_cases hx : x ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hB hU).measurableSet.union hB.measurableSet.compl
  · have hpre : (B.indicator f) ⁻¹' U = B ∩ f ⁻¹' U := by
      ext x
      by_cases hx : x ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hB hU).measurableSet

/-- **Cesàro perturbation lemma** (Equations (11)–(13)): if `|aSeq N k - cSeq k| < ε` eventually
in `N` uniformly for all `k < N`, and the Cesàro mean of `cSeq` converges to `L`, then the Cesàro
mean of `aSeq N` also converges to `L`. -/
private theorem tendsto_cesaro_of_uniform_sub
    {aSeq : ℕ → ℕ → ℝ} {cSeq : ℕ → ℝ} {L : ℝ}
    (hunif : ∀ ε > 0, ∀ᶠ N in atTop, ∀ k < N, |aSeq N k - cSeq k| < ε)
    (hc : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, cSeq k) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, aSeq N k) atTop (𝓝 L) := by
  have hdiff : Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, aSeq N k) -
          (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, cSeq k))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif ε hε)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_ge : N₀ ≤ N := (le_max_left N₀ 1).trans hN
    have hN_pos : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN_pos)
    rw [Real.dist_eq, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum_lt : |∑ k ∈ Finset.range N, (aSeq N k - cSeq k)| < (N : ℝ) * ε := by
      calc |∑ k ∈ Finset.range N, (aSeq N k - cSeq k)|
          ≤ ∑ k ∈ Finset.range N, |aSeq N k - cSeq k| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _k ∈ Finset.range N, ε := by
            refine Finset.sum_lt_sum_of_nonempty
              (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hN_pos)) fun k hk ↦ ?_
            exact hN₀ N hN_ge k (Finset.mem_range.mp hk)
        _ = (N : ℝ) * ε := by simp [nsmul_eq_mul]
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N, (aSeq N k - cSeq k)|
        < (N : ℝ)⁻¹ * ((N : ℝ) * ε) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (Nat.cast_pos.mpr hN_pos))
      _ = ε := inv_mul_cancel_left₀ hN_ne ε
  have hadd := hdiff.add hc
  rw [zero_add] at hadd
  exact hadd.congr fun _ ↦ sub_add_cancel _ _

/-- Self-paired `(X k, X k)` sample inherits pairwise independence and identical distribution from
`(X k, Y k)`. -/
private theorem indep_and_ident_self_left
    {α M₀ : Type*} [MeasurableSpace α] [MeasurableSpace M₀] {P : Measure α}
    {X Y : ℕ → α → M₀}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P) :
    (Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, X k₁ a)) (fun a ↦ (X k₂ a, X k₂ a)) P) ∧
    ∀ k, IdentDistrib (fun a ↦ (X k a, X k a)) (fun a ↦ (X 0 a, X 0 a)) P P := by
  have hm : Measurable (fun z : M₀ × M₀ ↦ (z.1, z.1)) := measurable_fst.prodMk measurable_fst
  exact ⟨fun k₁ k₂ hne ↦ (hindep hne).comp hm hm, fun k ↦ (hident k).comp hm⟩

/-- Self-paired `(Y k, Y k)` sample inherits pairwise independence and identical distribution from
`(X k, Y k)`. -/
private theorem indep_and_ident_self_right
    {α M₀ : Type*} [MeasurableSpace α] [MeasurableSpace M₀] {P : Measure α}
    {X Y : ℕ → α → M₀}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P) :
    (Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (Y k₁ a, Y k₁ a)) (fun a ↦ (Y k₂ a, Y k₂ a)) P) ∧
    ∀ k, IdentDistrib (fun a ↦ (Y k a, Y k a)) (fun a ↦ (Y 0 a, Y 0 a)) P P := by
  have hm : Measurable (fun z : M₀ × M₀ ↦ (z.2, z.2)) := measurable_snd.prodMk measurable_snd
  exact ⟨fun k₁ k₂ hne ↦ (hindep hne).comp hm hm, fun k ↦ (hident k).comp hm⟩

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Almost-sure ball membership transfers across all indices `k : ℕ` of an identically distributed
paired sample. -/
private theorem ae_forall_mem_ball_of_identDistrib
    {α : Type*} [MeasurableSpace α] {P : Measure α}
    {X Y : ℕ → α → M}
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    {p : M} {r : ℝ}
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r) :
    ∀ᵐ a ∂P, ∀ k : ℕ, X k a ∈ Metric.ball p r ∧ Y k a ∈ Metric.ball p r := by
  rw [ae_all_iff]
  intro k
  obtain ⟨_, _, hX0⟩ := isCompactlySupportedInBall_iff.mp hsuppX
  obtain ⟨_, _, hY0⟩ := isCompactlySupportedInBall_iff.mp hsuppY
  have hXY0 : ∀ᵐ a ∂P, (X 0 a, Y 0 a) ∈ Metric.ball p r ×ˢ Metric.ball p r := hX0.and hY0
  have hmeas_prod : MeasurableSet (Metric.ball p r ×ˢ Metric.ball p r) :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  exact (hident k).symm.ae_snd hmeas_prod hXY0

variable [CompactSpace M]

/-- Single-coordinate truncated logarithm on `Metric.ball p r`, measurable on `M` and bounded in
absolute value by `r`. -/
private theorem measurable_and_abs_le_indicator_repr_riemannianBallLog
    {ι : Type*} [Fintype ι] {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i : ι) :
    Measurable ((Metric.ball p r).indicator fun x ↦ b.repr (riemannianBallLog I M p x) i) ∧
      ∀ x : M,
        |(Metric.ball p r).indicator (fun y ↦ b.repr (riemannianBallLog I M p y) i) x| ≤ r := by
  have hsub : Metric.ball p r ⊆ Metric.eball p (injectivityRadiusAt I M p) := by
    intro x hx
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_eball, edist_dist]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hx).trans hlt
  have hcont : ContinuousOn (fun x ↦ b.repr (riemannianBallLog I M p x) i) (Metric.ball p r) :=
    ((EuclideanSpace.proj i).continuous.comp b.repr.continuous).comp_continuousOn
      ((continuousOn_riemannianBallLog p).mono hsub)
  refine ⟨measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball hcont, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.ball p r
  · rw [Set.indicator_of_mem hx]
    have hx_eb : x ∈ Metric.eball p (injectivityRadiusAt I M p) := hsub hx
    calc |b.repr (riemannianBallLog I M p x) i|
        = ‖b.repr (riemannianBallLog I M p x) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖b.repr (riemannianBallLog I M p x)‖ := PiLp.norm_apply_le _ i
      _ = ‖riemannianBallLog I M p x‖ := LinearIsometryEquiv.norm_map _ _
      _ = dist p x := (dist_eq_norm_riemannianBallLog hx_eb).symm
      _ ≤ r := by rw [dist_comm]; exact (Metric.mem_ball.mp hx).le
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact hr.le

/-- Bochner integrability of `a ↦ riemannianBallLog I M p (Z a)` on a probability space when `Z`
is `P`-almost-everywhere measurable and compactly supported in `Metric.ball p r`. -/
private theorem integrable_riemannianBallLog_comp
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {Z : α → M} (hZ_meas : AEMeasurable Z P) {p : M} {r : ℝ}
    (hsupp : IsCompactlySupportedInBall I M P Z p r) :
    Integrable (fun a ↦ riemannianBallLog I M p (Z a)) P := by
  obtain ⟨hr, hlt, hZ_ball⟩ := isCompactlySupportedInBall_iff.mp hsupp
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I p)
  let f := fun i ↦
    (Metric.ball p r).indicator fun x : M ↦ b₀.repr (riemannianBallLog I M p x) i
  have hf : ∀ i, Measurable (f i) ∧ ∀ x : M, |f i x| ≤ r :=
    fun i ↦ measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b₀ i
  have hf_int : ∀ i, Integrable (fun a ↦ f i (Z a)) P := fun i ↦ by
    refine Integrable.of_bound
      ((hf i).1.aemeasurable.comp_aemeasurable hZ_meas).aestronglyMeasurable r
      (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hf i).2 (Z a)
  have hsum_int : Integrable (fun a ↦ ∑ i, f i (Z a) • b₀ i) P :=
    integrable_finsetSum _ fun i _ ↦ (hf_int i).smul_const (b₀ i)
  refine hsum_int.congr ?_
  filter_upwards [hZ_ball] with a ha
  simp only [f, Set.indicator_of_mem ha]
  exact b₀.sum_repr (riemannianBallLog I M p (Z a))

/-- Integrability of coordinate products `b.repr (log_p (X a)) i * b.repr (log_p (Y a)) j` on a
probability space under compact ball support. -/
private theorem integrable_repr_mul_repr_riemannianBallLog
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {X Y : α → M} (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    {p : M} {r : ℝ}
    (hsuppX : IsCompactlySupportedInBall I M P X p r)
    (hsuppY : IsCompactlySupportedInBall I M P Y p r)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i j : ι) :
    Integrable
      (fun a ↦ b.repr (riemannianBallLog I M p (X a)) i *
        b.repr (riemannianBallLog I M p (Y a)) j) P := by
  obtain ⟨hr, hlt, hX_ball⟩ := isCompactlySupportedInBall_iff.mp hsuppX
  obtain ⟨_, _, hY_ball⟩ := isCompactlySupportedInBall_iff.mp hsuppY
  obtain ⟨hfX_m, hfX_b⟩ := measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b i
  obtain ⟨hfY_m, hfY_b⟩ := measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b j
  let fX := (Metric.ball p r).indicator fun x ↦ b.repr (riemannianBallLog I M p x) i
  let fY := (Metric.ball p r).indicator fun y ↦ b.repr (riemannianBallLog I M p y) j
  have hmeas : AEStronglyMeasurable (fun a ↦ fX (X a) * fY (Y a)) P :=
    ((hfX_m.aemeasurable.comp_aemeasurable hX_meas).mul
      (hfY_m.aemeasurable.comp_aemeasurable hY_meas)).aestronglyMeasurable
  have hint : Integrable (fun a ↦ fX (X a) * fY (Y a)) P := by
    refine Integrable.of_bound hmeas (r * r) (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfX_b (X a)) (hfY_b (Y a)) (abs_nonneg _) hr.le
  refine hint.congr ?_
  filter_upwards [hX_ball, hY_ball] with a haX haY
  simp only [fX, fY, Set.indicator_of_mem haX, Set.indicator_of_mem haY]

/-- **Fixed-base Etemadi SLLN for single coordinates**: `(N : ℝ)⁻¹ * ∑ k ∈ range N, log_p(Z_k)^i`
converges almost surely to `∫ a, log_p(Z_0 a)^i ∂P`. -/
private theorem ae_tendsto_fixedBase_coord_avg
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {Z : ℕ → α → M}
    (hindepZ : Pairwise fun k₁ k₂ ↦ IndepFun (Z k₁) (Z k₂) P)
    (hidentZ : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {p : M} {r : ℝ} (hsuppZ : IsCompactlySupportedInBall I M P (Z 0) p r)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i : ι) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, b.repr (riemannianBallLog I M p (Z k a)) i)
        atTop (𝓝 (∫ a, b.repr (riemannianBallLog I M p (Z 0 a)) i ∂P)) := by
  obtain ⟨hr, hlt, hZ0_ball⟩ := isCompactlySupportedInBall_iff.mp hsuppZ
  obtain ⟨hf_meas, hf_bound⟩ :=
    measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b i
  let f : M → ℝ := (Metric.ball p r).indicator fun x ↦ b.repr (riemannianBallLog I M p x) i
  let W : ℕ → α → ℝ := fun k a ↦ f (Z k a)
  have hW0_int : Integrable (W 0) P := by
    refine Integrable.of_bound
      ((hf_meas.aemeasurable.comp_aemeasurable (hidentZ 0).aemeasurable_fst).aestronglyMeasurable)
      r (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hf_bound (Z 0 a)
  have hW_indep : Pairwise ((· ⟂ᵢ[P] ·) on W) :=
    fun k₁ k₂ hne ↦ (hindepZ hne).comp hf_meas hf_meas
  have hW_ident : ∀ k, IdentDistrib (W k) (W 0) P P := fun k ↦ (hidentZ k).comp hf_meas
  have hslln := ProbabilityTheory.strong_law_ae_real W hW0_int hW_indep hW_ident
  have hZ_all_ball : ∀ᵐ a ∂P, ∀ k : ℕ, Z k a ∈ Metric.ball p r := by
    rw [ae_all_iff]
    intro k
    exact (hidentZ k).symm.ae_snd Metric.isOpen_ball.measurableSet hZ0_ball
  have hint_eq : ∫ a, W 0 a ∂P = ∫ a, b.repr (riemannianBallLog I M p (Z 0 a)) i ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hZ0_ball] with a ha
    exact Set.indicator_of_mem ha _
  rw [← hint_eq]
  filter_upwards [hslln, hZ_all_ball] with a ha_slln ha_ball
  refine ha_slln.congr fun N ↦ ?_
  rw [div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (ha_ball k) _

/-- **Fixed-base Etemadi SLLN for coordinate products** (Equation (8)):
`(N : ℝ)⁻¹ * ∑ k ∈ range N, log_p(X_k)^i * log_p(Y_k)^j` converges almost surely to
`∫ a, log_p(X_0 a)^i * log_p(Y_0 a)^j ∂P`. -/
private theorem ae_tendsto_fixedBase_prod_avg
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    {p : M} {r : ℝ}
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (i j : ι) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          b.repr (riemannianBallLog I M p (X k a)) i *
            b.repr (riemannianBallLog I M p (Y k a)) j)
        atTop
        (𝓝 (∫ a, b.repr (riemannianBallLog I M p (X 0 a)) i *
          b.repr (riemannianBallLog I M p (Y 0 a)) j ∂P)) := by
  obtain ⟨hr, hlt, hX0_ball⟩ := isCompactlySupportedInBall_iff.mp hsuppX
  obtain ⟨_, _, hY0_ball⟩ := isCompactlySupportedInBall_iff.mp hsuppY
  obtain ⟨hfX_m, hfX_b⟩ := measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b i
  obtain ⟨hfY_m, hfY_b⟩ := measurable_and_abs_le_indicator_repr_riemannianBallLog hr hlt b j
  let fX : M → ℝ := (Metric.ball p r).indicator fun x ↦ b.repr (riemannianBallLog I M p x) i
  let fY : M → ℝ := (Metric.ball p r).indicator fun y ↦ b.repr (riemannianBallLog I M p y) j
  let g : M × M → ℝ := fun z ↦ fX z.1 * fY z.2
  have hg_meas : Measurable g :=
    (hfX_m.comp measurable_fst).mul (hfY_m.comp measurable_snd)
  let W : ℕ → α → ℝ := fun k a ↦ g (X k a, Y k a)
  have hW0_int : Integrable (W 0) P := by
    refine Integrable.of_bound
      ((hg_meas.aemeasurable.comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable)
      (r * r) (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfX_b (X 0 a)) (hfY_b (Y 0 a)) (abs_nonneg _) hr.le
  have hW_indep : Pairwise ((· ⟂ᵢ[P] ·) on W) :=
    fun k₁ k₂ hne ↦ (hindep hne).comp hg_meas hg_meas
  have hW_ident : ∀ k, IdentDistrib (W k) (W 0) P P := fun k ↦ (hident k).comp hg_meas
  have hslln := ProbabilityTheory.strong_law_ae_real W hW0_int hW_indep hW_ident
  have hXY_all := ae_forall_mem_ball_of_identDistrib hident hsuppX hsuppY
  have hint_eq : ∫ a, W 0 a ∂P =
      ∫ a, b.repr (riemannianBallLog I M p (X 0 a)) i *
        b.repr (riemannianBallLog I M p (Y 0 a)) j ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX0_ball, hY0_ball] with a haX haY
    simp only [W, g, fX, fY, Set.indicator_of_mem haX, Set.indicator_of_mem haY]
  rw [← hint_eq]
  filter_upwards [hslln, hXY_all] with a ha_slln ha_ball
  refine ha_slln.congr fun N ↦ ?_
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [W, g, fX, fY, Set.indicator_of_mem (ha_ball k).1,
    Set.indicator_of_mem (ha_ball k).2]

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- **Uniform-in-`y` convergence of variable-base log coordinates on `Metric.ball p r`**:
by Heine–Cantor uniform continuity of `(x, y) ↦ (e x).repr (log_x y) i` on a compact neighborhood
`Metric.closedBall p δ ×ˢ Metric.closedBall p r`, convergence `u N → p` implies uniform
convergence on `Metric.ball p r`. -/
private theorem uniform_tendsto_orthonormalBasis_riemannianBallLog_on_ball
    {ι : Type*} [Fintype ι]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {p : M} (hpV : p ∈ V)
    {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p)) (i : ι) :
    (∀ᶠ N in atTop, ∀ y ∈ Metric.ball p r,
      |(e (u N)).repr (riemannianBallLog I M (u N) y) i| ≤ r + 1 ∧
      |(e p).repr (riemannianBallLog I M p y) i| ≤ r + 1) ∧
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ y ∈ Metric.ball p r,
      |(e (u N)).repr (riemannianBallLog I M (u N) y) i -
        (e p).repr (riemannianBallLog I M p y) i| < ε := by
  obtain ⟨r', hr', hlt'⟩ := exists_radius_btwn_of_lt hr hlt
  obtain ⟨_, _, U, hUo, hpU, hU, _⟩ :=
    exists_isOpen_nhds_contMDiffOn_riemannianBallLog (hr.trans hr') hlt'
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((hUo.inter hV).mem_nhds ⟨hpU, hpV⟩)
  let K : Set (M × M) := Metric.closedBall p δ ×ˢ Metric.closedBall p r
  have hK_compact : IsCompact K :=
    Metric.isClosed_closedBall.isCompact.prod Metric.isClosed_closedBall.isCompact
  let φ : M × M → ℝ := fun z ↦ (e z.1).repr (riemannianBallLog I M z.1 z.2) i
  have hφ_cont : ContinuousOn φ K := by
    rintro ⟨x, y⟩ ⟨hxK, hyK⟩
    have hxUV : x ∈ U ∩ V := hδ_sub hxK
    have hy_r' : y ∈ Metric.ball p r' := Metric.closedBall_subset_ball hr' hyK
    have hy_eb : y ∈ Metric.eball x (injectivityRadiusAt I M x) := (hU x hxUV.1).2.2 hy_r'
    have hcont := continuousAt_orthonormalBasis_riemannianBallLog_prod hV he hxUV.2 hy_eb
    exact ((EuclideanSpace.proj i).continuous.continuousAt.comp hcont).continuousWithinAt
  have hφ_unif : UniformContinuousOn φ K := hK_compact.uniformContinuousOn_of_continuous hφ_cont
  refine ⟨?_, ?_⟩
  · have huU : ∀ᶠ N in atTop, u N ∈ U := hu.eventually (hUo.mem_nhds hpU)
    have hu1 : ∀ᶠ N in atTop, u N ∈ Metric.ball p 1 :=
      hu.eventually (Metric.ball_mem_nhds p zero_lt_one)
    filter_upwards [huU, hu1] with N hNU hN1 y hy
    have hy_r' : y ∈ Metric.ball p r' := Metric.ball_subset_ball hr'.le hy
    have hy_ebN : y ∈ Metric.eball (u N) (injectivityRadiusAt I M (u N)) :=
      (hU (u N) hNU).2.2 hy_r'
    have hy_ebp : y ∈ Metric.eball p (injectivityRadiusAt I M p) := (hU p hpU).2.2 hy_r'
    have hbN : |(e (u N)).repr (riemannianBallLog I M (u N) y) i| ≤ r + 1 := by
      calc |(e (u N)).repr (riemannianBallLog I M (u N) y) i|
          = ‖(e (u N)).repr (riemannianBallLog I M (u N) y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(e (u N)).repr (riemannianBallLog I M (u N) y)‖ := PiLp.norm_apply_le _ i
        _ = ‖riemannianBallLog I M (u N) y‖ := LinearIsometryEquiv.norm_map _ _
        _ = dist (u N) y := (dist_eq_norm_riemannianBallLog hy_ebN).symm
        _ ≤ dist (u N) p + dist p y := dist_triangle (u N) p y
        _ ≤ 1 + r := by
            have h1 : dist (u N) p < 1 := Metric.mem_ball.mp hN1
            have h2 : dist p y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
            linarith
        _ = r + 1 := add_comm 1 r
    have hbp : |(e p).repr (riemannianBallLog I M p y) i| ≤ r + 1 := by
      calc |(e p).repr (riemannianBallLog I M p y) i|
          = ‖(e p).repr (riemannianBallLog I M p y) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(e p).repr (riemannianBallLog I M p y)‖ := PiLp.norm_apply_le _ i
        _ = ‖riemannianBallLog I M p y‖ := LinearIsometryEquiv.norm_map _ _
        _ = dist p y := (dist_eq_norm_riemannianBallLog hy_ebp).symm
        _ ≤ r + 1 := by
            have h2 : dist p y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
            linarith
    exact ⟨hbN, hbp⟩
  · intro ε hε
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hφ_unif ε hε
    have hu_δ : ∀ᶠ N in atTop, u N ∈ Metric.closedBall p δ :=
      hu.eventually (Metric.closedBall_mem_nhds p hδ)
    have hu_η : ∀ᶠ N in atTop, dist (u N) p < η :=
      hu.eventually (Metric.ball_mem_nhds p hη)
    filter_upwards [hu_δ, hu_η] with N hNδ hNη y hy
    have hy_cb : y ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hy
    have hz₁ : (u N, y) ∈ K := ⟨hNδ, hy_cb⟩
    have hz₂ : (p, y) ∈ K := ⟨Metric.mem_closedBall_self hδ.le, hy_cb⟩
    have hdist_prod : dist (u N, y) (p, y) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hNη
    simpa only [Real.dist_eq, φ] using hη_unif (u N, y) hz₁ (p, y) hz₂ hdist_prod

omit [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- **Uniform-in-`(x, y)` convergence of variable-base log coordinate products**
(Equations (9)–(13) product bound). -/
private theorem uniform_tendsto_prod_orthonormalBasis_riemannianBallLog_on_ball
    {ι : Type*} [Fintype ι]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V) {p : M} (hpV : p ∈ V)
    {r : ℝ} (hr : 0 < r) (hlt : ENNReal.ofReal r < injectivityRadiusAt I M p)
    {u : ℕ → M} (hu : Tendsto u atTop (𝓝 p)) (i j : ι) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      |(e (u N)).repr (riemannianBallLog I M (u N) x) i *
          (e (u N)).repr (riemannianBallLog I M (u N) y) j -
        (e p).repr (riemannianBallLog I M p x) i *
          (e p).repr (riemannianBallLog I M p y) j| < ε := by
  obtain ⟨hbound_i, hunif_i⟩ :=
    uniform_tendsto_orthonormalBasis_riemannianBallLog_on_ball hV he hpV hr hlt hu i
  obtain ⟨hbound_j, hunif_j⟩ :=
    uniform_tendsto_orthonormalBasis_riemannianBallLog_on_ball hV he hpV hr hlt hu j
  intro ε hε
  have hden : 0 < 2 * (r + 1) + 1 := by linarith
  set ε' : ℝ := ε / (2 * (r + 1) + 1)
  have hε' : 0 < ε' := div_pos hε hden
  filter_upwards [hbound_i, hbound_j, hunif_i ε' hε', hunif_j ε' hε'] with
    N hb_i hb_j hu_i hu_j x hx y hy
  set a₁ := (e (u N)).repr (riemannianBallLog I M (u N) x) i
  set a₂ := (e p).repr (riemannianBallLog I M p x) i
  set b₁ := (e (u N)).repr (riemannianBallLog I M (u N) y) j
  set b₂ := (e p).repr (riemannianBallLog I M p y) j
  have hdecomp : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  have hle₁ : |(a₁ - a₂) * b₁| ≤ ε' * (r + 1) := by
    rw [abs_mul]
    exact mul_le_mul (hu_i x hx).le (hb_j y hy).1 (abs_nonneg _) hε'.le
  have hle₂ : |a₂ * (b₁ - b₂)| ≤ (r + 1) * ε' := by
    rw [abs_mul]
    exact mul_le_mul (hb_i x hx).2 (hu_j y hy).le (abs_nonneg _) (by linarith)
  have hsum_lt : 2 * (r + 1) * ε' < ε := by
    have hmul : (2 * (r + 1)) * (ε / (2 * (r + 1) + 1)) <
        (2 * (r + 1) + 1) * (ε / (2 * (r + 1) + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) hε'
    rwa [mul_div_cancel₀ ε hden.ne'] at hmul
  calc |a₁ * b₁ - a₂ * b₂|
      = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by rw [hdecomp]
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ ≤ ε' * (r + 1) + (r + 1) * ε' := add_le_add hle₁ hle₂
    _ = 2 * (r + 1) * ε' := by ring
    _ < ε := hsum_lt

/-- **Theorem 4.3 (Matrix form in any smooth local orthonormal frame)**: on a compact smooth
Riemannian manifold `M`, let `(X k, Y k)` be an independent and identically distributed paired
sample compactly supported in `Metric.ball p r` (`ENNReal.ofReal r < injectivityRadiusAt I M p`),
let `e` be a smooth local orthonormal frame on an open neighborhood `V` of `p`, and let `pSeq N`
converge almost surely to `p`. Then `sampleCrossCovMatrix` at `pSeq N` in the frame `e (pSeq N a)`
converges almost surely to `riemannianCrossCovMatrix` at `p` in `e p`. -/
theorem ae_tendsto_sampleCrossCovMatrix
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    {p : M} (hpV : p ∈ V) {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
          (e (pSeq N a)))
        atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) p (e p))) := by
  obtain ⟨hr, hlt, _⟩ := isCompactlySupportedInBall_iff.mp hsuppX
  have hindepX : Pairwise fun k₁ k₂ ↦ IndepFun (X k₁) (X k₂) P :=
    fun k₁ k₂ hne ↦ (hindep hne).comp measurable_fst measurable_fst
  have hidentX : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp measurable_fst
  have hindepY : Pairwise fun k₁ k₂ ↦ IndepFun (Y k₁) (Y k₂) P :=
    fun k₁ k₂ hne ↦ (hindep hne).comp measurable_snd measurable_snd
  have hidentY : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hident k).comp measurable_snd
  have hXY_ball := ae_forall_mem_ball_of_identDistrib hident hsuppX hsuppY
  have hslln_X : ∀ᵐ a ∂P, ∀ i : ι,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (e p).repr (riemannianBallLog I M p (X k a)) i)
        atTop (𝓝 (∫ a', (e p).repr (riemannianBallLog I M p (X 0 a')) i ∂P)) :=
    ae_all_iff.mpr fun i ↦
      ae_tendsto_fixedBase_coord_avg hindepX hidentX hsuppX (e p) i
  have hslln_Y : ∀ᵐ a ∂P, ∀ j : ι,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (e p).repr (riemannianBallLog I M p (Y k a)) j)
        atTop (𝓝 (∫ a', (e p).repr (riemannianBallLog I M p (Y 0 a')) j ∂P)) :=
    ae_all_iff.mpr fun j ↦
      ae_tendsto_fixedBase_coord_avg hindepY hidentY hsuppY (e p) j
  have hslln_XY : ∀ᵐ a ∂P, ∀ i : ι, ∀ j : ι,
      Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (e p).repr (riemannianBallLog I M p (X k a)) i *
            (e p).repr (riemannianBallLog I M p (Y k a)) j)
        atTop
        (𝓝 (∫ a', (e p).repr (riemannianBallLog I M p (X 0 a')) i *
          (e p).repr (riemannianBallLog I M p (Y 0 a')) j ∂P)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      ae_tendsto_fixedBase_prod_avg hindep hident hsuppX hsuppY (e p) i j
  filter_upwards [hp_seq, hXY_ball, hslln_X, hslln_Y, hslln_XY] with
    a hp_a hball_a hcX hcY hcXY
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [sampleCrossCovMatrix_apply, riemannianCrossCovMatrix_apply]
  have hprod_unif : ∀ ε > 0, ∀ᶠ N in atTop, ∀ k < N,
      |(e (pSeq N a)).repr (riemannianBallLog I M (pSeq N a) (X k a)) i *
          (e (pSeq N a)).repr (riemannianBallLog I M (pSeq N a) (Y k a)) j -
        (e p).repr (riemannianBallLog I M p (X k a)) i *
          (e p).repr (riemannianBallLog I M p (Y k a)) j| < ε := by
    intro ε hε
    filter_upwards [uniform_tendsto_prod_orthonormalBasis_riemannianBallLog_on_ball
      hV he hpV hr hlt hp_a i j ε hε] with N hN k _
    exact hN (X k a) (hball_a k).1 (Y k a) (hball_a k).2
  have hX_unif : ∀ ε > 0, ∀ᶠ N in atTop, ∀ k < N,
      |(e (pSeq N a)).repr (riemannianBallLog I M (pSeq N a) (X k a)) i -
        (e p).repr (riemannianBallLog I M p (X k a)) i| < ε := by
    intro ε hε
    filter_upwards [(uniform_tendsto_orthonormalBasis_riemannianBallLog_on_ball
      hV he hpV hr hlt hp_a i).2 ε hε] with N hN k _
    exact hN (X k a) (hball_a k).1
  have hY_unif : ∀ ε > 0, ∀ᶠ N in atTop, ∀ k < N,
      |(e (pSeq N a)).repr (riemannianBallLog I M (pSeq N a) (Y k a)) j -
        (e p).repr (riemannianBallLog I M p (Y k a)) j| < ε := by
    intro ε hε
    filter_upwards [(uniform_tendsto_orthonormalBasis_riemannianBallLog_on_ball
      hV he hpV hr hlt hp_a j).2 ε hε] with N hN k _
    exact hN (Y k a) (hball_a k).2
  have ht_XY := tendsto_cesaro_of_uniform_sub hprod_unif (hcXY i j)
  have ht_X := tendsto_cesaro_of_uniform_sub hX_unif (hcX i)
  have ht_Y := tendsto_cesaro_of_uniform_sub hY_unif (hcY j)
  exact ht_XY.sub (ht_X.mul ht_Y)

/-- **Theorem 4.3 (Normal orthonormal frame specialization)**: for any orthonormal basis `b` of
`TangentSpace I p`, `sampleCrossCovMatrix` evaluated in the normal orthonormal frame
`(isNormalDomain_injectivityBall p).normalOrthonormalBasis b` converges almost surely to
`riemannianCrossCovMatrix I M P (X 0) (Y 0) p b`. -/
theorem ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} [IsProbabilityMeasure P]
    {p : M} (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
          ((isNormalDomain_injectivityBall p).normalOrthonormalBasis b (pSeq N a)))
        atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) p b)) := by
  have hN := isNormalDomain_injectivityBall (I := I) (M := M) p
  have htend := ae_tendsto_sampleCrossCovMatrix hN.isOpen_image
    (hN.isLocalFrameOn_normalOrthonormalBasis b) hN.self_mem_image
    hindep hident hsuppX hsuppY hp_seq
  rwa [hN.normalOrthonormalBasis_self b] at htend

/-- **Theorem 4.3 (Coordinate-free strong consistency of `sampleRcov`)**: under the hypotheses of
Theorem 4.3, the coordinate-free empirical Riemannian covariance `sampleRcov` at `pSeq N` converges
almost surely to `rcov I M P (X 0) (Y 0) p`. -/
theorem ae_tendsto_sampleRcov
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {p : M} {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto (fun N ↦ sampleRcov I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a))
        atTop (𝓝 (rcov I M P (X 0) (Y 0) p)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hmat := ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis b
    hindep hident hsuppX hsuppY hp_seq
  have hX0_meas : AEMeasurable (X 0) P :=
    measurable_fst.comp_aemeasurable (hident 0).aemeasurable_fst
  have hY0_meas : AEMeasurable (Y 0) P :=
    measurable_snd.comp_aemeasurable (hident 0).aemeasurable_fst
  have htr_pop : Matrix.trace (riemannianCrossCovMatrix I M P (X 0) (Y 0) p b) =
      rcov I M P (X 0) (Y 0) p :=
    trace_riemannianCrossCovMatrix_eq_rcov
      (integrable_riemannianBallLog_comp hX0_meas hsuppX)
      (integrable_riemannianBallLog_comp hY0_meas hsuppY) b
      (fun i ↦ integrable_repr_mul_repr_riemannianBallLog hX0_meas hY0_meas hsuppX hsuppY b i i)
  have hcont_trace : Continuous
      (Matrix.trace : Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
        (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ → ℝ) :=
    continuous_id.matrix_trace
  rw [← htr_pop]
  filter_upwards [hmat] with a ha
  have htr := (hcont_trace.tendsto _).comp ha
  simpa only [Function.comp_def, trace_sampleCrossCovMatrix] using htr

/-! ### 3. Corollary 4.4: Strong Consistency of Sample Cross-Correlation and `sampleRcorr` -/

/-- **Corollary 4.4 (Matrix form in any smooth local orthonormal frame)**: under the hypotheses of
Theorem 4.3 together with positive population self-covariances `0 < rcov I M P (X 0) (X 0) p` and
`0 < rcov I M P (Y 0) (Y 0) p`, `sampleCrossCorrMatrix` at `pSeq N` in the frame `e (pSeq N a)`
converges almost surely to `riemannianCrossCorrMatrix` at `p` in `e p`. -/
theorem ae_tendsto_sampleCrossCorrMatrix
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {P : Measure α} [IsProbabilityMeasure P]
    {e : (x : M) → OrthonormalBasis ι ℝ (TangentSpace I x)} {V : Set M} (hV : IsOpen V)
    (he : IsLocalFrameOn I E ∞ (fun i x ↦ e x i) V)
    {p : M} (hpV : p ∈ V) {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hposX : 0 < rcov I M P (X 0) (X 0) p)
    (hposY : 0 < rcov I M P (Y 0) (Y 0) p)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
          (e (pSeq N a)))
        atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) p (e p))) := by
  have hXY := ae_tendsto_sampleCrossCovMatrix hV he hpV hindep hident hsuppX hsuppY hp_seq
  obtain ⟨hindepXX, hidentXX⟩ := indep_and_ident_self_left hindep hident
  obtain ⟨hindepYY, hidentYY⟩ := indep_and_ident_self_right hindep hident
  have hXX := ae_tendsto_sampleRcov hindepXX hidentXX hsuppX hsuppX hp_seq
  have hYY := ae_tendsto_sampleRcov hindepYY hidentYY hsuppY hsuppY hp_seq
  have hX0_meas : AEMeasurable (X 0) P :=
    measurable_fst.comp_aemeasurable (hident 0).aemeasurable_fst
  have hY0_meas : AEMeasurable (Y 0) P :=
    measurable_snd.comp_aemeasurable (hident 0).aemeasurable_fst
  have htrXX : Matrix.trace (riemannianCrossCovMatrix I M P (X 0) (X 0) p (e p)) =
      rcov I M P (X 0) (X 0) p :=
    trace_riemannianCrossCovMatrix_eq_rcov
      (integrable_riemannianBallLog_comp hX0_meas hsuppX)
      (integrable_riemannianBallLog_comp hX0_meas hsuppX) (e p)
      (fun i ↦ integrable_repr_mul_repr_riemannianBallLog
        hX0_meas hX0_meas hsuppX hsuppX (e p) i i)
  have htrYY : Matrix.trace (riemannianCrossCovMatrix I M P (Y 0) (Y 0) p (e p)) =
      rcov I M P (Y 0) (Y 0) p :=
    trace_riemannianCrossCovMatrix_eq_rcov
      (integrable_riemannianBallLog_comp hY0_meas hsuppY)
      (integrable_riemannianBallLog_comp hY0_meas hsuppY) (e p)
      (fun i ↦ integrable_repr_mul_repr_riemannianBallLog
        hY0_meas hY0_meas hsuppY hsuppY (e p) i i)
  have hden_ne : Real.sqrt (rcov I M P (X 0) (X 0) p) *
      Real.sqrt (rcov I M P (Y 0) (Y 0) p) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hposX).ne' (Real.sqrt_pos.mpr hposY).ne'
  filter_upwards [hXY, hXX, hYY] with a haXY haXX haYY
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [sampleCrossCorrMatrix_apply, riemannianCrossCorrMatrix_apply, htrXX, htrYY]
  have haXY_ij : Tendsto
      (fun N ↦ sampleCrossCovMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
        (e (pSeq N a)) i j)
      atTop (𝓝 (riemannianCrossCovMatrix I M P (X 0) (Y 0) p (e p) i j)) :=
    ((continuous_id.matrix_elem i j).tendsto _).comp haXY
  have hden_tend : Tendsto
      (fun N ↦ Real.sqrt (sampleRcov I M (fun k ↦ X k a) (fun k ↦ X k a) N (pSeq N a)) *
        Real.sqrt (sampleRcov I M (fun k ↦ Y k a) (fun k ↦ Y k a) N (pSeq N a)))
      atTop
      (𝓝 (Real.sqrt (rcov I M P (X 0) (X 0) p) * Real.sqrt (rcov I M P (Y 0) (Y 0) p))) :=
    ((Real.continuous_sqrt.tendsto _).comp haXX).mul
      ((Real.continuous_sqrt.tendsto _).comp haYY)
  exact haXY_ij.div hden_tend hden_ne

/-- **Corollary 4.4 (Normal orthonormal frame specialization)**: for any orthonormal basis `b` of
`TangentSpace I p`, `sampleCrossCorrMatrix` evaluated in the normal orthonormal frame
`(isNormalDomain_injectivityBall p).normalOrthonormalBasis b` converges almost surely to
`riemannianCrossCorrMatrix I M P (X 0) (Y 0) p b`. -/
theorem ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    {P : Measure α} [IsProbabilityMeasure P]
    {p : M} (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hposX : 0 < rcov I M P (X 0) (X 0) p)
    (hposY : 0 < rcov I M P (Y 0) (Y 0) p)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto
        (fun N ↦ sampleCrossCorrMatrix I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a)
          ((isNormalDomain_injectivityBall p).normalOrthonormalBasis b (pSeq N a)))
        atTop (𝓝 (riemannianCrossCorrMatrix I M P (X 0) (Y 0) p b)) := by
  have hN := isNormalDomain_injectivityBall (I := I) (M := M) p
  have htend := ae_tendsto_sampleCrossCorrMatrix hN.isOpen_image
    (hN.isLocalFrameOn_normalOrthonormalBasis b) hN.self_mem_image
    hindep hident hsuppX hsuppY hposX hposY hp_seq
  rwa [hN.normalOrthonormalBasis_self b] at htend

/-- **Corollary 4.4 (Coordinate-free strong consistency of `sampleRcorr`)**: under the hypotheses
of Theorem 4.3 together with positive population self-covariances `0 < rcov I M P (X 0) (X 0) p`
and `0 < rcov I M P (Y 0) (Y 0) p`, the coordinate-free empirical Riemannian correlation
`sampleRcorr` at `pSeq N` converges almost surely to `rcorr I M P (X 0) (Y 0) p`. -/
theorem ae_tendsto_sampleRcorr
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {p : M} {r : ℝ}
    {X Y : ℕ → α → M}
    (hindep : Pairwise fun k₁ k₂ ↦
      IndepFun (fun a ↦ (X k₁ a, Y k₁ a)) (fun a ↦ (X k₂ a, Y k₂ a)) P)
    (hident : ∀ k, IdentDistrib (fun a ↦ (X k a, Y k a)) (fun a ↦ (X 0 a, Y 0 a)) P P)
    (hsuppX : IsCompactlySupportedInBall I M P (X 0) p r)
    (hsuppY : IsCompactlySupportedInBall I M P (Y 0) p r)
    (hposX : 0 < rcov I M P (X 0) (X 0) p)
    (hposY : 0 < rcov I M P (Y 0) (Y 0) p)
    {pSeq : ℕ → α → M}
    (hp_seq : ∀ᵐ a ∂P, Tendsto (fun N ↦ pSeq N a) atTop (𝓝 p)) :
    ∀ᵐ a ∂P,
      Tendsto (fun N ↦ sampleRcorr I M (fun k ↦ X k a) (fun k ↦ Y k a) N (pSeq N a))
        atTop (𝓝 (rcorr I M P (X 0) (Y 0) p)) := by
  have hXY := ae_tendsto_sampleRcov hindep hident hsuppX hsuppY hp_seq
  obtain ⟨hindepXX, hidentXX⟩ := indep_and_ident_self_left hindep hident
  obtain ⟨hindepYY, hidentYY⟩ := indep_and_ident_self_right hindep hident
  have hXX := ae_tendsto_sampleRcov hindepXX hidentXX hsuppX hsuppX hp_seq
  have hYY := ae_tendsto_sampleRcov hindepYY hidentYY hsuppY hsuppY hp_seq
  have hden_ne : Real.sqrt (rcov I M P (X 0) (X 0) p) *
      Real.sqrt (rcov I M P (Y 0) (Y 0) p) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hposX).ne' (Real.sqrt_pos.mpr hposY).ne'
  rw [rcorr_def]
  filter_upwards [hXY, hXX, hYY] with a haXY haXX haYY
  simp_rw [sampleRcorr_def]
  exact haXY.div
    (((Real.continuous_sqrt.tendsto _).comp haXX).mul
      ((Real.continuous_sqrt.tendsto _).comp haYY))
    hden_ne

end StrongConsistencyCovariance

end Papers.arxiv_2410_06164

end
