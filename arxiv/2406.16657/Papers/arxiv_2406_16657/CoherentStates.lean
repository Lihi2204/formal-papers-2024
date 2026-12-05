module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Ruben Weinmann, "The Coherent State
   Transform and an Application to the Hyperbolic Laplacian", arXiv:2406.16657 (v2),
   https://arxiv.org/abs/2406.16657v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OverfillingFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Coherent States and Phase-Space Overfilling (Section 2.1–2.3)

Formalization of Sections 2.1–2.3 (overfilling bridges, windows, coherent states, and phase-space
overfilling) of Timon Ruben Weinmann, *The Coherent State Transform and an Application to the
Hyperbolic Laplacian* (`arXiv:2406.16657v2`), proved under standard Lean axioms:

- **Section 2.1–2.2**: paper-level bridges for Berezin overfilling families (`Definition 2.1`,
  `main.tex:110–113`), inner-product polarization (`main.tex:116–118`), the Berezin trace formula
  for positive trace-class operators (`Theorem 2.2`, `main.tex:130–148`), `ℕ`-indexed orthonormal
  bases (`Example 2.3`, `main.tex:151–152`: `isOverfilling_hilbertBasis_nat`,
  `hilbertBasis_transformₗᵢ_apply_nat`, `hilbertBasis_hasSum_repr`,
  `hilbertBasis_transformₗᵢ_surjective`, `hilbertBasis_transformₗᵢEquiv`,
  `operatorTrace_eq_tsum_of_hilbertBasis`), and restricted Fourier exponentials on bounded open
  domains (`Example 2.4`, `main.tex:153–156`).
- **Section 2.3**: Liouville phase-space measure `(2π)⁻ᵈ dξ dy`, real-valued smooth even compactly
  supported `L²`-normalized windows `g`, coherent states `e_{ξ,y}(x) = exp(i⟪ξ, x⟫) g(x - y)`
  (`main.tex:159–160`), phase-space overfilling (`Proposition 2.5`, `main.tex:161–169`),
  `L²`-isometric dilations `g^ε` (`main.tex:193–194`), and unit-ball and factored
  bump-function constructions (`main.tex:193, 405–407`; `Lemmas 2.6–2.7` at `main.tex:171–191`
  are formalized in `CoherentSymbols`, continuing the `Section 1–2` setup at `main.tex:93–185`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal lp

namespace Papers.arxiv_2406_16657

/-! ### Section 2.1–2.2: Overfilling Families, Berezin Trace Formula, and Examples -/

section OverfillingBridges

/-- An overfilling family `e : A → H` in a Hilbert space `H` over `𝕜` indexed by `(A, μ)`: `e`
is strongly measurable and `α ↦ ‖⟪e α, f⟫_𝕜‖ ^ 2` is `μ`-integrable with integral `‖f‖ ^ 2` for
every `f : H`. -/
abbrev IsOverfilling (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (e : A → H) : Prop :=
  InnerProductSpace.IsOverfilling 𝕜 μ e

/-- Characterization of `IsOverfilling` by strong measurability and the Parseval identity. -/
theorem isOverfilling_iff_norm_sq_eq {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : Type*} [MeasurableSpace A] {μ : Measure A} {e : A → H} :
    IsOverfilling 𝕜 μ e ↔
      StronglyMeasurable e ∧ ∀ f : H, ‖f‖ ^ 2 = ∫ α, ‖⟪e α, f⟫_𝕜‖ ^ 2 ∂μ :=
  InnerProductSpace.isOverfilling_iff_stronglyMeasurable_and_norm_sq_eq

/-- Polarization identity `⟪g, f⟫_𝕜 = ∫ α, ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜 ∂μ` for overfilling families. -/
theorem inner_eq_integral_of_isOverfilling {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {e : A → H} (he : IsOverfilling 𝕜 μ e) (g f : H) :
    ⟪g, f⟫_𝕜 = ∫ α, ⟪g, e α⟫_𝕜 * ⟪e α, f⟫_𝕜 ∂μ :=
  he.inner_eq_integral g f

/-- Berezin trace formula for positive trace-class operators on a complete separable Hilbert space
with respect to an overfilling family. -/
theorem operatorTrace_eq_integral_of_isPositive {𝕜 : Type*} [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {e : A → H} (he : IsOverfilling 𝕜 μ e) {T : H →L[𝕜] H} (hpos : T.IsPositive)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∀ α : A, 0 ≤ RCLike.re ⟪e α, T (e α)⟫_𝕜) ∧
      T.operatorTrace = ∫ α, ⟪e α, T (e α)⟫_𝕜 ∂μ :=
  he.operatorTrace_eq_integral_of_isPositive hpos hT

/-- Every countable orthonormal basis forms an overfilling family for counting measure. -/
theorem isOverfilling_hilbertBasis_count {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (b : HilbertBasis ι 𝕜 H) :
    IsOverfilling 𝕜 Measure.count b :=
  b.isOverfilling_count

/-- Every `ℕ`-indexed orthonormal basis forms an overfilling family for counting measure. -/
theorem isOverfilling_hilbertBasis_nat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) :
    IsOverfilling 𝕜 Measure.count b :=
  isOverfilling_hilbertBasis_count b

/-- On `ℕ` with counting measure, the overfilling transform of a Hilbert basis `b` evaluates
pointwise at `k : ℕ` to the `k`-th Fourier coefficient `(b.repr f : ℕ → 𝕜) k`. -/
theorem hilbertBasis_transformₗᵢ_apply_nat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) (f : H) (k : ℕ) :
    ((isOverfilling_hilbertBasis_nat b).transformₗᵢ f : ℕ → 𝕜) k = (b.repr f : ℕ → 𝕜) k := by
  have hae := Measure.ae_count_iff.mp ((isOverfilling_hilbertBasis_nat b).coeFn_transformₗᵢ f)
  rw [hae k, b.repr_apply_apply]

/-- Fourier expansion `HasSum (fun k : ℕ ↦ (b.repr f : ℕ → 𝕜) k • b k) f` for an `ℕ`-indexed
orthonormal basis. -/
theorem hilbertBasis_hasSum_repr {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) (f : H) :
    HasSum (fun k : ℕ ↦ (b.repr f : ℕ → 𝕜) k • b k) f :=
  b.hasSum_repr f

/-- Surjectivity of the overfilling transform `H →ₗᵢ[𝕜] L²(ℕ, Measure.count)` for an `ℕ`-indexed
orthonormal basis `b`. -/
theorem hilbertBasis_transformₗᵢ_surjective {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) :
    Function.Surjective (isOverfilling_hilbertBasis_nat b).transformₗᵢ := by
  intro g
  have hg_int : Integrable (fun k : ℕ ↦ ‖(g : ℕ → 𝕜) k‖ ^ 2) Measure.count :=
    (Lp.memLp g).integrable_norm_pow two_ne_zero
  have hg_sum : Summable (fun k : ℕ ↦ ‖(g : ℕ → 𝕜) k‖ ^ (2 : ℝ)) := by
    simpa [Real.rpow_two] using integrable_count_iff.mp hg_int
  have hg_mem : Memℓp (g : ℕ → 𝕜) 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by simpa using hg_sum)
  refine ⟨b.repr.symm ⟨(g : ℕ → 𝕜), hg_mem⟩, Lp.ext (.of_forall fun k ↦ ?_)⟩
  rw [hilbertBasis_transformₗᵢ_apply_nat, b.repr.apply_symm_apply]

/-- Isometric isomorphism `H ≃ₗᵢ[𝕜] L²(ℕ, Measure.count)` induced by an `ℕ`-indexed orthonormal
basis `b` (`Example 2.3`). -/
def hilbertBasis_transformₗᵢEquiv {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) :
    H ≃ₗᵢ[𝕜] Lp 𝕜 2 (Measure.count : Measure ℕ) :=
  LinearIsometryEquiv.ofSurjective (isOverfilling_hilbertBasis_nat b).transformₗᵢ
    (hilbertBasis_transformₗᵢ_surjective b)

/-- For a `ℕ`-indexed orthonormal basis `b` and a trace-class operator `T`, the operator trace
equals the diagonal sum `∑' k : ℕ, ⟪b k, T (b k)⟫_𝕜`. -/
theorem operatorTrace_eq_tsum_of_hilbertBasis {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (b : HilbertBasis ℕ 𝕜 H) {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.operatorTrace = ∑' k : ℕ, ⟪b k, T (b k)⟫_𝕜 :=
  (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b).symm

/-- Restricted Fourier exponentials `x ↦ exp(i⟪ξ, x⟫)` on a measurable finite-volume domain
`Ω ⊆ ℝᵈ` form an overfilling family in `L²(Ω)` with respect to `(2π)⁻ᵈ dξ`. -/
theorem isOverfilling_fourierExpRestrictLp {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) :
    IsOverfilling ℂ (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume)
      (InnerProductSpace.fourierExpRestrictLp Ω hΩ_meas hΩ_fin) :=
  InnerProductSpace.isOverfilling_fourierExpRestrictLp Ω hΩ_meas hΩ_fin

/-- Restricted Fourier exponentials on a bounded open set `Ω ⊆ ℝᵈ` form an overfilling family in
`L²(Ω)` with respect to `(2π)⁻ᵈ dξ`. -/
theorem isOverfilling_fourierExpRestrictLp_of_isOpen_isBounded {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ_open : IsOpen Ω) (hΩ_bnd : Bornology.IsBounded Ω) :
    IsOverfilling ℂ (ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume)
      (InnerProductSpace.fourierExpRestrictLp Ω hΩ_open.measurableSet
        hΩ_bnd.measure_lt_top.ne) :=
  isOverfilling_fourierExpRestrictLp Ω hΩ_open.measurableSet hΩ_bnd.measure_lt_top.ne

end OverfillingBridges

/-! ### Section 2.3: Liouville Phase-Space Measure and Coherent Windows -/

section Window

/-- Frequency-space Lebesgue measure `(2π)⁻ᵈ dξ` on `EuclideanSpace ℝ (Fin d)`. -/
def freqMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume

/-- Definitional unfolding of `freqMeasure`. -/
lemma freqMeasure_def (d : ℕ) :
    freqMeasure d = ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume := by
  rfl

/-- Liouville phase-space measure `(2π)⁻ᵈ dξ dy` on `ℝᵈ × ℝᵈ`. -/
def liouvilleMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume

/-- Product decomposition of `liouvilleMeasure d` as `(freqMeasure d).prod volume`. -/
lemma liouvilleMeasure_eq_prod (d : ℕ) :
    liouvilleMeasure d = (freqMeasure d).prod volume := by
  ext s hs
  rw [liouvilleMeasure, freqMeasure, smul_apply, Measure.volume_eq_prod,
    Measure.prod_apply hs, Measure.prod_apply hs, smul_eq_mul, lintegral_smul_measure]
  exact (smul_eq_mul _ _).symm

/-- A real-valued, smooth, compactly supported, even, `L²`-normalized coherent window `g` on
`EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure CoherentWindow (d : ℕ) where
  /-- Underlying real-valued window function. -/
  toFun : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Infinite differentiability of `g`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Compact support of `g`. -/
  compactSupport : HasCompactSupport toFun
  /-- Even reflection symmetry `g(-z) = g(z)`. -/
  even : ∀ z, toFun (-z) = toFun z
  /-- Unit `L²` normalization `∫ z, g(z)^2 dz = 1`. -/
  l2_norm_sq : ∫ z, toFun z ^ 2 = 1

/-- Coercion from `CoherentWindow d` to its underlying real-valued window function. -/
instance instCoeFunCoherentWindow (d : ℕ) :
    CoeFun (CoherentWindow d) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨CoherentWindow.toFun⟩

namespace CoherentWindow

variable {d : ℕ}

/-- Continuity of a smooth coherent window `g`. -/
@[continuity, fun_prop]
lemma continuous (g : CoherentWindow d) : Continuous g :=
  g.smooth.continuous

/-- Square-integrability of a coherent window `g`. -/
lemma integrable_sq (g : CoherentWindow d) : Integrable (fun z ↦ g z ^ 2) volume := by
  have hcont : Continuous fun z ↦ g z ^ 2 := g.continuous.pow 2
  have hsupp : HasCompactSupport fun z ↦ g z ^ 2 :=
    g.compactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Unit-ball support condition `tsupport g ⊆ Metric.ball 0 1`. -/
@[expose] def IsUnitBallSupported (g : CoherentWindow d) : Prop :=
  tsupport g ⊆ Metric.ball 0 1

/-- Any compactly supported window supported inside `Metric.ball 0 1` is supported inside a strictly
smaller closed ball `Metric.closedBall 0 r` with `r ∈ (0, 1)`. -/
theorem exists_closedBall_subset_ball (g : CoherentWindow d) (hg : g.IsUnitBallSupported) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, tsupport g ⊆ Metric.closedBall 0 r := by
  rcases (tsupport (g : EuclideanSpace ℝ (Fin d) → ℝ)).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hemp]
    exact empty_subset _
  · obtain ⟨x₀, hx₀, hmax⟩ := g.compactSupport.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < 1 := by
      have hmem := hg hx₀
      rwa [Metric.mem_ball, dist_zero_right] at hmem
    have hx₀_nonneg : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    refine ⟨(‖x₀‖ + 1) / 2, ⟨by linarith, by linarith⟩, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖z‖ ≤ ‖x₀‖ := hmax hz
    linarith

/-- `L²`-isometric dilation `g^ε(z) = ε^(-d/2) g(ε⁻¹ • z)` for `ε > 0`. -/
@[expose] def dilate (g : CoherentWindow d) {ε : ℝ} (hε : 0 < ε) : CoherentWindow d where
  toFun z := ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • z)
  smooth := contDiff_const.mul (g.smooth.comp (contDiff_id.const_smul ε⁻¹))
  compactSupport := by
    have hsub : tsupport (fun z : EuclideanSpace ℝ (Fin d) ↦ ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • z)) ⊆
        (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' tsupport g := by
      intro z hz
      refine ⟨ε⁻¹ • z, ?_, smul_inv_smul₀ hε.ne' z⟩
      by_contra hnot
      have hopen : IsOpen ((fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ) :=
        (Homeomorph.smulOfNeZero ε hε.ne').isOpenMap _
          (isOpen_compl_iff.mpr (isClosed_tsupport _))
      have hmem : z ∈ (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ :=
        ⟨ε⁻¹ • z, hnot, smul_inv_smul₀ hε.ne' z⟩
      have hzero : ∀ y ∈ (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ,
          ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • y) = 0 := by
        rintro _ ⟨w, hw, rfl⟩
        rw [inv_smul_smul₀ hε.ne', image_eq_zero_of_notMem_tsupport hw, mul_zero]
      exact notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) hzero) hz
    exact (g.compactSupport.image (continuous_const_smul ε)).of_isClosed_subset
      (isClosed_tsupport _) hsub
  even z := by simp only [smul_neg, g.even]
  l2_norm_sq := by
    have hsq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • z)) ^ 2) =
        fun z ↦ ε ^ (-(d : ℝ)) * g (ε⁻¹ • z) ^ 2 := by
      ext z
      rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
      ring_nf
    rw [hsq, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun w ↦ g w ^ 2) hε.le,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, g.l2_norm_sq, mul_one,
      ← Real.rpow_natCast ε d, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]

/-- Pointwise evaluation of a dilated window `g^ε`. -/
theorem dilate_apply (g : CoherentWindow d) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    (g.dilate hε) z = ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • z) :=
  rfl

/-- If `g` is supported in the open unit ball, then `g^ε` is supported in `Metric.ball 0 ε`. -/
theorem tsupport_dilate_subset_ball (g : CoherentWindow d) (hg : g.IsUnitBallSupported)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (g.dilate hε) ⊆ Metric.ball 0 ε := by
  intro z hz
  have hsub : tsupport (g.dilate hε) ⊆
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' tsupport g := by
    intro y hy
    refine ⟨ε⁻¹ • y, ?_, smul_inv_smul₀ hε.ne' y⟩
    by_contra hnot
    have hopen : IsOpen ((fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ) :=
      (Homeomorph.smulOfNeZero ε hε.ne').isOpenMap _
        (isOpen_compl_iff.mpr (isClosed_tsupport _))
    have hmem : y ∈ (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ :=
      ⟨ε⁻¹ • y, hnot, smul_inv_smul₀ hε.ne' y⟩
    have hzero : ∀ x ∈ (fun w : EuclideanSpace ℝ (Fin d) ↦ ε • w) '' (tsupport g)ᶜ,
        (g.dilate hε) x = 0 := by
      rintro _ ⟨w, hw, rfl⟩
      change ε ^ (-(d : ℝ) / 2) * g (ε⁻¹ • (ε • w)) = 0
      rw [inv_smul_smul₀ hε.ne', image_eq_zero_of_notMem_tsupport hw, mul_zero]
    exact notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) hzero) hy
  obtain ⟨w, hw, rfl⟩ := hsub hz
  have hw_lt : ‖w‖ < 1 := by
    have hmem := hg hw
    rwa [Metric.mem_ball, dist_zero_right] at hmem
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
  nlinarith

/-- Factorization predicate `g(z) = g₁(z₀) * g̃(z₁, ..., z_{d-1})` into nonnegative, even,
smooth, compactly supported, `L²`-normalized factors. -/
@[expose] def IsFactored {d : ℕ} [NeZero d] (g : CoherentWindow d) : Prop :=
  ∃ (g₁ : ℝ → ℝ) (gTilde : EuclideanSpace ℝ (Fin (d - 1)) → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) g₁ ∧ HasCompactSupport g₁ ∧ (∀ t, 0 ≤ g₁ t) ∧ (∀ t, g₁ (-t) = g₁ t) ∧
      (∫ t, g₁ t ^ 2 = 1) ∧ ContDiff ℝ (⊤ : ℕ∞) gTilde ∧ HasCompactSupport gTilde ∧
      (∀ w, 0 ≤ gTilde w) ∧ (∀ w, gTilde (-w) = gTilde w) ∧ (∫ w, gTilde w ^ 2 = 1) ∧
      ∀ z, g z = g₁ (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) *
        gTilde (WithLp.toLp 2 fun j : Fin (d - 1) ↦ z ⟨j.1 + 1, by omega⟩)

end CoherentWindow

/-- Normalized smooth bump function supported in `Metric.closedBall 0 (1 / 2)` on a
finite-dimensional real inner product space. -/
private def normalizedHalfBallBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] : E → ℝ :=
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  fun x ↦ (Real.sqrt (∫ y, φ y ^ 2))⁻¹ * φ x

private lemma normalizedHalfBallBump_props (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] :
    let g := normalizedHalfBallBump E
    ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g (-x) = g x) ∧
      (∫ x, g x ^ 2 = 1) ∧ tsupport g ⊆ Metric.closedBall 0 (1 / 2) := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hφ_int : Integrable (fun y ↦ φ y ^ 2) volume := by
    have hcont : Continuous fun y ↦ φ y ^ 2 := φ.continuous.pow 2
    have hsupp : HasCompactSupport fun y ↦ φ y ^ 2 :=
      φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hφ_pos : 0 < ∫ y, φ y ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg (φ y)) hφ_int]
    have hsub : Metric.ball (0 : E) (1 / 2) ⊆ Function.support (fun y ↦ φ y ^ 2) := by
      intro y hy
      rw [Function.mem_support]
      exact pow_ne_zero 2 (φ.pos_of_mem_ball hy).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) (measure_mono hsub)
  have hc_nonneg : 0 ≤ (Real.sqrt (∫ y, φ y ^ 2))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  dsimp only [normalizedHalfBallBump]
  refine ⟨contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ (Real.sqrt (∫ y, φ y ^ 2))⁻¹ * t) (mul_zero _),
    fun x ↦ mul_nonneg hc_nonneg φ.nonneg, fun x ↦ by rw [φ.neg], ?_, ?_⟩
  · have hsq : (fun x ↦ ((Real.sqrt (∫ y, φ y ^ 2))⁻¹ * φ x) ^ 2) =
        fun x ↦ (∫ y, φ y ^ 2)⁻¹ * φ x ^ 2 := by
      ext x
      rw [mul_pow, inv_pow, Real.sq_sqrt hφ_pos.le]
    rw [hsq, integral_const_mul, inv_mul_cancel₀ hφ_pos.ne']
  · exact tsupport_mul_subset_right.trans φ.tsupport_eq.subset

/-- Constructive existence of a unit-ball-supported coherent window in every dimension `d`. -/
theorem exists_unitBallCoherentWindow (d : ℕ) :
    ∃ g : CoherentWindow d, g.IsUnitBallSupported := by
  obtain ⟨hsmooth, hsupp, _, heven, hnorm, htsupp⟩ :=
    normalizedHalfBallBump_props (EuclideanSpace ℝ (Fin d))
  refine ⟨⟨normalizedHalfBallBump (EuclideanSpace ℝ (Fin d)), hsmooth, hsupp, heven, hnorm⟩, ?_⟩
  exact htsupp.trans (Metric.closedBall_subset_ball (by norm_num))

/-- Constructive existence of a nonnegative, factored, unit-ball-supported coherent window for
every `d ≥ 1`. -/
theorem exists_factoredUnitBallCoherentWindow (d : ℕ) [NeZero d] :
    ∃ g : CoherentWindow d, g.IsUnitBallSupported ∧ g.IsFactored ∧ ∀ z, 0 ≤ g z := by
  obtain ⟨hs1, hsupp1, hnn1, hev1, hnorm1, hts1⟩ := normalizedHalfBallBump_props ℝ
  obtain ⟨hs2, hsupp2, hnn2, hev2, hnorm2, hts2⟩ :=
    normalizedHalfBallBump_props (EuclideanSpace ℝ (Fin (d - 1)))
  let g₁ := normalizedHalfBallBump ℝ
  let gTilde := normalizedHalfBallBump (EuclideanSpace ℝ (Fin (d - 1)))
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let π₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd0⟩
  let πTail : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun z := WithLp.toLp 2 fun j : Fin (d - 1) ↦ z ⟨j.1 + 1, by omega⟩
        map_add' z₁ z₂ := by ext j; rfl
        map_smul' c z := by ext j; rfl }
  let gFun : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ g₁ (π₀ z) * gTilde (πTail z)
  have hg_ball : tsupport gFun ⊆ Metric.closedBall 0 (3 / 4 : ℝ) := by
    refine Metric.isClosed_closedBall.closure_subset_iff.mpr fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    have hz1 : π₀ z ∈ tsupport g₁ := subset_tsupport _ (left_ne_zero_of_mul hz)
    have hz2 : πTail z ∈ tsupport gTilde := subset_tsupport _ (right_ne_zero_of_mul hz)
    have hb1 : |π₀ z| ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hts1 hz1
    have hb2 : ‖πTail z‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hts2 hz2
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖z‖ ^ 2 = (π₀ z) ^ 2 + ‖πTail z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd0).symm⟩
      exact Fin.sum_univ_succ fun i : Fin (m + 1) ↦ z i ^ 2
    have h1_sq : (π₀ z) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (π₀ z)]
    have h2_sq : ‖πTail z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (πTail z)]
    have hle : ‖z‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg z]
  have hg_supp : HasCompactSupport gFun :=
    (isCompact_closedBall 0 (3 / 4 : ℝ)).of_isClosed_subset (isClosed_tsupport _) hg_ball
  have hg_norm : ∫ z, gFun z ^ 2 = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd0).symm⟩
    let eSplit : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
      ((PiLp.homeomorph 2 (fun _ : Fin (m + 1) ↦ ℝ)).toMeasurableEquiv.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).toMeasurableEquiv.symm)
    have hmp1 : MeasurePreserving
        (PiLp.homeomorph 2 (fun _ : Fin (m + 1) ↦ ℝ)).toMeasurableEquiv volume volume :=
      PiLp.volume_preserving_ofLp (Fin (m + 1))
    have hmp2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0)
        volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp3 : MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr
          (PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)).toMeasurableEquiv.symm)
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
    have hmp : MeasurePreserving eSplit volume (volume.prod volume) :=
      (hmp1.trans hmp2).trans hmp3
    have hcomp : (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ g₁ p.1 ^ 2 * gTilde p.2 ^ 2) ∘ eSplit =
        fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ gFun z ^ 2 := by
      ext z
      change g₁ (z 0) ^ 2 *
          gTilde (WithLp.toLp 2 fun j : Fin m ↦ z ((0 : Fin (m + 1)).succAbove j)) ^ 2 =
        (g₁ (z ⟨0, hd0⟩) *
          gTilde (WithLp.toLp 2 fun j : Fin (m + 1 - 1) ↦ z ⟨j.1 + 1, by omega⟩)) ^ 2
      rw [mul_pow]
      rfl
    rw [← hcomp]
    simp only [Function.comp_def]
    change ∫ (w : EuclideanSpace ℝ (Fin m)), gTilde w ^ 2 = 1 at hnorm2
    rw [hmp.integral_comp' (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ g₁ p.1 ^ 2 * gTilde p.2 ^ 2),
      integral_prod_mul (fun t : ℝ ↦ g₁ t ^ 2) (fun w : EuclideanSpace ℝ (Fin m) ↦ gTilde w ^ 2),
      hnorm1, hnorm2, mul_one]
  refine ⟨⟨gFun, (hs1.comp π₀.contDiff).mul (hs2.comp πTail.contDiff), hg_supp,
    fun z ↦ by
      dsimp only [gFun, g₁, gTilde]
      simp only [map_neg]
      rw [hev1, hev2], hg_norm⟩,
    hg_ball.trans (Metric.closedBall_subset_ball (by norm_num)),
    ⟨g₁, gTilde, hs1, hsupp1, hnn1, hev1, hnorm1, hs2, hsupp2, hnn2, hev2, hnorm2, fun _ ↦ rfl⟩,
    fun z ↦ mul_nonneg (hnn1 _) (hnn2 _)⟩

end Window

/-! ### Section 2.3: Coherent States and Phase-Space Overfilling (Proposition 2.5) -/

section CoherentStates

variable {d : ℕ}

local instance instSFiniteFreqMeasure (n : ℕ) : SFinite (freqMeasure n) := by
  rw [freqMeasure]
  infer_instance

/-- Pointwise coherent state `e_{ξ,y}(x) = exp(i ⟪ξ, x⟫_ℝ) * g(x - y)`. -/
@[expose] def coherentStateFun (g : CoherentWindow d) (ξ y x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y))

/-- Pointwise evaluation formula for `coherentStateFun`. -/
lemma coherentStateFun_apply (g : CoherentWindow d) (ξ y x : EuclideanSpace ℝ (Fin d)) :
    coherentStateFun g ξ y x = Complex.exp (Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y)) :=
  rfl

/-- Pointwise modulus `‖coherentStateFun g ξ y x‖ = |g (x - y)|`. -/
lemma norm_coherentStateFun (g : CoherentWindow d) (ξ y x : EuclideanSpace ℝ (Fin d)) :
    ‖coherentStateFun g ξ y x‖ = |g (x - y)| := by
  rw [coherentStateFun_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- `L²(ℝᵈ)` membership of `coherentStateFun g ξ y`. -/
lemma memLp_coherentStateFun (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    MemLp (coherentStateFun g ξ y) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (coherentStateFun g ξ y) := by
    change Continuous fun x ↦ coherentStateFun g ξ y x
    simp_rw [coherentStateFun_apply]
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  have heq : (fun x ↦ ‖coherentStateFun g ξ y x‖ ^ 2) = fun x ↦ g (x - y) ^ 2 := by
    ext x; rw [norm_coherentStateFun, sq_abs]
  rw [heq]
  exact g.integrable_sq.comp_sub_right y

/-- Coherent state `e_{ξ,y}` as an element of `Lp ℂ 2 volume`. -/
def coherentState (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_coherentStateFun g ξ y).toLp (coherentStateFun g ξ y)

/-- Definitional unfolding of `coherentState`. -/
theorem coherentState_def (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    coherentState g ξ y = (memLp_coherentStateFun g ξ y).toLp (coherentStateFun g ξ y) := by
  rfl

/-- Almost-everywhere evaluation of `coherentState g ξ y`. -/
lemma coeFn_coherentState (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    (coherentState g ξ y : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] coherentStateFun g ξ y :=
  (memLp_coherentStateFun g ξ y).coeFn_toLp

/-- Unit `L²` normalization `‖e_{ξ,y}‖ = 1`. -/
@[simp]
theorem norm_coherentState (g : CoherentWindow d) (ξ y : EuclideanSpace ℝ (Fin d)) :
    ‖coherentState g ξ y‖ = 1 := by
  have hsq : ‖coherentState g ξ y‖ ^ 2 = 1 := by
    rw [coherentState, Lp.norm_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (memLp_coherentStateFun g ξ y).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
      show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hlint : ∫⁻ x, ‖coherentStateFun g ξ y x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, g (x - y) ^ 2) := by
      have hint : Integrable (fun x ↦ g (x - y) ^ 2) volume := g.integrable_sq.comp_sub_right y
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        hint.aestronglyMeasurable, ENNReal.ofReal_toReal]
      · refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, norm_coherentStateFun, sq (g (x - y)), ENNReal.rpow_two,
          pow_two (ENNReal.ofReal _), ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self]
      · simp_rw [← Real.eNorm_of_nonneg (sq_nonneg _)]
        exact (hasFiniteIntegral_iff_eNorm.1 hint.hasFiniteIntegral).ne
    rw [hlint, integral_sub_right_eq_self (fun z ↦ g z ^ 2) y, g.l2_norm_sq, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)

private lemma l2_norm_sq_eq_integral (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  have hint : Integrable (fun x ↦ ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp u).integrable_norm_pow two_ne_zero
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  congr 2
  ext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

/-- Strong `L²` continuity of `(ξ, y) ↦ e_{ξ,y}`. -/
theorem continuous_coherentState (g : CoherentWindow d) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      coherentState g p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall 0
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (R + ‖p₀.2‖ + 1)
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall 0 (R + ‖p₀.2‖ + 1)
  have hsupp_near : ∀ p ∈ Metric.ball p₀ 1, ∀ x ∉ B₀,
      coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x = 0 := by
    intro p hp x hx
    have hp2 : dist p.2 p₀.2 < 1 := (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt hp
    have hx_gt : R + ‖p₀.2‖ + 1 < ‖x‖ := by
      simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hx
    have hx1 : x - p.2 ∉ tsupport g := by
      intro hmem
      have h1 : ‖x - p.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have h2 : ‖p.2 - p₀.2‖ < 1 := by simpa [dist_eq_norm] using hp2
      have h3 : ‖x‖ ≤ ‖x - p.2‖ + ‖p.2 - p₀.2‖ + ‖p₀.2‖ := by
        have htri : ‖(x - p.2) + (p.2 - p₀.2) + p₀.2‖ ≤
            ‖x - p.2‖ + ‖p.2 - p₀.2‖ + ‖p₀.2‖ := by
          linarith [norm_add_le ((x - p.2) + (p.2 - p₀.2)) p₀.2,
            norm_add_le (x - p.2) (p.2 - p₀.2)]
        have heq : (x - p.2) + (p.2 - p₀.2) + p₀.2 = x := by abel
        rwa [heq] at htri
      linarith
    have hx2 : x - p₀.2 ∉ tsupport g := by
      intro hmem
      have h1 : ‖x - p₀.2‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have h2 : ‖x‖ ≤ ‖x - p₀.2‖ + ‖p₀.2‖ := by
        have htri : ‖(x - p₀.2) + p₀.2‖ ≤ ‖x - p₀.2‖ + ‖p₀.2‖ := norm_add_le _ _
        have heq : (x - p₀.2) + p₀.2 = x := by abel
        rwa [heq] at htri
      linarith
    simp [coherentStateFun_apply, image_eq_zero_of_notMem_tsupport hx1,
      image_eq_zero_of_notMem_tsupport hx2]
  obtain ⟨M, hM⟩ := g.compactSupport.exists_bound_of_continuous g.continuous
  have hbound : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ∀ x,
      ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    intro p x
    have h1 : ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖ ≤ 2 * M := by
      calc ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖
          ≤ ‖coherentStateFun g p.1 p.2 x‖ + ‖coherentStateFun g p₀.1 p₀.2 x‖ := norm_sub_le _ _
        _ = |g (x - p.2)| + |g (x - p₀.2)| := by rw [norm_coherentStateFun, norm_coherentStateFun]
        _ ≤ M + M := add_le_add (by simpa [Real.norm_eq_abs] using hM (x - p.2))
            (by simpa [Real.norm_eq_abs] using hM (x - p₀.2))
        _ = 2 * M := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hnorm_sq (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ‖coherentState g p.1 p.2 - coherentState g p₀.1 p₀.2‖ ^ 2 =
        ∫ x, ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (coherentState g p.1 p.2) (coherentState g p₀.1 p₀.2),
      coeFn_coherentState g p.1 p.2, coeFn_coherentState g p₀.1 p₀.2] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2]
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := B₀.indicator fun _ ↦ (2 * M) ^ 2
  have hlim_sq : Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ x, ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖ ^ 2)
      (𝓝 p₀) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _x : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine .of_forall fun p ↦ ?_
      have hc : Continuous fun x ↦
          coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x := by
        simp_rw [coherentStateFun_apply]
        fun_prop
      exact (hc.norm.pow 2).aestronglyMeasurable
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds p₀ zero_lt_one) ?_
      intro p hp
      dsimp only [Set.mem_ofPred_eq]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hxB : x ∈ B₀
      · simp only [bound, Set.indicator_of_mem hxB, Real.norm_of_nonneg (sq_nonneg _)]
        exact hbound p x
      · simp [bound, hxB, hsupp_near p hp x hxB]
    · exact (integrableOn_const (hs := hB₀_comp.measure_lt_top.ne)).integrable_indicator
        hB₀_comp.measurableSet
    · refine .of_forall fun x ↦ ?_
      have hc : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x‖ ^ 2 := by
        have h1 : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            coherentStateFun g p.1 p.2 x - coherentStateFun g p₀.1 p₀.2 x := by
          simp_rw [coherentStateFun_apply]
          fun_prop
        exact h1.norm.pow 2
      simpa using hc.tendsto p₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hsqrt : Tendsto
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (‖coherentState g p.1 p.2 - coherentState g p₀.1 p₀.2‖ ^ 2))
      (𝓝 p₀) (𝓝 0) := by
    simp_rw [hnorm_sq]
    simpa [Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  simpa [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma coherentState_freq_integral (g : CoherentWindow d)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ ‖⟪coherentState g ξ y, f⟫_ℂ‖ ^ 2) (freqMeasure d) ∧
      ∫ ξ, ‖⟪coherentState g ξ y, f⟫_ℂ‖ ^ 2 ∂(freqMeasure d) =
        ∫ x, g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := g.compactSupport.exists_bound_of_continuous g.continuous
  let hy (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ↑(g (x - y)) * (f : EuclideanSpace ℝ (Fin d) → ℂ) x
  have hy_mem₂ : MemLp hy 2 volume := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (g (x - y) : ℂ) := by fun_prop
    refine MemLp.mono' (g := fun x ↦ M * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖)
      ((Lp.memLp f).norm.const_mul M)
      (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x ↦ ?_)
    have hMx : ‖(g (x - y) : ℂ)‖ ≤ M := by simpa [Complex.norm_real] using hM (x - y)
    calc ‖hy x‖ = ‖(g (x - y) : ℂ)‖ * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ := norm_mul _ _
      _ ≤ M * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ :=
          mul_le_mul_of_nonneg_right hMx (norm_nonneg _)
  have hy_int : Integrable hy volume := by
    obtain ⟨R, hR⟩ := g.compactSupport.isBounded.subset_closedBall 0
    have hsupp_sub : ∀ x ∉ Metric.closedBall y R, hy x = 0 := by
      intro x hx
      have hnot : x - y ∉ tsupport g := fun h ↦ hx (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR h)
      simp [hy, image_eq_zero_of_notMem_tsupport hnot]
    exact memLp_one_iff_integrable.1
      (hy_mem₂.mono_exponent_of_measure_support_ne_top hsupp_sub
        (isCompact_closedBall y R).measure_lt_top.ne one_le_two)
  have hinner_fourier (ξ : EuclideanSpace ℝ (Fin d)) :
      ⟪coherentState g ξ y, f⟫_ℂ = 𝓕 hy (((2 * Real.pi)⁻¹ : ℝ) • ξ) := by
    rw [L2.inner_def, Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coherentState g ξ y] with x hx
    rw [RCLike.inner_apply, hx, coherentStateFun_apply, map_mul (starRingEnd ℂ),
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      smul_eq_mul]
    dsimp only [hy]
    have hcomm : (f : EuclideanSpace ℝ (Fin d) → ℂ) x *
        (Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * ↑(g (x - y))) =
        Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) *
          (↑(g (x - y)) * (f : EuclideanSpace ℝ (Fin d) → ℂ) x) := by ring
    rw [hcomm]
    congr 2
    have hreal : ⟪x, ((2 * Real.pi)⁻¹ : ℝ) • ξ⟫_ℝ = (2 * Real.pi)⁻¹ * ⟪ξ, x⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    rw [hreal]
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hpi]
  have hF_mem₂ : MemLp (𝓕 hy) 2 volume := hy_int.memLp_fourier_two hy_mem₂
  have hF_sq : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 hy η‖ ^ 2) volume :=
    hF_mem₂.integrable_norm_pow two_ne_zero
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hscaled : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 hy (((2 * Real.pi)⁻¹ : ℝ) • ξ)‖ ^ 2) volume :=
    hF_sq.comp_smul (inv_ne_zero h2pi_pos.ne')
  refine ⟨?_, ?_⟩
  · simp_rw [hinner_fourier]
    exact hscaled.smul_measure ENNReal.ofReal_ne_top
  · simp_rw [hinner_fourier]
    rw [freqMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg h2pi_pos.le d)),
      Measure.integral_comp_inv_smul_of_nonneg volume
        (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 hy η‖ ^ 2) h2pi_pos.le,
      finrank_euclideanSpace, Fintype.card_fin, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero d h2pi_pos.ne'), one_smul]
    have hplanch := hy_int.eLpNorm_fourier_two_eq hy_mem₂
    have hF_toLp : ‖hF_mem₂.toLp (𝓕 hy)‖ ^ 2 = ∫ η, ‖𝓕 hy η‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hF_mem₂.coeFn_toLp] with η hη
      rw [hη]
    have hhy_toLp : ‖hy_mem₂.toLp hy‖ ^ 2 = ∫ x, ‖hy x‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hy_mem₂.coeFn_toLp] with x hx
      rw [hx]
    have hnorm_eq : (∫ η, ‖𝓕 hy η‖ ^ 2) = ∫ x, ‖hy x‖ ^ 2 := by
      rw [← hF_toLp, ← hhy_toLp, Lp.norm_toLp, Lp.norm_toLp, hplanch]
    rw [hnorm_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [hy, Complex.norm_real, mul_pow, sq_abs]

/-- Phase-space overfilling of coherent states: for any coherent window `g`, the coherent-state
family `(ξ, y) ↦ e_{ξ,y}` is overfilling in `Lp ℂ 2 volume` with respect to the Liouville measure
`(2π)⁻ᵈ dξ dy`. -/
theorem isOverfilling_coherentState (g : CoherentWindow d) :
    IsOverfilling ℂ (liouvilleMeasure d)
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ coherentState g p.1 p.2) := by
  rw [isOverfilling_iff_norm_sq_eq]
  refine ⟨(continuous_coherentState g).stronglyMeasurable, fun f ↦ ?_⟩
  have hprod_xy_meas : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g (q.1 - q.2) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) q.1‖ ^ 2)
      (volume.prod volume) := by
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g (q.1 - q.2) ^ 2 := by fun_prop
    exact h1.aestronglyMeasurable.mul (((Lp.aestronglyMeasurable f).norm.pow 2).comp_fst)
  have hinner_x (x : EuclideanSpace ℝ (Fin d)) :
      (∫ y, g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) =
        ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
    rw [integral_mul_const]
    have hsub : (fun y ↦ g (x - y) ^ 2) = fun y ↦ g (x + -y) ^ 2 := by
      ext y; rw [sub_eq_add_neg]
    rw [hsub, integral_neg_eq_self (fun y ↦ g (x + y) ^ 2) volume,
      integral_add_left_eq_self (fun z ↦ g z ^ 2) x, g.l2_norm_sq, one_mul]
  have hprod_xy_int : Integrable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g (q.1 - q.2) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) q.1‖ ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff hprod_xy_meas]
    refine ⟨.of_forall fun x ↦ ?_, ?_⟩
    · simpa using (g.integrable_sq.comp_sub_left x).mul_const
        (‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2)
    · have hnorm_x : (fun x ↦ ∫ y, ‖g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2‖) =
          fun x ↦ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
        ext x
        simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hinner_x x
      rw [hnorm_x]
      exact (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hy_outer_val :
      (∫ y, ∫ x, g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [← integral_prod_symm _ hprod_xy_int, integral_prod _ hprod_xy_int]
    simp_rw [hinner_x]
    exact (l2_norm_sq_eq_integral f).symm
  have hcont_pair : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖⟪coherentState g p.1 p.2, f⟫_ℂ‖ ^ 2 :=
    (continuous_norm.comp ((continuous_coherentState g).inner continuous_const)).pow 2
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖⟪coherentState g p.1 p.2, f⟫_ℂ‖ ^ 2)
      ((freqMeasure d).prod volume) := by
    rw [integrable_prod_iff' hcont_pair.aestronglyMeasurable]
    refine ⟨.of_forall fun y ↦ (coherentState_freq_integral g f y).1, ?_⟩
    have hnorm_y : (fun y ↦ ∫ ξ, ‖‖⟪coherentState g ξ y, f⟫_ℂ‖ ^ 2‖ ∂(freqMeasure d)) =
        fun y ↦ ∫ x, g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
      ext y
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (coherentState_freq_integral g f y).2
    rw [hnorm_y]
    exact hprod_xy_int.integral_prod_right
  have heq_double :
      (∫ p, ‖⟪coherentState g p.1 p.2, f⟫_ℂ‖ ^ 2 ∂((freqMeasure d).prod volume)) =
        ∫ y, ∫ x, g (x - y) ^ 2 * ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
    rw [integral_prod_symm _ hprod_int]
    simp_rw [fun y ↦ (coherentState_freq_integral g f y).2]
  rw [liouvilleMeasure_eq_prod, heq_double, hy_outer_val]

end CoherentStates

end Papers.arxiv_2406_16657
