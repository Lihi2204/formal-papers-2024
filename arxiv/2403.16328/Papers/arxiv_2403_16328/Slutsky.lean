module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.Portmanteau
public import Papers.arxiv_2403_16328.Tightness

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Uniform-over-Dimension Slutsky's Theorem

This module formalizes the joint convergence lemma and the uniform-over-dimension analogue of
Slutsky's theorem for families of real-valued random variables indexed by an arbitrary type `ι`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16328.tendsto_uniformContinuous_prodMk_of_tendstoUniformlyInProb`:
  unconditional uniform-over-`ι` convergence of expectations of bounded uniformly continuous
  functions on `ℝ × ℝ` for `(X n p, Y n p)` toward `(Xlim p, c p)` when `X n p ⟹ Xlim p` uniformly
  over `p`, `Y n p → c p` uniformly over `p` in probability, and `c` is bounded.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_prodMk_of_isTight` and
  `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_prodMk`: joint uniform-over-`ι`
  convergence in distribution `(X n p, Y n p) ⟹ (Xlim p, c p)` under uniform tightness or total
  variation relative compactness of `{(Q p).map (Xlim p)}`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_add_of_isTight` and
  `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_add_of_isTVRelativelyCompact`:
  additive uniform-over-`ι` Slutsky's theorem `X n p + Y n p ⟹ Xlim p + c p`.
* `tendstoUniformlyInDistributionRV_add_zero_of_isTight`,
  `tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_sub_of_isTight`, and
  `tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_of_isTight`: perturbation corollaries
  for asymptotically negligible remainders `R n p → 0` or differences `X n p - Y n p → 0` uniformly
  over `p` in probability.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_mul_of_isTight` and
  `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_mul_of_isTVRelativelyCompact`:
  multiplicative uniform-over-`ι` Slutsky's theorem `X n p * Y n p ⟹ c p * Xlim p`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_div_of_isTight` and
  `Papers.arxiv_2403_16328.tendstoUniformlyInDistributionRV_div_of_isTVRelativelyCompact`:
  quotient uniform-over-`ι` Slutsky's theorem `X n p / Y n p ⟹ Xlim p / c p` when `|c p|` is
  uniformly bounded above and bounded away from zero.

## Source correspondence

Formalizes Lemma and Theorem (`\label{Slutsky}`, parts `\label{s1}`) from `arXiv:2403.16328`.

## Formalization Notes

1. In `arXiv:2403.16328`, the statements of `\label{lemmaSlutsky}` and `\label{Slutsky}` omit a
   tightness or total variation relative compactness assumption `(A1)` on the limiting marginal
   laws `{(Q p).map (Xlim p)}`, whereas the proof of `\label{lemmaSlutsky}` applies the
   uniform-over-`p` Portmanteau implication `(ii) ⟹ (i)` (witnessed by
   `exists_counterexample_slutsky_without_tightness`). The bounded-uniformly-continuous step holds
   unconditionally, and `\label{lemmaSlutsky}` and `\label{Slutsky}` are proved under both uniform
   tightness (`IsTightFamilyMeasures`) and total variation relative compactness
   (`IsTVRelativelyCompact`).
2. In the proof of `\label{s3}` of `\label{Slutsky}`, the piecewise function defined as `x / y` on
   `|y| ≥ l / 2` and `2 x / l` on `|y| < l / 2` is discontinuous at `y = -l / 2` whenever `x ≠ 0`.
   The proof here uses the globally continuous regularization
   `(x, y) ↦ x * y / max (y ^ 2) ((l / 2) ^ 2)`, which equals `x / y` whenever `|y| ≥ l / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction Metric
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Private analytical and measure-theoretic helpers -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι; simp

private lemma iSup_lt_of_forall_le {ι : Type*} {f : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ c < ε, ∀ i, f i ≤ c) : ⨆ i, f i < ε := by
  obtain ⟨c, hc, hle⟩ := h
  by_cases hι : Nonempty ι
  · exact (ciSup_le hle).trans_lt hc
  · rw [not_nonempty_iff] at hι; simpa using hε

private lemma tendsto_iSup_zero_iff {ι : Type*} {f : ℕ → ι → ℝ}
    (hf_nonneg : ∀ n p, 0 ≤ f n p) (hf_bdd : ∀ n, BddAbove (range (f n))) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p, f n p < ε := by
  rw [Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn p ↦ (le_ciSup (hf_bdd n) p).trans_lt ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (iSup_nonneg_of_nonneg (hf_nonneg n))] using hN n hn
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg_of_nonneg (hf_nonneg n))]
    exact iSup_lt_of_forall_le hε ⟨ε / 2, half_lt_self hε, fun p ↦ (hN n hn p).le⟩

private lemma tendsto_iSup_zero_of_bound {ι : Type*} {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n p, 0 ≤ f n p) (hle : ∀ n p, f n p ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact squeeze_zero (fun n ↦ iSup_nonneg_of_nonneg (hf n)) (fun n ↦ ciSup_le (hle n)) hg

private lemma bddAbove_probReal {ι : Type*} {Ω : ι → Type*} [∀ p, MeasurableSpace (Ω p)]
    (P : (p : ι) → Measure (Ω p)) [∀ p, IsProbabilityMeasure (P p)]
    (S : (p : ι) → Set (Ω p)) :
    BddAbove (range fun p : ι ↦ (P p).real (S p)) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact measureReal_le_one⟩

private lemma bddAbove_abs_integral_sub {ι E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ ν : ι → Measure E) [∀ p, IsProbabilityMeasure (μ p)]
    [∀ p, IsProbabilityMeasure (ν p)] (f : E →ᵇ ℝ) :
    BddAbove (range fun p : ι ↦ |∫ x, f x ∂(μ p) - ∫ x, f x ∂(ν p)|) := by
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hle : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ], |∫ x, f x ∂ρ| ≤ ‖f‖ := fun ρ _ ↦ by
    simpa [Real.norm_eq_abs] using f.norm_integral_le_norm ρ
  exact (abs_sub _ _).trans (by linarith [hle (μ p), hle (ν p)])

private def sliceRightBCF (f : (ℝ × ℝ) →ᵇ ℝ) (a : ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous ⟨fun x : ℝ ↦ (x, a), continuous_id.prodMk continuous_const⟩

private lemma abs_integral_sliceRightBCF_sub_le (f : (ℝ × ℝ) →ᵇ ℝ) {a b ε δ : ℝ}
    (hδ : ∀ z w : ℝ × ℝ, dist z w < δ → dist (f z) (f w) < ε) (hab : dist a b < δ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    |∫ x, sliceRightBCF f a x ∂ρ - ∫ x, sliceRightBCF f b x ∂ρ| ≤ ε := by
  rw [← integral_sub ((sliceRightBCF f a).integrable ρ) ((sliceRightBCF f b).integrable ρ)]
  calc |∫ x, (sliceRightBCF f a x - sliceRightBCF f b x) ∂ρ|
    _ = ‖∫ x, (sliceRightBCF f a x - sliceRightBCF f b x) ∂ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖sliceRightBCF f a x - sliceRightBCF f b x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ε ∂ρ := by
      refine integral_mono (((sliceRightBCF f a).integrable ρ).sub
        ((sliceRightBCF f b).integrable ρ)).norm (integrable_const ε) fun x ↦ ?_
      have hdist : dist (x, a) (x, b) < δ := by
        simpa [Prod.dist_eq, dist_self, dist_nonneg] using hab
      exact (dist_eq_norm (f (x, a)) (f (x, b)) ▸ hδ (x, a) (x, b) hdist).le
    _ = ε := by simp

private lemma abs_integral_prodMk_sub_const_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {X₀ Y₀ : Ω₀ → ℝ}
    (hX₀ : AEMeasurable X₀ P₀) (hY₀ : AEMeasurable Y₀ P₀)
    (f : (ℝ × ℝ) →ᵇ ℝ) {c₀ ε δ' δ : ℝ} (hε : 0 ≤ ε) (hδ'_lt : δ' < δ)
    (hδ : ∀ z w : ℝ × ℝ, dist z w < δ → dist (f z) (f w) < ε) :
    |∫ z, f z ∂(P₀.map fun ω ↦ (X₀ ω, Y₀ ω)) - ∫ x, sliceRightBCF f c₀ x ∂(P₀.map X₀)| ≤
      ε + 2 * ‖f‖ * P₀.real {ω | δ' < dist (Y₀ ω) c₀} := by
  let μ₀ : Measure (ℝ × ℝ) := P₀.map fun ω ↦ (X₀ ω, Y₀ ω)
  let fc : (ℝ × ℝ) →ᵇ ℝ :=
    f.compContinuous ⟨fun z : ℝ × ℝ ↦ (z.1, c₀), continuous_fst.prodMk continuous_const⟩
  have hfc_eq : ∫ x, sliceRightBCF f c₀ x ∂(P₀.map X₀) = ∫ z, fc z ∂μ₀ := by
    rw [integral_map hX₀ (sliceRightBCF f c₀).continuous.aestronglyMeasurable,
      integral_map (hX₀.prodMk hY₀) fc.continuous.aestronglyMeasurable]
    rfl
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | δ' < dist z.2 c₀}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_snd.dist continuous_const)).measurableSet
  have hpt : ∀ z : ℝ × ℝ, ‖f z - fc z‖ ≤ ε + B.indicator (fun _ ↦ 2 * ‖f‖) z := fun z ↦ by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have h1 : ‖f z - fc z‖ ≤ ‖f z‖ + ‖fc z‖ := norm_sub_le _ _
      have h2 : ‖f z‖ ≤ ‖f‖ := f.norm_coe_le_norm z
      have h3 : ‖fc z‖ ≤ ‖f‖ := f.norm_coe_le_norm (z.1, c₀)
      linarith
    · rw [indicator_of_notMem hz, add_zero]
      have hz_le : dist z.2 c₀ ≤ δ' := not_lt.mp hz
      have hdist : dist z (z.1, c₀) < δ := by
        have hd : dist z (z.1, c₀) = dist z.2 c₀ := by
          simp [Prod.dist_eq, dist_self]
        exact (hd ▸ hz_le).trans_lt hδ'_lt
      exact (dist_eq_norm (f z) (f (z.1, c₀)) ▸ hδ z (z.1, c₀) hdist).le
  have hB_int : Integrable (B.indicator fun _ : ℝ × ℝ ↦ 2 * ‖f‖) μ₀ :=
    (integrable_const (2 * ‖f‖)).indicator hB_meas
  have hB_prob : μ₀.real B = P₀.real {ω | δ' < dist (Y₀ ω) c₀} := by
    simp only [Measure.real, μ₀, Measure.map_apply_of_aemeasurable (hX₀.prodMk hY₀) hB_meas]
    rfl
  rw [hfc_eq, ← integral_sub (f.integrable μ₀) (fc.integrable μ₀)]
  calc |∫ z, (f z - fc z) ∂μ₀|
    _ = ‖∫ z, (f z - fc z) ∂μ₀‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖f z - fc z‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (ε + B.indicator (fun _ ↦ 2 * ‖f‖) z) ∂μ₀ :=
      integral_mono ((f.integrable μ₀).sub (fc.integrable μ₀)).norm
        ((integrable_const ε).add hB_int) hpt
    _ = ∫ _z, ε ∂μ₀ + ∫ z, B.indicator (fun _ ↦ 2 * ‖f‖) z ∂μ₀ :=
      integral_add (integrable_const ε) hB_int
    _ = ε + 2 * ‖f‖ * P₀.real {ω | δ' < dist (Y₀ ω) c₀} := by
      rw [integral_const, probReal_univ, one_smul, integral_indicator hB_meas,
        setIntegral_const, smul_eq_mul, mul_comm, hB_prob]

private lemma map_prodMk_const_eq_prod_dirac {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Q₀ : Measure Ω₀} [IsProbabilityMeasure Q₀] {X₀ : Ω₀ → ℝ}
    (hX₀ : AEMeasurable X₀ Q₀) (c₀ : ℝ) :
    Q₀.map (fun ω' ↦ (X₀ ω', c₀)) = (Q₀.map X₀).prod (Measure.dirac c₀) := by
  rw [Measure.prod_dirac]
  exact (AEMeasurable.map_map_of_aemeasurable measurable_prodMk_right.aemeasurable hX₀).symm

private noncomputable def regularizedDiv (l : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * z.2 / max (z.2 ^ 2) ((l / 2) ^ 2)

private lemma continuous_regularizedDiv {l : ℝ} (hl : 0 < l) :
    Continuous (regularizedDiv l) := by
  refine Continuous.div (continuous_fst.mul continuous_snd)
    ((continuous_snd.pow 2).max continuous_const) fun z ↦ ?_
  have hpos : 0 < (l / 2) ^ 2 := by positivity
  exact (hpos.trans_le (le_max_right (z.2 ^ 2) ((l / 2) ^ 2))).ne'

private lemma regularizedDiv_eq_div {l x y : ℝ} (hl : 0 < l) (hy : l / 2 ≤ |y|) :
    regularizedDiv l (x, y) = x / y := by
  have hy_pos : 0 < |y| := (half_pos hl).trans_le hy
  have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
  have hsq : (l / 2) ^ 2 ≤ y ^ 2 := by
    calc (l / 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
      _ = y ^ 2 := sq_abs y
  dsimp [regularizedDiv]
  rw [max_eq_left hsq]
  field_simp [hy_ne]

/-! ### Joint convergence and uniform-over-dimension Slutsky's theorem -/

section Slutsky

variable {ι : Type*}
  {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
  {P : (n : ℕ) → (p : ι) → Measure (Ω n p)} [∀ n p, IsProbabilityMeasure (P n p)]
  {Ω' : ι → Type*} [∀ p, MeasurableSpace (Ω' p)]
  {Q : (p : ι) → Measure (Ω' p)} [∀ p, IsProbabilityMeasure (Q p)]

/-- **Unconditional bounded-uniformly-continuous joint convergence step**: if `X n p` converges in
distribution to `Xlim p` uniformly over `p : ι`, `Y n p` converges in probability to a bounded
family of constants `c p` uniformly over `p : ι`, and `f : (ℝ × ℝ) →ᵇ ℝ` is uniformly continuous,
then the supremum over `p : ι` of the expectation difference between
`(P n p).map (fun ω ↦ (X n p ω, Y n p ω))` and `(Q p).map (fun ω' ↦ (Xlim p ω', c p))` against `f`
tends to `0` as `n → ∞` without any tightness assumption on `{Xlim p}`. -/
theorem tendsto_uniformContinuous_prodMk_of_tendstoUniformlyInProb
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (f : (ℝ × ℝ) →ᵇ ℝ) (hf_uc : UniformContinuous f) :
    Tendsto (fun n ↦ ⨆ p : ι,
      |∫ x, f x ∂((P n p).map fun ω ↦ (X n p ω, Y n p ω)) -
        ∫ x, f x ∂((Q p).map fun ω' ↦ (Xlim p ω', c p))|) atTop (𝓝 0) := by
  let μ : ℕ → ι → Measure (ℝ × ℝ) := fun n p ↦ (P n p).map fun ω ↦ (X n p ω, Y n p ω)
  let ν : ι → Measure (ℝ × ℝ) := fun p ↦ (Q p).map fun ω' ↦ (Xlim p ω', c p)
  rw [tendsto_iSup_zero_iff (fun _ _ ↦ abs_nonneg _)
    (fun n ↦ bddAbove_abs_integral_sub (μ n) ν f)]
  intro η hη
  set ε : ℝ := η / 4
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hf_uc ε hε
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt : δ' < δ := half_lt_self hδ_pos
  obtain ⟨M, hM⟩ := hc_bdd
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := -M) (b := M)).elim_finite_subcover
    (fun a : ℝ ↦ ball a δ') (fun _ ↦ isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hδ'_pos⟩)
  rw [tendstoUniformlyInDistributionRV_def, tendstoUniformlyInDistribution_def] at hX_dist
  rw [tendstoUniformlyInProb_def] at hY_prob
  let gridTerm : ℕ → ℝ → ℝ := fun n b ↦ ⨆ q : ι,
    |∫ x, sliceRightBCF f b x ∂((P n q).map (X n q)) -
      ∫ x, sliceRightBCF f b x ∂((Q q).map (Xlim q))|
  let S₁ : ℕ → ℝ := fun n ↦ ∑ a ∈ t, gridTerm n a
  let S₂ : ℕ → ℝ := fun n ↦ 2 * ‖f‖ * ⨆ q : ι, (P n q).real {ω | δ' < dist (Y n q ω) (c q)}
  have hS₁_tend : Tendsto S₁ atTop (𝓝 0) := by
    simpa [S₁, gridTerm] using tendsto_finsetSum t fun a _ ↦ hX_dist (sliceRightBCF f a)
  have hS₂_tend : Tendsto S₂ atTop (𝓝 0) := by
    simpa [S₂] using tendsto_const_nhds.mul (hY_prob δ' hδ'_pos)
  have hS_tend : Tendsto (fun n ↦ S₁ n + S₂ n) atTop (𝓝 0) := by
    simpa using hS₁_tend.add hS₂_tend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hS_tend) (η / 4) (by positivity)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hS_nonneg : 0 ≤ S₁ n + S₂ n := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (by positivity) (iSup_nonneg_of_nonneg fun _ ↦ measureReal_nonneg))
  have hS_lt : S₁ n + S₂ n < η / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg hS_nonneg] using hN n hn
  obtain ⟨a, hat, hca⟩ := mem_iUnion₂.mp (ht (abs_le.mp (hM p)))
  have hca_δ : dist (c p) a < δ := (mem_ball.mp hca).trans hδ'_lt
  have hν_eq : ∫ x, f x ∂(ν p) = ∫ x, sliceRightBCF f (c p) x ∂((Q p).map (Xlim p)) := by
    rw [integral_map ((hXlim_meas p).prodMk aemeasurable_const) f.continuous.aestronglyMeasurable,
      integral_map (hXlim_meas p) (sliceRightBCF f (c p)).continuous.aestronglyMeasurable]
    rfl
  have hb_prob : |∫ x, f x ∂(μ n p) - ∫ x, sliceRightBCF f (c p) x ∂((P n p).map (X n p))| ≤
      ε + S₂ n := by
    refine (abs_integral_prodMk_sub_const_le (hX_meas n p) (hY_meas n p) f hε.le hδ'_lt hδ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact le_ciSup (bddAbove_probReal (P n) (fun q ↦ {ω | δ' < dist (Y n q ω) (c q)})) p
  have hb_net₁ := abs_integral_sliceRightBCF_sub_le f hδ hca_δ ((P n p).map (X n p))
  have hb_net₂ := abs_integral_sliceRightBCF_sub_le f hδ (dist_comm (c p) a ▸ hca_δ)
    ((Q p).map (Xlim p))
  have hb_grid :
      |∫ x, sliceRightBCF f a x ∂((P n p).map (X n p)) -
        ∫ x, sliceRightBCF f a x ∂((Q p).map (Xlim p))| ≤ S₁ n := by
    refine (le_ciSup (bddAbove_abs_integral_sub
      (fun q ↦ (P n q).map (X n q)) (fun q ↦ (Q q).map (Xlim q)) (sliceRightBCF f a)) p).trans ?_
    exact Finset.single_le_sum (f := gridTerm n)
      (fun _ _ ↦ iSup_nonneg_of_nonneg fun _ ↦ abs_nonneg _) hat
  rw [hν_eq]
  set I₀ := ∫ x, f x ∂(μ n p)
  set I₁ := ∫ x, sliceRightBCF f (c p) x ∂((P n p).map (X n p))
  set I₂ := ∫ x, sliceRightBCF f a x ∂((P n p).map (X n p))
  set I₃ := ∫ x, sliceRightBCF f a x ∂((Q p).map (Xlim p))
  set I₄ := ∫ x, sliceRightBCF f (c p) x ∂((Q p).map (Xlim p))
  have htri : |I₀ - I₄| ≤ |I₀ - I₁| + |I₁ - I₂| + |I₂ - I₃| + |I₃ - I₄| := by
    rw [show I₀ - I₄ = (I₀ - I₁) + (I₁ - I₂) + (I₂ - I₃) + (I₃ - I₄) by ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  linarith [show 3 * ε + η / 4 = η by dsimp [ε]; ring]

/-- **Joint uniform-over-dimension convergence lemma** (under uniform tightness): if the limiting
marginal distributions `(Q p).map (Xlim p)` are uniformly tight, `X n p` converges in distribution
to `Xlim p` uniformly over `p : ι`, and `Y n p` converges in probability to a bounded family of
constants `c p` uniformly over `p : ι`, then `(X n p, Y n p)` converges in distribution to
`(Xlim p, c p)` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_prodMk_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ (X n p ω, Y n p ω)) (fun p ω' ↦ (Xlim p ω', c p)) := by
  have htight : IsTightFamilyMeasures (fun p ↦ (Q p).map fun ω' ↦ (Xlim p ω', c p)) := by
    simpa only [← map_prodMk_const_eq_prod_dirac (hXlim_meas _) (c _)] using
      hXlim_tight.prod_dirac_of_bdd hc_bdd
  rw [tendstoUniformlyInDistributionRV_def]
  exact tendstoUniformlyInDistribution_of_uniformContinuous_of_isTight htight
    (tendsto_uniformContinuous_prodMk_of_tendstoUniformlyInProb hX_meas hY_meas hXlim_meas
      hX_dist hY_prob hc_bdd)

/-- **Joint uniform-over-dimension convergence lemma** (under total variation relative compactness):
if the limiting marginal distributions `(Q p).map (Xlim p)` are relatively compact in total
variation, `X n p` converges in distribution to `Xlim p` uniformly over `p : ι`, and `Y n p`
converges in probability to a bounded family of constants `c p` uniformly over `p : ι`, then
`(X n p, Y n p)` converges in distribution to `(Xlim p, c p)` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_prodMk
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tv : IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ (X n p ω, Y n p ω)) (fun p ω' ↦ (Xlim p ω', c p)) :=
  tendstoUniformlyInDistributionRV_prodMk_of_isTight hX_meas hY_meas hXlim_meas
    hXlim_tv.isTightFamilyMeasures hX_dist hY_prob hc_bdd

/-- **Uniform-over-dimension Slutsky's theorem for addition** (under uniform tightness): if the
limiting marginal distributions `(Q p).map (Xlim p)` are uniformly tight, `X n p` converges in
distribution to `Xlim p` uniformly over `p : ι`, and `Y n p` converges in probability to a bounded
family of constants `c p` uniformly over `p : ι`, then `X n p + Y n p` converges in distribution to
`Xlim p + c p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_add_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω + Y n p ω) (fun p ω' ↦ Xlim p ω' + c p) :=
  (tendstoUniformlyInDistributionRV_prodMk_of_isTight hX_meas hY_meas hXlim_meas hXlim_tight
    hX_dist hY_prob hc_bdd).continuous_comp
    (fun n p ↦ (hX_meas n p).prodMk (hY_meas n p))
    (fun p ↦ (hXlim_meas p).prodMk aemeasurable_const)
    continuous_add

/-- **Uniform-over-dimension Slutsky's theorem for addition** (under total variation relative
compactness): if `(Q p).map (Xlim p)` is relatively compact in total variation, `X n p` converges
in distribution to `Xlim p` uniformly over `p : ι`, and `Y n p` converges in probability to a
bounded family of constants `c p` uniformly over `p : ι`, then `X n p + Y n p` converges in
distribution to `Xlim p + c p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_add_of_isTVRelativelyCompact
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tv : IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω + Y n p ω) (fun p ω' ↦ Xlim p ω' + c p) :=
  tendstoUniformlyInDistributionRV_add_of_isTight hX_meas hY_meas hXlim_meas
    hXlim_tv.isTightFamilyMeasures hX_dist hY_prob hc_bdd

/-- **Additive zero-perturbation corollary of uniform-over-dimension Slutsky's theorem** (under
uniform tightness): if `(Q p).map (Xlim p)` is uniformly tight, `X n p` converges in distribution to
`Xlim p` uniformly over `p : ι`, and `R n p` converges in probability to `0` uniformly over `p : ι`,
then `X n p + R n p` converges in distribution to `Xlim p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_add_zero_of_isTight
    {X R : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hR_meas : ∀ n p, AEMeasurable (R n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hR_prob : TendstoUniformlyInProb P R (fun _ _ _ ↦ 0)) :
    TendstoUniformlyInDistributionRV P Q (fun n p ω ↦ X n p ω + R n p ω) Xlim := by
  simpa only [add_zero] using tendstoUniformlyInDistributionRV_add_of_isTight
    hX_meas hR_meas hXlim_meas hXlim_tight hX_dist hR_prob ⟨0, fun _ ↦ by simp⟩

/-- **Difference-in-probability corollary of uniform-over-dimension Slutsky's theorem** (under
uniform tightness): if `(Q p).map (Xlim p)` is uniformly tight, `Y n p` converges in distribution to
`Xlim p` uniformly over `p : ι`, and `X n p - Y n p` converges in probability to `0` uniformly over
`p : ι`, then `X n p` converges in distribution to `Xlim p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_sub_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hY_dist : TendstoUniformlyInDistributionRV P Q Y Xlim)
    (hsub_prob : TendstoUniformlyInProb P (fun n p ω ↦ X n p ω - Y n p ω) (fun _ _ _ ↦ 0)) :
    TendstoUniformlyInDistributionRV P Q X Xlim := by
  simpa only [Pi.sub_apply, add_sub_cancel] using
    tendstoUniformlyInDistributionRV_add_zero_of_isTight
      hY_meas (fun n p ↦ (hX_meas n p).sub (hY_meas n p)) hXlim_meas hXlim_tight hY_dist hsub_prob

/-- **Asymptotic-equivalence corollary of uniform-over-dimension Slutsky's theorem** (under uniform
tightness): if `(Q p).map (Xlim p)` is uniformly tight, `Y n p` converges in distribution to
`Xlim p` uniformly over `p : ι`, and `TendstoUniformlyInProb P X Y` holds, then `X n p` converges in
distribution to `Xlim p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hY_dist : TendstoUniformlyInDistributionRV P Q Y Xlim)
    (hXY_prob : TendstoUniformlyInProb P X Y) :
    TendstoUniformlyInDistributionRV P Q X Xlim := by
  refine tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_sub_of_isTight
    hX_meas hY_meas hXlim_meas hXlim_tight hY_dist ?_
  rw [tendstoUniformlyInProb_def] at hXY_prob ⊢
  simpa only [dist_zero_right, Real.dist_eq, Real.norm_eq_abs] using hXY_prob

/-- **Difference-in-probability corollary of uniform-over-dimension Slutsky's theorem** (under total
variation relative compactness): if `(Q p).map (Xlim p)` is relatively compact in total variation,
`Y n p` converges in distribution to `Xlim p` uniformly over `p : ι`, and `X n p - Y n p` converges
in probability to `0` uniformly over `p : ι`, then `X n p` converges in distribution to `Xlim p`
uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_sub
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tv : IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)))
    (hY_dist : TendstoUniformlyInDistributionRV P Q Y Xlim)
    (hsub_prob : TendstoUniformlyInProb P (fun n p ω ↦ X n p ω - Y n p ω) (fun _ _ _ ↦ 0)) :
    TendstoUniformlyInDistributionRV P Q X Xlim :=
  tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_sub_of_isTight hX_meas hY_meas
    hXlim_meas hXlim_tv.isTightFamilyMeasures hY_dist hsub_prob

/-- **Uniform-over-dimension Slutsky's theorem for multiplication** (under uniform tightness): if
`(Q p).map (Xlim p)` is uniformly tight, `X n p` converges in distribution to `Xlim p` uniformly
over `p : ι`, and `Y n p` converges in probability to a bounded family of constants `c p` uniformly
over `p : ι`, then `X n p * Y n p` converges in distribution to `c p * Xlim p` uniformly over
`p : ι`. -/
theorem tendstoUniformlyInDistributionRV_mul_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω * Y n p ω) (fun p ω' ↦ c p * Xlim p ω') := by
  have h := (tendstoUniformlyInDistributionRV_prodMk_of_isTight hX_meas hY_meas hXlim_meas
    hXlim_tight hX_dist hY_prob hc_bdd).continuous_comp
    (fun n p ↦ (hX_meas n p).prodMk (hY_meas n p))
    (fun p ↦ (hXlim_meas p).prodMk aemeasurable_const)
    continuous_mul
  simpa only [mul_comm (Xlim _ _) (c _)] using h

/-- **Uniform-over-dimension Slutsky's theorem for multiplication** (under total variation relative
compactness): if `(Q p).map (Xlim p)` is relatively compact in total variation, `X n p` converges
in distribution to `Xlim p` uniformly over `p : ι`, and `Y n p` converges in probability to a
bounded family of constants `c p` uniformly over `p : ι`, then `X n p * Y n p` converges in
distribution to `c p * Xlim p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_mul_of_isTVRelativelyCompact
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tv : IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω * Y n p ω) (fun p ω' ↦ c p * Xlim p ω') :=
  tendstoUniformlyInDistributionRV_mul_of_isTight hX_meas hY_meas hXlim_meas
    hXlim_tv.isTightFamilyMeasures hX_dist hY_prob hc_bdd

/-- **Uniform-over-dimension Slutsky's theorem for division** (under uniform tightness): if
`(Q p).map (Xlim p)` is uniformly tight, `X n p` converges in distribution to `Xlim p` uniformly
over `p : ι`, `Y n p` converges in probability to `c p` uniformly over `p : ι`, and `|c p|` is both
bounded above and uniformly bounded away from zero (`∃ l > 0, ∀ p, l ≤ |c p|`), then
`X n p / Y n p` converges in distribution to `Xlim p / c p` uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_div_of_isTight
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tight : IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_away : ∃ l : ℝ, 0 < l ∧ ∀ p, l ≤ |c p|) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω / Y n p ω) (fun p ω' ↦ Xlim p ω' / c p) := by
  obtain ⟨l, hl, hcl⟩ := hc_away
  let μ : ℕ → ι → Measure (ℝ × ℝ) := fun n p ↦ (P n p).map fun ω ↦ (X n p ω, Y n p ω)
  let ν : ι → Measure (ℝ × ℝ) := fun p ↦ (Q p).map fun ω' ↦ (Xlim p ω', c p)
  have hjoint : TendstoUniformlyInDistribution μ ν :=
    (tendstoUniformlyInDistributionRV_def P Q _ _).mp
      (tendstoUniformlyInDistributionRV_prodMk_of_isTight hX_meas hY_meas hXlim_meas hXlim_tight
        hX_dist hY_prob hc_bdd)
  rw [tendstoUniformlyInDistribution_def] at hjoint
  rw [tendstoUniformlyInProb_def] at hY_prob
  rw [tendstoUniformlyInDistributionRV_def, tendstoUniformlyInDistribution_def]
  intro f
  let h : (ℝ × ℝ) →ᵇ ℝ := f.compContinuous ⟨regularizedDiv l, continuous_regularizedDiv hl⟩
  let G : ℕ → ℝ := fun n ↦
    2 * ‖f‖ * (⨆ q : ι, (P n q).real {ω | l / 2 < dist (Y n q ω) (c q)}) +
      ⨆ q : ι, |∫ z, h z ∂(μ n q) - ∫ z, h z ∂(ν q)|
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 * ‖f‖ * ⨆ q : ι,
        (P n q).real {ω | l / 2 < dist (Y n q ω) (c q)}) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hY_prob (l / 2) (half_pos hl))
    simpa [G] using h1.add (hjoint h)
  refine tendsto_iSup_zero_of_bound (fun _ _ ↦ abs_nonneg _) (fun n p ↦ ?_) hG_tend
  have hdiv_meas : Measurable (fun z : ℝ × ℝ ↦ z.1 / z.2) := measurable_fst.div measurable_snd
  have hmap_div : (P n p).map (fun ω ↦ X n p ω / Y n p ω) = (μ n p).map (fun z ↦ z.1 / z.2) :=
    (AEMeasurable.map_map_of_aemeasurable hdiv_meas.aemeasurable
      ((hX_meas n p).prodMk (hY_meas n p))).symm
  have hint_P : ∫ u, f u ∂((P n p).map (fun ω ↦ X n p ω / Y n p ω)) =
      ∫ z, f (z.1 / z.2) ∂(μ n p) := by
    rw [hmap_div, integral_map hdiv_meas.aemeasurable f.continuous.aestronglyMeasurable]
  have hint_Q : ∫ u, f u ∂((Q p).map (fun ω' ↦ Xlim p ω' / c p)) = ∫ z, h z ∂(ν p) := by
    have hdiv_lim : AEMeasurable (fun ω' ↦ Xlim p ω' / c p) (Q p) :=
      (hXlim_meas p).div aemeasurable_const
    rw [integral_map hdiv_lim f.continuous.aestronglyMeasurable,
      integral_map ((hXlim_meas p).prodMk aemeasurable_const) h.continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
    have hcp : l / 2 ≤ |c p| := (half_lt_self hl).le.trans (hcl p)
    change f (Xlim p ω' / c p) = f (regularizedDiv l (Xlim p ω', c p))
    rw [regularizedDiv_eq_div hl hcp]
  have hf_div_int : Integrable (fun z : ℝ × ℝ ↦ f (z.1 / z.2)) (μ n p) :=
    Integrable.of_bound (f.continuous.measurable.comp hdiv_meas).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun z ↦ f.norm_coe_le_norm (z.1 / z.2))
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | l / 2 < dist z.2 (c p)}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt continuous_const (continuous_snd.dist continuous_const)).measurableSet
  have hB_int : Integrable (B.indicator fun _ : ℝ × ℝ ↦ 2 * ‖f‖) (μ n p) :=
    (integrable_const (2 * ‖f‖)).indicator hB_meas
  have hpt : ∀ z : ℝ × ℝ, ‖f (z.1 / z.2) - h z‖ ≤ B.indicator (fun _ ↦ 2 * ‖f‖) z := fun z ↦ by
    by_cases hy : l / 2 ≤ |z.2|
    · have heq : h z = f (z.1 / z.2) := by
        change f (regularizedDiv l (z.1, z.2)) = f (z.1 / z.2)
        rw [regularizedDiv_eq_div hl hy]
      rw [heq, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) z
    · have hzB : z ∈ B := by
        change l / 2 < dist z.2 (c p)
        rw [Real.dist_eq, abs_sub_comm]
        have hsub := abs_sub_abs_le_abs_sub (c p) z.2
        linarith [hcl p, not_le.mp hy]
      rw [indicator_of_mem hzB]
      have h1 : ‖f (z.1 / z.2) - h z‖ ≤ ‖f (z.1 / z.2)‖ + ‖h z‖ := norm_sub_le _ _
      have h2 : ‖f (z.1 / z.2)‖ ≤ ‖f‖ := f.norm_coe_le_norm _
      have h3 : ‖h z‖ ≤ ‖f‖ := f.norm_coe_le_norm (regularizedDiv l z)
      linarith
  have hB_prob : (μ n p).real B = (P n p).real {ω | l / 2 < dist (Y n p ω) (c p)} := by
    simp only [Measure.real, μ,
      Measure.map_apply_of_aemeasurable ((hX_meas n p).prodMk (hY_meas n p)) hB_meas]
    rfl
  have hdiff₁ : |∫ z, f (z.1 / z.2) ∂(μ n p) - ∫ z, h z ∂(μ n p)| ≤
      2 * ‖f‖ * (P n p).real {ω | l / 2 < dist (Y n p ω) (c p)} := by
    rw [← integral_sub hf_div_int (h.integrable (μ n p))]
    calc |∫ z, (f (z.1 / z.2) - h z) ∂(μ n p)|
      _ = ‖∫ z, (f (z.1 / z.2) - h z) ∂(μ n p)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖f (z.1 / z.2) - h z‖ ∂(μ n p) := norm_integral_le_integral_norm _
      _ ≤ ∫ z, B.indicator (fun _ ↦ 2 * ‖f‖) z ∂(μ n p) :=
        integral_mono (hf_div_int.sub (h.integrable (μ n p))).norm hB_int hpt
      _ = 2 * ‖f‖ * (P n p).real {ω | l / 2 < dist (Y n p ω) (c p)} := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm, hB_prob]
  rw [hint_P, hint_Q]
  have htri : |∫ z, f (z.1 / z.2) ∂(μ n p) - ∫ z, h z ∂(ν p)| ≤
      |∫ z, f (z.1 / z.2) ∂(μ n p) - ∫ z, h z ∂(μ n p)| +
        |∫ z, h z ∂(μ n p) - ∫ z, h z ∂(ν p)| := by
    simpa using abs_sub_le (∫ z, f (z.1 / z.2) ∂(μ n p)) (∫ z, h z ∂(μ n p)) (∫ z, h z ∂(ν p))
  refine htri.trans (add_le_add (hdiff₁.trans ?_)
    (le_ciSup (bddAbove_abs_integral_sub (μ n) ν h) p))
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (bddAbove_probReal (P n) (fun q ↦ {ω | l / 2 < dist (Y n q ω) (c q)})) p)
    (by positivity)

/-- **Uniform-over-dimension Slutsky's theorem for division** (under total variation relative
compactness): if `(Q p).map (Xlim p)` is relatively compact in total variation, `X n p` converges
in distribution to `Xlim p` uniformly over `p : ι`, `Y n p` converges in probability to `c p`
uniformly over `p : ι`, and `|c p|` is both bounded above and uniformly bounded away from zero
(`∃ l > 0, ∀ p, l ≤ |c p|`), then `X n p / Y n p` converges in distribution to `Xlim p / c p`
uniformly over `p : ι`. -/
theorem tendstoUniformlyInDistributionRV_div_of_isTVRelativelyCompact
    {X Y : (n : ℕ) → (p : ι) → Ω n p → ℝ} {Xlim : (p : ι) → Ω' p → ℝ} {c : ι → ℝ}
    (hX_meas : ∀ n p, AEMeasurable (X n p) (P n p))
    (hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p))
    (hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p))
    (hXlim_tv : IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)))
    (hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim)
    (hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p))
    (hc_bdd : ∃ M : ℝ, ∀ p, |c p| ≤ M)
    (hc_away : ∃ l : ℝ, 0 < l ∧ ∀ p, l ≤ |c p|) :
    TendstoUniformlyInDistributionRV P Q
      (fun n p ω ↦ X n p ω / Y n p ω) (fun p ω' ↦ Xlim p ω' / c p) :=
  tendstoUniformlyInDistributionRV_div_of_isTight hX_meas hY_meas hXlim_meas
    hXlim_tv.isTightFamilyMeasures hX_dist hY_prob hc_bdd hc_away

end Slutsky

/-! ### Non-vacuity witness -/

section NonVacuity

private lemma tendstoUniformlyInProb_add_inv_nat {ι : Type*}
    {Ω : ℕ → ι → Type*} [∀ n p, MeasurableSpace (Ω n p)]
    (P : (n : ℕ) → (p : ι) → Measure (Ω n p)) [∀ n p, IsProbabilityMeasure (P n p)]
    (g : (n : ℕ) → (p : ι) → Ω n p → ℝ) :
    TendstoUniformlyInProb P (fun n p ω ↦ g n p ω + 1 / ((n + 1 : ℕ) : ℝ)) g := by
  refine tendstoUniformlyInProb_of_forall_integral_sq
    (fun _ _ ↦ by simp [add_sub_cancel_left]) fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hδ)
  refine ⟨N, fun n hn _ ↦ ?_⟩
  have hnonneg : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [add_sub_cancel_left, integral_const, probReal_univ, one_smul, Real.norm_eq_abs,
    abs_of_nonneg hnonneg]
  have hle : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hlt : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < Real.sqrt δ :=
    hle.trans_lt (by simpa [Nat.cast_add, Nat.cast_one] using hN)
  calc ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2
    _ < (Real.sqrt δ) ^ 2 := sq_lt_sq' (by linarith) hlt
    _ = δ := Real.sq_sqrt hδ.le

private example :
    ∃ (P : ℕ → ℕ → Measure ℝ) (Q : ℕ → Measure ℝ)
      (X Y : ℕ → ℕ → ℝ → ℝ) (Xlim : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
      (∀ n p, IsProbabilityMeasure (P n p)) ∧
      (∀ p, IsProbabilityMeasure (Q p)) ∧
      IsTVRelativelyCompact (fun p ↦ (Q p).map (Xlim p)) ∧
      IsTightFamilyMeasures (fun p ↦ (Q p).map (Xlim p)) ∧
      (∃ M : ℝ, ∀ p, |c p| ≤ M) ∧
      (∃ l : ℝ, 0 < l ∧ ∀ p, l ≤ |c p|) ∧
      TendstoUniformlyInDistributionRV P Q X Xlim ∧
      TendstoUniformlyInProb P Y (fun _ p _ ↦ c p) ∧
      TendstoUniformlyInDistributionRV P Q
        (fun n p ω ↦ (X n p ω, Y n p ω)) (fun p ω' ↦ (Xlim p ω', c p)) ∧
      TendstoUniformlyInDistributionRV P Q
        (fun n p ω ↦ X n p ω + Y n p ω) (fun p ω' ↦ Xlim p ω' + c p) ∧
      TendstoUniformlyInDistributionRV P Q
        (fun n p ω ↦ X n p ω * Y n p ω) (fun p ω' ↦ c p * Xlim p ω') ∧
      TendstoUniformlyInDistributionRV P Q
        (fun n p ω ↦ X n p ω / Y n p ω) (fun p ω' ↦ Xlim p ω' / c p) := by
  let ρ : Measure ℝ := gaussianReal 0 1
  let P : ℕ → ℕ → Measure ℝ := fun _ _ ↦ ρ
  let Q : ℕ → Measure ℝ := fun _ ↦ ρ
  let X₀ : ℕ → ℕ → ℝ → ℝ := fun _ _ ω ↦ ω
  let X : ℕ → ℕ → ℝ → ℝ := fun n _ ω ↦ ω + 1 / ((n + 1 : ℕ) : ℝ)
  let Xlim : ℕ → ℝ → ℝ := fun _ ω' ↦ ω'
  let c : ℕ → ℝ := fun p ↦ 1 + 1 / ((p + 1 : ℕ) : ℝ)
  let Y : ℕ → ℕ → ℝ → ℝ := fun n p _ ↦ c p + 1 / ((n + 1 : ℕ) : ℝ)
  have hX₀_meas : ∀ n p, AEMeasurable (X₀ n p) (P n p) := fun _ _ ↦ aemeasurable_id
  have hX_meas : ∀ n p, AEMeasurable (X n p) (P n p) :=
    fun _ _ ↦ aemeasurable_id.add aemeasurable_const
  have hY_meas : ∀ n p, AEMeasurable (Y n p) (P n p) :=
    fun _ _ ↦ aemeasurable_const
  have hXlim_meas : ∀ p, AEMeasurable (Xlim p) (Q p) := fun _ ↦ aemeasurable_id
  have htv : IsTVRelativelyCompact (fun p : ℕ ↦ (Q p).map (Xlim p)) := by
    simpa [Q, Xlim] using isTVRelativelyCompact_const (ι := ℕ) ρ
  have htight : IsTightFamilyMeasures (fun p : ℕ ↦ (Q p).map (Xlim p)) :=
    htv.isTightFamilyMeasures
  have hc_bdd : ∃ M : ℝ, ∀ p : ℕ, |c p| ≤ M := ⟨2, fun p ↦ by
    have hp : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
    have hinv : 1 / ((p + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hp (by positivity)
    have hpos : 0 ≤ c p := by dsimp [c]; positivity
    rw [abs_of_nonneg hpos]; dsimp [c]; linarith⟩
  have hc_away : ∃ l : ℝ, 0 < l ∧ ∀ p : ℕ, l ≤ |c p| := ⟨1, zero_lt_one, fun p ↦ by
    have hinv : (0 : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) := by positivity
    have hpos : 0 ≤ c p := by dsimp [c]; positivity
    rw [abs_of_nonneg hpos]; dsimp [c]; linarith⟩
  have hX₀_dist : TendstoUniformlyInDistributionRV P Q X₀ Xlim := by
    rw [tendstoUniformlyInDistributionRV_def, tendstoUniformlyInDistribution_def]
    intro f; simp [P, Q, X₀, Xlim]
  have hXX₀_prob : TendstoUniformlyInProb P X X₀ := tendstoUniformlyInProb_add_inv_nat P X₀
  have hX_dist : TendstoUniformlyInDistributionRV P Q X Xlim :=
    tendstoUniformlyInDistributionRV_of_tendstoUniformlyInProb_of_isTight
      hX_meas hX₀_meas hXlim_meas htight hX₀_dist hXX₀_prob
  have hY_prob : TendstoUniformlyInProb P Y (fun _ p _ ↦ c p) :=
    tendstoUniformlyInProb_add_inv_nat P (fun _ p _ ↦ c p)
  exact ⟨P, Q, X, Y, Xlim, c, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance,
    htv, htight, hc_bdd, hc_away, hX_dist, hY_prob,
    tendstoUniformlyInDistributionRV_prodMk hX_meas hY_meas hXlim_meas htv hX_dist hY_prob hc_bdd,
    tendstoUniformlyInDistributionRV_add_of_isTight hX_meas hY_meas hXlim_meas htight hX_dist
      hY_prob hc_bdd,
    tendstoUniformlyInDistributionRV_mul_of_isTight hX_meas hY_meas hXlim_meas htight hX_dist
      hY_prob hc_bdd,
    tendstoUniformlyInDistributionRV_div_of_isTight hX_meas hY_meas hXlim_meas htight hX_dist
      hY_prob hc_bdd hc_away⟩

end NonVacuity

end Papers.arxiv_2403_16328
