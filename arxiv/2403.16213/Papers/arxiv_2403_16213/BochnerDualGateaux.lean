module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Daher, "Caracterisation of Frechet
   differentiability norm for dual complex Banach spaces", arXiv:2403.16213,
   https://arxiv.org/abs/2403.16213v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16213.Defs
public import PaperLib.MeasureTheory.Function.Lp.WeakStarBochner

import PaperLib.Analysis.NormedSpace.SeparableSmoothDual
import PaperLib.MeasureTheory.Function.Lp.WeakStarDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gâteaux Differentiability of Dual Bochner $L^p$ Spaces (`arXiv:2403.16213v1`)

Formalizes the weak-$*$ Bochner space $VB^p(\Omega, X^*)$, the power-norm Gâteaux smoothness
characterizations, the uniform symmetric difference-quotient bound,
and the main dual Bochner $L^p$ Gâteaux differentiability theorem from Section 1
(lines 343–453) of Mohammad Daher, *"Caracterisation of Fréchet differentiability norm for dual
complex Banach spaces"*, `arXiv:2403.16213v1` (`arXiv:2403.16213`), verified under standard Lean
axioms.

The proof of Theorem `\label{ts}` follows all steps of the source argument:
1. Reduction from arbitrary normed/Banach spaces `X` to separable subspaces via separable
   submodules `Y ≤ Lp X p μ`, separable closed codomain submodules `X₁ ≤ X`, hereditary dual
   Gâteaux smoothness along linear isometries, and separable-subspace dual characterization.
2. Identification of `StrongDual 𝕜 (Lp X p μ)` for separable `X` and `1 < p < ∞` with the
   weak-$*$ Bochner space `VBp Ω 𝕜 X q μ` (`q` Hölder conjugate to `p`) via isometric duality.
3. Integral representation of the symmetric `q`-th power norm difference quotient on
   `VBp Ω 𝕜 X q μ`, decomposition into `{ω | f ω = 0}` and `{ω | f ω ≠ 0}`, explicit asymptotic
   vanishing on `{ω | f ω = 0}` using `1 < q`, and dominated convergence on `{ω | f ω ≠ 0}` via
   Lemma `\label{vvv}` and Lemma `\label{UN}`.

## Main declarations

* `Papers.arxiv_2403_16213.VBp`: the weak-$*$ Bochner space $VB^p(\Omega, X^*)$, abbreviating
  `MeasureTheory.WeakStarBochnerLp`.
* `Papers.arxiv_2403_16213.lemma_vvv`, `Papers.arxiv_2403_16213.lemma_vvv_exists`,
  `Papers.arxiv_2403_16213.lemma_vvv_forall`, `Papers.arxiv_2403_16213.lemma_vvv_of_ne_zero`,
  `Papers.arxiv_2403_16213.lemma_vvv_iff_forall_ne_zero`: symmetric `p`-th power norm
  difference-quotient characterizations of Gâteaux differentiability.
* `Papers.arxiv_2403_16213.lemma_UN`, `Papers.arxiv_2403_16213.lemma_UN_isGreatest`:
  uniform upper bound and attained maximum on `(0, 1]` for symmetric `p`-th power norm difference
  quotients.
* `Papers.arxiv_2403_16213.theorem_ts_separable`,
  `Papers.arxiv_2403_16213.theorem_ts_rclike_sigmaFinite`,
  `Papers.arxiv_2403_16213.theorem_ts`,
  `Papers.arxiv_2403_16213.theorem_ts_real`: Gâteaux differentiability of
  `StrongDual 𝕜 (MeasureTheory.Lp X p μ)` for `1 < p < ∞`.
* `Papers.arxiv_2403_16213.theorem_ts_witness`: concrete probability-space Hilbert witness on
  `(ℝ, volume.restrict (Set.Icc 0 1))` with `X = lp (fun _ : ℕ ↦ ℂ) 2` and `p = 2`.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2403.16213v1`, submitted
  2024-03-24).
- Weak-$*$ Bochner space $VB^p(\Omega, X^*)$ (`main.tex` lines 343–351): `VBp`.
- `\label{vvv}` (`main.tex` lines 362–373): `lemma_vvv`, `lemma_vvv_exists`, `lemma_vvv_forall`,
  `lemma_vvv_of_ne_zero`, `lemma_vvv_iff_forall_ne_zero`.
- `\label{UN}` (`main.tex` lines 375–382): `lemma_UN`, `lemma_UN_isGreatest`.
- `\label{ts}` (`main.tex` lines 353–358, proof in lines 386–453): `theorem_ts`,
  `theorem_ts_rclike_sigmaFinite`, `theorem_ts_separable`, `theorem_ts_real`,
  `theorem_ts_witness`.

## Formalization Notes

None (Lemma `\label{vvv}` is phrased with *"if"* in lines 364–365 while line 436 of the proof of
Theorem `\label{ts}` also uses the converse direction on $X^*$; both implications hold and are
proved as an `↔` equivalence in `lemma_vvv`).
-/

public noncomputable section

open Filter MeasureTheory NormedSpace Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_16213

/-! ### Weak-$*$ Bochner Space $VB^p(\Omega, X^*)$ and Power-Norm Lemmas -/

/-- The weak-$*$ Bochner $L^p$ space of `StrongDual 𝕜 X`-valued `μ`-almost-everywhere equivalence
classes whose pointwise operator norm belongs to $L^p(\mu)$. -/
abbrev VBp (Ω : Type*) [MeasurableSpace Ω] (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ≥0∞) (μ : Measure Ω) : Type _ :=
  MeasureTheory.WeakStarBochnerLp 𝕜 X p μ

/-- For any fixed `p ≥ 1`, a real normed space (in particular any Banach space) has a Gâteaux
differentiable norm away from `0` if and only if for every unit vector `‖x‖ = 1` and direction
`h`, `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t → 0` as `t → 0` (`t ≠ 0`). -/
theorem lemma_vvv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℝ} (hp : 1 ≤ p) :
    IsGateauxDiffBanach X ↔
      ∀ x : X, ‖x‖ = 1 → ∀ h : X,
        Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
          (𝓝[≠] 0) (𝓝 0) := by
  rw [isGateauxDiffBanach_iff_isSmoothNorm,
    NormedSpace.isSmoothNorm_iff_forall_sphere_tendsto_norm_rpow_symmDiff hp]

/-- Existential-exponent form of the symmetric power-norm criterion: `X` has a Gâteaux
differentiable norm if and only if the unit-sphere symmetric `p`-th power difference quotient
vanishes as `t → 0` for some `p ≥ 1`. -/
theorem lemma_vvv_exists (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsGateauxDiffBanach X ↔
      ∃ p : ℝ, 1 ≤ p ∧ ∀ x : X, ‖x‖ = 1 → ∀ h : X,
        Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
          (𝓝[≠] 0) (𝓝 0) :=
  ⟨fun hX ↦ ⟨1, le_rfl, (lemma_vvv X le_rfl).mp hX⟩,
    fun ⟨_, hp, h⟩ ↦ (lemma_vvv X hp).mpr h⟩

/-- Universal-exponent form of the symmetric power-norm criterion: `X` has a Gâteaux
differentiable norm if and only if the unit-sphere symmetric `p`-th power difference quotient
vanishes as `t → 0` for every `p ≥ 1`. -/
theorem lemma_vvv_forall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsGateauxDiffBanach X ↔
      ∀ p : ℝ, 1 ≤ p → ∀ x : X, ‖x‖ = 1 → ∀ h : X,
        Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
          (𝓝[≠] 0) (𝓝 0) :=
  ⟨fun hX _ hp ↦ (lemma_vvv X hp).mp hX, fun h ↦ (lemma_vvv X le_rfl).mpr (h 1 le_rfl)⟩

/-- On a Gâteaux smooth normed space `X`, for every `p ≥ 1`, nonzero `x : X`, and direction
`h : X`, `(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t → 0` as `t → 0` (`t ≠ 0`). -/
theorem lemma_vvv_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsGateauxDiffBanach X) {p : ℝ} (hp : 1 ≤ p) {x : X} (hx : x ≠ 0) (h : X) :
    Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
      (𝓝[≠] 0) (𝓝 0) := by
  have : IsSmoothNorm X := (isGateauxDiffBanach_iff_isSmoothNorm X).mp hX
  exact IsSmoothNorm.tendsto_norm_rpow_symmDiff hp hx h

/-- Nonzero-vector characterization of Gâteaux differentiability for fixed `p ≥ 1`: `X` has a
Gâteaux differentiable norm if and only if for every nonzero `x : X` and direction `h : X`,
`(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t → 0` as `t → 0` (`t ≠ 0`). -/
theorem lemma_vvv_iff_forall_ne_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 ≤ p) :
    IsGateauxDiffBanach X ↔
      ∀ x : X, x ≠ 0 → ∀ h : X,
        Tendsto (fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t)
          (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun hX x hx h ↦ lemma_vvv_of_ne_zero hX hp hx h, fun h ↦ (lemma_vvv X hp).mpr ?_⟩
  intro x hx dir
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  exact h x hx0 dir

/-- Uniform upper bound on `(0, 1]` for the symmetric `p`-th power norm difference quotient:
for `1 ≤ p`, `x, h : X`, and `t ∈ Set.Ioc 0 1`,
`(‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t ≤ 2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p)`. -/
theorem lemma_UN {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 ≤ p) (x h : X) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t ≤
      2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p) :=
  NormedSpace.norm_add_smul_rpow_sub_div_le hp x h ht.1 ht.2

/-- Attained-maximum formulation of the symmetric `p`-th power difference-quotient bound on
`(0, 1]`: for `1 ≤ p` and `x, h : X`, the quotient attains its greatest value on `Set.Ioc 0 1`
at `t = 1`, and that maximum is bounded above by `2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p)`. -/
theorem lemma_UN_isGreatest {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 ≤ p) (x h : X) :
    IsGreatest
      ((fun t : ℝ ↦ (‖x + t • h‖ ^ p + ‖x - t • h‖ ^ p - 2 * ‖x‖ ^ p) / t) '' Set.Ioc 0 1)
      (‖x + h‖ ^ p + ‖x - h‖ ^ p - 2 * ‖x‖ ^ p) ∧
    ‖x + h‖ ^ p + ‖x - h‖ ^ p - 2 * ‖x‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖h‖ ^ p) :=
  ⟨NormedSpace.isGreatest_norm_add_smul_rpow_sub_div_Ioc hp x h,
    by simpa using lemma_UN hp x h ⟨zero_lt_one, le_rfl⟩⟩

/-! ### Private Helpers for the Dual Bochner $L^p$ Proof -/

private def symmDiffQuot {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (x y : E) (t : ℝ) : ℝ :=
  (‖x + t • y‖ ^ q + ‖x - t • y‖ ^ q - 2 * ‖x‖ ^ q) / t

private lemma symmDiffQuot_neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (x y : E) (t : ℝ) :
    symmDiffQuot q x y (-t) = -symmDiffQuot q x y t := by
  dsimp [symmDiffQuot]
  have h1 : x + (-t) • y = x - t • y := by rw [neg_smul, sub_eq_add_neg]
  have h2 : x - (-t) • y = x + t • y := by rw [neg_smul, sub_neg_eq_add]
  rw [h1, h2, div_neg, add_comm (‖x - t • y‖ ^ q)]

private lemma norm_symmDiffQuot_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 ≤ q) (x y : E) {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    ‖symmDiffQuot q x y t‖ ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    have hle1 : -t ≤ 1 := by rwa [abs_of_neg hneg] at ht1
    have hnn : 0 ≤ symmDiffQuot q x y (-t) :=
      NormedSpace.norm_add_smul_rpow_sub_div_nonneg hq x y hpos'
    have hub : symmDiffQuot q x y (-t) ≤ 2 ^ q * (‖x‖ ^ q + ‖y‖ ^ q) :=
      lemma_UN hq x y ⟨hpos', hle1⟩
    have heq : symmDiffQuot q x y t = -symmDiffQuot q x y (-t) := by
      rw [symmDiffQuot_neg, neg_neg]
    rw [heq, norm_neg, Real.norm_of_nonneg hnn]
    exact hub
  · have hle1 : t ≤ 1 := by rwa [abs_of_pos hpos] at ht1
    have hnn : 0 ≤ symmDiffQuot q x y t :=
      NormedSpace.norm_add_smul_rpow_sub_div_nonneg hq x y hpos
    rw [Real.norm_of_nonneg hnn]
    exact lemma_UN hq x y ⟨hpos, hle1⟩

private lemma symmDiffQuot_zero_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 ≤ q) (y : E) (t : ℝ) :
    symmDiffQuot q (0 : E) y t = (2 * |t| ^ q / t) * ‖y‖ ^ q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  dsimp [symmDiffQuot]
  rw [zero_add, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, norm_zero,
    Real.zero_rpow hq0, mul_zero, sub_zero, Real.mul_rpow (abs_nonneg t) (norm_nonneg y)]
  ring

private lemma tendsto_two_mul_abs_rpow_div {q : ℝ} (hq : 1 < q) :
    Tendsto (fun t : ℝ ↦ 2 * |t| ^ q / t) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hcont : Continuous (fun t : ℝ ↦ 2 * |t| ^ (q - 1)) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le)
  have hlim : Tendsto (fun t : ℝ ↦ 2 * |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hq1.ne'] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hpos : 0 < |t| := abs_pos.mpr ht
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q), mul_div_assoc]
  congr 1
  rw [Real.rpow_sub hpos, Real.rpow_one]

private lemma integrable_pointwise_symmDiffQuot
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X]
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ∞)
    (f h : VBp Ω 𝕜 X q μ) (t : ℝ) :
    Integrable (fun ω ↦ symmDiffQuot q.toReal (f ω) (h ω) t) μ ∧
      (‖f + t • h‖ ^ q.toReal + ‖f - t • h‖ ^ q.toReal - 2 * ‖f‖ ^ q.toReal) / t =
        ∫ ω, symmDiffQuot q.toReal (f ω) (h ω) t ∂μ := by
  set q' : ℝ := q.toReal
  have hae_add : (fun ω ↦ ‖(f + t • h) ω‖ ^ q') =ᵐ[μ] fun ω ↦ ‖f ω + t • h ω‖ ^ q' := by
    filter_upwards [WeakStarBochnerLp.coeFn_add f (t • h),
      WeakStarBochnerLp.coeFn_smul t h] with ω h1 h2
    simp [h1, h2]
  have hae_sub : (fun ω ↦ ‖(f - t • h) ω‖ ^ q') =ᵐ[μ] fun ω ↦ ‖f ω - t • h ω‖ ^ q' := by
    filter_upwards [WeakStarBochnerLp.coeFn_sub f (t • h),
      WeakStarBochnerLp.coeFn_smul t h] with ω h1 h2
    simp [h1, h2]
  have hint_add : Integrable (fun ω ↦ ‖f ω + t • h ω‖ ^ q') μ :=
    (WeakStarBochnerLp.integrable_norm_rpow hq0 hq_top (f + t • h)).congr hae_add
  have hint_sub : Integrable (fun ω ↦ ‖f ω - t • h ω‖ ^ q') μ :=
    (WeakStarBochnerLp.integrable_norm_rpow hq0 hq_top (f - t • h)).congr hae_sub
  have hint_sum : Integrable (fun ω ↦ ‖f ω + t • h ω‖ ^ q' + ‖f ω - t • h ω‖ ^ q') μ :=
    hint_add.add hint_sub
  have hint_f2 : Integrable (fun ω ↦ 2 * ‖f ω‖ ^ q') μ :=
    (WeakStarBochnerLp.integrable_norm_rpow hq0 hq_top f).const_mul 2
  have hint_num : Integrable
      (fun ω ↦ ‖f ω + t • h ω‖ ^ q' + ‖f ω - t • h ω‖ ^ q' - 2 * ‖f ω‖ ^ q') μ :=
    hint_sum.sub hint_f2
  have hint_quot : Integrable (fun ω ↦ symmDiffQuot q' (f ω) (h ω) t) μ :=
    hint_num.div_const t
  refine ⟨hint_quot, ?_⟩
  dsimp only [symmDiffQuot]
  rw [integral_div t, integral_sub hint_sum hint_f2, integral_add hint_add hint_sub,
    integral_const_mul 2 (fun ω ↦ ‖f ω‖ ^ q'),
    ← integral_congr_ae hae_add, ← integral_congr_ae hae_sub,
    ← WeakStarBochnerLp.norm_rpow_eq_integral_norm_rpow hq0 hq_top (f + t • h),
    ← WeakStarBochnerLp.norm_rpow_eq_integral_norm_rpow hq0 hq_top (f - t • h),
    ← WeakStarBochnerLp.norm_rpow_eq_integral_norm_rpow hq0 hq_top f]

/-! ### Main Dual Bochner $L^p$ Gâteaux Differentiability Theorems -/

/-- Separable-codomain case: for any `σ`-finite measure space `(Ω, μ)`, scalar field `𝕜` with
`[RCLike 𝕜]`, separable normed `𝕜`-space `X` whose dual `StrongDual 𝕜 X` has a Gâteaux
differentiable norm, and `1 < p < ∞`, the dual Bochner space `StrongDual 𝕜 (Lp X p μ)` has a
Gâteaux differentiable norm. -/
theorem theorem_ts_separable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    {𝕜 : Type*} [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeparableSpace X] (hX : IsGateauxDiffBanach (StrongDual 𝕜 X))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    IsGateauxDiffBanach (StrongDual 𝕜 (MeasureTheory.Lp X p μ)) := by
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1.le
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  let q' : ℝ := q.toReal
  have hq'1 : 1 < q' := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq1
  have hq'_ge : 1 ≤ q' := hq'1.le
  let e : VBp Ω 𝕜 X q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (MeasureTheory.Lp X p μ) :=
    WeakStarBochnerLp.dualEquiv 𝕜 X μ q p hp_top
  rw [isGateauxDiffBanach_iff_isGateauxSmoothNorm, ← e.isGateauxSmoothNorm_iff_of_rclike,
    ← isGateauxDiffBanach_iff_isGateauxSmoothNorm]
  refine (lemma_vvv (VBp Ω 𝕜 X q μ) hq'_ge).mpr fun f _ h ↦ ?_
  let S₀ : Set Ω := {ω : Ω | f ω = 0}
  have hS₀_eq : S₀ = (fun ω : Ω ↦ ‖f ω‖) ⁻¹' {(0 : ℝ)} := by
    ext ω
    simp [S₀]
  have hs₀ : NullMeasurableSet S₀ μ := by
    rw [hS₀_eq]
    exact f.aestronglyMeasurable_norm.aemeasurable.nullMeasurable
      (measurableSet_singleton (0 : ℝ))
  have h_int_eq : ∀ t : ℝ,
      (‖f + t • h‖ ^ q' + ‖f - t • h‖ ^ q' - 2 * ‖f‖ ^ q') / t =
        (∫ ω in S₀, symmDiffQuot q' (f ω) (h ω) t ∂μ) +
          ∫ ω in S₀ᶜ, symmDiffQuot q' (f ω) (h ω) t ∂μ := fun t ↦ by
    obtain ⟨hint, heq⟩ := integrable_pointwise_symmDiffQuot hq0 hq_top f h t
    rw [heq, ← integral_add_compl₀ hs₀ hint]
  have hint_h : Integrable (fun ω ↦ ‖h ω‖ ^ q') μ :=
    WeakStarBochnerLp.integrable_norm_rpow hq0 hq_top h
  have hint_f : Integrable (fun ω ↦ ‖f ω‖ ^ q') μ :=
    WeakStarBochnerLp.integrable_norm_rpow hq0 hq_top f
  have hlim_zero : Tendsto
      (fun t : ℝ ↦ ∫ ω in S₀, symmDiffQuot q' (f ω) (h ω) t ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    have hcongr : ∀ t : ℝ,
        ∫ ω in S₀, symmDiffQuot q' (f ω) (h ω) t ∂μ =
          (2 * |t| ^ q' / t) * ∫ ω in S₀, ‖h ω‖ ^ q' ∂μ := fun t ↦ by
      have hae : (fun ω ↦ symmDiffQuot q' (f ω) (h ω) t) =ᵐ[μ.restrict S₀]
          fun ω ↦ (2 * |t| ^ q' / t) * ‖h ω‖ ^ q' := by
        filter_upwards [ae_restrict_mem₀ hs₀] with ω (hω : f ω = 0)
        rw [hω, symmDiffQuot_zero_left hq'_ge]
      rw [integral_congr_ae hae, integral_const_mul]
    simp_rw [hcongr]
    simpa using (tendsto_two_mul_abs_rpow_div hq'1).mul_const (∫ ω in S₀, ‖h ω‖ ^ q' ∂μ)
  have hlim_ne : Tendsto
      (fun t : ℝ ↦ ∫ ω in S₀ᶜ, symmDiffQuot q' (f ω) (h ω) t ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    let bound : Ω → ℝ := fun ω ↦ 2 ^ q' * (‖f ω‖ ^ q' + ‖h ω‖ ^ q')
    have h_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        AEStronglyMeasurable (fun ω ↦ symmDiffQuot q' (f ω) (h ω) t) (μ.restrict S₀ᶜ) :=
      Filter.Eventually.of_forall fun t ↦
        (integrable_pointwise_symmDiffQuot hq0 hq_top f h t).1.aestronglyMeasurable.restrict
    have h_bound_int : Integrable bound (μ.restrict S₀ᶜ) :=
      ((hint_f.add hint_h).const_mul (2 ^ q')).restrict
    have h_dom : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ ω ∂(μ.restrict S₀ᶜ),
        ‖symmDiffQuot q' (f ω) (h ω) t‖ ≤ bound ω := by
      have hball : Metric.closedBall (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hball] with t (ht0 : t ≠ 0) ht_ball
      have ht1 : |t| ≤ 1 := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht_ball
      exact Filter.Eventually.of_forall fun ω ↦ norm_symmDiffQuot_le hq'_ge (f ω) (h ω) ht0 ht1
    have h_ptwise : ∀ᵐ ω ∂(μ.restrict S₀ᶜ),
        Tendsto (fun t : ℝ ↦ symmDiffQuot q' (f ω) (h ω) t) (𝓝[≠] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem₀ hs₀.compl] with ω (hω : f ω ≠ 0)
      exact lemma_vvv_of_ne_zero hX hq'_ge hω (h ω)
    simpa using tendsto_integral_filter_of_dominated_convergence bound h_meas h_dom h_bound_int
      h_ptwise
  simpa [h_int_eq] using hlim_zero.add hlim_ne

/-- General `σ`-finite and `RCLike` dual Bochner $L^p$ smoothness theorem: for any `σ`-finite
measure space `(Ω, μ)`, scalar field `𝕜` (`ℝ` or `ℂ`), normed `𝕜`-space `X` whose dual
`StrongDual 𝕜 X` has a Gâteaux differentiable norm, and `1 < p < ∞`, the dual Bochner space
`StrongDual 𝕜 (Lp X p μ)` has a Gâteaux differentiable norm. -/
theorem theorem_ts_rclike_sigmaFinite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {𝕜 : Type*} [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : IsGateauxDiffBanach (StrongDual 𝕜 X)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    IsGateauxDiffBanach (StrongDual 𝕜 (MeasureTheory.Lp X p μ)) := by
  have : IsGateauxSmoothNorm (StrongDual 𝕜 X) :=
    (isGateauxDiffBanach_iff_isGateauxSmoothNorm _).mp hX
  rw [isGateauxDiffBanach_iff_isGateauxSmoothNorm]
  refine NormedSpace.isGateauxSmoothNorm_strongDual_of_separable fun Y _ hY_sep ↦ ?_
  obtain ⟨X₁, _, hX₁_sep, hYX₁⟩ := MeasureTheory.Lp.exists_separable_closed_submodule_mem Y
  have : SeparableSpace X₁ := hX₁_sep
  have : IsGateauxSmoothNorm (StrongDual 𝕜 X₁) := Submodule.isGateauxSmoothNorm_strongDual X₁
  have hX₁_diff : IsGateauxDiffBanach (StrongDual 𝕜 X₁) :=
    (isGateauxDiffBanach_iff_isGateauxSmoothNorm _).mpr ‹_›
  have hLpX₁ : IsGateauxSmoothNorm (StrongDual 𝕜 (MeasureTheory.Lp X₁ p μ)) :=
    (isGateauxDiffBanach_iff_isGateauxSmoothNorm _).mp
      (theorem_ts_separable μ X₁ hX₁_diff hp1 hp_top)
  let T : MeasureTheory.Lp X₁ p μ →L[𝕜] MeasureTheory.Lp X p μ := X₁.subtypeL.compLpL p μ
  have hT_inj : Function.Injective T := (MeasureTheory.Lp.isometry_subtypeL_compLpL X₁).injective
  classical
  let toLpSub : Y → MeasureTheory.Lp X₁ p μ := fun y ↦ Classical.choose (hYX₁ y.1 y.2)
  have hT_apply : ∀ y : Y, T (toLpSub y) = y.1 :=
    fun y ↦ Classical.choose_spec (hYX₁ y.1 y.2)
  let j : Y →ₗᵢ[𝕜] MeasureTheory.Lp X₁ p μ :=
    { toFun := toLpSub
      map_add' := fun y₁ y₂ ↦ hT_inj <| by
        rw [hT_apply, map_add, hT_apply, hT_apply, Submodule.coe_add]
      map_smul' := fun c y ↦ hT_inj <| by
        rw [RingHom.id_apply, hT_apply, map_smul, hT_apply, Submodule.coe_smul]
      norm_map' := fun y ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, ← MeasureTheory.Lp.norm_subtypeL_compLpL X₁]
        change ‖T (toLpSub y)‖ = ‖y‖
        rw [hT_apply, Submodule.norm_coe] }
  exact j.isGateauxSmoothNorm_strongDual

/-- For any probability space `(Ω, μ)`, complex normed or Banach space `X` whose dual
`StrongDual ℂ X` has a Gâteaux differentiable norm, and `1 < p < ∞`, the dual Bochner space
`StrongDual ℂ (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm. -/
theorem theorem_ts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : IsGateauxDiffBanach (StrongDual ℂ X)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    IsGateauxDiffBanach (StrongDual ℂ (MeasureTheory.Lp X p μ)) :=
  theorem_ts_rclike_sigmaFinite μ X hX hp1 hp_top

/-- Real-scalar counterpart: for any probability space `(Ω, μ)`, real normed or Banach space `X`
whose dual `StrongDual ℝ X` has a Gâteaux differentiable norm, and `1 < p < ∞`, the dual Bochner
space `StrongDual ℝ (MeasureTheory.Lp X p μ)` has a Gâteaux differentiable norm. -/
theorem theorem_ts_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : IsGateauxDiffBanach (StrongDual ℝ X)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    IsGateauxDiffBanach (StrongDual ℝ (MeasureTheory.Lp X p μ)) :=
  theorem_ts_rclike_sigmaFinite μ X hX hp1 hp_top

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete intended-domain witness on the probability space `(ℝ, volume.restrict (Icc 0 1))`
and infinite-dimensional complex Hilbert space `X = lp (fun _ : ℕ ↦ ℂ) 2` at `p = 2`: all
hypotheses hold simultaneously (`IsProbabilityMeasure μ`, `CompleteSpace X`,
`IsGateauxDiffBanach (StrongDual ℂ X)`, `Nontrivial (Lp X 2 μ)`), yielding
`IsGateauxDiffBanach (StrongDual ℂ (Lp X 2 μ))`. -/
theorem theorem_ts_witness :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let X : Type := lp (fun _ : ℕ ↦ ℂ) 2
    IsProbabilityMeasure μ ∧
      CompleteSpace X ∧
      IsGateauxDiffBanach (StrongDual ℂ X) ∧
      Nontrivial (MeasureTheory.Lp X 2 μ) ∧
      IsGateauxDiffBanach (StrongDual ℂ (MeasureTheory.Lp X 2 μ)) := by
  intro μ X
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hcomp : CompleteSpace X := inferInstance
  have hX_smooth : IsGateauxSmoothNorm (StrongDual ℂ X) :=
    NormedSpace.isGateauxSmoothNorm_strongDual_lp_two ℂ ℕ
  have hX_diff : IsGateauxDiffBanach (StrongDual ℂ X) :=
    (isGateauxDiffBanach_iff_isGateauxSmoothNorm _).mpr hX_smooth
  have hnontriv : Nontrivial (MeasureTheory.Lp X 2 μ) := by
    let e₀ : X := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
    let c₀ : MeasureTheory.Lp X 2 μ :=
      MeasureTheory.indicatorConstLp 2 MeasurableSet.univ (by simp [μ]) e₀
    have he₀ : ‖e₀‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have hc₀ : ‖c₀‖ = 1 := by
      rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp [he₀]
    exact ⟨⟨c₀, 0, fun h ↦ by simp [h] at hc₀⟩⟩
  exact ⟨hprob, hcomp, hX_diff, hnontriv,
    theorem_ts μ X hX_diff (p := 2) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2403_16213

end
