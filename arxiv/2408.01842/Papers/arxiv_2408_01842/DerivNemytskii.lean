module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasmi Ayoub, Azroul El Houssine, Shimi
   Mohammed, "On a novel fractional Caputo-derivative Orlicz space", arXiv:2408.01842v1,
   https://arxiv.org/abs/2408.01842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01842.CaputoOrliczSpace
public import Papers.arxiv_2408_01842.Embeddings
public import PaperLib.MeasureTheory.Function.OrliczWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nemytskii Derivative Operator in Orlicz Spaces

This module establishes integrability, continuity, and monotonicity estimates for the Nemytskii
operator $w \mapsto g \circ w = \text{oddNFunctionDeriv } \phi \circ w : L^G(0, T) \to
L^{\overline{G}}(0, T)$ used in Section 4 (`sec4`) of Kasmi, Azroul, and Shimi
(`arXiv:2408.01842v1`).

## Main declarations
- `Papers.«arxiv-2408.01842».memOrlicz_iff_integrable_nFunction` and
  `Papers.«arxiv-2408.01842».integrable_nFunction_of_orlicz`: characterization of `MemOrlicz` as
  $L^1$ integrability of $\Phi \circ \Vert \cdot \Vert$ under global $\Delta_2$.
- `Papers.«arxiv-2408.01842».derivNemytskiiOrlicz` and
  `Papers.«arxiv-2408.01842».continuous_derivNemytskiiOrlicz`: continuity of the Nemytskii operator
  $w \mapsto g(w)$ from $L^G(0, T)$ into $L^{\overline{G}}(0, T)$ (used in Lemma 4.1).
- `Papers.«arxiv-2408.01842».nFunction_sub_sub_deriv_abs_le`: first-order Taylor remainder bound
  for $G(a + b) - G(a) - g(a) b$ (used in Lemma 4.1).
- `Papers.«arxiv-2408.01842».integrable_deriv_mul_caputoDeriv`: $L^1$ integrability of
  $g(w(t)) z(t)$ for $w, z \in L^G(0, T)$.

## Source correspondence
- `main.tex` (`sec4`, lines 546–596 and 663–681): Nemytskii
  continuity and duality pairing estimates for Lemma 4.1 and Lemma 4.4.

## Formalization notes
- `main.tex` lines 100–107 assume only an increasing right-continuous density $g$, whereas
  `continuous_derivNemytskiiOrlicz` requires $g$ to be continuous (`IsNFunctionDensity ϕ` enforces
  `ContinuousOn ϕ (Ioi 0)`, giving `continuous_oddNFunctionDeriv`). See `ModularNormAndErrata.lean`
  and `README.md#formalization-notes` for a jump-discontinuous counterexample
  (`not_continuous_jump_nemytskii`) and
  `MountainPassExistence.lean` for line 679.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01842

section IntegrabilityAndNemytskii

/-- Under global $\Delta_2$, `MemOrlicz (toYoungFunction Φ) f μ` is equivalent to Bochner
integrability of `x ↦ Φ ‖f x‖` when `f` is `μ`-a.e. strongly measurable. -/
theorem memOrlicz_iff_integrable_nFunction {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    MemOrlicz (toYoungFunction Φ) f μ ↔ Integrable (fun x ↦ Φ ‖f x‖) μ := by
  rw [memOrlicz_iff_orliczModular_lt_top hΦ.isYoungFunction hΔ2, orliczModular_def,
    and_iff_right hf]
  have hcongr : (fun x ↦ toYoungFunction Φ ‖f x‖₊) = fun x ↦ ENNReal.ofReal (Φ ‖f x‖) := by
    ext x
    rw [toYoungFunction_apply, coe_nnNorm]
  rw [hcongr, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (hΦ.continuous.comp_aestronglyMeasurable hf.norm)
    (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]

/-- Every element `w : OrliczSpace E Φ μ` with global $\Delta_2$ has Bochner integrable modular
density `x ↦ Φ ‖w x‖`. -/
theorem integrable_nFunction_of_orlicz {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {μ : Measure α} (w : OrliczSpace E Φ μ) :
    Integrable (fun x ↦ Φ ‖(w : α → E) x‖) μ :=
  (memOrlicz_iff_integrable_nFunction hΦ.out hΔ2 (OrliczSpace.aestronglyMeasurable w)).1
    (OrliczSpace.memOrlicz w)

/-- Scaling bounds for a density-generated $N$-function from `HasSimonenkoBounds`. -/
theorem hasScalingBounds_nFunction {ϕ G : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax)
    (hgMin0 : 0 < gMin) (hgMinMax : gMin ≤ gMax) :
    HasScalingBounds G gMin gMax := by
  subst hG_eq
  exact hϕ.hasScalingBounds hgMin0 hgMinMax hsim

/-- Global $\Delta_2$-condition for the conjugate $N$-function `nComplement G` under
Simonenko bounds `1 < gMin ≤ gMax`. -/
theorem satisfiesDelta2_nComplement {ϕ G : ℝ → ℝ} [hG : Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ) {gMin gMax : ℝ}
    (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin) (hgMinMax : gMin ≤ gMax) :
    SatisfiesDelta2 (toYoungFunction (nComplement G)) := by
  have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  have hsc_c := hsc.hasScalingBounds_nComplement hG.out hgMin1 hgMinMax
  exact hsc_c.satisfiesDelta2 hG.out.nComplement (by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith)

/-- Orlicz membership of the Nemytskii image `t ↦ oddNFunctionDeriv ϕ (w t)` in
$L^{\overline{G}}(0, T)$. -/
theorem derivNemytskiiMem {T : ℝ} {ϕ G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ)
    {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    MemOrlicz (toYoungFunction (nComplement G))
      (fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)) (intervalMeasure T) := by
  have hG : IsNFunction G := Fact.out
  have hg_meas : AEStronglyMeasurable (fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t))
      (intervalMeasure T) :=
    ((monotone_oddNFunctionDeriv hϕ).measurable.comp_aemeasurable
      (OrliczSpace.stronglyMeasurable w).measurable.aemeasurable).aestronglyMeasurable
  have hsc : HasScalingBounds G gMin gMax :=
    hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
  have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) := hsc.satisfiesDelta2 hG hgMinMax
  have hΔ2_c : SatisfiesDelta2 (toYoungFunction (nComplement G)) :=
    satisfiesDelta2_nComplement hϕ hG_eq hsim hgMin1 hgMinMax
  have hint_G : Integrable (fun t ↦ G ‖(w : ℝ → ℝ) t‖) (intervalMeasure T) :=
    integrable_nFunction_of_orlicz hΔ2_G w
  have hint_c : Integrable (fun t ↦ nComplement G ‖oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)‖)
      (intervalMeasure T) := by
    refine Integrable.mono' (hint_G.const_mul (gMax - 1))
      (hG.nComplement.continuous.comp_aestronglyMeasurable hg_meas.norm) ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG.nComplement.nonneg _)]
    have hsim' : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) gMin gMax := by
      rwa [← hG_eq]
    have h1 := nComplement_deriv_le hϕ hsim' (abs_nonneg ((w : ℝ → ℝ) t))
    rw [oddNFunctionDeriv_def, abs_abs] at h1
    have habs_eq : ‖oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t)‖ =
        |(w : ℝ → ℝ) t| * ϕ |(w : ℝ → ℝ) t| := by
      rw [Real.norm_eq_abs, oddNFunctionDeriv_def, abs_mul]
      rcases eq_or_lt_of_le (abs_nonneg ((w : ℝ → ℝ) t)) with h0 | hpos
      · simp [← h0]
      · rw [abs_of_pos ((isNFunctionDensity_iff.1 hϕ).2.1 _ hpos)]
    rw [habs_eq]
    subst hG_eq
    simpa [Real.norm_eq_abs, nFunctionOfDensity_abs] using h1
  exact (memOrlicz_iff_integrable_nFunction hG.nComplement hΔ2_c hg_meas).2 hint_c

/-- The Nemytskii operator $w \mapsto g \circ w : L^G(0, T) \to L^{\overline{G}}(0, T)$ associated
with the derivative `g = oddNFunctionDeriv ϕ` of `G = nFunctionOfDensity ϕ`. -/
noncomputable def derivNemytskiiOrlicz {T : ℝ} {ϕ G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ)
    {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    OrliczSpace ℝ (nComplement G) (intervalMeasure T) :=
  (derivNemytskiiMem hϕ hG_eq hsim hgMin1 hgMinMax w).toOrliczSpace _

/-- Pointwise a.e. representative of `derivNemytskiiOrlicz`. -/
theorem derivNemytskiiOrlicz_ae_eq {T : ℝ} {ϕ G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ)
    {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) (w : OrliczSpace ℝ G (intervalMeasure T)) :
    (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w : ℝ → ℝ) =ᵐ[intervalMeasure T]
      fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) :=
  OrliczSpace.coeFn_toOrliczSpace _

/-- Global continuity of `oddNFunctionDeriv ϕ` for every $N$-function density `ϕ`. -/
theorem continuous_oddNFunctionDeriv {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    Continuous (oddNFunctionDeriv ϕ) := by
  have hcont_pos : ContinuousOn ϕ (Ioi 0) := (isNFunctionDensity_iff.1 hϕ).1
  have hlim0 : Tendsto (fun t ↦ t * ϕ t) (𝓝[>] 0) (𝓝 0) := (isNFunctionDensity_iff.1 hϕ).2.2.2.1
  have hcont_ioi : ContinuousOn (fun t ↦ t * ϕ t) (Ioi 0) :=
    continuousOn_id.mul hcont_pos
  have hcont_ici : ContinuousOn (oddNFunctionDeriv ϕ) (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [ContinuousWithinAt, oddNFunctionDeriv_zero]
      have hloc : Tendsto (oddNFunctionDeriv ϕ) (𝓝[>] 0) (𝓝 0) := by
        refine hlim0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (oddNFunctionDeriv_of_pos ϕ ht).symm
      rw [Metric.tendsto_nhdsWithin_nhds] at hloc ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ_lim⟩ := hloc ε hε
      refine ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
      rcases eq_or_lt_of_le hy_mem with rfl | hy_pos
      · simpa [oddNFunctionDeriv_zero] using hε
      · exact hδ_lim hy_pos hy_dist
    · have hcont_at : ContinuousAt (fun t ↦ t * ϕ t) x :=
        hcont_ioi.continuousAt (Ioi_mem_nhds hx_pos)
      have heq_nhds : (fun t ↦ t * ϕ t) =ᶠ[𝓝 x] oddNFunctionDeriv ϕ := by
        filter_upwards [Ioi_mem_nhds hx_pos] with t ht
        exact (oddNFunctionDeriv_of_pos ϕ ht).symm
      exact (hcont_at.congr_of_eventuallyEq heq_nhds.symm).continuousWithinAt
  have hcont_ic : ContinuousOn (oddNFunctionDeriv ϕ) (Iic 0) := by
    have hcomp : oddNFunctionDeriv ϕ = fun t ↦ -oddNFunctionDeriv ϕ (-t) := by
      ext t; simp
    rw [hcomp]
    refine (hcont_ici.comp continuous_neg.continuousOn (fun t ht ↦ neg_nonneg.2 ht)).neg
  have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by
    ext t
    simp
  rw [← continuousOn_univ, ← hunion]
  exact hcont_ici.union_of_isClosed hcont_ic isClosed_Ici isClosed_Iic

/-- First-order Taylor remainder bound for `nFunctionOfDensity ϕ`:
`|G(a + b) - G(a) - g(a) b| ≤ |g(a + b) - g(a)| |b|`. -/
theorem nFunction_sub_sub_deriv_abs_le {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) (a b : ℝ) :
    |nFunctionOfDensity ϕ (a + b) - nFunctionOfDensity ϕ a - oddNFunctionDeriv ϕ a * b| ≤
      |oddNFunctionDeriv ϕ (a + b) - oddNFunctionDeriv ϕ a| * |b| := by
  let g := oddNFunctionDeriv ϕ
  have hmon := monotone_oddNFunctionDeriv hϕ
  have hcont_g : Continuous g := continuous_oddNFunctionDeriv hϕ
  have hftc : nFunctionOfDensity ϕ (a + b) - nFunctionOfDensity ϕ a =
      ∫ s in (0 : ℝ)..1, g (a + s * b) * b := by
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ nFunctionOfDensity ϕ (a + s * b)) (g (a + s * b) * b) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ ↦ a + s * b) b s := by
        simpa using ((hasDerivAt_id s).mul_const b).const_add a
      exact ((hϕ.hasDerivAt_all (a + s * b)).congr_deriv
        (oddNFunctionDeriv_def ϕ (a + s * b)).symm).comp s h1
    have hint : IntervalIntegrable (fun s : ℝ ↦ g (a + s * b) * b) volume 0 1 :=
      ((hcont_g.comp (continuous_const.add
        (continuous_id.mul (continuous_const : Continuous fun _ : ℝ ↦ b)))).mul
        (continuous_const : Continuous fun _ : ℝ ↦ b)).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    simpa using h.symm
  have hconst : oddNFunctionDeriv ϕ a * b = ∫ _ in (0 : ℝ)..1, g a * b := by simp [g]
  rw [hftc, hconst, ← intervalIntegral.integral_sub
    (f := fun s : ℝ ↦ g (a + s * b) * b) (g := fun _ : ℝ ↦ g a * b)
    (((hcont_g.comp (continuous_const.add
      (continuous_id.mul (continuous_const : Continuous fun _ : ℝ ↦ b)))).mul
      (continuous_const : Continuous fun _ : ℝ ↦ b)).intervalIntegrable 0 1)
    intervalIntegrable_const]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (norm_integral_le_integral_norm (fun s : ℝ ↦ g (a + s * b) * b - g a * b)).trans ?_
  have hbound : ∫ s in Ioc (0 : ℝ) 1, ‖g (a + s * b) * b - g a * b‖ ≤
      ∫ _ in Ioc (0 : ℝ) 1, |g (a + b) - g a| * |b| := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const (C := |g (a + b) - g a| * |b|) (hs := measure_Ioc_lt_top.ne)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg b)
    rcases le_total 0 b with hb0 | hb0
    · have h1 : a ≤ a + s * b := by nlinarith [hs.1]
      have h2 : a + s * b ≤ a + b := by nlinarith [hs.2]
      rw [abs_of_nonneg (sub_nonneg.2 (hmon h1)),
        abs_of_nonneg (sub_nonneg.2 (hmon (h1.trans h2)))]
      linarith [hmon h2]
    · have h1 : a + b ≤ a + s * b := by nlinarith [hs.2]
      have h2 : a + s * b ≤ a := by nlinarith [hs.1]
      rw [abs_of_nonpos (sub_nonpos.2 (hmon h2)),
        abs_of_nonpos (sub_nonpos.2 (hmon (h1.trans h2)))]
      linarith [hmon h1]
  refine hbound.trans ?_
  simp [g]

private lemma exists_subseq_norm_le_half_pow {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hu : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ n : ℕ, ‖u (τ n)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hstep : ∀ n m : ℕ, ∃ k : ℕ, m < k ∧ ‖u k‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n m
    have hε : 0 < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) (n + 1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu ((1 / 2 : ℝ) ^ (n + 1)) hε
    refine ⟨max N (m + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _), ?_⟩
    have h1 := hN (max N (m + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.le
  let τ : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun n prev ↦ Classical.choose (hstep (n + 1) prev))
  have hτ_strict : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hstep (n + 1) (τ n))).1
  have hτ_bound : ∀ n : ℕ, ‖u (τ n)‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ n => exact (Classical.choose_spec (hstep (n + 1) (τ n))).2
  exact ⟨τ, hτ_strict, hτ_bound⟩

/-- Riesz–Fischer subsequence extraction in `OrliczSpace ℝ Φ (intervalMeasure T)`: any norm-null
sequence admits a subsequence converging almost everywhere to `0` and dominated a.e. by a common
nonnegative `MemOrlicz` majorant `dom`. -/
theorem exists_subseq_ae_tendsto_and_dom_of_tendsto_orlicz {T : ℝ} {Φ : ℝ → ℝ}
    [hΦ : Fact (IsNFunction Φ)] {u : ℕ → OrliczSpace ℝ Φ (intervalMeasure T)}
    (hu : Tendsto u atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (dom : ℝ → ℝ),
      StrictMono φ ∧ AEStronglyMeasurable dom (intervalMeasure T) ∧
        MemOrlicz (toYoungFunction Φ) dom (intervalMeasure T) ∧
        (∀ x, 0 ≤ dom x) ∧
        (∀ n : ℕ, ∀ᵐ x ∂(intervalMeasure T), |(u (φ n) : ℝ → ℝ) x| ≤ dom x) ∧
        ∀ᵐ x ∂(intervalMeasure T), Tendsto (fun n ↦ (u (φ n) : ℝ → ℝ) x) atTop (𝓝 0) := by
  let μ := intervalMeasure T
  have hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 hu
  obtain ⟨φ, hφ_mono, hφ_bound⟩ := exists_subseq_norm_le_half_pow hnorm
  let r : ℕ → ℝ≥0 := fun n ↦ (1 / 2 : ℝ≥0) ^ (n + 1)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hle1 : ∀ n : ℕ, ∫⁻ x, toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n) ∂μ ≤ 1 := by
    intro n
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction
      (OrliczSpace.aestronglyMeasurable (u (φ n))) (hr_pos n)).1 ?_
    rw [← OrliczSpace.enorm_def (u (φ n)), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.1 (by simpa [r] using hφ_bound n)
  have hbound_part : ∀ N : ℕ,
      ∫⁻ x, toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) ∂μ ≤ 1 := by
    intro N
    have hsum_r : ∑ n ∈ Finset.range N, (r n : ℝ) ≤ 1 := by
      have hgeom : ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
          show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
      calc ∑ n ∈ Finset.range N, (r n : ℝ)
          = (1 / 2 : ℝ) * ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp [r]; ring
        _ ≤ (1 / 2 : ℝ) * 2 := by linarith
        _ = 1 := by norm_num
    have hpt : ∀ x : ℝ,
        toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) ≤
          ∑ n ∈ Finset.range N,
            ((r n : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n) := by
      intro x
      rw [toYoungFunction_apply, NNReal.coe_sum]
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) ↦
          (r n).coe_nonneg) with hs0 | hs_pos
      · have hN0 : N = 0 := by
          by_contra hne
          have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.2 (Nat.pos_of_ne_zero hne)
          have hle := Finset.single_le_sum (fun n _ ↦ (r n).coe_nonneg) h0_mem
          linarith [NNReal.coe_pos.2 (hr_pos 0)]
        subst hN0; simp [hΦ.out.map_zero]
      · have hconv := hΦ.out.convexOn.2
          (show (0 : ℝ) ∈ univ from mem_univ 0)
          (show (∑ n ∈ Finset.range N, (r n : ℝ) * (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) /
            (∑ n ∈ Finset.range N, (r n : ℝ)) ∈ univ from mem_univ _)
          (sub_nonneg.2 hsum_r)
          (Finset.sum_nonneg fun n _ ↦ (r n).coe_nonneg)
          (sub_add_cancel 1 (∑ n ∈ Finset.range N, (r n : ℝ)))
        simp only [smul_eq_mul, hΦ.out.map_zero, mul_zero, zero_add] at hconv
        have harg : (∑ n ∈ Finset.range N, (r n : ℝ)) *
            ((∑ n ∈ Finset.range N, (r n : ℝ) * (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) /
              ∑ n ∈ Finset.range N, (r n : ℝ)) =
            ∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖ := by
          rw [mul_div_cancel₀ _ hs_pos.ne']
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_div_cancel₀ _ (NNReal.coe_pos.2 (hr_pos n)).ne', Real.norm_eq_abs]
        rw [harg] at hconv
        let p : Fin N → ℝ := fun k ↦ (r k : ℝ) / (∑ n ∈ Finset.range N, (r n : ℝ))
        let z : Fin N → ℝ := fun k ↦ |(u (φ k) : ℝ → ℝ) x| / (r k : ℝ)
        have hp_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ p k := fun k _ ↦
          div_nonneg (r k).coe_nonneg hs_pos.le
        have hp_sum : ∑ k : Fin N, p k = 1 := by
          have hfin : ∑ k : Fin N, (r k.1 : ℝ) = ∑ n ∈ Finset.range N, (r n : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun n ↦ (r n : ℝ)) N
          rw [show (∑ k : Fin N, p k) = (∑ k : Fin N, (r k.1 : ℝ)) /
              (∑ n ∈ Finset.range N, (r n : ℝ)) by
            simp only [p, ← Finset.sum_div], hfin, div_self hs_pos.ne']
        have hjensen := hΦ.out.convexOn.map_sum_le (p := z) hp_nn hp_sum (fun _ _ ↦ mem_univ _)
        have hj_lhs : (∑ k : Fin N, p k • z k) =
            (∑ n ∈ Finset.range N, (r n : ℝ) * (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) /
              ∑ n ∈ Finset.range N, (r n : ℝ) := by
          have hfin : ∑ k : Fin N, (r k.1 : ℝ) * z k =
              ∑ n ∈ Finset.range N, (r n : ℝ) * (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ)) :=
            Fin.sum_univ_eq_sum_range (fun n ↦ (r n : ℝ) * (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) N
          rw [show (∑ k : Fin N, p k • z k) = (∑ k : Fin N, (r k.1 : ℝ) * z k) /
              ∑ n ∈ Finset.range N, (r n : ℝ) by
            simp only [smul_eq_mul, p, div_mul_eq_mul_div, ← Finset.sum_div], hfin]
        have hj_rhs : ∑ k : Fin N, p k • Φ (z k) =
            (∑ n ∈ Finset.range N, (r n : ℝ) * Φ (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) /
              ∑ n ∈ Finset.range N, (r n : ℝ) := by
          have hfin : ∑ k : Fin N, (r k.1 : ℝ) * Φ (z k) =
              ∑ n ∈ Finset.range N, (r n : ℝ) * Φ (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ)) :=
            Fin.sum_univ_eq_sum_range (fun n ↦ (r n : ℝ) * Φ (|(u (φ n) : ℝ → ℝ) x| / (r n : ℝ))) N
          rw [show (∑ k : Fin N, p k • Φ (z k)) = (∑ k : Fin N, (r k.1 : ℝ) * Φ (z k)) /
              ∑ n ∈ Finset.range N, (r n : ℝ) by
            simp only [smul_eq_mul, p, div_mul_eq_mul_div, ← Finset.sum_div], hfin]
        rw [hj_lhs, hj_rhs] at hjensen
        have hmul_j := mul_le_mul_of_nonneg_left hjensen hs_pos.le
        rw [mul_div_cancel₀ _ hs_pos.ne'] at hmul_j
        have hfin_le := hconv.trans hmul_j
        refine (ENNReal.ofReal_le_ofReal hfin_le).trans_eq ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (r n).coe_nonneg (hΦ.out.nonneg _)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [ENNReal.ofReal_mul (r n).coe_nonneg, ENNReal.ofReal_coe_nnreal, toYoungFunction_apply,
          NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]
    calc ∫⁻ x, toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) ∂μ
        ≤ ∫⁻ x, ∑ n ∈ Finset.range N,
            ((r n : ℝ≥0) : ℝ≥0∞) * toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n) ∂μ :=
          lintegral_mono hpt
      _ = ∑ n ∈ Finset.range N, ((r n : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ x, toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n) ∂μ := by
          have hsum := lintegral_finsetSum' (μ := μ) (Finset.range N)
            (f := fun n x ↦ ((r n : ℝ≥0) : ℝ≥0∞) *
              toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n))
            fun n _ ↦ ((hΦ.out.isYoungFunction.measurable.comp
              (((OrliczSpace.stronglyMeasurable (u (φ n))).nnNorm).measurable.div_const
                (r n))).const_mul _).aemeasurable
          rw [hsum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          exact lintegral_const_mul' ((r n : ℝ≥0) : ℝ≥0∞)
            (fun x ↦ toYoungFunction Φ (‖(u (φ n) : ℝ → ℝ) x‖₊ / r n)) ENNReal.coe_ne_top
      _ ≤ ∑ n ∈ Finset.range N, ((r n : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with n _; exact hle1 n
      _ ≤ 1 := by
          simp only [mul_one, show ∑ n ∈ Finset.range N, ((r n : ℝ≥0) : ℝ≥0∞) =
            ((∑ n ∈ Finset.range N, r n : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
          exact hsum_r
  have hmeas_part : ∀ N : ℕ, Measurable fun x : ℝ ↦
      toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) := fun N ↦
    hΦ.out.isYoungFunction.measurable.comp
      (Finset.measurable_sum _ fun n _ ↦
        (OrliczSpace.stronglyMeasurable (u (φ n))).nnNorm.measurable)
  have hsup_le : ∫⁻ x, (⨆ N : ℕ, toYoungFunction Φ
      (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊)) ∂μ ≤ 1 := by
    rw [lintegral_iSup hmeas_part (fun N₁ N₂ hN x ↦ hΦ.out.isYoungFunction.monotone
      (Finset.sum_le_sum_of_subset (Finset.range_mono hN)))]
    exact iSup_le hbound_part
  have hae_summ_norm : ∀ᵐ x ∂μ, Summable (fun n : ℕ ↦ |(u (φ n) : ℝ → ℝ) x|) := by
    filter_upwards [ae_lt_top (Measurable.iSup hmeas_part) (hsup_le.trans_lt ENNReal.one_lt_top).ne]
      with x hx
    lift (⨆ N : ℕ, toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊))
      to ℝ≥0 using hx.ne with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.out.isYoungFunction.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (M : ℝ)) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have hNle : ∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊ ≤ M := by
      by_contra hgt; push Not at hgt
      have h2 : toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) ≤ (B : ℝ≥0∞) := by
        rw [hB]
        exact le_iSup (fun N ↦ toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊)) N
      exact ((hM _ hgt.le).trans_le h2).false
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.2 hNle
  let dom : ℝ → ℝ := fun x ↦ ∑' n : ℕ, |(u (φ n) : ℝ → ℝ) x|
  have hdom_meas : AEStronglyMeasurable dom μ := by
    have hpt_meas : ∀ᵐ x ∂μ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, |(u (φ n) : ℝ → ℝ) x|) atTop (𝓝 (dom x)) :=
      hae_summ_norm.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum _ fun n _ ↦
        (OrliczSpace.stronglyMeasurable (u (φ n))).norm.measurable).aestronglyMeasurable)
      (by simpa [Real.norm_eq_abs] using hpt_meas)
  have hdom_mod : orliczModular (toYoungFunction Φ) dom μ ≤ 1 := by
    rw [orliczModular_def]
    refine (lintegral_mono_ae (hae_summ_norm.mono fun x hx ↦ ?_)).trans hsup_le
    have hx_nn : 0 ≤ dom x := tsum_nonneg fun _ ↦ abs_nonneg _
    have hsum_tend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊) atTop
        (𝓝 ‖dom x‖₊) := by
      rw [← NNReal.tendsto_coe]
      simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hx_nn] using
        hx.hasSum.tendsto_sum_nat
    have hPhi_tend : Tendsto
        (fun N ↦ toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊))
        atTop (𝓝 (toYoungFunction Φ ‖dom x‖₊)) := by
      simpa [Function.comp_def, toYoungFunction_apply] using
        ((ENNReal.continuous_ofReal.comp
          (hΦ.out.continuous.comp NNReal.continuous_coe)).tendsto ‖dom x‖₊).comp hsum_tend
    exact le_of_tendsto' hPhi_tend fun N ↦ le_iSup
      (fun N ↦ toYoungFunction Φ (∑ n ∈ Finset.range N, ‖(u (φ n) : ℝ → ℝ) x‖₊)) N
  have hdom_mem : MemOrlicz (toYoungFunction Φ) dom μ :=
    memOrlicz_iff.2 ⟨hdom_meas, eLuxemburgNorm_lt_top_of_orliczModular_lt_top
      hΦ.out.isYoungFunction (hdom_mod.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨φ, dom, hφ_mono, hdom_meas, hdom_mem, fun x ↦ tsum_nonneg fun _ ↦ abs_nonneg _,
    fun n ↦ hae_summ_norm.mono fun x hx ↦ hx.le_tsum n (fun _ _ ↦ abs_nonneg _),
    hae_summ_norm.mono fun x hx ↦ ?_⟩
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hx.tendsto_atTop_zero

/-- Norm-to-norm continuity of `derivNemytskiiOrlicz` from $L^G(0, T)$ to $L^{\overline{G}}(0, T)$
under Simonenko bounds (`main.tex` Lemma 4.1). -/
theorem continuous_derivNemytskiiOrlicz {T : ℝ} {ϕ G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ)
    {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) :
    Continuous (derivNemytskiiOrlicz (T := T) hϕ hG_eq hsim hgMin1 hgMinMax) := by
  rw [continuous_iff_seqContinuous]
  intro w w₀ hw_lim
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_of_subseq_tendsto fun σ hσ_mono ↦ ?_
  have hw_sub : Tendsto (fun k ↦ w (σ k) - w₀) atTop (𝓝 0) :=
    (tendsto_sub_nhds_zero_iff.2 hw_lim).comp hσ_mono
  obtain ⟨τ, dom, hτ_mono, _, hdom_mem, hdom_nn, hdom_ae, hae_lim⟩ :=
    exists_subseq_ae_tendsto_and_dom_of_tendsto_orlicz hw_sub
  let m : ℕ → ℕ := fun j ↦ σ (τ j)
  have hmain : Tendsto (fun j ↦
      derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)) -
        derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀) atTop (𝓝 0) := by
    have hG : IsNFunction G := Fact.out
    have hsc := hasScalingBounds_nFunction hϕ hG_eq hsim (by linarith) hgMinMax
    have hΔ2_G : SatisfiesDelta2 (toYoungFunction G) := hsc.satisfiesDelta2 hG hgMinMax
    have hsc_c := hsc.hasScalingBounds_nComplement hG hgMin1 hgMinMax
    have hΔ2_c : SatisfiesDelta2 (toYoungFunction (nComplement G)) :=
      satisfiesDelta2_nComplement hϕ hG_eq hsim hgMin1 hgMinMax
    have hAsymp_c : SatisfiesAsympDelta2 (toYoungFunction (nComplement G)) :=
      hΔ2_c.satisfiesAsympDelta2
    have hfin_c : ∀ t : ℝ≥0, toYoungFunction (nComplement G) t < ∞ := fun _ ↦ by
      rw [toYoungFunction_apply]; exact ENNReal.ofReal_lt_top
    have hpos_c : ∀ t : ℝ≥0, 0 < t → 0 < toYoungFunction (nComplement G) t := fun t ht ↦ by
      rw [toYoungFunction_apply, ENNReal.ofReal_pos]
      exact hG.nComplement.pos_of_ne_zero (NNReal.coe_pos.2 ht).ne'
    have := isFiniteMeasure_intervalMeasure T
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [OrliczSpace.norm_def, luxemburgNorm_def]
    have htoReal : Tendsto
        (fun j ↦ (eLuxemburgNorm (toYoungFunction (nComplement G))
          (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)) -
            derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀) (intervalMeasure T)).toReal)
        atTop (𝓝 (0 : ℝ≥0∞).toReal) := by
      refine (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ?_
      have hcongr_e : (fun j ↦ eLuxemburgNorm (toYoungFunction (nComplement G))
          (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)) -
            derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀) (intervalMeasure T)) =
          fun j ↦ eLuxemburgNorm (toYoungFunction (nComplement G))
            (fun x ↦ oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
              oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)) (intervalMeasure T) := by
        ext j
        refine eLuxemburgNorm_congr_ae ?_
        filter_upwards [OrliczSpace.coeFn_sub
            (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)))
            (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀),
          derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)),
          derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax w₀] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      rw [hcongr_e]
      refine tendsto_eLuxemburgNorm_zero_of_tendsto_orliczModular_zero
        hG.nComplement.isYoungFunction hAsymp_c hfin_c hpos_c ?_
      have hmod_eq : (fun j ↦ orliczModular (toYoungFunction (nComplement G))
          (fun x ↦ oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
            oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)) (intervalMeasure T)) =
          fun j ↦ ENNReal.ofReal (∫ x, nComplement G
            |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
              oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)| ∂(intervalMeasure T)) := by
        ext j
        have hint_j : Integrable (fun x ↦ nComplement G
            |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
              oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)|) (intervalMeasure T) := by
          have hmem_diff := OrliczSpace.memOrlicz
            (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)) -
              derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀)
          have hint_diff := (memOrlicz_iff_integrable_nFunction hG.nComplement hΔ2_c
            hmem_diff.aestronglyMeasurable).1 hmem_diff
          refine hint_diff.congr ?_
          filter_upwards [OrliczSpace.coeFn_sub
              (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)))
              (derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w₀),
            derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax (w (m j)),
            derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax w₀] with x hsub h1 h2
          rw [Real.norm_eq_abs, hsub, Pi.sub_apply, h1, h2]
        rw [orliczModular_def,
          show (fun x ↦ toYoungFunction (nComplement G)
              ‖oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
                oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)‖₊) =
            fun x ↦ ENNReal.ofReal (nComplement G
              |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
                oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)|) by
            ext x; rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs],
          ← ofReal_integral_eq_lintegral_ofReal hint_j
            (Eventually.of_forall fun _ ↦ hG.nComplement.nonneg _)]
      rw [hmod_eq, ← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      let domReal : ℝ → ℝ := fun x ↦ |(w₀ : ℝ → ℝ) x| + dom x
      have hdomReal_mem : MemOrlicz (toYoungFunction G) domReal (intervalMeasure T) := by
        have hw0_abs : MemOrlicz (toYoungFunction G) (fun x ↦ |(w₀ : ℝ → ℝ) x|)
            (intervalMeasure T) :=
          memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable w₀).norm.aestronglyMeasurable, by
            have hcongr : eLuxemburgNorm (toYoungFunction G) (fun x ↦ |(w₀ : ℝ → ℝ) x|)
                (intervalMeasure T) =
                eLuxemburgNorm (toYoungFunction G) w₀ (intervalMeasure T) :=
              eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun x ↦ by simp)
            rw [hcongr]; exact OrliczSpace.eLuxemburgNorm_lt_top w₀⟩
        exact hw0_abs.add hG.isYoungFunction hdom_mem
      have hdomReal_int : Integrable (fun x ↦ G (domReal x)) (intervalMeasure T) := by
        have h1 := (memOrlicz_iff_integrable_nFunction hG hΔ2_G hdomReal_mem.aestronglyMeasurable).1
          hdomReal_mem
        refine h1.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, hG.abs]
      let c_dom : ℝ := max 2 (2 ^ (gMin / (gMin - 1))) * (gMax - 1)
      have hcont_g := continuous_oddNFunctionDeriv hϕ
      have hlim_zero : (∫ _ : ℝ, (0 : ℝ) ∂(intervalMeasure T)) = 0 := integral_zero _ _
      rw [← hlim_zero]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ c_dom * G (domReal x))
        (fun j ↦ hG.nComplement.continuous.comp_aestronglyMeasurable
          (((hcont_g.measurable.comp (OrliczSpace.stronglyMeasurable (w (m j))).measurable).sub
            (hcont_g.measurable.comp
              (OrliczSpace.stronglyMeasurable w₀).measurable)).norm.aestronglyMeasurable))
        (hdomReal_int.const_mul c_dom)
        (fun j ↦ ?_)
        ?_
      · have hu_sub_ae : ((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) =ᵐ[
            intervalMeasure T] (w (m j) : ℝ → ℝ) - (w₀ : ℝ → ℝ) :=
          OrliczSpace.coeFn_sub (w (m j)) w₀
        filter_upwards [hu_sub_ae, hdom_ae j] with x hxsub hxd
        rw [Real.norm_eq_abs, abs_of_nonneg (hG.nComplement.nonneg _)]
        have hxm : |(w (m j) : ℝ → ℝ) x| ≤ domReal x := by
          have htri : |(w (m j) : ℝ → ℝ) x| ≤
              |((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x| +
                |(w₀ : ℝ → ℝ) x| := by
            have heq : (w (m j) : ℝ → ℝ) x =
                ((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x +
                  (w₀ : ℝ → ℝ) x := by
              rw [hxsub, Pi.sub_apply]; ring
            calc |(w (m j) : ℝ → ℝ) x|
                = |((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x +
                    (w₀ : ℝ → ℝ) x| := congrArg abs heq
              _ ≤ |((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x| +
                    |(w₀ : ℝ → ℝ) x| := abs_add_le _ _
          have hxd' : |((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x| ≤
              dom x := hxd
          dsimp only [domReal]
          linarith
        have hx0 : |(w₀ : ℝ → ℝ) x| ≤ domReal x := le_add_of_nonneg_right (hdom_nn x)
        have hdomReal_nn : 0 ≤ domReal x := add_nonneg (abs_nonneg _) (hdom_nn x)
        have hmon := monotone_oddNFunctionDeriv hϕ
        have hg_abs : |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
            oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)| ≤
            2 * oddNFunctionDeriv ϕ (domReal x) := by
          have h1 : |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x)| ≤
              oddNFunctionDeriv ϕ (domReal x) := by
            rw [abs_le]
            refine ⟨?_, hmon ((le_abs_self _).trans hxm)⟩
            have hneg := hmon (neg_le_neg ((neg_le_abs _).trans hxm))
            rw [oddNFunctionDeriv_neg] at hneg
            simpa only [neg_neg] using hneg
          have h2 : |oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)| ≤
              oddNFunctionDeriv ϕ (domReal x) := by
            rw [abs_le]
            refine ⟨?_, hmon ((le_abs_self _).trans hx0)⟩
            have hneg := hmon (neg_le_neg ((neg_le_abs _).trans hx0))
            rw [oddNFunctionDeriv_neg] at hneg
            simpa only [neg_neg] using hneg
          exact (abs_sub _ _).trans (by linarith)
        have hmono_c := hG.nComplement.strictMonoOn_Ici.monotoneOn (abs_nonneg _)
          (mul_nonneg zero_le_two (oddNFunctionDeriv_nonneg hϕ hdomReal_nn)) hg_abs
        have hsc_step := ((hasScalingBounds_iff.1 hsc_c)
          (oddNFunctionDeriv ϕ (domReal x))
          (oddNFunctionDeriv_nonneg hϕ hdomReal_nn)
          2 zero_le_two).2
        rw [mul_comm (oddNFunctionDeriv ϕ (domReal x)) 2] at hsc_step
        have hsim' : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) gMin gMax := by
          rwa [← hG_eq]
        have hcomp_step := nComplement_deriv_le hϕ hsim' hdomReal_nn
        rw [← hG_eq] at hcomp_step
        dsimp only [c_dom]
        calc nComplement G |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
                oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)|
            ≤ nComplement G (2 * oddNFunctionDeriv ϕ (domReal x)) := hmono_c
          _ ≤ simonenkoUpper (gMax / (gMax - 1)) (gMin / (gMin - 1)) 2 *
                nComplement G (oddNFunctionDeriv ϕ (domReal x)) := hsc_step
          _ ≤ max 2 (2 ^ (gMin / (gMin - 1))) * ((gMax - 1) * G (domReal x)) := by
              refine mul_le_mul ?_ hcomp_step (hG.nComplement.nonneg _) (by positivity)
              have hq_le : gMax / (gMax - 1) ≤ gMin / (gMin - 1) := by
                rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
              rw [simonenkoUpper_of_one_le hq_le (by norm_num : (1 : ℝ) ≤ 2)]
              exact le_max_right _ _
          _ = max 2 (2 ^ (gMin / (gMin - 1))) * (gMax - 1) * G (domReal x) := by ring
      · have hu_ae_all : ∀ᵐ x ∂(intervalMeasure T), ∀ j : ℕ,
            ((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x =
              (w (m j) : ℝ → ℝ) x - (w₀ : ℝ → ℝ) x := by
          rw [ae_all_iff]
          intro j
          exact OrliczSpace.coeFn_sub (w (m j)) w₀
        filter_upwards [hae_lim, hu_ae_all] with x hlim hu_eq
        have hw_pt : Tendsto (fun j ↦ (w (m j) : ℝ → ℝ) x) atTop (𝓝 ((w₀ : ℝ → ℝ) x)) := by
          have h1 : Tendsto (fun j ↦
              ((w (m j) - w₀ : OrliczSpace ℝ G (intervalMeasure T)) : ℝ → ℝ) x +
                (w₀ : ℝ → ℝ) x) atTop (𝓝 (0 + (w₀ : ℝ → ℝ) x)) :=
            hlim.add_const _
          simpa only [hu_eq, sub_add_cancel, zero_add] using h1
        have hg_pt : Tendsto (fun j ↦
            |oddNFunctionDeriv ϕ ((w (m j) : ℝ → ℝ) x) -
              oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x)|) atTop (𝓝 0) := by
          have hsub := ((hcont_g.tendsto ((w₀ : ℝ → ℝ) x)).comp hw_pt).sub_const
            (oddNFunctionDeriv ϕ ((w₀ : ℝ → ℝ) x))
          simpa [sub_self, abs_zero] using hsub.abs
        have h0 := (hG.nComplement.continuous.tendsto 0).comp hg_pt
        rw [Function.comp_def, hG.nComplement.map_zero] at h0
        simpa [Real.norm_eq_abs] using h0
    simpa using htoReal
  exact ⟨τ, hmain⟩

/-- Product integrability of `t ↦ oddNFunctionDeriv ϕ (w t) * z t` on `(0, T]` for any
`w, z : OrliczSpace ℝ G (intervalMeasure T)`. -/
theorem integrable_deriv_mul_caputoDeriv {T : ℝ} {ϕ G : ℝ → ℝ} [Fact (IsNFunction G)]
    (hϕ : IsNFunctionDensity ϕ) (hG_eq : G = nFunctionOfDensity ϕ)
    {gMin gMax : ℝ} (hsim : HasSimonenkoBounds ϕ G gMin gMax) (hgMin1 : 1 < gMin)
    (hgMinMax : gMin ≤ gMax) (w z : OrliczSpace ℝ G (intervalMeasure T)) :
    IntegrableOn (fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) * (z : ℝ → ℝ) t)
      (Ioc 0 T) volume := by
  let gW := derivNemytskiiOrlicz hϕ hG_eq hsim hgMin1 hgMinMax w
  have hint : Integrable (fun t ↦ ‖((z : ℝ → ℝ) t) * ((gW : ℝ → ℝ) t)‖) (intervalMeasure T) := by
    refine ((OrliczSpace.integrable_inner z gW).norm).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, inner, RCLike.re_to_real, star_trivial, abs_mul, mul_comm]
  change Integrable (fun t ↦ ‖((z : ℝ → ℝ) t) * ((gW : ℝ → ℝ) t)‖)
    (volume.restrict (Ioc 0 T)) at hint
  refine hint.mono' ?_ ?_
  · exact (((continuous_oddNFunctionDeriv hϕ).measurable.comp
      (OrliczSpace.stronglyMeasurable w).measurable).mul
      (OrliczSpace.stronglyMeasurable z).measurable).aestronglyMeasurable
  · have hae : (gW : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)]
        fun t ↦ oddNFunctionDeriv ϕ ((w : ℝ → ℝ) t) := by
      have h := derivNemytskiiOrlicz_ae_eq hϕ hG_eq hsim hgMin1 hgMinMax w
      change (gW : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] _ at h
      exact h
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, mul_comm, ht]

end IntegrabilityAndNemytskii

end Papers.arxiv_2408_01842
