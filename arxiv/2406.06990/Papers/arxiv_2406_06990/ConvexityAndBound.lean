module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v1),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2406_06990.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convexity of $\alpha$-Lift, $(\varepsilon, \alpha)$-Lift Privacy, and $\varepsilon_\alpha^{\max}$

Formalizes Proposition 1, Definition 2, and Proposition 2 of Section 2 (`V2.tex`, lines 216–255)
together with the posterior convexity consequence in Section 3 (`V2.tex`, line 317) of Zarrabian
and Sadeghi (*Privacy-Utility Tradeoff Based on $\alpha$-lift*, `arXiv:2406.06990v1`):

1. **Proposition 1 (`V2.tex`, lines 217–231, 317)**: realization of $\alpha$-lift as the
   $L^\alpha(P_S)$ norm `liftLpNorm` via `MeasureTheory.lpNorm`, convexity on `S → ℝ`, convexity
   under mixtures of $P_{S|Y=y}$, and convexity and Lipschitz continuity on
   $\mathbb{R}^{\mathcal{X}}$ w.r.t. the posterior $P_{X|Y=y}$.
2. **Definition 2 (`V2.tex`, lines 233–238)**: $(\varepsilon, \alpha)$-lift privacy
   `IsAlphaLiftPrivate`, monotonicity in $\varepsilon$ and $\alpha$, and $\alpha = \infty$
   equivalences matching Equation (11).
3. **Proposition 2 (`V2.tex`, lines 240–255)**: universal privacy budget upper bound
   $\varepsilon_\alpha^{\max} = \log \max_{x \in \mathcal{X}} \ell_\alpha(P_{S|X=x} \Vert P_S)$ via
   Jensen's inequality and sharpness under the noiseless identity channel.

## Main declarations

- `Papers.arxiv_2406_06990.liftLpNorm`, `liftLpNorm_liftRatio_eq_alphaLift`: $L^\alpha(P_S)$
  norm of lift vectors and exact agreement with `alphaLift`.
- `Papers.arxiv_2406_06990.convexOn_liftLpNorm`, `alphaLift_mix_le`,
  `alphaLift_channelOutputPMF_mix_le`, `liftVecOfX`, `alphaLiftOfVec`, `convexOn_alphaLiftOfVec`,
  `continuous_alphaLiftOfVec`: Minkowski convexity and continuity (Proposition 1).
- `Papers.arxiv_2406_06990.IsAlphaLiftPrivate`, `isAlphaLiftPrivate_top_iff_jointSY`:
  $(\varepsilon, \alpha)$-lift privacy predicate and $\alpha = \infty$ characterization
  (Definition 2).
- `Papers.arxiv_2406_06990.epsMax`, `alphaLift_condSGivenY_le_exp_epsMax`,
  `isAlphaLiftPrivate_epsMax`, `exists_condSGivenY_pure_eq_exp_epsMax`: worst-case bound
  $\varepsilon_\alpha^{\max}$ and noiseless attainment (Proposition 2).

## Source correspondence

- `V2.tex`, lines 217–231:
  `liftLpNorm`, `liftLpNorm_liftRatio_eq_alphaLift`, `convexOn_liftLpNorm`, `alphaLift_mix_le`.
- `V2.tex`, line 317: `liftVecOfX`, `alphaLiftOfVec`, `convexOn_alphaLiftOfVec`,
  `continuous_alphaLiftOfVec`, `alphaLift_channelOutputPMF_mix_le`.
- `V2.tex`, lines 233–238 (Definition 2): `IsAlphaLiftPrivate`, `IsAlphaLiftPrivate.mono_eps`,
  `IsAlphaLiftPrivate.mono_alpha`, `isAlphaLiftPrivate_top_iff_jointSY`.
- `V2.tex`, lines 240–255 (`\label{prop: epsmax}`, `\label{eq:jensen}`–`\label{eq:maxapost}`):
  `epsMax`, `epsMax_nonneg`, `alphaLift_condSGivenY_le_exp_epsMax`, `isAlphaLiftPrivate_epsMax`,
  `exists_condSGivenY_pure_eq_exp_epsMax`.

## Formalization Notes

In `V2.tex` line 251, the intermediate display in the proof of Proposition 2
writes `=` instead of `≤` for an arbitrary mechanism; the valid inequality is proved in
`alphaLift_condSGivenY_le_exp_epsMax`, noiseless attainment is proved in
`exists_condSGivenY_pure_eq_exp_epsMax`, and a counterexample to `=` for general mechanisms is
given in `ExamplesAndErrata.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Proposition 1: $L^\alpha(P_S)$ norm and convexity of $\alpha$-lift -/

section LpNormAndConvexity

variable {S : Type*}

/-- Real-valued $L^\alpha(P_S)$ norm $\|f(S)\|_\alpha = (\mathbb{E}_S |f(S)|^\alpha)^{1/\alpha}$
(and essential supremum over $\mathrm{supp}(P_S)$ at $\alpha = \infty$) realized via
`MeasureTheory.lpNorm` under the discrete $\sigma$-algebra on `S`. -/
def liftLpNorm (α : ℝ≥0∞) (pS : PMF S) (f : S → ℝ) : ℝ :=
  @MeasureTheory.lpNorm S ℝ ⊤ _ f α (@PMF.toMeasure S ⊤ pS)

/-- Definitional unfolding of `liftLpNorm`. -/
lemma liftLpNorm_def (α : ℝ≥0∞) (pS : PMF S) (f : S → ℝ) :
    liftLpNorm α pS f = @MeasureTheory.lpNorm S ℝ ⊤ _ f α (@PMF.toMeasure S ⊤ pS) := rfl

/-- `liftLpNorm` is always nonnegative. -/
theorem liftLpNorm_nonneg (α : ℝ≥0∞) (pS : PMF S) (f : S → ℝ) : 0 ≤ liftLpNorm α pS f :=
  MeasureTheory.lpNorm_nonneg

/-- Positive homogeneity / scaling of `liftLpNorm`. -/
theorem liftLpNorm_const_smul (α : ℝ≥0∞) (pS : PMF S) (c : ℝ) (f : S → ℝ) :
    liftLpNorm α pS (c • f) = |c| * liftLpNorm α pS f := by
  let m : MeasurableSpace S := ⊤
  rw [liftLpNorm_def, liftLpNorm_def]
  change @MeasureTheory.lpNorm S ℝ m _ (c • f) α (@PMF.toMeasure S m pS) =
    |c| * @MeasureTheory.lpNorm S ℝ m _ f α (@PMF.toMeasure S m pS)
  rw [MeasureTheory.lpNorm_const_smul]
  simp [Real.norm_eq_abs]

private lemma aeStronglyMeasurable_top [Countable S] {β : Type*} [TopologicalSpace β]
    (f : S → β) (μ : @Measure S ⊤) : @AEStronglyMeasurable S β _ ⊤ ⊤ f μ := by
  let m : MeasurableSpace S := ⊤
  have _ : @MeasurableSingletonClass S m := ⟨fun _ ↦ trivial⟩
  exact @AEStronglyMeasurable.of_discrete S β _ m μ f _ _

private lemma pmf_lintegral_top_eq_sum [Fintype S] (pS : PMF S) (h : S → ℝ≥0∞) :
    @lintegral S ⊤ (@PMF.toMeasure S ⊤ pS) h = ∑ s : S, pS s * h s := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  rw [← pS.restrict_toMeasure_support, lintegral_countable h pS.support_countable]
  have h1 : (∑' s : pS.support, h s * pS.toMeasure {s.1}) =
      ∑' s : pS.support, pS s.1 * h s.1 :=
    tsum_congr fun s ↦ by
      rw [pS.toMeasure_apply_singleton s.1 (measurableSet_singleton s.1), mul_comm]
  rw [h1, tsum_subtype_eq_of_support_subset (f := fun s : S ↦ pS s * h s) fun s hs ↦ by
    rw [Function.mem_support] at hs
    exact (pS.mem_support_iff s).2 fun hp0 ↦ hs (by rw [hp0, zero_mul])]
  exact tsum_fintype _

private lemma eLpNormEssSup_pmf_top [Fintype S] (pS : PMF S) (f : S → ℝ) :
    @eLpNormEssSup S ℝ ⊤ _ f (@PMF.toMeasure S ⊤ pS) =
      (Finset.univ.filter (fun s : S ↦ pS s ≠ 0)).sup fun s ↦ ‖f s‖ₑ := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let S₀ : Finset S := Finset.univ.filter (fun s : S ↦ pS s ≠ 0)
  let M : ℝ≥0∞ := S₀.sup fun s ↦ ‖f s‖ₑ
  refine le_antisymm ?_ ?_
  · refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    rw [ae_iff, pS.toMeasure_apply_eq_tsum, tsum_fintype, Finset.sum_eq_zero]
    intro s _
    by_cases hs0 : pS s = 0
    · simp [hs0]
    · have hle : ‖f s‖ₑ ≤ M :=
        Finset.le_sup (f := fun s' : S ↦ ‖f s'‖ₑ) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs0⟩)
      rw [Set.indicator_of_notMem (not_not.mpr hle)]
  · refine Finset.sup_le fun s hs ↦ ?_
    have hs0 : pS s ≠ 0 := (Finset.mem_filter.mp hs).2
    have hlt := meas_eLpNormEssSup_lt (f := f) (μ := pS.toMeasure)
    by_contra hnot
    rw [not_le] at hnot
    have hsub : ({s} : Set S) ⊆ {y : S | eLpNormEssSup f pS.toMeasure < ‖f y‖ₑ} :=
      fun y hy ↦ by simpa [Set.mem_singleton_iff.mp hy] using hnot
    have hm0 : pS.toMeasure {s} = 0 := measure_mono_null hsub hlt
    rw [pS.toMeasure_apply_singleton s (measurableSet_singleton s)] at hm0
    exact hs0 hm0

/-- Minkowski inequality for `liftLpNorm` when $\alpha \in [1, \infty]$ (`V2.tex`, line 226). -/
theorem liftLpNorm_add_le [Finite S] {α : ℝ≥0∞} (hα : 1 ≤ α) (pS : PMF S) (f g : S → ℝ) :
    liftLpNorm α pS (f + g) ≤ liftLpNorm α pS f + liftLpNorm α pS g := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsFiniteMeasure pS.toMeasure := inferInstance
  have hf : MemLp f α pS.toMeasure :=
    eLpNorm_lt_top_of_finite (aeStronglyMeasurable_top f pS.toMeasure)
  exact MeasureTheory.lpNorm_add_le hf hα

/-- **Proposition 1 (`V2.tex`, lines 217–231)**: `liftLpNorm α pS` is convex on `S → ℝ` for all
$\alpha \in [1, \infty]$. -/
theorem convexOn_liftLpNorm [Finite S] {α : ℝ≥0∞} (hα : 1 ≤ α) (pS : PMF S) :
    ConvexOn ℝ Set.univ (liftLpNorm α pS) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb _ ↦ ?_⟩
  calc
    liftLpNorm α pS (a • f + b • g)
        ≤ liftLpNorm α pS (a • f) + liftLpNorm α pS (b • g) :=
      liftLpNorm_add_le hα pS (a • f) (b • g)
    _ = a * liftLpNorm α pS f + b * liftLpNorm α pS g := by
      rw [liftLpNorm_const_smul, liftLpNorm_const_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `liftLpNorm α pS` is $1$-Lipschitz on `S → ℝ` for all $\alpha \in [1, \infty]$. -/
theorem lipschitzWith_liftLpNorm [Fintype S] {α : ℝ≥0∞} (hα : 1 ≤ α) (pS : PMF S) :
    LipschitzWith 1 (liftLpNorm α pS) := by
  let _ : MeasurableSpace S := ⊤
  have _ : IsProbabilityMeasure pS.toMeasure := inferInstance
  have hbd : ∀ h : S → ℝ, liftLpNorm α pS h ≤ ‖h‖ := fun h ↦ by
    rcases isEmpty_or_nonempty S with hS | hS
    · simp [liftLpNorm_def]
    · have hle : eLpNorm h α pS.toMeasure ≤
          pS.toMeasure Set.univ ^ α.toReal⁻¹ * ENNReal.ofReal ‖h‖ :=
        eLpNorm_le_of_ae_bound (aeStronglyMeasurable_top h pS.toMeasure)
          (Filter.Eventually.of_forall fun s ↦ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm h s)
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hle
      rw [liftLpNorm_def, ← MeasureTheory.toReal_eLpNorm,
        ← ENNReal.toReal_ofReal (norm_nonneg h)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le, dist_eq_norm]
  have h1 : liftLpNorm α pS f - liftLpNorm α pS g ≤ liftLpNorm α pS (f - g) := by
    have htri := liftLpNorm_add_le hα pS (f - g) g
    rw [sub_add_cancel] at htri
    linarith
  have h2 : liftLpNorm α pS g - liftLpNorm α pS f ≤ liftLpNorm α pS (g - f) := by
    have htri := liftLpNorm_add_le hα pS (g - f) f
    rw [sub_add_cancel] at htri
    linarith
  refine ⟨?_, h1.trans (hbd (f - g))⟩
  have hneg : liftLpNorm α pS (g - f) = liftLpNorm α pS (f - g) := by
    rw [← neg_sub f g, ← neg_one_smul ℝ (f - g), liftLpNorm_const_smul, abs_neg, abs_one, one_mul]
  linarith [h2.trans (hneg ▸ hbd (f - g))]

/-- Continuity of `liftLpNorm α pS` on `S → ℝ` for all $\alpha \in [1, \infty]$. -/
theorem continuous_liftLpNorm [Finite S] {α : ℝ≥0∞} (hα : 1 ≤ α) (pS : PMF S) :
    Continuous (liftLpNorm α pS) := by
  let _ := Fintype.ofFinite S
  exact (lipschitzWith_liftLpNorm hα pS).continuous

/-- Equality between `liftLpNorm α pS (liftRatio q pS)` and `alphaLift α q pS` whenever
$\alpha > 0$ and $\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$ (`V2.tex`, line 224). -/
theorem liftLpNorm_liftRatio_eq_alphaLift [Fintype S] {α : ℝ≥0∞} (hα : 0 < α) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    liftLpNorm α pS (liftRatio q pS) = alphaLift α q pS := by
  let m : MeasurableSpace S := ⊤
  rw [liftLpNorm_def, alphaLift_def]
  change (@MeasureTheory.eLpNorm S ℝ _ _ m (liftRatio q pS) α (@PMF.toMeasure S m pS)).toReal =
    (eAlphaLift α q pS).toReal
  congr 1
  have hf := aeStronglyMeasurable_top (liftRatio q pS) pS.toMeasure
  have henorm : ∀ s : S, ‖liftRatio q pS s‖ₑ = q s / pS s := fun s ↦ by
    rw [Real.eNorm_of_nonneg (liftRatio_nonneg q pS s), liftRatio_def, ← ENNReal.toReal_div,
      ENNReal.ofReal_toReal]
    by_cases hp0 : pS s = 0
    · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
        (pS.mem_support_iff s).1 (hsub hqs) hp0
      simp [hq0, hp0]
    · exact ENNReal.div_ne_top (q.apply_ne_top s) hp0
  by_cases htop : α = ⊤
  · subst htop
    rw [eLpNorm_exponent_top hf, eLpNormEssSup_pmf_top, eAlphaLift_top_eq_finsetSup hsub]
    refine le_antisymm (Finset.sup_le fun s _ ↦ ?_) (Finset.sup_le fun s _ ↦ ?_)
    · rw [henorm]
      exact Finset.le_sup (f := fun s' : S ↦ q s' / pS s') (Finset.mem_univ s)
    · by_cases hp0 : pS s = 0
      · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
          (pS.mem_support_iff s).1 (hsub hqs) hp0
        simp [hq0]
      · rw [← henorm s]
        exact Finset.le_sup (f := fun s' : S ↦ ‖liftRatio q pS s'‖ₑ)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hp0⟩)
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hα.ne' htop hf, pmf_lintegral_top_eq_sum,
      eAlphaLift_of_ne_top_eq htop hsub, one_div]
    congr 1
    simp_rw [henorm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hp0 : pS s = 0
    · simp [hp0]
    · simp [hp0]

/-- Affine linearity of pointwise lift under convex mixtures of $P_{S|Y=y}$ (`V2.tex`, line 221):
$l(\cdot; a q_1 + b q_2) = a\, l(\cdot; q_1) + b\, l(\cdot; q_2)$. -/
theorem liftRatio_mix {a b : ℝ≥0} (hab : a + b = 1) (q₁ q₂ pS : PMF S) :
    liftRatio (q₁.mix hab q₂) pS = (a : ℝ) • liftRatio q₁ pS + (b : ℝ) • liftRatio q₂ pS := by
  ext s
  simp only [liftRatio_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (q₁.apply_ne_top s))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q₂.apply_ne_top s)),
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  ring

/-- **Proposition 1 (`\label{prop:convex}`, `V2.tex` lines 217–231)**: $\alpha$-lift is convex with
respect to mixtures of conditional distributions $P_{S|Y=y}$ when $\mathrm{supp}(q_1),
\mathrm{supp}(q_2) \subseteq \mathrm{supp}(p_S)$. -/
theorem alphaLift_mix_le [Fintype S] {α : ℝ≥0∞} (hα : 1 < α) {a b : ℝ≥0} (hab : a + b = 1)
    {q₁ q₂ pS : PMF S} (hq₁ : q₁.support ⊆ pS.support) (hq₂ : q₂.support ⊆ pS.support) :
    alphaLift α (q₁.mix hab q₂) pS ≤
      (a : ℝ) * alphaLift α q₁ pS + (b : ℝ) * alphaLift α q₂ pS := by
  have hmix_sub : (q₁.mix hab q₂).support ⊆ pS.support := by
    intro s hs
    rw [PMF.mem_support_iff, PMF.mix_apply] at hs
    by_cases hs1 : q₁ s = 0
    · have hs2 : q₂ s ≠ 0 := fun h2 ↦ hs (by simp [hs1, h2])
      exact hq₂ ((q₂.mem_support_iff s).2 hs2)
    · exact hq₁ ((q₁.mem_support_iff s).2 hs1)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  rw [← liftLpNorm_liftRatio_eq_alphaLift hα_pos hmix_sub,
    ← liftLpNorm_liftRatio_eq_alphaLift hα_pos hq₁,
    ← liftLpNorm_liftRatio_eq_alphaLift hα_pos hq₂, liftRatio_mix]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  simpa only [smul_eq_mul] using
    (convexOn_liftLpNorm hα.le pS).2 (Set.mem_univ _) (Set.mem_univ _) a.coe_nonneg b.coe_nonneg
      hab_r

section PosteriorConvexity

variable {X : Type*}

/-- Linear lift map sending any vector `v : X → ℝ` to the induced lift vector
$s \mapsto \sum_{x \in \mathcal{X}} v(x)\, l(s, x)$ (`V2.tex`, line 317). -/
def liftVecOfX [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) :
    (X → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v s := ∑ x : X, v x * liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s
  map_add' u v := by ext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext s; simp [mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `liftVecOfX`. -/
lemma liftVecOfX_apply [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (v : X → ℝ) (s : S) :
    liftVecOfX P_SX hX v s =
      ∑ x : X, v x * liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s := rfl

/-- Real-valued functional extending $P_{X|Y=y} \mapsto \ell_\alpha(P_{S|X} P_{X|Y=y} \Vert P_S)$
to all vectors $v \in \mathbb{R}^{\mathcal{X}}$. -/
def alphaLiftOfVec [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℝ≥0∞) (v : X → ℝ) : ℝ :=
  liftLpNorm α (marginalS P_SX) (liftVecOfX P_SX hX v)

/-- Definitional unfolding of `alphaLiftOfVec`. -/
lemma alphaLiftOfVec_def [Fintype X] (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    (α : ℝ≥0∞) (v : X → ℝ) :
    alphaLiftOfVec P_SX hX α v = liftLpNorm α (marginalS P_SX) (liftVecOfX P_SX hX v) := rfl

/-- Under `P_SX` with full `X`-support, every induced output `P_{S|X} v` is supported in
`supp(P_S)`. -/
theorem support_channelOutputPMF_condSGivenX_subset [Finite X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (v : PMF X) :
    (channelOutputPMF v (condSGivenX P_SX hX)).support ⊆ (marginalS P_SX).support := by
  let _ := Fintype.ofFinite X
  intro s hs
  rw [PMF.mem_support_iff, channelOutputPMF_apply_fintype] at hs
  have hex : ∃ x : X, v x * condSGivenX P_SX hX x s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hs (Finset.sum_eq_zero fun x _ ↦ hnone x)
  obtain ⟨x, hx⟩ := hex
  have hcx : condSGivenX P_SX hX x s ≠ 0 := fun h0 ↦ hx (by simp [h0])
  exact support_condSGivenX_subset P_SX hX x ((condSGivenX P_SX hX x).mem_support_iff s |>.2 hcx)

/-- Pointwise lift of `channelOutputPMF v (condSGivenX P_SX hX)` equals `liftVecOfX`. -/
theorem liftRatio_channelOutputPMF_eq_liftVecOfX [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (v : PMF X) :
    liftRatio (channelOutputPMF v (condSGivenX P_SX hX)) (marginalS P_SX) =
      liftVecOfX P_SX hX (fun x ↦ (v x).toReal) := by
  ext s
  rw [liftRatio_def, toReal_channelOutputPMF_apply, Finset.sum_div, liftVecOfX_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [liftRatio_def, mul_div_assoc]

/-- On `PMF X`, `alphaLiftOfVec` agrees exactly with `alphaLift (P_{S|X} v ‖ P_S)`. -/
theorem alphaLiftOfVec_eq_alphaLift [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 0 < α) (v : PMF X) :
    alphaLiftOfVec P_SX hX α (fun x ↦ (v x).toReal) =
      alphaLift α (channelOutputPMF v (condSGivenX P_SX hX)) (marginalS P_SX) := by
  rw [alphaLiftOfVec_def, ← liftRatio_channelOutputPMF_eq_liftVecOfX,
    liftLpNorm_liftRatio_eq_alphaLift hα (support_channelOutputPMF_condSGivenX_subset P_SX hX v)]

/-- On `{v : X → ℝ | IsProbDist v}`, `alphaLiftOfVec` agrees with `alphaLift` of the associated
`PMF`. -/
theorem alphaLiftOfVec_eq_alphaLift_isProbDist [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 0 < α) {v : X → ℝ}
    (hv : IsProbDist v) :
    alphaLiftOfVec P_SX hX α v =
      alphaLift α (channelOutputPMF hv.toPMF (condSGivenX P_SX hX)) (marginalS P_SX) := by
  have hfun : (fun x : X ↦ (hv.toPMF x).toReal) = v := by
    ext x
    simp [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hv.nonneg x)]
  simpa only [hfun] using alphaLiftOfVec_eq_alphaLift P_SX hX hα hv.toPMF

/-- **Convexity w.r.t. $P_{X|Y=y}$ (`V2.tex`, line 317)**: `alphaLiftOfVec P_SX hX α` is convex on
all of `X → ℝ` for every $\alpha \in [1, \infty]$. -/
theorem convexOn_alphaLiftOfVec [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) :
    ConvexOn ℝ Set.univ (alphaLiftOfVec P_SX hX α) :=
  (convexOn_liftLpNorm hα (marginalS P_SX)).comp_linearMap (liftVecOfX P_SX hX)

/-- Continuity of `alphaLiftOfVec P_SX hX α` on `X → ℝ` for every $\alpha \in [1, \infty]$. -/
theorem continuous_alphaLiftOfVec [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) :
    Continuous (alphaLiftOfVec P_SX hX α) :=
  (continuous_liftLpNorm hα (marginalS P_SX)).comp
    (liftVecOfX P_SX hX).continuous_of_finiteDimensional

/-- **Convexity of $\alpha$-lift w.r.t. mixtures of posterior vectors $P_{X|Y=y}$ (`V2.tex`, line
317)**: $\ell_\alpha(P_{S|X} (a v_1 + b v_2) \Vert P_S) \le a \ell_\alpha(P_{S|X} v_1 \Vert P_S) +
b \ell_\alpha(P_{S|X} v_2 \Vert P_S)$. -/
theorem alphaLift_channelOutputPMF_mix_le [Fintype S] [Finite X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {a b : ℝ≥0} (hab : a + b = 1)
    (v₁ v₂ : PMF X) :
    alphaLift α (channelOutputPMF (v₁.mix hab v₂) (condSGivenX P_SX hX)) (marginalS P_SX) ≤
      (a : ℝ) * alphaLift α (channelOutputPMF v₁ (condSGivenX P_SX hX)) (marginalS P_SX) +
        (b : ℝ) * alphaLift α (channelOutputPMF v₂ (condSGivenX P_SX hX)) (marginalS P_SX) := by
  rw [channelOutputPMF_mix_left hab v₁ v₂ (condSGivenX P_SX hX)]
  exact alphaLift_mix_le hα hab (support_channelOutputPMF_condSGivenX_subset P_SX hX v₁)
    (support_channelOutputPMF_condSGivenX_subset P_SX hX v₂)

end PosteriorConvexity

end LpNormAndConvexity

/-! ### Definition 2: $(\varepsilon, \alpha)$-lift privacy -/

section AlphaLiftPrivacy

variable {S X Y : Type*}

/-- **Definition 2 (`V2.tex`, lines 233–238)**: a privacy mechanism `M : DiscreteChannel X Y` is
$(\varepsilon, \alpha)$-lift private with respect to `P_SX` if
$\ell_\alpha(P_{S|Y=y} \Vert P_S) \le e^\varepsilon$ for every $y \in \mathcal{Y}$ with
$P_Y(y) \ne 0$. -/
def IsAlphaLiftPrivate [Fintype S] (P_SX : PMF (S × X)) (α : ℝ≥0∞) (ε : ℝ)
    (M : DiscreteChannel X Y) : Prop :=
  ∀ (y : Y) (hy : marginalY P_SX M y ≠ 0),
    alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) ≤ Real.exp ε

/-- Definitional unfolding of `IsAlphaLiftPrivate`. -/
lemma isAlphaLiftPrivate_def [Fintype S] (P_SX : PMF (S × X)) (α : ℝ≥0∞) (ε : ℝ)
    (M : DiscreteChannel X Y) :
    IsAlphaLiftPrivate P_SX α ε M =
      (∀ (y : Y) (hy : marginalY P_SX M y ≠ 0),
        alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) ≤ Real.exp ε) := rfl

/-- Characterization of `IsAlphaLiftPrivate`. -/
@[simp, grind =]
lemma isAlphaLiftPrivate_iff [Fintype S] {P_SX : PMF (S × X)} {α : ℝ≥0∞} {ε : ℝ}
    {M : DiscreteChannel X Y} :
    IsAlphaLiftPrivate P_SX α ε M ↔
      ∀ (y : Y) (hy : marginalY P_SX M y ≠ 0),
        alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) ≤ Real.exp ε := Iff.rfl

/-- Any $(\varepsilon, \alpha)$-lift private mechanism with $\alpha > 1$ forces
$0 \le \varepsilon$. -/
theorem IsAlphaLiftPrivate.nonneg_eps [Fintype S] {P_SX : PMF (S × X)} {α : ℝ≥0∞} {ε : ℝ}
    {M : DiscreteChannel X Y} (hα : 1 < α) (hpriv : IsAlphaLiftPrivate P_SX α ε M) : 0 ≤ ε := by
  obtain ⟨y₀, hy₀⟩ := (marginalY P_SX M).support_nonempty
  rw [PMF.mem_support_iff] at hy₀
  have h1 := one_le_alphaLift hα (support_condSGivenY_subset P_SX M y₀ hy₀)
  exact Real.one_le_exp_iff.mp (h1.trans (hpriv y₀ hy₀))

/-- Monotonicity of $(\varepsilon, \alpha)$-lift privacy in the privacy budget $\varepsilon$. -/
theorem IsAlphaLiftPrivate.mono_eps [Fintype S] {P_SX : PMF (S × X)} {α : ℝ≥0∞} {ε₁ ε₂ : ℝ}
    {M : DiscreteChannel X Y} (hε : ε₁ ≤ ε₂) (hpriv : IsAlphaLiftPrivate P_SX α ε₁ M) :
    IsAlphaLiftPrivate P_SX α ε₂ M := fun y hy ↦
  (hpriv y hy).trans (Real.exp_le_exp.mpr hε)

/-- Monotonicity of $(\varepsilon, \alpha)$-lift privacy w.r.t. decreasing order $\alpha_1 \le
\alpha_2$ (`V2.tex`, lines 209, 382): if `M` is $(\varepsilon, \alpha_2)$-lift private, it is also
$(\varepsilon, \alpha_1)$-lift private. -/
theorem IsAlphaLiftPrivate.mono_alpha [Fintype S] {P_SX : PMF (S × X)} {α₁ α₂ : ℝ≥0∞} {ε : ℝ}
    {M : DiscreteChannel X Y} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂)
    (hpriv : IsAlphaLiftPrivate P_SX α₂ ε M) :
    IsAlphaLiftPrivate P_SX α₁ ε M := fun y hy ↦
  (alphaLift_mono hα₁ hα (support_condSGivenY_subset P_SX M y hy)).trans (hpriv y hy)

/-- Pointwise conditional characterization of $(\varepsilon, \infty)$-lift privacy (max-lift / LIP
form): $P_{S|Y=y}(s) \le e^\varepsilon P_S(s)$ for all $y \in \mathrm{supp}(P_Y)$ and $s \in
\mathcal{S}$. -/
theorem isAlphaLiftPrivate_top_iff_condSGivenY [Fintype S] (P_SX : PMF (S × X)) (ε : ℝ)
    (M : DiscreteChannel X Y) :
    IsAlphaLiftPrivate P_SX ⊤ ε M ↔
      ∀ (y : Y) (hy : marginalY P_SX M y ≠ 0) (s : S),
        (condSGivenY P_SX M y hy s).toReal ≤ Real.exp ε * (marginalS P_SX s).toReal := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · exact (alphaLift_top_le_iff (support_condSGivenY_subset P_SX M y hy)).1 (h y hy)
  · exact (alphaLift_top_le_iff (support_condSGivenY_subset P_SX M y hy)).2 (h y hy)

/-- Joint-distribution characterization of $(\varepsilon, \infty)$-lift privacy (Equation (11),
`V2.tex` line 261): $P_{SY}(s, y) \le e^\varepsilon P_S(s) P_Y(y)$ for all $s \in \mathcal{S},
y \in \mathcal{Y}$. -/
theorem isAlphaLiftPrivate_top_iff_jointSY [Fintype S] (P_SX : PMF (S × X)) (ε : ℝ)
    (M : DiscreteChannel X Y) :
    IsAlphaLiftPrivate P_SX ⊤ ε M ↔
      ∀ (s : S) (y : Y),
        (jointSY P_SX M (s, y)).toReal ≤
          Real.exp ε * (marginalS P_SX s).toReal * (marginalY P_SX M y).toReal := by
  classical
  rw [isAlphaLiftPrivate_top_iff_condSGivenY]
  refine ⟨fun h s y ↦ ?_, fun h y hy s ↦ ?_⟩
  · by_cases hy : marginalY P_SX M y = 0
    · have hle : jointSY P_SX M (s, y) ≤ marginalY P_SX M y := by
        rw [← map_snd_jointSY P_SX M, PMF.map_apply]
        simpa using le_tsum (f := fun p : S × Y ↦ if y = p.2 then jointSY P_SX M p else 0) (s, y)
      have hj0 : jointSY P_SX M (s, y) = 0 := le_antisymm (hle.trans_eq hy) zero_le
      simp [hj0, hy]
    · have hy_pos : 0 < (marginalY P_SX M y).toReal :=
        ENNReal.toReal_pos hy ((marginalY P_SX M).apply_ne_top y)
      have hs := h y hy s
      rw [toReal_condSGivenY_apply, div_le_iff₀ hy_pos] at hs
      simpa [mul_assoc] using hs
  · have hy_pos : 0 < (marginalY P_SX M y).toReal :=
      ENNReal.toReal_pos hy ((marginalY P_SX M).apply_ne_top y)
    rw [toReal_condSGivenY_apply, div_le_iff₀ hy_pos]
    simpa [mul_assoc] using h s y

end AlphaLiftPrivacy

/-! ### Proposition 2: Universal upper bound $\varepsilon_\alpha^{\max}$ -/

section EpsMax

variable {S X Y : Type*} [Fintype S] [Fintype X]

/-- **Proposition 2 (`V2.tex`, line 241)**: universal worst-case privacy budget
$\varepsilon_\alpha^{\max} = \log \max_{x \in \mathcal{X}} \ell_\alpha(P_{S|X=x} \Vert P_S)$. -/
def epsMax (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) : ℝ :=
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  Real.log (Finset.univ.sup' Finset.univ_nonempty
    (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX)))

/-- Definitional unfolding of `epsMax`. -/
lemma epsMax_def (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) :
    epsMax P_SX hX α =
      let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
      Real.log (Finset.univ.sup' Finset.univ_nonempty
        (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX))) := rfl

private lemma sup'_alphaLift_condSGivenX_ge_one (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) :
    let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
    1 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX)) := by
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (one_le_alphaLift hα (support_condSGivenX_subset P_SX hX x₀)).trans
    (Finset.le_sup' (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX))
      (Finset.mem_univ x₀))

/-- Nonnegativity of `epsMax` for all $\alpha \in (1, \infty]$. -/
theorem epsMax_nonneg (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    {α : ℝ≥0∞} (hα : 1 < α) : 0 ≤ epsMax P_SX hX α := by
  rw [epsMax_def]
  exact Real.log_nonneg (sup'_alphaLift_condSGivenX_ge_one P_SX hX hα)

/-- Exponential of `epsMax` recovers $\max_{x \in \mathcal{X}} \ell_\alpha(P_{S|X=x} \Vert P_S)$. -/
theorem exp_epsMax_eq (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    {α : ℝ≥0∞} (hα : 1 < α) :
    let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
    Real.exp (epsMax P_SX hX α) = Finset.univ.sup' Finset.univ_nonempty
      (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX)) := by
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  rw [epsMax_def]
  exact Real.exp_log (lt_of_lt_of_le zero_lt_one (sup'_alphaLift_condSGivenX_ge_one P_SX hX hα))

/-- Monotonicity of `epsMax` in $\alpha \in (1, \infty]$. -/
theorem epsMax_mono (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    {α₁ α₂ : ℝ≥0∞} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) :
    epsMax P_SX hX α₁ ≤ epsMax P_SX hX α₂ := by
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  have h1_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun x : X ↦ alphaLift α₁ (condSGivenX P_SX hX x) (marginalS P_SX)) :=
    lt_of_lt_of_le zero_lt_one (sup'_alphaLift_condSGivenX_ge_one P_SX hX hα₁)
  rw [epsMax_def, epsMax_def]
  refine Real.log_le_log h1_pos (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_)
  exact (alphaLift_mono hα₁ hα (support_condSGivenX_subset P_SX hX x)).trans
    (Finset.le_sup' (fun x' : X ↦ alphaLift α₂ (condSGivenX P_SX hX x') (marginalS P_SX))
      (Finset.mem_univ x))

/-- Pointwise bound $\ell_\alpha(P_{S|X=x} \Vert P_S) \le e^{\varepsilon_\alpha^{\max}}$. -/
theorem alphaLift_condSGivenX_le_exp_epsMax (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) (x : X) :
    alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX) ≤ Real.exp (epsMax P_SX hX α) := by
  rw [exp_epsMax_eq P_SX hX hα]
  exact Finset.le_sup' (fun x' : X ↦ alphaLift α (condSGivenX P_SX hX x') (marginalS P_SX))
    (Finset.mem_univ x)

/-- Pointwise upper bound on $\ell_\alpha(P_{S|Y=y} \Vert P_S)$ for any mechanism `M` and output
`y` with $P_Y(y) \ne 0$, proved via Jensen's inequality on $t \mapsto t^\alpha$ for
$\alpha \in (1, \infty)$ (`V2.tex`, Equations (9)–(10)) and directly for $\alpha = \infty$. -/
theorem alphaLift_condSGivenY_le_exp_epsMax (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) :
    alphaLift α (condSGivenY P_SX M y hy) (marginalS P_SX) ≤ Real.exp (epsMax P_SX hX α) := by
  have _ : Nonempty S := (marginalS P_SX).support_nonempty.nonempty
  by_cases htop : α = ⊤
  · subst htop
    rw [alphaLift_top_le_iff (support_condSGivenY_subset P_SX M y hy)]
    intro s
    have hdec : (condSGivenY P_SX M y hy s).toReal =
        ∑ x : X, (condXGivenY P_SX M y hy x).toReal * (condSGivenX P_SX hX x s).toReal := by
      rw [condSGivenY_eq_channelOutputPMF P_SX hX M y hy, toReal_channelOutputPMF_apply]
    have hpt : ∀ x : X, (condSGivenX P_SX hX x s).toReal ≤
        Real.exp (epsMax P_SX hX ⊤) * (marginalS P_SX s).toReal := fun x ↦
      (alphaLift_top_le_iff (support_condSGivenX_subset P_SX hX x)).1
        (alphaLift_condSGivenX_le_exp_epsMax P_SX hX ENNReal.one_lt_top x) s
    calc
      (condSGivenY P_SX M y hy s).toReal
          = ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
              (condSGivenX P_SX hX x s).toReal := hdec
      _ ≤ ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
              (Real.exp (epsMax P_SX hX ⊤) * (marginalS P_SX s).toReal) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      _ = Real.exp (epsMax P_SX hX ⊤) * (marginalS P_SX s).toReal := by
        rw [← Finset.sum_mul, (condXGivenY P_SX M y hy).sum_toReal_eq_one, one_mul]
  · have hα_gt1 : 1 < α.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hα
    have hα_pos : 0 < α.toReal := zero_lt_one.trans hα_gt1
    have hα_inv_nn : 0 ≤ α.toReal⁻¹ := inv_nonneg.2 hα_pos.le
    let S₀ : Finset S := Finset.univ.filter (fun s ↦ marginalS P_SX s ≠ 0)
    have hjensen : ∀ s : S,
        (liftRatio (condSGivenY P_SX M y hy) (marginalS P_SX) s) ^ α.toReal ≤
          ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
            (liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s) ^ α.toReal := fun s ↦ by
      rw [liftRatio_condSGivenY P_SX hX M y hy s]
      simpa only [smul_eq_mul] using (convexOn_rpow hα_gt1.le).map_sum_le (t := Finset.univ)
        (w := fun x : X ↦ (condXGivenY P_SX M y hy x).toReal)
        (p := fun x : X ↦ liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (condXGivenY P_SX M y hy).sum_toReal_eq_one
        (fun x _ ↦ liftRatio_nonneg _ _ s)
    have hsum_le :
        ∑ s ∈ S₀, (marginalS P_SX s).toReal *
            (liftRatio (condSGivenY P_SX M y hy) (marginalS P_SX) s) ^ α.toReal ≤
          (Real.exp (epsMax P_SX hX α)) ^ α.toReal := by
      calc
        ∑ s ∈ S₀, (marginalS P_SX s).toReal *
            (liftRatio (condSGivenY P_SX M y hy) (marginalS P_SX) s) ^ α.toReal
            ≤ ∑ s ∈ S₀, (marginalS P_SX s).toReal *
                (∑ x : X, (condXGivenY P_SX M y hy x).toReal *
                  (liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s) ^ α.toReal) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hjensen s) ENNReal.toReal_nonneg
        _ = ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
              ∑ s ∈ S₀, (marginalS P_SX s).toReal *
                (liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s) ^ α.toReal := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
              (Real.exp (epsMax P_SX hX α)) ^ α.toReal := by
          refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hpow : ∑ s ∈ S₀, (marginalS P_SX s).toReal *
                (liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s) ^ α.toReal =
              (alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX)) ^ α.toReal := by
            rw [alphaLift_eq_sum_rpow_filter hα htop (support_condSGivenX_subset P_SX hX x),
              ← Real.rpow_mul (Finset.sum_nonneg fun s _ ↦
                mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (liftRatio_nonneg _ _ s) _)),
              inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
          rw [hpow]
          exact Real.rpow_le_rpow
            (le_trans zero_le_one (one_le_alphaLift hα (support_condSGivenX_subset P_SX hX x)))
            (alphaLift_condSGivenX_le_exp_epsMax P_SX hX hα x) hα_pos.le
        _ = (Real.exp (epsMax P_SX hX α)) ^ α.toReal := by
          rw [← Finset.sum_mul, (condXGivenY P_SX M y hy).sum_toReal_eq_one, one_mul]
    rw [alphaLift_eq_sum_rpow_filter hα htop (support_condSGivenY_subset P_SX M y hy)]
    calc
      (∑ s ∈ S₀, (marginalS P_SX s).toReal *
          (liftRatio (condSGivenY P_SX M y hy) (marginalS P_SX) s) ^ α.toReal) ^ α.toReal⁻¹
          ≤ ((Real.exp (epsMax P_SX hX α)) ^ α.toReal) ^ α.toReal⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (liftRatio_nonneg _ _ s) _))
          hsum_le hα_inv_nn
      _ = Real.exp (epsMax P_SX hX α) := by
        rw [← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]

/-- **Proposition 2 (`\label{prop: epsmax}`, `V2.tex` lines 240–242)**: every privacy mechanism
`M : DiscreteChannel X Y` satisfies $(\varepsilon_\alpha^{\max}, \alpha)$-lift privacy for any
$\alpha \in (1, \infty]$. -/
theorem isAlphaLiftPrivate_epsMax (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0)
    {α : ℝ≥0∞} (hα : 1 < α) (M : DiscreteChannel X Y) :
    IsAlphaLiftPrivate P_SX α (epsMax P_SX hX α) M := fun y hy ↦
  alphaLift_condSGivenY_le_exp_epsMax P_SX hX hα M y hy

/-- Sharpness of Proposition 2: the noiseless identity channel `PMF.pure : DiscreteChannel X X`
attains `Real.exp (epsMax P_SX hX α)` at a maximizing input symbol `x₀`. -/
theorem exists_condSGivenY_pure_eq_exp_epsMax (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) :
    ∃ (y : X) (hy : marginalY P_SX PMF.pure y ≠ 0),
      alphaLift α (condSGivenY P_SX PMF.pure y hy) (marginalS P_SX) =
        Real.exp (epsMax P_SX hX α) := by
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x : X ↦ alphaLift α (condSGivenX P_SX hX x) (marginalS P_SX))
  have hm_pure : marginalY P_SX PMF.pure x₀ = marginalX P_SX x₀ := by
    rw [marginalY_def, channelOutputPMF_def, PMF.bind_pure]
  have hy₀ : marginalY P_SX PMF.pure x₀ ≠ 0 := by
    rw [hm_pure]
    exact hX x₀
  have hcond_eq : condSGivenY P_SX PMF.pure x₀ hy₀ = condSGivenX P_SX hX x₀ := by
    ext s
    rw [condSGivenY_apply, jointSY_apply, condSGivenX_apply, hm_pure]
    congr 1
    rw [Finset.sum_eq_single x₀]
    · simp [PMF.pure_apply]
    · intro x _ hx
      simp [PMF.pure_apply, hx.symm]
    · intro hx0
      exact False.elim (hx0 (Finset.mem_univ x₀))
  refine ⟨x₀, hy₀, ?_⟩
  rw [hcond_eq, exp_epsMax_eq P_SX hX hα, hx₀]

end EpsMax

end Papers.arxiv_2406_06990

end
