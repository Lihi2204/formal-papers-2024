module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Leconte, "Boolean Logic as an Error
   feedback mechanism", arXiv:2401.16418, https://arxiv.org/abs/2401.16418. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16418.Convergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Logic Error-Feedback Optimizer: Witnesses and Formalization-Note Disproofs

Constructive non-vacuity witness and sharpness / formalization-note disproofs for Louis Leconte,
*Boolean Logic as an Error feedback mechanism* (`arXiv:2401.16418`), all proved under standard
Lean axioms.

## Main results

- `Papers.arxiv_2401_16418.not_universal_compressor_boolQuantizer`: proves that the Boolean
  Logic quantizer `boolQuantizer` (`eq:quantizers`, `main.tex:215`) cannot satisfy the universal
  quantifier form of Assumption A.4 (`∀ w v, ‖Q₁(v, w) - v‖^2 ≤ δ ‖v‖^2`, `main.tex:255`) for
  any `δ < 1` in dimension `d ≥ 1`.
- `Papers.arxiv_2401_16418.not_unbiased_boolean_quantizer_outside_unit_interval`: proves that
  no `{-1, +1}`-valued random variable can satisfy Assumption A.6 (`𝔼[Q₀(u)] = u`, `main.tex:263`)
  when `|u| > 1`.
- `Papers.arxiv_2401_16418.counterexample_abstract_compressor_lemma32_and_thm31`: proves that
  for an abstract compressor `Q₁(v, w) = v` (`δ = 0`, satisfying universal A.4) on the 1D Huber
  objective with `η = 1/10, κ = 1, σ = 1, T = 100`, both Lemma 3.2 and Theorem 3.1's
  `r_d = d κ / 2` bound fail, showing that `boolQuantizer`'s specific threshold form is essential.
- `Papers.arxiv_2401_16418.theorem31_nonvacuity_witness`,
  `Papers.arxiv_2401_16418.theorem31_nonvacuity_applied`: unconditional non-degenerate
  joint-hypothesis witness in dimension `d = 2` on a genuine infinite-product probability space
  with nonzero gradient, genuinely nonzero residual errors (`e_1 ≠ 0, e_2 ≠ 0`), `δ = 1/5 > 0`,
  and genuine stochastic flips, simultaneously inhabiting all hypotheses of Lemma 3.1, Lemma 3.2,
  and Theorem 3.1 and applying their public conclusions end-to-end.
-/

public section

namespace Papers.arxiv_2401_16418

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Formalization-Note Disproofs -/

/-- The Boolean Logic quantizer `boolQuantizer` (`eq:quantizers`, `main.tex:215`) cannot satisfy
the literal universally quantified Assumption A.4 (`main.tex:255`, `∀ w v, ‖Q₁(v, w) - v‖^2 ≤
δ ‖v‖^2`) for any `δ < 1` in dimension `d ≥ 1`. Evaluating at `w = (1, ..., 1)` and
`v = (1/2, ..., 1/2)` gives `Q₁(v, w) = 0` and `‖Q₁(v, w) - v‖^2 = ‖v‖^2 > 0`. -/
theorem not_universal_compressor_boolQuantizer {d : ℕ} (hd : 0 < d) :
    ¬ ∃ δ : ℝ, δ < 1 ∧ ∀ w v : EuclideanSpace ℝ (Fin d),
      ‖boolQuantizer v w - v‖ ^ 2 ≤ δ * ‖v‖ ^ 2 := by
  rintro ⟨δ, hδ, hall⟩
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hspec := hall w v
  have hq0 : boolQuantizer v w = 0 := by
    ext i
    rw [boolQuantizer_apply, PiLp.zero_apply]
    exact boolQuantizerCoord_eq_zero_of_mul_le_one (by norm_num [w, v])
  rw [hq0, zero_sub, norm_neg] at hspec
  have hv_sq : ‖v‖ ^ 2 = (d : ℝ) * (1 / 4 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [v, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hv_pos : 0 < ‖v‖ ^ 2 := by
    rw [hv_sq]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  nlinarith

/-- No `{-1, +1}`-valued random variable `X` on a probability space can satisfy Assumption A.6
(`𝔼[X] = u`, `main.tex:263`) when `|u| > 1`. -/
theorem not_unbiased_boolean_quantizer_outside_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {u : ℝ}
    (hX_meas : AEStronglyMeasurable X μ)
    (hX_bool : ∀ᵐ ω ∂μ, X ω = 1 ∨ X ω = -1)
    (hu : 1 < |u|) :
    ∫ ω, X ω ∂μ ≠ u := by
  have hX_bdd : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1 := by
    filter_upwards [hX_bool] with ω hω
    rcases hω with h | h <;> simp [h]
  have hX_int : Integrable X μ := Integrable.of_bound hX_meas 1 hX_bdd
  have habs : |∫ ω, X ω ∂μ| ≤ 1 := by
    calc
      |∫ ω, X ω ∂μ| = ‖∫ ω, X ω ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖X ω‖ ∂μ := norm_integral_le_integral_norm X
      _ ≤ ∫ _ω, (1 : ℝ) ∂μ := integral_mono_ae hX_int.norm (integrable_const 1) hX_bdd
      _ = 1 := by simp
  intro heq
  rw [heq] at habs
  linarith

/-! ### Smooth Huber Objective and Shared Infinite-Product Infrastructure -/

/-- One-dimensional `1`-smooth Huber function: `x^2 / 2` on `[-1, 1]` and `|x| - 1 / 2` outside. -/
private noncomputable def huber1 (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x ^ 2 / 2 else |x| - 1 / 2

/-- Clamping map `max (-1) (min 1 x)`, the exact derivative of `huber1`. -/
private def clamp1 (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma huber1_nonneg (x : ℝ) : 0 ≤ huber1 x := by
  unfold huber1
  split_ifs with h
  · positivity
  · linarith [not_le.mp h]

private lemma clamp1_eq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : clamp1 x = x := by
  unfold clamp1
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma clamp1_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp1 x = 1 := by
  unfold clamp1
  rw [min_eq_left hx, max_eq_right (by norm_num)]

private lemma clamp1_eq_neg_one_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : clamp1 x = -1 := by
  unfold clamp1
  rw [min_eq_right (by linarith), max_eq_left hx]

private lemma abs_clamp1_sub_le (x y : ℝ) : |clamp1 x - clamp1 y| ≤ |x - y| := by
  have h : ∀ a b : ℝ, clamp1 a - clamp1 b ≤ |a - b| := fun a b ↦ by
    have hab : a - b ≤ |a - b| := le_abs_self _
    have h0 : 0 ≤ |a - b| := abs_nonneg _
    have ha_le1 : clamp1 a ≤ 1 := max_le (by norm_num) (min_le_left 1 a)
    have hb_ge : -1 ≤ clamp1 b := le_max_left (-1) _
    rcases le_total a (-1) with ha | ha
    · rw [clamp1_eq_neg_one_of_le_neg_one ha]; linarith
    · rcases le_total 1 b with hb | hb
      · rw [clamp1_eq_one_of_one_le hb]; linarith
      · have h1 : clamp1 a ≤ a := max_le ha (min_le_right 1 a)
        have h2 : b ≤ clamp1 b := by
          unfold clamp1
          rw [min_eq_right hb]
          exact le_max_right (-1) b
        linarith
  rw [abs_le]
  exact ⟨by linarith [h y x, abs_sub_comm x y], h x y⟩

private lemma hasDerivAt_huber1 (x : ℝ) : HasDerivAt huber1 (clamp1 x) x := by
  have hsq : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := fun y ↦ by
    have h := (hasDerivAt_pow 2 y).div_const 2
    convert h using 1
    ring
  have hpos : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y := fun y ↦
    (hasDerivAt_id y).sub_const (1 / 2)
  have hneg : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ -t - 1 / 2) (-1) y := fun y ↦
    (hasDerivAt_id y).neg.sub_const (1 / 2)
  rcases lt_trichotomy x (-1) with hlt_neg | rfl | hgt_neg
  · rw [clamp1_eq_neg_one_of_le_neg_one hlt_neg.le]
    refine (hneg x).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt_neg] with y hy
    unfold huber1
    rw [abs_of_neg (by linarith), ite_eq_right (by linarith)]
  · rw [clamp1_eq_neg_one_of_le_neg_one le_rfl]
    have hleft : HasDerivWithinAt huber1 (-1) (Set.Iic (-1)) (-1) := by
      refine (hneg (-1)).hasDerivWithinAt.congr (fun y hy ↦ ?_) (by unfold huber1; norm_num)
      unfold huber1
      have hy' : y ≤ -1 := hy
      rcases hy'.eq_or_lt with rfl | hlt
      · norm_num
      · rw [abs_of_neg (by linarith), ite_eq_right (by linarith)]
    have hright : HasDerivWithinAt huber1 (-1) (Set.Ici (-1)) (-1) := by
      refine (hsq (-1)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by unfold huber1; norm_num)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds (show (-1 : ℝ) < 1 by norm_num))] with y hy1 hy2
      unfold huber1
      have hge : -1 ≤ y := hy1
      rw [ite_eq_left (abs_le.mpr ⟨hge, hy2.le⟩)]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rcases lt_trichotomy x 1 with hlt_one | rfl | hgt_one
    · rw [clamp1_eq_of_abs_le_one (abs_le.mpr ⟨hgt_neg.le, hlt_one.le⟩)]
      refine (hsq x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt_neg, eventually_lt_nhds hlt_one] with y hy1 hy2
      unfold huber1
      rw [ite_eq_left (abs_le.mpr ⟨hy1.le, hy2.le⟩)]
    · rw [clamp1_eq_one_of_one_le le_rfl]
      have hleft : HasDerivWithinAt huber1 1 (Set.Iic 1) 1 := by
        refine (hsq 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by unfold huber1; norm_num)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_gt_nhds (show (-1 : ℝ) < 1 by norm_num))] with y hy1 hy2
        unfold huber1
        have hle : y ≤ 1 := hy1
        rw [ite_eq_left (abs_le.mpr ⟨hy2.le, hle⟩)]
      have hright : HasDerivWithinAt huber1 1 (Set.Ici 1) 1 := by
        refine (hpos 1).hasDerivWithinAt.congr (fun y hy ↦ ?_) (by unfold huber1; norm_num)
        unfold huber1
        have hy' : 1 ≤ y := hy
        rcases hy'.eq_or_lt with rfl | hgt
        · norm_num
        · rw [abs_of_pos (by linarith), ite_eq_right (by linarith)]
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici] at hunion
      exact hasDerivWithinAt_univ.mp hunion
    · rw [clamp1_eq_one_of_one_le hgt_one.le]
      refine (hpos x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt_one] with y hy
      unfold huber1
      rw [abs_of_pos (by linarith), ite_eq_right (by linarith)]

/-- Uniform counting probability measure on a finite type `α`. -/
private noncomputable def uniformStepMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    Measure α :=
  ((Fintype.card α : ℝ≥0∞))⁻¹ • Measure.count

private instance isProbabilityMeasure_uniformStepMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (uniformStepMeasure α) := by
  constructor
  simp only [uniformStepMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  rw [ENNReal.inv_mul_cancel]
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  · exact ENNReal.natCast_ne_top _

private lemma integral_uniformStepMeasure {α E : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : α → E) :
    ∫ a, f a ∂(uniformStepMeasure α) = ((Fintype.card α : ℝ)⁻¹) • ∑ a : α, f a := by
  rw [uniformStepMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_count]

/-- Prefix σ-algebra on `ℕ → α` generated by coordinates `k < t`. -/
@[instance_reducible]
private def prefixSigma (α : Type*) [mα : MeasurableSpace α] (t : ℕ) :
    MeasurableSpace (ℕ → α) :=
  ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) mα

private lemma prefixSigma_le (α : Type*) [mα : MeasurableSpace α] (t : ℕ) :
    prefixSigma α t ≤ (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine iSup₂_le fun k _ ↦ ?_
  exact (measurable_pi_apply k).comap_le

private lemma prefixSigma_mono (α : Type*) [mα : MeasurableSpace α] {s t : ℕ} (hst : s ≤ t) :
    prefixSigma α s ≤ prefixSigma α t :=
  iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hst) le_rfl

private lemma measurable_eval_prefixSigma_succ (α : Type*) [mα : MeasurableSpace α] (t : ℕ) :
    Measurable[prefixSigma α (t + 1)] (fun ω : ℕ → α ↦ ω t) := by
  have hle : MeasurableSpace.comap (fun ω : ℕ → α ↦ ω t) mα ≤ prefixSigma α (t + 1) :=
    le_iSup₂_of_le (f := fun k (_ : k < t + 1) ↦ MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) mα)
      t (Nat.lt_succ_self t) le_rfl
  intro s hs
  exact hle _ ⟨s, hs, rfl⟩

private lemma indep_eval_prefixSigma {α : Type*} [Fintype α] [Nonempty α]
    [mα : MeasurableSpace α] (t : ℕ) :
    Indep (mα.comap (fun ω : ℕ → α ↦ ω t)) (prefixSigma α t)
      (Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure α)) := by
  have hind : iIndep (fun k : ℕ ↦ mα.comap (fun ω : ℕ → α ↦ ω k))
      (Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure α)) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformStepMeasure α)
  have hle : ∀ k : ℕ, mα.comap (fun ω : ℕ → α ↦ ω k) ≤
      (inferInstance : MeasurableSpace (ℕ → α)) :=
    fun k ↦ (measurable_pi_apply k).comap_le
  have hdisj : Disjoint ({t} : Set ℕ) {k : ℕ | k < t} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl t
  have h := ProbabilityTheory.indep_iSup_of_disjoint hle hind hdisj
  have h1 : (⨆ k ∈ ({t} : Set ℕ), mα.comap (fun ω : ℕ → α ↦ ω k)) =
      mα.comap (fun ω : ℕ → α ↦ ω t) := by
    simp
  have h2 : (⨆ k ∈ ({k : ℕ | k < t}), mα.comap (fun ω : ℕ → α ↦ ω k)) = prefixSigma α t := rfl
  rwa [h1, h2] at h

private lemma condExp_step_infinitePi {α : Type*} [Fintype α] [Nonempty α]
    [mα : MeasurableSpace α] [DiscreteMeasurableSpace α] {d : ℕ}
    (t : ℕ) {X : (ℕ → α) → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable[prefixSigma α t] X)
    (F : EuclideanSpace ℝ (Fin d) → α → EuclideanSpace ℝ (Fin d))
    (hF_meas : ∀ a : α, Measurable (fun x ↦ F x a))
    {M : ℝ} (hF_bdd : ∀ x a, ‖F x a‖ ≤ M) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure α))[
        fun ω ↦ F (X ω) (ω t) | prefixSigma α t] =ᵐ[
          Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure α)]
      fun ω ↦ ((Fintype.card α : ℝ)⁻¹) • ∑ a : α, F (X ω) a := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure α)
  have hF_joint : Measurable (fun p : EuclideanSpace ℝ (Fin d) × α ↦ F p.1 p.2) :=
    measurable_from_prod_countable_left fun a ↦ hF_meas a
  have hY : Measurable (fun ω : ℕ → α ↦ ω t) := measurable_pi_apply t
  have hind := indep_eval_prefixSigma (α := α) t
  have hint : Integrable (fun ω ↦ F (X ω) (ω t)) μ := by
    have hm : Measurable (fun ω ↦ F (X ω) (ω t)) :=
      hF_joint.comp ((hX.mono (prefixSigma_le α t) le_rfl).prodMk hY)
    refine Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable M ?_
    filter_upwards with ω
    exact hF_bdd _ _
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (prefixSigma_le α t) hX hY hind hF_joint.stronglyMeasurable hint
  have hmap : μ.map (fun ω ↦ ω t) = uniformStepMeasure α :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformStepMeasure α) t
  filter_upwards [hce] with ω hω
  rw [hω, hmap, integral_uniformStepMeasure]

/-! ### Counterexample for Abstract Compressor `Q₁(v, w) = v` (Showing Eq. (4) is Essential) -/

/-- One-dimensional Huber objective `f(w) = huber1(w 0)`. -/
private noncomputable def ceObj (w : EuclideanSpace ℝ (Fin 1)) : ℝ := huber1 (w 0)

private lemma hasGradientAt_ceObj (w : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt ceObj (WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (w 0))) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  have hcomp : HasFDerivAt ceObj
      (clamp1 (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) w :=
    (hasDerivAt_huber1 (w 0)).comp_hasFDerivAt w hproj
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (w 0))) =
      clamp1 (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
    change v 0 * clamp1 (w 0) = clamp1 (w 0) * v 0
    ring
  rwa [hdual]

private lemma gradient_ceObj (w : EuclideanSpace ℝ (Fin 1)) :
    gradient ceObj w = WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (w 0)) :=
  (hasGradientAt_ceObj w).gradient

private lemma differentiable_ceObj : Differentiable ℝ ceObj :=
  fun w ↦ (hasGradientAt_ceObj w).differentiableAt

private lemma lipschitzWith_gradient_ceObj : LipschitzWith 1 (gradient ceObj) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gradient_ceObj, gradient_ceObj]
  simp only [NNReal.coe_one, one_mul]
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (x 0)) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (y 0))‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs]
    have h := abs_clamp1_sub_le (x 0) (y 0)
    nlinarith [abs_nonneg (clamp1 (x 0) - clamp1 (y 0))]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (x 0)) -
    WithLp.toLp 2 (fun _ : Fin 1 ↦ clamp1 (y 0))), norm_nonneg (x - y)]

private noncomputable def ceRound (u : EuclideanSpace ℝ (Fin 1)) (k : Fin 20) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ if ((k : ℕ) : ℝ) < 10 * (1 + u 0) then 1 else -1)

private noncomputable def ceWeight : ℕ → (ℕ → Fin 20) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => WithLp.toLp 2 (fun _ ↦ 1)
  | t + 1, ω => ceRound (ceWeight t ω - (1 / 10 : ℝ) • gradient ceObj (ceWeight t ω)) (ω t)

private lemma ceWeight_bool (t : ℕ) (ω : ℕ → Fin 20) : IsBooleanVec (ceWeight t ω) := by
  rw [isBooleanVec_iff]
  intro i
  fin_cases i
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    simp only [ceWeight, ceRound]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma ceWeight_measurable (t : ℕ) :
    Measurable[prefixSigma (Fin 20) t] (ceWeight t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable[prefixSigma (Fin 20) (t + 1)] (ceWeight t) :=
      ih.mono (prefixSigma_mono _ (Nat.le_succ t)) le_rfl
    have hgrad : Measurable[prefixSigma (Fin 20) (t + 1)] (fun ω ↦ gradient ceObj (ceWeight t ω)) :=
      lipschitzWith_gradient_ceObj.continuous.measurable.comp hprev
    have hu : Measurable[prefixSigma (Fin 20) (t + 1)]
        (fun ω ↦ ceWeight t ω - (1 / 10 : ℝ) • gradient ceObj (ceWeight t ω)) :=
      hprev.sub (hgrad.const_smul (1 / 10 : ℝ))
    have heval : Measurable[prefixSigma (Fin 20) (t + 1)] (fun ω : ℕ → Fin 20 ↦ ω t) :=
      measurable_eval_prefixSigma_succ (Fin 20) t
    have hround : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Fin 20 ↦ ceRound p.1 p.2) := by
      refine measurable_from_prod_countable_left fun k ↦ ?_
      dsimp only [ceRound]
      refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ ?_)
      have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ 10 * (1 + u 0)) :=
        measurable_const.mul (measurable_const.add (EuclideanSpace.proj 0).continuous.measurable)
      exact Measurable.ite (measurableSet_lt measurable_const hcoord) measurable_const
        measurable_const
    exact hround.comp (hu.prodMk heval)

private lemma ceRound_avg_of_pm_nine_tenths {r : ℝ} (hr : r = 9 / 10 ∨ r = -9 / 10) :
    ((20 : ℝ)⁻¹) * ∑ k : Fin 20,
      (if ((k : ℕ) : ℝ) < 10 * (1 + r) then (1 : ℝ) else -1) = r := by
  rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_succ]

/-- Sharpness counterexample showing that the specific Boolean Logic quantizer `boolQuantizer`
(`eq:quantizers`, `main.tex:215`) is mathematically essential in Lemma 3.2 and Theorem 3.1:
for the abstract identity compressor `Q₁(v, w) = v` (which satisfies universal Assumption A.4 with
`δ = 0`), on the `1`-smooth Huber objective in dimension `d = 1` with `η = 1/10, κ = 1, σ = 1,
T = 100`, all of Assumptions A.1–A.6 hold, yet BOTH Lemma 3.2 (`19/100 > 1/10`) and the
`r_d = d κ / 2` bound of Theorem 3.1 (`1 > 4/5`) fail strictly. -/
theorem counterexample_abstract_compressor_lemma32_and_thm31 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (𝓕 : ℕ → MeasurableSpace Ω)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (w e g : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      let f_star : ℝ := 0
      let L : ℝ≥0 := 1
      let η : ℝ := 1 / 10
      let σ : ℝ := 1
      let δ : ℝ := 0
      let κ : ℝ := 1
      let T : ℕ := 100
      (∀ t, 𝓕 t ≤ ‹MeasurableSpace Ω›) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (w t)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (e t)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (g t)) ∧
      (∀ x, f_star ≤ f x) ∧
      Differentiable ℝ f ∧
      LipschitzWith L (gradient f) ∧
      (∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω)) ∧
      (∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
      (∀ v x, ‖Q₁ v x - v‖ ^ 2 ≤ δ * ‖v‖ ^ 2) ∧
      (∀ t, e (t + 1) =ᵐ[μ] fun ω ↦ accumulator η e g t ω - quantizedUpdate Q₁ η e g w t ω) ∧
      (e 0 =ᵐ[μ] 0) ∧
      (∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω)) ∧
      (∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ) ∧
      (∀ t, μ[w (t + 1) | 𝓕 t] =ᵐ[μ] preQuantWeight Q₁ η e g w t) ∧
      (∀ t, η * (1 : ℝ) * κ < ∫ ω, ‖quantError Q₁ η e g w t ω‖ ^ 2 ∂μ) ∧
      (2 * (f (WithLp.toLp 2 (fun _ ↦ 1)) - f_star) / ((T : ℝ) * η) +
        2 * (L : ℝ) * σ ^ 2 * η +
        4 * (L : ℝ) ^ 2 * σ ^ 2 * (δ / (1 - δ) ^ 2) * η ^ 2 +
        (L : ℝ) * ((1 : ℝ) * κ / 2) <
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ) := by
  let μ : Measure (ℕ → Fin 20) := Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure (Fin 20))
  let 𝓕 : ℕ → MeasurableSpace (ℕ → Fin 20) := prefixSigma (Fin 20)
  let Q₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun v _ ↦ v
  let w := ceWeight
  let e : ℕ → (ℕ → Fin 20) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let g : ℕ → (ℕ → Fin 20) → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ gradient ceObj (w t ω)
  refine ⟨ℕ → Fin 20, inferInstance, μ, inferInstance, 𝓕, ceObj, Q₁, w, e, g, ?_⟩
  have hgrad_eq : ∀ t ω, g t ω = w t ω := fun t ω ↦ by
    ext i
    fin_cases i
    change (gradient ceObj (w t ω)) 0 = (w t ω) 0
    rw [gradient_ceObj]
    rcases (ceWeight_bool t ω).coord 0 with h1 | h1
    · change clamp1 (w t ω 0) = w t ω 0
      rw [h1, clamp1_eq_of_abs_le_one (by norm_num)]
    · change clamp1 (w t ω 0) = w t ω 0
      rw [h1, clamp1_eq_of_abs_le_one (by norm_num)]
  have hgrad_norm_sq : ∀ t ω, ‖gradient ceObj (w t ω)‖ ^ 2 = 1 := fun t ω ↦ by
    have h := hgrad_eq t ω
    dsimp only [g] at h
    rw [h, (ceWeight_bool t ω).norm_sq_eq]
    norm_num
  have hu_eq : ∀ t ω, preQuantWeight Q₁ (1 / 10) e g w t ω = (9 / 10 : ℝ) • w t ω := fun t ω ↦ by
    rw [preQuantWeight_eq, quantizedUpdate_eq, accumulator_eq]
    dsimp only [Q₁, e]
    rw [add_zero, hgrad_eq t ω]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (w t) :=
    fun t ↦ (ceWeight_measurable t).stronglyMeasurable
  have hg_meas : ∀ t, StronglyMeasurable[𝓕 t] (g t) :=
    fun t ↦ lipschitzWith_gradient_ceObj.continuous.comp_stronglyMeasurable (hw_meas t)
  have hA6 : ∀ t, μ[w (t + 1) | 𝓕 t] =ᵐ[μ] preQuantWeight Q₁ (1 / 10) e g w t := fun t ↦ by
    have hu_meas : Measurable[𝓕 t] (preQuantWeight Q₁ (1 / 10) e g w t) := by
      have heq : preQuantWeight Q₁ (1 / 10) e g w t = fun ω ↦ (9 / 10 : ℝ) • w t ω :=
        funext (hu_eq t)
      rw [heq]
      exact (ceWeight_measurable t).const_smul (9 / 10 : ℝ)
    have hce := condExp_step_infinitePi (α := Fin 20) t hu_meas ceRound
      (fun k ↦ by
        refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦ ?_)
        have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ 10 * (1 + u 0)) :=
          measurable_const.mul (measurable_const.add (EuclideanSpace.proj 0).continuous.measurable)
        exact Measurable.ite (measurableSet_lt measurable_const hcoord) measurable_const
          measurable_const)
      (M := 1) (fun u k ↦ by
        have hsq : ‖ceRound u k‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_one, ceRound, Real.norm_eq_abs]
          split_ifs <;> norm_num
        nlinarith [norm_nonneg (ceRound u k)])
    have hw_step : (fun ω ↦ ceRound (preQuantWeight Q₁ (1 / 10) e g w t ω) (ω t)) = w (t + 1) := by
      ext ω i
      have h1 : preQuantWeight Q₁ (1 / 10) e g w t ω =
          ceWeight t ω - (1 / 10 : ℝ) • gradient ceObj (ceWeight t ω) := by
        rw [preQuantWeight_eq, quantizedUpdate_eq, accumulator_eq]
        simp [Q₁, e, g, w]
      rw [h1]
      rfl
    rw [hw_step] at hce
    filter_upwards [hce] with ω hω
    rw [hω]
    ext i
    fin_cases i
    change ((20 : ℝ)⁻¹) * (∑ a : Fin 20, ceRound (preQuantWeight Q₁ (1 / 10) e g w t ω) a) 0 =
      (preQuantWeight Q₁ (1 / 10) e g w t ω) 0
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hur : preQuantWeight Q₁ (1 / 10) e g w t ω 0 = 9 / 10 ∨
        preQuantWeight Q₁ (1 / 10) e g w t ω 0 = -9 / 10 := by
      rw [hu_eq t ω, PiLp.smul_apply, smul_eq_mul]
      rcases (ceWeight_bool t ω).coord 0 with h1 | h1 <;> [left; right] <;> linarith
    simpa [ceRound] using ceRound_avg_of_pm_nine_tenths hur
  refine ⟨prefixSigma_le (Fin 20), hw_meas, fun _ ↦ stronglyMeasurable_const, hg_meas,
    fun x ↦ huber1_nonneg (x 0), differentiable_ceObj, lipschitzWith_gradient_ceObj, ?_, ?_, ?_,
    ?_, Filter.EventuallyEq.rfl, fun t ↦ Filter.Eventually.of_forall (ceWeight_bool t), ?_, hA6,
    ?_, ?_⟩
  · intro t
    have hg_int : Integrable (g t) μ := by
      refine Integrable.of_bound
        ((hg_meas t).mono (prefixSigma_le _ t)).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      have hsq : ‖g t ω‖ ^ 2 = 1 := hgrad_norm_sq t ω
      nlinarith [norm_nonneg (g t ω)]
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (prefixSigma_le _ t) (hg_meas t) hg_int)
  · intro t
    have h1 : (fun ω ↦ ‖g t ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext (hgrad_norm_sq t)
    rw [h1]
    simp
  · intro v x
    simp [Q₁]
  · intro t
    filter_upwards with ω
    rw [quantizedUpdate_eq]
    simp [Q₁, e]
  · intro t
    filter_upwards with ω i
    fin_cases i
    change |accumulator (1 / 10) e g t ω 0| ≤ 1 / 10 * 1
    rw [accumulator_eq]
    dsimp only [e]
    rw [add_zero, hgrad_eq t ω, PiLp.smul_apply, smul_eq_mul, abs_mul,
      (ceWeight_bool t ω).abs_eq_one 0]
    norm_num
  · intro t
    have hcross : ∫ ω, ⟪preQuantWeight Q₁ (1 / 10) e g w t ω, w (t + 1) ω⟫ ∂μ =
        ∫ ω, ⟪preQuantWeight Q₁ (1 / 10) e g w t ω, preQuantWeight Q₁ (1 / 10) e g w t ω⟫ ∂μ := by
      have hu_meas : StronglyMeasurable[𝓕 t] (preQuantWeight Q₁ (1 / 10) e g w t) := by
        have heq : preQuantWeight Q₁ (1 / 10) e g w t = fun ω ↦ (9 / 10 : ℝ) • w t ω :=
          funext (hu_eq t)
        rw [heq]
        exact (hw_meas t).const_smul (9 / 10 : ℝ)
      have hu_m0 : AEStronglyMeasurable (preQuantWeight Q₁ (1 / 10) e g w t) μ :=
        (hu_meas.mono (prefixSigma_le _ t)).aestronglyMeasurable
      have hu_bdd : ∀ᵐ ω ∂μ, ‖preQuantWeight Q₁ (1 / 10) e g w t ω‖ ≤ 1 := by
        filter_upwards with ω
        rw [hu_eq t ω, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 : ‖w t ω‖ = 1 := by
          have hsq : ‖w t ω‖ ^ 2 = 1 := by simpa using (ceWeight_bool t ω).norm_sq_eq
          nlinarith [norm_nonneg (w t ω)]
        rw [h1]; norm_num
      have hw_next_bdd : ∀ᵐ ω ∂μ, ‖w (t + 1) ω‖ ≤ 1 := by
        filter_upwards with ω
        have hsq : ‖w (t + 1) ω‖ ^ 2 = 1 := by simpa using (ceWeight_bool (t + 1) ω).norm_sq_eq
        nlinarith [norm_nonneg (w (t + 1) ω)]
      exact integral_inner_eq_of_condExp_eq (prefixSigma_le _ t) hu_meas hu_bdd
        ((hw_meas (t + 1)).mono (prefixSigma_le _ (t + 1))).aestronglyMeasurable hw_next_bdd
        hu_m0 hu_bdd (hA6 t)
    have hu_sq : ∀ ω, ‖preQuantWeight Q₁ (1 / 10) e g w t ω‖ ^ 2 = 81 / 100 := fun ω ↦ by
      rw [hu_eq t ω, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      have hsq : ‖w t ω‖ ^ 2 = 1 := by simpa using (ceWeight_bool t ω).norm_sq_eq
      rw [hsq]; norm_num
    have hexpand : (fun ω ↦ ‖quantError Q₁ (1 / 10) e g w t ω‖ ^ 2) =
        fun ω ↦ (181 / 100 : ℝ) - 2 * ⟪preQuantWeight Q₁ (1 / 10) e g w t ω, w (t + 1) ω⟫ := by
      ext ω
      rw [quantError_eq, norm_sub_sq_real, real_inner_comm, hu_sq ω]
      have hsq : ‖w (t + 1) ω‖ ^ 2 = 1 := by simpa using (ceWeight_bool (t + 1) ω).norm_sq_eq
      rw [hsq]; ring
    have hcross_int : Integrable
        (fun ω ↦ ⟪preQuantWeight Q₁ (1 / 10) e g w t ω, w (t + 1) ω⟫) μ := by
      have hu_m0 : AEStronglyMeasurable (preQuantWeight Q₁ (1 / 10) e g w t) μ := by
        have heq : preQuantWeight Q₁ (1 / 10) e g w t = fun ω ↦ (9 / 10 : ℝ) • w t ω :=
          funext (hu_eq t)
        rw [heq]
        exact (((hw_meas t).const_smul (9 / 10 : ℝ)).mono (prefixSigma_le _ t)).aestronglyMeasurable
      refine Integrable.of_bound
        (hu_m0.inner ((hw_meas (t + 1)).mono (prefixSigma_le _ (t + 1))).aestronglyMeasurable) 1 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      have h1 : ‖preQuantWeight Q₁ (1 / 10) e g w t ω‖ ≤ 1 := by
        have := hu_sq ω; nlinarith [norm_nonneg (preQuantWeight Q₁ (1 / 10) e g w t ω)]
      have h2 : ‖w (t + 1) ω‖ ≤ 1 := by
        have hsq : ‖w (t + 1) ω‖ ^ 2 = 1 := by simpa using (ceWeight_bool (t + 1) ω).norm_sq_eq
        nlinarith [norm_nonneg (w (t + 1) ω)]
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (w (t + 1) ω)])
    rw [hexpand, integral_sub (integrable_const _) (hcross_int.const_mul 2), integral_const_mul,
      hcross]
    have hself : (fun ω ↦ ⟪preQuantWeight Q₁ (1 / 10) e g w t ω,
        preQuantWeight Q₁ (1 / 10) e g w t ω⟫) = fun _ ↦ (81 / 100 : ℝ) := by
      ext ω
      rw [real_inner_self_eq_norm_sq, hu_sq ω]
    rw [hself]
    simp only [integral_const, probReal_univ, one_smul]
    norm_num
  · have hsum : (1 / ((100 : ℕ) : ℝ)) * ∑ t ∈ Finset.range 100,
        ∫ ω, ‖gradient ceObj (w t ω)‖ ^ 2 ∂μ = 1 := by
      have hterm : ∀ t, ∫ ω, ‖gradient ceObj (w t ω)‖ ^ 2 ∂μ = 1 := fun t ↦ by
        have h1 : (fun ω ↦ ‖gradient ceObj (w t ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
          funext (hgrad_norm_sq t)
        rw [h1]; simp
      simp [hterm]
    rw [hsum]
    have hf0 : ceObj (WithLp.toLp 2 (fun _ ↦ 1)) = 1 / 2 := by
      unfold ceObj huber1; norm_num
    rw [hf0]
    norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (`d = 2`, `δ = 1/5`, `e_1, e_2 ≠ 0`)
-/

/-- Two-dimensional smooth Huber objective `f(w) = huber1(w 0) + (1 / 4) * huber1(w 1)`. -/
private noncomputable def witnessObj (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  huber1 (w 0) + (1 / 4 : ℝ) * huber1 (w 1)

private lemma hasGradientAt_witnessObj (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessObj
      (WithLp.toLp 2 ![clamp1 (w 0), (1 / 4 : ℝ) * clamp1 (w 1)]) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hproj1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have h0 := (hasDerivAt_huber1 (w 0)).comp_hasFDerivAt w hproj0
  have h1 := ((hasDerivAt_huber1 (w 1)).comp_hasFDerivAt w hproj1).const_mul (1 / 4 : ℝ)
  have hadd : HasFDerivAt witnessObj
      (clamp1 (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (1 / 4 : ℝ) • (clamp1 (w 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) w :=
    h0.add h1
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![clamp1 (w 0), (1 / 4 : ℝ) * clamp1 (w 1)]) =
      clamp1 (w 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      (1 / 4 : ℝ) • (clamp1 (w 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    change v 0 * clamp1 (w 0) + v 1 * ((1 / 4 : ℝ) * clamp1 (w 1)) =
      clamp1 (w 0) * v 0 + (1 / 4 : ℝ) * (clamp1 (w 1) * v 1)
    ring
  rwa [hdual]

private lemma gradient_witnessObj (w : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObj w = WithLp.toLp 2 ![clamp1 (w 0), (1 / 4 : ℝ) * clamp1 (w 1)] :=
  (hasGradientAt_witnessObj w).gradient

private lemma differentiable_witnessObj : Differentiable ℝ witnessObj :=
  fun w ↦ (hasGradientAt_witnessObj w).differentiableAt

private lemma lipschitzWith_gradient_witnessObj : LipschitzWith 1 (gradient witnessObj) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, gradient_witnessObj, gradient_witnessObj]
  simp only [NNReal.coe_one, one_mul]
  have hsq : ‖WithLp.toLp 2 ![clamp1 (x 0), (1 / 4 : ℝ) * clamp1 (x 1)] -
      WithLp.toLp 2 ![clamp1 (y 0), (1 / 4 : ℝ) * clamp1 (y 1)]‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs]
    have h0 := abs_clamp1_sub_le (x 0) (y 0)
    have h1 := abs_clamp1_sub_le (x 1) (y 1)
    have hsq0 : |clamp1 (x 0) - clamp1 (y 0)| ^ 2 ≤ |x 0 - y 0| ^ 2 := by
      nlinarith [abs_nonneg (clamp1 (x 0) - clamp1 (y 0))]
    have hsq1 : |(1 / 4 : ℝ) * clamp1 (x 1) - (1 / 4 : ℝ) * clamp1 (y 1)| ^ 2 ≤
        |x 1 - y 1| ^ 2 := by
      have hfac : |(1 / 4 : ℝ) * clamp1 (x 1) - (1 / 4 : ℝ) * clamp1 (y 1)| =
          (1 / 4 : ℝ) * |clamp1 (x 1) - clamp1 (y 1)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      rw [hfac]
      nlinarith [abs_nonneg (clamp1 (x 1) - clamp1 (y 1)), abs_nonneg (x 1 - y 1)]
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ![clamp1 (x 0), (1 / 4 : ℝ) * clamp1 (x 1)] -
    WithLp.toLp 2 ![clamp1 (y 0), (1 / 4 : ℝ) * clamp1 (y 1)]), norm_nonneg (x - y)]

private abbrev WitnessStep := Fin 16 × Fin 16

private noncomputable def witnessRoundCoord (r : ℝ) (k : Fin 16) : ℝ :=
  if ((k : ℕ) : ℝ) < 8 * (1 + r) then 1 else -1

private noncomputable def witnessRound (u : EuclideanSpace ℝ (Fin 2)) (s : WitnessStep) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![witnessRoundCoord (u 0) s.1, witnessRoundCoord (u 1) s.2]

private lemma witnessRoundCoord_avg {r : ℝ}
    (hr : r = -1 ∨ r = -1 / 2 ∨ r = -1 / 8 ∨ r = 1 / 8 ∨ r = 1 / 2 ∨ r = 1) :
    ((16 : ℝ)⁻¹) * ∑ k : Fin 16, witnessRoundCoord r k = r := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [witnessRoundCoord, Fin.sum_univ_succ]

private lemma witnessRound_avg {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = -1 ∨ u 0 = -1 / 2 ∨ u 0 = -1 / 8 ∨ u 0 = 1 / 8 ∨ u 0 = 1 / 2 ∨ u 0 = 1)
    (hu1 : u 1 = -1 ∨ u 1 = -1 / 2 ∨ u 1 = -1 / 8 ∨ u 1 = 1 / 8 ∨ u 1 = 1 / 2 ∨ u 1 = 1) :
    ((Fintype.card WitnessStep : ℝ)⁻¹) • ∑ s : WitnessStep, witnessRound u s = u := by
  have hcard : (Fintype.card WitnessStep : ℝ) = 16 * 16 := by
    simp [WitnessStep]; norm_num
  rw [hcard]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    have hsum : ∑ s : WitnessStep, (witnessRound u s) 0 =
        16 * ∑ k : Fin 16, witnessRoundCoord (u 0) k := by
      simp only [witnessRound, Matrix.cons_val_zero]
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const, Finset.mul_sum]
    rw [hsum]
    have havg := witnessRoundCoord_avg hu0
    linarith [show ((16 : ℝ) * 16)⁻¹ * (16 * ∑ k : Fin 16, witnessRoundCoord (u 0) k) =
      (16 : ℝ)⁻¹ * ∑ k : Fin 16, witnessRoundCoord (u 0) k by ring]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply]
    have hsum : ∑ s : WitnessStep, (witnessRound u s) 1 =
        16 * ∑ k : Fin 16, witnessRoundCoord (u 1) k := by
      simp only [witnessRound, Matrix.cons_val_one]
      rw [Fintype.sum_prod_type_right]
      simp [Finset.sum_const, Finset.mul_sum]
    rw [hsum]
    have havg := witnessRoundCoord_avg hu1
    linarith [show ((16 : ℝ) * 16)⁻¹ * (16 * ∑ k : Fin 16, witnessRoundCoord (u 1) k) =
      (16 : ℝ)⁻¹ * ∑ k : Fin 16, witnessRoundCoord (u 1) k by ring]

private noncomputable def witnessState :
    ℕ → (ℕ → WitnessStep) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (WithLp.toLp 2 ![1, 1], 0)
  | t + 1, ω =>
    let p := witnessState t ω
    let m := (3 / 2 : ℝ) • gradient witnessObj p.1 + p.2
    let Δ := boolQuantizer m p.1
    (witnessRound (p.1 - Δ) (ω t), m - Δ)

private noncomputable def witnessW (t : ℕ) (ω : ℕ → WitnessStep) : EuclideanSpace ℝ (Fin 2) :=
  (witnessState t ω).1

private noncomputable def witnessE (t : ℕ) (ω : ℕ → WitnessStep) : EuclideanSpace ℝ (Fin 2) :=
  (witnessState t ω).2

private noncomputable def witnessG (t : ℕ) (ω : ℕ → WitnessStep) : EuclideanSpace ℝ (Fin 2) :=
  gradient witnessObj (witnessW t ω)

private lemma witnessState_invariant (t : ℕ) (ω : ℕ → WitnessStep) :
    IsBooleanVec (witnessW t ω) ∧
    witnessE t ω 0 = 0 ∧
    witnessE t ω 1 = ((t % 3 : ℕ) : ℝ) * (3 / 8 : ℝ) * witnessW t ω 1 := by
  induction t with
  | zero =>
    refine ⟨?_, by simp [witnessE, witnessState], by simp [witnessE, witnessState]⟩
    rw [isBooleanVec_iff]
    intro i
    fin_cases i
    · exact Or.inl (by simp [witnessW, witnessState])
    · exact Or.inl (by simp [witnessW, witnessState])
  | succ t ih =>
    rcases ih with ⟨hwb, he0, he1⟩
    have hw0 : witnessW t ω 0 = 1 ∨ witnessW t ω 0 = -1 := hwb.coord 0
    have hw1 : witnessW t ω 1 = 1 ∨ witnessW t ω 1 = -1 := hwb.coord 1
    have hg0 : gradient witnessObj (witnessW t ω) 0 = witnessW t ω 0 := by
      rw [gradient_witnessObj]
      simp only [Matrix.cons_val_zero]
      rcases hw0 with h | h <;> rw [h, clamp1_eq_of_abs_le_one (by norm_num)]
    have hg1 : gradient witnessObj (witnessW t ω) 1 = (1 / 4 : ℝ) * witnessW t ω 1 := by
      rw [gradient_witnessObj]
      change (1 / 4 : ℝ) * clamp1 (witnessW t ω 1) = (1 / 4 : ℝ) * witnessW t ω 1
      rcases hw1 with h | h <;> rw [h, clamp1_eq_of_abs_le_one (by norm_num)]
    set m := (3 / 2 : ℝ) • gradient witnessObj (witnessW t ω) + witnessE t ω
    have hstep_w : witnessW (t + 1) ω =
        witnessRound (witnessW t ω - boolQuantizer m (witnessW t ω)) (ω t) := rfl
    have hstep_e : witnessE (t + 1) ω = m - boolQuantizer m (witnessW t ω) := rfl
    have hm0 : m 0 = (3 / 2 : ℝ) * witnessW t ω 0 := by
      simp [m, hg0, he0]
    have hm1 : m 1 = (((t % 3 : ℕ) : ℝ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1 := by
      simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hg1, he1]
      ring
    have hq0 : boolQuantizerCoord (m 0) (witnessW t ω 0) = m 0 := by
      refine boolQuantizerCoord_eq_self_of_one_lt_mul hw0 ?_
      rw [hm0]
      rcases hw0 with h | h <;> rw [h] <;> norm_num
    have hwb_next : IsBooleanVec (witnessW (t + 1) ω) := by
      rw [isBooleanVec_iff, hstep_w]
      intro i
      fin_cases i
      · change witnessRoundCoord _ (ω t).1 = 1 ∨ witnessRoundCoord _ (ω t).1 = -1
        unfold witnessRoundCoord
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · change witnessRoundCoord _ (ω t).2 = 1 ∨ witnessRoundCoord _ (ω t).2 = -1
        unfold witnessRoundCoord
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have he0_next : witnessE (t + 1) ω 0 = 0 := by
      rw [hstep_e, PiLp.sub_apply, boolQuantizer_apply, hq0, sub_self]
    refine ⟨hwb_next, he0_next, ?_⟩
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hmod_succ : (t + 1) % 3 = 1 := by omega
      have hq1 : boolQuantizerCoord (m 1) (witnessW t ω 1) = 0 := by
        refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
        rw [hm1, h0]
        rcases hw1 with h | h <;> rw [h] <;> norm_num
      have hu1 : (witnessW t ω - boolQuantizer m (witnessW t ω)) 1 = witnessW t ω 1 := by
        rw [PiLp.sub_apply, boolQuantizer_apply, hq1, sub_zero]
      have hw1_next : witnessW (t + 1) ω 1 = witnessW t ω 1 := by
        rw [hstep_w]
        change witnessRoundCoord ((witnessW t ω - boolQuantizer m (witnessW t ω)) 1) (ω t).2 =
          witnessW t ω 1
        rw [hu1]
        unfold witnessRoundCoord
        have hk : (((ω t).2 : ℕ) : ℝ) < 16 := by exact_mod_cast (ω t).2.isLt
        have hk0 : (0 : ℝ) ≤ (((ω t).2 : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases hw1 with h | h <;> rw [h]
        · rw [ite_eq_left (by linarith)]
        · rw [ite_eq_right (by linarith)]
      rw [hmod_succ, hw1_next, hstep_e, PiLp.sub_apply, boolQuantizer_apply, hq1, sub_zero,
        hm1, h0]
      norm_num
    · have hmod_succ : (t + 1) % 3 = 2 := by omega
      have hq1 : boolQuantizerCoord (m 1) (witnessW t ω 1) = 0 := by
        refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
        rw [hm1, h1]
        rcases hw1 with h | h <;> rw [h] <;> norm_num
      have hu1 : (witnessW t ω - boolQuantizer m (witnessW t ω)) 1 = witnessW t ω 1 := by
        rw [PiLp.sub_apply, boolQuantizer_apply, hq1, sub_zero]
      have hw1_next : witnessW (t + 1) ω 1 = witnessW t ω 1 := by
        rw [hstep_w]
        change witnessRoundCoord ((witnessW t ω - boolQuantizer m (witnessW t ω)) 1) (ω t).2 =
          witnessW t ω 1
        rw [hu1]
        unfold witnessRoundCoord
        have hk : (((ω t).2 : ℕ) : ℝ) < 16 := by exact_mod_cast (ω t).2.isLt
        have hk0 : (0 : ℝ) ≤ (((ω t).2 : ℕ) : ℝ) := Nat.cast_nonneg _
        rcases hw1 with h | h <;> rw [h]
        · rw [ite_eq_left (by linarith)]
        · rw [ite_eq_right (by linarith)]
      rw [hmod_succ, hw1_next, hstep_e, PiLp.sub_apply, boolQuantizer_apply, hq1, sub_zero,
        hm1, h1]
      norm_num
    · have hmod_succ : (t + 1) % 3 = 0 := by omega
      have hq1 : boolQuantizerCoord (m 1) (witnessW t ω 1) = m 1 := by
        refine boolQuantizerCoord_eq_self_of_one_lt_mul hw1 ?_
        rw [hm1, h2]
        rcases hw1 with h | h <;> rw [h] <;> norm_num
      rw [hmod_succ, hstep_e, PiLp.sub_apply, boolQuantizer_apply, hq1, sub_self]
      norm_num

private lemma witnessRound_measurable_left (s : WitnessStep) :
    Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ witnessRound u s) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
  fin_cases i
  · change Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ witnessRoundCoord (u 0) s.1)
    unfold witnessRoundCoord
    have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ 8 * (1 + u 0)) :=
      measurable_const.mul (measurable_const.add (EuclideanSpace.proj 0).continuous.measurable)
    exact Measurable.ite (measurableSet_lt measurable_const hcoord) measurable_const
      measurable_const
  · change Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ witnessRoundCoord (u 1) s.2)
    unfold witnessRoundCoord
    have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ 8 * (1 + u 1)) :=
      measurable_const.mul (measurable_const.add (EuclideanSpace.proj 1).continuous.measurable)
    exact Measurable.ite (measurableSet_lt measurable_const hcoord) measurable_const
      measurable_const

private lemma witnessState_measurable (t : ℕ) :
    Measurable[prefixSigma WitnessStep t] (witnessState t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable[prefixSigma WitnessStep (t + 1)] (witnessState t) :=
      ih.mono (prefixSigma_mono _ (Nat.le_succ t)) le_rfl
    have hw_m : Measurable[prefixSigma WitnessStep (t + 1)] (fun ω ↦ (witnessState t ω).1) :=
      measurable_fst.comp hprev
    have he_m : Measurable[prefixSigma WitnessStep (t + 1)] (fun ω ↦ (witnessState t ω).2) :=
      measurable_snd.comp hprev
    have hg_m : Measurable[prefixSigma WitnessStep (t + 1)]
        (fun ω ↦ gradient witnessObj (witnessState t ω).1) :=
      lipschitzWith_gradient_witnessObj.continuous.measurable.comp hw_m
    have hm_m : Measurable[prefixSigma WitnessStep (t + 1)]
        (fun ω ↦ (3 / 2 : ℝ) • gradient witnessObj (witnessState t ω).1 + (witnessState t ω).2) :=
      (hg_m.const_smul (3 / 2 : ℝ)).add he_m
    have hΔ_m : Measurable[prefixSigma WitnessStep (t + 1)]
        (fun ω ↦ boolQuantizer
          ((3 / 2 : ℝ) • gradient witnessObj (witnessState t ω).1 + (witnessState t ω).2)
          (witnessState t ω).1) :=
      measurable_boolQuantizer.comp (hm_m.prodMk hw_m)
    have hu_m : Measurable[prefixSigma WitnessStep (t + 1)]
        (fun ω ↦ (witnessState t ω).1 - boolQuantizer
          ((3 / 2 : ℝ) • gradient witnessObj (witnessState t ω).1 + (witnessState t ω).2)
          (witnessState t ω).1) :=
      hw_m.sub hΔ_m
    have heval : Measurable[prefixSigma WitnessStep (t + 1)] (fun ω : ℕ → WitnessStep ↦ ω t) :=
      measurable_eval_prefixSigma_succ WitnessStep t
    have hround_joint :
        Measurable (fun p : EuclideanSpace ℝ (Fin 2) × WitnessStep ↦ witnessRound p.1 p.2) :=
      measurable_from_prod_countable_left witnessRound_measurable_left
    exact (hround_joint.comp (hu_m.prodMk heval)).prodMk (hm_m.sub hΔ_m)

/-- **Unconditional non-degenerate joint-hypothesis witness** for Lemma 3.1, Lemma 3.2, and
Theorem 3.1 (`boolean_logic_convergence`, `error_second_moment_le`, `quantError_second_moment_le`):
in dimension `d = 2` on the infinite-product probability space `ℕ → Fin 16 × Fin 16` with
smooth objective `f(w) = huber1(w 0) + (1/4) huber1(w 1)`, `L = 1`, `η = 3/2`, `σ = 2`,
`δ = 1/5`, `κ = 1`, all hypotheses hold simultaneously with:
- strictly positive gradient norm `‖∇ f(w_t)‖^2 = 17/16 > 0`,
- genuinely nonzero residual error feedback `e_1 ≠ 0` and `e_2 ≠ 0`,
- genuinely stochastic transitions `∃ ω₁ ω₂, w_1 ω₁ ≠ w_1 ω₂`,
and Lemma 3.1, Lemma 3.2, and Theorem 3.1 apply directly. -/
theorem theorem31_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (𝓕 : ℕ → MeasurableSpace Ω)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (w₀ : EuclideanSpace ℝ (Fin 2))
      (w e g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      let f_star : ℝ := 0
      let L : ℝ≥0 := 1
      let η : ℝ := 3 / 2
      let σ : ℝ := 2
      let δ : ℝ := 1 / 5
      let κ : ℝ := 1
      (∀ t, 𝓕 t ≤ ‹MeasurableSpace Ω›) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (w t)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (e t)) ∧
      (∀ t, StronglyMeasurable[𝓕 t] (g t)) ∧
      (w 0 =ᵐ[μ] fun _ ↦ w₀) ∧
      (e 0 =ᵐ[μ] 0) ∧
      (∀ t, e (t + 1) =ᵐ[μ] fun ω ↦
        accumulator η e g t ω - quantizedUpdate boolQuantizer η e g w t ω) ∧
      (∀ t, ∀ᵐ ω ∂μ, IsBooleanVec (w t ω)) ∧
      (∀ x, f_star ≤ f x) ∧
      Differentiable ℝ f ∧
      LipschitzWith L (gradient f) ∧
      (∀ t, μ[g t | 𝓕 t] =ᵐ[μ] fun ω ↦ gradient f (w t ω)) ∧
      (∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
      (∀ t, ∀ᵐ ω ∂μ,
        ‖quantizedUpdate boolQuantizer η e g w t ω - accumulator η e g t ω‖ ^ 2 ≤
          δ * ‖accumulator η e g t ω‖ ^ 2) ∧
      (∀ t, ∀ᵐ ω ∂μ, ∀ i, |accumulator η e g t ω i| ≤ η * κ) ∧
      (∀ t, μ[w (t + 1) | 𝓕 t] =ᵐ[μ] preQuantWeight boolQuantizer η e g w t) ∧
      (∀ t ω, ‖gradient f (w t ω)‖ ^ 2 = 17 / 16) ∧
      (∀ ω, e 1 ω ≠ 0 ∧ e 2 ω ≠ 0) ∧
      (∃ ω₁ ω₂ : Ω, w 1 ω₁ ≠ w 1 ω₂) := by
  let μ : Measure (ℕ → WitnessStep) :=
    Measure.infinitePi (fun _ : ℕ ↦ uniformStepMeasure WitnessStep)
  let 𝓕 : ℕ → MeasurableSpace (ℕ → WitnessStep) := prefixSigma WitnessStep
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  refine ⟨ℕ → WitnessStep, inferInstance, μ, inferInstance, 𝓕, witnessObj, w₀,
    witnessW, witnessE, witnessG, ?_⟩
  have hw_meas : ∀ t, StronglyMeasurable[𝓕 t] (witnessW t) := fun t ↦
    (measurable_fst.comp (witnessState_measurable t)).stronglyMeasurable
  have he_meas : ∀ t, StronglyMeasurable[𝓕 t] (witnessE t) := fun t ↦
    (measurable_snd.comp (witnessState_measurable t)).stronglyMeasurable
  have hg_meas : ∀ t, StronglyMeasurable[𝓕 t] (witnessG t) := fun t ↦
    lipschitzWith_gradient_witnessObj.continuous.comp_stronglyMeasurable (hw_meas t)
  have hgrad_coords : ∀ t ω,
      gradient witnessObj (witnessW t ω) 0 = witnessW t ω 0 ∧
      gradient witnessObj (witnessW t ω) 1 = (1 / 4 : ℝ) * witnessW t ω 1 := fun t ω ↦ by
    have hwb := (witnessState_invariant t ω).1
    constructor
    · rw [gradient_witnessObj]
      change clamp1 (witnessW t ω 0) = witnessW t ω 0
      rcases hwb.coord 0 with h | h <;> rw [h, clamp1_eq_of_abs_le_one (by norm_num)]
    · rw [gradient_witnessObj]
      change (1 / 4 : ℝ) * clamp1 (witnessW t ω 1) = (1 / 4 : ℝ) * witnessW t ω 1
      rcases hwb.coord 1 with h | h <;> rw [h, clamp1_eq_of_abs_le_one (by norm_num)]
  have hgrad_sq : ∀ t ω, ‖gradient witnessObj (witnessW t ω)‖ ^ 2 = 17 / 16 := fun t ω ↦ by
    have hwb := (witnessState_invariant t ω).1
    rcases hgrad_coords t ω with ⟨hg0, hg1⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hg0, hg1, mul_pow,
      hwb.sq_eq_one 0, hwb.sq_eq_one 1]
    norm_num
  have hacc_coords : ∀ t ω,
      accumulator (3 / 2) witnessE witnessG t ω 0 = (3 / 2 : ℝ) * witnessW t ω 0 ∧
      accumulator (3 / 2) witnessE witnessG t ω 1 =
        (((t % 3 : ℕ) : ℝ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1 := fun t ω ↦ by
    rcases witnessState_invariant t ω with ⟨_, he0, he1⟩
    rcases hgrad_coords t ω with ⟨hg0, hg1⟩
    constructor
    · rw [accumulator_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (3 / 2 : ℝ) * gradient witnessObj (witnessW t ω) 0 + witnessE t ω 0 = _
      rw [hg0, he0, add_zero]
    · rw [accumulator_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (3 / 2 : ℝ) * gradient witnessObj (witnessW t ω) 1 + witnessE t ω 1 = _
      rw [hg1, he1]
      ring
  have hA6 : ∀ t, μ[witnessW (t + 1) | 𝓕 t] =ᵐ[μ]
      preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t := fun t ↦ by
    have hu_meas : Measurable[𝓕 t]
        (preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t) :=
      (stronglyMeasurable_preQuantWeight_bool (hw_meas t) (he_meas t) (hg_meas t)).measurable
    have hce := condExp_step_infinitePi (α := WitnessStep) t hu_meas witnessRound
      witnessRound_measurable_left (M := Real.sqrt 2) (fun u s ↦ by
        have hsq : ‖witnessRound u s‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
          simp only [Fin.sum_univ_two, witnessRound, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, witnessRoundCoord]
          split_ifs <;> norm_num
        nlinarith [norm_nonneg (witnessRound u s), Real.sqrt_nonneg 2])
    have hw_step :
        (fun ω ↦ witnessRound
          (preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω) (ω t)) =
        witnessW (t + 1) := by
      ext ω
      simp only [witnessW, witnessState, preQuantWeight_eq, quantizedUpdate_eq, accumulator_eq,
        witnessG, witnessE]
    rw [hw_step] at hce
    filter_upwards [hce] with ω hω
    rw [hω]
    rcases witnessState_invariant t ω with ⟨hwb, _, _⟩
    rcases hacc_coords t ω with ⟨hm0, hm1⟩
    have hu0 : preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = -1 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = -1 / 2 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = -1 / 8 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = 1 / 8 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = 1 / 2 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 0 = 1 := by
      rw [preQuantWeight_eq, PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply, hm0]
      have hq : boolQuantizerCoord ((3 / 2 : ℝ) * witnessW t ω 0) (witnessW t ω 0) =
          (3 / 2 : ℝ) * witnessW t ω 0 := by
        refine boolQuantizerCoord_eq_self_of_one_lt_mul (hwb.coord 0) ?_
        rcases hwb.coord 0 with h | h <;> rw [h] <;> norm_num
      rw [hq]
      rcases hwb.coord 0 with h | h <;> rw [h]
      · right; left; norm_num
      · right; right; right; right; left; norm_num
    have hu1 : preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = -1 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = -1 / 2 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = -1 / 8 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = 1 / 8 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = 1 / 2 ∨
        preQuantWeight boolQuantizer (3 / 2) witnessE witnessG witnessW t ω 1 = 1 := by
      rw [preQuantWeight_eq, PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply, hm1]
      have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · rw [h0]
        have hq : boolQuantizerCoord (((0 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
            (witnessW t ω 1) = 0 := by
          refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
          rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
        rw [hq, sub_zero]
        rcases hwb.coord 1 with h | h <;> rw [h]
        · right; right; right; right; right; rfl
        · left; rfl
      · rw [h1]
        have hq : boolQuantizerCoord (((1 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
            (witnessW t ω 1) = 0 := by
          refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
          rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
        rw [hq, sub_zero]
        rcases hwb.coord 1 with h | h <;> rw [h]
        · right; right; right; right; right; rfl
        · left; rfl
      · rw [h2]
        have hq : boolQuantizerCoord (((2 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
            (witnessW t ω 1) = ((2 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1 := by
          refine boolQuantizerCoord_eq_self_of_one_lt_mul (hwb.coord 1) ?_
          rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
        rw [hq]
        rcases hwb.coord 1 with h | h <;> rw [h]
        · right; right; left; norm_num
        · right; right; right; left; norm_num
    exact witnessRound_avg hu0 hu1
  refine ⟨prefixSigma_le WitnessStep, hw_meas, he_meas, hg_meas,
    Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl, ?_,
    fun t ↦ Filter.Eventually.of_forall (fun ω ↦ (witnessState_invariant t ω).1),
    fun x ↦ add_nonneg (huber1_nonneg (x 0)) (mul_nonneg (by norm_num) (huber1_nonneg (x 1))),
    differentiable_witnessObj, lipschitzWith_gradient_witnessObj, ?_, ?_, ?_, ?_, hA6, hgrad_sq,
    ?_, ?_⟩
  · intro t
    filter_upwards with ω
    simp only [witnessE, witnessState, accumulator_eq, quantizedUpdate_eq, witnessW, witnessG]
  · intro t
    have hg_int : Integrable (witnessG t) μ := by
      refine Integrable.of_bound
        ((hg_meas t).mono (prefixSigma_le _ t)).aestronglyMeasurable 2 ?_
      filter_upwards with ω
      have hsq : ‖witnessG t ω‖ ^ 2 = 17 / 16 := hgrad_sq t ω
      nlinarith [norm_nonneg (witnessG t ω)]
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (prefixSigma_le _ t) (hg_meas t) hg_int)
  · intro t
    have h1 : (fun ω ↦ ‖witnessG t ω‖ ^ 2) = fun _ ↦ (17 / 16 : ℝ) := funext (hgrad_sq t)
    rw [h1]
    simp only [integral_const, probReal_univ, one_smul]
    norm_num
  · intro t
    filter_upwards with ω
    rcases witnessState_invariant t ω with ⟨hwb, _, _⟩
    rcases hacc_coords t ω with ⟨hm0, hm1⟩
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, quantizedUpdate_eq, boolQuantizer_apply,
      Real.norm_eq_abs, sq_abs, hm0, hm1]
    have hq0 : boolQuantizerCoord ((3 / 2 : ℝ) * witnessW t ω 0) (witnessW t ω 0) =
        (3 / 2 : ℝ) * witnessW t ω 0 := by
      refine boolQuantizerCoord_eq_self_of_one_lt_mul (hwb.coord 0) ?_
      rcases hwb.coord 0 with h | h <;> rw [h] <;> norm_num
    rw [hq0, sub_self, zero_pow two_ne_zero, zero_add]
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · rw [h0]
      have hq1 : boolQuantizerCoord (((0 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
          (witnessW t ω 1) = 0 := by
        refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
        rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
      rw [hq1]
      rcases hwb.coord 0 with h0w | h0w <;> rcases hwb.coord 1 with h1w | h1w <;>
        rw [h0w, h1w] <;> norm_num
    · rw [h1]
      have hq1 : boolQuantizerCoord (((1 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
          (witnessW t ω 1) = 0 := by
        refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
        rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
      rw [hq1]
      rcases hwb.coord 0 with h0w | h0w <;> rcases hwb.coord 1 with h1w | h1w <;>
        rw [h0w, h1w] <;> norm_num
    · rw [h2]
      have hq1 : boolQuantizerCoord (((2 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1)
          (witnessW t ω 1) = ((2 : ℕ) + 1) * (3 / 8 : ℝ) * witnessW t ω 1 := by
        refine boolQuantizerCoord_eq_self_of_one_lt_mul (hwb.coord 1) ?_
        rcases hwb.coord 1 with h | h <;> rw [h] <;> norm_num
      rw [hq1, sub_self, zero_pow two_ne_zero]
      positivity
  · intro t
    filter_upwards with ω i
    rcases witnessState_invariant t ω with ⟨hwb, _, _⟩
    rcases hacc_coords t ω with ⟨hm0, hm1⟩
    fin_cases i
    · change |accumulator (3 / 2) witnessE witnessG t ω 0| ≤ 3 / 2 * 1
      rw [hm0, abs_mul, hwb.abs_eq_one 0]; norm_num
    · change |accumulator (3 / 2) witnessE witnessG t ω 1| ≤ 3 / 2 * 1
      rw [hm1, abs_mul, hwb.abs_eq_one 1, mul_one]
      have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h | h | h <;> rw [h] <;> norm_num
  · intro ω
    have h1 := (witnessState_invariant 1 ω).2.2
    have h2 := (witnessState_invariant 2 ω).2.2
    have hwb1 := (witnessState_invariant 1 ω).1.coord 1
    have hwb2 := (witnessState_invariant 2 ω).1.coord 1
    constructor
    · intro heq
      have hcoord : witnessE 1 ω 1 = 0 := by rw [heq]; rfl
      rw [h1] at hcoord
      rcases hwb1 with h | h <;> rw [h] at hcoord <;> norm_num at hcoord
    · intro heq
      have hcoord : witnessE 2 ω 1 = 0 := by rw [heq]; rfl
      rw [h2] at hcoord
      rcases hwb2 with h | h <;> rw [h] at hcoord <;> norm_num at hcoord
  · refine ⟨fun _ ↦ ((0 : Fin 16), (0 : Fin 16)), fun _ ↦ ((15 : Fin 16), (0 : Fin 16)), ?_⟩
    intro heq
    have hcoord : witnessW 1 (fun _ ↦ ((0 : Fin 16), (0 : Fin 16))) 0 =
        witnessW 1 (fun _ ↦ ((15 : Fin 16), (0 : Fin 16))) 0 := by
      rw [heq]
    have hval1 : witnessW 1 (fun _ ↦ ((0 : Fin 16), (0 : Fin 16))) 0 = 1 := by
      simp only [witnessW, witnessState, witnessRound, Matrix.cons_val_zero, witnessRoundCoord]
      have hgrad0 : gradient witnessObj (WithLp.toLp 2 ![1, 1]) 0 = 1 := by
        rw [gradient_witnessObj]; simp [clamp1]
      have hq0 : boolQuantizerCoord ((3 / 2 : ℝ) * 1 + 0) 1 = 3 / 2 := by
        have := boolQuantizerCoord_eq_self_of_one_lt_mul (m := 3 / 2) (w := 1) (Or.inl rfl)
          (by norm_num)
        simpa using this
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        boolQuantizer_apply, Matrix.cons_val_zero, hgrad0, hq0]
      norm_num
    have hval2 : witnessW 1 (fun _ ↦ ((15 : Fin 16), (0 : Fin 16))) 0 = -1 := by
      simp only [witnessW, witnessState, witnessRound, Matrix.cons_val_zero, witnessRoundCoord]
      have hgrad0 : gradient witnessObj (WithLp.toLp 2 ![1, 1]) 0 = 1 := by
        rw [gradient_witnessObj]; simp [clamp1]
      have hq0 : boolQuantizerCoord ((3 / 2 : ℝ) * 1 + 0) 1 = 3 / 2 := by
        have := boolQuantizerCoord_eq_self_of_one_lt_mul (m := 3 / 2) (w := 1) (Or.inl rfl)
          (by norm_num)
        simpa using this
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        boolQuantizer_apply, Matrix.cons_val_zero, hgrad0, hq0]
      norm_num
    linarith

/-- End-to-end instantiation confirming that Lemma 3.1 (`error_second_moment_le`), Lemma 3.2
(`quantError_second_moment_le`), and Theorem 3.1 (`boolean_logic_convergence`,
`boolean_logic_convergence_sharpened`, `boolean_logic_convergence_proof_form`) all apply directly
to the non-degenerate `d = 2` witness `theorem31_nonvacuity_witness`. -/
theorem theorem31_nonvacuity_applied :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (w₀ : EuclideanSpace ℝ (Fin 2))
      (w e g : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      (∀ t ω, ‖gradient f (w t ω)‖ ^ 2 = 17 / 16) ∧
      (∀ ω, e 1 ω ≠ 0 ∧ e 2 ω ≠ 0) ∧
      (∃ ω₁ ω₂ : Ω, w 1 ω₁ ≠ w 1 ω₂) ∧
      (∀ t, ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤
        (2 * (1 / 5 : ℝ) * (1 + 1 / 5) / (1 - 1 / 5) ^ 2) * (3 / 2) ^ 2 * 2 ^ 2) ∧
      (∀ t, ∫ ω, ‖quantError boolQuantizer (3 / 2) e g w t ω‖ ^ 2 ∂μ ≤ (3 / 2) * 2 * 1) ∧
      (∀ T : ℕ, 0 < T →
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient f (w t ω)‖ ^ 2 ∂μ ≤
          2 * (f w₀ - 0) / ((T : ℝ) * (3 / 2)) +
          2 * (1 : ℝ) * 2 ^ 2 * (3 / 2) +
          4 * (1 : ℝ) ^ 2 * 2 ^ 2 * ((1 / 5) / (1 - 1 / 5) ^ 2) * (3 / 2) ^ 2 +
          (1 : ℝ) * ((2 : ℝ) * 1 / 2)) := by
  rcases theorem31_nonvacuity_witness with
    ⟨Ω, m0, μ, hprob, 𝓕, f, w₀, w, e, g,
      h𝓕, hw_meas, he_meas, hg_meas, hw₀, he₀, he_step, hw_bool,
      hA1, hdiff, hA2, hA3_unbiased, hA3_var, hA4, hA5, hA6, hgrad_sq, he_ne, hstoch⟩
  have hη : (0 : ℝ) < 3 / 2 := by norm_num
  have hδ₀ : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have hδ₁ : (1 / 5 : ℝ) < 1 := by norm_num
  have hκ : (0 : ℝ) < 1 := by norm_num
  have hg_sq_int : ∀ t, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ := fun t ↦ by
    have hg_m0 : AEStronglyMeasurable (g t) μ := ((hg_meas t).mono (h𝓕 t)).aestronglyMeasurable
    have he_bdd : ∀ᵐ ω ∂μ, ‖e t ω‖ ≤ Real.sqrt 2 * ((3 / 2 : ℝ) * 1) := by
      cases t with
      | zero =>
        filter_upwards [he₀] with ω h0
        simp only [h0, Pi.zero_apply, norm_zero]
        positivity
      | succ t =>
        filter_upwards [he_step t, hw_bool t, hA5 t] with ω hstep hwb hm
        rw [hstep, quantizedUpdate_eq]
        exact (norm_sub_boolQuantizer_le hwb).trans
          (norm_le_sqrt_dim_mul_of_abs_le (by norm_num) hm)
    refine Integrable.of_bound (hg_m0.norm.pow 2) ((2 * Real.sqrt 2 * 1) ^ 2) ?_
    filter_upwards [he_bdd, hA5 t] with ω he hm
    have hm_norm : ‖accumulator (3 / 2) e g t ω‖ ≤ Real.sqrt 2 * ((3 / 2 : ℝ) * 1) :=
      norm_le_sqrt_dim_mul_of_abs_le (by norm_num) hm
    have hsmul : (3 / 2 : ℝ) • g t ω = accumulator (3 / 2) e g t ω - e t ω := by
      rw [accumulator_eq]; abel
    have hηg : (3 / 2 : ℝ) * ‖g t ω‖ ≤ 2 * Real.sqrt 2 * ((3 / 2 : ℝ) * 1) := by
      have h1 : ‖(3 / 2 : ℝ) • g t ω‖ = (3 / 2 : ℝ) * ‖g t ω‖ := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]
      rw [← h1, hsmul]
      linarith [norm_sub_le (accumulator (3 / 2) e g t ω) (e t ω)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (g t ω)]
  refine ⟨Ω, m0, μ, hprob, f, w₀, w, e, g, hgrad_sq, he_ne, hstoch, ?_, ?_, ?_⟩
  · intro t
    exact error_second_moment_le hδ₀ hδ₁ he₀ he_step
      (fun s ↦ ((he_meas s).mono (h𝓕 s)).aestronglyMeasurable) hg_sq_int hA3_var hA4 t
  · intro t
    exact quantError_second_moment_le hη.le hκ.le h𝓕 hw_meas he_meas hg_meas hw_bool hA5 hA6 t
  · intro T hT
    exact boolean_logic_convergence hη hδ₀ hδ₁ hκ hA1 hdiff hA2 h𝓕 h𝓕 (fun _ ↦ le_rfl)
      hw_meas he_meas hg_meas hw₀ he₀ he_step hw_bool hA3_unbiased hA3_var hA4 hA5 hA6 hT

end Papers.arxiv_2401_16418

end
