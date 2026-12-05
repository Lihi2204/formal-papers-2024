module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Battulga Gankhuu, "Derivative Preserving
   Conditions in Conditional Expectation Operator", arXiv:2406.18180,
   https://arxiv.org/abs/2406.18180. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Derivative-Preserving Conditions on Zero-Level Sets

Formalization of Lemma `\label{l.01}`, Proposition `\label{t.01}`, and Corollary `\label{c.01}`
(plus the shrinking-interval conditional expectation operator `\eqref{2.40}`) of Battulga Gankhuu,
*Derivative Preserving Conditions in Conditional Expectation Operator* (`arXiv:2406.18180v1`):

* **Coordinate partial derivatives and shrinking-interval conditioning**:
  `iteratedPartialDeriv`, `iteratedPartialDeriv_one_eq_fderiv`, `HasCondExpAtZero`,
  `condExpAtZero` (`\eqref{2.40}`), `hasCondExpAtZero_self`, and `integral_cond_eq_zero_of_eq_zero`.
* **Dominated vanishing on shrinking-measure events**:
  `tendsto_setIntegral_abs_eq_zero_of_monotone` (`\eqref{2.01}`),
  `tendsto_setIntegral_eq_zero_of_monotone` (`\eqref{2.48}`), their monotonicity-free variants
  `tendsto_setIntegral_abs_eq_zero` and `tendsto_setIntegral_eq_zero`, and a concrete check on
  `TauCeti.Probability.uniformMeasure 0 1`.
* **Zero-level-set and elementary conditional derivatives**:
  `iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `setIntegral_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn` (`\eqref{2.08}`),
  `measureReal_inter_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn` (`\eqref{2.09}`),
  `setIntegral_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn` (`\eqref{2.10}`),
  `setIntegral_and_measureReal_iteratedPartialDeriv_of_nonneg_antitoneOn`,
  `integral_cond_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn` (`\eqref{2.31}`),
  `cond_measureReal_iteratedPartialDeriv_eq_one_of_abs_antitoneOn` (`\eqref{2.32}`),
  `integral_cond_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn` (`\eqref{2.33}`), and Gaussian
  counterexamples
  (`not_setIntegral_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal`,
  `not_integral_cond_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal`) showing why the
  sign-unrestricted antitone branch requires slice nonnegativity $H \ge 0$.

## Main declarations

* `Papers.arxiv_2406_18180.iteratedPartialDeriv`, `iteratedPartialDeriv_one_eq_fderiv`
* `Papers.arxiv_2406_18180.HasCondExpAtZero`, `condExpAtZero`,
  `HasCondExpAtZero.condExpAtZero_eq`, `hasCondExpAtZero_zero_of_bound`,
  `hasCondExpAtZero_self`, `integral_cond_eq_zero_of_eq_zero`
* `Papers.arxiv_2406_18180.tendsto_setIntegral_abs_eq_zero_of_monotone`,
  `tendsto_setIntegral_eq_zero_of_monotone`, `tendsto_setIntegral_abs_eq_zero`,
  `tendsto_setIntegral_eq_zero`, `tendsto_setIntegral_uniformMeasure_zero_one`
* `Papers.arxiv_2406_18180.iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `setIntegral_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `measureReal_inter_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `setIntegral_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `setIntegral_and_measureReal_iteratedPartialDeriv_of_nonneg_antitoneOn`
* `Papers.arxiv_2406_18180.integral_cond_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `cond_measureReal_iteratedPartialDeriv_eq_one_of_abs_antitoneOn`,
  `integral_cond_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn`,
  `not_setIntegral_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal`,
  `not_integral_cond_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal`

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.18180v1`):
* `\label{l.01}` (`\eqref{2.01}`, `\eqref{2.48}`, lines 66–103)
* `\label{t.01}` (`\eqref{2.08}`–`\eqref{2.10}`, lines 106–209)
* `\label{c.01}` (`\eqref{2.31}`–`\eqref{2.33}`, lines 213–228)
* `\eqref{2.40}` (shrinking-interval conditional expectation definition, line 262)

## Formalization Notes

* **Sign-unrestricted antitone branch**: In `main.tex` line 121,
  $H(x + (r/m)e_i) \le H(x) = 0$ fails to imply $|H(x + (r/m)e_i)| \le |H(x)|$ when $H < 0$.
  Under `gaussianReal 0 1` on $B(0, 1)$, $H(y, \omega) = -y_0$ satisfies every stated hypothesis
  at $x = 0$, $n = 1$, yet $\partial H / \partial y_0 = -1$ and all three conclusions fail; slice
  nonnegativity $H \ge 0$ restores part (i) via part (ii).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2406_18180

/-! ### 1. Coordinate Iterated Partial Derivatives on Euclidean Space -/

/-- The $n$-th order coordinate partial derivative of $f : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def iteratedPartialDeriv {d : ℕ} (n : ℕ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0

/-- Function-level unfolding of `iteratedPartialDeriv`. -/
theorem iteratedPartialDeriv_def {d : ℕ} (n : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedPartialDeriv n i f =
      fun x ↦ iteratedDeriv n (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := rfl

/-- Pointwise evaluation of `iteratedPartialDeriv`. -/
@[simp, grind =]
theorem iteratedPartialDeriv_apply {d : ℕ} (n : ℕ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedPartialDeriv n i f x =
      iteratedDeriv n (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := rfl

/-- The zeroth-order coordinate partial derivative leaves $f$ unchanged. -/
@[simp]
theorem iteratedPartialDeriv_zero {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedPartialDeriv 0 i f = f := by ext x; simp

/-- The first-order coordinate partial derivative equals `deriv` along $e_i$ at $0$. -/
theorem iteratedPartialDeriv_one {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedPartialDeriv 1 i f x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [iteratedPartialDeriv_apply, iteratedDeriv_one]

/-- First-order partial derivative of a differentiable function equals `fderiv` on $e_i$. -/
theorem iteratedPartialDeriv_one_eq_fderiv {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    iteratedPartialDeriv 1 i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [iteratedPartialDeriv_one]; set e := EuclideanSpace.single i (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).deriv

/-! ### 2. Shrinking-Interval Conditional Expectation at Zero -/

section CondExpAtZero
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shrinking-interval conditional expectation predicate at $0$ with positive denominator guard. -/
def HasCondExpAtZero (P : Measure Ω) (X Y : Ω → ℝ) (v : ℝ) : Prop :=
  (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) ∧
    Tendsto (fun ε : ℝ ↦ (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) /
      P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)

/-- Definitional unfolding of `HasCondExpAtZero`. -/
theorem hasCondExpAtZero_def (P : Measure Ω) (X Y : Ω → ℝ) (v : ℝ) :
    HasCondExpAtZero P X Y v = ((∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ,
      0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) ∧ Tendsto (fun ε : ℝ ↦
        (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) / P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)})
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v)) := rfl

/-- Equivalence characterization of `HasCondExpAtZero`. -/
@[simp, grind =]
theorem hasCondExpAtZero_iff {P : Measure Ω} {X Y : Ω → ℝ} {v : ℝ} :
    HasCondExpAtZero P X Y v ↔ (∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ,
      0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) ∧ Tendsto (fun ε : ℝ ↦
        (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) / P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)})
          (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := Iff.rfl

/-- Right-hand shrinking-interval conditional expectation operator at $0$. -/
noncomputable def condExpAtZero (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) fun ε : ℝ ↦
    (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) / P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}

/-- Definitional unfolding of `condExpAtZero`. -/
theorem condExpAtZero_def (P : Measure Ω) (X Y : Ω → ℝ) :
    condExpAtZero P X Y = limUnder (nhdsWithin 0 (Set.Ioi 0)) fun ε : ℝ ↦
      (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) / P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)} := rfl

/-- Evaluation of `condExpAtZero` from `HasCondExpAtZero`. -/
theorem HasCondExpAtZero.condExpAtZero_eq {P : Measure Ω} {X Y : Ω → ℝ} {v : ℝ}
    (h : HasCondExpAtZero P X Y v) : condExpAtZero P X Y = v := h.2.limUnder_eq

/-- Positive denominator mass on small right-hand intervals from `HasCondExpAtZero`. -/
theorem HasCondExpAtZero.eventually_pos_measureReal {P : Measure Ω} {X Y : Ω → ℝ} {v : ℝ}
    (h : HasCondExpAtZero P X Y v) :
    ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)} := h.1

/-- Convergence of the shrinking-interval ratio from `HasCondExpAtZero`. -/
theorem HasCondExpAtZero.tendsto {P : Measure Ω} {X Y : Ω → ℝ} {v : ℝ}
    (h : HasCondExpAtZero P X Y v) :
    Tendsto (fun ε : ℝ ↦ (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) /
      P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := h.2

/-- Construct `HasCondExpAtZero` from positive small-interval denominator mass and ratio limit. -/
theorem HasCondExpAtZero.of_tendsto {P : Measure Ω} {X Y : Ω → ℝ} {v : ℝ}
    (hpos : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)})
    (htend : Tendsto (fun ε : ℝ ↦ (∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P) /
      P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)) :
    HasCondExpAtZero P X Y v := ⟨hpos, htend⟩

private lemma measure_ne_zero_and_lt_top_of_measureReal_pos {P : Measure Ω} {s : Set Ω}
    (h : 0 < P.real s) : P s ≠ 0 ∧ P s < ⊤ := by
  rw [Measure.real, ENNReal.toReal_pos_iff] at h; exact ⟨h.1.ne', h.2⟩

/-- Sufficient integral bound criterion for `HasCondExpAtZero P X Y 0`. -/
theorem hasCondExpAtZero_zero_of_bound {P : Measure Ω} {X Y : Ω → ℝ}
    (hpos : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)})
    (hb : ∀ η > 0, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)} > 0 →
      |∫ ω in {ω | X ω ∈ Set.Icc 0 (2 * ε)}, Y ω ∂P| ≤
        (η / 2) * P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)}) : HasCondExpAtZero P X Y 0 := by
  refine ⟨hpos, Metric.tendsto_nhdsWithin_nhds.mpr fun η hη ↦ ?_⟩
  rcases hpos with ⟨δ, hδ, hPδ⟩; obtain ⟨ε₁, hε₁, hle⟩ := hb η hη
  refine ⟨min δ ε₁, lt_min hδ hε₁, fun ε hε_pos hε_lt ↦ ?_⟩
  rw [Set.mem_Ioi] at hε_pos; rw [Real.dist_eq, sub_zero] at hε_lt ⊢
  rw [abs_of_pos hε_pos] at hε_lt
  have hs_pos := hPδ ε ⟨hε_pos, hε_lt.trans_le (min_le_left _ _)⟩; rw [abs_div, abs_of_pos hs_pos]
  exact (div_le_div_of_nonneg_right (hle ε ⟨hε_pos, hε_lt.trans_le (min_le_right _ _)⟩ hs_pos)
    hs_pos.le).trans_lt (by rw [mul_div_cancel_right₀ (η / 2) hs_pos.ne']; exact half_lt_self hη)

/-- Self-conditioning at zero in shrinking-interval form: `HasCondExpAtZero P X X 0`. -/
theorem hasCondExpAtZero_self {P : Measure Ω} {X : Ω → ℝ}
    (hpos : ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, 0 < P.real {ω | X ω ∈ Set.Icc 0 (2 * ε)})
    (hX : Integrable X P) : HasCondExpAtZero P X X 0 :=
  hasCondExpAtZero_zero_of_bound hpos fun η hη ↦ ⟨η / 4, by positivity, fun ε hε hs_pos ↦ by
    set s : Set Ω := {ω | X ω ∈ Set.Icc 0 (2 * ε)}
    have hint : ∫ ω in s, ‖X ω‖ ∂P ≤ ∫ _ in s, (η / 2) ∂P := by
      refine integral_mono_ae hX.norm.restrict
        (integrableOn_const (measure_ne_zero_and_lt_top_of_measureReal_pos hs_pos).2.ne) ?_
      filter_upwards [ae_restrict_mem₀ (hX.aemeasurable.nullMeasurable measurableSet_Icc)] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; linarith [hω.2, hε.2]
    rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm X).trans
      (hint.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm]))⟩

/-- Elementary self-conditioning at zero: $\int X\,dP[\cdot \mid X = 0] = 0$. -/
theorem integral_cond_eq_zero_of_eq_zero (P : Measure Ω) (X : Ω → ℝ) :
    ∫ ω, X ω ∂P[|{ω | X ω = 0}] = 0 := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω, smul_zero]
end CondExpAtZero

/-! ### 3. Dominated Vanishing of Set Integrals on Shrinking-Measure Events -/

section DominatedSetIntegral
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : ℕ → Ω → ℝ} {Z : Ω → ℝ} {A : ℕ → Set Ω}

/-- Dominated vanishing of $\int_{A_m} |H_m|\,dP$ for monotone $A_m$ with $P(A_m) \to 0$. -/
theorem tendsto_setIntegral_abs_eq_zero_of_monotone (hZ : Integrable Z P)
    (hHm : ∀ m, AEStronglyMeasurable (H m) P) (hHZ : ∀ m ω, |H m ω| ≤ Z ω) (hA : Monotone A)
    (hPA : Tendsto (fun m ↦ P.real (A m)) atTop (nhds 0)) :
    Tendsto (fun m ↦ ∫ ω in A m, |H m ω| ∂P) atTop (nhds 0) := by
  have hHint : ∀ m, Integrable (fun ω ↦ |H m ω|) P := fun m ↦
    (hZ.mono' (hHm m) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hHZ m ω)).abs
  have hPzero : ∀ m, P (A m) = 0 := fun m ↦
    (measureReal_eq_zero_iff (μ := P) (h := measure_ne_top P (A m))).mp <|
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hPA
        (eventually_atTop.mpr ⟨m, fun k hmk ↦ measureReal_mono (hA hmk)⟩)) measureReal_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.congr fun m ↦ ?_) (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    fun m ↦ integral_mono_ae (hHint m).restrict hZ.restrict (Eventually.of_forall fun ω ↦ hHZ m ω)
  rw [Measure.restrict_eq_zero.mpr (hPzero m), integral_zero_measure]

/-- Dominated vanishing of $\int_{A_m} H_m\,dP$ for monotone $A_m$ with $P(A_m) \to 0$. -/
theorem tendsto_setIntegral_eq_zero_of_monotone (hZ : Integrable Z P)
    (hHm : ∀ m, AEStronglyMeasurable (H m) P) (hHZ : ∀ m ω, |H m ω| ≤ Z ω) (hA : Monotone A)
    (hPA : Tendsto (fun m ↦ P.real (A m)) atTop (nhds 0)) :
    Tendsto (fun m ↦ ∫ ω in A m, H m ω ∂P) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_setIntegral_abs_eq_zero_of_monotone hZ hHm hHZ hA hPA)
    (fun _ ↦ norm_nonneg _)
    fun m ↦ by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (H m)

/-- Monotonicity-free dominated vanishing of $\int_{A_m} |H_m|\,dP$. -/
theorem tendsto_setIntegral_abs_eq_zero (hZ : Integrable Z P)
    (hHm : ∀ m, AEStronglyMeasurable (H m) P) (hHZ : ∀ m ω, |H m ω| ≤ Z ω)
    (hPA : Tendsto (fun m ↦ P.real (A m)) atTop (nhds 0)) :
    Tendsto (fun m ↦ ∫ ω in A m, |H m ω| ∂P) atTop (nhds 0) := by
  have hHint : ∀ m, Integrable (fun ω ↦ |H m ω|) P := fun m ↦
    (hZ.mono' (hHm m) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hHZ m ω)).abs
  have hP_tend : Tendsto (P ∘ A) atTop (nhds 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hPA; rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp.congr fun m ↦ by simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (A m))]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hZ.tendsto_setIntegral_nhds_zero hP_tend) (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    fun m ↦ integral_mono_ae (hHint m).restrict hZ.restrict (Eventually.of_forall fun ω ↦ hHZ m ω)

/-- Monotonicity-free dominated vanishing of $\int_{A_m} H_m\,dP$. -/
theorem tendsto_setIntegral_eq_zero (hZ : Integrable Z P)
    (hHm : ∀ m, AEStronglyMeasurable (H m) P) (hHZ : ∀ m ω, |H m ω| ≤ Z ω)
    (hPA : Tendsto (fun m ↦ P.real (A m)) atTop (nhds 0)) :
    Tendsto (fun m ↦ ∫ ω in A m, H m ω ∂P) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_setIntegral_abs_eq_zero hZ hHm hHZ hPA) (fun _ ↦ norm_nonneg _)
    fun m ↦ by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (H m)
end DominatedSetIntegral

/-- Concrete check on `TauCeti.Probability.uniformMeasure 0 1` with $A_m = (0, 1 / (m + 1))$. -/
theorem tendsto_setIntegral_uniformMeasure_zero_one :
    let P := TauCeti.Probability.uniformMeasure 0 1
    let A : ℕ → Set ℝ := fun m ↦ Set.Ioo 0 (1 / ((m : ℝ) + 1))
    let H : ℕ → ℝ → ℝ := fun m ω ↦ Real.sin (((m : ℝ) + 1) * ω)
    (∀ m, 0 < P.real (A m)) ∧ Tendsto (fun m ↦ ∫ ω in A m, |H m ω| ∂P) atTop (nhds 0) ∧
      Tendsto (fun m ↦ ∫ ω in A m, H m ω ∂P) atTop (nhds 0) := by
  dsimp only; set P := TauCeti.Probability.uniformMeasure 0 1
  set A : ℕ → Set ℝ := fun m ↦ Set.Ioo 0 (1 / ((m : ℝ) + 1))
  set H : ℕ → ℝ → ℝ := fun m ω ↦ Real.sin (((m : ℝ) + 1) * ω)
  have hPA_eq : ∀ m : ℕ, P.real (A m) = 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinter : A m ∩ Set.Ioc 0 1 = A m := Set.inter_eq_left.mpr fun x hx ↦
      ⟨hx.1, hx.2.le.trans (div_le_one_of_le₀ (by linarith) hm1.le)⟩
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioo, sub_zero,
      sub_zero, ENNReal.ofReal_one, inv_one, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hPA : Tendsto (fun m ↦ P.real (A m)) atTop (nhds 0) := by
    simp_rw [hPA_eq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hHm : ∀ m, AEStronglyMeasurable (H m) P := fun _ ↦
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hHZ : ∀ m ω, |H m ω| ≤ (1 : ℝ) := fun _ _ ↦ Real.abs_sin_le_one _
  exact ⟨fun m ↦ by rw [hPA_eq]; positivity,
    tendsto_setIntegral_abs_eq_zero (integrable_const 1) hHm hHZ hPA,
    tendsto_setIntegral_eq_zero (integrable_const 1) hHm hHZ hPA⟩

/-! ### 4. Coordinate Partial Derivatives on Zero-Level Sets -/

/-- Pointwise vanishing on $\{H(x) = 0\}$ under $C^n$ regularity and slice antitonicity of $|H|$. -/
theorem iteratedPartialDeriv_eq_zero_of_abs_antitoneOn {Ω : Type*} {d : ℕ}
    {I : Set (EuclideanSpace ℝ (Fin d))} (hI : IsOpen I) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ I) (i : Fin d) (n : ℕ) {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {ω : Ω}
    (hcd : ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hanti : AntitoneOn (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (h0 : H x ω = 0) : iteratedPartialDeriv n i (fun z ↦ H z ω) x = 0 := by
  set e := EuclideanSpace.single i (1 : ℝ); set g : ℝ → ℝ := fun t ↦ H (x + t • e) ω
  set U : Set ℝ := {t | x + t • e ∈ I}; have h0U : (0 : ℝ) ∈ U := by simpa [U] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (hI.preimage (continuous_const.add (continuous_id.smul continuous_const))) 0 h0U
  have hg0 : g 0 = 0 := by dsimp [g]; rw [zero_smul, add_zero]; exact h0
  have hit_zero : ∀ t ∈ Set.Ioo 0 δ, iteratedDeriv n g t = 0 := fun t ht ↦ by
    have hev : g =ᶠ[nhds t] (0 : ℝ → ℝ) := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
      fun s hs ↦ by
        have hsU : s ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
        have hle : |g s| ≤ |g 0| := hanti h0U hsU hs.1.le
        exact abs_nonpos_iff.mp (hle.trans_eq (by rw [hg0, abs_zero]))
    simpa using hev.iteratedDeriv_eq n
  have hcont0 : ContinuousAt (iteratedDeriv n g) 0 :=
    (((hcd.mono hball).continuousOn_iteratedDerivWithin (le_refl (n : WithTop ℕ∞))
      isOpen_ball.uniqueDiffOn).congr fun t ht ↦
        (iteratedDerivWithin_of_isOpen isOpen_ball ht).symm).continuousAt
        (Metric.ball_mem_nhds 0 hδ)
  have hseq_tend : Tendsto (fun m : ℕ ↦ δ / ((m : ℝ) + 2)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := δ)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact tendsto_nhds_unique (hcont0.tendsto.comp hseq_tend)
    (tendsto_const_nhds.congr fun m ↦ (hit_zero _
      ⟨by positivity, div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩).symm)

section ZeroAndCondLevelSet
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {I : Set (EuclideanSpace ℝ (Fin d))}
  {x : EuclideanSpace ℝ (Fin d)}

private lemma cond_real_eq_one_of_subset {P : Measure Ω} {s t : Set Ω}
    (hs : 0 < P.real s) (hsub : s ⊆ t) : (P[|s]).real t = 1 := by
  obtain ⟨hs0, hstop⟩ := measure_ne_zero_and_lt_top_of_measureReal_pos hs
  have _ : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure_of_finite hs0 hstop.ne
  have hself : (P[|s]) s = 1 := by
    rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hs0 hstop.ne]
  simp [Measure.real, le_antisymm prob_le_one (hself ▸ measure_mono hsub)]

section AbsAntitoneSlice
variable (P : Measure Ω) (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ)
  {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
  (hcd : ∀ ω, H x ω = 0 → ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
    {t | x + t • EuclideanSpace.single i 1 ∈ I})
  (hanti : ∀ ω, H x ω = 0 → AntitoneOn (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
    {t | x + t • EuclideanSpace.single i 1 ∈ I})
include hI hx hcd hanti

/-- Vanishing of $\int_{\{H(x) = 0\}} |\frac{\partial^n H}{\partial x_i^n}(x)|\,dP$. -/
theorem setIntegral_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn :
    ∫ ω in {ω | H x ω = 0}, |iteratedPartialDeriv n i (fun z ↦ H z ω) x| ∂P = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ abs_eq_zero.mpr
    (iteratedPartialDeriv_eq_zero_of_abs_antitoneOn hI hx i n (hcd ω hω) (hanti ω hω) hω)

/-- Measure identity on $\{H(x) = 0\}$ for $\frac{\partial^n H}{\partial x_i^n}(x) = 0$. -/
theorem measureReal_inter_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn :
    P.real ({ω | iteratedPartialDeriv n i (fun z ↦ H z ω) x = 0} ∩ {ω | H x ω = 0}) =
      P.real {ω | H x ω = 0} :=
  congrArg P.real <| Set.inter_eq_right.mpr fun ω hω ↦
    iteratedPartialDeriv_eq_zero_of_abs_antitoneOn hI hx i n (hcd ω hω) (hanti ω hω) hω

/-- Vanishing of $\int_{\{H(x) = 0\}} \frac{\partial^n H}{\partial x_i^n}(x)\,dP$. -/
theorem setIntegral_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn :
    ∫ ω in {ω | H x ω = 0}, iteratedPartialDeriv n i (fun z ↦ H z ω) x ∂P = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦
    iteratedPartialDeriv_eq_zero_of_abs_antitoneOn hI hx i n (hcd ω hω) (hanti ω hω) hω

/-! ### 5. Elementary Conditioning on Positive-Probability Zero-Level Events -/

/-- Elementary conditional expectation of $|\frac{\partial^n H}{\partial x_i^n}(x)|$ vanishes. -/
theorem integral_cond_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn :
    ∫ ω, |iteratedPartialDeriv n i (fun z ↦ H z ω) x| ∂P[|{ω | H x ω = 0}] = 0 := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn P hI hx i n hcd hanti, smul_zero]

/-- Elementary conditional expectation of $\frac{\partial^n H}{\partial x_i^n}(x)$ vanishes. -/
theorem integral_cond_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn :
    ∫ ω, iteratedPartialDeriv n i (fun z ↦ H z ω) x ∂P[|{ω | H x ω = 0}] = 0 := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn P hI hx i n hcd hanti, smul_zero]
end AbsAntitoneSlice

/-- Nonnegative coordinate-antitone repair on $\{H(x) = 0\}$. -/
theorem setIntegral_and_measureReal_iteratedPartialDeriv_of_nonneg_antitoneOn (P : Measure Ω)
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hcd : ∀ ω, H x ω = 0 → ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hnn : ∀ ω, H x ω = 0 → ∀ t : ℝ, x + t • EuclideanSpace.single i 1 ∈ I →
      0 ≤ H (x + t • EuclideanSpace.single i 1) ω)
    (hanti : ∀ ω, H x ω = 0 → AntitoneOn (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I}) :
    (∫ ω in {ω | H x ω = 0}, |iteratedPartialDeriv n i (fun z ↦ H z ω) x| ∂P = 0) ∧
      P.real ({ω | iteratedPartialDeriv n i (fun z ↦ H z ω) x = 0} ∩ {ω | H x ω = 0}) =
        P.real {ω | H x ω = 0} ∧
      (∫ ω in {ω | H x ω = 0}, iteratedPartialDeriv n i (fun z ↦ H z ω) x ∂P = 0) := by
  have hanti_abs : ∀ ω, H x ω = 0 → AntitoneOn
      (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
      {t | x + t • EuclideanSpace.single i 1 ∈ I} := fun ω hω t₁ ht₁ t₂ ht₂ hle ↦ by
    dsimp only; rw [abs_of_nonneg (hnn ω hω t₁ ht₁), abs_of_nonneg (hnn ω hω t₂ ht₂)]
    exact hanti ω hω ht₁ ht₂ hle
  exact ⟨setIntegral_abs_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn P hI hx i n hcd hanti_abs,
    measureReal_inter_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn P hI hx i n hcd hanti_abs,
    setIntegral_iteratedPartialDeriv_eq_zero_of_abs_antitoneOn P hI hx i n hcd hanti_abs⟩

/-- Conditional probability $P[\frac{\partial^n H}{\partial x_i^n}(x) = 0 \mid H(x) = 0] = 1$. -/
theorem cond_measureReal_iteratedPartialDeriv_eq_one_of_abs_antitoneOn {P : Measure Ω}
    (hI : IsOpen I) (hx : x ∈ I) (i : Fin d) (n : ℕ) {H : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : 0 < P.real {ω | H x ω = 0})
    (hcd : ∀ ω, H x ω = 0 → ContDiffOn ℝ n (fun t : ℝ ↦ H (x + t • EuclideanSpace.single i 1) ω)
      {t | x + t • EuclideanSpace.single i 1 ∈ I})
    (hanti : ∀ ω, H x ω = 0 → AntitoneOn (fun t : ℝ ↦ |H (x + t • EuclideanSpace.single i 1) ω|)
      {t | x + t • EuclideanSpace.single i 1 ∈ I}) :
    (P[|{ω | H x ω = 0}]).real {ω | iteratedPartialDeriv n i (fun z ↦ H z ω) x = 0} = 1 :=
  cond_real_eq_one_of_subset hP fun ω hω ↦
    iteratedPartialDeriv_eq_zero_of_abs_antitoneOn hI hx i n (hcd ω hω) (hanti ω hω) hω
end ZeroAndCondLevelSet

/-! ### 6. Gaussian Counterexamples to the Sign-Unrestricted Antitone Branch -/

private lemma iteratedPartialDeriv_sub_coord_zero (c : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    iteratedPartialDeriv 1 0 (fun z : EuclideanSpace ℝ (Fin 1) ↦ c - z.ofLp 0) y = -1 := by
  rw [iteratedPartialDeriv_one]
  have hfun : (fun t : ℝ ↦ c - (y + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0) =
      fun t ↦ (c - y.ofLp 0) - t := by ext t; simp; ring
  have hd : HasDerivAt (fun t : ℝ ↦ (c - y.ofLp 0) - t) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (c - y.ofLp 0)).sub (hasDerivAt_id (0 : ℝ))
  rw [hfun, hd.deriv]; norm_num

private lemma strictAnti_sub_coord_zero (c : ℝ) :
    StrictAnti fun t : ℝ ↦
      c - ((0 : EuclideanSpace ℝ (Fin 1)) + t • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 :=
  fun _ _ ht ↦ by dsimp only; simp [ht]

private lemma neg_coord_zero_facts :
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y _ ↦ -y.ofLp 0
    {ω : ℝ | H 0 ω = 0} = Set.univ ∧ (∀ y ω, iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y = -1) ∧
      ((fun ω : ℝ ↦ |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0|) = fun _ ↦ 1) ∧
      {ω : ℝ | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} = ∅ := by
  dsimp only
  have hpd : ∀ (y : EuclideanSpace ℝ (Fin 1)) (ω : ℝ),
      iteratedPartialDeriv 1 0 (fun z ↦ -z.ofLp 0) y = -1 := fun y _ ↦ by
    simpa only [zero_sub] using iteratedPartialDeriv_sub_coord_zero 0 y
  exact ⟨by ext ω; simp, hpd, by ext ω; rw [hpd 0 ω]; norm_num,
    by ext ω; rw [Set.mem_ofPred_eq, hpd 0 ω]; norm_num⟩

/-- Gaussian counterexample to the sign-unrestricted antitone branch on zero-level sets. -/
theorem not_setIntegral_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1; let I : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y _ ↦ -y.ofLp 0; let Z : ℝ → ℝ := fun _ ↦ 1
    IsOpen I ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ I ∧ (∀ y ∈ I, Integrable (H y) P) ∧
      (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ H y ω)) ∧ Integrable Z P ∧
      (∀ y ∈ I, ∀ ω, |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) y| ≤ Z ω) ∧
      (∀ ω, StrictAnti (fun t : ℝ ↦ H (0 + t • EuclideanSpace.single 0 1) ω)) ∧
      (∫ ω in {ω | H 0 ω = 0}, |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0| ∂P ≠ 0) ∧
      P.real ({ω | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} ∩ {ω | H 0 ω = 0}) ≠
        P.real {ω | H 0 ω = 0} ∧
      (∫ ω in {ω | H 0 ω = 0}, iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 ∂P ≠ 0) := by
  dsimp only; obtain ⟨hB, hpd, hpd0_abs, hEmpty⟩ := neg_coord_zero_facts
  exact ⟨isOpen_ball, mem_ball_self zero_lt_one, fun _ _ ↦ integrable_const _,
    fun _ ↦ ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).neg,
    integrable_const 1, fun y _ ω ↦ by rw [hpd y ω]; norm_num,
    fun _ ↦ by simpa only [zero_sub] using strictAnti_sub_coord_zero 0,
    by rw [hpd0_abs, hB, setIntegral_const, Measure.real, measure_univ]; norm_num,
    by rw [hB, hEmpty]; simp,
    by rw [funext (hpd 0), hB, setIntegral_const, Measure.real, measure_univ]; norm_num⟩

/-- Gaussian counterexample to the sign-unrestricted antitone branch for elementary conditioning. -/
theorem not_integral_cond_iteratedPartialDeriv_eq_zero_of_antitoneOn_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun y _ ↦ -y.ofLp 0
    0 < P.real {ω | H 0 ω = 0} ∧
      (∀ ω, StrictAnti (fun t : ℝ ↦ H (0 + t • EuclideanSpace.single 0 1) ω)) ∧
      (∫ ω, |iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0| ∂P[|{ω | H 0 ω = 0}] ≠ 0) ∧
      (P[|{ω | H 0 ω = 0}]).real {ω | iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 = 0} ≠ 1 ∧
      (∫ ω, iteratedPartialDeriv 1 0 (fun z ↦ H z ω) 0 ∂P[|{ω | H 0 ω = 0}] ≠ 0) := by
  dsimp only; obtain ⟨hB, hpd, hpd0_abs, hEmpty⟩ := neg_coord_zero_facts
  have hcond : (gaussianReal 0 1)[|{ω : ℝ | -(0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0}] =
      gaussianReal 0 1 := by rw [hB]; simp
  exact ⟨by rw [hB]; simp, fun _ ↦ by simpa only [zero_sub] using strictAnti_sub_coord_zero 0,
    by rw [hpd0_abs, hcond, integral_const, probReal_univ]; norm_num, by rw [hcond, hEmpty]; simp,
    by rw [funext (hpd 0), hcond, integral_const, probReal_univ]; norm_num⟩

end Papers.arxiv_2406_18180
