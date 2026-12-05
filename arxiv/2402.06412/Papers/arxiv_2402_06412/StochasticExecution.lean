module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2402_06412.CompressorCalculus
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Execution Models and Transmitted Coordinate Counts for `MARINA-P` and `M3`

This module formalizes the state spaces, single-step transitions, stochastic trajectories,
adapted filtration and per-iteration independence conditions, `L^2` iterate integrability, and
transmitted coordinate counts and expectation bounds for `MARINA-P` and `M3` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2402_06412.MarinaPState`, `Papers.arxiv_2402_06412.marinaPStep`,
  `Papers.arxiv_2402_06412.marinaPRun`, `Papers.arxiv_2402_06412.IsMarinaPRandomness`,
  `Papers.arxiv_2402_06412.marinaPRun_measurable`,
  `Papers.arxiv_2402_06412.IsMarinaPRandomness.measurable_marinaPRun`,
  `Papers.arxiv_2402_06412.marinaPRun_measurable_and_memLp`,
  `Papers.arxiv_2402_06412.IsMarinaPRandomness.memLp`,
  `Papers.arxiv_2402_06412.marinaPS2WStepCoords`,
  `Papers.arxiv_2402_06412.marinaPS2WTotalCoords`,
  `Papers.arxiv_2402_06412.marinaPS2WStepCoords_le_of_sparse`,
  `Papers.arxiv_2402_06412.integral_marinaPS2WTotalCoords_le` — stochastic execution model,
  filtrated `L^2` regularity, and expected transmitted coordinates for `MARINA-P`.
* `Papers.arxiv_2402_06412.M3State`, `Papers.arxiv_2402_06412.m3Step`,
  `Papers.arxiv_2402_06412.m3Run`, `Papers.arxiv_2402_06412.IsM3Filtration`,
  `Papers.arxiv_2402_06412.IsM3Filtration.isM3Randomness`,
  `Papers.arxiv_2402_06412.IsM3Randomness`,
  `Papers.arxiv_2402_06412.m3Run_measurable`,
  `Papers.arxiv_2402_06412.IsM3Randomness.measurable_m3Run`,
  `Papers.arxiv_2402_06412.m3Run_measurable_and_memLp`,
  `Papers.arxiv_2402_06412.IsM3Randomness.memLp`,
  `Papers.arxiv_2402_06412.m3S2WStepCoords`, `Papers.arxiv_2402_06412.m3S2WCoords`,
  `Papers.arxiv_2402_06412.m3W2SStepCoords`, `Papers.arxiv_2402_06412.m3W2SCoords`,
  `Papers.arxiv_2402_06412.m3TotalCommCoords`,
  `Papers.arxiv_2402_06412.integral_m3S2WCoords_le`,
  `Papers.arxiv_2402_06412.integral_m3W2SCoords_le`,
  `Papers.arxiv_2402_06412.integral_m3TotalCommCoords_le` — stochastic execution model,
  filtrated `L^2` regularity, and expected transmitted coordinates for `M3`.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{eq:marina_p}`, `\label{ass:independent}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### 1. `MARINA-P` state, step, trajectory, filtration, and `L^2` regularity -/

/-- Iterate state `(x^t, w_1^t, …, w_n^t)` of `MARINA-P`. -/
@[ext]
structure MarinaPState (n d : ℕ) where
  /-- Server model iterate `x^t ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Worker local model shifts `w_1^t, …, w_n^t ∈ ℝ^d`. -/
  w : Fin n → EuclideanSpace ℝ (Fin d)

/-- One deterministic transition of `MARINA-P` given coin outcome `c` and compressor realizations
`C_1, …, C_n`. -/
noncomputable def marinaPStep {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : Bool) (C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : MarinaPState n d) : MarinaPState n d :=
  let g := avgVec (fun i ↦ gradient (f i) (st.w i))
  let xNext := st.x - γ • g
  { x := xNext, w := fun i ↦ if c then xNext else st.w i + C i (xNext - st.x) }

theorem marinaPStep_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : Bool) (C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : MarinaPState n d) :
    marinaPStep f γ c C st =
      let g := avgVec (fun i ↦ gradient (f i) (st.w i))
      let xNext := st.x - γ • g
      { x := xNext, w := fun i ↦ if c then xNext else st.w i + C i (xNext - st.x) } := by
  unfold marinaPStep; rfl

@[simp]
theorem marinaPStep_x {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : Bool) (C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : MarinaPState n d) :
    (marinaPStep f γ c C st).x = st.x - γ • avgVec (fun i ↦ gradient (f i) (st.w i)) := by
  unfold marinaPStep; rfl

@[simp]
theorem marinaPStep_w {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : Bool) (C : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : MarinaPState n d) (i : Fin n) :
    (marinaPStep f γ c C st).w i =
      if c then (marinaPStep f γ c C st).x
      else st.w i + C i ((marinaPStep f γ c C st).x - st.x) := by
  unfold marinaPStep; rfl

/-- Stochastic trajectory `t ↦ (x^t, w^t)` of `MARINA-P` initialized at `st0`. -/
noncomputable def marinaPRun {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d)
    (st0 : MarinaPState n d) : ℕ → Ω → MarinaPState n d
  | 0 => fun _ ↦ st0
  | t + 1 => fun s ↦ marinaPStep f γ (c t s) (fun i ↦ C t i s) (marinaPRun f γ c C st0 t s)

@[simp]
theorem marinaPRun_zero {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d)
    (st0 : MarinaPState n d) (s : Ω) :
    marinaPRun f γ c C st0 0 s = st0 := by
  rw [marinaPRun]

@[simp]
theorem marinaPRun_succ {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d)
    (st0 : MarinaPState n d) (t : ℕ) (s : Ω) :
    marinaPRun f γ c C st0 (t + 1) s =
      marinaPStep f γ (c t s) (fun i ↦ C t i s) (marinaPRun f γ c C st0 t s) := by
  rw [marinaPRun]

/-- Filtration and per-iteration independence conditions for `MARINA-P`. -/
def IsMarinaPRandomness {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (p : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d) : Prop :=
  ∃ (ℱ mCoin mComp : ℕ → MeasurableSpace Ω),
    ℱ 0 = ⊥ ∧
    (∀ t, ℱ t ≤ mΩ ∧ mCoin t ≤ mΩ ∧ mComp t ≤ mΩ) ∧
    (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCoin t ≤ ℱ (t + 1) ∧ mComp t ≤ ℱ (t + 1)) ∧
    (∀ t, ProbabilityTheory.iIndep (![ℱ t, mCoin t, mComp t]) P) ∧
    (∀ t, IsBernoulliCoin (mCoin t) P p (c t)) ∧
    (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i)))

theorem isMarinaPRandomness_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (p : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d) :
    IsMarinaPRandomness P p c C =
      (∃ (ℱ mCoin mComp : ℕ → MeasurableSpace Ω),
        ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCoin t ≤ mΩ ∧ mComp t ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCoin t ≤ ℱ (t + 1) ∧ mComp t ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (![ℱ t, mCoin t, mComp t]) P) ∧
        (∀ t, IsBernoulliCoin (mCoin t) P p (c t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i)))) := by
  unfold IsMarinaPRandomness; rfl

@[simp]
theorem isMarinaPRandomness_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {p : ℝ} {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d} :
    IsMarinaPRandomness P p c C ↔
      ∃ (ℱ mCoin mComp : ℕ → MeasurableSpace Ω),
        ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCoin t ≤ mΩ ∧ mComp t ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCoin t ≤ ℱ (t + 1) ∧ mComp t ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (![ℱ t, mCoin t, mComp t]) P) ∧
        (∀ t, IsBernoulliCoin (mCoin t) P p (c t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i))) := by
  unfold IsMarinaPRandomness; rfl

private lemma memLp_of_sq_norm_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {Y : Ω → E} {B : Ω → ℝ}
    (hY : Measurable Y) (hB : Integrable B P) (hle : ∀ s, ‖Y s‖ ^ 2 ≤ B s) :
    MemLp Y 2 P :=
  (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr <|
    hB.mono' (hY.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle s)

private lemma marinaP_step_meas_memLp {Ω : Type*} {mF mCoin mComp mF' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    (hmF : mF ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hmF' : mF ≤ mF') (hmCoin' : mCoin ≤ mF') (hmComp' : mComp ≤ mF')
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P)
    {p ω_P γ : ℝ} {c : Ω → Bool} (hcoin : IsBernoulliCoin mCoin P p c)
    {C : Fin n → Compressor Ω d}
    (hC_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ mComp _) _ (Function.uncurry (C i)))
    (hC : ∀ i, IsUnbiasedCompressor P ω_P (C i))
    {x : Ω → EuclideanSpace ℝ (Fin d)} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {g : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_m : @Measurable Ω _ mF _ x) (hw_m : ∀ i, @Measurable Ω _ mF _ (w i))
    (hg_m : @Measurable Ω _ mF _ g)
    (hx_L2 : MemLp x 2 P) (hw_L2 : ∀ i, MemLp (w i) 2 P) (hg_L2 : MemLp g 2 P) :
    let xNext : Ω → EuclideanSpace ℝ (Fin d) := fun s ↦ x s - γ • g s
    let wNext : Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
      fun i s ↦ if c s then xNext s else w i s + C i s (xNext s - x s)
    @Measurable Ω _ mF' _ xNext ∧ (∀ i, @Measurable Ω _ mF' _ (wNext i)) ∧
      MemLp xNext 2 P ∧ ∀ i, MemLp (wNext i) 2 P := by
  dsimp only
  have hxNext_mF : @Measurable Ω _ mF _ (fun s ↦ x s - γ • g s) := hx_m.sub (hg_m.const_smul γ)
  have hxNext_L2 : MemLp (fun s ↦ x s - γ • g s) 2 P := hx_L2.sub (hg_L2.const_smul γ)
  refine ⟨hxNext_mF.mono hmF' le_rfl, fun i ↦ ?_, hxNext_L2, fun i ↦ ?_⟩
  · have hct : @Measurable Ω Bool mF' _ c := hcoin.measurable.mono hmCoin' le_rfl
    have hCt : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
        (@Prod.instMeasurableSpace Ω _ mF' _) _ (Function.uncurry (C i)) :=
      (hC_meas i).mono (prod_measurableSpace_mono hmComp' le_rfl) le_rfl
    have hdiff_m : @Measurable Ω _ mF' _ (fun s ↦ (x s - γ • g s) - x s) :=
      (hxNext_mF.sub hx_m).mono hmF' le_rfl
    exact Measurable.ite (hct (measurableSet_singleton true)) (hxNext_mF.mono hmF' le_rfl)
      ((hw_m i).mono hmF' le_rfl |>.add (hCt.comp (measurable_id.prodMk hdiff_m)))
  · have hind_02 : ProbabilityTheory.Indep mF mComp P :=
      hind.indep (by decide : (0 : Fin 3) ≠ 2)
    have hCu_L2 : MemLp (fun s ↦ C i s ((x s - γ • g s) - x s)) 2 P :=
      (unbiasedCompressor_indep_apply hmF hmComp hind_02
        (hxNext_mF.sub hx_m) (hxNext_L2.sub hx_L2) hx_m hx_L2 (hC_meas i) (hC i)).2.1
    exact hcoin.memLp_ite_indep hxNext_L2 ((hw_L2 i).add hCu_L2)

/-- Adapted `ℱ t`-measurability and `L^2` integrability of every `MARINA-P` iterate `(x^t, w^t)`
and aggregated gradient `g^t`. -/
theorem marinaPRun_measurable_and_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {p ω_P LA LB γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    {ℱ mCoin mComp : ℕ → MeasurableSpace Ω}
    (hle : ∀ t, ℱ t ≤ mΩ ∧ mCoin t ≤ mΩ ∧ mComp t ≤ mΩ)
    (hstep : ∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCoin t ≤ ℱ (t + 1) ∧ mComp t ≤ ℱ (t + 1))
    (hind : ∀ t, ProbabilityTheory.iIndep (![ℱ t, mCoin t, mComp t]) P)
    (hcoin : ∀ t, IsBernoulliCoin (mCoin t) P p (c t))
    (hC_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i)))
    (hF : FunctionalInequality LA LB f)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i)) (st0 : MarinaPState n d) (t : ℕ) :
    @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).x) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).w i)) ∧
      @Measurable Ω _ (ℱ t) _
        (fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 t s).w i))) ∧
      MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).x) 2 P ∧
      (∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).w i) 2 P) ∧
      MemLp (fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 t s).w i))) 2 P := by
  have hg_from : ∀ (k : ℕ),
      (∀ i, @Measurable Ω _ (ℱ k) _ (fun s ↦ (marinaPRun f γ c C st0 k s).w i)) →
      (∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 k s).w i) 2 P) →
      @Measurable Ω _ (ℱ k) _
        (fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 k s).w i))) ∧
      MemLp (fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 k s).w i))) 2 P := by
    intro k hw_m hw_L2
    let g : Ω → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 k s).w i))
    have hg_m : @Measurable Ω _ (ℱ k) _ g := by
      simp only [g, avgVec_apply]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (TauCeti.measurable_gradient (f i)).comp (hw_m i)).const_smul (n : ℝ)⁻¹
    have hg_L2 : MemLp g 2 P := by
      let c0 := ‖avgVec (fun i ↦ gradient (f i) 0)‖
      let c1 := Real.sqrt (LA ^ 2 + LB ^ 2)
      refine memLp_of_sq_norm_le (hg_m.mono (hle k).1 le_rfl)
        ((integrable_const (2 * c0 ^ 2)).add (((integrable_sum_finset Finset.univ fun i _ ↦
          (hw_L2 i).integrable_norm_pow (by norm_num)).const_mul ((n : ℝ)⁻¹)).const_mul
          (2 * c1 ^ 2))) fun s ↦ ?_
      have h1 := hF.norm_avgVec_gradient_le (fun i ↦ (marinaPRun f γ c C st0 k s).w i)
      have hsq_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(marinaPRun f γ c C st0 k s).w i‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc
        ‖g s‖ ^ 2 ≤ (c0 + c1 * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(marinaPRun f γ c C st0 k s).w i‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ 2 * c0 ^ 2 + 2 * (c1 * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(marinaPRun f γ c C st0 k s).w i‖ ^ 2)) ^ 2 := by
          nlinarith [sq_nonneg (c0 - c1 * Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(marinaPRun f γ c C st0 k s).w i‖ ^ 2))]
        _ = 2 * c0 ^ 2 + 2 * c1 ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ‖(marinaPRun f γ c C st0 k s).w i‖ ^ 2) := by rw [mul_pow, Real.sq_sqrt hsq_nn]; ring
    exact ⟨hg_m, hg_L2⟩
  induction t with
  | zero =>
    have hx_m : @Measurable Ω _ (ℱ 0) _ (fun s ↦ (marinaPRun f γ c C st0 0 s).x) :=
      measurable_const (a := st0.x)
    have hw_m : ∀ i, @Measurable Ω _ (ℱ 0) _ (fun s ↦ (marinaPRun f γ c C st0 0 s).w i) :=
      fun i ↦ measurable_const (a := st0.w i)
    have hx_L2 : MemLp (fun s ↦ (marinaPRun f γ c C st0 0 s).x) 2 P := memLp_const st0.x
    have hw_L2 : ∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 0 s).w i) 2 P :=
      fun i ↦ memLp_const (st0.w i)
    obtain ⟨hg_m, hg_L2⟩ := hg_from 0 hw_m hw_L2
    exact ⟨hx_m, hw_m, hg_m, hx_L2, hw_L2, hg_L2⟩
  | succ k ih =>
    rcases ih with ⟨hx_m, hw_m, hg_m, hx_L2, hw_L2, hg_L2⟩
    have hstep_k :
        @Measurable Ω _ (ℱ (k + 1)) _ (fun s ↦ (marinaPRun f γ c C st0 (k + 1) s).x) ∧
        (∀ i, @Measurable Ω _ (ℱ (k + 1)) _ (fun s ↦ (marinaPRun f γ c C st0 (k + 1) s).w i)) ∧
        MemLp (fun s ↦ (marinaPRun f γ c C st0 (k + 1) s).x) 2 P ∧
        ∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 (k + 1) s).w i) 2 P := by
      simpa only [marinaPRun_succ, marinaPStep_x, marinaPStep_w] using
        marinaP_step_meas_memLp (γ := γ) (hle k).1 (hle k).2.2
          (hstep k).1 (hstep k).2.1 (hstep k).2.2 (hind k) (hcoin k)
          (hC_meas k) (hC k) hx_m hw_m hg_m hx_L2 hw_L2 hg_L2
    rcases hstep_k with ⟨hx1_m, hw1_m, hx1_L2, hw1_L2⟩
    obtain ⟨hg1_m, hg1_L2⟩ := hg_from (k + 1) hw1_m hw1_L2
    exact ⟨hx1_m, hw1_m, hg1_m, hx1_L2, hw1_L2, hg1_L2⟩

/-- Under `IsMarinaPRandomness`, `FunctionalInequality`, and unbiased compressors `C t i ∈ 𝕌(ω_P)`,
every iterate `(x^t, w^t)` of `MARINA-P` is square-integrable (`MemLp · 2 P`). -/
theorem IsMarinaPRandomness.memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {p ω_P LA LB γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hRand : IsMarinaPRandomness P p c C) (hF : FunctionalInequality LA LB f)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i)) (st0 : MarinaPState n d) (t : ℕ) :
    MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).x) 2 P ∧
      ∀ i, MemLp (fun s ↦ (marinaPRun f γ c C st0 t s).w i) 2 P := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨_, _, _, _, hle, hstep, hind, hcoin, hC_meas⟩
  have h := marinaPRun_measurable_and_memLp (γ := γ) hle hstep hind hcoin hC_meas hF hC st0 t
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- Adapted `ℱ t`-measurability of `MARINA-P` iterates `(x^t, w^t)` requiring only filtration
monotonicity and measurability of coins and compressors. -/
theorem marinaPRun_measurable {Ω : Type*} {n d : ℕ} {γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d} {ℱ mCoin mComp : ℕ → MeasurableSpace Ω}
    (hstep : ∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCoin t ≤ ℱ (t + 1) ∧ mComp t ≤ ℱ (t + 1))
    (hc_meas : ∀ t, @Measurable Ω Bool (mCoin t) _ (c t))
    (hC_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (C t i)))
    (st0 : MarinaPState n d) (t : ℕ) :
    @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).x) ∧
      ∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (marinaPRun f γ c C st0 t s).w i) := by
  induction t with
  | zero =>
    let _ : MeasurableSpace Ω := ℱ 0
    exact ⟨measurable_const (a := st0.x), fun i ↦ measurable_const (a := st0.w i)⟩
  | succ k ih =>
    rcases ih with ⟨hx_m, hw_m⟩
    let _ : MeasurableSpace Ω := ℱ (k + 1)
    have hx' := hx_m.mono (hstep k).1 le_rfl
    have hw' := fun i ↦ (hw_m i).mono (hstep k).1 le_rfl
    have hg : Measurable
        (fun s ↦ avgVec (fun i ↦ gradient (f i) ((marinaPRun f γ c C st0 k s).w i))) := by
      simp only [avgVec_apply]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (TauCeti.measurable_gradient (f i)).comp (hw' i)).const_smul (n : ℝ)⁻¹
    have hx1 : Measurable (fun s ↦ (marinaPRun f γ c C st0 (k + 1) s).x) := by
      simp only [marinaPRun_succ, marinaPStep_x]; exact hx'.sub (hg.const_smul γ)
    refine ⟨hx1, fun i ↦ ?_⟩
    simp only [marinaPRun_succ, marinaPStep_w]
    have hCt : Measurable (Function.uncurry (C k i)) :=
      (hC_meas k i).mono (prod_measurableSpace_mono (hstep k).2.2 le_rfl) le_rfl
    exact Measurable.ite (((hc_meas k).mono (hstep k).2.1 le_rfl) (measurableSet_singleton true))
      hx1 ((hw' i).add (hCt.comp (measurable_id.prodMk (hx1.sub hx'))))

/-- Under `IsMarinaPRandomness`, every `MARINA-P` iterate `(x^t, w^t)` is measurable with
respect to the ambient σ-algebra `mΩ`. -/
theorem IsMarinaPRandomness.measurable_marinaPRun {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {p γ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hRand : IsMarinaPRandomness P p c C) (st0 : MarinaPState n d) (t : ℕ) :
    Measurable (fun s ↦ (marinaPRun f γ c C st0 t s).x) ∧
      ∀ i, Measurable (fun s ↦ (marinaPRun f γ c C st0 t s).w i) := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨_, _, _, _, hle, hstep, _, hcoin, hC_meas⟩
  have h := marinaPRun_measurable (γ := γ) (f := f)
    hstep (fun k ↦ (hcoin k).measurable) hC_meas st0 t
  exact ⟨h.1.mono (hle t).1 le_rfl, fun i ↦ (h.2 i).mono (hle t).1 le_rfl⟩

/-! ### 2. `M3` state, step, trajectory, filtration, and `L^2` regularity -/

/-- Iterate state `(x^t, w_i^t, z_i^t, g_i^t)` of `M3`. -/
@[ext]
structure M3State (n d : ℕ) where
  /-- Server model iterate `x^t ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Worker primal shifts `w_1^t, …, w_n^t ∈ ℝ^d`. -/
  w : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Worker momentum iterates `z_1^t, …, z_n^t ∈ ℝ^d`. -/
  z : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Worker dual gradient estimators `g_1^t, …, g_n^t ∈ ℝ^d`. -/
  g : Fin n → EuclideanSpace ℝ (Fin d)

/-- One deterministic transition of `M3`. -/
noncomputable def m3Step {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) : M3State n d :=
  let xNext := st.x - γ • avgVec st.g
  let wNext := fun i ↦ if cP then xNext else st.w i + C i (xNext - st.x)
  let zNext := fun i ↦ β • wNext i + (1 - β) • st.z i
  let gNext := fun i ↦ if cD then gradient (f i) (zNext i)
    else st.g i + Q i (gradient (f i) (zNext i) - gradient (f i) (st.z i))
  { x := xNext, w := wNext, z := zNext, g := gNext }

theorem m3Step_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) :
    m3Step f γ β cP cD C Q st =
      let xNext := st.x - γ • avgVec st.g
      let wNext := fun i ↦ if cP then xNext else st.w i + C i (xNext - st.x)
      let zNext := fun i ↦ β • wNext i + (1 - β) • st.z i
      let gNext := fun i ↦ if cD then gradient (f i) (zNext i)
        else st.g i + Q i (gradient (f i) (zNext i) - gradient (f i) (st.z i))
      { x := xNext, w := wNext, z := zNext, g := gNext } := by
  unfold m3Step; rfl

@[simp]
theorem m3Step_x {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) :
    (m3Step f γ β cP cD C Q st).x = st.x - γ • avgVec st.g := by
  unfold m3Step; rfl

@[simp]
theorem m3Step_w {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) (i : Fin n) :
    (m3Step f γ β cP cD C Q st).w i =
      if cP then (m3Step f γ β cP cD C Q st).x
      else st.w i + C i ((m3Step f γ β cP cD C Q st).x - st.x) := by
  unfold m3Step; rfl

@[simp]
theorem m3Step_z {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) (i : Fin n) :
    (m3Step f γ β cP cD C Q st).z i =
      β • (m3Step f γ β cP cD C Q st).w i + (1 - β) • st.z i := by
  unfold m3Step; rfl

@[simp]
theorem m3Step_g {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : Bool)
    (C Q : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : M3State n d) (i : Fin n) :
    (m3Step f γ β cP cD C Q st).g i =
      if cD then gradient (f i) ((m3Step f γ β cP cD C Q st).z i)
      else st.g i + Q i (gradient (f i) ((m3Step f γ β cP cD C Q st).z i) -
        gradient (f i) (st.z i)) := by
  unfold m3Step; rfl

/-- Stochastic trajectory `t ↦ (x^t, w^t, z^t, g^t)` of `M3` initialized at `st0`. -/
noncomputable def m3Run {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (st0 : M3State n d) : ℕ → Ω → M3State n d
  | 0 => fun _ ↦ st0
  | t + 1 => fun s ↦ m3Step f γ β (cP t s) (cD t s) (fun i ↦ C t i s) (fun i ↦ Q t i s)
      (m3Run f γ β cP cD C Q st0 t s)

@[simp]
theorem m3Run_zero {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (st0 : M3State n d) (s : Ω) : m3Run f γ β cP cD C Q st0 0 s = st0 := by
  rw [m3Run]

@[simp]
theorem m3Run_succ {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (st0 : M3State n d) (t : ℕ) (s : Ω) :
    m3Run f γ β cP cD C Q st0 (t + 1) s =
      m3Step f γ β (cP t s) (cD t s) (fun i ↦ C t i s) (fun i ↦ Q t i s)
        (m3Run f γ β cP cD C Q st0 t s) := by
  rw [m3Run]

/-- Explicit-filtration per-iteration independence conditions for `M3`. -/
def IsM3Filtration {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (pP pD : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (ℱ mCP mC mCD : ℕ → MeasurableSpace Ω) (mQ : ℕ → Fin n → MeasurableSpace Ω) : Prop :=
  ℱ 0 = ⊥ ∧
    (∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ) ∧
    (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
      mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1)) ∧
    (∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P) ∧
    (∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t)) ∧
    (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i))) ∧
    (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i)))

theorem isM3Filtration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (pP pD : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d)
    (ℱ mCP mC mCD : ℕ → MeasurableSpace Ω) (mQ : ℕ → Fin n → MeasurableSpace Ω) :
    IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ =
      (ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
          mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P) ∧
        (∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i))) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i)))) := by
  unfold IsM3Filtration; rfl

@[simp]
theorem isM3Filtration_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {pP pD : ℝ} {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω} {mQ : ℕ → Fin n → MeasurableSpace Ω} :
    IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ ↔
      ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
          mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P) ∧
        (∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i))) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i))) := by
  unfold IsM3Filtration; rfl

/-- Filtration and per-iteration independence conditions for `M3`. -/
def IsM3Randomness {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (pP pD : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) : Prop :=
  ∃ (ℱ mCP mC mCD : ℕ → MeasurableSpace Ω) (mQ : ℕ → Fin n → MeasurableSpace Ω),
    IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ

theorem IsM3Filtration.isM3Randomness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {pP pD : ℝ} {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω} {mQ : ℕ → Fin n → MeasurableSpace Ω}
    (h : IsM3Filtration P pP pD cP cD C Q ℱ mCP mC mCD mQ) :
    IsM3Randomness P pP pD cP cD C Q := by
  unfold IsM3Randomness; exact ⟨ℱ, mCP, mC, mCD, mQ, h⟩

theorem isM3Randomness_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (pP pD : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) :
    IsM3Randomness P pP pD cP cD C Q =
      (∃ (ℱ mCP mC mCD : ℕ → MeasurableSpace Ω) (mQ : ℕ → Fin n → MeasurableSpace Ω),
        ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
          mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P) ∧
        (∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i))) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i)))) := by
  unfold IsM3Randomness IsM3Filtration; rfl

@[simp]
theorem isM3Randomness_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {pP pD : ℝ} {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d} :
    IsM3Randomness P pP pD cP cD C Q ↔
      ∃ (ℱ mCP mC mCD : ℕ → MeasurableSpace Ω) (mQ : ℕ → Fin n → MeasurableSpace Ω),
        ℱ 0 = ⊥ ∧
        (∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ) ∧
        (∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
          mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1)) ∧
        (∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P) ∧
        (∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t)) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i))) ∧
        (∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i))) := by
  unfold IsM3Randomness IsM3Filtration; rfl

private lemma m3_step_g_meas_memLp {Ω : Type*} {mF mZ mCD mF' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    (hmF : mF ≤ mΩ) (hmZ : mZ ≤ mΩ) (hmF_mZ : mF ≤ mZ)
    (hmF' : mF ≤ mF') (hmZ' : mZ ≤ mF') (hmCD' : mCD ≤ mF')
    {pD ω_D : ℝ} {cD : Ω → Bool} (hcoinD : IsBernoulliCoin mCD P pD cD)
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hLi : IsLocalSmooth Li f)
    {mQ : Fin n → MeasurableSpace Ω} (hmQ : ∀ i, mQ i ≤ mΩ) (hmQ' : ∀ i, mQ i ≤ mF')
    (hindQ : ∀ i, ProbabilityTheory.Indep mZ (mQ i) P)
    {Q : Fin n → Compressor Ω d}
    (hQ_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mQ i) _) _ (Function.uncurry (Q i)))
    (hQ : ∀ i, IsUnbiasedCompressor P ω_D (Q i))
    {xNext : Ω → EuclideanSpace ℝ (Fin d)}
    (hxNext_mZ : @Measurable Ω _ mZ _ xNext) (hxNext_L2 : MemLp xNext 2 P)
    {z zNext g : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz_m : ∀ i, @Measurable Ω _ mF _ (z i)) (hzNext_mZ : ∀ i, @Measurable Ω _ mZ _ (zNext i))
    (hg_m : ∀ i, @Measurable Ω _ mF _ (g i))
    (hz_L2 : ∀ i, MemLp (z i) 2 P) (hzNext_L2 : ∀ i, MemLp (zNext i) 2 P)
    (hg_L2 : ∀ i, MemLp (g i) 2 P) (i : Fin n) :
    let gNext : Ω → EuclideanSpace ℝ (Fin d) := fun s ↦
      if cD s then gradient (f i) (zNext i s)
      else g i s + Q i s (gradient (f i) (zNext i s) - gradient (f i) (z i s))
    @Measurable Ω _ mF' _ gNext ∧ MemLp gNext 2 P := by
  dsimp only
  have hgrad_L2 : ∀ (U : Ω → EuclideanSpace ℝ (Fin d)),
      Measurable U → MemLp U 2 P → MemLp (fun s ↦ gradient (f i) (U s)) 2 P := by
    intro U hUm hUL2
    refine memLp_of_sq_norm_le ((TauCeti.measurable_gradient (f i)).comp hUm)
      ((integrable_const (2 * ‖gradient (f i) 0‖ ^ 2)).add
        ((hUL2.integrable_norm_pow (by norm_num)).const_mul (2 * (Li i) ^ 2))) fun s ↦ ?_
    have h1 : ‖gradient (f i) (U s)‖ ≤ ‖gradient (f i) 0‖ + Li i * ‖U s‖ := by
      calc
        ‖gradient (f i) (U s)‖ = ‖gradient (f i) 0 + (gradient (f i) (U s) - gradient (f i) 0)‖ :=
          congrArg norm (add_sub_cancel (gradient (f i) 0) (gradient (f i) (U s))).symm
        _ ≤ ‖gradient (f i) 0‖ + ‖gradient (f i) (U s) - gradient (f i) 0‖ := norm_add_le _ _
        _ ≤ ‖gradient (f i) 0‖ + Li i * ‖U s - 0‖ :=
          add_le_add le_rfl (hLi.norm_gradient_sub_le i (U s) 0)
        _ = ‖gradient (f i) 0‖ + Li i * ‖U s‖ := by simp
    calc
      ‖gradient (f i) (U s)‖ ^ 2 ≤ (‖gradient (f i) 0‖ + Li i * ‖U s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * ‖gradient (f i) 0‖ ^ 2 + 2 * (Li i) ^ 2 * ‖U s‖ ^ 2 := by
        nlinarith [sq_nonneg (‖gradient (f i) 0‖ - Li i * ‖U s‖)]
  have hgz1_mZ : @Measurable Ω _ mZ _ (fun s ↦ gradient (f i) (zNext i s)) :=
    (TauCeti.measurable_gradient (f i)).comp (hzNext_mZ i)
  have hgz0_mF : @Measurable Ω _ mF _ (fun s ↦ gradient (f i) (z i s)) :=
    (TauCeti.measurable_gradient (f i)).comp (hz_m i)
  refine ⟨?_, ?_⟩
  · have hcd : @Measurable Ω Bool mF' _ cD := hcoinD.measurable.mono hmCD' le_rfl
    have hQk : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
        (@Prod.instMeasurableSpace Ω _ mF' _) _ (Function.uncurry (Q i)) :=
      (hQ_meas i).mono (prod_measurableSpace_mono (hmQ' i) le_rfl) le_rfl
    have hgz1 : @Measurable Ω _ mF' _ (fun s ↦ gradient (f i) (zNext i s)) :=
      hgz1_mZ.mono hmZ' le_rfl
    have hgz0 : @Measurable Ω _ mF' _ (fun s ↦ gradient (f i) (z i s)) :=
      hgz0_mF.mono hmF' le_rfl
    exact Measurable.ite (hcd (measurableSet_singleton true)) hgz1
      (((hg_m i).mono hmF' le_rfl).add (hQk.comp (measurable_id.prodMk (hgz1.sub hgz0))))
  · have hgz1_L2 : MemLp (fun s ↦ gradient (f i) (zNext i s)) 2 P :=
      hgrad_L2 _ ((hzNext_mZ i).mono hmZ le_rfl) (hzNext_L2 i)
    have hgz0_L2 : MemLp (fun s ↦ gradient (f i) (z i s)) 2 P :=
      hgrad_L2 _ ((hz_m i).mono hmF le_rfl) (hz_L2 i)
    have hQu : MemLp (fun s ↦ Q i s (gradient (f i) (zNext i s) - gradient (f i) (z i s))) 2 P :=
      (unbiasedCompressor_indep_apply hmZ (hmQ i) (hindQ i)
        (hgz1_mZ.sub (hgz0_mF.mono hmF_mZ le_rfl))
        (hgz1_L2.sub hgz0_L2) hxNext_mZ hxNext_L2 (hQ_meas i) (hQ i)).2.1
    exact hcoinD.memLp_ite_indep hgz1_L2 ((hg_L2 i).add hQu)

/-- Adapted `ℱ t`-measurability and `L^2` integrability of every `M3` iterate
`(x^t, w^t, z^t, g^t)`. -/
theorem m3Run_measurable_and_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω} {mQ : ℕ → Fin n → MeasurableSpace Ω}
    (hle : ∀ t, ℱ t ≤ mΩ ∧ mCP t ≤ mΩ ∧ mC t ≤ mΩ ∧ mCD t ≤ mΩ ∧ ∀ i, mQ t i ≤ mΩ)
    (hstep : ∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
      mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1))
    (hind : ∀ t, ProbabilityTheory.iIndep (Sum.elim ![ℱ t, mCP t, mC t, mCD t] (mQ t)) P)
    (hcoin : ∀ t, IsBernoulliCoin (mCP t) P pP (cP t) ∧ IsBernoulliCoin (mCD t) P pD (cD t))
    (hC_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i)))
    (hQ_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i)))
    (hLi : IsLocalSmooth Li f)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (st0 : M3State n d) (t : ℕ) :
    @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).w i)) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).z i)) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).g i)) ∧
      MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) 2 P ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).w i) 2 P) ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).z i) 2 P) ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).g i) 2 P) := by
  induction t with
  | zero =>
    exact ⟨measurable_const (a := st0.x), fun i ↦ measurable_const (a := st0.w i),
      fun i ↦ measurable_const (a := st0.z i), fun i ↦ measurable_const (a := st0.g i),
      memLp_const st0.x, fun i ↦ memLp_const (st0.w i),
      fun i ↦ memLp_const (st0.z i), fun i ↦ memLp_const (st0.g i)⟩
  | succ k ih =>
    rcases ih with ⟨hx_m, hw_m, hz_m, hg_m, hx_L2, hw_L2, hz_L2, hg_L2⟩
    let gAvg : Ω → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ avgVec (fun i ↦ (m3Run f γ β cP cD C Q st0 k s).g i)
    have hgAvg_m : @Measurable Ω _ (ℱ k) _ gAvg := by
      simp only [gAvg, avgVec_apply]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ hg_m i).const_smul (n : ℝ)⁻¹
    have hgAvg_L2 : MemLp gAvg 2 P := by
      simp only [gAvg, avgVec_apply]
      exact (memLp_finsetSum Finset.univ fun i _ ↦ hg_L2 i).const_smul (n : ℝ)⁻¹
    have hind3 : ProbabilityTheory.iIndep (![ℱ k, mCP k, mC k]) P := by
      have h3 := (hind k).precomp (g := fun a : Fin 3 ↦ (Sum.inl a.castSucc : Fin 4 ⊕ Fin n))
        (fun a b hab ↦ Fin.castSucc_inj.mp (Sum.inl.inj hab))
      convert h3 using 1; ext a; fin_cases a <;> rfl
    have hmZ_le : ℱ k ⊔ mCP k ⊔ mC k ≤ mΩ := sup_le (sup_le (hle k).1 (hle k).2.1) (hle k).2.2.1
    have hmZ_step : ℱ k ⊔ mCP k ⊔ mC k ≤ ℱ (k + 1) :=
      sup_le (sup_le (hstep k).1 (hstep k).2.1) (hstep k).2.2.1
    have hF_le_mZ : ℱ k ≤ ℱ k ⊔ mCP k ⊔ mC k :=
      (le_sup_left (a := ℱ k) (b := mCP k)).trans le_sup_left
    have hxw := marinaP_step_meas_memLp (γ := γ) (hle k).1 (hle k).2.2.1
      hF_le_mZ (le_sup_right.trans le_sup_left) le_sup_right
      hind3 (hcoin k).1 (hC_meas k) (hC k) hx_m hw_m hgAvg_m hx_L2 hw_L2 hgAvg_L2
    have hxNext_m : @Measurable Ω _ (ℱ k ⊔ mCP k ⊔ mC k) _
        (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).x) := by
      simpa only [m3Run_succ, m3Step_x] using hxw.1
    have hwNext_mZ : ∀ i, @Measurable Ω _ (ℱ k ⊔ mCP k ⊔ mC k) _
        (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).w i) := by
      intro i; simpa only [m3Run_succ, m3Step_w, m3Step_x] using hxw.2.1 i
    have hxNext_L2 : MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).x) 2 P := by
      simpa only [m3Run_succ, m3Step_x] using hxw.2.2.1
    have hwNext_L2 : ∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).w i) 2 P := by
      intro i; simpa only [m3Run_succ, m3Step_w, m3Step_x] using hxw.2.2.2 i
    have hzNext_mZ : ∀ i, @Measurable Ω _ (ℱ k ⊔ mCP k ⊔ mC k) _
        (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).z i) := by
      intro i; simp only [m3Run_succ, m3Step_z]
      exact ((hwNext_mZ i).const_smul β).add ((hz_m i).mono hF_le_mZ le_rfl |>.const_smul (1 - β))
    have hzNext_L2 : ∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).z i) 2 P := by
      intro i; simp only [m3Run_succ, m3Step_z]
      exact ((hwNext_L2 i).const_smul β).add ((hz_L2 i).const_smul (1 - β))
    have hindQ : ∀ i, ProbabilityTheory.Indep (ℱ k ⊔ mCP k ⊔ mC k) (mQ k i) P := by
      intro i
      have hle_all : ∀ u : Fin 4 ⊕ Fin n, Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u ≤ mΩ
        | Sum.inl 0 => (hle k).1 | Sum.inl 1 => (hle k).2.1 | Sum.inl 2 => (hle k).2.2.1
        | Sum.inl 3 => (hle k).2.2.2.1 | Sum.inr j => (hle k).2.2.2.2 j
      let S : Set (Fin 4 ⊕ Fin n) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
      have hdisj : Disjoint S ({Sum.inr i} : Set (Fin 4 ⊕ Fin n)) := by
        rw [Set.disjoint_singleton_right]; rintro (h | h | h) <;> cases h
      have hsup := indep_iSup_of_disjoint hle_all (hind k) hdisj
      have hleft : ℱ k ⊔ mCP k ⊔ mC k ≤ ⨆ u ∈ S, Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u :=
        sup_le (sup_le
          (le_iSup₂ (f := fun u _ ↦ Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u)
            (Sum.inl 0) (by simp [S]))
          (le_iSup₂ (f := fun u _ ↦ Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u)
            (Sum.inl 1) (by simp [S])))
          (le_iSup₂ (f := fun u _ ↦ Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u)
            (Sum.inl 2) (by simp [S]))
      have hright : mQ k i ≤ ⨆ u ∈ ({Sum.inr i} : Set (Fin 4 ⊕ Fin n)),
          Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u :=
        le_iSup₂ (f := fun u _ ↦ Sum.elim ![ℱ k, mCP k, mC k, mCD k] (mQ k) u) (Sum.inr i) (by simp)
      exact indep_of_indep_of_le hsup hleft hright
    have hgNext := fun i ↦ m3_step_g_meas_memLp (hle k).1 hmZ_le hF_le_mZ (hstep k).1 hmZ_step
      (hstep k).2.2.2.1 (hcoin k).2 hLi (hle k).2.2.2.2 (hstep k).2.2.2.2 hindQ
      (hQ_meas k) (hQ k) hxNext_m hxNext_L2 hz_m hzNext_mZ hg_m hz_L2 hzNext_L2 hg_L2 i
    refine ⟨hxNext_m.mono hmZ_step le_rfl, fun i ↦ (hwNext_mZ i).mono hmZ_step le_rfl,
      fun i ↦ (hzNext_mZ i).mono hmZ_step le_rfl, fun i ↦ ?_,
      hxNext_L2, hwNext_L2, hzNext_L2, fun i ↦ ?_⟩
    · simpa only [m3Run_succ, m3Step_g] using (hgNext i).1
    · simpa only [m3Run_succ, m3Step_g] using (hgNext i).2

/-- Under `IsM3Randomness`, `IsLocalSmooth`, and unbiased compressors `C t i ∈ 𝕌(ω_P)`,
`Q t i ∈ 𝕌(ω_D)`, every iterate `(x^t, w^t, z^t, g^t)` of `M3` is square-integrable. -/
theorem IsM3Randomness.memLp {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {pP pD ω_P ω_D γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hLi : IsLocalSmooth Li f)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i)) (st0 : M3State n d) (t : ℕ) :
    MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) 2 P ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).w i) 2 P) ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).z i) 2 P) ∧
      (∀ i, MemLp (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).g i) 2 P) := by
  rcases isM3Randomness_iff.mp hRand with
    ⟨_, _, _, _, _, _, hle, hstep, hind, hcoin, hC_meas, hQ_meas⟩
  have h := m3Run_measurable_and_memLp (γ := γ) (β := β)
    hle hstep hind hcoin hC_meas hQ_meas hLi hC hQ st0 t
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Adapted `ℱ t`-measurability of `M3` iterates `(x^t, w^t, z^t, g^t)` requiring only
filtration monotonicity and measurability of coins and compressors. -/
theorem m3Run_measurable {Ω : Type*} {n d : ℕ} {γ β : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    {ℱ mCP mC mCD : ℕ → MeasurableSpace Ω} {mQ : ℕ → Fin n → MeasurableSpace Ω}
    (hstep : ∀ t, ℱ t ≤ ℱ (t + 1) ∧ mCP t ≤ ℱ (t + 1) ∧ mC t ≤ ℱ (t + 1) ∧
      mCD t ≤ ℱ (t + 1) ∧ ∀ i, mQ t i ≤ ℱ (t + 1))
    (hcP_meas : ∀ t, @Measurable Ω Bool (mCP t) _ (cP t))
    (hcD_meas : ∀ t, @Measurable Ω Bool (mCD t) _ (cD t))
    (hC_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mC t) _) _ (Function.uncurry (C t i)))
    (hQ_meas : ∀ t i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mQ t i) _) _ (Function.uncurry (Q t i)))
    (st0 : M3State n d) (t : ℕ) :
    @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).w i)) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).z i)) ∧
      (∀ i, @Measurable Ω _ (ℱ t) _ (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).g i)) := by
  induction t with
  | zero =>
    let _ : MeasurableSpace Ω := ℱ 0
    exact ⟨measurable_const (a := st0.x), fun i ↦ measurable_const (a := st0.w i),
      fun i ↦ measurable_const (a := st0.z i), fun i ↦ measurable_const (a := st0.g i)⟩
  | succ k ih =>
    rcases ih with ⟨hx_m, hw_m, hz_m, hg_m⟩
    let _ : MeasurableSpace Ω := ℱ (k + 1)
    have hx' := hx_m.mono (hstep k).1 le_rfl
    have hw' := fun i ↦ (hw_m i).mono (hstep k).1 le_rfl
    have hz' := fun i ↦ (hz_m i).mono (hstep k).1 le_rfl
    have hg' := fun i ↦ (hg_m i).mono (hstep k).1 le_rfl
    have hgAvg : Measurable (fun s ↦ avgVec (fun i ↦ (m3Run f γ β cP cD C Q st0 k s).g i)) := by
      simp only [avgVec_apply]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦ hg' i).const_smul (n : ℝ)⁻¹
    have hx1 : Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).x) := by
      simp only [m3Run_succ, m3Step_x]; exact hx'.sub (hgAvg.const_smul γ)
    have hw1 : ∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).w i) := by
      intro i; simp only [m3Run_succ, m3Step_w]
      have hC' : Measurable (Function.uncurry (C k i)) :=
        (hC_meas k i).mono (prod_measurableSpace_mono (hstep k).2.2.1 le_rfl) le_rfl
      exact Measurable.ite
        (((hcP_meas k).mono (hstep k).2.1 le_rfl) (measurableSet_singleton true))
        hx1 ((hw' i).add (hC'.comp (measurable_id.prodMk (hx1.sub hx'))))
    have hz1 : ∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).z i) := by
      intro i; simp only [m3Run_succ, m3Step_z]
      exact ((hw1 i).const_smul β).add ((hz' i).const_smul (1 - β))
    have hg1 : ∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 (k + 1) s).g i) := by
      intro i; simp only [m3Run_succ, m3Step_g]
      have hQ' : Measurable (Function.uncurry (Q k i)) :=
        (hQ_meas k i).mono (prod_measurableSpace_mono ((hstep k).2.2.2.2 i) le_rfl) le_rfl
      have hgz1 := (TauCeti.measurable_gradient (f i)).comp (hz1 i)
      have hgz0 := (TauCeti.measurable_gradient (f i)).comp (hz' i)
      exact Measurable.ite
        (((hcD_meas k).mono (hstep k).2.2.2.1 le_rfl) (measurableSet_singleton true))
        hgz1 ((hg' i).add (hQ'.comp (measurable_id.prodMk (hgz1.sub hgz0))))
    exact ⟨hx1, hw1, hz1, hg1⟩

/-- Under `IsM3Randomness`, every `M3` iterate `(x^t, w^t, z^t, g^t)` is measurable with
respect to the ambient σ-algebra `mΩ`. -/
theorem IsM3Randomness.measurable_m3Run {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {pP pD γ β : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) (st0 : M3State n d) (t : ℕ) :
    Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).x) ∧
      (∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).w i)) ∧
      (∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).z i)) ∧
      (∀ i, Measurable (fun s ↦ (m3Run f γ β cP cD C Q st0 t s).g i)) := by
  rcases isM3Randomness_iff.mp hRand with
    ⟨_, _, _, _, _, _, hle, hstep, _, hcoin, hC_meas, hQ_meas⟩
  have h := m3Run_measurable (γ := γ) (β := β) (f := f)
    hstep (fun k ↦ (hcoin k).1.measurable) (fun k ↦ (hcoin k).2.measurable) hC_meas hQ_meas st0 t
  exact ⟨h.1.mono (hle t).1 le_rfl, fun i ↦ (h.2.1 i).mono (hle t).1 le_rfl,
    fun i ↦ (h.2.2.1 i).mono (hle t).1 le_rfl, fun i ↦ (h.2.2.2 i).mono (hle t).1 le_rfl⟩

/-! ### 3. Transmitted coordinate counts and expectation bounds -/

private lemma integral_bernoulli_sparse_coords_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d K : ℕ} {p : ℝ}
    {mCoin mComp : ℕ → MeasurableSpace Ω} {coin : ℕ → Ω → Bool}
    {comp : ℕ → Compressor Ω d} {vec : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hcoin : ∀ t, IsBernoulliCoin (mCoin t) P p (coin t)) (hmComp : ∀ t, mComp t ≤ mΩ)
    (hcomp_meas : ∀ t, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mComp t) _) _ (Function.uncurry (comp t)))
    (hvec_meas : ∀ t, Measurable (vec t)) (hSparse : ∀ t, IsSparseCompressor K (comp t))
    (T : ℕ) :
    Integrable (fun s ↦ ((∑ t ∈ Finset.range T,
        if coin t s then d else vecSupportCard (comp t s (vec t s)) : ℕ) : ℝ)) P ∧
      ∫ s, ((∑ t ∈ Finset.range T,
          if coin t s then d else vecSupportCard (comp t s (vec t s)) : ℕ) : ℝ) ∂P ≤
        commCost (bernoulliSparsifierCoords p d K) T := by
  let step : ℕ → Ω → ℕ := fun t s ↦ if coin t s then d else vecSupportCard (comp t s (vec t s))
  have hstep : ∀ t, Integrable (fun s ↦ (step t s : ℝ)) P ∧
      ∫ s, (step t s : ℝ) ∂P ≤ bernoulliSparsifierCoords p d K := by
    intro t
    have hc_m : Measurable (coin t) := (hcoin t).measurable.mono (hcoin t).le le_rfl
    have hC_m : Measurable (Function.uncurry (comp t)) :=
      (hcomp_meas t).mono (prod_measurableSpace_mono (hmComp t) le_rfl) le_rfl
    have hreal_m : Measurable (fun s ↦ (step t s : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (Measurable.ite
        (hc_m (measurableSet_singleton true)) measurable_const
        (measurable_vecSupportCard (hC_m.comp (measurable_id.prodMk (hvec_meas t)))))
    have hint_step : Integrable (fun s ↦ (step t s : ℝ)) P :=
      (integrable_const (d : ℝ)).mono' hreal_m.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; dsimp only [step]
          cases coin t s <;> [exact_mod_cast vecSupportCard_le_dim _; exact le_rfl])
    let S₁ := {s | coin t s = true}; let S₀ := {s | coin t s = false}
    have hm₁ : MeasurableSet S₁ := (hcoin t).le _ ((hcoin t).measurable (measurableSet_singleton _))
    have hm₀ : MeasurableSet S₀ := (hcoin t).le _ ((hcoin t).measurable (measurableSet_singleton _))
    have hub_eq : (fun s ↦ if coin t s then (d : ℝ) else (K : ℝ)) =
        fun s ↦ S₁.indicator (fun _ ↦ (d : ℝ)) s + S₀.indicator (fun _ ↦ (K : ℝ)) s := by
      ext s; cases hcs : coin t s <;> simp [S₁, S₀, hcs]
    have hint₁ : Integrable (S₁.indicator fun _ ↦ (d : ℝ)) P := (integrable_const _).indicator hm₁
    have hint₀ : Integrable (S₀.indicator fun _ ↦ (K : ℝ)) P := (integrable_const _).indicator hm₀
    have hint_ub : Integrable (fun s ↦ if coin t s then (d : ℝ) else (K : ℝ)) P := by
      rw [hub_eq]; exact hint₁.add hint₀
    have hint_eq : ∫ s, (if coin t s then (d : ℝ) else (K : ℝ)) ∂P =
        bernoulliSparsifierCoords p d K := by
      rw [hub_eq, integral_add hint₁ hint₀, integral_indicator_const (d : ℝ) hm₁,
        integral_indicator_const (K : ℝ) hm₀, smul_eq_mul, smul_eq_mul,
        (hcoin t).prob_true, (hcoin t).prob_false, bernoulliSparsifierCoords_apply]
    refine ⟨hint_step, (integral_mono hint_step hint_ub fun s ↦ ?_).trans_eq hint_eq⟩
    cases hcs : coin t s
    · simp only [step, hcs, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (isSparseCompressor_iff.mp (hSparse t)) s _
    · simp [step, hcs]
  have hcast : (fun s ↦ ((∑ t ∈ Finset.range T, step t s : ℕ) : ℝ)) =
      fun s ↦ ∑ t ∈ Finset.range T, (step t s : ℝ) := by ext s; simp [Nat.cast_sum]
  rw [hcast]
  refine ⟨integrable_sum_finset (Finset.range T) fun t _ ↦ (hstep t).1, ?_⟩
  rw [integral_sum_finset (Finset.range T) fun t _ ↦ (hstep t).1]
  calc ∑ t ∈ Finset.range T, ∫ s, (step t s : ℝ) ∂P
      ≤ ∑ _t ∈ Finset.range T, bernoulliSparsifierCoords p d K :=
        Finset.sum_le_sum fun t _ ↦ (hstep t).2
    _ = commCost (bernoulliSparsifierCoords p d K) T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, commCost_apply, mul_comm]

/-- Server-to-worker coordinates sent to worker `i` at step `t` of `MARINA-P`. -/
noncomputable def marinaPS2WStepCoords {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d) (t : ℕ) (i : Fin n) (s : Ω) :
    ℕ :=
  if c t s then d else vecSupportCard
    (C t i s ((marinaPRun f γ c C st0 (t + 1) s).x - (marinaPRun f γ c C st0 t s).x))

theorem marinaPS2WStepCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (c : ℕ → Ω → Bool) (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d)
    (t : ℕ) (i : Fin n) :
    marinaPS2WStepCoords f γ c C st0 t i = fun s ↦ if c t s then d else vecSupportCard
      (C t i s ((marinaPRun f γ c C st0 (t + 1) s).x - (marinaPRun f γ c C st0 t s).x)) := by
  ext s; unfold marinaPS2WStepCoords; rfl

@[simp] theorem marinaPS2WStepCoords_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d) (t : ℕ) (i : Fin n) (s : Ω) :
    marinaPS2WStepCoords f γ c C st0 t i s = if c t s then d else vecSupportCard
      (C t i s ((marinaPRun f γ c C st0 (t + 1) s).x - (marinaPRun f γ c C st0 t s).x)) := by
  unfold marinaPS2WStepCoords; rfl

/-- Pointwise coordinate bound for `marinaPS2WStepCoords` under `K`-sparsity. -/
theorem marinaPS2WStepCoords_le_of_sparse {Ω : Type*} {n d K : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {γ : ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d} {t : ℕ} {i : Fin n}
    (hSparse : IsSparseCompressor K (C t i)) (st0 : MarinaPState n d) (s : Ω) :
    marinaPS2WStepCoords f γ c C st0 t i s ≤ if c t s then d else K := by
  rw [marinaPS2WStepCoords_apply]; cases c t s
  · exact (isSparseCompressor_iff.mp hSparse) s _
  · exact le_rfl

/-- Total server-to-worker coordinates sent to worker `i` over `T` steps of `MARINA-P`. -/
noncomputable def marinaPS2WTotalCoords {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d) (T : ℕ) (i : Fin n) (s : Ω) :
    ℕ :=
  ∑ t ∈ Finset.range T, marinaPS2WStepCoords f γ c C st0 t i s

theorem marinaPS2WTotalCoords_def {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d) (T : ℕ) (i : Fin n) :
    marinaPS2WTotalCoords f γ c C st0 T i =
      fun s ↦ ∑ t ∈ Finset.range T, marinaPS2WStepCoords f γ c C st0 t i s := by
  ext s; unfold marinaPS2WTotalCoords; rfl

@[simp] theorem marinaPS2WTotalCoords_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (c : ℕ → Ω → Bool)
    (C : ℕ → Fin n → Compressor Ω d) (st0 : MarinaPState n d) (T : ℕ) (i : Fin n) (s : Ω) :
    marinaPS2WTotalCoords f γ c C st0 T i s =
      ∑ t ∈ Finset.range T, marinaPS2WStepCoords f γ c C st0 t i s := by
  unfold marinaPS2WTotalCoords; rfl

/-- Expected total server-to-worker coordinates sent to worker `i` in `T` steps of `MARINA-P`
is integrable and at most `commCost (bernoulliSparsifierCoords p d K) T`. -/
theorem integral_marinaPS2WTotalCoords_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d K : ℕ} {p γ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℕ → Ω → Bool} {C : ℕ → Fin n → Compressor Ω d}
    (hRand : IsMarinaPRandomness P p c C) (hSparse : ∀ t i, IsSparseCompressor K (C t i))
    (st0 : MarinaPState n d) (T : ℕ) (i : Fin n) :
    Integrable (fun s ↦ (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ)) P ∧
      ∫ s, (marinaPS2WTotalCoords f γ c C st0 T i s : ℝ) ∂P ≤
        commCost (bernoulliSparsifierCoords p d K) T := by
  rcases isMarinaPRandomness_iff.mp hRand with ⟨_, _, _, _, hle, _, _, hcoin, hC_meas⟩
  have hm := fun t ↦ (hRand.measurable_marinaPRun (f := f) (γ := γ) st0 t).1
  have hres := integral_bernoulli_sparse_coords_le hcoin (fun t ↦ (hle t).2.2)
    (fun t ↦ hC_meas t i) (fun t ↦ show Measurable fun s ↦
      (marinaPRun f γ c C st0 (t + 1) s).x - (marinaPRun f γ c C st0 t s).x from
      (hm (t + 1)).sub (hm t)) (fun t ↦ hSparse t i) T
  simpa only [marinaPS2WTotalCoords_apply, marinaPS2WStepCoords_apply] using hres

/-- Server-to-worker coordinates sent to worker `i` at step `t` of `M3`. -/
noncomputable def m3S2WStepCoords {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (t : ℕ) (i : Fin n) (s : Ω) : ℕ :=
  if cP t s then d else vecSupportCard
    (C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x))

theorem m3S2WStepCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (t : ℕ) (i : Fin n) :
    m3S2WStepCoords f γ β cP cD C Q st0 t i = fun s ↦ if cP t s then d else vecSupportCard
      (C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
        (m3Run f γ β cP cD C Q st0 t s).x)) := by
  ext s; unfold m3S2WStepCoords; rfl

@[simp] theorem m3S2WStepCoords_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : ℝ) (cP cD : ℕ → Ω → Bool)
    (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d) (t : ℕ) (i : Fin n) (s : Ω) :
    m3S2WStepCoords f γ β cP cD C Q st0 t i s = if cP t s then d else vecSupportCard
      (C t i s ((m3Run f γ β cP cD C Q st0 (t + 1) s).x -
        (m3Run f γ β cP cD C Q st0 t s).x)) := by
  unfold m3S2WStepCoords; rfl

/-- Total server-to-worker coordinates sent to worker `i` over `T` steps of `M3`. -/
noncomputable def m3S2WCoords {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) (s : Ω) : ℕ :=
  ∑ t ∈ Finset.range T, m3S2WStepCoords f γ β cP cD C Q st0 t i s

theorem m3S2WCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) :
    m3S2WCoords f γ β cP cD C Q st0 T i =
      fun s ↦ ∑ t ∈ Finset.range T, m3S2WStepCoords f γ β cP cD C Q st0 t i s := by
  ext s; unfold m3S2WCoords; rfl

@[simp] theorem m3S2WCoords_apply {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) (s : Ω) :
    m3S2WCoords f γ β cP cD C Q st0 T i s =
      ∑ t ∈ Finset.range T, m3S2WStepCoords f γ β cP cD C Q st0 t i s := by
  unfold m3S2WCoords; rfl

/-- Worker-to-server coordinates sent by worker `i` at step `t` of `M3`. -/
noncomputable def m3W2SStepCoords {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (t : ℕ) (i : Fin n) (s : Ω) : ℕ :=
  if cD t s then d else vecSupportCard (Q t i s
    (gradient (f i) ((m3Run f γ β cP cD C Q st0 (t + 1) s).z i) -
      gradient (f i) ((m3Run f γ β cP cD C Q st0 t s).z i)))

theorem m3W2SStepCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (t : ℕ) (i : Fin n) :
    m3W2SStepCoords f γ β cP cD C Q st0 t i = fun s ↦ if cD t s then d else vecSupportCard
      (Q t i s (gradient (f i) ((m3Run f γ β cP cD C Q st0 (t + 1) s).z i) -
        gradient (f i) ((m3Run f γ β cP cD C Q st0 t s).z i))) := by
  ext s; unfold m3W2SStepCoords; rfl

@[simp] theorem m3W2SStepCoords_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : ℝ) (cP cD : ℕ → Ω → Bool)
    (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d) (t : ℕ) (i : Fin n) (s : Ω) :
    m3W2SStepCoords f γ β cP cD C Q st0 t i s = if cD t s then d else vecSupportCard
      (Q t i s (gradient (f i) ((m3Run f γ β cP cD C Q st0 (t + 1) s).z i) -
        gradient (f i) ((m3Run f γ β cP cD C Q st0 t s).z i))) := by
  unfold m3W2SStepCoords; rfl

/-- Total worker-to-server coordinates sent by worker `i` over `T` steps of `M3`. -/
noncomputable def m3W2SCoords {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) (s : Ω) : ℕ :=
  ∑ t ∈ Finset.range T, m3W2SStepCoords f γ β cP cD C Q st0 t i s

theorem m3W2SCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) :
    m3W2SCoords f γ β cP cD C Q st0 T i =
      fun s ↦ ∑ t ∈ Finset.range T, m3W2SStepCoords f γ β cP cD C Q st0 t i s := by
  ext s; unfold m3W2SCoords; rfl

@[simp] theorem m3W2SCoords_apply {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) (s : Ω) :
    m3W2SCoords f γ β cP cD C Q st0 T i s =
      ∑ t ∈ Finset.range T, m3W2SStepCoords f γ β cP cD C Q st0 t i s := by
  unfold m3W2SCoords; rfl

/-- Total bidirectional coordinates sent for worker `i` over `T` steps of `M3`. -/
noncomputable def m3TotalCommCoords {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : ℝ) (cP cD : ℕ → Ω → Bool)
    (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d) (T : ℕ) (i : Fin n) (s : Ω) : ℕ :=
  m3S2WCoords f γ β cP cD C Q st0 T i s + m3W2SCoords f γ β cP cD C Q st0 T i s

theorem m3TotalCommCoords_def {Ω : Type*} {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ β : ℝ) (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d)
    (T : ℕ) (i : Fin n) :
    m3TotalCommCoords f γ β cP cD C Q st0 T i = fun s ↦
      m3S2WCoords f γ β cP cD C Q st0 T i s + m3W2SCoords f γ β cP cD C Q st0 T i s := by
  ext s; unfold m3TotalCommCoords; rfl

@[simp] theorem m3TotalCommCoords_apply {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : ℝ) (cP cD : ℕ → Ω → Bool)
    (C Q : ℕ → Fin n → Compressor Ω d) (st0 : M3State n d) (T : ℕ) (i : Fin n) (s : Ω) :
    m3TotalCommCoords f γ β cP cD C Q st0 T i s =
      m3S2WCoords f γ β cP cD C Q st0 T i s + m3W2SCoords f γ β cP cD C Q st0 T i s := by
  unfold m3TotalCommCoords; rfl

/-- Expected total server-to-worker coordinates sent to worker `i` in `T` steps of `M3`
is integrable and at most `commCost (bernoulliSparsifierCoords pP d KP) T`. -/
theorem integral_m3S2WCoords_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d KP : ℕ} {pP pD γ β : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hSparseC : ∀ t i, IsSparseCompressor KP (C t i))
    (st0 : M3State n d) (T : ℕ) (i : Fin n) :
    Integrable (fun s ↦ (m3S2WCoords f γ β cP cD C Q st0 T i s : ℝ)) P ∧
      ∫ s, (m3S2WCoords f γ β cP cD C Q st0 T i s : ℝ) ∂P ≤
        commCost (bernoulliSparsifierCoords pP d KP) T := by
  rcases isM3Randomness_iff.mp hRand with ⟨_, _, _, _, _, _, hle, _, _, hcoin, hC_meas, _⟩
  have hm := fun t ↦ (hRand.measurable_m3Run (f := f) (γ := γ) (β := β) st0 t).1
  have hres := integral_bernoulli_sparse_coords_le (fun t ↦ (hcoin t).1) (fun t ↦ (hle t).2.2.1)
    (fun t ↦ hC_meas t i) (fun t ↦ show Measurable fun s ↦
      (m3Run f γ β cP cD C Q st0 (t + 1) s).x - (m3Run f γ β cP cD C Q st0 t s).x from
      (hm (t + 1)).sub (hm t)) (fun t ↦ hSparseC t i) T
  simpa only [m3S2WCoords_apply, m3S2WStepCoords_apply] using hres

/-- Expected total worker-to-server coordinates sent by worker `i` in `T` steps of `M3`
is integrable and at most `commCost (bernoulliSparsifierCoords pD d KQ) T`. -/
theorem integral_m3W2SCoords_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d KQ : ℕ} {pP pD γ β : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hSparseQ : ∀ t i, IsSparseCompressor KQ (Q t i))
    (st0 : M3State n d) (T : ℕ) (i : Fin n) :
    Integrable (fun s ↦ (m3W2SCoords f γ β cP cD C Q st0 T i s : ℝ)) P ∧
      ∫ s, (m3W2SCoords f γ β cP cD C Q st0 T i s : ℝ) ∂P ≤
        commCost (bernoulliSparsifierCoords pD d KQ) T := by
  rcases isM3Randomness_iff.mp hRand with ⟨_, _, _, _, _, _, hle, _, _, hcoin, _, hQ_meas⟩
  have hm := fun t ↦ (hRand.measurable_m3Run (f := f) (γ := γ) (β := β) st0 t).2.2.1 i
  have hres := integral_bernoulli_sparse_coords_le (fun t ↦ (hcoin t).2)
    (fun t ↦ (hle t).2.2.2.2 i) (fun t ↦ hQ_meas t i)
    (fun t ↦ show Measurable fun s ↦
        gradient (f i) ((m3Run f γ β cP cD C Q st0 (t + 1) s).z i) -
          gradient (f i) ((m3Run f γ β cP cD C Q st0 t s).z i) from
      ((TauCeti.measurable_gradient (f i)).comp (hm (t + 1))).sub
        ((TauCeti.measurable_gradient (f i)).comp (hm t))) (fun t ↦ hSparseQ t i) T
  simpa only [m3W2SCoords_apply, m3W2SStepCoords_apply] using hres

/-- Expected total bidirectional coordinates communicated for worker `i` in `T` steps of `M3`
is integrable and at most the sum of server-to-worker and worker-to-server `commCost` bounds. -/
theorem integral_m3TotalCommCoords_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d KP KQ : ℕ} {pP pD γ β : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) (hSparseC : ∀ t i, IsSparseCompressor KP (C t i))
    (hSparseQ : ∀ t i, IsSparseCompressor KQ (Q t i)) (st0 : M3State n d) (T : ℕ) (i : Fin n) :
    Integrable (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q st0 T i s : ℝ)) P ∧
      ∫ s, (m3TotalCommCoords f γ β cP cD C Q st0 T i s : ℝ) ∂P ≤
        commCost (bernoulliSparsifierCoords pP d KP) T +
          commCost (bernoulliSparsifierCoords pD d KQ) T := by
  obtain ⟨hInt1, hLe1⟩ :=
    integral_m3S2WCoords_le (f := f) (γ := γ) (β := β) hRand hSparseC st0 T i
  obtain ⟨hInt2, hLe2⟩ :=
    integral_m3W2SCoords_le (f := f) (γ := γ) (β := β) hRand hSparseQ st0 T i
  have heq : (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q st0 T i s : ℝ)) =
      fun s ↦ (m3S2WCoords f γ β cP cD C Q st0 T i s : ℝ) +
        (m3W2SCoords f γ β cP cD C Q st0 T i s : ℝ) := by ext s; simp [m3TotalCommCoords_apply]
  rw [heq]
  exact ⟨hInt1.add hInt2, (integral_add hInt1 hInt2).le.trans (add_le_add hLe1 hLe2)⟩

end Papers.arxiv_2402_06412
