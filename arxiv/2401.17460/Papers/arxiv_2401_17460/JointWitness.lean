module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.Convergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Degenerate Joint Inhabitation Witness for 1P-ZOFL

This module constructs a concrete $d = 2, N = 2$ probability space $(\Omega, \mathcal{F}, P)$,
filtration, smooth nonconvex objectives $F_i(\theta) = 1 - \cos(\theta_i)$, time-correlated
Gaussian channels $h_{i,t} \sim \mathcal{N}(0, 1)$, Rademacher uplink noises, Rademacher
perturbations, and power-law step sizes satisfying every standing assumption (`NoiseAssumption`,
`PerturbationAssumption`, `LocalLossAssumption`, `ObjectiveSmoothnessAssumption`,
`StepSizeAssumption`, `ChannelModelAssumption`, `RoundIndependenceAssumption`, `IsZoflIterate`,
and `MemLp θInit 2 P`) simultaneously (`exists_joint_zofl_system`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2401_17460

section JointWitness

private inductive WitnessIdx : Type
  | chan (i : Fin 2) (k : ℕ)
  | noise (i : Fin 2) (t : ℕ)
  | pert (j : Fin 2) (k : ℕ)
  deriving DecidableEq

private instance : Countable WitnessIdx := by
  refine Function.Injective.countable
    (f := fun idx : WitnessIdx ↦
      match idx with
      | .chan i k => Sum.inl (i, k)
      | .noise i t => Sum.inr (Sum.inl (i, t))
      | .pert j k => Sum.inr (Sum.inr (j, k))) fun a b hab ↦ ?_
  cases a <;> cases b <;> simp at hab <;> simp [hab]

private def WitnessFiber : WitnessIdx → Type
  | .chan _ _ => ℝ
  | .noise _ _ => Bool
  | .pert _ _ => Bool

private instance (a : WitnessIdx) : MeasurableSpace (WitnessFiber a) := by
  cases a
  · exact inferInstanceAs (MeasurableSpace ℝ)
  · exact ⊤
  · exact ⊤

private def stdGaussMeasure : Measure ℝ :=
  gaussianReal 0 (1 : ℝ≥0)

private def boolFairMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure boolFairMeasure where
  measure_univ := by
    simp only [boolFairMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private def witnessCoordMeasure : (a : WitnessIdx) → Measure (WitnessFiber a)
  | .chan _ _ => stdGaussMeasure
  | .noise _ _ => boolFairMeasure
  | .pert _ _ => boolFairMeasure

private instance (a : WitnessIdx) : IsProbabilityMeasure (witnessCoordMeasure a) := by
  cases a
  · exact inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (1 : ℝ≥0)))
  · exact inferInstanceAs (IsProbabilityMeasure boolFairMeasure)
  · exact inferInstanceAs (IsProbabilityMeasure boolFairMeasure)

private def witnessRoundOf : WitnessIdx → ℕ
  | .chan _ k => k
  | .noise _ t => t / 2
  | .pert _ k => k

private def noiseVal : Bool → ℝ
  | true => 1
  | false => -1

private def pertVal : Bool → ℝ
  | true => (Real.sqrt 2)⁻¹
  | false => -(Real.sqrt 2)⁻¹

private abbrev WitnessOmega : Type := ∀ a : WitnessIdx, WitnessFiber a

private def evalChan (i : Fin 2) (k : ℕ) (ω : WitnessOmega) : ℝ :=
  ω (.chan i k)

private def evalNoise (i : Fin 2) (t : ℕ) (ω : WitnessOmega) : Bool :=
  ω (.noise i t)

private def evalPert (j : Fin 2) (k : ℕ) (ω : WitnessOmega) : Bool :=
  ω (.pert j k)

private lemma measurable_evalChan (i : Fin 2) (k : ℕ) : Measurable (evalChan i k) :=
  measurable_pi_apply (WitnessIdx.chan i k)

private lemma measurable_evalNoise (i : Fin 2) (t : ℕ) : Measurable (evalNoise i t) :=
  measurable_pi_apply (WitnessIdx.noise i t)

private lemma measurable_evalPert (j : Fin 2) (k : ℕ) : Measurable (evalPert j k) :=
  measurable_pi_apply (WitnessIdx.pert j k)

private lemma map_evalChan (i : Fin 2) (k : ℕ) :
    Measure.map (evalChan i k) (Measure.infinitePi witnessCoordMeasure) = stdGaussMeasure :=
  Measure.infinitePi_map_eval witnessCoordMeasure (WitnessIdx.chan i k)

private lemma map_evalNoise (i : Fin 2) (t : ℕ) :
    Measure.map (evalNoise i t) (Measure.infinitePi witnessCoordMeasure) = boolFairMeasure :=
  Measure.infinitePi_map_eval witnessCoordMeasure (WitnessIdx.noise i t)

private lemma map_evalPert (j : Fin 2) (k : ℕ) :
    Measure.map (evalPert j k) (Measure.infinitePi witnessCoordMeasure) = boolFairMeasure :=
  Measure.infinitePi_map_eval witnessCoordMeasure (WitnessIdx.pert j k)

private lemma measurable_toEuclidean2 :
    Measurable ((WithLp.equiv 2 (Fin 2 → ℝ)).symm :
      (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by
  have heq : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm :
      (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i
    fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  exact (((continuous_apply 0).smul continuous_const).add
    ((continuous_apply 1).smul continuous_const)).measurable

/-- **Joint Non-Vacuity Witness**: There exists a non-degenerate $d = 2, N = 2$ probability space
$(\Omega, \mathcal{F}, P)$ with smooth bounded nonconvex objectives
$F_i(\theta) = 1 - \cos(\theta_i)$ ($\beta_3 = 1$, $C = 2$, $\theta^* = 0$), exact Gaussian
channels $h_{i,t} \sim \mathcal{N}(0, 1)$ ($\sigma_h = 1, K_{hh} = 1$), Rademacher uplink noises
($\sigma_n = 1$), Rademacher perturbations ($\beta_1 = 1/2, \beta_2 = 1$), and power-law step sizes
satisfying all standing assumptions (`NoiseAssumption`, `PerturbationAssumption`,
`LocalLossAssumption`, `ObjectiveSmoothnessAssumption`, `StepSizeAssumption`,
`ChannelModelAssumption`, `RoundIndependenceAssumption`, `IsZoflIterate`, and `MemLp θInit 2 P`)
simultaneously. -/
theorem exists_joint_zofl_system :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ) (D : Fin 2 → Measure Unit)
      (Fᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ) (θStar : EuclideanSpace ℝ (Fin 2))
      (α γ : ℕ → ℝ) (h n : Fin 2 → ℕ → Ω → ℝ) (sData : Fin 2 → ℕ → Ω → Unit)
      (Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (θInit : Ω → EuclideanSpace ℝ (Fin 2)),
      NoiseAssumption P n 1 ∧
      PerturbationAssumption P Φ (1 / 2 : ℝ) 1 ∧
      LocalLossAssumption f D Fᵢ 2 ∧
      ObjectiveSmoothnessAssumption Fᵢ F θStar 1 ∧
      StepSizeAssumption α γ ∧
      ChannelModelAssumption P h 1 1 ∧
      RoundIndependenceAssumption P ℱ D h n sData Φ θInit ∧
      IsZoflIterate f 1 α γ h n sData Φ θInit θ ∧
      MemLp θInit 2 P := by
  let Ω := WitnessOmega
  let P : Measure Ω := Measure.infinitePi witnessCoordMeasure
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ ⨆ (a : WitnessIdx) (_ : witnessRoundOf a < k),
        MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
      mono' := fun i j hij ↦ iSup₂_mono' fun a ha ↦ ⟨a, lt_of_lt_of_le ha hij, le_rfl⟩
      le' := fun k ↦ iSup₂_le fun a _ ↦ (measurable_pi_apply a).comap_le }
  let Fᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i θ ↦ 1 - Real.cos (θ i)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := globalObjective Fᵢ
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → Unit → ℝ := fun i θ _ ↦ Fᵢ i θ
  let D : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
  let α : ℕ → ℝ := fun k ↦ (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))
  let γ : ℕ → ℝ := fun k ↦ (1 + (k : ℝ)) ^ (-(1 / 8 : ℝ))
  let h : Fin 2 → ℕ → Ω → ℝ := fun i t ω ↦ evalChan i (t / 2) ω
  let n : Fin 2 → ℕ → Ω → ℝ := fun i t ω ↦ noiseVal (evalNoise i t ω)
  let sData : Fin 2 → ℕ → Ω → Unit := fun _ _ _ ↦ ()
  let Φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ pertVal (evalPert j k ω)
  let θInit : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 : ℝ)
  let θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := zoflIterate f 1 α γ h n sData Φ θInit
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, f, D, Fᵢ, F, 0, α, γ, h, n, sData, Φ, θ,
    θInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zoflIterate_isZoflIterate f 1 α γ h n sData Φ θInit,
    memLp_const _⟩
  · -- 1. NoiseAssumption
    have hn_meas : ∀ i t, Measurable (n i t) := fun i t ↦
      (measurable_of_finite noiseVal).comp (measurable_evalNoise i t)
    refine ⟨zero_le_one, hn_meas, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, ?_⟩
    · refine MemLp.of_bound (hn_meas i t).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
      cases h_ev : evalNoise i t ω <;> simp [n, noiseVal, h_ev]
    · have heq : n i t = fun ω ↦ noiseVal (evalNoise i t ω) := rfl
      rw [heq, ← integral_map (measurable_evalNoise i t).aemeasurable
        (measurable_of_finite noiseVal).aestronglyMeasurable, map_evalNoise,
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [boolFairMeasure, Measure.real, noiseVal]
    · have heq : (fun ω ↦ (n i t ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; cases h_ev : evalNoise i t ω <;> simp [n, noiseVal, h_ev]
      rw [heq, integral_const, probReal_univ, one_smul, one_pow]
    · have hbase : iIndepFun (fun a : WitnessIdx ↦ fun ω : Ω ↦ ω a) P :=
        iIndepFun_infinitePi fun a ↦ measurable_id
      have hsub : iIndepFun (fun p : Fin 2 × ℕ ↦ evalNoise p.1 p.2) P :=
        hbase.precomp (g := fun p : Fin 2 × ℕ ↦ WitnessIdx.noise p.1 p.2) fun p q hpq ↦ by
          rcases p with ⟨i₁, t₁⟩
          rcases q with ⟨i₂, t₂⟩
          cases hpq
          rfl
      exact hsub.comp (fun _ ↦ noiseVal) fun _ ↦ measurable_of_finite noiseVal
  · -- 2. PerturbationAssumption
    have hΦ_meas : ∀ k, Measurable (Φ k) := fun k ↦
      measurable_toEuclidean2.comp
        (measurable_pi_iff.mpr fun j ↦
          (measurable_of_finite pertVal).comp (measurable_evalPert j k))
    have hsqrt2_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    convert rademacher_perturbation_valid (P := P) hΦ_meas
      (fun k j ω ↦ by
        simp only [Φ, WithLp.equiv_symm_apply]
        cases evalPert j k ω <;> simp [pertVal])
      (fun k j ↦ ?_)
      (fun k ↦ ?_) using 1
    · norm_num
    · have hset_pos : {ω : Ω | Φ k ω j = (Real.sqrt 2)⁻¹} = evalPert j k ⁻¹' {true} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Φ,
          WithLp.equiv_symm_apply]
        cases h_ev : evalPert j k ω <;> simp [pertVal]
        linarith
      have hset_neg : {ω : Ω | Φ k ω j = -(Real.sqrt 2)⁻¹} = evalPert j k ⁻¹' {false} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Φ,
          WithLp.equiv_symm_apply]
        cases h_ev : evalPert j k ω <;> simp [pertVal]
        linarith
      constructor
      · simp only [Nat.cast_ofNat]
        rw [hset_pos, Measure.real_def,
          ← Measure.map_apply (measurable_evalPert j k) (measurableSet_singleton true),
          map_evalPert]
        simp [boolFairMeasure]
      · simp only [Nat.cast_ofNat]
        rw [hset_neg, Measure.real_def,
          ← Measure.map_apply (measurable_evalPert j k) (measurableSet_singleton false),
          map_evalPert]
        simp [boolFairMeasure]
    · have hproj : (fun j : Fin 2 ↦ fun ω ↦ Φ k ω j) =
          fun j : Fin 2 ↦ fun ω ↦ pertVal (evalPert j k ω) := by
        ext j ω; simp [Φ]
      rw [hproj]
      have hbase : iIndepFun (fun a : WitnessIdx ↦ fun ω : Ω ↦ ω a) P :=
        iIndepFun_infinitePi fun a ↦ measurable_id
      have hsub : iIndepFun (fun j : Fin 2 ↦ evalPert j k) P :=
        hbase.precomp (g := fun j : Fin 2 ↦ WitnessIdx.pert j k) fun a b hab ↦ by
          cases hab; rfl
      exact hsub.comp (fun _ ↦ pertVal) fun _ ↦ measurable_of_finite pertVal
  · -- 3. LocalLossAssumption
    refine ⟨by norm_num, fun _ ↦ inferInstance, fun i ↦ ?_, fun i θ _ ↦ ?_, fun i _ ↦ ?_,
      fun i θ ↦ by simp [expectedLocalLoss_def, f, D]⟩
    · exact (continuous_const.sub (Real.continuous_cos.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.comp continuous_fst))).measurable
    · dsimp only [f, Fᵢ]
      have h1 := Real.neg_one_le_cos (θ i)
      have h2 := Real.cos_le_one (θ i)
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      dsimp only [f, Fᵢ]
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      have hcos : |(1 - Real.cos (x i)) - (1 - Real.cos (y i))| ≤ |x i - y i| := by
        have heq : (1 - Real.cos (x i)) - (1 - Real.cos (y i)) =
            -(Real.cos (x i) - Real.cos (y i)) := by ring
        rw [heq, abs_neg]
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x i) (y i)
      have hcoord : |x i - y i| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      exact hcos.trans hcoord
  · -- 4. ObjectiveSmoothnessAssumption
    refine ⟨zero_lt_one, fun _ ↦ rfl, fun i ↦ ?_, fun i θ ↦ ?_, fun θ _ ↦ ?_⟩
    · have hproj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff
      exact contDiff_const.sub (Real.contDiff_cos.comp hproj)
    · let eᵢ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      have hhasgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
          HasGradientAt (Fᵢ i) (Real.sin (x i) • eᵢ) x := by
        intro x
        rw [hasGradientAt_iff_hasFDerivAt]
        have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x i)) (x i) := by
          simpa using (Real.hasDerivAt_cos (x i)).const_sub 1
        have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).toContinuousLinearMap x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt
        have hcomp : HasFDerivAt (Fᵢ i)
            (Real.sin (x i) •
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).toContinuousLinearMap) x :=
          HasDerivAt.comp_hasFDerivAt (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) x hd1 hd2
        convert hcomp using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
        simp [eᵢ, EuclideanSpace.inner_single_left]
      have hgrad_eq : gradient (Fᵢ i) = fun x ↦ Real.sin (x i) • eᵢ :=
        funext fun x ↦ (hhasgrad x).gradient
      have hfderiv2 : fderiv ℝ (gradient (Fᵢ i)) θ =
          (Real.cos (θ i) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).toContinuousLinearMap).smulRight eᵢ := by
        rw [hgrad_eq]
        have hd1 : HasDerivAt Real.sin (Real.cos (θ i)) (θ i) := Real.hasDerivAt_sin (θ i)
        have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).toContinuousLinearMap θ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt
        exact ((hd1.comp_hasFDerivAt θ hd2).smul_const eᵢ).fderiv
      rw [hfderiv2]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
      have heᵢ : ‖eᵢ‖ = 1 := by simp [eᵢ]
      have hcos : |Real.cos (θ i)| ≤ 1 := Real.abs_cos_le_one (θ i)
      have hv : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      rw [heᵢ, mul_one]
      calc
        |Real.cos (θ i)| * |v i| ≤ 1 * ‖v‖ :=
          mul_le_mul hcos hv (abs_nonneg _) zero_le_one
        _ = ‖v‖ := one_mul _
    · simp only [F, globalObjective_apply, Fᵢ]
      have h0 : ∑ i : Fin 2, (1 - Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) i)) = 0 := by simp
      rw [h0]
      exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (Real.cos_le_one _)
  · -- 5. StepSizeAssumption
    simpa [α, γ] using powerLaw_stepSizes_valid (α₀ := 1) (γ₀ := 1) (υ₁ := 3 / 4) (υ₂ := 1 / 8)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- 6. ChannelModelAssumption (exact Gaussian N(0, 1))
    have hh_meas : ∀ i t, Measurable (h i t) := fun i t ↦ measurable_evalChan i (t / 2)
    have hm_diag : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
    refine ⟨zero_lt_one, zero_lt_one, by norm_num, hh_meas, fun i k ↦ ?_, fun i j k hij ↦ ?_⟩
    · have hdiv0 : (2 * k) / 2 = k := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiag : (fun ω : Ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) =
          (fun x : ℝ ↦ (x, x)) ∘ evalChan i k := by
        ext ω <;> simp [h, hdiv0, hdiv1]
      rw [hdiag, ← Measure.map_map hm_diag (measurable_evalChan i k), map_evalChan,
        correlatedGaussianLaw_def]
      simp only [one_pow, div_one, sub_self, Real.sqrt_zero, one_mul, zero_mul, add_zero]
      have hcomp : (fun p : ℝ × ℝ ↦ (p.1, p.1)) = (fun x : ℝ ↦ (x, x)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_diag measurable_fst]
      have : IsProbabilityMeasure stdGaussMeasure :=
        inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 (1 : ℝ≥0)))
      change Measure.map (fun x : ℝ ↦ (x, x)) stdGaussMeasure =
        Measure.map (fun x : ℝ ↦ (x, x)) (Measure.map Prod.fst
          (stdGaussMeasure.prod stdGaussMeasure))
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · have hind := (iIndepFun_infinitePi (P := witnessCoordMeasure)
        (fun a : WitnessIdx ↦ measurable_id)).indepFun
        (show WitnessIdx.chan i ((2 * k) / 2) ≠ WitnessIdx.chan j ((2 * k) / 2) by
          intro heq; cases heq; exact hij rfl)
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiv0 : (2 * k) / 2 = k := by omega
      have heq_i : (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) =
          (fun x : ℝ ↦ (x, x)) ∘ evalChan i ((2 * k) / 2) := by
        ext ω <;> dsimp only [h, evalChan, Function.comp_apply]; rw [hdiv0, hdiv1]
      have heq_j : (fun ω ↦ (h j (2 * k) ω, h j (2 * k + 1) ω)) =
          (fun x : ℝ ↦ (x, x)) ∘ evalChan j ((2 * k) / 2) := by
        ext ω <;> dsimp only [h, evalChan, Function.comp_apply]; rw [hdiv0, hdiv1]
      rw [heq_i, heq_j]
      exact hind.comp hm_diag hm_diag
  · -- 7. RoundIndependenceAssumption
    have hcoord_ind : iIndep (fun a : WitnessIdx ↦
        MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance) P :=
      (iIndepFun_infinitePi (P := witnessCoordMeasure)
        (fun a : WitnessIdx ↦ measurable_id)).iIndep
    have hcoord_le : ∀ a : WitnessIdx,
        MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance ≤
          (inferInstance : MeasurableSpace Ω) :=
      fun a ↦ (measurable_pi_apply a).comap_le
    have hmeas_coord : ∀ (m : MeasurableSpace Ω) (a : WitnessIdx),
        MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance ≤ m →
          Measurable[m] (fun ω : Ω ↦ ω a) :=
      fun m a hle ↦ (comap_measurable (fun ω : Ω ↦ ω a)).mono hle le_rfl
    have hdiv0 : ∀ k : ℕ, (2 * k) / 2 = k := fun k ↦ by omega
    have hdiv1 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
    refine ⟨stronglyMeasurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ by simp [sData, D],
      fun k i ↦ hmeas_coord (ℱ (k + 1)) (.chan i (2 * k / 2))
        (le_iSup₂_of_le (.chan i (2 * k / 2)) (by simp [witnessRoundOf, hdiv0]) le_rfl),
      fun k i ↦ hmeas_coord (ℱ (k + 1)) (.chan i ((2 * k + 1) / 2))
        (le_iSup₂_of_le (.chan i ((2 * k + 1) / 2)) (by simp [witnessRoundOf, hdiv1]) le_rfl),
      fun k i ↦ (measurable_of_finite noiseVal).comp
        (hmeas_coord (ℱ (k + 1)) (.noise i (2 * k))
          (le_iSup₂_of_le (.noise i (2 * k)) (by simp [witnessRoundOf, hdiv0]) le_rfl)),
      fun k i ↦ (measurable_of_finite noiseVal).comp
        (hmeas_coord (ℱ (k + 1)) (.noise i (2 * k + 1))
          (le_iSup₂_of_le (.noise i (2 * k + 1)) (by simp [witnessRoundOf, hdiv1]) le_rfl)),
      fun _ _ ↦ measurable_const,
      fun k ↦ measurable_toEuclidean2.comp
        (@measurable_pi_iff _ _ _ (ℱ (k + 1)) _ _ |>.mpr fun j ↦
          (measurable_of_finite pertVal).comp
            (hmeas_coord (ℱ (k + 1)) (.pert j k)
              (le_iSup₂_of_le (.pert j k) (by simp [witnessRoundOf]) le_rfl))),
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ ?_⟩
    · -- Independence of round-k tuple from ℱ k
      let S_k : Set WitnessIdx := {a | witnessRoundOf a = k}
      let T_k : Set WitnessIdx := {a | witnessRoundOf a < k}
      have hdisj : Disjoint S_k T_k := Set.disjoint_left.mpr fun a ha1 ha2 ↦ by
        simp only [S_k, T_k, Set.mem_ofPred_eq] at ha1 ha2
        omega
      have hind_ST := indep_iSup_of_disjoint hcoord_le hcoord_ind hdisj
      have hm_le :
          MeasurableSpace.comap
            (fun ω : Ω ↦
              (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
               fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
               Φ k ω, fun i ↦ sData i (2 * k + 1) ω))
            inferInstance ≤
          ⨆ a ∈ S_k, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance := by
        let mS := ⨆ a ∈ S_k, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
        have hm_sup : Measurable[mS]
            (fun ω : Ω ↦
              (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
               fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
               Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) := by
          refine Measurable.prodMk ?_
            (Measurable.prodMk ?_
              (Measurable.prodMk ?_ (@measurable_const _ _ _ mS (fun _ ↦ ()))))
          · refine @measurable_pi_iff _ _ _ mS _ _ |>.mpr fun i ↦ Measurable.prodMk ?_ ?_
            · exact hmeas_coord mS (.chan i (2 * k / 2))
                (le_iSup₂_of_le (.chan i (2 * k / 2))
                  (by simp [S_k, witnessRoundOf, hdiv0]) le_rfl)
            · exact hmeas_coord mS (.chan i ((2 * k + 1) / 2))
                (le_iSup₂_of_le (.chan i ((2 * k + 1) / 2))
                  (by simp [S_k, witnessRoundOf, hdiv1]) le_rfl)
          · refine @measurable_pi_iff _ _ _ mS _ _ |>.mpr fun i ↦ Measurable.prodMk ?_ ?_
            · exact (measurable_of_finite noiseVal).comp
                (hmeas_coord mS (.noise i (2 * k))
                  (le_iSup₂_of_le (.noise i (2 * k))
                    (by simp [S_k, witnessRoundOf, hdiv0]) le_rfl))
            · exact (measurable_of_finite noiseVal).comp
                (hmeas_coord mS (.noise i (2 * k + 1))
                  (le_iSup₂_of_le (.noise i (2 * k + 1))
                    (by simp [S_k, witnessRoundOf, hdiv1]) le_rfl))
          · exact measurable_toEuclidean2.comp
              (@measurable_pi_iff _ _ _ mS _ _ |>.mpr fun j ↦ (measurable_of_finite pertVal).comp
                (hmeas_coord mS (.pert j k)
                  (le_iSup₂_of_le (.pert j k) (by simp [S_k, witnessRoundOf]) le_rfl)))
        exact hm_sup.comap_le
      exact indep_of_indep_of_le_left hind_ST hm_le
    · -- IndepFun of h from (n, Φ, sData)
      let S₁ : Set WitnessIdx := Set.range (fun i : Fin 2 ↦ WitnessIdx.chan i k)
      let S₂ : Set WitnessIdx :=
        (Set.range (fun p : Fin 2 × Fin 2 ↦ WitnessIdx.noise p.1 (2 * k + p.2.val))) ∪
        (Set.range (fun j : Fin 2 ↦ WitnessIdx.pert j k))
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ (⟨p, hp⟩ | ⟨j, hj⟩)
        · cases hp
        · cases hj
      have hind12 := indep_iSup_of_disjoint hcoord_le hcoord_ind hdisj
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le hind12 ?_ ?_
      · let mS₁ := ⨆ a ∈ S₁, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
        have hm1 : Measurable[mS₁]
            (fun ω i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) :=
          @measurable_pi_iff _ _ _ mS₁ _ _ |>.mpr fun i ↦
            (hmeas_coord mS₁ (.chan i (2 * k / 2))
              (le_iSup₂_of_le (.chan i k) ⟨i, rfl⟩ (by rw [hdiv0]))).prodMk
            (hmeas_coord mS₁ (.chan i ((2 * k + 1) / 2))
              (le_iSup₂_of_le (.chan i k) ⟨i, rfl⟩ (by rw [hdiv1])))
        exact hm1.comap_le
      · let mS₂ := ⨆ a ∈ S₂, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
        have hm2 : Measurable[mS₂]
            (fun ω ↦ (fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
              Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) := by
          refine Measurable.prodMk ?_
            (Measurable.prodMk ?_ (@measurable_const _ _ _ mS₂ (fun _ ↦ ())))
          · refine @measurable_pi_iff _ _ _ mS₂ _ _ |>.mpr fun i ↦ Measurable.prodMk ?_ ?_
            · exact (measurable_of_finite noiseVal).comp
                (hmeas_coord mS₂ (.noise i (2 * k))
                  (le_iSup₂_of_le (.noise i (2 * k))
                    (Or.inl ⟨(i, 0), rfl⟩) le_rfl))
            · exact (measurable_of_finite noiseVal).comp
                (hmeas_coord mS₂ (.noise i (2 * k + 1))
                  (le_iSup₂_of_le (.noise i (2 * k + 1))
                    (Or.inl ⟨(i, 1), rfl⟩) le_rfl))
          · exact measurable_toEuclidean2.comp
              (@measurable_pi_iff _ _ _ mS₂ _ _ |>.mpr fun j ↦ (measurable_of_finite pertVal).comp
                (hmeas_coord mS₂ (.pert j k)
                  (le_iSup₂_of_le (.pert j k) (Or.inr ⟨j, rfl⟩) le_rfl)))
        exact hm2.comap_le
    · -- IndepFun of n from (Φ, sData)
      let S₁ : Set WitnessIdx :=
        Set.range (fun p : Fin 2 × Fin 2 ↦ WitnessIdx.noise p.1 (2 * k + p.2.val))
      let S₂ : Set WitnessIdx := Set.range (fun j : Fin 2 ↦ WitnessIdx.pert j k)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ ⟨j, hj⟩
        cases hj
      have hind12 := indep_iSup_of_disjoint hcoord_le hcoord_ind hdisj
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le hind12 ?_ ?_
      · let mS₁ := ⨆ a ∈ S₁, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
        have hm1 : Measurable[mS₁] (fun ω i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω)) :=
          @measurable_pi_iff _ _ _ mS₁ _ _ |>.mpr fun i ↦
            ((measurable_of_finite noiseVal).comp
              (hmeas_coord mS₁ (.noise i (2 * k))
                (le_iSup₂_of_le (.noise i (2 * k)) ⟨(i, 0), rfl⟩ le_rfl))).prodMk
            ((measurable_of_finite noiseVal).comp
              (hmeas_coord mS₁ (.noise i (2 * k + 1))
                (le_iSup₂_of_le (.noise i (2 * k + 1)) ⟨(i, 1), rfl⟩ le_rfl)))
        exact hm1.comap_le
      · let mS₂ := ⨆ a ∈ S₂, MeasurableSpace.comap (fun ω : Ω ↦ ω a) inferInstance
        have hm2 : Measurable[mS₂] (fun ω ↦ (Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) :=
          Measurable.prodMk
            (measurable_toEuclidean2.comp
              (@measurable_pi_iff _ _ _ mS₂ _ _ |>.mpr fun j ↦ (measurable_of_finite pertVal).comp
                (hmeas_coord mS₂ (.pert j k)
                  (le_iSup₂_of_le (.pert j k) ⟨j, rfl⟩ le_rfl))))
            (@measurable_const _ _ _ mS₂ (fun _ ↦ ()))
        exact hm2.comap_le
    · -- IndepFun of Φ from sData
      exact indepFun_const_right (Φ k) (fun _ ↦ ())
    · -- iIndepFun of constant sData
      rw [iIndepFun_iff]
      intro s f' hf'
      have hconst : ∀ i ∈ s, f' i = ∅ ∨ f' i = Set.univ := by
        intro i hi
        obtain ⟨u, _, hfu⟩ := hf' i hi
        rcases Set.eq_empty_or_nonempty u with rfl | ⟨x, hx⟩
        · left; simp [← hfu]
        · right
          have hu_univ : u = Set.univ := Set.eq_univ_of_forall fun y ↦ by
            have : y = x := Subsingleton.elim y x
            rwa [this]
          simp [← hfu, hu_univ]
      by_cases hempty : ∃ i ∈ s, f' i = ∅
      · obtain ⟨i, hi, hfi⟩ := hempty
        have hinter : (⋂ j ∈ s, f' j) = ∅ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
          exact ⟨i, hi, by simp [hfi]⟩
        rw [hinter, measure_empty, Finset.prod_eq_zero hi (by simp [hfi])]
      · have hne : ∀ i ∈ s, f' i ≠ ∅ := by
          intro i hi h0
          exact hempty ⟨i, hi, h0⟩
        have huniv : ∀ i ∈ s, f' i = Set.univ := fun i hi ↦
          (hconst i hi).resolve_left (hne i hi)
        have hinter : (⋂ j ∈ s, f' j) = Set.univ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_univ, iff_true]
          intro i hi
          rw [huniv i hi]
          trivial
        rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, measure_univ]]

end JointWitness

end Papers.arxiv_2401_17460
