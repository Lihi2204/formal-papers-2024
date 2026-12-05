module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwei Wu, Xun Li, Qingxin Meng,
   "Discrete-Time LQ Stochastic Two-Person Nonzero-Sum Difference Games with Random
   Coefficients: Open-Loop Nash Equilibrium", arXiv:2410.01741,
   https://arxiv.org/abs/2410.01741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_01741/README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2410_01741.ClosedLoopRepresentation
public import Papers.arxiv_2410_01741.RiccatiEquations

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Intended-Domain Non-Vacuity Witness and Section 4 Counterexamples

This module constructs concrete filtered probability spaces and two-player linear-quadratic
stochastic difference games for Yiwei Wu, Xun Li, and Qingxin Meng,
*Discrete-Time LQ Stochastic Two-Person Non-zero-Sum Difference Games with Random Coefficients:
Open-Loop Nash Equilibrium* (`arXiv:2410.01741`, compiled source
`Manuscript-Modified-Version20250620.tex`; see also
`Papers/arxiv_2410_01741/README.md`, `## Formalization Notes`):

1. **Joint intended-domain non-vacuity witness (`randomWitnessGame`)**: a two-period (`N = 2`,
   `n = m = l = 1`) stochastic difference game on the two-coin Rademacher probability space
   `(Fin 2 → Bool, twoCoinMeasure)` equipped with the exact noise-generated filtration
   `twoCoinFiltration`, genuinely non-constant random cost and terminal weights, non-zero
   multiplicative state/control diffusion, and non-zero inhomogeneous terms. We exhibit its exact
   closed-form Riccati solution `randomWitnessT` and prove that it simultaneously inhabits all
   standing assumptions, Theorem 4.4 (`IsRiccatiSolution`, `IsOpenLoopNashEquilibrium`), and
   Theorem 4.6 (`IsSubhorizonClosedLoopRepresentation`, `IsClosedLoopRepresentation`).
2. **Counterexample to Remark 4.3 (`remark43Game`)**: a one-period (`N = 1`, `n = 2`, `m = l = 1`)
   game on `(Bool, ProbabilityTheory.fairBoolMeasure)` with noise-generated filtration
   satisfying all standing assumptions (`MartingaleDiffNoise`, `AdmissibleStateCoeffs`,
   `AdmissibleCostCoeffs`, `UniformConvexity`) for which $\det \Upsilon(T_1) = 0$ identically and
   no open-loop Nash equilibrium exists at initial state `ξ = 0` (`README.md`, `## Formalization
   Notes`, Item 1).
3. **Counterexample to unprojected necessity in Theorem 4.6 (`thm46Game`)**: a two-period
   (`N = 2`, `n = m = l = 1`) game on `(Fin 2 → Bool, twoCoinMeasure)` satisfying all standing
   assumptions and an admissible closed-loop strategy `(thm46K, thm46Sig)` that forms a valid
   closed-loop representation at initial time `0` (`IsClosedLoopRepresentation`), yet violates both
   unprojected stationarity equations (`eq:5.17` and `eq:5.19`) at stage `k = 1` for every backward
   Lyapunov pair `(T, φ)` (`README.md`, `## Formalization Notes`, Item 3).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_01741

open ProbabilityTheory (fairBoolMeasure fairBoolMeasure_def rademacherBool rademacherBool_false
  rademacherBool_true)
open scoped ProbabilityTheory

/-! ### Section 1: Two-coin Rademacher probability space and generated filtration -/

/-- Uniform probability measure on the two-coin sample space `Fin 2 → Bool`. -/
noncomputable def twoCoinMeasure : Measure (Fin 2 → Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → Bool))

/-- Definitional unfolding of `twoCoinMeasure`. -/
theorem twoCoinMeasure_def :
    twoCoinMeasure = Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → Bool)) := by
  rfl

private def twoCoinEquiv : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun b := (b 0, b 1)
  left_inv p := by cases p; rfl
  right_inv b := by ext i; fin_cases i <;> rfl

private theorem card_twoCoin : Fintype.card (Fin 2 → Bool) = 4 := by
  rw [← Fintype.card_congr twoCoinEquiv]
  decide

private theorem sum_twoCoin {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ b : Fin 2 → Bool, f b =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← twoCoinEquiv.sum_comp]
  simp [twoCoinEquiv, Fintype.sum_prod_type, add_assoc]

/-- `twoCoinMeasure` is a probability measure on `Fin 2 → Bool`. -/
instance isProbabilityMeasure_twoCoinMeasure : IsProbabilityMeasure twoCoinMeasure := ⟨by
  rw [twoCoinMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, card_twoCoin]
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private theorem twoCoinMeasure_singleton_ne_zero (b : Fin 2 → Bool) :
    twoCoinMeasure {b} ≠ 0 := by
  rw [twoCoinMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_singleton, Finset.card_univ, card_twoCoin]
  norm_num

private theorem ae_eq_iff_eq_twoCoinMeasure {α : Type*} {f g : (Fin 2 → Bool) → α} :
    f =ᵐ[twoCoinMeasure] g ↔ f = g := by
  refine ⟨fun h ↦ ?_, Filter.EventuallyEq.of_eq⟩
  ext b
  by_contra hne
  have hle : twoCoinMeasure {b} ≤ twoCoinMeasure {x | f x ≠ g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp h, nonpos_iff_eq_zero] at hle
  exact twoCoinMeasure_singleton_ne_zero b hle

private theorem integral_twoCoinMeasure (f : (Fin 2 → Bool) → ℝ) :
    ∫ b, f b ∂twoCoinMeasure = (1 / 4 : ℝ) * ∑ b : Fin 2 → Bool, f b := by
  rw [twoCoinMeasure_def, Measure.uniformOfFinset,
    integral_finsetSum_measure (fun a _ ↦ Integrable.smul_measure
      (integrable_dirac (by simp)) (by simp))]
  simp only [integral_smul_measure, integral_dirac, Finset.card_univ, card_twoCoin]
  simp [ENNReal.toReal_inv, smul_eq_mul, Finset.mul_sum]

/-- Independent Rademacher driving noise process on `Fin 2 → Bool`. -/
def twoCoinNoise (k : Fin 2) (b : Fin 2 → Bool) : ℝ :=
  rademacherBool (b k)

/-- Definitional unfolding of `twoCoinNoise`. -/
theorem twoCoinNoise_def (k : Fin 2) (b : Fin 2 → Bool) :
    twoCoinNoise k b = rademacherBool (b k) := by rfl

@[simp]
theorem twoCoinNoise_apply (k : Fin 2) (b : Fin 2 → Bool) :
    twoCoinNoise k b = rademacherBool (b k) := by rfl

private theorem measurableSpace_twoCoin_eq_top :
    (inferInstance : MeasurableSpace (Fin 2 → Bool)) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩

/-- Filtration on `Fin 2 → Bool` with `ℱ_{-1} = ⊥`, `ℱ_0 = σ(b_0)`, and `ℱ_1 = ⊤`. -/
def twoCoinFiltration : Filtration (Fin 3) (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq k :=
    if k = 0 then ⊥
    else if k = 1 then
      MeasurableSpace.comap (fun b : Fin 2 → Bool ↦ b 0) (inferInstance : MeasurableSpace Bool)
    else ⊤
  mono' i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  le' _ := by rw [measurableSpace_twoCoin_eq_top]; exact le_top

@[simp]
theorem twoCoinFiltration_zero : twoCoinFiltration 0 = ⊥ := by rfl

@[simp]
theorem twoCoinFiltration_one :
    twoCoinFiltration 1 =
      MeasurableSpace.comap (fun b : Fin 2 → Bool ↦ b 0)
        (inferInstance : MeasurableSpace Bool) := by rfl

@[simp]
theorem twoCoinFiltration_two : twoCoinFiltration 2 = ⊤ := by rfl

private noncomputable def decodeRademacher (x : ℝ) : Bool :=
  if 0 < x then true else false

private theorem measurable_decodeRademacher : Measurable decodeRademacher :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

private theorem decodeRademacher_rademacherBool (c : Bool) :
    decodeRademacher (rademacherBool c) = c := by
  cases c <;> simp [decodeRademacher]

/-- `twoCoinFiltration` coincides at every stage with the σ-algebra generated by `twoCoinNoise`. -/
theorem twoCoinFiltration_eq_generated :
    twoCoinFiltration 0 = ⊥ ∧
    twoCoinFiltration 1 = MeasurableSpace.comap (twoCoinNoise 0) inferInstance ∧
    twoCoinFiltration 2 =
      MeasurableSpace.comap (fun b (j : Fin 2) ↦ twoCoinNoise j b) inferInstance := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [twoCoinFiltration_one]
    apply le_antisymm
    · have heq : (fun b : Fin 2 → Bool ↦ b 0) = decodeRademacher ∘ twoCoinNoise 0 := by
        ext b; exact (decodeRademacher_rademacherBool (b 0)).symm
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_decodeRademacher.comap_le
    · have heq : twoCoinNoise 0 = rademacherBool ∘ (fun b : Fin 2 → Bool ↦ b 0) := rfl
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  · rw [twoCoinFiltration_two]
    refine le_antisymm (fun s _ ↦ ?_) le_top
    let dec2 : (Fin 2 → ℝ) → (Fin 2 → Bool) := fun v j ↦ decodeRademacher (v j)
    have hdec2 : Measurable dec2 :=
      measurable_pi_iff.mpr fun j ↦ measurable_decodeRademacher.comp (measurable_pi_apply j)
    refine ⟨dec2 ⁻¹' s, hdec2 MeasurableSet.of_discrete, ?_⟩
    ext b
    have hb : dec2 (fun j ↦ twoCoinNoise j b) = b := by
      ext j; exact decodeRademacher_rademacherBool (b j)
    change dec2 (fun j ↦ twoCoinNoise j b) ∈ s ↔ b ∈ s
    rw [hb]

private theorem generated_step0_eq_comap_single {Ω : Type*} (w : Fin 1 → Ω → ℝ) :
    MeasurableSpace.comap (fun ω (j : Fin 1) ↦ w j ω) inferInstance =
      MeasurableSpace.comap (w 0) inferInstance := by
  apply le_antisymm
  · have heq : (fun ω (j : Fin 1) ↦ w j ω) = (fun x (_ : Fin 1) ↦ x) ∘ w 0 := by
      ext ω j; fin_cases j; rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
  · have heq : w 0 = (fun v : Fin 1 → ℝ ↦ v 0) ∘ (fun ω (j : Fin 1) ↦ w j ω) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply 0).comap_le

private theorem stronglyMeasurable_twoCoinFiltration_one_ite {E : Type*} [TopologicalSpace E]
    (x y : E) :
    StronglyMeasurable[twoCoinFiltration 1]
      (fun b : Fin 2 → Bool ↦ if b 0 then x else y) :=
  StronglyMeasurable.ite ⟨{true}, trivial, rfl⟩ stronglyMeasurable_const stronglyMeasurable_const

private theorem condExp_twoCoinMeasure_bot_real (f : (Fin 2 → Bool) → ℝ) :
    twoCoinMeasure[f | ⊥] = fun _ ↦ (1 / 4 : ℝ) * ∑ b : Fin 2 → Bool, f b := by
  rw [condExp_bot]; ext b; simp [integral_twoCoinMeasure]

private theorem condExp_twoCoinMeasure_one_real (f : (Fin 2 → Bool) → ℝ) :
    twoCoinMeasure[f | twoCoinFiltration 1] =
      fun b ↦ (1 / 2 : ℝ) * (f ![b 0, true] + f ![b 0, false]) := by
  let g : (Fin 2 → Bool) → ℝ :=
    fun b ↦ if b 0 then (1 / 2 : ℝ) * (f ![true, true] + f ![true, false])
      else (1 / 2 : ℝ) * (f ![false, true] + f ![false, false])
  have hg_eq_rhs : g = fun b ↦ (1 / 2 : ℝ) * (f ![b 0, true] + f ![b 0, false]) := by
    ext b; cases hb : b 0 <;> simp [g, hb]
  have hgm : StronglyMeasurable[twoCoinFiltration 1] g :=
    stronglyMeasurable_twoCoinFiltration_one_ite _ _
  have hae : g =ᵐ[twoCoinMeasure] twoCoinMeasure[f | twoCoinFiltration 1] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (twoCoinFiltration.le 1) Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_) hgm.aestronglyMeasurable
    rcases hs with ⟨t, _, rfl⟩
    have hms : MeasurableSet ((fun b : Fin 2 → Bool ↦ b 0) ⁻¹' t) := MeasurableSet.of_discrete
    rw [← integral_indicator hms, ← integral_indicator hms,
      integral_twoCoinMeasure, integral_twoCoinMeasure, sum_twoCoin, sum_twoCoin]
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
      simp [g, Set.indicator, ht, hf] <;> ring
  rw [← hg_eq_rhs]
  exact (ae_eq_iff_eq_twoCoinMeasure.mp hae).symm

private theorem condExp_twoCoinMeasure_bot_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : (Fin 2 → Bool) → Matrix ι κ ℝ) :
    twoCoinMeasure[T | ⊥] = fun _ ↦ (1 / 4 : ℝ) • ∑ b : Fin 2 → Bool, T b := by
  ext b i j
  have h := ae_eq_iff_eq_twoCoinMeasure.mp
    (condExp_matrix_apply_ae (T := T) (μ := twoCoinMeasure) (m := ⊥) Integrable.of_finite i j)
  rw [congr_fun h b, condExp_twoCoinMeasure_bot_real]
  simp [Matrix.sum_apply, smul_eq_mul]

private theorem condExp_twoCoinMeasure_one_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : (Fin 2 → Bool) → Matrix ι κ ℝ) :
    twoCoinMeasure[T | twoCoinFiltration 1] =
      fun b ↦ (1 / 2 : ℝ) • (T ![b 0, true] + T ![b 0, false]) := by
  ext b i j
  have h := ae_eq_iff_eq_twoCoinMeasure.mp
    (condExp_matrix_apply_ae (T := T) (μ := twoCoinMeasure) (m := twoCoinFiltration 1)
      Integrable.of_finite i j)
  rw [congr_fun h b, condExp_twoCoinMeasure_one_real]
  simp [smul_eq_mul]

private theorem martingaleDiffNoise_of_twoCoin {n m l : ℕ}
    {G : LinearQuadraticGame (Fin 2 → Bool) inferInstance 2 n m l}
    (hfilt : G.filtration = twoCoinFiltration) (hnoise : G.noise = twoCoinNoise) :
    MartingaleDiffNoise twoCoinMeasure G := by
  refine martingaleDiffNoise_iff.mpr fun k ↦ ?_
  rw [hfilt, hnoise]
  fin_cases k
  · dsimp only
    have hsm0 : StronglyMeasurable[twoCoinFiltration 1] (twoCoinNoise 0) := by
      have heq : twoCoinNoise 0 = fun b : Fin 2 → Bool ↦ if b 0 then (1 : ℝ) else -1 := by
        ext b; cases h : b 0 <;> simp [h]
      rw [heq]
      exact stronglyMeasurable_twoCoinFiltration_one_ite 1 (-1)
    refine ⟨hsm0, ?_, ?_, MemLp.of_discrete⟩
    · change twoCoinMeasure[twoCoinNoise 0 | ⊥] =ᵐ[twoCoinMeasure] 0
      rw [condExp_twoCoinMeasure_bot_real, sum_twoCoin]
      exact Filter.EventuallyEq.of_eq (by ext b; simp)
    · refine hasUnitCondVar_iff.mpr ⟨MemLp.of_discrete, ?_⟩
      have hsq : (fun b : Fin 2 → Bool ↦ (twoCoinNoise 0 b) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b; cases h : b 0 <;> simp [h]
      change twoCoinMeasure[fun b ↦ (twoCoinNoise 0 b) ^ 2 | ⊥] =ᵐ[twoCoinMeasure] 1
      rw [hsq, condExp_const bot_le (1 : ℝ)]
      rfl
  · dsimp only
    refine ⟨?_, ?_, ?_, MemLp.of_discrete⟩
    · change StronglyMeasurable[twoCoinFiltration 2] (twoCoinNoise 1)
      rw [twoCoinFiltration_two, ← measurableSpace_twoCoin_eq_top]
      exact StronglyMeasurable.of_discrete
    · change twoCoinMeasure[twoCoinNoise 1 | twoCoinFiltration 1] =ᵐ[twoCoinMeasure] 0
      rw [condExp_twoCoinMeasure_one_real]
      exact Filter.EventuallyEq.of_eq (by ext b; simp)
    · refine hasUnitCondVar_iff.mpr ⟨MemLp.of_discrete, ?_⟩
      have hsq : (fun b : Fin 2 → Bool ↦ (twoCoinNoise 1 b) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b; cases h : b 1 <;> simp [h]
      change twoCoinMeasure[fun b ↦ (twoCoinNoise 1 b) ^ 2 | twoCoinFiltration 1]
          =ᵐ[twoCoinMeasure] 1
      rw [hsq, condExp_const (twoCoinFiltration.le 1) (1 : ℝ)]
      rfl

private theorem filtration_eq_generated_of_twoCoin {n m l : ℕ}
    {G : LinearQuadraticGame (Fin 2 → Bool) inferInstance 2 n m l}
    (hfilt : G.filtration = twoCoinFiltration) (hnoise : G.noise = twoCoinNoise) :
    G.filtration 0 = ⊥ ∧
    ∀ k : Fin 2,
      G.filtration k.succ =
        MeasurableSpace.comap
          (fun ω (j : Fin (k.val + 1)) ↦ G.noise ⟨j.val, by omega⟩ ω)
          inferInstance := by
  rw [hfilt, hnoise]
  refine ⟨twoCoinFiltration_eq_generated.1, fun k ↦ ?_⟩
  fin_cases k
  · change twoCoinFiltration 1 =
        MeasurableSpace.comap (fun ω (j : Fin 1) ↦ twoCoinNoise ⟨j.val, _⟩ ω) inferInstance
    rw [generated_step0_eq_comap_single (fun j ω ↦ twoCoinNoise ⟨j.val, by omega⟩ ω)]
    exact twoCoinFiltration_eq_generated.2.1
  · exact twoCoinFiltration_eq_generated.2.2

private theorem admissibleStateCoeffs_of_const {Ω : Type*} [Finite Ω]
    [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {N n m l : ℕ} {G : LinearQuadraticGame Ω mΩ N n m l} (ω₀ : Ω)
    (hA : ∀ k, G.A k = fun _ ↦ G.A k ω₀) (hD : ∀ k, G.D k = fun _ ↦ G.D k ω₀)
    (hB : ∀ k, G.B k = fun _ ↦ G.B k ω₀) (hE : ∀ k, G.E k = fun _ ↦ G.E k ω₀)
    (hC : ∀ k, G.C k = fun _ ↦ G.C k ω₀) (hF : ∀ k, G.F k = fun _ ↦ G.F k ω₀)
    (hb : ∀ k, G.b k = fun _ ↦ G.b k ω₀) (hσ : ∀ k, G.σ k = fun _ ↦ G.σ k ω₀) :
    AdmissibleStateCoeffs μ G := by
  refine admissibleStateCoeffs_iff.mpr fun k ↦ ?_
  rw [hA k, hD k, hB k, hE k, hC k, hF k, hb k, hσ k]
  exact ⟨⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩⟩

private theorem admissibleCostCoeffs_of_std {Ω : Type*} [Finite Ω]
    [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {N n m l : ℕ} {G : LinearQuadraticGame Ω mΩ N n m l} (ω₀ : Ω)
    (hGN : StronglyMeasurable[G.filtration (Fin.last N)] G.G_N ∧ ∀ ω, (G.G_N ω)ᵀ = G.G_N ω)
    (hHN : StronglyMeasurable[G.filtration (Fin.last N)] G.H_N ∧ ∀ ω, (G.H_N ω)ᵀ = G.H_N ω)
    (hgN : G.g_N = fun _ ↦ G.g_N ω₀) (hhN : G.h_N = fun _ ↦ 0)
    (hQ : ∀ k, StronglyMeasurable[G.filtration k.castSucc] (G.Q k) ∧ ∀ ω, (G.Q k ω)ᵀ = G.Q k ω)
    (hP : ∀ k, StronglyMeasurable[G.filtration k.castSucc] (G.P k) ∧ ∀ ω, (G.P k ω)ᵀ = G.P k ω)
    (hL : ∀ k, G.L k = fun _ ↦ 0) (hM : ∀ k, G.M k = fun _ ↦ 0)
    (hR : ∀ k, G.R k = fun _ ↦ 1) (hS : ∀ k, G.S k = fun _ ↦ 1)
    (hq : ∀ k, G.q k = fun _ ↦ 0) (hp : ∀ k, G.p k = fun _ ↦ 0)
    (hρ : ∀ k, G.ρ k = fun _ ↦ 0) (hθ : ∀ k, G.θ k = fun _ ↦ 0) :
    AdmissibleCostCoeffs μ G := by
  refine admissibleCostCoeffs_iff.mpr
    ⟨⟨hGN.1, MemLp.of_discrete, hGN.2⟩,
     ⟨hHN.1, MemLp.of_discrete, hHN.2⟩,
     by rw [hgN]; exact ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
     by rw [hhN]; exact ⟨stronglyMeasurable_const, MemLp.of_discrete⟩, fun k ↦ ?_⟩
  rw [hL k, hM k, hR k, hS k, hq k, hp k, hρ k, hθ k]
  exact ⟨⟨(hQ k).1, MemLp.of_discrete, (hQ k).2⟩,
    ⟨(hP k).1, MemLp.of_discrete, (hP k).2⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete, fun _ ↦ Matrix.transpose_one⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete, fun _ ↦ Matrix.transpose_one⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩,
    ⟨stronglyMeasurable_const, MemLp.of_discrete⟩⟩

private theorem posSemidef_smul_one_fin1 {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [Matrix.conjTranspose])
    fun x ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, Matrix.mulVec, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one]
  nlinarith [sq_nonneg (x 0)]

/-- Every boundedly invertible Riccati solution `T` and offset solution `φ` induce a sub-horizon
time-consistent closed-loop representation via `(riccatiFeedbackGain, riccatiFeedbackOffset)`. -/
theorem riccatiFeedback_isSubhorizonClosedLoopRepresentation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m l : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : LinearQuadraticGame Ω mΩ N n m l}
    (hw : UnitCondVarNoise μ G) (h21 : AdmissibleStateCoeffs μ G)
    (h22 : AdmissibleCostCoeffs μ G) (h23 : UniformConvexity G)
    {T : Fin (N + 1) → Ω → Matrix (Fin n ⊕ Fin n) (Fin n) ℝ}
    {φ : Fin (N + 1) → Ω → (Fin n ⊕ Fin n → ℝ)}
    (hT : IsRiccatiSolution G μ T) (hφ : IsRiccatiOffsetSolution G μ T φ) :
    IsSubhorizonClosedLoopRepresentation G μ
      (riccatiFeedbackGain G μ T) (riccatiFeedbackOffset G μ T φ) := by
  have hKs : IsAdmissibleClosedLoopStrategy G μ
      (riccatiFeedbackGain G μ T) (riccatiFeedbackOffset G μ T φ) :=
    isAdmissibleClosedLoopStrategy_iff.mpr
      ⟨riccatiFeedbackGain_isBoundedFeedbackGain hw h21 h22 hT,
       riccatiFeedbackOffset_admissible hw h21 h22 hT hφ⟩
  rcases isRiccatiSolution_iff.mp hT with ⟨hT_bdd, hT_inv, hT_last, hT_step⟩
  rcases isRiccatiOffsetSolution_iff.mp hφ with ⟨hφ_adm, hφ_last, hφ_step⟩
  have hTLyap : IsLyapunovProcess G μ (riccatiFeedbackGain G μ T) T :=
    isLyapunovProcess_iff.mpr ⟨hT_bdd, hT_last, fun k ↦ (hT_step k).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [hω, riccatiFeedbackGain_def, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]⟩
  have hφLyap : IsLyapunovOffsetProcess G μ (riccatiFeedbackOffset G μ T φ) T φ :=
    isLyapunovOffsetProcess_iff.mpr ⟨hφ_adm, hφ_last, fun k ↦ (hφ_step k).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [hω, riccatiFeedbackOffset_def, Matrix.mulVec_neg, sub_eq_add_neg]⟩
  have hstatK : ∀ k : Fin N,
      (fun ω ↦ riccatiGamma G μ T k ω +
        riccatiUpsilon G μ T k ω * riccatiFeedbackGain G μ T k ω) =ᵐ[μ] 0 :=
    fun k ↦ (hT_inv.ae_isUnit_det k).mono fun ω hdet ↦ by
      change riccatiGamma G μ T k ω +
        riccatiUpsilon G μ T k ω * riccatiFeedbackGain G μ T k ω = 0
      rw [riccatiFeedbackGain_def, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, add_neg_cancel]
  have hstatsig : ∀ k : Fin N,
      (fun ω ↦ riccatiPhi G μ T φ k ω +
        riccatiUpsilon G μ T k ω *ᵥ riccatiFeedbackOffset G μ T φ k ω) =ᵐ[μ] 0 :=
    fun k ↦ (hT_inv.ae_isUnit_det k).mono fun ω hdet ↦ by
      change riccatiPhi G μ T φ k ω +
        riccatiUpsilon G μ T k ω *ᵥ riccatiFeedbackOffset G μ T φ k ω = 0
      rw [riccatiFeedbackOffset_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, add_neg_cancel]
  exact (isSubhorizonClosedLoopRepresentation_iff_lyapunov hw h21 h22 h23 hKs).mpr
    ⟨T, φ, hTLyap, hφLyap, hstatK, hstatsig⟩

/-! ### Section 2: Joint intended-domain non-vacuity witness with random coefficients -/

/-- Two-period scalar stochastic linear-quadratic game on `(Fin 2 → Bool, twoCoinMeasure)` with
genuinely non-constant random running and terminal weights, non-zero multiplicative state/control
diffusion, and non-zero inhomogeneous drift/diffusion/terminal terms. -/
def randomWitnessGame :
    LinearQuadraticGame (Fin 2 → Bool) (inferInstance : MeasurableSpace (Fin 2 → Bool))
      2 1 1 1 where
  filtration := twoCoinFiltration
  noise := twoCoinNoise
  A _ _ := 1
  B _ _ := 1
  C _ _ := 1
  D _ _ := 1
  E k _ := if k = 0 then 0 else 1
  F k _ := if k = 0 then 0 else 1
  b _ _ := ![1]
  σ k _ := if k = 0 then ![1] else 0
  Q k b := if k = 0 then 1 else if b 0 then (2 : ℝ) • 1 else 1
  L _ _ := 0
  R _ _ := 1
  G_N b := if b 0 then (2 : ℝ) • 1 else 1
  g_N _ := ![1]
  q _ _ := 0
  ρ _ _ := 0
  P k b := if k = 0 then 1 else if b 0 then 1 else (2 : ℝ) • 1
  M _ _ := 0
  S _ _ := 1
  H_N b := if b 0 then 1 else (2 : ℝ) • 1
  h_N _ := 0
  p _ _ := 0
  θ _ _ := 0

/-- `randomWitnessGame.filtration` equals the exact σ-algebra generated by `randomWitnessGame.noise`
at every stage, starting from `⊥`. -/
theorem randomWitnessGame_filtration_eq_generated :
    randomWitnessGame.filtration 0 = ⊥ ∧
    ∀ k : Fin 2,
      randomWitnessGame.filtration k.succ =
        MeasurableSpace.comap
          (fun ω (j : Fin (k.val + 1)) ↦ randomWitnessGame.noise ⟨j.val, by omega⟩ ω)
          inferInstance :=
  filtration_eq_generated_of_twoCoin rfl rfl

/-- `randomWitnessGame` satisfies the full martingale-difference noise assumption. -/
theorem randomWitnessGame_martingaleDiffNoise :
    MartingaleDiffNoise twoCoinMeasure randomWitnessGame :=
  martingaleDiffNoise_of_twoCoin rfl rfl

/-- `randomWitnessGame` satisfies admissible state coefficient regularity and adaptedness. -/
theorem randomWitnessGame_admissibleStateCoeffs :
    AdmissibleStateCoeffs twoCoinMeasure randomWitnessGame :=
  admissibleStateCoeffs_of_const ![true, true]
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `randomWitnessGame` satisfies admissible cost coefficient regularity, adaptedness, and
pointwise symmetry. -/
theorem randomWitnessGame_admissibleCostCoeffs :
    AdmissibleCostCoeffs twoCoinMeasure randomWitnessGame := by
  have hm2 : ∀ f : (Fin 2 → Bool) → Matrix (Fin 1) (Fin 1) ℝ,
      StronglyMeasurable[randomWitnessGame.filtration (Fin.last 2)] f := fun f ↦ by
    change StronglyMeasurable[twoCoinFiltration 2] f
    rw [twoCoinFiltration_two, ← measurableSpace_twoCoin_eq_top]
    exact StronglyMeasurable.of_discrete
  refine admissibleCostCoeffs_of_std ![true, true]
    ⟨hm2 _, fun b ↦ by cases hb : b 0 <;> simp [randomWitnessGame, hb]⟩
    ⟨hm2 _, fun b ↦ by cases hb : b 0 <;> simp [randomWitnessGame, hb]⟩
    rfl rfl (fun k ↦ ?_) (fun k ↦ ?_)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · fin_cases k
    · exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩
    · exact ⟨stronglyMeasurable_twoCoinFiltration_one_ite _ _,
        fun b ↦ by cases hb : b 0 <;> simp [randomWitnessGame, hb]⟩
  · fin_cases k
    · exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩
    · exact ⟨stronglyMeasurable_twoCoinFiltration_one_ite _ _,
        fun b ↦ by cases hb : b 0 <;> simp [randomWitnessGame, hb]⟩

/-- `randomWitnessGame` satisfies the uniform convexity condition with `δ = 1`. -/
theorem randomWitnessGame_uniformConvexity : UniformConvexity randomWitnessGame := by
  refine uniformConvexity_iff.mpr ⟨1, one_pos, fun b ↦ ?_, fun k b ↦ ?_⟩
  · cases hb : b 0
    · refine ⟨?_, ?_⟩
      · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)
      · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 2) (by norm_num)
    · refine ⟨?_, ?_⟩
      · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 2) (by norm_num)
      · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)
  · fin_cases k
    · exact ⟨by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
        by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
        by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 1) (by norm_num),
        by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)⟩
    · refine ⟨by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
        by simpa [randomWitnessGame] using posSemidef_smul_one_fin1 (c := 0) le_rfl, ?_, ?_⟩
      · cases hb : b 0
        · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)
        · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 2) (by norm_num)
      · cases hb : b 0
        · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 2) (by norm_num)
        · simpa [randomWitnessGame, hb] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)

/-- The terminal and stage-`1` state weights `G_N`, `H_N`, `Q 1`, and `P 1` of
`randomWitnessGame` are genuinely non-constant random processes. -/
theorem randomWitnessGame_nonconstant_coeffs :
    (∃ b₁ b₂, randomWitnessGame.G_N b₁ ≠ randomWitnessGame.G_N b₂) ∧
    (∃ b₁ b₂, randomWitnessGame.H_N b₁ ≠ randomWitnessGame.H_N b₂) ∧
    (∃ b₁ b₂, randomWitnessGame.Q 1 b₁ ≠ randomWitnessGame.Q 1 b₂) ∧
    (∃ b₁ b₂, randomWitnessGame.P 1 b₁ ≠ randomWitnessGame.P 1 b₂) := by
  refine ⟨⟨![true, true], ![false, false], ?_⟩, ⟨![true, true], ![false, false], ?_⟩,
    ⟨![true, true], ![false, false], ?_⟩, ⟨![true, true], ![false, false], ?_⟩⟩
  all_goals
    intro h; have h00 := congrArg (fun M ↦ M 0 0) h; simp [randomWitnessGame] at h00

/-- Exact closed-form stochastic Riccati matrix process for `randomWitnessGame`. -/
noncomputable def randomWitnessT (k : Fin 3) (b : Fin 2 → Bool) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  if k = 0 then
    Matrix.of (Sum.elim (fun _ _ ↦ (488 / 119 : ℝ)) (fun _ _ ↦ (607 / 238 : ℝ)))
  else if k = 1 then
    if b 0 then
      Matrix.of (Sum.elim (fun _ _ ↦ (18 / 7 : ℝ)) (fun _ _ ↦ (9 / 7 : ℝ)))
    else
      Matrix.of (Sum.elim (fun _ _ ↦ (9 / 7 : ℝ)) (fun _ _ ↦ (18 / 7 : ℝ)))
  else
    termWeightMat randomWitnessGame b

/-- Definitional unfolding of `randomWitnessT`. -/
theorem randomWitnessT_def (k : Fin 3) (b : Fin 2 → Bool) :
    randomWitnessT k b =
      if k = 0 then
        Matrix.of (Sum.elim (fun _ _ ↦ (488 / 119 : ℝ)) (fun _ _ ↦ (607 / 238 : ℝ)))
      else if k = 1 then
        if b 0 then
          Matrix.of (Sum.elim (fun _ _ ↦ (18 / 7 : ℝ)) (fun _ _ ↦ (9 / 7 : ℝ)))
        else
          Matrix.of (Sum.elim (fun _ _ ↦ (9 / 7 : ℝ)) (fun _ _ ↦ (18 / 7 : ℝ)))
      else
        termWeightMat randomWitnessGame b := by rfl

private theorem randomWitnessT_condExp_one (b : Fin 2 → Bool) :
    twoCoinMeasure[randomWitnessT 2 | twoCoinFiltration 1] b =
      termWeightMat randomWitnessGame b ∧
    twoCoinMeasure[fun b' ↦ twoCoinNoise 1 b' • randomWitnessT 2 b' |
        twoCoinFiltration 1] b = 0 ∧
    twoCoinMeasure[fun b' ↦ (twoCoinNoise 1 b') ^ 2 • randomWitnessT 2 b' |
        twoCoinFiltration 1] b = termWeightMat randomWitnessGame b := by
  refine ⟨?_, ?_, ?_⟩
  · rw [condExp_twoCoinMeasure_one_matrix]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      cases hb : b 0 <;> simp [randomWitnessT, termWeightMat_def, randomWitnessGame, hb] <;>
      ring
  · rw [condExp_twoCoinMeasure_one_matrix]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      cases hb : b 0 <;> simp [randomWitnessT, termWeightMat_def, randomWitnessGame, hb]
  · rw [condExp_twoCoinMeasure_one_matrix]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      cases hb : b 0 <;> simp [randomWitnessT, termWeightMat_def, randomWitnessGame, hb] <;>
      ring

private theorem randomWitnessT_condExp_zero (b : Fin 2 → Bool) :
    twoCoinMeasure[randomWitnessT 1 | ⊥] b =
      Matrix.of (Sum.elim (fun _ _ ↦ (27 / 14 : ℝ)) (fun _ _ ↦ (27 / 14 : ℝ))) ∧
    twoCoinMeasure[fun b' ↦ twoCoinNoise 0 b' • randomWitnessT 1 b' | ⊥] b =
      Matrix.of (Sum.elim (fun _ _ ↦ (9 / 14 : ℝ)) (fun _ _ ↦ (-9 / 14 : ℝ))) ∧
    twoCoinMeasure[fun b' ↦ (twoCoinNoise 0 b') ^ 2 • randomWitnessT 1 b' | ⊥] b =
      Matrix.of (Sum.elim (fun _ _ ↦ (27 / 14 : ℝ)) (fun _ _ ↦ (27 / 14 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [condExp_twoCoinMeasure_bot_matrix, sum_twoCoin]
      ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
        simp [randomWitnessT] <;> norm_num

private noncomputable def randomWitnessUpsilonInv0 :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ (41 / 68 : ℝ)) (Matrix.of fun _ _ ↦ (-27 / 68 : ℝ))
    (Matrix.of fun _ _ ↦ (-27 / 68 : ℝ)) (Matrix.of fun _ _ ↦ (41 / 68 : ℝ))

private noncomputable def randomWitnessUpsilonInv1 (b : Fin 2 → Bool) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  if b 0 then
    Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ (3 / 7 : ℝ)) (Matrix.of fun _ _ ↦ (-4 / 7 : ℝ))
      (Matrix.of fun _ _ ↦ (-2 / 7 : ℝ)) (Matrix.of fun _ _ ↦ (5 / 7 : ℝ))
  else
    Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ (5 / 7 : ℝ)) (Matrix.of fun _ _ ↦ (-2 / 7 : ℝ))
      (Matrix.of fun _ _ ↦ (-4 / 7 : ℝ)) (Matrix.of fun _ _ ↦ (3 / 7 : ℝ))

private theorem randomWitnessUpsilon_mul_inv0 (b : Fin 2 → Bool) :
    riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 0 b *
      randomWitnessUpsilonInv0 = 1 := by
  have ⟨hc0, hc1, hc2⟩ := randomWitnessT_condExp_zero b
  have hf0 : randomWitnessGame.filtration (0 : Fin 2).castSucc = ⊥ := rfl
  have hn : randomWitnessGame.noise = twoCoinNoise := rfl
  have hs0 : (0 : Fin 2).succ = 1 := rfl
  rw [riccatiUpsilon_def, hf0, hn, hs0, hc0, hc1, hc2]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [randomWitnessUpsilonInv0, lambda1_def, lambda2_def, lambda3_def, lambda4_def,
      lambda7_def, randomWitnessGame, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    norm_num

private theorem randomWitnessUpsilon_mul_inv1 (b : Fin 2 → Bool) :
    riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 1 b *
      randomWitnessUpsilonInv1 b = 1 := by
  have ⟨hc0, hc1, hc2⟩ := randomWitnessT_condExp_one b
  have hf1 : randomWitnessGame.filtration (1 : Fin 2).castSucc = twoCoinFiltration 1 := rfl
  have hn : randomWitnessGame.noise = twoCoinNoise := rfl
  have hs1 : (1 : Fin 2).succ = 2 := rfl
  rw [riccatiUpsilon_def, hf1, hn, hs1, hc0, hc1, hc2]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    cases hb : b 0 <;>
    simp [randomWitnessUpsilonInv1, termWeightMat_def, lambda1_def, lambda2_def, lambda3_def,
      lambda4_def, lambda7_def, randomWitnessGame, hb, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    dsimp [Sum.elim] <;> simp <;> norm_num

/-- `randomWitnessT` is an adapted boundedly invertible solution to the stochastic Riccati
difference equation for `randomWitnessGame`. -/
theorem randomWitnessGame_isRiccatiSolution :
    IsRiccatiSolution randomWitnessGame twoCoinMeasure randomWitnessT := by
  refine isRiccatiSolution_iff.mpr ⟨?_, ?_, Filter.EventuallyEq.of_eq rfl, fun k ↦ ?_⟩
  · refine isBoundedStateMatrix_iff.mpr fun k ↦ ?_
    fin_cases k
    · exact ⟨stronglyMeasurable_const, MemLp.of_discrete⟩
    · exact ⟨stronglyMeasurable_twoCoinFiltration_one_ite _ _, MemLp.of_discrete⟩
    · refine ⟨?_, MemLp.of_discrete⟩
      change StronglyMeasurable[twoCoinFiltration 2] (randomWitnessT 2)
      rw [twoCoinFiltration_two, ← measurableSpace_twoCoin_eq_top]
      exact StronglyMeasurable.of_discrete
  · refine hasBoundedInvUpsilon_iff.mpr fun k ↦ ?_
    fin_cases k
    · dsimp only
      refine ⟨Filter.Eventually.of_forall fun b ↦ ?_, MemLp.of_discrete⟩
      change IsUnit (riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 0 b).det
      exact isUnit_iff_exists_inv.mpr ⟨randomWitnessUpsilonInv0.det, by
        rw [← Matrix.det_mul, randomWitnessUpsilon_mul_inv0 b, Matrix.det_one]⟩
    · dsimp only
      refine ⟨Filter.Eventually.of_forall fun b ↦ ?_, MemLp.of_discrete⟩
      change IsUnit (riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 1 b).det
      exact isUnit_iff_exists_inv.mpr ⟨(randomWitnessUpsilonInv1 b).det, by
        rw [← Matrix.det_mul, randomWitnessUpsilon_mul_inv1 b, Matrix.det_one]⟩
  · refine Filter.EventuallyEq.of_eq ?_
    have hn : randomWitnessGame.noise = twoCoinNoise := rfl
    ext b i j
    fin_cases k
    · have ⟨hc0, hc1, hc2⟩ := randomWitnessT_condExp_zero b
      have hinv := Matrix.inv_eq_right_inv (randomWitnessUpsilon_mul_inv0 b)
      have hf0 : randomWitnessGame.filtration (0 : Fin 2).castSucc = ⊥ := rfl
      have hs0 : (0 : Fin 2).succ = 1 := rfl
      change randomWitnessT 0 b i j =
        (riccatiDelta randomWitnessGame twoCoinMeasure randomWitnessT 0 b -
          (riccatiScriptL randomWitnessGame twoCoinMeasure randomWitnessT 0 b)ᵀ *
            (riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 0 b)⁻¹ *
            riccatiGamma randomWitnessGame twoCoinMeasure randomWitnessT 0 b) i j
      rw [hinv, riccatiDelta_def, riccatiScriptL_transpose, riccatiGamma_def, hf0, hn, hs0,
        hc0, hc1, hc2]
      rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
        simp [randomWitnessT, randomWitnessUpsilonInv0, lambda1_def, lambda2_def, lambda3_def,
          lambda4_def, lambda5_def, lambda6_def, tildeA_def, tildeD_def, stackId_def,
          randomWitnessGame, Matrix.mul_apply, Fintype.sum_sum_type] <;>
        dsimp [Sum.elim] <;> simp <;> norm_num
    · have ⟨hc0, hc1, hc2⟩ := randomWitnessT_condExp_one b
      have hinv := Matrix.inv_eq_right_inv (randomWitnessUpsilon_mul_inv1 b)
      have hf1 : randomWitnessGame.filtration (1 : Fin 2).castSucc = twoCoinFiltration 1 := rfl
      have hs1 : (1 : Fin 2).succ = 2 := rfl
      change randomWitnessT 1 b i j =
        (riccatiDelta randomWitnessGame twoCoinMeasure randomWitnessT 1 b -
          (riccatiScriptL randomWitnessGame twoCoinMeasure randomWitnessT 1 b)ᵀ *
            (riccatiUpsilon randomWitnessGame twoCoinMeasure randomWitnessT 1 b)⁻¹ *
            riccatiGamma randomWitnessGame twoCoinMeasure randomWitnessT 1 b) i j
      rw [hinv, riccatiDelta_def, riccatiScriptL_transpose, riccatiGamma_def, hf1, hn, hs1,
        hc0, hc1, hc2]
      rcases i with i | i <;> fin_cases i <;> fin_cases j <;> cases hb : b 0 <;>
        simp [randomWitnessT, randomWitnessUpsilonInv1, termWeightMat_def, lambda1_def,
          lambda2_def, lambda3_def, lambda4_def, lambda5_def, lambda6_def, tildeA_def, tildeD_def,
          stackId_def, randomWitnessGame, hb, Matrix.mul_apply, Fintype.sum_sum_type] <;>
        dsimp [Sum.elim] <;> simp <;> norm_num

/-- For every initial state `ξ`, the Riccati state-feedback controls synthesized from
`randomWitnessT` and `riccatiOffsetProcess` form an open-loop Nash equilibrium of
`randomWitnessGame`. -/
theorem randomWitnessGame_openLoopNashEquilibrium (ξ : Fin 1 → ℝ) :
    IsOpenLoopNashEquilibrium randomWitnessGame twoCoinMeasure ξ
      (riccatiFeedbackU randomWitnessGame twoCoinMeasure randomWitnessT
        (riccatiOffsetProcess randomWitnessGame twoCoinMeasure randomWitnessT) ξ)
      (riccatiFeedbackV randomWitnessGame twoCoinMeasure randomWitnessT
        (riccatiOffsetProcess randomWitnessGame twoCoinMeasure randomWitnessT) ξ) := by
  have hw := randomWitnessGame_martingaleDiffNoise.unitCondVarNoise
  have h21 := randomWitnessGame_admissibleStateCoeffs
  have h22 := randomWitnessGame_admissibleCostCoeffs
  have hT := randomWitnessGame_isRiccatiSolution
  exact riccatiFeedback_isOpenLoopNashEquilibrium hw h21 h22 randomWitnessGame_uniformConvexity hT
    (riccatiOffsetProcess_isRiccatiOffsetSolution hw h21 h22 hT) ξ

/-- `(riccatiFeedbackGain, riccatiFeedbackOffset)` built from `randomWitnessT` forms a sub-horizon
time-consistent closed-loop representation of open-loop Nash equilibria for `randomWitnessGame`. -/
theorem randomWitnessGame_isSubhorizonClosedLoopRepresentation :
    IsSubhorizonClosedLoopRepresentation randomWitnessGame twoCoinMeasure
      (riccatiFeedbackGain randomWitnessGame twoCoinMeasure randomWitnessT)
      (riccatiFeedbackOffset randomWitnessGame twoCoinMeasure randomWitnessT
        (riccatiOffsetProcess randomWitnessGame twoCoinMeasure randomWitnessT)) := by
  have hw := randomWitnessGame_martingaleDiffNoise.unitCondVarNoise
  have h21 := randomWitnessGame_admissibleStateCoeffs
  have h22 := randomWitnessGame_admissibleCostCoeffs
  have hT := randomWitnessGame_isRiccatiSolution
  exact riccatiFeedback_isSubhorizonClosedLoopRepresentation hw h21 h22
    randomWitnessGame_uniformConvexity hT
    (riccatiOffsetProcess_isRiccatiOffsetSolution hw h21 h22 hT)

/-- `(riccatiFeedbackGain, riccatiFeedbackOffset)` built from `randomWitnessT` forms a closed-loop
representation of open-loop Nash equilibria at initial time `0` for `randomWitnessGame`. -/
theorem randomWitnessGame_isClosedLoopRepresentation :
    IsClosedLoopRepresentation randomWitnessGame twoCoinMeasure
      (riccatiFeedbackGain randomWitnessGame twoCoinMeasure randomWitnessT)
      (riccatiFeedbackOffset randomWitnessGame twoCoinMeasure randomWitnessT
        (riccatiOffsetProcess randomWitnessGame twoCoinMeasure randomWitnessT)) :=
  randomWitnessGame_isSubhorizonClosedLoopRepresentation.isClosedLoopRepresentation
    randomWitnessGame_martingaleDiffNoise.unitCondVarNoise
    randomWitnessGame_admissibleStateCoeffs
    randomWitnessGame_admissibleCostCoeffs
    randomWitnessGame_uniformConvexity

/-- `randomWitnessT` satisfies bounded invertibility of `Υ(T_{k+1})` (`HasBoundedInvUpsilon`)
on `randomWitnessGame`. -/
theorem randomWitnessGame_hasBoundedInvUpsilon :
    HasBoundedInvUpsilon randomWitnessGame twoCoinMeasure randomWitnessT :=
  (isRiccatiSolution_iff.mp randomWitnessGame_isRiccatiSolution).2.1

/-- `(riccatiFeedbackGain, riccatiFeedbackOffset)` built from `randomWitnessT` forms an admissible
closed-loop strategy (`IsAdmissibleClosedLoopStrategy`) for `randomWitnessGame`. -/
theorem randomWitnessGame_isAdmissibleClosedLoopStrategy :
    IsAdmissibleClosedLoopStrategy randomWitnessGame twoCoinMeasure
      (riccatiFeedbackGain randomWitnessGame twoCoinMeasure randomWitnessT)
      (riccatiFeedbackOffset randomWitnessGame twoCoinMeasure randomWitnessT
        (riccatiOffsetProcess randomWitnessGame twoCoinMeasure randomWitnessT)) :=
  (isClosedLoopRepresentation_iff.mp randomWitnessGame_isClosedLoopRepresentation).1

/-! ### Section 3: Counterexample to Remark 4.3 (singular `Υ(T_1)` and Nash non-existence) -/

private theorem fairBoolMeasure_singleton_ne_zero (b : Bool) : fairBoolMeasure {b} ≠ 0 := by
  rw [fairBoolMeasure_def, smul_apply, add_apply, smul_eq_mul]
  cases b <;> simp [Measure.dirac_apply']

private theorem ae_eq_iff_eq_fairBoolMeasure {α : Type*} {f g : Bool → α} :
    f =ᵐ[fairBoolMeasure] g ↔ f = g := by
  refine ⟨fun h ↦ ?_, Filter.EventuallyEq.of_eq⟩
  ext b
  by_contra hne
  have hle : fairBoolMeasure {b} ≤ fairBoolMeasure {x | f x ≠ g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp h, nonpos_iff_eq_zero] at hle
  exact fairBoolMeasure_singleton_ne_zero b hle

/-- One-step noise-generated filtration on `Bool` with `ℱ_{-1} = ⊥` and `ℱ_0 = ⊤`. -/
def remark43Filtration : Filtration (Fin 2) (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  le' _ := le_top

@[simp]
theorem remark43Filtration_zero : remark43Filtration 0 = ⊥ := by rfl

@[simp]
theorem remark43Filtration_one : remark43Filtration 1 = ⊤ := by rfl

/-- One-period two-state stochastic linear-quadratic game on
`(Bool, ProbabilityTheory.fairBoolMeasure)` whose control operator `Υ(T_1)` is singular
everywhere despite uniform convexity of each player's individual cost functional. -/
def remark43Game :
    LinearQuadraticGame Bool (inferInstance : MeasurableSpace Bool) 1 2 1 1 where
  filtration := remark43Filtration
  noise _ := rademacherBool
  A _ _ := 0
  B _ _ := Matrix.of ![![1], ![0]]
  C _ _ := Matrix.of ![![0], ![1]]
  D _ _ := 0
  E _ _ := 0
  F _ _ := 0
  b _ _ := 0
  σ _ _ := 0
  Q _ _ := 0
  L _ _ := 0
  R _ _ := 1
  G_N _ := Matrix.of ![![1, 2], ![2, 4]]
  g_N _ := ![1, 0]
  q _ _ := 0
  ρ _ _ := 0
  P _ _ := 0
  M _ _ := 0
  S _ _ := 1
  H_N _ := Matrix.of ![![4, 2], ![2, 1]]
  h_N _ := 0
  p _ _ := 0
  θ _ _ := 0

private theorem measurableSpace_bool_eq_top :
    (inferInstance : MeasurableSpace Bool) = ⊤ :=
  MeasurableSpace.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ MeasurableSet.of_discrete⟩

/-- `remark43Game` satisfies the full martingale-difference noise assumption. -/
theorem remark43Game_martingaleDiffNoise :
    MartingaleDiffNoise fairBoolMeasure remark43Game := by
  refine martingaleDiffNoise_iff.mpr fun k ↦ ?_
  fin_cases k
  have hm : StronglyMeasurable[remark43Game.filtration (0 : Fin 1).succ]
      (remark43Game.noise 0) := by
    change StronglyMeasurable[remark43Filtration 1] rademacherBool
    rw [remark43Filtration_one, ← measurableSpace_bool_eq_top]
    exact StronglyMeasurable.of_discrete
  exact ⟨hm, Filter.EventuallyEq.of_eq condExp_rademacherBool_bot,
    hasUnitCondVar_rademacherBool, MemLp.of_discrete⟩

/-- `remark43Game.filtration` equals the exact σ-algebra generated by `remark43Game.noise`, starting
from `⊥`. -/
theorem remark43Game_filtration_eq_generated :
    remark43Game.filtration 0 = ⊥ ∧
    ∀ k : Fin 1,
      remark43Game.filtration k.succ =
        MeasurableSpace.comap
          (fun ω (j : Fin (k.val + 1)) ↦ remark43Game.noise ⟨j.val, by omega⟩ ω)
          inferInstance := by
  refine ⟨rfl, fun k ↦ ?_⟩
  fin_cases k
  change (⊤ : MeasurableSpace Bool) =
    MeasurableSpace.comap (fun ω (j : Fin 1) ↦ rademacherBool ω) inferInstance
  rw [generated_step0_eq_comap_single (fun _ ω ↦ rademacherBool ω)]
  refine le_antisymm (fun s _ ↦ ?_) le_top
  refine ⟨decodeRademacher ⁻¹' s, measurable_decodeRademacher MeasurableSet.of_discrete, ?_⟩
  ext b
  change decodeRademacher (rademacherBool b) ∈ s ↔ b ∈ s
  rw [decodeRademacher_rademacherBool]

/-- `remark43Game` satisfies admissible state coefficient regularity and adaptedness. -/
theorem remark43Game_admissibleStateCoeffs :
    AdmissibleStateCoeffs fairBoolMeasure remark43Game :=
  admissibleStateCoeffs_of_const true
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `remark43Game` satisfies admissible cost coefficient regularity, adaptedness, and pointwise
symmetry. -/
theorem remark43Game_admissibleCostCoeffs :
    AdmissibleCostCoeffs fairBoolMeasure remark43Game :=
  admissibleCostCoeffs_of_std true
    ⟨stronglyMeasurable_const,
      fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [remark43Game]⟩
    ⟨stronglyMeasurable_const,
      fun _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [remark43Game]⟩
    rfl rfl
    (fun k ↦ by fin_cases k; exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_zero⟩)
    (fun k ↦ by fin_cases k; exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_zero⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `remark43Game` satisfies uniform convexity with `δ = 1`. -/
theorem remark43Game_uniformConvexity : UniformConvexity remark43Game := by
  refine uniformConvexity_iff.mpr ⟨1, one_pos, fun _ ↦ ⟨?_, ?_⟩, fun k _ ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [remark43Game, Matrix.conjTranspose])
      fun x ↦ ?_
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, remark43Game,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + 2 * x 1)]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [remark43Game, Matrix.conjTranspose])
      fun x ↦ ?_
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, remark43Game,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (2 * x 0 + x 1)]
  · fin_cases k
    have h0_2 : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simp [Matrix.IsHermitian])
        (by intro x; simp)
    exact ⟨by simpa [remark43Game] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
      by simpa [remark43Game] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
      by simpa [remark43Game] using h0_2,
      by simpa [remark43Game] using h0_2⟩

/-- For any matrix process `T` matching the terminal weight `termWeightMat remark43Game` at stage
`1`, the Riccati control operator `Υ(T_1)` has determinant `0` everywhere on `Bool`. -/
theorem remark43Game_upsilon_det_zero
    (T : Fin 2 → Bool → Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ)
    (hT : T (Fin.last 1) = termWeightMat remark43Game) :
    ∀ ω : Bool, (riccatiUpsilon remark43Game fairBoolMeasure T 0 ω).det = 0 := by
  intro ω
  have hT1 : T (0 : Fin 1).succ = fun _ ↦ termWeightMat remark43Game true := by
    change T (Fin.last 1) = _; rw [hT]
    ext b i j; rcases i with i | i <;> simp [termWeightMat_def, remark43Game]
  have hf0 : remark43Game.filtration (0 : Fin 1).castSucc = ⊥ := rfl
  let Υ := riccatiUpsilon remark43Game fairBoolMeasure T 0 ω
  let w : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  have hΥ_entries : ∀ r c : Fin 1 ⊕ Fin 1, Υ r c = 2 := by
    intro r c
    have hl3 : lambda3 remark43Game 0 ω = 0 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [lambda3_def, remark43Game]
    have hl4 : lambda4 remark43Game 0 ω = 0 := by
      ext i j; rcases j with j | j <;> simp [lambda4_def, remark43Game]
    change riccatiUpsilon remark43Game fairBoolMeasure T 0 ω r c = 2
    rw [riccatiUpsilon_def, hf0, hT1, condExp_const bot_le, hl3, hl4]
    rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;>
      simp [lambda1_def, lambda2_def, lambda7_def, termWeightMat_def, remark43Game,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;>
      dsimp [Sum.elim] <;> norm_num
  have hker : Υ *ᵥ w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      hΥ_entries, w, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
    norm_num
  by_contra hdet
  have hu : IsUnit Υ.det := IsUnit.mk0 _ hdet
  have hw0 : w = 0 := by
    calc
      w = (Υ⁻¹ * Υ) *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = Υ⁻¹ *ᵥ (Υ *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hker, Matrix.mulVec_zero]
  have h10 : (1 : ℝ) = 0 := congr_fun hw0 (Sum.inl 0)
  norm_num at h10

private theorem eq_const_of_stronglyMeasurable_bot
    {f : Bool → (Fin 1 → ℝ)} (hf : StronglyMeasurable[⊥] f) :
    f = fun _ ↦ f true := by
  have hset : MeasurableSet[(⊥ : MeasurableSpace Bool)] (f ⁻¹' {f true}) :=
    hf.measurable isClosed_singleton.measurableSet
  rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hemp | huniv
  · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp true rfl)
  · funext b; exact Set.mem_singleton_iff.mp (Set.eq_univ_iff_forall.mp huniv b)

/-- `remark43Game` admits no open-loop Nash equilibrium at initial state `ξ = 0`. -/
theorem remark43Game_no_openLoopNashEquilibrium :
    ¬ ∃ u v, IsOpenLoopNashEquilibrium remark43Game fairBoolMeasure 0 u v := by
  rintro ⟨u, v, hNash⟩
  have hu := (isOpenLoopNashEquilibrium_iff.mp hNash).1
  have hv := (isOpenLoopNashEquilibrium_iff.mp hNash).2.1
  rcases (isOpenLoopNashEquilibrium_iff_stationarity_adjointProcess
      remark43Game_martingaleDiffNoise.unitCondVarNoise remark43Game_admissibleStateCoeffs
      remark43Game_admissibleCostCoeffs remark43Game_uniformConvexity 0 hu hv).mp hNash with
    ⟨hdu, hdv⟩
  have hu_const : u 0 = fun _ ↦ u 0 true :=
    eq_const_of_stronglyMeasurable_bot (isAdmissibleU_iff.mp hu 0).1
  have hv_const : v 0 = fun _ ↦ v 0 true :=
    eq_const_of_stronglyMeasurable_bot (isAdmissibleV_iff.mp hv 0).1
  let x := stateProcess remark43Game 0 u v
  let y1 := adjointProcess1 remark43Game fairBoolMeasure x u
  let y2 := adjointProcess2 remark43Game fairBoolMeasure x v
  have hx1 : x 1 = fun _ ↦ ![u 0 true 0, v 0 true 0] := by
    ext b i
    change stateProcess remark43Game 0 u v (0 : Fin 1).succ b i = ![u 0 true 0, v 0 true 0] i
    rw [stateProcess_succ, hu_const, hv_const]
    fin_cases i <;> simp [remark43Game, dotProduct]
  have hy1_const : y1 (0 : Fin 1).succ =
      fun _ ↦ ![u 0 true 0 + 2 * v 0 true 0 + 1, 2 * u 0 true 0 + 4 * v 0 true 0] := by
    ext b i
    change adjointProcess1 remark43Game fairBoolMeasure x u (Fin.last 1) b i = _
    rw [adjointProcess1_last]
    have hxb : x (Fin.last 1) b = ![u 0 true 0, v 0 true 0] := congr_fun hx1 b
    rw [hxb]; fin_cases i <;> simp [remark43Game] <;> ring
  have hy2_const : y2 (0 : Fin 1).succ =
      fun _ ↦ ![4 * u 0 true 0 + 2 * v 0 true 0, 2 * u 0 true 0 + v 0 true 0] := by
    ext b i
    change adjointProcess2 remark43Game fairBoolMeasure x v (Fin.last 1) b i = _
    rw [adjointProcess2_last]
    have hxb : x (Fin.last 1) b = ![u 0 true 0, v 0 true 0] := congr_fun hx1 b
    rw [hxb]; fin_cases i <;> simp [remark43Game] <;> ring
  have hf0 : remark43Game.filtration (0 : Fin 1).castSucc = ⊥ := rfl
  have h1_zero : dHamiltonian1Du remark43Game fairBoolMeasure 0 x u y1 true 0 = 0 :=
    congr_fun (congr_fun (ae_eq_iff_eq_fairBoolMeasure.mp (hdu 0)) true) 0
  have h2_zero : dHamiltonian2Dv remark43Game fairBoolMeasure 0 x v y2 true 0 = 0 :=
    congr_fun (congr_fun (ae_eq_iff_eq_fairBoolMeasure.mp (hdv 0)) true) 0
  rw [dHamiltonian1Du_def, hf0, hy1_const, condExp_const bot_le] at h1_zero
  rw [dHamiltonian2Dv_def, hf0, hy2_const, condExp_const bot_le] at h2_zero
  simp only [remark43Game, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero, Pi.zero_apply,
    Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    at h1_zero h2_zero
  linarith

/-! ### Section 4: Counterexample to unprojected necessity in Theorem 4.6 -/

/-- Two-period scalar game on `(Fin 2 → Bool, twoCoinMeasure)` whose stage-`0` homogeneous
transition vanishes while its stage-`0` drift shift drives `x_1` to the deterministic state `![1]`.
-/
def thm46Game :
    LinearQuadraticGame (Fin 2 → Bool) (inferInstance : MeasurableSpace (Fin 2 → Bool))
      2 1 1 1 where
  filtration := twoCoinFiltration
  noise := twoCoinNoise
  A k _ := if k = 0 then 0 else 1
  B k _ := if k = 0 then 0 else 1
  C k _ := if k = 0 then 0 else 1
  D _ _ := 0
  E _ _ := 0
  F _ _ := 0
  b k _ := if k = 0 then ![1] else 0
  σ _ _ := 0
  Q _ _ := 1
  L _ _ := 0
  R _ _ := 1
  G_N _ := 1
  g_N _ := 0
  q _ _ := 0
  ρ _ _ := 0
  P _ _ := 1
  M _ _ := 0
  S _ _ := 1
  H_N _ := 1
  h_N _ := 0
  p _ _ := 0
  θ _ _ := 0

/-- Admissible feedback gain profile for `thm46Game` with non-zero stage-`1` gain. -/
def thm46K (k : Fin 2) (_ : Fin 2 → Bool) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
  if k = 0 then 0 else Matrix.of (Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)))

/-- Definitional unfolding of `thm46K`. -/
theorem thm46K_def (k : Fin 2) (b : Fin 2 → Bool) :
    thm46K k b =
      if k = 0 then 0 else Matrix.of (Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))) := by
  rfl

/-- Admissible feedback offset profile for `thm46Game` compensating `thm46K` along `x_1 = ![1]`. -/
noncomputable def thm46Sig (k : Fin 2) (_ : Fin 2 → Bool) : Fin 1 ⊕ Fin 1 → ℝ :=
  if k = 0 then 0 else Sum.elim (fun _ ↦ (-4 / 3 : ℝ)) (fun _ ↦ (-4 / 3 : ℝ))

/-- Definitional unfolding of `thm46Sig`. -/
theorem thm46Sig_def (k : Fin 2) (b : Fin 2 → Bool) :
    thm46Sig k b =
      if k = 0 then 0 else Sum.elim (fun _ ↦ (-4 / 3 : ℝ)) (fun _ ↦ (-4 / 3 : ℝ)) := by
  rfl

/-- `thm46Game.filtration` equals the exact σ-algebra generated by `thm46Game.noise`, starting from
`⊥`. -/
theorem thm46Game_filtration_eq_generated :
    thm46Game.filtration 0 = ⊥ ∧
    ∀ k : Fin 2,
      thm46Game.filtration k.succ =
        MeasurableSpace.comap
          (fun ω (j : Fin (k.val + 1)) ↦ thm46Game.noise ⟨j.val, by omega⟩ ω)
          inferInstance :=
  filtration_eq_generated_of_twoCoin rfl rfl

/-- `thm46Game` satisfies the full martingale-difference noise assumption. -/
theorem thm46Game_martingaleDiffNoise :
    MartingaleDiffNoise twoCoinMeasure thm46Game :=
  martingaleDiffNoise_of_twoCoin rfl rfl

/-- `thm46Game` satisfies admissible state coefficient regularity and adaptedness. -/
theorem thm46Game_admissibleStateCoeffs :
    AdmissibleStateCoeffs twoCoinMeasure thm46Game :=
  admissibleStateCoeffs_of_const ![true, true]
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `thm46Game` satisfies admissible cost coefficient regularity, adaptedness, and pointwise
symmetry. -/
theorem thm46Game_admissibleCostCoeffs :
    AdmissibleCostCoeffs twoCoinMeasure thm46Game :=
  admissibleCostCoeffs_of_std ![true, true]
    ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩
    ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩
    rfl rfl
    (fun k ↦ by fin_cases k <;> exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩)
    (fun k ↦ by fin_cases k <;> exact ⟨stronglyMeasurable_const, fun _ ↦ Matrix.transpose_one⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `thm46Game` satisfies uniform convexity with `δ = 1`. -/
theorem thm46Game_uniformConvexity : UniformConvexity thm46Game := by
  refine uniformConvexity_iff.mpr ⟨1, one_pos, fun _ ↦ ?_, fun k _ ↦ ?_⟩
  · exact ⟨by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 1) (by norm_num),
      by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)⟩
  · fin_cases k <;>
      exact ⟨by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
        by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 0) le_rfl,
        by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 1) (by norm_num),
        by simpa [thm46Game] using posSemidef_smul_one_fin1 (c := 1) (by norm_num)⟩

private theorem thm46_stage1_operators
    {T : Fin 3 → (Fin 2 → Bool) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ}
    {φ : Fin 3 → (Fin 2 → Bool) → (Fin 1 ⊕ Fin 1 → ℝ)}
    (hT : IsLyapunovProcess thm46Game twoCoinMeasure thm46K T)
    (hφ : IsLyapunovOffsetProcess thm46Game twoCoinMeasure thm46Sig T φ) (b : Fin 2 → Bool) :
    riccatiGamma thm46Game twoCoinMeasure T 1 b =
      Matrix.of (Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))) ∧
    riccatiUpsilon thm46Game twoCoinMeasure T 1 b =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ (2 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ))
        (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (2 : ℝ)) ∧
    riccatiPhi thm46Game twoCoinMeasure T φ 1 b = 0 := by
  have hT2 : T (1 : Fin 2).succ =
      fun _ ↦ Matrix.of (Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))) := by
    have hlast := ae_eq_iff_eq_twoCoinMeasure.mp (isLyapunovProcess_iff.mp hT).2.1
    change T (Fin.last 2) = _
    rw [hlast]
    ext ω i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [termWeightMat_def, thm46Game] <;> dsimp [Sum.elim] <;> simp
  have hφ2 : φ (1 : Fin 2).succ = 0 := by
    have hlast := ae_eq_iff_eq_twoCoinMeasure.mp (isLyapunovOffsetProcess_iff.mp hφ).2.1
    change φ (Fin.last 2) = 0
    rw [hlast]
    ext ω idx; rcases idx with idx | idx <;> simp [thm46Game]
  have hf1 : thm46Game.filtration (1 : Fin 2).castSucc = twoCoinFiltration 1 := rfl
  have hl3 : lambda3 thm46Game 1 b = 0 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [lambda3_def, thm46Game]
  have hl4 : lambda4 thm46Game 1 b = 0 := by
    ext i j; rcases j with j | j <;> simp [lambda4_def, thm46Game]
  have hceT : twoCoinMeasure[T (1 : Fin 2).succ | twoCoinFiltration 1] b =
      Matrix.of (Sum.elim (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ))) := by
    rw [hT2, condExp_const (twoCoinFiltration.le 1)]
  refine ⟨?_, ?_, ?_⟩
  · have hD1 : thm46Game.D 1 b = 0 := rfl
    rw [riccatiGamma_def, hf1, hl3, hD1, hceT]
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [lambda1_def, lambda6_def, thm46Game]
  · rw [riccatiUpsilon_def, hf1, hl3, hl4, hceT]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [lambda1_def, lambda2_def, lambda7_def, thm46Game, Matrix.mul_apply] <;>
      norm_num
  · have hb1 : thm46Game.b 1 b = 0 := rfl
    have hσ1 : thm46Game.σ 1 b = 0 := rfl
    rw [riccatiPhi_def, hf1, hl3, hb1, hσ1, hφ2, condExp_zero]
    ext idx; rcases idx with idx | idx <;> rw [vecLambda2_def] <;> simp [thm46Game]

/-- `(thm46K, thm46Sig)` is a closed-loop representation of open-loop Nash equilibria at initial
time `0` for `thm46Game`. -/
theorem thm46Game_isClosedLoopRepresentation :
    IsClosedLoopRepresentation thm46Game twoCoinMeasure thm46K thm46Sig := by
  have hw := thm46Game_martingaleDiffNoise.unitCondVarNoise
  have h21 := thm46Game_admissibleStateCoeffs
  have h22 := thm46Game_admissibleCostCoeffs
  have h23 := thm46Game_uniformConvexity
  have hK : IsBoundedFeedbackGain twoCoinFiltration twoCoinMeasure thm46K :=
    isBoundedFeedbackGain_iff.mpr fun k ↦ by
      fin_cases k <;> exact ⟨stronglyMeasurable_const, MemLp.of_discrete⟩
  have hsig : IsAdmissibleProcess twoCoinFiltration twoCoinMeasure thm46Sig :=
    isAdmissibleProcess_iff.mpr fun k ↦ by
      fin_cases k <;> exact ⟨stronglyMeasurable_const, MemLp.of_discrete⟩
  have hKs : IsAdmissibleClosedLoopStrategy thm46Game twoCoinMeasure thm46K thm46Sig :=
    isAdmissibleClosedLoopStrategy_iff.mpr ⟨hK, hsig⟩
  let T := lyapunovProcess thm46Game twoCoinMeasure thm46K
  have hT := lyapunovProcess_isLyapunovProcess hw h21 h22 hK
  let φ := lyapunovOffsetProcess thm46Game twoCoinMeasure thm46Sig T
  have hφ := lyapunovOffsetProcess_isLyapunovOffsetProcess hw h21 h22 hsig
    (isLyapunovProcess_iff.mp hT).1
  refine (isClosedLoopRepresentation_iff_projected_stationarity hw h21 h22 h23 hKs).mpr
    ⟨T, φ, hT, hφ, fun k ↦ Filter.EventuallyEq.of_eq ?_, fun k ↦ Filter.EventuallyEq.of_eq ?_⟩
  · ext b i j
    fin_cases k
    · have hγ0 : riccatiGamma thm46Game twoCoinMeasure T 0 b = 0 := by
        rw [riccatiGamma_def]
        have hl1 : lambda1 thm46Game 0 b = 0 := by
          ext r c; rcases r with r | r <;> rcases c with c | c <;> simp [lambda1_def, thm46Game]
        have hl3 : lambda3 thm46Game 0 b = 0 := by
          ext r c; rcases r with r | r <;> rcases c with c | c <;> simp [lambda3_def, thm46Game]
        have hl6 : lambda6 thm46Game 0 b = 0 := by
          ext r c; rcases r with r | r <;> rcases c with c | c <;> simp [lambda6_def, thm46Game]
        simp [hl1, hl3, hl6]
      have hK0 : thm46K 0 b = 0 := rfl
      change ((riccatiGamma thm46Game twoCoinMeasure T 0 b +
          riccatiUpsilon thm46Game twoCoinMeasure T 0 b * thm46K 0 b) *
          closedLoopTransition thm46Game thm46K 0 b) i j = 0
      rw [hγ0, hK0]; simp
    · have hΨ1 : closedLoopTransition thm46Game thm46K 1 b = 0 := by
        have hl2 : lambda2 thm46Game 0 b = 0 := by
          ext r c; rcases c with c | c <;> simp [lambda2_def, thm46Game]
        have hl4 : lambda4 thm46Game 0 b = 0 := by
          ext r c; rcases c with c | c <;> simp [lambda4_def, thm46Game]
        change closedLoopTransition thm46Game thm46K (0 : Fin 2).succ b = 0
        rw [closedLoopTransition_succ, hl2, hl4]
        simp [thm46Game, thm46K]
      change ((riccatiGamma thm46Game twoCoinMeasure T 1 b +
          riccatiUpsilon thm46Game twoCoinMeasure T 1 b * thm46K 1 b) *
          closedLoopTransition thm46Game thm46K 1 b) i j = 0
      rw [hΨ1]; simp
  · ext b idx
    fin_cases k
    · have hΦ0 : riccatiPhi thm46Game twoCoinMeasure T φ 0 b = 0 := by
        rw [riccatiPhi_def]
        have hl1 : lambda1 thm46Game 0 b = 0 := by
          ext r c; rcases r with r | r <;> rcases c with c | c <;> simp [lambda1_def, thm46Game]
        have hl3 : lambda3 thm46Game 0 b = 0 := by
          ext r c; rcases r with r | r <;> rcases c with c | c <;> simp [lambda3_def, thm46Game]
        have hv2 : vecLambda2 thm46Game 0 b = 0 := by
          ext r; rcases r with r | r <;> rw [vecLambda2_def] <;> simp [thm46Game]
        simp [hl1, hl3, hv2]
      have hx0 : closedLoopState thm46Game thm46K thm46Sig 0 0 b = 0 :=
        closedLoopState_zero thm46Game thm46K thm46Sig 0 b
      have hsig0 : thm46Sig 0 b = 0 := rfl
      change ((riccatiGamma thm46Game twoCoinMeasure T 0 b +
          riccatiUpsilon thm46Game twoCoinMeasure T 0 b * thm46K 0 b) *ᵥ
          closedLoopState thm46Game thm46K thm46Sig 0 0 b +
          (riccatiPhi thm46Game twoCoinMeasure T φ 0 b +
            riccatiUpsilon thm46Game twoCoinMeasure T 0 b *ᵥ thm46Sig 0 b)) idx = 0
      rw [hx0, hΦ0, hsig0]; simp
    · have ⟨hγ1, hΥ1, hΦ1⟩ := thm46_stage1_operators hT hφ b
      have hx1 : closedLoopState thm46Game thm46K thm46Sig 0 1 b = ![1] := by
        change closedLoopState thm46Game thm46K thm46Sig 0 (0 : Fin 2).succ b = ![1]
        rw [closedLoopState_succ]
        ext i; fin_cases i; simp [thm46Game, thm46K, thm46Sig]
      change ((riccatiGamma thm46Game twoCoinMeasure T 1 b +
          riccatiUpsilon thm46Game twoCoinMeasure T 1 b * thm46K 1 b) *ᵥ
          closedLoopState thm46Game thm46K thm46Sig 0 1 b +
          (riccatiPhi thm46Game twoCoinMeasure T φ 1 b +
            riccatiUpsilon thm46Game twoCoinMeasure T 1 b *ᵥ thm46Sig 1 b)) idx = 0
      rw [hγ1, hΥ1, hΦ1, hx1]
      rcases idx with idx | idx <;> fin_cases idx <;>
        simp [thm46K, thm46Sig, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] <;>
        norm_num

/-- Despite `thm46Game_isClosedLoopRepresentation`, for every backward Lyapunov matrix process `T`
and offset process `φ` associated with `(thm46K, thm46Sig)`, both unprojected stationarity
identities fail almost everywhere at stage `k = 1`. -/
theorem thm46Game_not_eq517_and_not_eq519
    (T : Fin 3 → (Fin 2 → Bool) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
    (φ : Fin 3 → (Fin 2 → Bool) → (Fin 1 ⊕ Fin 1 → ℝ))
    (hT : IsLyapunovProcess thm46Game twoCoinMeasure thm46K T)
    (hφ : IsLyapunovOffsetProcess thm46Game twoCoinMeasure thm46Sig T φ) :
    ¬ ((fun ω ↦ riccatiGamma thm46Game twoCoinMeasure T 1 ω +
          riccatiUpsilon thm46Game twoCoinMeasure T 1 ω * thm46K 1 ω)
        =ᵐ[twoCoinMeasure] 0) ∧
    ¬ ((fun ω ↦ riccatiPhi thm46Game twoCoinMeasure T φ 1 ω +
          riccatiUpsilon thm46Game twoCoinMeasure T 1 ω *ᵥ thm46Sig 1 ω)
        =ᵐ[twoCoinMeasure] 0) := by
  let b₀ : Fin 2 → Bool := ![true, true]
  have ⟨hγ1, hΥ1, hΦ1⟩ := thm46_stage1_operators hT hφ b₀
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hval :=
      congrArg (fun M ↦ M (Sum.inl 0) 0) (congr_fun (ae_eq_iff_eq_twoCoinMeasure.mp h1) b₀)
    dsimp only [Pi.zero_apply] at hval
    rw [hγ1, hΥ1] at hval
    simp [thm46K, Matrix.mul_apply, Fintype.sum_sum_type] at hval
    norm_num at hval
  · have hval := congr_fun (congr_fun (ae_eq_iff_eq_twoCoinMeasure.mp h2) b₀) (Sum.inl 0)
    dsimp only [Pi.zero_apply] at hval
    rw [hΦ1, hΥ1] at hval
    simp [thm46Sig, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hval
    norm_num at hval

end Papers.arxiv_2410_01741
