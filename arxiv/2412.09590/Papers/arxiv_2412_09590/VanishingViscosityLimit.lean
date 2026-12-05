module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.WeakDMVConvergence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vanishing-Viscosity Convergence to Dissipative Measure-Valued Solutions (Theorem 2.1)

This module completes the vanishing-viscosity convergence theorem (`Theorem 2.1`,
`\label{first result}`) in Section 3 of `arXiv:2412.09590` under standard Lean axioms:

1. **Support lower bound (`support_lower_of_viscous_lower`)**: proves `\eqref{supp22}` from a
   uniform positive lower density bound $0 < c_\varrho \le \varrho_{\varepsilon_k}$ on
   $[0, T] \times \mathbb{T}^d$.
2. **Compatibility from lower density (`compatibility_of_viscous_lower`)**: proves
   `\eqref{compatibility first}` / `\eqref{compatibility second}` (with normalized torus mean
   `torusMean`) via the slicewise fractional Poincaré–Young bound (`compatibility_slice_bound`).
3. **Theorem 2.1 (`exists_dissipativeMeasureValuedSol_of_lower_density`,
   `exists_dissipativeMeasureValuedSol`) and non-vacuity witness
   (`shear_viscous_family_hypotheses_nonvacuous`)**: proves convergence to a full
   `IsDissipativeMeasureValuedSol` under uniform positive lower density bound and witnesses joint
   satisfiability on the non-stationary sinusoidal shear-eigenmode family for $d \ge 2$.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ContDiff ENNReal NNReal RealInnerProductSpace ZeroAtInfty

private lemma integrable_univ_sum_fn {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i : ι, f i a) μ := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact int_add_fn (hf i) ih

/-! ### 1. Support lower bound (`\eqref{supp22}`) and compatibility -/

/-- **Support lower bound (`\eqref{supp22}`)**: A uniform positive lower density bound
$0 < c_\varrho \le \varrho_k$ on $[0, T] \times \mathbb{T}^d$ passes to the generated Young measure
$\nu$, yielding $\mathrm{supp}(\nu_{t, x}) \subseteq \{z \in U \mid c_\varrho \le s\}$ for a.e.
$t \in (0, T)$ and a.e. $x \in \mathbb{T}^d$. -/
theorem support_lower_of_viscous_lower {d : ℕ} {T γ E₀ c_ρ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)}
    (_hT : 0 < T) (hc : 0 < c_ρ)
    (hlower : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, c_ρ ≤ ρ k t x)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
      Measure.support (ν (t, x)) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z} := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ_Q := inferInstance
  have hA_cl : IsClosed {z : StateSpace d | c_ρ ≤ stateDensity z} :=
    isClosed_le continuous_const (continuous_stateDensity d)
  have huA : ∀ k, ∀ᵐ p ∂μ_Q,
      mkState (ρ k p.1 p.2) (u k p.1 p.2) ∈ {z : StateSpace d | c_ρ ≤ stateDensity z} := fun k ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
      with p hp
    have hlo := hlower k p.1 (Ioo_subset_Icc_self hp) p.2
    change c_ρ ≤ stateDensity (mkState (ρ k p.1 p.2) (u k p.1 p.2))
    rw [stateDensity_mkState_of_nonneg (hc.le.trans hlo)]
    exact hlo
  exact Measure.ae_ae_of_ae_prod
    (youngMeasure_ae_support_subset_of_closed hlim.young_ν hlim.young_gen hA_cl huA)

/-- Slicewise fractional Poincaré–Young compatibility inequality on $\mathbb{T}^d$. -/
private lemma compatibility_slice_bound {d : ℕ} [NeZero d] {lam γ c_ρ : ℝ}
    (hlam0 : 0 < lam) (hγ : 2 ≤ γ) (hc : 0 < c_ρ)
    {ν_t : PeriodicTorus d → Measure (StateSpace d)} (hν_t : IsYoungMeasure ν_t)
    {U_t : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hU_t : IsC1Torus U_t)
    (hsupp : ∀ᵐ x ∂volume, Measure.support (ν_t x) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z})
    (hE_z : ∀ᵐ x ∂volume, Integrable
      (fun z : StateSpace d ↦ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν_t x))
    (hV2_z : ∀ᵐ x ∂volume, Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν_t x))
    (hV2_x : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν_t x) (fun z ↦ ‖stateVel z‖ ^ 2)) volume)
    (hw_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) volume) :
    (∫ x : PeriodicTorus d,
      youngPairing (ν_t x) (fun z ↦
        ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν_t y))) -
          (U_t x - torusMean U_t)‖ ^ 2)) ≤
    ((Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam) / (2 * (2 * Real.pi) ^ d * c_ρ ^ 2)) *
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2) := by
  let V_d : ℝ := (2 * Real.pi) ^ d
  have hVd_pos : 0 < V_d := by positivity
  have hvol_real : (volume : Measure (PeriodicTorus d)).real univ = V_d := by
    rw [Measure.real, volume_periodicTorus_univ, ENNReal.toReal_ofReal hVd_pos.le]
  have hvm_int : Integrable (fun x : PeriodicTorus d ↦ youngMeanVel (ν_t x)) volume :=
    integrable_youngMeanVel_of_vel_sq hν_t hV2_z hV2_x
  have hU_int : Integrable U_t volume :=
    hU_t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X_z : PeriodicTorus d → StateSpace d → EuclideanSpace ℝ (Fin d) :=
    fun x z ↦ stateVel z - U_t x
  let μ_X : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun x ↦ youngMeanVel (ν_t x) - U_t x
  have hμX_int : Integrable μ_X volume := hvm_int.sub hU_int
  let M_X : EuclideanSpace ℝ (Fin d) := torusMean μ_X
  have hM_eq : torusMean (fun y ↦ youngMeanVel (ν_t y)) - torusMean U_t = M_X :=
    (torusMean_sub hvm_int hU_int).symm
  have hint_μX : ∫ x : PeriodicTorus d, μ_X x = V_d • M_X := by
    dsimp only [M_X]; rw [torusMean_def, smul_smul, mul_inv_cancel₀ hVd_pos.ne', one_smul]
  let A : PeriodicTorus d → ℝ := fun x ↦ youngPairing (ν_t x) (fun z ↦ ‖X_z x z‖ ^ 2)
  have hXz_int : ∀ᵐ x ∂volume,
      Integrable (X_z x) (ν_t x) ∧ Integrable (fun z ↦ ‖X_z x z‖ ^ 2) (ν_t x) ∧
      youngVecPairing (ν_t x) (X_z x) = μ_X x ∧
      A x = youngPairing (ν_t x) (fun z ↦ ‖stateVel z‖ ^ 2) -
        2 * ⟪youngMeanVel (ν_t x), U_t x⟫ + ‖U_t x‖ ^ 2 := by
    filter_upwards [hV2_z] with x hxV2
    have := hν_t.isProbabilityMeasure x
    obtain ⟨hv_i, _⟩ := integrable_stateVel_of_sq hxV2
    have hX1 : Integrable (X_z x) (ν_t x) := hv_i.sub (integrable_const (U_t x))
    have hinner_i : Integrable (fun z ↦ ⟪stateVel z, U_t x⟫) (ν_t x) :=
      ((innerSL ℝ (U_t x)).integrable_comp hv_i).congr
        (Eventually.of_forall fun z ↦ real_inner_comm (stateVel z) (U_t x))
    have hX2_eq : (fun z ↦ ‖X_z x z‖ ^ 2) =
        fun z ↦ ‖stateVel z‖ ^ 2 - 2 * ⟪stateVel z, U_t x⟫ + ‖U_t x‖ ^ 2 :=
      funext fun z ↦ norm_sub_sq_real (stateVel z) (U_t x)
    have hX2 : Integrable (fun z ↦ ‖X_z x z‖ ^ 2) (ν_t x) := by
      rw [hX2_eq]
      exact int_add_fn (int_sub_fn hxV2 (hinner_i.const_mul 2)) (integrable_const _)
    have hvec : youngVecPairing (ν_t x) (X_z x) = μ_X x := by
      rw [youngVecPairing_def, integral_sub hv_i (integrable_const (U_t x)),
        integral_const, probReal_univ, one_smul, ← youngVecPairing_def, ← youngMeanVel_def]
    have hA_val : A x = youngPairing (ν_t x) (fun z ↦ ‖stateVel z‖ ^ 2) -
        2 * ⟪youngMeanVel (ν_t x), U_t x⟫ + ‖U_t x‖ ^ 2 := by
      dsimp only [A]
      rw [youngPairing_apply, hX2_eq,
        integral_add_fn' (int_sub_fn hxV2 (hinner_i.const_mul 2)) (integrable_const _),
        integral_sub_fn' hxV2 (hinner_i.const_mul 2), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← youngPairing_apply, ← youngPairing_apply,
        ← inner_youngVecPairing hv_i (U_t x), ← youngMeanVel_def]
    exact ⟨hX1, hX2, hvec, hA_val⟩
  have hA_int : Integrable A volume := by
    have h1 : Integrable (fun x : PeriodicTorus d ↦
        youngPairing (ν_t x) (fun z ↦ ‖stateVel z‖ ^ 2) -
          2 * ⟪youngMeanVel (ν_t x), U_t x⟫ + ‖U_t x‖ ^ 2) volume := by
      obtain ⟨BU, hBU⟩ := (isCompact_univ.image hU_t.continuous.norm).bddAbove
      have hin_x : Integrable (fun x ↦ ⟪youngMeanVel (ν_t x), U_t x⟫) volume :=
        (hvm_int.norm.const_mul (max BU 0)).mono'
          (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd |>.comp_aestronglyMeasurable
            (hvm_int.aestronglyMeasurable.prodMk hU_t.continuous.aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact ((abs_real_inner_le_norm (youngMeanVel (ν_t x)) (U_t x)).trans
              (mul_le_mul_of_nonneg_left ((hBU ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _))
                (norm_nonneg _))).trans_eq (mul_comm _ _))
      have hUsq_x : Integrable (fun x ↦ ‖U_t x‖ ^ 2) volume :=
        (hU_t.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact int_add_fn (int_sub_fn hV2_x (hin_x.const_mul 2)) hUsq_x
    exact h1.congr (hXz_int.mono fun x hx ↦ hx.2.2.2.symm)
  -- Step A: LHS equals `(∫ x, A x) - V_d * ‖M_X‖ ^ 2`
  have hlhs_eq : (∫ x : PeriodicTorus d,
      youngPairing (ν_t x) (fun z ↦
        ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν_t y))) -
          (U_t x - torusMean U_t)‖ ^ 2)) =
      (∫ x, A x) - V_d * ‖M_X‖ ^ 2 := by
    have hae_l : (fun x : PeriodicTorus d ↦
        youngPairing (ν_t x) (fun z ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν_t y))) -
            (U_t x - torusMean U_t)‖ ^ 2)) =ᵐ[volume]
        fun x ↦ A x - 2 * ⟪μ_X x, M_X⟫ + ‖M_X‖ ^ 2 := by
      filter_upwards [hXz_int] with x ⟨hX1, hX2, hvec, _⟩
      have := hν_t.isProbabilityMeasure x
      have hsub_eq : ∀ z : StateSpace d,
          (stateVel z - torusMean (fun y ↦ youngMeanVel (ν_t y))) - (U_t x - torusMean U_t) =
            X_z x z - M_X := fun z ↦ by
        rw [← hM_eq]; dsimp only [X_z]; abel
      have hexp : (fun z : StateSpace d ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν_t y))) -
            (U_t x - torusMean U_t)‖ ^ 2) =
          fun z ↦ ‖X_z x z‖ ^ 2 - 2 * ⟪X_z x z, M_X⟫ + ‖M_X‖ ^ 2 :=
        funext fun z ↦ by rw [hsub_eq z, norm_sub_sq_real]
      have hin_i : Integrable (fun z ↦ ⟪X_z x z, M_X⟫) (ν_t x) :=
        ((innerSL ℝ M_X).integrable_comp hX1).congr
          (Eventually.of_forall fun z ↦ real_inner_comm (X_z x z) M_X)
      rw [youngPairing_apply, hexp,
        integral_add_fn' (int_sub_fn hX2 (hin_i.const_mul 2)) (integrable_const _),
        integral_sub_fn' hX2 (hin_i.const_mul 2), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← youngPairing_apply, ← youngPairing_apply,
        ← inner_youngVecPairing hX1 M_X, hvec]
    have hin_μ : Integrable (fun x ↦ ⟪μ_X x, M_X⟫) volume :=
      ((innerSL ℝ M_X).integrable_comp hμX_int).congr
        (Eventually.of_forall fun x ↦ real_inner_comm (μ_X x) M_X)
    have hint_in : ∫ x : PeriodicTorus d, ⟪μ_X x, M_X⟫ = V_d * ‖M_X‖ ^ 2 := by
      have hcomm : (fun x ↦ ⟪μ_X x, M_X⟫) = fun x ↦ (innerSL ℝ M_X) (μ_X x) :=
        funext fun x ↦ real_inner_comm M_X (μ_X x)
      rw [integral_congr_ae (Eventually.of_forall (congrFun hcomm)),
        ContinuousLinearMap.integral_comp_comm (innerSL ℝ M_X) hμX_int, hint_μX,
        innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hae_l,
      integral_add_fn' (int_sub_fn hA_int (hin_μ.const_mul 2)) (integrable_const _),
      integral_sub_fn' hA_int (hin_μ.const_mul 2), integral_const_mul, hint_in,
      integral_const, hvol_real, smul_eq_mul]
    ring
  -- Step B: Unweighted double integral over `PeriodicTorus d × PeriodicTorus d`
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  let B : PeriodicTorus d × PeriodicTorus d → ℝ := fun p ↦
    youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦ ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2)
  have hae_B : B =ᵐ[volume] fun p : PeriodicTorus d × PeriodicTorus d ↦
      A p.1 * (1 : ℝ) + (1 : ℝ) * A p.2 - 2 * ∑ i : Fin d, (μ_X p.1 i) * (μ_X p.2 i) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hXz_int,
      Measure.quasiMeasurePreserving_snd.ae hXz_int]
      with p ⟨hX1_1, hX2_1, hvec_1, _⟩ ⟨hX1_2, hX2_2, hvec_2, _⟩
    have := hν_t.isProbabilityMeasure p.1
    have := hν_t.isProbabilityMeasure p.2
    have hcoord_i : ∀ (x : PeriodicTorus d), Integrable (X_z x) (ν_t x) →
        youngVecPairing (ν_t x) (X_z x) = μ_X x → ∀ i : Fin d,
        Integrable (fun z ↦ X_z x z i) (ν_t x) ∧ ∫ z, X_z x z i ∂(ν_t x) = μ_X x i :=
      fun x hXi hv i ↦ by
        have hi : Integrable (fun z ↦ X_z x z i) (ν_t x) := by
          simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply] using
            (projL i).integrable_comp hXi
        have heq := ContinuousLinearMap.integral_comp_comm (projL i) hXi
        rw [← youngVecPairing_def, hv] at heq
        exact ⟨hi, by simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply] using heq⟩
    have hexp : (fun w : StateSpace d × StateSpace d ↦ ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2) =
        fun w ↦ (‖X_z p.1 w.1‖ ^ 2 * (1 : ℝ) + (1 : ℝ) * ‖X_z p.2 w.2‖ ^ 2) -
          2 * ∑ i : Fin d, (X_z p.1 w.1 i) * (X_z p.2 w.2 i) :=
      funext fun w ↦ by
        rw [norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simp_rw [mul_comm (X_z p.2 w.2 _) (X_z p.1 w.1 _)]; ring
    have hi1 : Integrable (fun w : StateSpace d × StateSpace d ↦
        ‖X_z p.1 w.1‖ ^ 2 * (1 : ℝ)) ((ν_t p.1).prod (ν_t p.2)) :=
      hX2_1.mul_prod (integrable_const 1)
    have hi2 : Integrable (fun w : StateSpace d × StateSpace d ↦
        (1 : ℝ) * ‖X_z p.2 w.2‖ ^ 2) ((ν_t p.1).prod (ν_t p.2)) :=
      (integrable_const 1).mul_prod hX2_2
    have hisum : Integrable (fun w : StateSpace d × StateSpace d ↦
        ∑ i : Fin d, (X_z p.1 w.1 i) * (X_z p.2 w.2 i)) ((ν_t p.1).prod (ν_t p.2)) :=
      integrable_univ_sum_fn fun i ↦
        (hcoord_i p.1 hX1_1 hvec_1 i).1.mul_prod (hcoord_i p.2 hX1_2 hvec_2 i).1
    dsimp only [B]
    rw [youngPairing_apply, hexp, integral_sub_fn' (int_add_fn hi1 hi2) (hisum.const_mul 2),
      integral_add_fn' hi1 hi2, integral_const_mul 2 _,
      integral_finsetSum Finset.univ
        (f := fun i (w : StateSpace d × StateSpace d) ↦ (X_z p.1 w.1 i) * (X_z p.2 w.2 i))
        fun i _ ↦ (hcoord_i p.1 hX1_1 hvec_1 i).1.mul_prod (hcoord_i p.2 hX1_2 hvec_2 i).1,
      integral_prod_mul (f := fun z ↦ ‖X_z p.1 z‖ ^ 2) (g := fun _ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ ‖X_z p.2 z‖ ^ 2)]
    have hsum_eq : (∑ i : Fin d, ∫ w, (X_z p.1 w.1 i) * (X_z p.2 w.2 i)
        ∂((ν_t p.1).prod (ν_t p.2))) = ∑ i : Fin d, (μ_X p.1 i) * (μ_X p.2 i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_prod_mul (f := fun z ↦ X_z p.1 z i) (g := fun z ↦ X_z p.2 z i),
          (hcoord_i p.1 hX1_1 hvec_1 i).2, (hcoord_i p.2 hX1_2 hvec_2 i).2]
    rw [hsum_eq, integral_const, integral_const, probReal_univ, probReal_univ]
    simp [A, youngPairing_apply]
  have hμX_coord : ∀ i : Fin d, Integrable (fun x ↦ μ_X x i) volume ∧
      ∫ x, μ_X x i = V_d * M_X i := fun i ↦ by
    have hi : Integrable (fun x ↦ μ_X x i) volume := by
      simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply] using
        (projL i).integrable_comp hμX_int
    have heq := ContinuousLinearMap.integral_comp_comm (projL i) hμX_int
    rw [hint_μX, ContinuousLinearMap.map_smul, smul_eq_mul] at heq
    exact ⟨hi, by simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply] using heq⟩
  have hB_rhs_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      A p.1 * (1 : ℝ) + (1 : ℝ) * A p.2 - 2 * ∑ i : Fin d, (μ_X p.1 i) * (μ_X p.2 i)) volume := by
    rw [Measure.volume_eq_prod]
    exact int_sub_fn (int_add_fn (hA_int.mul_prod (integrable_const 1))
        ((integrable_const 1).mul_prod hA_int))
      ((integrable_univ_sum_fn fun i ↦
        (hμX_coord i).1.mul_prod (hμX_coord i).1).const_mul 2)
  have hB_int : Integrable B volume := hB_rhs_int.congr hae_B.symm
  have hint_B : ∫ p : PeriodicTorus d × PeriodicTorus d, B p =
      2 * V_d * ((∫ x, A x) - V_d * ‖M_X‖ ^ 2) := by
    rw [integral_congr_ae hae_B, Measure.volume_eq_prod]
    have hi1 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ A p.1 * (1 : ℝ))
        (volume.prod volume) := hA_int.mul_prod (integrable_const (1 : ℝ))
    have hi2 : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ (1 : ℝ) * A p.2)
        (volume.prod volume) := (integrable_const (1 : ℝ)).mul_prod hA_int
    have his := integrable_univ_sum_fn fun i ↦ (hμX_coord i).1.mul_prod (hμX_coord i).1
    rw [integral_sub_fn' (int_add_fn hi1 hi2) (his.const_mul 2),
      integral_add_fn' hi1 hi2, integral_const_mul 2 _,
      integral_finsetSum Finset.univ
        (f := fun i (p : PeriodicTorus d × PeriodicTorus d) ↦ (μ_X p.1 i) * (μ_X p.2 i))
        fun i _ ↦ (hμX_coord i).1.mul_prod (hμX_coord i).1,
      integral_prod_mul (f := A) (g := fun _ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ ↦ (1 : ℝ)) (g := A),
      integral_const, hvol_real, smul_eq_mul]
    have hsum_p : (∑ i : Fin d, ∫ p : PeriodicTorus d × PeriodicTorus d,
        (μ_X p.1 i) * (μ_X p.2 i) ∂(volume.prod volume)) = V_d ^ 2 * ‖M_X‖ ^ 2 := by
      calc (∑ i : Fin d, ∫ p : PeriodicTorus d × PeriodicTorus d,
              (μ_X p.1 i) * (μ_X p.2 i) ∂(volume.prod volume))
          = ∑ i : Fin d, (V_d * M_X i) * (V_d * M_X i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [integral_prod_mul (f := fun x ↦ μ_X x i) (g := fun x ↦ μ_X x i),
                (hμX_coord i).2]
        _ = V_d ^ 2 * ∑ i : Fin d, M_X i * M_X i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = V_d ^ 2 * ‖M_X‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq M_X, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, dotProduct]
    rw [hsum_p]; ring
  -- Step C: Pointwise a.e. lower density and fractional kernel comparison on `p`
  let K_rpow : ℝ := (Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hK_pos : 0 < K_rpow :=
    Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) Real.pi_pos) _
  have hdiag_ae : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume, p.1 ≠ p.2 := by
    rw [ae_iff]; simpa [Classical.not_not] using (volume_diag_periodicTorus_eq_zero (d := d))
  have hae_le_B : B ≤ᵐ[volume] fun p : PeriodicTorus d × PeriodicTorus d ↦
      (K_rpow / c_ρ ^ 2) * (youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
        periodicFracKernel lam (p.1 - p.2)) := by
    filter_upwards [hdiag_ae, Measure.quasiMeasurePreserving_fst.ae hsupp,
      Measure.quasiMeasurePreserving_snd.ae hsupp,
      Measure.quasiMeasurePreserving_fst.ae hE_z,
      Measure.quasiMeasurePreserving_snd.ae hE_z,
      Measure.quasiMeasurePreserving_fst.ae hV2_z,
      Measure.quasiMeasurePreserving_snd.ae hV2_z,
      Measure.quasiMeasurePreserving_fst.ae hXz_int,
      Measure.quasiMeasurePreserving_snd.ae hXz_int]
      with p hp_ne hs1 hs2 hE1 hE2 hV1 hV2 ⟨_, hX2_1, _, _⟩ ⟨_, hX2_2, _, _⟩
    have := hν_t.isProbabilityMeasure p.1
    have := hν_t.isProbabilityMeasure p.2
    obtain ⟨hss_i, hdv_i, _⟩ := integrable_binaryTensor_moments hγ hE1 hE2 hV1 hV2
    have hXdiff_eq : ∀ w : StateSpace d × StateSpace d,
        (stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2) = X_z p.1 w.1 - X_z p.2 w.2 :=
      fun _ ↦ by dsimp only [X_z]; abel
    have hB_w_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2) ((ν_t p.1).prod (ν_t p.2)) := by
      refine ((int_add_fn (hX2_1.mul_prod (integrable_const (1 : ℝ)))
        ((integrable_const (1 : ℝ)).mul_prod hX2_2)).const_mul 2).mono'
        ((((((continuous_stateVel d).sub continuous_const).comp continuous_fst).sub
          (((continuous_stateVel d).sub continuous_const).comp continuous_snd)).norm.pow 2
          ).aestronglyMeasurable)
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [norm_sub_le (X_z p.1 w.1) (X_z p.2 w.2),
            sq_nonneg (‖X_z p.1 w.1‖ - ‖X_z p.2 w.2‖), norm_nonneg (X_z p.1 w.1),
            norm_nonneg (X_z p.2 w.2), norm_nonneg (X_z p.1 w.1 - X_z p.2 w.2)])
    have hW_w_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2)
        ((ν_t p.1).prod (ν_t p.2)) := by
      refine ((int_add_fn hdv_i (hss_i.mul_const (‖U_t p.1 - U_t p.2‖ ^ 2))).const_mul 2).mono'
        ((((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).mul
          (((((continuous_stateVel d).comp continuous_fst).sub
            ((continuous_stateVel d).comp continuous_snd)).sub continuous_const).norm.pow 2)
          ).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          have hd1 := stateDensity_nonneg w.1
          have hd2 := stateDensity_nonneg w.2
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hd1 hd2) (sq_nonneg _))]
          have hsq : ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2 ≤
              2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2 + 2 * ‖U_t p.1 - U_t p.2‖ ^ 2 := by
            nlinarith [norm_sub_le (stateVel w.1 - stateVel w.2) (U_t p.1 - U_t p.2),
              sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖U_t p.1 - U_t p.2‖),
              norm_nonneg (stateVel w.1 - stateVel w.2), norm_nonneg (U_t p.1 - U_t p.2),
              norm_nonneg ((stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2))]
          exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg hd1 hd2)).trans_eq (by ring))
    have hae_w1 : ∀ᵐ z ∂(ν_t p.1), c_ρ ≤ stateDensity z := by
      rw [ae_iff]
      exact measure_mono_null (Set.compl_subset_compl.mpr hs1) Measure.measure_compl_support
    have hae_w2 : ∀ᵐ z ∂(ν_t p.2), c_ρ ≤ stateDensity z := by
      rw [ae_iff]
      exact measure_mono_null (Set.compl_subset_compl.mpr hs2) Measure.measure_compl_support
    have hyp_le : B p ≤ (c_ρ ^ 2)⁻¹ * youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) := by
      dsimp only [B]; rw [← youngPairing_const_mul]
      refine youngPairing_mono_ae hB_w_i (hW_w_i.const_mul (c_ρ ^ 2)⁻¹) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_w1,
        Measure.quasiMeasurePreserving_snd.ae hae_w2] with w hw1 hw2
      rw [hXdiff_eq w]
      have hss_ge : c_ρ ^ 2 ≤ stateDensity w.1 * stateDensity w.2 := by
        nlinarith [hc.le]
      have hmul := mul_le_mul_of_nonneg_right hss_ge (sq_nonneg ‖X_z p.1 w.1 - X_z p.2 w.2‖)
      calc ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2
          = (c_ρ ^ 2)⁻¹ * (c_ρ ^ 2 * ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2) := by
              field_simp [hc.ne']
        _ ≤ (c_ρ ^ 2)⁻¹ * (stateDensity w.1 * stateDensity w.2 *
              ‖X_z p.1 w.1 - X_z p.2 w.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    have hκ_ge : 1 ≤ K_rpow * periodicFracKernel lam (p.1 - p.2) := by
      have hinv := inv_rpow_sqrt_pi_le_periodicFracKernel hlam0 (sub_ne_zero.mpr hp_ne)
      calc (1 : ℝ) = K_rpow * K_rpow⁻¹ := (mul_inv_cancel₀ hK_pos.ne').symm
        _ ≤ K_rpow * periodicFracKernel lam (p.1 - p.2) :=
            mul_le_mul_of_nonneg_left hinv hK_pos.le
    have hW_nn : 0 ≤ youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) := by
      rw [youngPairing_apply]
      exact integral_nonneg fun w ↦ mul_nonneg
        (mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)) (sq_nonneg _)
    calc B p
        ≤ (c_ρ ^ 2)⁻¹ * (youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) * 1) := by
            rw [mul_one]; exact hyp_le
      _ ≤ (c_ρ ^ 2)⁻¹ * (youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
            (K_rpow * periodicFracKernel lam (p.1 - p.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ_ge hW_nn) (by positivity)
      _ = (K_rpow / c_ρ ^ 2) * (youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) := by ring
  have hint_le := integral_mono_ae hB_int (hw_int.const_mul (K_rpow / c_ρ ^ 2)) hae_le_B
  rw [hint_B, integral_const_mul] at hint_le
  rw [hlhs_eq]
  calc (∫ x, A x) - V_d * ‖M_X‖ ^ 2
      = (2 * V_d)⁻¹ * (2 * V_d * ((∫ x, A x) - V_d * ‖M_X‖ ^ 2)) := by
          field_simp [hVd_pos.ne']
    _ ≤ (2 * V_d)⁻¹ * ((K_rpow / c_ρ ^ 2) *
          ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
              stateDensity w.1 * stateDensity w.2 *
                ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (K_rpow / (2 * V_d * c_ρ ^ 2)) *
          ∫ p : PeriodicTorus d × PeriodicTorus d,
            youngPairing ((ν_t p.1).prod (ν_t p.2)) (fun w ↦
              stateDensity w.1 * stateDensity w.2 *
                ‖(stateVel w.1 - stateVel w.2) - (U_t p.1 - U_t p.2)‖ ^ 2) *
              periodicFracKernel lam (p.1 - p.2) := by ring

/-- **Compatibility condition from lower density (`\eqref{compatibility first}` /
`\eqref{compatibility second}`)**: Under a uniform lower density support bound
$0 < c_\varrho \le s$ for $\nu$, the weak dissipative measure-valued solution extracted from a
viscous sequence satisfies the normalized-mean compatibility condition
`\eqref{compatibility second}`. -/
theorem compatibility_of_viscous_lower {d : ℕ} [NeZero d] {T lam γ E₀ c_ρ : ℝ}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {G : ℕ → Set ℝ} {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} {D : ℝ → ℝ}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hE₀ : 0 ≤ E₀) (hc : 0 < c_ρ)
    (hlim : ViscousYoungCWeakLimit T γ E₀ ρ u G ν)
    (hnl_int : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume)
    (hnl_bd : ∀ k, (1 / 2 : ℝ) * ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
      ρ k q.1 q.2.1 * ρ k q.1 q.2.2 * ‖u k q.1 q.2.1 - u k q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀)
    (hweak : IsWeakDissipativeMeasureValuedSol T lam γ ν₀ ν D)
    (hsupp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume,
      Measure.support (ν (t, x)) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z}) :
    ∃ C_lam > 0, ∀ (U : ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)),
      IsC1SpaceTime T U → ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        (∫ t in Ioo 0 τ, ∫ x : PeriodicTorus d,
          youngPairing (ν (t, x)) (fun z ↦
            ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
              (U t x - torusMean (U t))‖ ^ 2)) ≤
        C_lam * (∫ t in Ioo 0 τ, ∫ p : PeriodicTorus d × PeriodicTorus d,
          youngPairing (binaryTensorYoungMeasure ν (t, p)) (fun w ↦
            stateDensity w.1 * stateDensity w.2 *
              ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
            periodicFracKernel lam (p.1 - p.2)) +
        C_lam * D τ := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  let μ_P : Measure (ℝ × PeriodicTorus d × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let C_lam : ℝ :=
    (Real.sqrt d * Real.pi) ^ ((d : ℝ) + 2 * lam) / (2 * (2 * Real.pi) ^ d * c_ρ ^ 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hC_pos : 0 < C_lam :=
    div_pos (Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) Real.pi_pos) _)
      (by positivity)
  refine ⟨C_lam, hC_pos, fun U hU ↦ ?_⟩
  -- 1. Fiberwise `‖stateVel‖^2` and energy integrability from `hweak.energy_bdd` + `hsupp`
  obtain ⟨_, _, hbdd_E⟩ := hweak.energy_bdd
  obtain ⟨_, _, _, _, hae_E_Q⟩ := viscous_limit_density_momentum_integrable hT hγ hE₀ hlim
  have hae_supp_Q : ∀ᵐ r ∂μ_Q,
      Measure.support (ν r) ⊆ {z : StateSpace d | c_ρ ≤ stateDensity z} := by
    have hA_cl : IsClosed {z : StateSpace d | c_ρ ≤ stateDensity z} :=
      isClosed_le continuous_const (continuous_stateDensity d)
    have hsm : Measurable (fun r : ℝ × PeriodicTorus d ↦
        (ν r) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ) := by
      simpa only [IsYoungMeasure.toKernel_apply] using
        ProbabilityTheory.Kernel.measurable_coe hlim.young_ν.toKernel hA_cl.measurableSet.compl
    have hae0 : ∀ᵐ r ∂μ_Q, (ν r) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ = 0 := by
      rw [ae_iff]
      change (μ_T.prod volume)
        ((fun r ↦ (ν r) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ) ⁻¹' {0}ᶜ) = 0
      rw [Measure.prod_apply (hsm (measurableSet_singleton 0).compl)]
      refine (lintegral_congr_ae (g := fun _ ↦ 0) (hsupp.mono fun t ht ↦ ?_)).trans lintegral_zero
      change volume {x : PeriodicTorus d |
        (ν (t, x)) {z : StateSpace d | c_ρ ≤ stateDensity z}ᶜ ≠ 0} = 0
      rw [← ae_iff]
      exact ht.mono fun x hx ↦
        measure_mono_null (Set.compl_subset_compl.mpr hx) Measure.measure_compl_support
    exact hae0.mono fun r hr ↦ Measure.support_subset_of_isClosed hA_cl (mem_ae_iff.mpr hr)
  have hae_EV_Q : ∀ᵐ r ∂μ_Q,
      Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν r) ∧
      Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν r) := by
    filter_upwards [hae_E_Q, hae_supp_Q] with r hrE hr_supp
    have := hlim.young_ν.isProbabilityMeasure r
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) (ν r) :=
      (hrE.const_mul (max (γ - 1) 2)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
            (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
          exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    have hae_s : ∀ᵐ z ∂(ν r), c_ρ ≤ stateDensity z := by
      rw [ae_iff]
      exact measure_mono_null (Set.compl_subset_compl.mpr hr_supp) Measure.measure_compl_support
    have hV : Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν r) :=
      (hrE.const_mul (c_ρ⁻¹ * 2)).mono'
        ((continuous_stateVel d).norm.pow 2).aestronglyMeasurable
        (hae_s.mono fun z hz ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
          exact vel_sq_le_of_lower_density hγ hc hz)
    exact ⟨hE', hV⟩
  -- 2. Space-time integrability of the binary-tensor RHS integrand `G_joint`
  let G_joint : ℝ × PeriodicTorus d × PeriodicTorus d → ℝ := fun q ↦
    youngPairing (binaryTensorYoungMeasure ν q) (fun w ↦
      stateDensity w.1 * stateDensity w.2 *
        ‖(stateVel w.1 - stateVel w.2) - (U q.1 q.2.1 - U q.1 q.2.2)‖ ^ 2) *
      periodicFracKernel lam (q.2.1 - q.2.2)
  have hI1_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    have hi := hweak.nonlocal_diss_integrable
    rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hi
  obtain ⟨_, hI2_on, _⟩ := tendsto_nonlocal_momentum_limit hT hlam0 hlam1 hγ hE₀ hlim
    hnl_int hnl_bd measurable_zero (B := 0) (fun _ ↦ by simp) hU
  have hI2_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, U q.1 q.2.1 - U q.1 q.2.2⟫) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hI2_on
  obtain ⟨_, hI3_on, _⟩ := tendsto_nonlocal_density_norm_sub_sq hT hlam0 hlam1 hγ hE₀ hlim
    measurable_zero (B := 0) (fun _ ↦ by simp) hU
  have hI3_P : Integrable (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν q)
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
        periodicFracKernel lam (q.2.1 - q.2.2)) μ_P := by
    rwa [IntegrableOn, volume_restrict_Ioo_prod_univ] at hI3_on
  let qmp1 : QuasiMeasurePreserving
      (Prod.map id (Prod.fst : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_fst
  let qmp2 : QuasiMeasurePreserving
      (Prod.map id (Prod.snd : PeriodicTorus d × PeriodicTorus d → _)) μ_P μ_Q :=
    (QuasiMeasurePreserving.id _).prodMap Measure.quasiMeasurePreserving_snd
  have hG_ae_eq : (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
          periodicFracKernel lam (q.2.1 - q.2.2)) -
        2 * (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, U q.1 q.2.1 - U q.1 q.2.2⟫) *
          periodicFracKernel lam (q.2.1 - q.2.2)) +
        (youngPairing (binaryTensorYoungMeasure ν q)
          (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) *
          periodicFracKernel lam (q.2.1 - q.2.2))) =ᵐ[μ_P] G_joint := by
    filter_upwards [qmp1.ae hae_EV_Q, qmp2.ae hae_EV_Q] with q ⟨hE1, hV1⟩ ⟨hE2, hV2⟩
    dsimp only [Prod.map, id] at hE1 hV1 hE2 hV2
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.1)
    have := hlim.young_ν.isProbabilityMeasure (q.1, q.2.2)
    obtain ⟨hss_i, hdv_i, _⟩ := integrable_binaryTensor_moments hγ hE1 hE2 hV1 hV2
    rw [binaryTensorYoungMeasure_apply]
    have h3_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2)
        ((ν (q.1, q.2.1)).prod (ν (q.1, q.2.2))) := hss_i.mul_const _
    have h2_i : Integrable (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 *
          ⟪stateVel w.1 - stateVel w.2, U q.1 q.2.1 - U q.1 q.2.2⟫)
        ((ν (q.1, q.2.1)).prod (ν (q.1, q.2.2))) := by
      refine (int_add_fn hdv_i h3_i).mono'
        ((((continuous_stateDensity d).comp continuous_fst).mul
          ((continuous_stateDensity d).comp continuous_snd)).mul
          (Continuous.inner (𝕜 := ℝ)
            (((continuous_stateVel d).comp continuous_fst).sub
              ((continuous_stateVel d).comp continuous_snd))
            continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hd12 := mul_nonneg (stateDensity_nonneg w.1) (stateDensity_nonneg w.2)
          rw [abs_of_nonneg hd12]
          have hcs := abs_real_inner_le_norm (stateVel w.1 - stateVel w.2)
            (U q.1 q.2.1 - U q.1 q.2.2)
          have ham : ‖stateVel w.1 - stateVel w.2‖ * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ≤
              ‖stateVel w.1 - stateVel w.2‖ ^ 2 + ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2 := by
            nlinarith [sq_nonneg (‖stateVel w.1 - stateVel w.2‖ - ‖U q.1 q.2.1 - U q.1 q.2.2‖),
              norm_nonneg (stateVel w.1 - stateVel w.2),
              norm_nonneg (U q.1 q.2.1 - U q.1 q.2.2)]
          exact (mul_le_mul_of_nonneg_left (hcs.trans ham) hd12).trans_eq (by ring))
    dsimp only [G_joint]
    rw [binaryTensorYoungMeasure_apply, youngPairing_apply, youngPairing_apply, youngPairing_apply,
      youngPairing_apply]
    have hexp : (fun w : StateSpace d × StateSpace d ↦
        stateDensity w.1 * stateDensity w.2 *
          ‖(stateVel w.1 - stateVel w.2) - (U q.1 q.2.1 - U q.1 q.2.2)‖ ^ 2) =
        fun w ↦ (stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) -
          2 * (stateDensity w.1 * stateDensity w.2 *
            ⟪stateVel w.1 - stateVel w.2, U q.1 q.2.1 - U q.1 q.2.2⟫) +
          (stateDensity w.1 * stateDensity w.2 * ‖U q.1 q.2.1 - U q.1 q.2.2‖ ^ 2) :=
      funext fun w ↦ by rw [norm_sub_sq_real]; ring
    rw [hexp, integral_add_fn' (int_sub_fn hdv_i (h2_i.const_mul 2)) h3_i,
      integral_sub_fn' hdv_i (h2_i.const_mul 2), integral_const_mul]
    ring
  have hG_P : Integrable G_joint μ_P :=
    (int_add_fn (int_sub_fn hI1_P (hI2_P.const_mul 2)) hI3_P).congr hG_ae_eq
  have hG_slice_ae : ∀ᵐ t ∂μ_T, Integrable (fun p ↦ G_joint (t, p)) volume :=
    (integrable_prod_iff hG_P.aestronglyMeasurable).mp hG_P |>.1
  let g_rhs : ℝ → ℝ := fun t ↦ ∫ p : PeriodicTorus d × PeriodicTorus d, G_joint (t, p)
  have hg_rhs_int : IntegrableOn g_rhs (Ioo 0 T) volume := hG_P.integral_prod_left
  -- 3. Slicewise bound and `L¹(μ_T)` integrability of `F_lhs`
  let F_lhs : ℝ → ℝ := fun t ↦ ∫ x : PeriodicTorus d,
    youngPairing (ν (t, x)) (fun z ↦
      ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
        (U t x - torusMean (U t))‖ ^ 2)
  have hslice_all : ∀ᵐ t ∂μ_T,
      F_lhs t ≤ C_lam * g_rhs t ∧
      F_lhs t = (∫ x : PeriodicTorus d,
        (youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) -
          2 * ⟪youngMeanVel (ν (t, x)), U t x⟫ + ‖U t x‖ ^ 2)) -
        (2 * Real.pi) ^ d *
          ‖torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hbdd_E, hsupp, hG_slice_ae]
      with t ht ⟨htE_z, htE_x, _⟩ ht_supp ht_G
    have hν_t : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
      hlim.young_ν.comp_measurable (measurable_const.prodMk measurable_id)
    have hU_t : IsC1Torus (U t) := hU.isC1Torus (Ioo_subset_Icc_self ht)
    have htV2_z : ∀ᵐ x ∂volume,
        Integrable (fun z : StateSpace d ↦ ‖stateVel z‖ ^ 2) (ν (t, x)) := by
      filter_upwards [htE_z, ht_supp] with x hxE hx_supp
      have := hlim.young_ν.isProbabilityMeasure (t, x)
      have hae_s : ∀ᵐ z ∂ν (t, x), c_ρ ≤ stateDensity z := by
        rw [ae_iff]
        exact measure_mono_null (Set.compl_subset_compl.mpr hx_supp) Measure.measure_compl_support
      refine (hxE.const_mul c_ρ⁻¹).mono' ((continuous_stateVel d).norm.pow 2).aestronglyMeasurable
        (hae_s.mono fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ))
      calc ‖stateVel z‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖stateVel z‖ ^ 2) := by field_simp [hc.ne']
        _ ≤ c_ρ⁻¹ * (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    have htV2_x : Integrable (fun x : PeriodicTorus d ↦
        youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2)) volume := by
      refine (htE_x.const_mul c_ρ⁻¹).mono'
        (hν_t.stronglyMeasurable_youngPairing
          ((continuous_stateVel d).norm.pow 2).stronglyMeasurable).aestronglyMeasurable ?_
      filter_upwards [htE_z, ht_supp, htV2_z] with x hxE hx_supp hxV
      have := hlim.young_ν.isProbabilityMeasure (t, x)
      have hae_s : ∀ᵐ z ∂ν (t, x), c_ρ ≤ stateDensity z := by
        rw [ae_iff]
        exact measure_mono_null (Set.compl_subset_compl.mpr hx_supp) Measure.measure_compl_support
      have hnn_v : 0 ≤ youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) := by
        rw [youngPairing_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg hnn_v, ← youngPairing_const_mul]
      refine youngPairing_mono_ae hxV (hxE.const_mul c_ρ⁻¹) (hae_s.mono fun z hz ↦ ?_)
      have h1 : c_ρ * ‖stateVel z‖ ^ 2 ≤ stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ))
      calc ‖stateVel z‖ ^ 2 = c_ρ⁻¹ * (c_ρ * ‖stateVel z‖ ^ 2) := by field_simp [hc.ne']
        _ ≤ c_ρ⁻¹ * (stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    have hbt : ∀ p : PeriodicTorus d × PeriodicTorus d,
        binaryTensorYoungMeasure ν (t, p) = (ν (t, p.1)).prod (ν (t, p.2)) :=
      fun ⟨x, y⟩ ↦ binaryTensorYoungMeasure_apply ν t x y
    have ht_G' : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing ((ν (t, p.1)).prod (ν (t, p.2))) (fun w ↦
          stateDensity w.1 * stateDensity w.2 *
            ‖(stateVel w.1 - stateVel w.2) - (U t p.1 - U t p.2)‖ ^ 2) *
          periodicFracKernel lam (p.1 - p.2)) volume := by
      simpa only [G_joint, hbt] using ht_G
    have hcomp_t :=
      compatibility_slice_bound hlam0 hγ hc hν_t hU_t ht_supp htE_z htV2_z htV2_x ht_G'
    have hbd_t : F_lhs t ≤ C_lam * g_rhs t := by
      simpa only [F_lhs, C_lam, g_rhs, G_joint, hbt] using hcomp_t
    -- Identity for `F_lhs t`
    have hvm_int := integrable_youngMeanVel_of_vel_sq hν_t htV2_z htV2_x
    have hU_int : Integrable (U t) volume :=
      hU_t.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let M_t := torusMean (fun y ↦ youngMeanVel (ν (t, y))) - torusMean (U t)
    have hint_diff : ∫ x : PeriodicTorus d, (youngMeanVel (ν (t, x)) - U t x) =
        ((2 * Real.pi) ^ d : ℝ) • M_t := by
      have hsub := torusMean_sub hvm_int hU_int
      dsimp only [M_t]; rw [← hsub, torusMean_def, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul]
    have hae_fx : (fun x : PeriodicTorus d ↦
        youngPairing (ν (t, x)) (fun z ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t))‖ ^ 2)) =ᵐ[volume]
        fun x ↦ (youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) -
            2 * ⟪youngMeanVel (ν (t, x)), U t x⟫ + ‖U t x‖ ^ 2) -
          2 * ⟪youngMeanVel (ν (t, x)) - U t x, M_t⟫ + ‖M_t‖ ^ 2 := by
      filter_upwards [htV2_z] with x hxV
      have := hlim.young_ν.isProbabilityMeasure (t, x)
      obtain ⟨hv_i, _⟩ := integrable_stateVel_of_sq hxV
      have hin1 : Integrable (fun z ↦ ⟪stateVel z, U t x⟫) (ν (t, x)) :=
        ((innerSL ℝ (U t x)).integrable_comp hv_i).congr
          (Eventually.of_forall fun z ↦ real_inner_comm (stateVel z) (U t x))
      have hin2 : Integrable (fun z ↦ ⟪stateVel z - U t x, M_t⟫) (ν (t, x)) :=
        ((innerSL ℝ M_t).integrable_comp (hv_i.sub (integrable_const (U t x)))).congr
          (Eventually.of_forall fun z ↦ real_inner_comm (stateVel z - U t x) M_t)
      have hexp : (fun z : StateSpace d ↦
          ‖(stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t))‖ ^ 2) =
          fun z ↦ ((‖stateVel z‖ ^ 2 - 2 * ⟪stateVel z, U t x⟫ + ‖U t x‖ ^ 2) -
            2 * ⟪stateVel z - U t x, M_t⟫) + ‖M_t‖ ^ 2 := funext fun z ↦ by
        have hv : (stateVel z - torusMean (fun y ↦ youngMeanVel (ν (t, y)))) -
            (U t x - torusMean (U t)) = (stateVel z - U t x) - M_t := by dsimp only [M_t]; abel
        rw [hv, norm_sub_sq_real, norm_sub_sq_real]
      have hloc_i :=
        int_add_fn (int_sub_fn hxV (hin1.const_mul 2)) (integrable_const (‖U t x‖ ^ 2))
      rw [youngPairing_apply, hexp,
        integral_add_fn' (int_sub_fn hloc_i (hin2.const_mul 2)) (integrable_const _),
        integral_sub_fn' hloc_i (hin2.const_mul 2),
        integral_add_fn' (int_sub_fn hxV (hin1.const_mul 2)) (integrable_const _),
        integral_sub_fn' hxV (hin1.const_mul 2), integral_const_mul, integral_const_mul,
        integral_const, integral_const, probReal_univ, one_smul, one_smul,
        ← youngPairing_apply, ← youngPairing_apply, ← inner_youngVecPairing hv_i (U t x),
        ← youngMeanVel_def, ← youngPairing_apply,
        ← inner_youngVecPairing (f := fun z ↦ stateVel z - U t x)
          (hv_i.sub (integrable_const (U t x))) M_t,
        youngVecPairing_def, integral_sub hv_i (integrable_const (U t x)), integral_const,
        probReal_univ, one_smul, ← youngVecPairing_def, ← youngMeanVel_def]
    obtain ⟨BU, hBU⟩ := (isCompact_univ.image hU_t.continuous.norm).bddAbove
    have hin_Ux : Integrable (fun x ↦ ⟪youngMeanVel (ν (t, x)), U t x⟫) volume :=
      (hvm_int.norm.const_mul (max BU 0)).mono'
        (Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd |>.comp_aestronglyMeasurable
          (hvm_int.aestronglyMeasurable.prodMk hU_t.continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact ((abs_real_inner_le_norm (youngMeanVel (ν (t, x))) (U t x)).trans
            (mul_le_mul_of_nonneg_left ((hBU ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _))
              (norm_nonneg _))).trans_eq (mul_comm _ _))
    have hUsq_x : Integrable (fun x ↦ ‖U t x‖ ^ 2) volume :=
      (hU_t.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpart1_i := int_add_fn (int_sub_fn htV2_x (hin_Ux.const_mul 2)) hUsq_x
    have hin_Mx : Integrable (fun x ↦ ⟪youngMeanVel (ν (t, x)) - U t x, M_t⟫) volume :=
      ((innerSL ℝ M_t).integrable_comp (hvm_int.sub hU_int)).congr
        (Eventually.of_forall fun x ↦ real_inner_comm (youngMeanVel (ν (t, x)) - U t x) M_t)
    have hint_Mx : ∫ x : PeriodicTorus d, ⟪youngMeanVel (ν (t, x)) - U t x, M_t⟫ =
        (2 * Real.pi) ^ d * ‖M_t‖ ^ 2 := by
      have hcomm : (fun x ↦ ⟪youngMeanVel (ν (t, x)) - U t x, M_t⟫) =
          fun x ↦ (innerSL ℝ M_t) (youngMeanVel (ν (t, x)) - U t x) :=
        funext fun x ↦ real_inner_comm M_t (youngMeanVel (ν (t, x)) - U t x)
      rw [integral_congr_ae (Eventually.of_forall (congrFun hcomm)),
        ContinuousLinearMap.integral_comp_comm (innerSL ℝ M_t)
          (φ := fun a ↦ youngMeanVel (ν (t, a)) - U t a) (hvm_int.sub hU_int),
        hint_diff, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hF_eq : F_lhs t = (∫ x : PeriodicTorus d,
        (youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) -
          2 * ⟪youngMeanVel (ν (t, x)), U t x⟫ + ‖U t x‖ ^ 2)) -
        (2 * Real.pi) ^ d * ‖M_t‖ ^ 2 := by
      dsimp only [F_lhs]
      rw [integral_congr_ae hae_fx,
        integral_add_fn' (int_sub_fn hpart1_i (hin_Mx.const_mul 2)) (integrable_const _),
        integral_sub_fn' hpart1_i (hin_Mx.const_mul 2), integral_const_mul, hint_Mx,
        integral_const, Measure.real, volume_periodicTorus_univ,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    exact ⟨hbd_t, hF_eq⟩
  have hFlhs_meas : AEStronglyMeasurable F_lhs μ_T := by
    have hvm_Q : AEStronglyMeasurable (fun r : ℝ × PeriodicTorus d ↦ youngMeanVel (ν r)) μ_Q := by
      have hsm : StronglyMeasurable fun r : ℝ × PeriodicTorus d ↦
          ∑ i : Fin d, youngPairing (ν r)
            (fun z ↦ ⟪stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) •
            EuclideanSpace.single i (1 : ℝ) :=
        Finset.induction_on (Finset.univ : Finset (Fin d))
          (by simp [stronglyMeasurable_const]) fun i s hi ih ↦ by
            simp_rw [Finset.sum_insert hi]
            exact ((hlim.young_ν.stronglyMeasurable_youngPairing
              (Continuous.inner (𝕜 := ℝ) (continuous_stateVel d)
                (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
                ).stronglyMeasurable).smul_const (EuclideanSpace.single i (1 : ℝ))).add ih
      refine hsm.aestronglyMeasurable.congr (hae_EV_Q.mono fun r ⟨_, hrV⟩ ↦ ?_)
      have := hlim.young_ν.isProbabilityMeasure r
      obtain ⟨hvel, _⟩ := integrable_stateVel_of_sq hrV
      have hc_i : ∀ i : Fin d, youngPairing (ν r)
          (fun z ↦ ⟪stateVel z, EuclideanSpace.single i (1 : ℝ)⟫) = youngMeanVel (ν r) i :=
        fun i ↦ by
          have hin := inner_youngVecPairing hvel (EuclideanSpace.single i (1 : ℝ))
          rw [youngMeanVel_def] at *; simpa [EuclideanSpace.inner_single_right] using hin.symm
      simp_rw [hc_i]; ext j; simp [Pi.single_apply]
    have hU_Q : AEStronglyMeasurable (uncurry U) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]
      exact (hU.continuousOn.aestronglyMeasurable
        (measurableSet_Icc.prod MeasurableSet.univ)).mono_set
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have h1_Q : AEStronglyMeasurable (uncurry fun t (x : PeriodicTorus d) ↦
        youngPairing (ν (t, x)) (fun z ↦ ‖stateVel z‖ ^ 2) -
          2 * ⟪youngMeanVel (ν (t, x)), U t x⟫ + ‖U t x‖ ^ 2) μ_Q :=
      ((hlim.young_ν.stronglyMeasurable_youngPairing
        ((continuous_stateVel d).norm.pow 2).stronglyMeasurable).aestronglyMeasurable.sub
        ((Continuous.inner (𝕜 := ℝ) continuous_fst continuous_snd
          |>.comp_aestronglyMeasurable (hvm_Q.prodMk hU_Q)).const_mul 2)).add (hU_Q.norm.pow 2)
    have hvm_bar : AEStronglyMeasurable
        (fun t : ℝ ↦ torusMean (fun y ↦ youngMeanVel (ν (t, y)))) μ_T :=
      (hvm_Q.integral_prod_right'.const_smul ((2 * Real.pi) ^ d)⁻¹).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.smul_apply]; rw [torusMean_def])
    have hU_bar : AEStronglyMeasurable (fun t : ℝ ↦ torusMean (U t)) μ_T :=
      (hU_Q.integral_prod_right'.const_smul ((2 * Real.pi) ^ d)⁻¹).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.smul_apply, uncurry]; rw [torusMean_def])
    exact (h1_Q.integral_prod_right'.sub
      (((hvm_bar.sub hU_bar).norm.pow 2).const_mul ((2 * Real.pi) ^ d))).congr
      (hslice_all.mono fun _ ht ↦ ht.2.symm)
  have hFlhs_int : IntegrableOn F_lhs (Ioo 0 T) volume :=
    (hg_rhs_int.const_mul C_lam).mono' hFlhs_meas
      (hslice_all.mono fun t ht ↦ by
        have hnn : 0 ≤ F_lhs t := integral_nonneg fun x ↦ by
          rw [youngPairing_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg hnn]; exact ht.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hweak.D_nonneg] with τ hτ hDτ
  have hsub_τ : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ.2.le
  have hle_τ : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), F_lhs t ≤ C_lam * g_rhs t :=
    ae_restrict_of_ae_restrict_of_subset hsub_τ (hslice_all.mono fun _ ht ↦ ht.1)
  have hint_le_τ : ∫ t in Ioo 0 τ, F_lhs t ≤ C_lam * ∫ t in Ioo 0 τ, g_rhs t := by
    calc ∫ t in Ioo 0 τ, F_lhs t
        ≤ ∫ t in Ioo 0 τ, C_lam * g_rhs t :=
          setIntegral_mono_ae_restrict (hFlhs_int.mono_set hsub_τ)
            (IntegrableOn.mono_set (hg_rhs_int.const_mul C_lam) hsub_τ) hle_τ
      _ = C_lam * ∫ t in Ioo 0 τ, g_rhs t := integral_const_mul _ _
  have hD_term : 0 ≤ C_lam * D τ := mul_nonneg hC_pos.le hDτ
  dsimp only [F_lhs, g_rhs, G_joint] at hint_le_τ
  linarith

/-! ### 2. Theorem 2.1 (`\label{first result}`) and non-vacuity witness -/

/-- **Theorem 2.1 (General initial data form, Section 3)**: From a sequence of viscous dissipative
weak solutions with $\varepsilon_k > 0$, $\varepsilon_k \to 0$, uniform positive lower density bound
$0 < c_\varrho \le \varrho_k$, and initial data converging weakly to $\nu_0$ with initial energy
bounded by $\int_{\mathbb{T}^d} \langle (\nu_0)_x; e_\gamma \rangle\,dx$, there exists a strictly
increasing subsequence generating a dissipative measure-valued solution
`IsDissipativeMeasureValuedSol T lam γ ν₀ ν D`. -/
theorem exists_dissipativeMeasureValuedSol_of_lower_density {d : ℕ} [NeZero d]
    {T lam γ c_ρ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ε : ℕ → PeriodicTorus d → ℝ}
    {u₀ε : ℕ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ν₀ : PeriodicTorus d → Measure (StateSpace d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hc_ρ : 0 < c_ρ)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hν₀ : IsYoungMeasure ν₀)
    (hν₀_energy : (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν₀ x)) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) volume)
    (hinit_le : ∀ k, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ε k x * ‖u₀ε k x‖ ^ 2 + pressurePotential γ (ρ₀ε k x)) ≤
        ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ))
    (hinit_ρ : ∀ ψ : C(PeriodicTorus d, ℝ),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ψ x) atTop (𝓝 (∫ x, youngDensity (ν₀ x) * ψ x)))
    (hinit_m : ∀ φ : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun k ↦ ∫ x, ρ₀ε k x * ⟪u₀ε k x, φ x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ x⟫)))
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m (ρ₀ε k) (u₀ε k) (ρ k) (u k))
    (hlower : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, c_ρ ≤ ρ k t x) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Set ℝ)
      (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ),
      StrictMono φ ∧
      ViscousYoungCWeakLimit T γ
        (∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ))
        (fun k ↦ ρ (φ k)) (fun k ↦ u (φ k)) G ν ∧
      IsDissipativeMeasureValuedSol T lam γ ν₀ ν D := by
  let E₀ : ℝ := ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ)
  have hE₀ : 0 ≤ E₀ := integral_nonneg fun x ↦ by
    rw [youngPairing_apply]; exact integral_nonneg (energyIntegrand_nonneg (by linarith))
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have henergy_Q : ∀ k,
      IntegrableOn (fun p : ℝ × PeriodicTorus d ↦
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) (Ioo 0 T ×ˢ univ) volume ∧
      ∫ p in Ioo 0 T ×ˢ univ,
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) ≤ T * E₀ := fun k ↦ by
    obtain ⟨Gk, _, _, hGk_null, hGk_sl, _, _, _, _⟩ :=
      viscous_apriori_bounds hT hγ (hε_pos k) hE₀ (hinit_le k) (hsol k)
    have hρ_m : AEStronglyMeasurable (uncurry (ρ k)) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]; exact (hsol k).ρ_meas
    have hu_m : AEStronglyMeasurable (uncurry (u k)) μ_Q := by
      dsimp only [μ_Q, μ_T]; rw [← volume_restrict_Ioo_prod_univ]; exact (hsol k).u_meas
    have hm_mk : AEStronglyMeasurable (fun p : ℝ × PeriodicTorus d ↦
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) μ_Q :=
      ((continuous_energyIntegrand (by linarith : 0 ≤ γ)).comp
        (continuous_mkState d)).comp_aestronglyMeasurable (hρ_m.prodMk hu_m)
    have hGk_ae : ∀ᵐ t ∂μ_T, t ∈ Gk := ae_mem_of_diff_null hGk_null
    have hlint : ∫⁻ p, ‖energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))‖ₑ ∂μ_Q ≤
        ENNReal.ofReal (T * E₀) := by
      rw [lintegral_prod _ hm_mk.eNorm]
      calc ∫⁻ t, (∫⁻ x, ‖energyIntegrand γ (mkState (ρ k t x) (u k t x))‖ₑ) ∂μ_T
          ≤ ∫⁻ _t, ENNReal.ofReal E₀ ∂μ_T :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo |>.and hGk_ae).mono
              fun t ⟨ht, htG⟩ ↦ by
                have ht_cc := Ioo_subset_Icc_self ht
                have hfn : ∀ x : PeriodicTorus d,
                    energyIntegrand γ (mkState (ρ k t x) (u k t x)) =
                    (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                      pressurePotential γ (ρ k t x) := fun x ↦ by
                  rw [energyIntegrand_def,
                    stateDensity_mkState_of_nonneg ((hsol k).ρ_nonneg t ht_cc x),
                    stateVel_mkState]
                have h1 : ∫⁻ x, ‖energyIntegrand γ (mkState (ρ k t x) (u k t x))‖ₑ =
                    ENNReal.ofReal (∫ x, ((1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                      pressurePotential γ (ρ k t x))) := by
                  simp_rw [hfn]
                  exact (lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (add_nonneg
                    (mul_nonneg (mul_nonneg (by positivity) ((hsol k).ρ_nonneg t ht_cc x))
                      (sq_nonneg _)) (pressurePotential_nonneg (by linarith) _))).trans
                    (ofReal_integral_eq_lintegral_ofReal (hGk_sl t htG).2.2.1
                      (Eventually.of_forall fun x ↦ add_nonneg (mul_nonneg (mul_nonneg
                        (by positivity) ((hsol k).ρ_nonneg t ht_cc x)) (sq_nonneg _))
                        (pressurePotential_nonneg (by linarith) _))).symm
                rw [h1]; exact ENNReal.ofReal_le_ofReal (hGk_sl t htG).2.2.2.1)
        _ = ENNReal.ofReal (T * E₀) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
              ← ENNReal.ofReal_mul hE₀, mul_comm]
    have hi_Q : Integrable (fun p : ℝ × PeriodicTorus d ↦
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) μ_Q :=
      ⟨hm_mk, hlint.trans_lt ENNReal.ofReal_lt_top⟩
    have hi_on : IntegrableOn (fun p : ℝ × PeriodicTorus d ↦
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2))) (Ioo 0 T ×ˢ univ) volume := by
      rw [IntegrableOn, volume_restrict_Ioo_prod_univ]; exact hi_Q
    have hle_Q : ∫ p in Ioo 0 T ×ˢ univ,
        energyIntegrand γ (mkState (ρ k p.1 p.2) (u k p.1 p.2)) ≤ T * E₀ := by
      rw [volume_restrict_Ioo_prod_univ, integral_prod _ hi_Q]
      calc ∫ t in Ioo 0 T, ∫ x, energyIntegrand γ (mkState (ρ k t x) (u k t x))
          ≤ ∫ _t in Ioo 0 T, E₀ :=
            setIntegral_mono_ae_restrict hi_Q.integral_prod_left
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              ((ae_restrict_mem measurableSet_Ioo |>.and hGk_ae).mono fun t ⟨ht, htG⟩ ↦ by
                have ht_cc := Ioo_subset_Icc_self ht
                have hfn : (fun x : PeriodicTorus d ↦
                    energyIntegrand γ (mkState (ρ k t x) (u k t x))) =
                    fun x ↦ (1 / 2 : ℝ) * ρ k t x * ‖u k t x‖ ^ 2 +
                      pressurePotential γ (ρ k t x) := funext fun x ↦ by
                  rw [energyIntegrand_def,
                    stateDensity_mkState_of_nonneg ((hsol k).ρ_nonneg t ht_cc x),
                    stateVel_mkState]
                dsimp only
                rw [hfn]; exact (hGk_sl t htG).2.2.2.1)
        _ = T * E₀ := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
    exact ⟨hi_on, hle_Q⟩
  have htight := isTightMapSeq_mkState_of_lower_density hγ hc_ρ hlower
    (fun k ↦ (henergy_Q k).1) (fun k ↦ (henergy_Q k).2)
  obtain ⟨φ, G, ν, D, hφ, hlim, hweak⟩ := exists_weakDissipativeMeasureValuedSol_of_tight
    hT hlam0 hlam1 hγ hε_pos hε_zero hν₀ hν₀_energy hinit_le hinit_ρ hinit_m hsol htight
  have hsupp := support_lower_of_viscous_lower hT hc_ρ (fun k ↦ hlower (φ k)) hlim
  have hnl_int_φ : ∀ k, IntegrableOn (fun q : ℝ × PeriodicTorus d × PeriodicTorus d ↦
      ρ (φ k) q.1 q.2.1 * ρ (φ k) q.1 q.2.2 *
        ‖u (φ k) q.1 q.2.1 - u (φ k) q.1 q.2.2‖ ^ 2 *
        periodicFracKernel lam (q.2.1 - q.2.2)) (Ioo 0 T ×ˢ univ) volume :=
    fun k ↦ (hsol (φ k)).nonlocal_diss_integrable
  have hnl_bd_φ : ∀ k, (1 / 2 : ℝ) *
      ∫ q : ℝ × PeriodicTorus d × PeriodicTorus d in Ioo 0 T ×ˢ univ,
        ρ (φ k) q.1 q.2.1 * ρ (φ k) q.1 q.2.2 *
          ‖u (φ k) q.1 q.2.1 - u (φ k) q.1 q.2.2‖ ^ 2 *
          periodicFracKernel lam (q.2.1 - q.2.2) ≤ E₀ := fun k ↦ by
    obtain ⟨_, _, _, _, _, _, hbd, _, _⟩ := viscous_apriori_bounds hT hγ (hε_pos (φ k)) hE₀
      (hinit_le (φ k)) (hsol (φ k))
    exact hbd
  have hcomp := compatibility_of_viscous_lower hT hlam0 hlam1 hγ hE₀ hc_ρ hlim
    hnl_int_φ hnl_bd_φ hweak hsupp
  exact ⟨φ, G, ν, D, hφ, hlim,
    { toIsWeakDissipativeMeasureValuedSol := hweak
      compatibility := hcomp
      support_lower := ⟨c_ρ, hc_ρ, hsupp⟩ }⟩

/-- **Theorem 2.1** (`\label{first result}`, *Convergence to a dissipative measure-valued
solution*): Let $(\varrho_0, \mathbf{u}_0)$ be measurable nonnegative initial data on $\mathbb{T}^d$
with $\int_{\mathbb{T}^d} (\frac{1}{2}\varrho_0 |\mathbf{u}_0|^2 + P(\varrho_0))\,dx < \infty$, and
let $\{(\varrho_{\varepsilon_k}, \mathbf{u}_{\varepsilon_k})\}$ ($\varepsilon_k > 0$,
$\varepsilon_k \to 0$) be a family of viscous dissipative weak solutions (`Definition 2.1`) such
that $0 < c_\varrho \le \varrho_{\varepsilon_k}$ uniformly on $[0, T] \times \mathbb{T}^d$. Then a
subsequence generates a dissipative measure-valued solution $[\nu, \mathcal{D}]$ (`Definition 2.3`)
with atomic initial data $(\nu_0)_x = \delta_{(\varrho_0(x), \mathbf{u}_0(x))}$. -/
theorem exists_dissipativeMeasureValuedSol {d : ℕ} [NeZero d] {T lam γ c_ρ : ℝ} {m : ℕ}
    {ε : ℕ → ℝ} {ρ₀ : PeriodicTorus d → ℝ} {u₀ : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    {ρ : ℕ → ℝ → PeriodicTorus d → ℝ}
    {u : ℕ → ℝ → PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ) (hc_ρ : 0 < c_ρ)
    (hε_pos : ∀ k, 0 < ε k) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀) (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x)
    (hinit_int : Integrable (fun x : PeriodicTorus d ↦
      (1 / 2 : ℝ) * ρ₀ x * ‖u₀ x‖ ^ 2 + pressurePotential γ (ρ₀ x)) volume)
    (hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m ρ₀ u₀ (ρ k) (u k))
    (hlower : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, c_ρ ≤ ρ k t x) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → Set ℝ)
      (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ),
      StrictMono φ ∧
      ViscousYoungCWeakLimit T γ
        (∫ x : PeriodicTorus d,
          ((1 / 2 : ℝ) * ρ₀ x * ‖u₀ x‖ ^ 2 + pressurePotential γ (ρ₀ x)))
        (fun k ↦ ρ (φ k)) (fun k ↦ u (φ k)) G ν ∧
      IsDissipativeMeasureValuedSol T lam γ
        (fun x ↦ Measure.dirac (mkState (ρ₀ x) (u₀ x))) ν D := by
  let ν₀ : PeriodicTorus d → Measure (StateSpace d) :=
    fun x ↦ Measure.dirac (mkState (ρ₀ x) (u₀ x))
  have hν₀ : IsYoungMeasure ν₀ := isYoungMeasure_dirac <|
    (continuous_mkState d).measurable.comp (hρ₀_meas.prodMk hu₀_meas)
  have hE_eq : (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) =
      fun x ↦ (1 / 2 : ℝ) * ρ₀ x * ‖u₀ x‖ ^ 2 + pressurePotential γ (ρ₀ x) :=
    funext fun x ↦ by
      dsimp only [ν₀]
      rw [youngPairing_dirac, energyIntegrand_def, stateDensity_mkState_of_nonneg (hρ₀_nn x),
        stateVel_mkState]
  have hν₀_energy : (∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν₀ x)) ∧
      Integrable (fun x : PeriodicTorus d ↦ youngPairing (ν₀ x) (energyIntegrand γ)) volume :=
    ⟨Eventually.of_forall fun _ ↦ integrable_dirac (by simp), hE_eq ▸ hinit_int⟩
  have hinit_le : ∀ _k : ℕ, ∫ x : PeriodicTorus d,
      ((1 / 2 : ℝ) * ρ₀ x * ‖u₀ x‖ ^ 2 + pressurePotential γ (ρ₀ x)) ≤
        ∫ x : PeriodicTorus d, youngPairing (ν₀ x) (energyIntegrand γ) :=
    fun _ ↦ by rw [hE_eq]
  have hinit_ρ : ∀ ψ : C(PeriodicTorus d, ℝ),
      Tendsto (fun _k : ℕ ↦ ∫ x, ρ₀ x * ψ x) atTop (𝓝 (∫ x, youngDensity (ν₀ x) * ψ x)) :=
    fun ψ ↦ by
      have h1 : (fun x : PeriodicTorus d ↦ youngDensity (ν₀ x) * ψ x) = fun x ↦ ρ₀ x * ψ x :=
        funext fun x ↦ by
          dsimp only [ν₀]; rw [youngDensity_def, youngPairing_dirac,
            stateDensity_mkState_of_nonneg (hρ₀_nn x)]
      rw [h1]; exact tendsto_const_nhds
  have hinit_m : ∀ φ_c : C(PeriodicTorus d, EuclideanSpace ℝ (Fin d)),
      Tendsto (fun _k : ℕ ↦ ∫ x, ρ₀ x * ⟪u₀ x, φ_c x⟫) atTop
        (𝓝 (∫ x, ⟪youngMomentum (ν₀ x), φ_c x⟫)) := fun φ_c ↦ by
    have h1 : (fun x : PeriodicTorus d ↦ ⟪youngMomentum (ν₀ x), φ_c x⟫) =
        fun x ↦ ρ₀ x * ⟪u₀ x, φ_c x⟫ := funext fun x ↦ by
      dsimp only [ν₀]; rw [youngMomentum_def, youngVecPairing_def, integral_dirac,
        stateDensity_mkState_of_nonneg (hρ₀_nn x), stateVel_mkState, real_inner_smul_left]
    rw [h1]; exact tendsto_const_nhds
  obtain ⟨φ, G, ν, D, hφ, hlim, hdmv⟩ := exists_dissipativeMeasureValuedSol_of_lower_density
    hT hlam0 hlam1 hγ hc_ρ hε_pos hε_zero hν₀ hν₀_energy hinit_le hinit_ρ hinit_m
    (fun k ↦ hsol k) hlower
  rw [hE_eq] at hlim
  exact ⟨φ, G, ν, D, hφ, hlim, hdmv⟩

/-- **Joint non-vacuity witness for Theorem 2.1**: For $d \ge 2$, $T > 0$, $\lambda \in (0, 1)$,
$\gamma \ge 2$, $r_0 > 0$, and $m \in \mathbb{N}$, the non-stationary sinusoidal shear-eigenmode
viscous family $(\varrho_k, \mathbf{u}_k) = (r_0, \mathbf{u}^{\mathrm{shear}}_{1/(k+1)})$ jointly
satisfies every hypothesis of `exists_dissipativeMeasureValuedSol` with strictly positive nonlocal
alignment dissipation (`shear_nonlocal_diss_pos`) and generates a dissipative measure-valued
solution. -/
theorem shear_viscous_family_hypotheses_nonvacuous {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {T lam γ r₀ : ℝ} (hT : 0 < T) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hγ : 2 ≤ γ)
    (hr₀ : 0 < r₀) (m : ℕ) :
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ρ₀ : PeriodicTorus d → ℝ := shearDensity r₀ 0
    let u₀ : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := shearVel d lam r₀ 0 0
    (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m ρ₀ u₀
      (shearDensity r₀) (shearVel d lam r₀ (ε k))) ∧
    (∀ k, 0 < (1 / 2 : ℝ) * ∫ t in Ioo 0 T, ∫ p : PeriodicTorus d × PeriodicTorus d,
      shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
        ‖shearVel d lam r₀ (ε k) t p.1 - shearVel d lam r₀ (ε k) t p.2‖ ^ 2 *
        periodicFracKernel lam (p.1 - p.2)) ∧
    ∃ (φ : ℕ → ℕ) (ν : ℝ × PeriodicTorus d → Measure (StateSpace d)) (D : ℝ → ℝ),
      StrictMono φ ∧
      IsDissipativeMeasureValuedSol T lam γ
        (fun x ↦ Measure.dirac (mkState (ρ₀ x) (u₀ x))) ν D := by
  intro ε ρ₀ u₀
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu₀_eq : ∀ k, shearVel d lam r₀ (ε k) 0 = u₀ := fun k ↦ by
    ext x i; simp [u₀, shearVel_def]
  have hsol : ∀ k, IsViscousDissipativeWeakSol T lam γ (ε k) m ρ₀ u₀
      (shearDensity r₀) (shearVel d lam r₀ (ε k)) := fun k ↦ by
    rw [← hu₀_eq k]
    exact shear_isViscousDissipativeWeakSol hd hT hlam0 hlam1 hγ (hε_pos k).le hr₀ m
  have hdiss_pos : ∀ k, 0 < (1 / 2 : ℝ) * ∫ t in Ioo 0 T,
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        shearDensity r₀ t p.1 * shearDensity r₀ t p.2 *
          ‖shearVel d lam r₀ (ε k) t p.1 - shearVel d lam r₀ (ε k) t p.2‖ ^ 2 *
          periodicFracKernel lam (p.1 - p.2) :=
    fun k ↦ shear_nonlocal_diss_pos hlam0 hlam1 hr₀ (hε_pos k).le hT
  have hρ₀_eq : ρ₀ = fun _ ↦ r₀ := funext fun x ↦ shearDensity_def r₀ 0 x
  have hρ₀_m : Measurable ρ₀ := by rw [hρ₀_eq]; exact measurable_const
  have hu₀_m : Measurable u₀ :=
    (isSmoothTorus_shearVel d lam r₀ 0 0).isC2Torus.isC1Torus.continuous.measurable
  have hρ₀_nn : ∀ x, 0 ≤ ρ₀ x := fun x ↦ by dsimp only [ρ₀]; rw [shearDensity_def]; exact hr₀.le
  have hlow : ∀ (_k : ℕ), ∀ t ∈ Icc 0 T, ∀ (x : PeriodicTorus d), r₀ ≤ shearDensity r₀ t x :=
    fun _ t _ x ↦ by rw [shearDensity_def]
  obtain ⟨φ, _, ν, D, hφ, _, hdmv⟩ := exists_dissipativeMeasureValuedSol
    (ρ₀ := ρ₀) (u₀ := u₀) (c_ρ := r₀) hT hlam0 hlam1 hγ hr₀ hε_pos hε_zero hρ₀_m hu₀_m
    hρ₀_nn (hsol 0).init_energy_integrable hsol hlow
  exact ⟨hε_pos, hε_zero, hsol, hdiss_pos, φ, ν, D, hφ, hdmv⟩

end Papers.arxiv_2412_09590
