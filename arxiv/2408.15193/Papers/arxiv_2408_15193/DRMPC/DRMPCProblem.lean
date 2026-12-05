module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Das, Siddhartha Ganguly, Ashwin
   Aravind, Debasish Chatterjee, "Data-driven distributionally robust MPC for systems with
   multiplicative noise: A semi-infinite semi-definite programming approach", arXiv:2408.15193,
   https://arxiv.org/abs/2408.15193. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15193.DRMPC.CovarianceLMI
public import Papers.arxiv_2408_15193.SISDP.Problem
public import Mathlib.Probability.Independence.InfinitePi

/-!
# DRMPC Problem, Decision Variables, and SI-SDP Formulation

Formalizes the data-driven distributionally robust model predictive control (DRMPC) problem
(`\eqref{eq:DRMPC}`) and its semi-infinite semidefinite program (`SI-SDP`) formulation
(`\eqref{eq:SDSIP_DRMPC}`–`\eqref{eq:g_func}`) from Section 3.1–3.2 (`Main_Results.tex`) of Das,
Ganguly, Aravind, and Chatterjee (`arXiv:2408.15193`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Empirical noise covariance and ambiguity-set trajectory space**:
   `empiricalNoiseCov`, `empiricalNoiseDiag`, `posSemidef_empiricalNoiseCov`,
   `empiricalNoiseCov_mem_realizable`, `DRMPCNoiseModel`, `canonicalDRMPCNoiseModel`,
   `closedLoopStateTraj_indep_noise`, `worstCaseExpectedCost`, `IsDRMPCFeasible`, `drmpcOptVal`.
2. **DRMPC SI-SDP decision variables and relaxed program
   (`\eqref{eq:SDSIP_DRMPC}`–`\eqref{eq:g_func}`)**:
   `DRMPCDecision`, `stateMomentBlock`, `actionMomentBlock`, `toBlockMatrix`,
   `DRMPCDecision.toPolicy`, `drmpcSISDPObjective`, `IsDRMPCCovLMIFeasibleAt`,
   `IsDRMPCStructFeasible`, `IsDRMPCSISDPFeasible`, `drmpcSISDPValue`, `drmpcNBar`,
   `IsDRMPCRelaxedFeasible`, `drmpcRelaxedValue`, `drmpcRelaxedValueReal`, and weak duality
   `drmpcRelaxedValue_le_drmpcSISDPValue`.

## Main declarations

- `Papers.«arxiv-2408.15193».empiricalNoiseCov`, `Papers.«arxiv-2408.15193».empiricalNoiseDiag`,
  `Papers.«arxiv-2408.15193».posSemidef_empiricalNoiseCov`,
  `Papers.«arxiv-2408.15193».empiricalNoiseCov_mem_realizable`.
- `Papers.«arxiv-2408.15193».DRMPCNoiseModel`, `Papers.«arxiv-2408.15193».canonicalDRMPCNoiseModel`,
  `Papers.«arxiv-2408.15193».closedLoopStateTraj_indep_noise`,
  `Papers.«arxiv-2408.15193».worstCaseExpectedCost`, `Papers.«arxiv-2408.15193».IsDRMPCFeasible`,
  `Papers.«arxiv-2408.15193».drmpcOptVal`.
- `Papers.«arxiv-2408.15193».DRMPCDecision`, `Papers.«arxiv-2408.15193».IsDRMPCSISDPFeasible`,
  `Papers.«arxiv-2408.15193».drmpcSISDPObjective`, `Papers.«arxiv-2408.15193».drmpcSISDPValue`,
  `Papers.«arxiv-2408.15193».drmpcNBar`, `Papers.«arxiv-2408.15193».IsDRMPCRelaxedFeasible`,
  `Papers.«arxiv-2408.15193».drmpcRelaxedValue`, `Papers.«arxiv-2408.15193».drmpcRelaxedValueReal`,
  `Papers.«arxiv-2408.15193».drmpcRelaxedValue_le_drmpcSISDPValue`.

## Source correspondence

- `Main_Results.tex`, Section 3.1–3.2: empirical variance, `\eqref{eq:ambg_set}`,
  `\eqref{eq:DRMPC}`, `\eqref{eq:st_cov_m1}`–`\eqref{eq:const_3}`, and
  `\eqref{eq:SDSIP_DRMPC}`–`\eqref{eq:g_func}`.

## Formalization notes

- In `\eqref{eq:SDSIP_DRMPC}` and `\eqref{eq:relaxed_DRMPC}`, the terminal constraint writes
  `tr(\mathbb{M}_F P_N)` whereas `P_t` has dimension `(d+m)×(d+m)` for `t < N` and `\mathbb{M}_F`
  has dimension `d × d`; matching `\eqref{eq:const_1}`, the formalization uses `tr(M_F P_N^x)`.
- Equation `\eqref{eq:const_2}` writes `t = 1, ..., N - 1`, omitting `t = 0`, whereas
  `\eqref{eq:chance_constraints}` applies to `t = 0, ..., N - 1`; similarly `\eqref{eq:const_3}`
  writes `t = 1, ..., N` rather than `t = 0, ..., N - 1`. Following `\eqref{eq:chance_constraints}`,
  stage constraints are enforced on `t : Fin N`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15193

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace

/-! ### Empirical Covariance and Distributionally Robust MPC (`\eqref{eq:DRMPC}`) -/

section DRMPCProblem

/-- Empirical second-moment matrix `(1 / M) * ∑ i, ξ_i ξ_iᵀ` from `M` i.i.d. noise samples
(`Main_Results.tex`, line 53). -/
noncomputable def empiricalNoiseCov {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) :
    Matrix (Fin q) (Fin q) ℝ :=
  if M = 0 then 0 else ((M : ℝ)⁻¹) • ∑ i : Fin M, Matrix.vecMulVec (ξ i) (ξ i)

lemma empiricalNoiseCov_def {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) :
    empiricalNoiseCov ξ =
      if M = 0 then 0 else ((M : ℝ)⁻¹) • ∑ i : Fin M, Matrix.vecMulVec (ξ i) (ξ i) :=
  rfl

/-- Diagonal empirical variance vector `j ↦ (1 / M) ∑ i, (ξ_i j)^2`. -/
noncomputable def empiricalNoiseDiag {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) : Fin q → ℝ :=
  fun j ↦ (empiricalNoiseCov ξ) j j

lemma empiricalNoiseDiag_def {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) (j : Fin q) :
    empiricalNoiseDiag ξ j = (empiricalNoiseCov ξ) j j := rfl

lemma isSymm_vecMulVec_self {k : ℕ} (v : Fin k → ℝ) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma posSemidef_vecMulVec_self {k : ℕ} (v : Fin k → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self v)) fun x ↦ ?_
  have hq : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq]
  exact sq_nonneg _

/-- `empiricalNoiseCov ξ` is positive semidefinite for any sample family `ξ`. -/
theorem posSemidef_empiricalNoiseCov {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) :
    (empiricalNoiseCov ξ).PosSemidef := by
  rw [empiricalNoiseCov_def]
  split_ifs with hM
  · exact Matrix.PosSemidef.zero
  · exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_vecMulVec_self (ξ i)).smul (by positivity)

/-- Every empirical variance vector `empiricalNoiseDiag ξ` is nonnegative entrywise. -/
theorem empiricalNoiseDiag_nonneg {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) (j : Fin q) :
    0 ≤ empiricalNoiseDiag ξ j := by
  rw [empiricalNoiseDiag_def]
  exact (posSemidef_empiricalNoiseCov ξ).diag_nonneg

/-- Every empirical variance vector `empiricalNoiseDiag ξ` belongs to
`RealizableEmpiricalCovSet q gamma`. -/
theorem empiricalNoiseCov_mem_realizable {q M : ℕ} (ξ : Fin M → (Fin q → ℝ)) (gamma : ℝ) :
    empiricalNoiseDiag ξ ∈ RealizableEmpiricalCovSet q gamma := by
  rw [realizableEmpiricalCovSet_eq_nonneg]
  exact empiricalNoiseDiag_nonneg ξ

/-- Probability-space bundle witnessing an ambiguity-set noise law
`μ ∈ AmbiguitySet q sigmaHatW gamma` extended to an `N`-step i.i.d. stochastic trajectory
space `(Ω, P)` with noise process `w`. -/
structure DRMPCNoiseModel (q N : ℕ) (sigmaHatW : Fin q → ℝ) (gamma : ℝ) where
  /-- Probability sample space. -/
  Ω : Type
  /-- Measure space instance on `Ω`. -/
  [mΩ : MeasureSpace Ω]
  /-- Ambient probability measure. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  [hP : IsProbabilityMeasure P]
  /-- Noise process `w : ℕ → Ω → (Fin q → ℝ)`. -/
  w : ℕ → Ω → (Fin q → ℝ)
  /-- Measurability of each noise vector `w t`. -/
  hwMeas : ∀ t, Measurable (w t)
  /-- Marginal law of each `w t` lies in `AmbiguitySet q sigmaHatW gamma`. -/
  hwAmbiguity : ∀ t, P.map (w t) ∈ AmbiguitySet q sigmaHatW gamma
  /-- Coordinate processes `(w t)_{t ≥ 0}` are mutually independent. -/
  hwIndep : iIndepFun w P

attribute [local instance] DRMPCNoiseModel.mΩ DRMPCNoiseModel.hP

/-- Canonical product-measure construction of a `DRMPCNoiseModel` for any `μ ∈ AmbiguitySet`,
showing `DRMPCNoiseModel` is always nonempty whenever `AmbiguitySet` is nonempty. -/
noncomputable def canonicalDRMPCNoiseModel {q : ℕ} (N : ℕ) {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    {μ : Measure (Fin q → ℝ)} (hμ : μ ∈ AmbiguitySet q sigmaHatW gamma) :
    DRMPCNoiseModel q N sigmaHatW gamma :=
  let _ : IsProbabilityMeasure μ := ((mem_ambiguitySet_iff q sigmaHatW gamma μ).mp hμ).1
  let Ppi : Measure (ℕ → Fin q → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  { Ω := ℕ → (Fin q → ℝ)
    mΩ := ⟨Ppi⟩
    P := Ppi
    hP := inferInstance
    w := fun t ω ↦ ω t
    hwMeas := fun t ↦ measurable_pi_apply t
    hwAmbiguity := fun t ↦ by
      have hm : Ppi.map (fun ω : ℕ → (Fin q → ℝ) ↦ ω t) = μ :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) t).map_eq
      rwa [hm]
    hwIndep := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop),
        show (fun (ω : ℕ → Fin q → ℝ) (i : ℕ) ↦ ω i) = id from rfl, Measure.map_id]
      refine congrArg Measure.infinitePi (funext fun t ↦ ?_)
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) t).map_eq).symm }

lemma DRMPCNoiseModel.hwZeroMean {q N : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (M : DRMPCNoiseModel q N sigmaHatW gamma) (t : ℕ) (j : Fin q) :
    ∫ ω, M.w t ω j ∂M.P = 0 := by
  have hm := (mem_ambiguitySet_iff q sigmaHatW gamma (M.P.map (M.w t))).mp (M.hwAmbiguity t)
  have h1 : Integrable (fun v : Fin q → ℝ ↦ v j) (M.P.map (M.w t)) :=
    (hm.2.1 j).integrable one_le_two
  have hint : ∫ v : Fin q → ℝ, v j ∂(M.P.map (M.w t)) = ∫ ω, M.w t ω j ∂M.P :=
    integral_map (M.hwMeas t).aemeasurable h1.aestronglyMeasurable
  rw [← hm.2.2.1 j, hint]

lemma DRMPCNoiseModel.hwL2 {q N : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (M : DRMPCNoiseModel q N sigmaHatW gamma) (t : ℕ) (j : Fin q) :
    MemLp (fun ω ↦ M.w t ω j) 2 M.P := by
  have hm := (mem_ambiguitySet_iff q sigmaHatW gamma (M.P.map (M.w t))).mp (M.hwAmbiguity t)
  have hmem := hm.2.1 j
  have hmeas : Measurable (fun ω ↦ M.w t ω j) := (measurable_pi_apply j).comp (M.hwMeas t)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hint : Integrable (fun v : Fin q → ℝ ↦ (v j) ^ 2) (M.P.map (M.w t)) :=
    hmem.integrable_sq
  have hid := integrable_map_measure hint.aestronglyMeasurable (M.hwMeas t).aemeasurable
  exact hid.mp hint

lemma DRMPCNoiseModel.hwUncorr {q N : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (M : DRMPCNoiseModel q N sigmaHatW gamma) (t : ℕ) (j l : Fin q) (hjl : j ≠ l) :
    ∫ ω, M.w t ω j * M.w t ω l ∂M.P = 0 := by
  have hm := (mem_ambiguitySet_iff q sigmaHatW gamma (M.P.map (M.w t))).mp (M.hwAmbiguity t)
  have hprod_meas : Measurable (fun v : Fin q → ℝ ↦ v j * v l) :=
    (measurable_pi_apply j).mul (measurable_pi_apply l)
  have hint : ∫ v : Fin q → ℝ, v j * v l ∂(M.P.map (M.w t)) =
      ∫ ω, M.w t ω j * M.w t ω l ∂M.P :=
    integral_map (M.hwMeas t).aemeasurable hprod_meas.aestronglyMeasurable
  rw [← hm.2.2.2.1 j l hjl, hint]

lemma DRMPCNoiseModel.hwVar_le {q N : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (M : DRMPCNoiseModel q N sigmaHatW gamma) (t : ℕ) (j : Fin q) :
    ∫ ω, (M.w t ω j) ^ 2 ∂M.P ≤ gamma * sigmaHatW j := by
  have hm := (mem_ambiguitySet_iff q sigmaHatW gamma (M.P.map (M.w t))).mp (M.hwAmbiguity t)
  have hsq_meas : Measurable (fun v : Fin q → ℝ ↦ (v j) ^ 2) :=
    (measurable_pi_apply j).pow_const 2
  have hint : ∫ v : Fin q → ℝ, (v j) ^ 2 ∂(M.P.map (M.w t)) =
      ∫ ω, (M.w t ω j) ^ 2 ∂M.P :=
    integral_map (M.hwMeas t).aemeasurable hsq_meas.aestronglyMeasurable
  rw [← hint]
  exact hm.2.2.2.2 j

lemma DRMPCNoiseModel.hwVar_nonneg {q N : ℕ} {sigmaHatW : Fin q → ℝ} {gamma : ℝ}
    (M : DRMPCNoiseModel q N sigmaHatW gamma) (t : ℕ) (j : Fin q) :
    0 ≤ ∫ ω, (M.w t ω j) ^ 2 ∂M.P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Independence between noise vector `w t` and the closed-loop state `x_t` for `t < N`. -/
theorem closedLoopStateTraj_indep_noise {d m q N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (dyn : MultiplicativeNoiseDynamics d m q) (pol : AffineDeviationPolicy d m N)
    (P : Measure Ω) (x₀ : Fin d → ℝ)
    (w : ℕ → Ω → (Fin q → ℝ)) (hwMeas : ∀ t, Measurable (w t))
    (hwIndep : iIndepFun w P) :
    ∀ t, t < N → IndepFun (w t) (closedLoopStateTraj dyn pol P x₀ w t) P := by
  have hprefix : ∀ t : ℕ, t ≤ N → ∃ g : (Fin t → (Fin q → ℝ)) → (Fin d → ℝ),
      Measurable g ∧
      (fun ω ↦ closedLoopStateTraj dyn pol P x₀ w t ω) =
        fun ω ↦ g (fun k : Fin t ↦ w k.1 ω) := by
    intro t htN
    induction t with
    | zero =>
        refine ⟨fun _ ↦ x₀, measurable_const, rfl⟩
    | succ t ih =>
        have ht : t < N := Nat.lt_of_succ_le htN
        obtain ⟨g, hgMeas, hgEq⟩ := ih ht.le
        set μ_t := vecMean P (closedLoopStateTraj dyn pol P x₀ w t)
        set K_t := pol.K ⟨t, ht⟩
        set u_t := pol.uBar ⟨t, ht⟩
        refine ⟨fun hist ↦
            let x := g (fun k : Fin t ↦ hist k.castSucc)
            multiplicativeNoiseStep dyn (closedLoopControl u_t K_t μ_t x)
              (hist (Fin.last t)) x, ?_, ?_⟩
        · refine measurable_pi_iff.mpr fun i ↦ ?_
          have hhist_prev : Measurable (fun hist : Fin (t + 1) → (Fin q → ℝ) ↦
              fun k : Fin t ↦ hist k.castSucc) :=
            measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
          have hx_m : ∀ r : Fin d, Measurable (fun hist : Fin (t + 1) → (Fin q → ℝ) ↦
              g (fun k : Fin t ↦ hist k.castSucc) r) := fun r ↦
            (measurable_pi_apply r).comp (hgMeas.comp hhist_prev)
          have hw_m : ∀ j : Fin q, Measurable (fun hist : Fin (t + 1) → (Fin q → ℝ) ↦
              hist (Fin.last t) j) := fun j ↦
            (measurable_pi_apply j).comp (measurable_pi_apply (Fin.last t))
          have hstep : ∀ hist : Fin (t + 1) → (Fin q → ℝ),
              multiplicativeNoiseStep dyn
                (closedLoopControl u_t K_t μ_t (g (fun k : Fin t ↦ hist k.castSucc)))
                (hist (Fin.last t)) (g (fun k : Fin t ↦ hist k.castSucc)) i =
                (∑ r : Fin d, dyn.A i r * g (fun k : Fin t ↦ hist k.castSucc) r) +
                (∑ s : Fin m, dyn.B i s * (u_t s + ∑ r : Fin d, K_t s r *
                  (g (fun k : Fin t ↦ hist k.castSucc) r - μ_t r))) +
                ∑ j : Fin q, hist (Fin.last t) j *
                  ((∑ r : Fin d, dyn.C j i r * g (fun k : Fin t ↦ hist k.castSucc) r) +
                   (∑ s : Fin m, dyn.D j i s * (u_t s + ∑ r : Fin d, K_t s r *
                     (g (fun k : Fin t ↦ hist k.castSucc) r - μ_t r)))) := by
            intro hist
            rw [multiplicativeNoiseStep_def, closedLoopControl_def]
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.mulVec, dotProduct, Pi.sub_apply]
          have hstep_fun : (fun hist : Fin (t + 1) → (Fin q → ℝ) ↦
              multiplicativeNoiseStep dyn
                (closedLoopControl u_t K_t μ_t (g (fun k : Fin t ↦ hist k.castSucc)))
                (hist (Fin.last t)) (g (fun k : Fin t ↦ hist k.castSucc)) i) =
              fun hist ↦
                (∑ r : Fin d, dyn.A i r * g (fun k : Fin t ↦ hist k.castSucc) r) +
                (∑ s : Fin m, dyn.B i s * (u_t s + ∑ r : Fin d, K_t s r *
                  (g (fun k : Fin t ↦ hist k.castSucc) r - μ_t r))) +
                ∑ j : Fin q, hist (Fin.last t) j *
                  ((∑ r : Fin d, dyn.C j i r * g (fun k : Fin t ↦ hist k.castSucc) r) +
                   (∑ s : Fin m, dyn.D j i s * (u_t s + ∑ r : Fin d, K_t s r *
                     (g (fun k : Fin t ↦ hist k.castSucc) r - μ_t r)))) :=
            funext hstep
          rw [hstep_fun]
          have hu_m : ∀ s : Fin m, Measurable fun hist : Fin (t + 1) → (Fin q → ℝ) ↦
              u_t s + ∑ r : Fin d, K_t s r *
                (g (fun k : Fin t ↦ hist k.castSucc) r - μ_t r) := fun s ↦
            measurable_const.add (Finset.measurable_sum _ fun r _ ↦
              measurable_const.mul ((hx_m r).sub measurable_const))
          exact ((Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hx_m r)).add
            (Finset.measurable_sum _ fun s _ ↦ measurable_const.mul (hu_m s))).add
            (Finset.measurable_sum _ fun j _ ↦ (hw_m j).mul
              ((Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hx_m r)).add
                (Finset.measurable_sum _ fun s _ ↦ measurable_const.mul (hu_m s))))
        · ext ω
          have hxt : closedLoopStateTraj dyn pol P x₀ w t ω = g (fun k : Fin t ↦ w k.1 ω) :=
            congrFun hgEq ω
          rw [closedLoopStateTraj_succ_of_lt dyn pol P x₀ w ht ω]
          have hcast : (fun k : Fin t ↦ w k.castSucc.1 ω) = fun k : Fin t ↦ w k.1 ω := rfl
          dsimp only
          rw [hxt, hcast, Fin.val_last]
  intro t ht
  obtain ⟨g, hgMeas, hgEq⟩ := hprefix t ht.le
  have hdisj : Disjoint ({t} : Finset ℕ) (Finset.range t) := by
    simp [Finset.disjoint_singleton_left]
  have hsub := hwIndep.indepFun_finset {t} (Finset.range t) hdisj hwMeas
  let f₁ : (({t} : Finset ℕ) → (Fin q → ℝ)) → (Fin q → ℝ) :=
    fun fn ↦ fn ⟨t, Finset.mem_singleton_self t⟩
  let f₂ : ((Finset.range t) → (Fin q → ℝ)) → (Fin d → ℝ) :=
    fun fn ↦ g (fun k : Fin t ↦ fn ⟨k.1, Finset.mem_range.mpr k.2⟩)
  have hf₁ : Measurable f₁ :=
    measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))
  have hf₂ : Measurable f₂ :=
    hgMeas.comp (measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (⟨k.1, Finset.mem_range.mpr k.2⟩ : Finset.range t))
  have hcomp := hsub.comp hf₁ hf₂
  have hleft : (f₁ ∘ fun a (i : ({t} : Finset ℕ)) ↦ w i.1 a) = w t := rfl
  have hright : (f₂ ∘ fun a (k : Finset.range t) ↦ w k.1 a) =
      closedLoopStateTraj dyn pol P x₀ w t := by
    change (fun ω ↦ g (fun k : Fin t ↦ w k.1 ω)) = closedLoopStateTraj dyn pol P x₀ w t
    exact hgEq.symm
  rwa [hleft, hright] at hcomp

/-- Policy feasibility for the DRMPC problem (`\eqref{eq:DRMPC}`): the baseline constraints hold
robustly across every i.i.d. noise model `M : DRMPCNoiseModel q N sigmaHatW gamma`. -/
def IsDRMPCFeasible {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (sigmaHatW : Fin q → ℝ) (gamma : ℝ)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (pol : AffineDeviationPolicy d m N) : Prop :=
  ∀ M : DRMPCNoiseModel q N sigmaHatW gamma,
    IsBaselineSOCPFeasible dyn M.P x₀ M.w cSA cS MF α pol

lemma isDRMPCFeasible_def {d m q N L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (sigmaHatW : Fin q → ℝ) (gamma : ℝ)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (pol : AffineDeviationPolicy d m N) :
    IsDRMPCFeasible dyn sigmaHatW gamma x₀ cSA cS MF α pol ↔
      ∀ M : DRMPCNoiseModel q N sigmaHatW gamma,
        IsBaselineSOCPFeasible dyn M.P x₀ M.w cSA cS MF α pol := .rfl

/-- Worst-case expected cost `sup_{P ∈ \mathcal{P}_{N_s}} 𝔼_{\bar{x}}[J_N(\bar{x}, u, w)]`
for policy `pol` in `\eqref{eq:DRMPC}`. -/
noncomputable def worstCaseExpectedCost {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (pol : AffineDeviationPolicy d m N) : EReal :=
  ⨆ M : DRMPCNoiseModel q N sigmaHatW gamma,
    (expectedHorizonCost dyn obj pol M.P x₀ M.w : EReal)

lemma worstCaseExpectedCost_def {d m q N : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (pol : AffineDeviationPolicy d m N) :
    worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ pol =
      ⨆ M : DRMPCNoiseModel q N sigmaHatW gamma,
        (expectedHorizonCost dyn obj pol M.P x₀ M.w : EReal) := rfl

/-- Optimal value of the distributionally robust MPC problem `\eqref{eq:DRMPC}`. -/
noncomputable def drmpcOptVal {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : EReal :=
  sInf (worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ ''
    {pol : AffineDeviationPolicy d m N |
      IsDRMPCFeasible dyn sigmaHatW gamma x₀ cSA cS MF α pol})

lemma drmpcOptVal_def {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    drmpcOptVal N dyn obj sigmaHatW gamma x₀ cSA cS MF α =
      sInf (worstCaseExpectedCost dyn obj sigmaHatW gamma x₀ ''
        {pol : AffineDeviationPolicy d m N |
          IsDRMPCFeasible dyn sigmaHatW gamma x₀ cSA cS MF α pol}) := rfl

end DRMPCProblem

/-! ### DRMPC SI-SDP Formulation (`\eqref{eq:SDSIP_DRMPC}`–`\eqref{eq:g_func}`) -/

section DRMPCSISDP

/-- Decision tuple `η = (uBar_t, μ_t, P_t, Σ_t^x, U_t)` for the SI-SDP formulation
`\eqref{eq:SDSIP_DRMPC}` (`Main_Results.tex`, line 156), including terminal state moment
`P_N^x` (`P_N` block) and terminal covariance `Σ_N^x`, mean `μ_N`. -/
@[ext]
structure DRMPCDecision (d m N : ℕ) where
  /-- Nominal control inputs `\bar{u}_t ∈ ℝ^m` for `t < N`. -/
  uBar : Fin N → (Fin m → ℝ)
  /-- State means `μ_{x_t} ∈ ℝ^d` for `0 ≤ t ≤ N`. -/
  mu : Fin (N + 1) → (Fin d → ℝ)
  /-- Upper-bound second-moment matrices `P_t ∈ Sym(d + m; ℝ)` for `t < N`. -/
  P : Fin N → Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ
  /-- Upper-bound state covariance matrices `Σ_t^x ∈ Sym(d; ℝ)` for `0 ≤ t ≤ N`. -/
  Sx : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ
  /-- Feedback gain congruence matrices `U_t = K_t Σ_t^x ∈ ℝ^{m × d}` for `t < N`. -/
  U : Fin N → Matrix (Fin m) (Fin d) ℝ
  /-- Terminal state second-moment upper bound `P_N^x ∈ Sym(d; ℝ)`. -/
  PNx : Matrix (Fin d) (Fin d) ℝ

/-- Top-left state block `P_t^x` extracted from `P_t : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ`. -/
def stateMomentBlock {d m : ℕ} (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ P (Sum.inl i) (Sum.inl j)

lemma stateMomentBlock_apply {d m : ℕ} (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    (i j : Fin d) : stateMomentBlock P i j = P (Sum.inl i) (Sum.inl j) := rfl

/-- Bottom-right action block `P_t^u` extracted from `P_t`. -/
def actionMomentBlock {d m : ℕ} (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ P (Sum.inr i) (Sum.inr j)

lemma actionMomentBlock_apply {d m : ℕ} (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ)
    (i j : Fin m) : actionMomentBlock P i j = P (Sum.inr i) (Sum.inr j) := rfl

/-- Lift `(Fin d ⊕ Fin m) × (Fin d ⊕ Fin m)` matrix from a `Fin (d + m)` matrix via
`finSumFinEquiv`. -/
def toBlockMatrix {d m : ℕ} (H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  H.submatrix finSumFinEquiv finSumFinEquiv

lemma toBlockMatrix_def {d m : ℕ} (H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ) :
    toBlockMatrix H = H.submatrix finSumFinEquiv finSumFinEquiv := rfl

lemma stateMomentBlock_isSymm {d m : ℕ} {P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ}
    (hP : P.IsSymm) : (stateMomentBlock P).IsSymm := by
  ext i j
  exact hP.apply (Sum.inl i) (Sum.inl j)

lemma toBlockMatrix_isSymm {d m : ℕ} {H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ}
    (hH : H.IsSymm) : (toBlockMatrix H).IsSymm := by
  ext i j
  exact hH.apply (finSumFinEquiv i) (finSumFinEquiv j)

lemma toBlockMatrix_posSemidef {d m : ℕ} {H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ}
    (hH : H.PosSemidef) : (toBlockMatrix H).PosSemidef := by
  rw [toBlockMatrix_def]
  exact hH.submatrix finSumFinEquiv

lemma trace_toBlockMatrix_mul {d m : ℕ} (H : Matrix (Fin (d + m)) (Fin (d + m)) ℝ)
    (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) :
    (toBlockMatrix H * P).trace =
      (H * P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toBlockMatrix_def,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (e := finSumFinEquiv)
    (g := fun i ↦ ∑ j : Fin (d + m), H i j * P (finSumFinEquiv.symm j) (finSumFinEquiv.symm i))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp (e := finSumFinEquiv)
    (g := fun j ↦ H (finSumFinEquiv r) j *
      P (finSumFinEquiv.symm j) (finSumFinEquiv.symm (finSumFinEquiv r)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp

lemma trace_blockDiag_mul {d m : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ) :
    (Matrix.fromBlocks Q 0 0 R * P).trace =
      (Q * stateMomentBlock P).trace + (R * actionMomentBlock P).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    stateMomentBlock_apply, actionMomentBlock_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

/-- Realization of a `DRMPCDecision` satisfying all covariance LMIs as an `AffineDeviationPolicy`:
`uBar_t = η.uBar t`, `K_0 = 0`, and `K_t = η.U t * (η.Sx t)⁻¹` for `1 ≤ t < N`. -/
noncomputable def DRMPCDecision.toPolicy {d m N : ℕ} (η : DRMPCDecision d m N) :
    AffineDeviationPolicy d m N where
  uBar := η.uBar
  K t := if t.1 = 0 then 0 else η.U t * (η.Sx t.castSucc)⁻¹

lemma DRMPCDecision.toPolicy_uBar {d m N : ℕ} (η : DRMPCDecision d m N) (t : Fin N) :
    η.toPolicy.uBar t = η.uBar t := rfl

lemma DRMPCDecision.toPolicy_K_zero {d m N : ℕ} (η : DRMPCDecision d m N) (h0 : 0 < N) :
    η.toPolicy.K ⟨0, h0⟩ = 0 := rfl

lemma DRMPCDecision.toPolicy_K_pos {d m N : ℕ} (η : DRMPCDecision d m N) {t : Fin N}
    (ht : 0 < t.1) :
    η.toPolicy.K t = η.U t * (η.Sx t.castSucc)⁻¹ := by
  dsimp only [DRMPCDecision.toPolicy]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.ne'

/-- Total SI-SDP objective trace `\sum_{t=0}^{N-1} tr(M P_t) + tr(S P_N^x)` of
`\eqref{eq:SDSIP_DRMPC}` (`Main_Results.tex`, line 165). -/
def drmpcSISDPObjective {d m N : ℕ} (obj : QuadraticControlObjective d m)
    (η : DRMPCDecision d m N) : ℝ :=
  (∑ t : Fin N, (Matrix.fromBlocks obj.Q 0 0 obj.R * η.P t).trace) + (obj.S * η.PNx).trace

lemma drmpcSISDPObjective_def {d m N : ℕ} (obj : QuadraticControlObjective d m)
    (η : DRMPCDecision d m N) :
    drmpcSISDPObjective obj η =
      (∑ t : Fin N, (Matrix.fromBlocks obj.Q 0 0 obj.R * η.P t).trace) + (obj.S * η.PNx).trace :=
  rfl

/-- Parameter-dependent LMI feasibility of decision `η` at a specific disturbance variance vector
`σw : Fin q → ℝ`:
- Covariance initialization LMI `\eqref{eq:st_cov_m2}` (`t = 0` when `0 < N`)
- Covariance update LMIs `\eqref{eq:st_cov_m1}` (`1 ≤ t < N`). -/
def IsDRMPCCovLMIFeasibleAt {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (σw : Fin q → ℝ) (η : DRMPCDecision d m N) : Prop :=
  (∀ h0 : 0 < N,
    (covInitLMI dyn (η.Sx ⟨1, Nat.succ_lt_succ h0⟩) x₀ (η.uBar ⟨0, h0⟩) σw).PosDef) ∧
  (∀ t : Fin N, 0 < t.1 →
    (covUpdateLMI dyn (η.Sx t.succ) (η.Sx t.castSucc) (η.U t)
      (η.mu t.castSucc) (η.uBar t) σw).PosDef)

lemma isDRMPCCovLMIFeasibleAt_def {d m q N : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (σw : Fin q → ℝ) (η : DRMPCDecision d m N) :
    IsDRMPCCovLMIFeasibleAt dyn x₀ σw η ↔
      (∀ h0 : 0 < N,
        (covInitLMI dyn (η.Sx ⟨1, Nat.succ_lt_succ h0⟩) x₀ (η.uBar ⟨0, h0⟩) σw).PosDef) ∧
      (∀ t : Fin N, 0 < t.1 →
        (covUpdateLMI dyn (η.Sx t.succ) (η.Sx t.castSucc) (η.U t)
          (η.mu t.castSucc) (η.uBar t) σw).PosDef) :=
  .rfl

/-- Fixed structural, moment, and expected-constraint predicates (independent of `σ_w`) for a
DRMPC SI-SDP decision `η`. -/
def IsDRMPCStructFeasible {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (η : DRMPCDecision d m N) : Prop :=
  η.mu 0 = x₀ ∧
  η.Sx 0 = 0 ∧
  (∀ h0 : 0 < N, η.U ⟨0, h0⟩ = 0) ∧
  (∀ t : Fin (N + 1), (η.Sx t).IsSymm) ∧
  (∀ t : Fin N, (η.P t).IsSymm) ∧
  η.PNx.IsSymm ∧
  (∀ t : Fin N, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t) ∧
  (∀ t : Fin N,
    (stageMomentLMI d m (η.P t) (η.Sx t.castSucc) (η.U t)
      (η.mu t.castSucc) (η.uBar t)).PosSemidef) ∧
  (terminalMomentLMI d η.PNx (η.Sx ⟨N, Nat.lt_succ_self N⟩)
    (η.mu ⟨N, Nat.lt_succ_self N⟩)).PosSemidef ∧
  (∀ (t : Fin N) (l : Fin L₁),
    (toBlockMatrix (cSA l).H * η.P t).trace +
      (cSA l).f ⬝ᵥ (Sum.elim (η.mu t.castSucc) (η.uBar t) ∘ finSumFinEquiv.symm) ≤
      (cSA l).rhs) ∧
  (∀ (t : Fin N) (l : Fin L₂),
    ((cS l).Hx * stateMomentBlock (η.P t)).trace + (cS l).fx ⬝ᵥ η.mu t.castSucc ≤ (cS l).rhs) ∧
  (MF * η.PNx).trace ≤ α

lemma isDRMPCStructFeasible_def {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (η : DRMPCDecision d m N) :
    IsDRMPCStructFeasible dyn x₀ cSA cS MF α η ↔
      η.mu 0 = x₀ ∧ η.Sx 0 = 0 ∧ (∀ h0 : 0 < N, η.U ⟨0, h0⟩ = 0) ∧
      (∀ t : Fin (N + 1), (η.Sx t).IsSymm) ∧
      (∀ t : Fin N, (η.P t).IsSymm) ∧ η.PNx.IsSymm ∧
      (∀ t : Fin N, η.mu t.succ = dyn.A *ᵥ η.mu t.castSucc + dyn.B *ᵥ η.uBar t) ∧
      (∀ t : Fin N,
        (stageMomentLMI d m (η.P t) (η.Sx t.castSucc) (η.U t) (η.mu t.castSucc)
          (η.uBar t)).PosSemidef) ∧
      (terminalMomentLMI d η.PNx (η.Sx ⟨N, Nat.lt_succ_self N⟩)
        (η.mu ⟨N, Nat.lt_succ_self N⟩)).PosSemidef ∧
      (∀ (t : Fin N) (l : Fin L₁),
        (toBlockMatrix (cSA l).H * η.P t).trace +
          (cSA l).f ⬝ᵥ (Sum.elim (η.mu t.castSucc) (η.uBar t) ∘ finSumFinEquiv.symm) ≤
          (cSA l).rhs) ∧
      (∀ (t : Fin N) (l : Fin L₂),
        ((cS l).Hx * stateMomentBlock (η.P t)).trace +
          (cS l).fx ⬝ᵥ η.mu t.castSucc ≤ (cS l).rhs) ∧
      (MF * η.PNx).trace ≤ α := .rfl

/-- Full semi-infinite feasibility of decision `η` in `\eqref{eq:SDSIP_DRMPC}` over the ambiguity
parameter set `AmbiguityPosCovSet q sigmaHatW gamma`. -/
def IsDRMPCSISDPFeasible {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (η : DRMPCDecision d m N) : Prop :=
  IsDRMPCStructFeasible dyn x₀ cSA cS MF α η ∧
    ∀ σw ∈ AmbiguityPosCovSet q sigmaHatW gamma, IsDRMPCCovLMIFeasibleAt dyn x₀ σw η

lemma isDRMPCSISDPFeasible_def {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (η : DRMPCDecision d m N) :
    IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η ↔
      IsDRMPCStructFeasible dyn x₀ cSA cS MF α η ∧
        ∀ σw ∈ AmbiguityPosCovSet q sigmaHatW gamma, IsDRMPCCovLMIFeasibleAt dyn x₀ σw η := .rfl

/-- Optimal value `J_N^*(x₀)` of the DRMPC SI-SDP `\eqref{eq:SDSIP_DRMPC}`. -/
noncomputable def drmpcSISDPValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) : EReal :=
  sInf ((fun η : DRMPCDecision d m N ↦ (drmpcSISDPObjective obj η : EReal)) ''
    {η : DRMPCDecision d m N |
      IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η})

lemma drmpcSISDPValue_def {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d)
    (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α =
      sInf ((fun η : DRMPCDecision d m N ↦ (drmpcSISDPObjective obj η : EReal)) ''
        {η : DRMPCDecision d m N |
          IsDRMPCSISDPFeasible dyn sigmaHatW gamma x₀ cSA cS MF α η}) := rfl

/-- Dimension parameter `\bar{N} = dim(η_t) + 1` of the DRMPC symmetric decision space
(`Main_Results.tex`, line 172). -/
def drmpcNBar (d m N : ℕ) : ℕ :=
  N * (m + nBar (d + m) + m * d) + (N + 1) * (d + nBar d) + nBar d + 1

lemma drmpcNBar_pos (d m N : ℕ) : 0 < drmpcNBar d m N := by
  dsimp [drmpcNBar]
  omega

/-- Finite-tuple relaxed feasibility set (`\eqref{eq:relaxed_DRMPC}`) at an `n`-tuple
`σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)`. -/
def IsDRMPCRelaxedFeasible {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) (η : DRMPCDecision d m N) : Prop :=
  IsDRMPCStructFeasible dyn x₀ cSA cS MF α η ∧
    ∀ k : Fin (drmpcNBar d m N), IsDRMPCCovLMIFeasibleAt dyn x₀ (σTuple k) η

lemma isDRMPCRelaxedFeasible_def {d m q N L₁ L₂ : ℕ} (dyn : MultiplicativeNoiseDynamics d m q)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) (η : DRMPCDecision d m N) :
    IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η ↔
      IsDRMPCStructFeasible dyn x₀ cSA cS MF α η ∧
        ∀ k : Fin (drmpcNBar d m N), IsDRMPCCovLMIFeasibleAt dyn x₀ (σTuple k) η := .rfl

/-- Epigraph-equivalent relaxed optimal value
`\overline{\mathcal{G}}(\Sigma_w^1, ..., \Sigma_w^{\bar{N}}; \bar{x})` of
`\eqref{eq:relaxed_DRMPC}` (in `EReal`). -/
noncomputable def drmpcRelaxedValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) : EReal :=
  sInf ((fun η : DRMPCDecision d m N ↦ (drmpcSISDPObjective obj η : EReal)) ''
    {η : DRMPCDecision d m N |
      IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η})

lemma drmpcRelaxedValue_def {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) :
    drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTuple =
      sInf ((fun η : DRMPCDecision d m N ↦ (drmpcSISDPObjective obj η : EReal)) ''
        {η : DRMPCDecision d m N |
          IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η}) := rfl

/-- Real-valued relaxed optimal value function for bounded-below nonempty relaxations. -/
noncomputable def drmpcRelaxedValueReal {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) : ℝ :=
  sInf ((fun η : DRMPCDecision d m N ↦ drmpcSISDPObjective obj η) ''
    {η : DRMPCDecision d m N |
      IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η})

lemma drmpcRelaxedValueReal_def {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (x₀ : Fin d → ℝ) (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ)) :
    drmpcRelaxedValueReal N dyn obj x₀ cSA cS MF α σTuple =
      sInf ((fun η : DRMPCDecision d m N ↦ drmpcSISDPObjective obj η) ''
        {η : DRMPCDecision d m N |
          IsDRMPCRelaxedFeasible dyn x₀ cSA cS MF α σTuple η}) := rfl

/-- Weak duality: for every finite tuple `σTuple` inside `AmbiguityPosCovSet q sigmaHatW gamma`,
every DRMPC SI-SDP feasible decision is feasible for the relaxation, hence
`drmpcRelaxedValue ≤ drmpcSISDPValue`. -/
theorem drmpcRelaxedValue_le_drmpcSISDPValue {d m q : ℕ} (N : ℕ) {L₁ L₂ : ℕ}
    (dyn : MultiplicativeNoiseDynamics d m q) (obj : QuadraticControlObjective d m)
    (sigmaHatW : Fin q → ℝ) (gamma : ℝ) (x₀ : Fin d → ℝ)
    (cSA : Fin L₁ → StateActionQuadConstraint d m)
    (cS : Fin L₂ → StateQuadConstraint d) (MF : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (σTuple : Fin (drmpcNBar d m N) → (Fin q → ℝ))
    (hTuple : ∀ k, σTuple k ∈ AmbiguityPosCovSet q sigmaHatW gamma) :
    drmpcRelaxedValue N dyn obj x₀ cSA cS MF α σTuple ≤
      drmpcSISDPValue N dyn obj sigmaHatW gamma x₀ cSA cS MF α := by
  rw [drmpcRelaxedValue_def, drmpcSISDPValue_def]
  refine sInf_le_sInf (Set.image_mono fun η hη ↦ ?_)
  rw [Set.mem_ofPred_eq, isDRMPCSISDPFeasible_def] at hη
  rw [Set.mem_ofPred_eq, isDRMPCRelaxedFeasible_def]
  exact ⟨hη.1, fun k ↦ hη.2 (σTuple k) (hTuple k)⟩

end DRMPCSISDP

end Papers.arxiv_2408_15193
