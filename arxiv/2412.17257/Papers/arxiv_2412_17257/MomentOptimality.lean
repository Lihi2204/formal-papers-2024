module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.MomentSetup
public import Papers.arxiv_2412_17257.RiskExamples

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Sequences

/-!
# Asymptotic Optimality under Moment-Based Ambiguity (`arXiv:2412.17257`, Section 4 & App. A.1)

This module completes the formalization of Section 4 and Appendix A.1 of `arXiv:2412.17257` for
moment-based ambiguity sets, all proved under standard Lean axioms:

1. **Lower-level attainment (`eq:x-opt`, `eq:V-tau-k`)**: Phase-I Farkas feasibility argument and
   LP strong duality establish attainment `exists_isLowerLevelMin_twoPointMechanism` without
   requiring boundedness of `firstStageSet G (k • b)`, together with the single-stage equivalence
   `lowerLevelObj_min_eq_singleStageTwoPointVal`.
2. **TLDR attainment (`eq:V-bar`) & truncation erratum counterexample**: compactness of the
   truncated TLDR domain yields `exists_isTldrBarMin_twoPointMechanism` and
   `exists_isTldrBarMin_dirac`, while `tldrBar_optimal_not_forced_le_high_counterexample`
   exhibits a concrete optimal TLDR `(v*, U*)` violating `v* ≤ U* d_h` (and for which
   `(U* d_h, U*)` is infeasible), documenting the proof-step discrepancy in the source.
3. **Proposition 4 (`prop:value-upper-bound`)**: exact Dirac equality
   `tldrBarVal_dirac_eq_expectationLPVal`, reusable two-point TLDR gap estimate
   `tldrBarVal_sub_lowerLevel_twoPoint_le`, and `tldrBarVal_sub_expectationLPVal_le`.
4. **Theorem 1 (`thm:opt`) & non-vacuity witness**: uniform `HU ≤ I` bound,
   `eventually_droOpt_lt_zero_moment`, `tendsto_droObj_div_droOpt_moment` (and its existence and
   `ℕ`-indexed variants), and the concrete 1D CVaR witness `thm_opt_nonvacuity_witness_fin1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

private theorem continuous_finset_sum_fun {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_const_mul_fun {α : Type*} [TopologicalSpace α]
    (c : ℝ) {f : α → ℝ} (hf : Continuous f) : Continuous (fun a ↦ c * f a) := by
  simpa only [Pi.mul_def] using continuous_const.mul hf

private theorem continuous_mul_const_fun {α : Type*} [TopologicalSpace α]
    (c : ℝ) {f : α → ℝ} (hf : Continuous f) : Continuous (fun a ↦ f a * c) := by
  simpa only [Pi.mul_def] using hf.mul continuous_const

private theorem tendsto_dotProduct_const_left {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {f : ℕ → ι → ℝ} {y : ι → ℝ} (hf : Tendsto f atTop (nhds y)) :
    Tendsto (fun n ↦ v ⬝ᵥ f n) atTop (nhds (v ⬝ᵥ y)) :=
  (continuous_finset_sum_fun Finset.univ fun j _ ↦
    continuous_const_mul_fun (v j) (continuous_apply j)).continuousAt.tendsto.comp hf

private theorem continuous_mulVec_coord {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) :
    Continuous (fun v : n → ℝ ↦ (M *ᵥ v) i) := by
  simpa only [Matrix.mulVec, dotProduct] using
    continuous_finset_sum_fun Finset.univ fun j _ ↦
      continuous_const_mul_fun (M i j) (continuous_apply j)

/-! ### Phase-I Farkas feasibility and risk-measure sup-norm Lipschitz continuity -/

private theorem exists_isIneqPrimalFeasible_of_dual_nonpos {m n : Type*}
    [Fintype m] [Fintype n] (M : Matrix m n ℝ) (rhs : m → ℝ)
    (hdual : ∀ w : m → ℝ, (∀ i, 0 ≤ w i) → (∀ j, (Mᵀ *ᵥ w) j ≤ 0) → rhs ⬝ᵥ w ≤ 0) :
    ∃ x : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M rhs x := by
  let M' : Matrix m (n ⊕ Unit) ℝ := Matrix.of fun i ↦ Sum.elim (M i) (fun () ↦ 1)
  let obj' : n ⊕ Unit → ℝ := Sum.elim 0 (fun () ↦ 1)
  let t₀ : ℝ := ∑ i : m, max (rhs i) 0
  let z₀ : n ⊕ Unit → ℝ := Sum.elim 0 (fun () ↦ t₀)
  have hz₀_feas : LinearProgramming.IsIneqPrimalFeasible M' rhs z₀ := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine ⟨fun i ↦ ?_, Sum.rec (fun _ ↦ le_rfl)
      (fun () ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)⟩
    simpa [M', z₀, t₀, Matrix.mulVec, dotProduct] using (le_max_left (rhs i) 0).trans
      (Finset.single_le_sum (fun i' _ ↦ le_max_right (rhs i') 0) (Finset.mem_univ i))
  have hbdd :
      BddBelow ((obj' ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible M' rhs z}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa [obj', dotProduct] using (LinearProgramming.isIneqPrimalFeasible_iff.mp hz).2 (.inr ())
  obtain ⟨z, w, hz_opt, hw_opt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
      ⟨z₀, hz₀_feas⟩ hbdd
  have hw_feas := LinearProgramming.isIneqDualFeasible_iff.mp hw_opt.isIneqDualFeasible
  have hw_M : ∀ j : n, (Mᵀ *ᵥ w) j ≤ 0 := fun j ↦ by
    simpa [M', obj', Matrix.mulVec, dotProduct] using hw_feas.1 (.inl j)
  have hobj_eq : obj' ⬝ᵥ z = z (.inr ()) := by simp [obj', dotProduct]
  have hz_feas := LinearProgramming.isIneqPrimalFeasible_iff.mp hz_opt.isIneqPrimalFeasible
  have hz_t_zero : z (.inr ()) = 0 :=
    le_antisymm (hobj_eq ▸ hgap.symm ▸ hdual w hw_feas.2 hw_M) (hz_feas.2 (.inr ()))
  refine ⟨fun j ↦ z (.inl j), LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun i ↦ ?_,
    fun j ↦ hz_feas.2 (.inl j)⟩⟩
  simpa [M', Matrix.mulVec, dotProduct, hz_t_zero] using hz_feas.1 i

/-- Monotonicity plus translation invariance gives `ρ P Z₁ ≤ ρ P Z₂ + ε` from `Z₁ ≤ Z₂ + ε`
`P`-almost surely. -/
theorem rho_le_add_of_ae_le {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z₁ Z₂ : DemandVec Nd → ℝ} (hZ₁ : Measurable Z₁) (hZ₁Lp : MemLp Z₁ 2 P)
    (hZ₂ : Measurable Z₂) (hZ₂Lp : MemLp Z₂ 2 P) {ε : ℝ}
    (hae : ∀ᵐ d ∂P, Z₁ d ≤ Z₂ d + ε) : ρ P Z₁ ≤ ρ P Z₂ + ε := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  exact (rho_mono_ae hρ hP hZ₁ hZ₁Lp (hZ₂.add measurable_const)
    (hZ₂Lp.add (memLp_const ε)) hae).trans_eq (rho_add_const hρ hP hZ₂ hZ₂Lp ε)

/-- Uniform `L^∞` Lipschitz continuity of `ρ P` on `L²(P)`. -/
theorem abs_rho_sub_rho_le_of_ae {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {Z₁ Z₂ : DemandVec Nd → ℝ} (hZ₁ : Measurable Z₁) (hZ₁Lp : MemLp Z₁ 2 P)
    (hZ₂ : Measurable Z₂) (hZ₂Lp : MemLp Z₂ 2 P) {ε : ℝ}
    (hae : ∀ᵐ d ∂P, |Z₁ d - Z₂ d| ≤ ε) : |ρ P Z₁ - ρ P Z₂| ≤ ε := by
  rw [abs_sub_le_iff]
  have h1 := rho_le_add_of_ae_le hρ hP hZ₁ hZ₁Lp hZ₂ hZ₂Lp
    (hae.mono fun d hd ↦ by linarith [(abs_sub_le_iff.mp hd).1])
  have h2 := rho_le_add_of_ae_le hρ hP hZ₂ hZ₂Lp hZ₁ hZ₁Lp
    (hae.mono fun d hd ↦ by linarith [(abs_sub_le_iff.mp hd).2])
  exact ⟨by linarith, by linarith⟩

/-! ### Single-stage two-point problem (`eq:V-tau-k`) and lower-level attainment (`eq:x-opt`) -/

/-- Feasible set for the single-stage two-point reformulation (`eq:V-tau-k`) of the lower-level
problem under `twoPointMechanism μ ς τ s k`. -/
def singleStageTwoPointFeasible (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (μ ς : DemandVec Nd) (τ s k : ℝ) :
    Set ((Fin Nx → ℝ) × (Fin Ny → ℝ) × (Fin Ny → ℝ)) :=
  {xyy | xyy.1 ∈ firstStageSet G (k • b) ∧
    xyy.2.1 ∈ secondStageFeasible A H xyy.1 (twoPointLowLoc μ ς τ s k) ∧
    xyy.2.2 ∈ secondStageFeasible A H xyy.1 (twoPointHighLoc μ ς τ s k)}

theorem singleStageTwoPointFeasible_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ)
    (μ ς : DemandVec Nd) (τ s k : ℝ) :
    singleStageTwoPointFeasible G b A H μ ς τ s k =
      {xyy | xyy.1 ∈ firstStageSet G (k • b) ∧
        xyy.2.1 ∈ secondStageFeasible A H xyy.1 (twoPointLowLoc μ ς τ s k) ∧
        xyy.2.2 ∈ secondStageFeasible A H xyy.1 (twoPointHighLoc μ ς τ s k)} := rfl

@[simp, grind =]
theorem mem_singleStageTwoPointFeasible_iff {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {μ ς : DemandVec Nd} {τ s k : ℝ}
    {xyy : (Fin Nx → ℝ) × (Fin Ny → ℝ) × (Fin Ny → ℝ)} :
    xyy ∈ singleStageTwoPointFeasible G b A H μ ς τ s k ↔
      xyy.1 ∈ firstStageSet G (k • b) ∧
        xyy.2.1 ∈ secondStageFeasible A H xyy.1 (twoPointLowLoc μ ς τ s k) ∧
        xyy.2.2 ∈ secondStageFeasible A H xyy.1 (twoPointHighLoc μ ς τ s k) := Iff.rfl

/-- Single-stage two-point objective `cᵀx + ρ_{M_{ς,τ}}(-pᵀy(d))` evaluated on `(x, y_l, y_h)`.
-/
noncomputable def singleStageTwoPointObj (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (ρ : RiskFamily Nd) (μ ς : DemandVec Nd) (τ s k : ℝ)
    (xyy : (Fin Nx → ℝ) × (Fin Ny → ℝ) × (Fin Ny → ℝ)) : ℝ :=
  c ⬝ᵥ xyy.1 + ρ (twoPointMechanism μ ς τ s k)
    (fun d ↦ if d = twoPointHighLoc μ ς τ s k then -(p ⬝ᵥ xyy.2.2) else -(p ⬝ᵥ xyy.2.1))

theorem singleStageTwoPointObj_def (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (ρ : RiskFamily Nd) (μ ς : DemandVec Nd) (τ s k : ℝ)
    (xyy : (Fin Nx → ℝ) × (Fin Ny → ℝ) × (Fin Ny → ℝ)) :
    singleStageTwoPointObj c p ρ μ ς τ s k xyy =
      c ⬝ᵥ xyy.1 + ρ (twoPointMechanism μ ς τ s k)
        (fun d ↦ if d = twoPointHighLoc μ ς τ s k then -(p ⬝ᵥ xyy.2.2)
          else -(p ⬝ᵥ xyy.2.1)) := rfl

@[simp, grind =]
theorem singleStageTwoPointObj_apply (c : Fin Nx → ℝ) (p : Fin Ny → ℝ)
    (ρ : RiskFamily Nd) (μ ς : DemandVec Nd) (τ s k : ℝ)
    (x : Fin Nx → ℝ) (y_l y_h : Fin Ny → ℝ) :
    singleStageTwoPointObj c p ρ μ ς τ s k (x, y_l, y_h) =
      c ⬝ᵥ x + ρ (twoPointMechanism μ ς τ s k)
        (fun d ↦ if d = twoPointHighLoc μ ς τ s k then -(p ⬝ᵥ y_h) else -(p ⬝ᵥ y_l)) := rfl

/-- Optimal value `V_{ς,τ}(b^(k), θ^(k))` of the single-stage two-point reformulation
(`eq:V-tau-k`). -/
noncomputable def singleStageTwoPointVal (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (μ ς : DemandVec Nd)
    (τ s k : ℝ) : ℝ :=
  sInf (singleStageTwoPointObj c p ρ μ ς τ s k ''
    singleStageTwoPointFeasible G b A H μ ς τ s k)

theorem singleStageTwoPointVal_def (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    (c : Fin Nx → ℝ) (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    (H : Matrix (Fin Nd) (Fin Ny) ℝ) (ρ : RiskFamily Nd) (μ ς : DemandVec Nd)
    (τ s k : ℝ) :
    singleStageTwoPointVal G b c p A H ρ μ ς τ s k =
      sInf (singleStageTwoPointObj c p ρ μ ς τ s k ''
        singleStageTwoPointFeasible G b A H μ ς τ s k) := rfl

private theorem measurable_twoPointVal (d_h : DemandVec Nd) (a b : ℝ) :
    Measurable (fun d : DemandVec Nd ↦ if d = d_h then a else b) :=
  Measurable.ite (measurableSet_singleton d_h) measurable_const measurable_const

private theorem memLp_twoPointVal (P : Measure (DemandVec Nd)) [IsProbabilityMeasure P]
    (d_h : DemandVec Nd) (a b : ℝ) :
    MemLp (fun d : DemandVec Nd ↦ if d = d_h then a else b) 2 P :=
  MemLp.of_bound (measurable_twoPointVal d_h a b).aestronglyMeasurable (max |a| |b|)
    (.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])

private theorem ae_twoPointMechanism_mem {Nd : ℕ} {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    ∀ᵐ d ∂(twoPointMechanism μ ς τ s k),
      d = twoPointHighLoc μ ς τ s k ∨ d = twoPointLowLoc μ ς τ s k := by
  by_cases h : τ = 0 ∨ ς = 0
  · rw [twoPointMechanism_zero_eq_dirac μ ς τ s k h, ae_iff,
      show {d | ¬(d = twoPointHighLoc μ ς τ s k ∨ d = twoPointLowLoc μ ς τ s k)} =
        ({twoPointHighLoc μ ς τ s k} ∪ {twoPointLowLoc μ ς τ s k} : Set (DemandVec Nd))ᶜ from
          rfl,
      Measure.dirac_apply' _
        ((measurableSet_singleton _).union (measurableSet_singleton _)).compl]
    simp [twoPointHighLoc_def, h]
  · rcases not_or.mp h with ⟨hτ_ne, hς_ne⟩
    rw [twoPointMechanism_eq_bernoulli μ ς s k ⟨hτ0, hτ1.trans (tauMax_le_one μ ς)⟩ hτ_ne hς_ne,
      ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem _
      ((measurableSet_singleton _).union (measurableSet_singleton _)).compl
      (by simp) (by simp)

private theorem singleStageTwoPointObj_eq_lowerLevelObj_of_opt {p : Fin Ny → ℝ}
    (A : Matrix (Fin Nx) (Fin Ny) ℝ) {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς)
    (c : Fin Nx → ℝ) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ y_l ∈ secondStageFeasible A H x (twoPointLowLoc μ ς τ s k),
      ∃ y_h ∈ secondStageFeasible A H x (twoPointHighLoc μ ς τ s k),
        singleStageTwoPointObj c p ρ μ ς τ s k (x, y_l, y_h) =
          lowerLevelObj c p A H ρ (twoPointMechanism μ ς τ s k) x := by
  let P_M := twoPointMechanism μ ς τ s k
  let d_h := twoPointHighLoc μ ς τ s k
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have : IsProbabilityMeasure P_M := hP_M.isProbabilityMeasure
  have hP_M_supp := twoPointMechanism_support_null hk hs hmu hς hτ0 hτ1
  obtain ⟨y_l, hy_l, hy_l_eq⟩ :=
    exists_secondStageOpt A hH hHcol hp hx (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1)
  obtain ⟨y_h, hy_h, hy_h_eq⟩ := exists_secondStageOpt A hH hHcol hp hx
    (twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς)
  refine ⟨y_l, hy_l, y_h, hy_h, ?_⟩
  simp only [singleStageTwoPointObj_apply, lowerLevelObj_def]
  congr 1
  refine rho_congr_ae hρ hP_M (measurable_twoPointVal d_h _ _) (memLp_twoPointVal P_M d_h _ _)
    (measurable_secondStageCost p A hH hHcol hp hx)
    (memLp_secondStageCost p A hH hHcol hp hx hP_M hP_M_supp) ?_
  filter_upwards [ae_twoPointMechanism_mem hτ0 hτ1] with d hd
  rcases hd with rfl | rfl
  · simp [hy_h_eq]
  · split_ifs with h <;> [rw [h, hy_h_eq]; exact hy_l_eq]

private theorem lowerLevelObj_le_singleStageTwoPointObj {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς)
    (c : Fin Nx → ℝ) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) {y_l y_h : Fin Ny → ℝ}
    (hy_l : y_l ∈ secondStageFeasible A H x (twoPointLowLoc μ ς τ s k))
    (hy_h : y_h ∈ secondStageFeasible A H x (twoPointHighLoc μ ς τ s k)) :
    lowerLevelObj c p A H ρ (twoPointMechanism μ ς τ s k) x ≤
      singleStageTwoPointObj c p ρ μ ς τ s k (x, y_l, y_h) := by
  let P_M := twoPointMechanism μ ς τ s k
  let d_h := twoPointHighLoc μ ς τ s k
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have : IsProbabilityMeasure P_M := hP_M.isProbabilityMeasure
  have hP_M_supp := twoPointMechanism_support_null hk hs hmu hς hτ0 hτ1
  simp only [lowerLevelObj_def, singleStageTwoPointObj_apply]
  refine add_le_add le_rfl (rho_mono_ae hρ hP_M (measurable_secondStageCost p A hH hHcol hp hx)
    (memLp_secondStageCost p A hH hHcol hp hx hP_M hP_M_supp)
    (measurable_twoPointVal d_h _ _) (memLp_twoPointVal P_M d_h _ _) ?_)
  filter_upwards [ae_twoPointMechanism_mem hτ0 hτ1] with d hd
  rcases hd with rfl | rfl
  · simp [secondStageCost_le_neg_dotProduct hH hHcol hp hy_h]
  · split_ifs with h
    · rw [h]; exact secondStageCost_le_neg_dotProduct hH hHcol hp hy_h
    · exact secondStageCost_le_neg_dotProduct hH hHcol hp hy_l

/-- Boundedness below of the single-stage two-point objective over its feasible set. -/
theorem bddBelow_singleStageTwoPointObj (G : Matrix (Fin K) (Fin Nx) ℝ) (b : Fin K → ℝ)
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H) (hc : ∀ i, 0 ≤ c i)
    (hp : ∀ j, 0 ≤ p j) (μ ς : DemandVec Nd) (τ s k : ℝ) :
    BddBelow (singleStageTwoPointObj c p ρ μ ς τ s k ''
      singleStageTwoPointFeasible G b A H μ ς τ s k) := by
  let P_M := twoPointMechanism μ ς τ s k
  let d_l := twoPointLowLoc μ ς τ s k
  let d_h := twoPointHighLoc μ ς τ s k
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have : IsProbabilityMeasure P_M := hP_M.isProbabilityMeasure
  let row : Fin Ny → Fin Nd := fun j ↦ (hHcol j).choose
  have hrow_pos : ∀ j, 0 < H (row j) j := fun j ↦
    lt_of_le_of_ne (hH (row j) j) (hHcol j).choose_spec.symm
  let B : ℝ := -(∑ j : Fin Ny, p j * max (d_l (row j) / H (row j) j)
    (d_h (row j) / H (row j) j))
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨x, y_l, y_h⟩, hfeas, rfl⟩
  rw [mem_singleStageTwoPointFeasible_iff, mem_firstStageSet_iff] at hfeas
  have hcx : 0 ≤ c ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hfeas.1.1 i)
  have hbound : ∀ (d : DemandVec Nd) (y : Fin Ny → ℝ), y ∈ secondStageFeasible A H x d →
      d ∈ ({d_l, d_h} : Set (DemandVec Nd)) → B ≤ -(p ⬝ᵥ y) := fun d y hy hd ↦ by
    rw [mem_secondStageFeasible_iff] at hy
    dsimp only [B]; rw [neg_le_neg_iff, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    have hyd : y j ≤ d (row j) / H (row j) j := (le_div_iff₀' (hrow_pos j)).mpr
      ((Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hH (row j) j') (hy.1 j'))
        (Finset.mem_univ j)).trans (hy.2.2 (row j)))
    exact hyd.trans (hd.elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ h ▸ le_max_right _ _))
  have hBl := hbound d_l y_l hfeas.2.1 (Or.inl rfl)
  have hBh := hbound d_h y_h hfeas.2.2 (Or.inr rfl)
  have hB_rho : B ≤ ρ P_M (fun d ↦ if d = d_h then -(p ⬝ᵥ y_h) else -(p ⬝ᵥ y_l)) :=
    le_rho_of_forall hρ hP_M (measurable_twoPointVal d_h _ _) (memLp_twoPointVal P_M d_h _ _)
      fun d ↦ by split_ifs <;> [exact hBh; exact hBl]
  simp only [singleStageTwoPointObj_apply]; linarith

/-- Equivalence between minimizing `lowerLevelObj` over `firstStageSet G (k • b)` and the
single-stage two-point value `singleStageTwoPointVal` (`eq:V-tau-k`). -/
theorem lowerLevelObj_min_eq_singleStageTwoPointVal (G : Matrix (Fin K) (Fin Nx) ℝ)
    (b : Fin K → ℝ) (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    sInf ((lowerLevelObj c p A H ρ (twoPointMechanism μ ς τ s k)) '' firstStageSet G (k • b)) =
      singleStageTwoPointVal G b c p A H ρ μ ς τ s k := by
  let P_M := twoPointMechanism μ ς τ s k
  rw [singleStageTwoPointVal_def]
  set S₁ : Set ℝ := (lowerLevelObj c p A H ρ P_M) '' firstStageSet G (k • b)
  set S₂ : Set ℝ := singleStageTwoPointObj c p ρ μ ς τ s k ''
    singleStageTwoPointFeasible G b A H μ ς τ s k
  rcases Set.eq_empty_or_nonempty (firstStageSet G (k • b)) with hX_empty | hX_ne
  · have hF_empty : singleStageTwoPointFeasible G b A H μ ς τ s k = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun xyy hxyy ↦ by simpa [hX_empty] using hxyy.1
    simp [S₁, S₂, hX_empty, hF_empty]
  · have hbdd₂ := bddBelow_singleStageTwoPointObj G b A hρ hH hHcol hc hp μ ς τ s k
    have hS₁_sub : S₁ ⊆ S₂ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y_l, hy_l, y_h, hy_h, hEq⟩ := singleStageTwoPointObj_eq_lowerLevelObj_of_opt A hρ
        hH hHcol hp hk hs hmu hς hτ0 hτ1 c (mem_firstStageSet_iff.mp hx).1
      exact ⟨(x, y_l, y_h), ⟨hx, hy_l, hy_h⟩, hEq⟩
    have hbdd₁ : BddBelow S₁ := hbdd₂.mono hS₁_sub
    have hS₂_ne : S₂.Nonempty := let ⟨x₀, hx₀⟩ := hX_ne; ⟨_, ⟨(x₀, 0, 0), ⟨hx₀,
      zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1
        (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1),
      zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1
        (twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς)⟩, rfl⟩⟩
    refine le_antisymm (le_csInf hS₂_ne ?_)
      (le_csInf (hX_ne.image _) fun r hr ↦ csInf_le hbdd₂ (hS₁_sub hr))
    rintro _ ⟨⟨x, y_l, y_h⟩, hfeas, rfl⟩
    exact (csInf_le hbdd₁ ⟨x, hfeas.1, rfl⟩).trans
      (lowerLevelObj_le_singleStageTwoPointObj hρ hH hHcol hp hk hs hmu hς hτ0 hτ1 c
        (mem_firstStageSet_iff.mp hfeas.1).1 hfeas.2.1 hfeas.2.2)

/-- Attainment of the lower-level problem (`eq:x-opt`) under `twoPointMechanism μ ς τ s k`
whenever `firstStageSet G (k • b)` is nonempty (without assuming `firstStageSet` is bounded). -/
theorem exists_isLowerLevelMin_twoPointMechanism_of_nonempty
    {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς)
    (hX : (firstStageSet G (k • b)).Nonempty) :
    ∃ x, IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) x := by
  classical
  let P_M := twoPointMechanism μ ς τ s k
  let d_l := twoPointLowLoc μ ς τ s k
  let d_h := twoPointHighLoc μ ς τ s k
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have : IsProbabilityMeasure P_M := hP_M.isProbabilityMeasure
  let F := singleStageTwoPointFeasible G b A H μ ς τ s k
  let f := singleStageTwoPointObj c p ρ μ ς τ s k
  have hF_ne : F.Nonempty := let ⟨x₀, hx₀⟩ := hX; ⟨(x₀, 0, 0), hx₀,
    zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1
      (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1),
    zero_mem_secondStageFeasible A H (mem_firstStageSet_iff.mp hx₀).1
      (twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς)⟩
  have hbdd := bddBelow_singleStageTwoPointObj G b A hρ hH hHcol hc hp μ ς τ s k
  set v_opt : ℝ := sInf (f '' F)
  have hex_seq : ∀ n : ℕ, ∃ xyy ∈ F, f xyy < v_opt + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨xyy, hxyy, rfl⟩, hr⟩ := (csInf_lt_iff hbdd (hF_ne.image f)).mp
      (lt_add_of_pos_right v_opt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨xyy, hxyy, hr⟩
  let seq := fun n ↦ (hex_seq n).choose
  have hseq_mem : ∀ n, seq n ∈ F := fun n ↦ (hex_seq n).choose_spec.1
  have hseq_lt : ∀ n, f (seq n) < v_opt + 1 / ((n : ℝ) + 1) := fun n ↦ (hex_seq n).choose_spec.2
  let K_y := secondStageFeasible (0 : Matrix (Fin 0) (Fin Ny) ℝ) H 0 d_l ×ˢ
    secondStageFeasible (0 : Matrix (Fin 0) (Fin Ny) ℝ) H 0 d_h
  have hKy_compact : IsCompact K_y := (isCompact_secondStageFeasible 0 hH hHcol 0 d_l).prod
    (isCompact_secondStageFeasible 0 hH hHcol 0 d_h)
  obtain ⟨⟨y_l_star, y_h_star⟩, hy_star_mem, φ, hφ_mono, hφ_tend⟩ :=
    hKy_compact.tendsto_subseq fun n ↦ by
      have hn := mem_singleStageTwoPointFeasible_iff.mp (hseq_mem n)
      exact ⟨⟨hn.2.1.1, fun i ↦ Fin.elim0 i, hn.2.1.2.2⟩,
        ⟨hn.2.2.1, fun i ↦ Fin.elim0 i, hn.2.2.2.2⟩⟩
  have hyl_tend : Tendsto (fun n ↦ (seq (φ n)).2.1) atTop (nhds y_l_star) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hyh_tend : Tendsto (fun n ↦ (seq (φ n)).2.2) atTop (nhds y_h_star) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  let M_x : Matrix (Fin K ⊕ Fin Nx ⊕ Fin Nx) (Fin Nx) ℝ := Matrix.of fun r i ↦ match r with
    | .inl k' => -G k' i
    | .inr (.inl i') => if i' = i then 1 else 0
    | .inr (.inr i') => if i' = i then 1 else 0
  let rhs_of : (Fin Ny → ℝ) → (Fin Ny → ℝ) → (Fin K ⊕ Fin Nx ⊕ Fin Nx → ℝ) := fun y_l y_h ↦
    Sum.elim (-(k • b)) (Sum.elim (A *ᵥ y_l) (A *ᵥ y_h))
  have hfeas_M_x : ∀ x y_l y_h, LinearProgramming.IsIneqPrimalFeasible M_x (rhs_of y_l y_h) x ↔
      x ∈ firstStageSet G (k • b) ∧ (∀ i, (A *ᵥ y_l) i ≤ x i) ∧
        (∀ i, (A *ᵥ y_h) i ≤ x i) := fun x y_l y_h ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_firstStageSet_iff, Sum.forall, Sum.forall]
    simp [M_x, rhs_of, Matrix.mulVec, dotProduct, neg_le_neg_iff]; tauto
  have hseq_feas_x : ∀ n, LinearProgramming.IsIneqPrimalFeasible M_x
      (rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2) (seq (φ n)).1 := fun n ↦ by
    have hn := mem_singleStageTwoPointFeasible_iff.mp (hseq_mem (φ n))
    exact (hfeas_M_x _ _ _).mpr ⟨hn.1, hn.2.1.2.1, hn.2.2.2.1⟩
  have hrhs_tend : Tendsto (fun n ↦ rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2) atTop
      (nhds (rhs_of y_l_star y_h_star)) := by
    rw [tendsto_pi_nhds]
    rintro (k' | i | i)
    · exact tendsto_const_nhds
    · exact tendsto_dotProduct_const_left (A i) hyl_tend
    · exact tendsto_dotProduct_const_left (A i) hyh_tend
  have hx_feas : ∃ x, LinearProgramming.IsIneqPrimalFeasible M_x (rhs_of y_l_star y_h_star) x :=
    exists_isIneqPrimalFeasible_of_dual_nonpos M_x _ fun w hw0 hMw ↦ le_of_tendsto
      (by rw [dotProduct_comm]; exact tendsto_dotProduct_const_left w hrhs_tend)
      (.of_forall fun n ↦ by
        have hfeas := hseq_feas_x n
        calc w ⬝ᵥ rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2
            = rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2 ⬝ᵥ w := dotProduct_comm _ _
          _ ≤ (M_x *ᵥ (seq (φ n)).1) ⬝ᵥ w := Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_right (hfeas.le_mulVec r) (hw0 r)
          _ = (M_xᵀ *ᵥ w) ⬝ᵥ (seq (φ n)).1 := by
              rw [dotProduct_comm _ w, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ ≤ 0 := Finset.sum_nonpos fun i _ ↦
              mul_nonpos_of_nonpos_of_nonneg (hMw i) (hfeas.nonneg i))
  have hbdd_x : BddBelow ((c ⬝ᵥ ·) ''
      {x | LinearProgramming.IsIneqPrimalFeasible M_x (rhs_of y_l_star y_h_star) x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩
           exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hx.nonneg i)⟩
  obtain ⟨x_star, w_star, hx_star_opt, hw_star_opt, hx_gap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hx_feas hbdd_x
  have hx' := (hfeas_M_x x_star y_l_star y_h_star).mp hx_star_opt.isIneqPrimalFeasible
  have hstar_F : (x_star, y_l_star, y_h_star) ∈ F :=
    ⟨hx'.1, ⟨hy_star_mem.1.1, hx'.2.1, hy_star_mem.1.2.2⟩,
      ⟨hy_star_mem.2.1, hx'.2.2, hy_star_mem.2.2.2⟩⟩
  have hdual_le_cx : ∀ n, rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2 ⬝ᵥ w_star ≤ c ⬝ᵥ (seq (φ n)).1 :=
    fun n ↦ LinearProgramming.ineq_weak_duality (hseq_feas_x n) hw_star_opt.isIneqDualFeasible
  have hdual_tend : Tendsto (fun n ↦ rhs_of (seq (φ n)).2.1 (seq (φ n)).2.2 ⬝ᵥ w_star)
      atTop (nhds (c ⬝ᵥ x_star)) := by
    rw [hx_gap]
    simpa only [dotProduct_comm] using tendsto_dotProduct_const_left w_star hrhs_tend
  let Z_star : DemandVec Nd → ℝ := fun d ↦
    if d = d_h then -(p ⬝ᵥ y_h_star) else -(p ⬝ᵥ y_l_star)
  let Z_seq : ℕ → DemandVec Nd → ℝ := fun n d ↦
    if d = d_h then -(p ⬝ᵥ (seq (φ n)).2.2) else -(p ⬝ᵥ (seq (φ n)).2.1)
  have hZ_tend : Tendsto (fun n ↦ ρ P_M (Z_seq n)) atTop (nhds (ρ P_M Z_star)) := by
    have heps : Tendsto (fun n ↦ max |p ⬝ᵥ (seq (φ n)).2.2 - p ⬝ᵥ y_h_star|
        |p ⬝ᵥ (seq (φ n)).2.1 - p ⬝ᵥ y_l_star|) atTop (nhds 0) := by
      simpa only [sub_self, abs_zero, max_self] using
        ((tendsto_dotProduct_const_left p hyh_tend).sub_const (p ⬝ᵥ y_h_star)).abs.max
          ((tendsto_dotProduct_const_left p hyl_tend).sub_const (p ⬝ᵥ y_l_star)).abs
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) heps)
    · rw [Real.norm_eq_abs]
      refine abs_rho_sub_rho_le_of_ae hρ hP_M (measurable_twoPointVal d_h _ _)
        (memLp_twoPointVal P_M d_h _ _) (measurable_twoPointVal d_h _ _)
        (memLp_twoPointVal P_M d_h _ _) (.of_forall fun d ↦ ?_)
      split_ifs <;> rw [neg_sub_neg, abs_sub_comm] <;>
        [exact le_max_left _ _; exact le_max_right _ _]
  have hf_sub_tend : Tendsto (fun n ↦ f (seq (φ n))) atTop (nhds v_opt) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := v_opt)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
      (fun n ↦ csInf_le hbdd ⟨seq (φ n), hseq_mem (φ n), rfl⟩) (fun n ↦ (hseq_lt (φ n)).le)
  have hf_star_le : f (x_star, y_l_star, y_h_star) ≤ v_opt :=
    le_of_tendsto_of_tendsto
      (by simpa only [f, singleStageTwoPointObj_apply, Z_star] using hdual_tend.add hZ_tend)
      hf_sub_tend (.of_forall fun n ↦ by
        simpa only [f, singleStageTwoPointObj_def, Z_seq] using add_le_add (hdual_le_cx n) le_rfl)
  refine ⟨x_star, hx'.1, fun x' hx'_mem ↦ ?_⟩
  have hstar_le : lowerLevelObj c p A H ρ P_M x_star ≤ v_opt :=
    (lowerLevelObj_le_singleStageTwoPointObj hρ hH hHcol hp hk hs hmu hς hτ0 hτ1
      c (mem_firstStageSet_iff.mp hx'.1).1 hstar_F.2.1 hstar_F.2.2).trans hf_star_le
  obtain ⟨y_l', hy_l', y_h', hy_h', hEq'⟩ := singleStageTwoPointObj_eq_lowerLevelObj_of_opt A hρ
    hH hHcol hp hk hs hmu hς hτ0 hτ1 c (mem_firstStageSet_iff.mp hx'_mem).1
  exact hstar_le.trans (hEq' ▸ csInf_le hbdd ⟨(x', y_l', y_h'), ⟨hx'_mem, hy_l', hy_h'⟩, rfl⟩)

/-- Attainment of the lower-level problem (`eq:x-opt`) under `twoPointMechanism μ ς τ s k`
for nonnegative base budget `b`. -/
theorem exists_isLowerLevelMin_twoPointMechanism
    {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k')
    {μ ς : DemandVec Nd} {τ s k : ℝ}
    (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    ∃ x, IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) x :=
  exists_isLowerLevelMin_twoPointMechanism_of_nonempty hρ hH hHcol hc hp
    hk hs hmu hς hτ0 hτ1 ⟨0, zero_mem_firstStageSet G fun k' ↦ mul_nonneg (by linarith) (hb k')⟩

/-! ### Attainment of `tldrBarVal` (Eq. 13) and truncation erratum counterexample -/

/-- Boundedness below of the TLDR objective in Eq. (13) (`tldrBarVal`). -/
theorem bddBelow_tldrBarVal (c : Fin Nx → ℝ) {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    (hP_supp : P (nonnegDemandSet Nd)ᶜ = 0) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    BddBelow ((fun vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦
      c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))) '' tldrBarFeasible A H x) := by
  refine ⟨lowerLevelObj c p A H ρ P x, ?_⟩
  rintro _ ⟨⟨v, U⟩, hvU, rfl⟩
  rw [lowerLevelObj_def]
  have hae : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd := ae_iff.mpr hP_supp
  have hle : secondStageCost p A H x ≤ᵐ[P] fun d ↦ -(p ⬝ᵥ tldrPolicy v U d) := by
    filter_upwards [hae] with d hd
    exact secondStageCost_le_neg_dotProduct hH hHcol hp
      (tldrPolicy_mem_secondStageFeasible hA hH hvU hd)
  exact add_le_add le_rfl (rho_mono_ae hρ hP (measurable_secondStageCost p A hH hHcol hp hx)
    (memLp_secondStageCost p A hH hHcol hp hx hP hP_supp)
    (measurable_neg_dotProduct_tldrPolicy p v U) (memLp_neg_dotProduct_tldrPolicy p v U hP) hle)

private theorem abs_min_sub_min_le (a b a' b' : ℝ) :
    |min a b - min a' b'| ≤ |a - a'| + |b - b'| := by
  have ha := abs_le.mp (le_refl |a - a'|)
  have hb := abs_le.mp (le_refl |b - b'|)
  have h1 : min a' b' - (|a - a'| + |b - b'|) ≤ min a b :=
    le_min (by linarith [min_le_left a' b']) (by linarith [min_le_right a' b'])
  have h2 : min a b - (|a - a'| + |b - b'|) ≤ min a' b' :=
    le_min (by linarith [min_le_left a b]) (by linarith [min_le_right a b])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem exists_isTldrBarMin_of_ae_le {c : Fin Nx → ℝ} {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    {d_h : DemandVec Nd} (hd_h : d_h ∈ nonnegDemandSet Nd)
    (hP_supp : ∀ᵐ d ∂P, d ∈ nonnegDemandSet Nd ∧ d ≤ d_h)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ vU, IsTldrBarMin c p A H ρ P x vU := by
  let K_tldr : Set ((Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ) :=
    {vU | vU ∈ tldrBarFeasible A H x ∧ ∀ j, vU.1 j ≤ (vU.2 *ᵥ d_h) j}
  obtain ⟨B, _, hB⟩ := exists_bound_of_mulVec_le_identity hH hHcol
  let box_v : Set (Fin Ny → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (∑ m : Fin Nd, B * d_h m)
  let box_U : Set (Matrix (Fin Ny) (Fin Nd) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 B
  have hbox_cpt : IsCompact (box_v ×ˢ box_U) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hcoordU : ∀ j m, Continuous
      (fun vU : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦ vU.2 j m) := fun j m ↦
    (continuous_apply m).comp ((continuous_apply j).comp continuous_snd)
  have hK_closed : IsClosed K_tldr := by
    have hset : K_tldr = (⋂ j, {vU | 0 ≤ vU.1 j}) ∩ (⋂ j, ⋂ m, {vU | 0 ≤ vU.2 j m}) ∩
        (⋂ i, {vU | (A *ᵥ vU.1) i ≤ x i}) ∩
        (⋂ m, ⋂ m', {vU | (H * vU.2) m m' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) m m'}) ∩
        (⋂ j, {vU | vU.1 j ≤ (vU.2 *ᵥ d_h) j}) := by
      ext vU; simp only [K_tldr, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_tldrBarFeasible_iff, tldrFeasible_iff]; tauto
    rw [hset]
    refine ((((isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_apply j).comp continuous_fst)).inter (isClosed_iInter fun j ↦
        isClosed_iInter fun m ↦ isClosed_le continuous_const (hcoordU j m))).inter
      (isClosed_iInter fun i ↦ isClosed_le
        ((continuous_mulVec_coord A i).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun m ↦ isClosed_iInter fun m' ↦ isClosed_le (by
        simpa only [Matrix.mul_apply] using continuous_finset_sum_fun Finset.univ fun j _ ↦
          continuous_const_mul_fun (H m j) (hcoordU j m')) continuous_const)).inter
      (isClosed_iInter fun j ↦ isClosed_le ((continuous_apply j).comp continuous_fst) (by
        simpa only [Matrix.mulVec, dotProduct] using continuous_finset_sum_fun Finset.univ
          fun m _ ↦ continuous_mul_const_fun (d_h m) (hcoordU j m)))
  have hK_sub : K_tldr ⊆ box_v ×ˢ box_U := by
    rintro ⟨v, U⟩ ⟨hvU, hv_le⟩
    have hU_le : ∀ j m, U j m ≤ B := fun j m ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hvU.U_nonneg j m)] using
        (PiLp.norm_apply_le (WithLp.toLp 2 (U j)) m).trans (hB U hvU.2.1 hvU.2.2.2 j)
    refine ⟨fun j _ ↦ ⟨hvU.v_nonneg j, (hv_le j).trans ?_⟩,
      fun j _ m _ ↦ ⟨hvU.U_nonneg j m, hU_le j m⟩⟩
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hU_le j m) ((mem_nonnegDemandSet_iff.mp hd_h) m)
  have hK_cpt : IsCompact K_tldr := hbox_cpt.of_isClosed_subset hK_closed hK_sub
  have hK_ne : K_tldr.Nonempty := ⟨(0, 0), zero_mem_tldrBarFeasible A H hx, fun _ ↦ by simp⟩
  let φ : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ → ℝ := fun vU ↦
    c ⬝ᵥ x + ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro vU
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let D : ℝ := ∑ j : Fin Ny, p j * (1 + ∑ m : Fin Nd, d_h m)
    have hD_pos : 0 < D + 1 := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (hp j) (add_nonneg zero_le_one (Finset.sum_nonneg fun m _ ↦
        (mem_nonnegDemandSet_iff.mp hd_h) m))) one_pos
    let δ : ℝ := ε / (D + 1)
    have hδ_pos : 0 < δ := div_pos hε hD_pos
    have hball_v : ∀ j, ∀ᶠ z in 𝓝 vU, |z.1 j - vU.1 j| < δ := fun j ↦ by
      have hc : ContinuousAt
          (fun z : (Fin Ny → ℝ) × Matrix (Fin Ny) (Fin Nd) ℝ ↦ z.1 j) vU :=
        ((continuous_apply j).comp continuous_fst).continuousAt
      simpa only [Real.dist_eq] using hc.tendsto.eventually (Metric.ball_mem_nhds _ hδ_pos)
    have hball_U : ∀ j m, ∀ᶠ z in 𝓝 vU, |z.2 j m - vU.2 j m| < δ := fun j m ↦ by
      simpa only [Real.dist_eq] using
        (hcoordU j m).continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hδ_pos)
    filter_upwards [Filter.eventually_all.mpr hball_v,
      Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr (hball_U j)] with vU' hv hU
    have hae_diff : ∀ᵐ d ∂P,
        |-(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d) - (-(p ⬝ᵥ tldrPolicy vU.1 vU.2 d))| ≤ D * δ := by
      filter_upwards [hP_supp] with d ⟨hd_nn, hd_le⟩
      rw [neg_sub_neg, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      dsimp only [D]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp j), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp j)
      have hU_diff : |(vU'.2 *ᵥ d) j - (vU.2 *ᵥ d) j| ≤ δ * ∑ m : Fin Nd, d_h m := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg ((mem_nonnegDemandSet_iff.mp hd_nn) m)]
        exact mul_le_mul (hU j m).le (hd_le m) ((mem_nonnegDemandSet_iff.mp hd_nn) m) hδ_pos.le
      rw [abs_sub_comm]; simp only [tldrPolicy_apply]
      exact (abs_min_sub_min_le (vU'.1 j) ((vU'.2 *ᵥ d) j) (vU.1 j) ((vU.2 *ᵥ d) j)).trans
        (by linarith [add_le_add (hv j).le hU_diff])
    have hrho_diff := abs_rho_sub_rho_le_of_ae hρ hP
      (measurable_neg_dotProduct_tldrPolicy p vU'.1 vU'.2)
      (memLp_neg_dotProduct_tldrPolicy p vU'.1 vU'.2 hP)
      (measurable_neg_dotProduct_tldrPolicy p vU.1 vU.2)
      (memLp_neg_dotProduct_tldrPolicy p vU.1 vU.2 hP) hae_diff
    rw [Real.dist_eq, show φ vU' - φ vU = ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU'.1 vU'.2 d)) -
      ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy vU.1 vU.2 d)) by simp only [φ]; ring]
    exact hrho_diff.trans_lt (by
      rw [show D * δ = (D / (D + 1)) * ε by dsimp only [δ]; ring]
      exact (mul_lt_mul_of_pos_right ((div_lt_one hD_pos).mpr (lt_add_one D)) hε).trans_eq
        (one_mul ε))
  obtain ⟨vU_star, hvU_star_K, hvU_star_min⟩ := hK_cpt.exists_isMinOn hK_ne hφ_cont.continuousOn
  refine ⟨vU_star, hvU_star_K.1, fun ⟨v, U⟩ hvU ↦ ?_⟩
  let v' : Fin Ny → ℝ := fun j ↦ min (v j) ((U *ᵥ d_h) j)
  have htrunc := tldrBar_trunc_eq_high c hp hA H hρ (amb := {P})
    (fun Q hQ ↦ (Set.mem_singleton_iff.mp hQ) ▸ ⟨hP, ae_iff.mp (hP_supp.mono fun _ hd ↦ hd.1)⟩)
    hvU hd_h
  dsimp only at htrunc
  have hrho_eq : ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U d)) =
      ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) :=
    rho_congr_ae hρ hP (measurable_neg_dotProduct_tldrPolicy p v' U)
      (memLp_neg_dotProduct_tldrPolicy p v' U hP) (measurable_neg_dotProduct_tldrPolicy p v U)
      (memLp_neg_dotProduct_tldrPolicy p v U hP)
      (hP_supp.mono fun d ⟨hd_nn, hd_le⟩ ↦ congrArg (fun z ↦ -(p ⬝ᵥ z))
        (htrunc.2.2.1 d hd_nn hd_le))
  have hle : φ vU_star ≤ φ (v', U) := hvU_star_min ⟨htrunc.1, htrunc.2.1⟩
  simpa only [φ, hrho_eq] using hle

/-- Attainment of the TLDR problem `tldrBarVal` (Eq. 13) under `twoPointMechanism μ ς τ s k`. -/
theorem exists_isTldrBarMin_twoPointMechanism (c : Fin Nx → ℝ) {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ ς : DemandVec Nd} {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ tauMax μ ς) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ vU, IsTldrBarMin c p A H ρ (twoPointMechanism μ ς τ s k) x vU := by
  let d_h := twoPointHighLoc μ ς τ s k
  have hd_h : d_h ∈ nonnegDemandSet Nd :=
    twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς
  have hd_l : twoPointLowLoc μ ς τ s k ∈ nonnegDemandSet Nd :=
    twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1
  have hd_le : twoPointLowLoc μ ς τ s k ≤ d_h :=
    twoPointLowLoc_le_twoPointHighLoc (zero_le_one.trans hk) hς
  exact exists_isTldrBarMin_of_ae_le hA hH hHcol hp hρ
    (isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k) hd_h
    ((ae_twoPointMechanism_mem hτ0 hτ1).mono fun d hd ↦
      hd.elim (fun h ↦ h ▸ ⟨hd_h, le_rfl⟩) (fun h ↦ h ▸ ⟨hd_l, hd_le⟩)) hx

/-- Attainment of the TLDR problem `tldrBarVal` (Eq. 13) under a Dirac demand `Measure.dirac d₀`.
-/
theorem exists_isTldrBarMin_dirac (c : Fin Nx → ℝ) {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {d₀ : DemandVec Nd} (hd₀ : d₀ ∈ nonnegDemandSet Nd)
    {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ vU, IsTldrBarMin c p A H ρ (Measure.dirac d₀) x vU := by
  have h := exists_isTldrBarMin_twoPointMechanism c hA hH hHcol hp hρ
    (μ := d₀) (ς := 0) (τ := 0) (s := 1) (k := 1)
    le_rfl ⟨le_rfl, one_lt_two⟩ hd₀ (fun _ ↦ le_rfl) le_rfl (tauMax_nonneg d₀ 0) hx
  simpa only [twoPointMechanism_zero_eq_dirac d₀ 0 0 1 1 (Or.inl rfl), one_smul] using h

private theorem tauMax_eq_of_exists_pos {Nd : ℕ} {μ ς : DemandVec Nd}
    (h : ∃ i : Fin Nd, 0 < ς i) {γ : ℝ} (hγ : ∀ hS,
      (Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS (fun i ↦ μ i / ς i) = γ) :
    tauMax μ ς = γ ^ 2 / (1 + γ ^ 2) := by
  have hdef : tauMax μ ς = @dite ℝ (∃ i : Fin Nd, 0 < ς i) (Classical.propDecidable _)
      (fun h' ↦
        have hS : (Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).Nonempty :=
          let ⟨i, hi⟩ := h'; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        ((Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS (fun i ↦ μ i / ς i)) ^ 2 /
          (1 + ((Finset.univ.filter (fun i : Fin Nd ↦ 0 < ς i)).inf' hS
            (fun i ↦ μ i / ς i)) ^ 2)) (fun _ ↦ 1) := rfl
  rw [hdef, dite_eq_left h]; dsimp only; rw [hγ]

/-- Counterexample for the proof-step erratum in Section 4 (`main.tex:900, 1350`): an optimal TLDR
`(v, U)` for `tldrBarVal` need not satisfy `v ≤ U *ᵥ d_h`, and replacing `v` by `U *ᵥ d_h` can
violate first-stage capacity `A (U d_h) ≤ x`. -/
theorem tldrBar_optimal_not_forced_le_high_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : Fin 2 → ℝ := ![1, 3]
    let p : Fin 2 → ℝ := ![0, 1]
    let c : Fin 2 → ℝ := 0
    let μ : DemandVec 2 := WithLp.toLp 2 ![1, 1]
    let ς : DemandVec 2 := WithLp.toLp 2 ![1, 1]
    let τ : ℝ := 1 / 2
    let v : Fin 2 → ℝ := ![0, 3]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    τ ∈ Set.Icc (0 : ℝ) (tauMax μ ς) ∧
      IsTldrBarMin c p A H expectationRisk (twoPointMechanism μ ς τ 1 1) x (v, U) ∧
      (U *ᵥ twoPointHighLoc μ ς τ 1 1) 1 < v 1 ∧
      ¬ tldrFeasible A H x (U *ᵥ twoPointHighLoc μ ς τ 1 1) U := by
  intro A H x p c μ ς τ v U
  have hς_ne : ς ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z : DemandVec 2 ↦ z 0) h0; norm_num [ς] at h0'
  have hne : ¬(τ = 0 ∨ ς = 0) := not_or.mpr ⟨by norm_num [τ], hς_ne⟩
  have htau : tauMax μ ς = 1 / 2 := by
    rw [tauMax_eq_of_exists_pos ⟨0, by norm_num [ς]⟩ (γ := 1) fun hS ↦ le_antisymm
      ((Finset.inf'_le (fun i ↦ μ i / ς i) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ 0, by norm_num [ς]⟩)).trans_eq (by norm_num [μ, ς]))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [μ, ς])]
    norm_num
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) (tauMax μ ς) := ⟨by norm_num [τ], by rw [htau]⟩
  have hd_h : twoPointHighLoc μ ς τ 1 1 = WithLp.toLp 2 ![2, 2] := by
    rw [twoPointHighLoc_def, ite_eq_right hne]; ext i; fin_cases i <;> norm_num [τ, μ, ς]
  have hd_l : twoPointLowLoc μ ς τ 1 1 = WithLp.toLp 2 ![0, 0] := by
    rw [twoPointLowLoc_def, ite_eq_right hne]; ext i; fin_cases i <;> norm_num [τ, μ, ς]
  have hP_eq : twoPointMechanism μ ς τ 1 1 = ProbabilityTheory.bernoulliMeasure
      (twoPointHighLoc μ ς τ 1 1) (twoPointLowLoc μ ς τ 1 1) ⟨1 / 2, by norm_num, by norm_num⟩ :=
    twoPointMechanism_eq_bernoulli μ ς 1 1 ⟨by norm_num, by norm_num⟩ (by norm_num) hς_ne
  have hvU_feas : (v, U) ∈ tldrBarFeasible A H x :=
    ⟨fun j ↦ by fin_cases j <;> norm_num [v],
      fun j m ↦ by fin_cases j <;> fin_cases m <;> simp [U],
      fun i ↦ by fin_cases i <;> simp [A, v, x],
      fun m m' ↦ by fin_cases m <;> fin_cases m' <;> simp [H, U]⟩
  have hobj_val : c ⬝ᵥ x + expectationRisk (twoPointMechanism μ ς τ 1 1)
      (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) = -1 := by
    rw [hP_eq, expectationRisk_def, integral_bernoulliMeasure _ _ _
      (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)), hd_h, hd_l]
    simp only [c, zero_add, tldrPolicy_apply, Matrix.one_mulVec, U, p, v, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, min_self,
      smul_eq_mul]; norm_num
  have hmin : IsTldrBarMin c p A H expectationRisk (twoPointMechanism μ ς τ 1 1) x (v, U) := by
    refine ⟨hvU_feas, fun ⟨v', U'⟩ hv'U' ↦ ?_⟩
    rw [hobj_val, hP_eq, expectationRisk_def, integral_bernoulliMeasure _ _ _
      (fun d ↦ -(p ⬝ᵥ tldrPolicy v' U' d)), hd_h, hd_l]
    have hU'10 : U' 1 0 ≤ 0 := by simpa [H, Matrix.mul_apply] using hv'U'.H_mul_U_le 1 0
    have hU'11 : U' 1 1 ≤ 1 := by simpa [H, Matrix.mul_apply] using hv'U'.H_mul_U_le 1 1
    have hp_h : -(p ⬝ᵥ tldrPolicy v' U' (WithLp.toLp 2 ![2, 2])) ≥ -2 := by
      have hUh_le : (U' *ᵥ (WithLp.toLp 2 ![2, 2] : DemandVec 2)) 1 ≤ 2 := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; linarith [hv'U'.U_nonneg 1 0, hv'U'.U_nonneg 1 1]
      simp only [p, tldrPolicy_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      linarith [min_le_right (v' 1) ((U' *ᵥ (WithLp.toLp 2 ![2, 2] : DemandVec 2)) 1)]
    have hp_l : -(p ⬝ᵥ tldrPolicy v' U' (WithLp.toLp 2 ![0, 0])) ≥ 0 := by
      simp only [p, tldrPolicy_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, mul_zero, add_zero,
        zero_add]
      linarith [min_le_right (v' 1) (0 : ℝ)]
    simp only [c, zero_dotProduct, zero_add, smul_eq_mul]; linarith
  have hgt : (U *ᵥ twoPointHighLoc μ ς τ 1 1) 1 < v 1 := by
    rw [hd_h]; simp only [U, Matrix.one_mulVec, Matrix.cons_val_one, v]; norm_num
  have hnot_feas : ¬ tldrFeasible A H x (U *ᵥ twoPointHighLoc μ ς τ 1 1) U := fun hfeas ↦ by
    have h0 := hfeas.mulVec_v_le 0
    rw [hd_h] at h0; simp only [A, U, Matrix.one_mulVec, Matrix.cons_val_zero, x] at h0
    norm_num at h0
  exact ⟨hτ_mem, hmin, hgt, hnot_feas⟩

/-! ### Proposition 4: Value upper bound (`prop:value-upper-bound`) -/

/-- Canonical TLDR slope matrix lifting a second-stage solution
`y_bar ∈ secondStageFeasible A H x d` when every column of `H` has a unique nonzero entry. -/
noncomputable def tldrLiftMatrix (H : Matrix (Fin Nd) (Fin Ny) ℝ) (y_bar : Fin Ny → ℝ)
    (d : DemandVec Nd) : Matrix (Fin Ny) (Fin Nd) ℝ :=
  Matrix.of fun j i ↦ if 0 < H i j ∧ 0 < d i then y_bar j / d i else 0

theorem tldrLiftMatrix_def (H : Matrix (Fin Nd) (Fin Ny) ℝ) (y_bar : Fin Ny → ℝ)
    (d : DemandVec Nd) :
    tldrLiftMatrix H y_bar d =
      Matrix.of fun j i ↦ if 0 < H i j ∧ 0 < d i then y_bar j / d i else 0 := rfl

@[simp, grind =]
theorem tldrLiftMatrix_apply (H : Matrix (Fin Nd) (Fin Ny) ℝ) (y_bar : Fin Ny → ℝ)
    (d : DemandVec Nd) (j : Fin Ny) (i : Fin Nd) :
    tldrLiftMatrix H y_bar d j i = if 0 < H i j ∧ 0 < d i then y_bar j / d i else 0 := rfl

theorem tldrLiftMatrix_nonneg {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    {y_bar : Fin Ny → ℝ} (hy : ∀ j, 0 ≤ y_bar j) {d : DemandVec Nd}
    (j : Fin Ny) (i : Fin Nd) : 0 ≤ tldrLiftMatrix H y_bar d j i := by
  rw [tldrLiftMatrix_apply]
  split_ifs with h
  · exact div_nonneg (hy j) h.2.le
  · exact le_rfl

theorem tldrLiftMatrix_H_mul_le {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j)
    (hH_uniq : HasUniqueNonzeroPerCol H) {x : Fin Nx → ℝ} {d : DemandVec Nd}
    {y_bar : Fin Ny → ℝ} (hy : y_bar ∈ secondStageFeasible A H x d) (m m' : Fin Nd) :
    (H * tldrLiftMatrix H y_bar d) m m' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) m m' := by
  rw [mem_secondStageFeasible_iff] at hy
  rw [Matrix.mul_apply]
  by_cases hmm : m = m'
  · subst hmm; rw [Matrix.one_apply_eq]
    by_cases hdm : 0 < d m
    · have hterm : ∀ j, H m j * tldrLiftMatrix H y_bar d j m = (H m j * y_bar j) / d m :=
        fun j ↦ by
          rw [tldrLiftMatrix_apply]; split_ifs with h
          · rw [mul_div_assoc']
          · have hHm0 : H m j = 0 := by
              by_contra hne; exact h ⟨lt_of_le_of_ne (hH m j) (Ne.symm hne), hdm⟩
            rw [hHm0, zero_mul, zero_mul, zero_div]
      simp_rw [hterm, ← Finset.sum_div]
      exact (div_le_one hdm).mpr (hy.2.2 m)
    · exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [tldrLiftMatrix_apply]
        split_ifs with h <;> [exact absurd h.2 hdm; rw [mul_zero]]).le.trans zero_le_one
  · rw [Matrix.one_apply_ne hmm]
    refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hHm : H m j = 0
    · rw [hHm, zero_mul]
    · have hHm' : H m' j = 0 :=
        hH_uniq.apply_ne_colIdx fun h ↦ hmm ((hH_uniq.eq_colIdx_of_ne_zero hHm).trans h.symm)
      rw [tldrLiftMatrix_apply]; split_ifs with h <;> [exact absurd hHm' h.1.ne'; rw [mul_zero]]

theorem tldrLiftMatrix_mulVec {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j)
    (hH_uniq : HasUniqueNonzeroPerCol H) {x : Fin Nx → ℝ}
    {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd)
    {y_bar : Fin Ny → ℝ} (hy : y_bar ∈ secondStageFeasible A H x d) :
    tldrLiftMatrix H y_bar d *ᵥ d = y_bar := by
  rw [mem_secondStageFeasible_iff] at hy
  ext j
  let i₀ := hH_uniq.colIdx j
  have hi₀_pos : 0 < H i₀ j := hH_uniq.colVal_pos hH j
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ i, tldrLiftMatrix H y_bar d j i * d i = tldrLiftMatrix H y_bar d j i₀ * d i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ by
      rw [tldrLiftMatrix_apply]; split_ifs with h
      · exact absurd (hH_uniq.apply_ne_colIdx hii₀) h.1.ne'
      · rw [zero_mul]) (fun h ↦ absurd (Finset.mem_univ i₀) h)
  rw [hsum, tldrLiftMatrix_apply]
  split_ifs with h
  · exact div_mul_cancel₀ _ h.2.ne'
  · have hdi₀ : d i₀ = 0 := by
      by_contra hne
      exact h ⟨hi₀_pos, lt_of_le_of_ne ((mem_nonnegDemandSet_iff.mp hd) i₀) (Ne.symm hne)⟩
    rw [hdi₀, mul_zero]
    have hterm : H i₀ j * y_bar j ≤ (H *ᵥ y_bar) i₀ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hH i₀ j') (hy.1 j')) (Finset.mem_univ j)
    have hyj0 := nonpos_of_mul_nonpos_right (hterm.trans ((hy.2.2 i₀).trans_eq hdi₀)) hi₀_pos
    exact (le_antisymm hyj0 (hy.1 j)).symm

theorem tldrLiftMatrix_tldrFeasible {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j)
    (hH_uniq : HasUniqueNonzeroPerCol H) {x : Fin Nx → ℝ} {d : DemandVec Nd}
    {y_bar : Fin Ny → ℝ} (hy : y_bar ∈ secondStageFeasible A H x d) :
    tldrFeasible A H x y_bar (tldrLiftMatrix H y_bar d) :=
  ⟨hy.1, fun j i ↦ tldrLiftMatrix_nonneg hy.1 j i, hy.2.1, tldrLiftMatrix_H_mul_le hH hH_uniq hy⟩

theorem tldrPolicy_tldrLiftMatrix_eq {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j)
    (hH_uniq : HasUniqueNonzeroPerCol H) {x : Fin Nx → ℝ}
    {d : DemandVec Nd} (hd : d ∈ nonnegDemandSet Nd)
    {y_bar : Fin Ny → ℝ} (hy : y_bar ∈ secondStageFeasible A H x d) :
    tldrPolicy y_bar (tldrLiftMatrix H y_bar d) d = y_bar := by
  ext j; rw [tldrPolicy_apply, tldrLiftMatrix_mulVec hH hH_uniq hd hy, min_self]

/-- Proposition 4(i) (`prop:value-upper-bound`): under the expectation mechanism `δ_{kμ}`,
`V̄₀(b^(k), θ^(k)) = V₀(b^(k), θ^(k))`. -/
theorem tldrBarVal_dirac_eq_expectationLPVal {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hH_uniq : HasUniqueNonzeroPerCol H)
    (hp : ∀ j, 0 ≤ p j) {μ : DemandVec Nd} (hmu : μ ∈ nonnegDemandSet Nd)
    {k : ℝ} (hk : 0 ≤ k) {x₀ : Fin Nx → ℝ} {y₀ : Fin Ny → ℝ}
    (hmin : IsExpectationLPMin G (k • b) c p A H (k • μ) (x₀, y₀)) :
    tldrBarVal c p A H ρ (Measure.dirac (k • μ)) x₀ =
      expectationLPVal G (k • b) c p A H (k • μ) := by
  have hkμ : k • μ ∈ nonnegDemandSet Nd := smul_mem_nonnegDemandSet hmu hk
  have hx₀_feas : x₀ ∈ firstStageSet G (k • b) := hmin.mem_feasible.1
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := (mem_firstStageSet_iff.mp hx₀_feas).1
  have hy₀_feas : y₀ ∈ secondStageFeasible A H x₀ (k • μ) :=
    (mem_expectationLPFeasible_iff_secondStage.mp hmin.mem_feasible).2
  have hP₀_supp : (Measure.dirac (k • μ)) (nonnegDemandSet Nd)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_nonnegDemandSet Nd).compl]; simp [hkμ]
  have hbdd := bddBelow_tldrBarVal c hA hH hH_uniq.hasNoZeroCol hp hρ
    (isFiniteSecondMomentProb_dirac (k • μ)) hP₀_supp hx₀_nn
  refine le_antisymm ?_ ?_
  · let U₀ := tldrLiftMatrix H y₀ (k • μ)
    have hle := tldrBarVal_le hbdd (show (y₀, U₀) ∈ tldrBarFeasible A H x₀ from
      tldrLiftMatrix_tldrFeasible hH hH_uniq hy₀_feas)
    rw [rho_dirac hρ (k • μ) (measurable_neg_dotProduct_tldrPolicy p y₀ U₀),
      tldrPolicy_tldrLiftMatrix_eq hH hH_uniq hkμ hy₀_feas, ← sub_eq_add_neg,
      hmin.obj_eq_val] at hle
    exact hle
  · rw [tldrBarVal_def]
    refine le_csInf (Set.Nonempty.image _ ⟨(0, 0), zero_mem_tldrBarFeasible A H hx₀_nn⟩) ?_
    rintro _ ⟨⟨v, U⟩, hvU, rfl⟩
    dsimp only
    rw [rho_dirac hρ (k • μ) (measurable_neg_dotProduct_tldrPolicy p v U),
      ← sub_eq_add_neg, ← hmin.obj_eq_val]
    exact hmin.le_obj ((mem_expectationLPFeasible_iff_secondStage (xy := (x₀, _))).mpr
      ⟨hx₀_feas, tldrPolicy_mem_secondStageFeasible hA hH hvU hkμ⟩)

/-- Reusable term (I) estimate of Proposition 4(ii): for any nonnegative `x_k`,
`V̄_{ς,τ}(x_k) - lowerLevelObj(x_k) ≤ (√((1-τ)/τ) + √(τ/(1-τ))) k^{s/2} pᵀ Ū ς`. -/
theorem tldrBarVal_sub_lowerLevel_twoPoint_le (c : Fin Nx → ℝ) {p : Fin Ny → ℝ}
    {A : Matrix (Fin Nx) (Fin Ny) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j)
    (hH_uniq : HasUniqueNonzeroPerCol H)
    (hp : ∀ j, 0 ≤ p j) {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ ς : DemandVec Nd} {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hς_ne : ς ≠ 0)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ tauMax μ ς) {x_k : Fin Nx → ℝ} (hx_k : ∀ i, 0 ≤ x_k i) :
    ∃ U_bar : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j i, 0 ≤ U_bar j i) ∧
      (∀ m m', (H * U_bar) m m' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) m m') ∧
      tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x_k -
          lowerLevelObj c p A H ρ (twoPointMechanism μ ς τ s k) x_k ≤
        (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) *
          k ^ (s / 2) * (p ⬝ᵥ (U_bar *ᵥ ς)) := by
  let P_M := twoPointMechanism μ ς τ s k
  let d_l := twoPointLowLoc μ ς τ s k
  let d_h := twoPointHighLoc μ ς τ s k
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have hP_M_supp := twoPointMechanism_support_null hk hs hmu hς hτ0.le hτ1
  have hd_h : d_h ∈ nonnegDemandSet Nd :=
    twoPointHighLoc_mem_nonnegDemandSet (zero_le_one.trans hk) hmu hς
  have hd_le : d_l ≤ d_h := twoPointLowLoc_le_twoPointHighLoc (zero_le_one.trans hk) hς
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0.le, hτ1.trans (tauMax_le_one μ ς)⟩
  have hP_eq := twoPointMechanism_eq_bernoulli μ ς s k hτ_mem hτ0.ne' hς_ne
  obtain ⟨y_bar, hy_bar, hy_bar_eq⟩ :=
    exists_secondStageOpt A hH hH_uniq.hasNoZeroCol hp hx_k hd_h
  let U_bar := tldrLiftMatrix H y_bar d_h
  have hfeas : tldrFeasible A H x_k y_bar U_bar := tldrLiftMatrix_tldrFeasible hH hH_uniq hy_bar
  have hU_dh : U_bar *ᵥ d_h = y_bar := tldrLiftMatrix_mulVec hH hH_uniq hd_h hy_bar
  have hv_le := tldrBarVal_le
    (bddBelow_tldrBarVal c hA hH hH_uniq.hasNoZeroCol hp hρ hP_M hP_M_supp hx_k)
    (show (y_bar, U_bar) ∈ tldrBarFeasible A H x_k from hfeas)
  have hUdl_le_dh : ∀ j, (U_bar *ᵥ d_l) j ≤ (U_bar *ᵥ d_h) j := fun j ↦ by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hd_le m) (hfeas.U_nonneg j m)
  have hpol_dh : -(p ⬝ᵥ tldrPolicy y_bar U_bar d_h) ≤ -(p ⬝ᵥ (U_bar *ᵥ d_l)) := by
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    rw [tldrPolicy_apply, hU_dh, min_self, ← hU_dh]; exact hUdl_le_dh j
  have hpol_dl : -(p ⬝ᵥ tldrPolicy y_bar U_bar d_l) ≤ -(p ⬝ᵥ (U_bar *ᵥ d_l)) := by
    rw [neg_le_neg_iff, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
    rw [tldrPolicy_apply]; exact le_min ((hUdl_le_dh j).trans_eq (congrFun hU_dh j)) le_rfl
  have hrho_tldr_le :
      ρ P_M (fun d ↦ -(p ⬝ᵥ tldrPolicy y_bar U_bar d)) ≤ -(p ⬝ᵥ (U_bar *ᵥ d_l)) := by
    dsimp only [P_M]; rw [hP_eq]
    exact rho_bernoulliMeasure_le_const hρ d_h d_l ⟨τ, hτ_mem.1, hτ_mem.2⟩
      (measurable_neg_dotProduct_tldrPolicy p y_bar U_bar) hpol_dh hpol_dl
  have hcost_dl : -(p ⬝ᵥ y_bar) ≤ secondStageCost p A H x_k d_l := by
    rw [hy_bar_eq, secondStageCost_def]
    refine le_csInf (Set.Nonempty.image _ ⟨0, zero_mem_secondStageFeasible A H hx_k
      (twoPointLowLoc_mem_nonnegDemandSet hk hs hmu hς hτ1)⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact secondStageCost_le_neg_dotProduct hH hH_uniq.hasNoZeroCol hp
      ⟨hy.1, hy.2.1, fun m ↦ (hy.2.2 m).trans (hd_le m)⟩
  have hle_rho_cost : -(p ⬝ᵥ y_bar) ≤ ρ P_M (secondStageCost p A H x_k) := by
    dsimp only [P_M]; rw [hP_eq]
    exact const_le_rho_bernoulliMeasure hρ d_h d_l ⟨τ, hτ_mem.1, hτ_mem.2⟩
      (measurable_secondStageCost p A hH hH_uniq.hasNoZeroCol hp hx_k) hy_bar_eq.le hcost_dl
  have hne_zero : ¬(τ = 0 ∨ ς = 0) := not_or.mpr ⟨hτ0.ne', hς_ne⟩
  have hdh_sub_dl : p ⬝ᵥ (U_bar *ᵥ d_h) - p ⬝ᵥ (U_bar *ᵥ d_l) =
      (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) *
        k ^ (s / 2) * (p ⬝ᵥ (U_bar *ᵥ ς)) := by
    have hdiff : (U_bar *ᵥ d_h) - (U_bar *ᵥ d_l) =
        ((Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2)) • (U_bar *ᵥ ς) := by
      ext j
      simp only [d_h, d_l, twoPointHighLoc_def, twoPointLowLoc_def, ite_eq_right hne_zero,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← dotProduct_sub, hdiff, dotProduct_smul, smul_eq_mul]
  refine ⟨U_bar, hfeas.U_nonneg, hfeas.H_mul_U_le, ?_⟩
  rw [lowerLevelObj_def]; rw [← hU_dh] at hle_rho_cost
  dsimp only at hv_le; linarith

private theorem bddAbove_tldrCost_moment {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ' σ' : DemandVec Nd} {v : Fin Ny → ℝ} {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hv : ∀ j, 0 ≤ v j) (hU : ∀ j m, 0 ≤ U j m) :
    BddAbove ((fun P ↦ ρ P (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d))) ''
      momentAmbiguitySet μ' σ') := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, hP_mem, rfl⟩
  have hP := momentAmbiguitySet.isFiniteSecondMomentProb hP_mem
  have hle0 : (fun d ↦ -(p ⬝ᵥ tldrPolicy v U d)) ≤ᵐ[P] 0 :=
    (momentAmbiguitySet.ae_mem_nonnegDemandSet hP_mem).mono fun d hd ↦ by
      rw [Pi.zero_apply, neg_nonpos, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (tldrPolicy_nonneg hv hU hd j)
  exact (rho_mono_ae hρ hP (measurable_neg_dotProduct_tldrPolicy p v U)
    (memLp_neg_dotProduct_tldrPolicy p v U hP) measurable_zero MemLp.zero hle0).trans_eq
    (rho_zero hρ hP)

/-- Proposition 4(ii) (`prop:value-upper-bound`): for `ς ≠ 0` and `τ ∈ (0, τ_max]`,
`V̄_{ς,τ}(b^(k), θ^(k)) - V₀(b^(k), θ^(k))` is bounded by the two-term sublinear expression. -/
theorem tldrBarVal_sub_expectationLPVal_le {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hH_uniq : HasUniqueNonzeroPerCol H)
    (hp : ∀ j, 0 ≤ p j) {μ σ ς : DemandVec Nd}
    (hmu : μ ∈ nonnegDemandSet Nd) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    {τ s k : ℝ} (hk : 1 ≤ k) (hs : s ∈ Set.Ico (1 : ℝ) 2)
    (hς_ne : ς ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ tauMax μ ς)
    {x_k x₀ : Fin Nx → ℝ} {y₀ v₀ : Fin Ny → ℝ} {U₀ : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hx_k : IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) x_k)
    (hxy₀ : IsExpectationLPMin G (k • b) c p A H (k • μ) (x₀, y₀))
    (hvU₀ : IsTldrBarMin c p A H ρ (Measure.dirac (k • μ)) x₀ (v₀, U₀)) :
    ∃ U_bar : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j i, 0 ≤ U_bar j i) ∧
      (∀ m m', (H * U_bar) m m' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) m m') ∧
      tldrBarVal c p A H ρ (twoPointMechanism μ ς τ s k) x_k -
          expectationLPVal G (k • b) c p A H (k • μ) ≤
        (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U₀ *ᵥ σ)) +
          (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) *
            k ^ (s / 2) * (p ⬝ᵥ (U_bar *ᵥ ς)) := by
  let P_M := twoPointMechanism μ ς τ s k
  let amb := momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)
  have hP_M := isFiniteSecondMomentProb_twoPointMechanism μ ς τ s k
  have hP_M_mem := twoPointMechanism_mem_momentAmbiguitySet hk hs hmu hς hςσ hτ0.le hτ1
  have hP_M_supp := twoPointMechanism_support_null hk hs hmu hς hτ0.le hτ1
  have hx₀_feas := hxy₀.mem_feasible.1
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := (mem_firstStageSet_iff.mp hx₀_feas).1
  obtain ⟨U_bar, hU_nn, hHU_le, hterm1⟩ := tldrBarVal_sub_lowerLevel_twoPoint_le c hA hH
    hH_uniq hp hρ hk hs hmu hς hς_ne hτ0 hτ1 (mem_firstStageSet_iff.mp hx_k.mem_firstStageSet).1
  have hlower_le := hx_k.le_obj hx₀_feas
  have hbdd_tldr := bddAbove_tldrCost_moment hp hρ hvU₀.mem_feasible.v_nonneg
    hvU₀.mem_feasible.U_nonneg (μ' := k • μ) (σ' := (k ^ (s / 2)) • σ)
  have hlower_x₀_le : lowerLevelObj c p A H ρ P_M x₀ ≤ tldrCost c p ρ amb v₀ U₀ x₀ := by
    rw [lowerLevelObj_def, tldrCost_def]
    have hle : secondStageCost p A H x₀ ≤ᵐ[P_M] fun d ↦ -(p ⬝ᵥ tldrPolicy v₀ U₀ d) :=
      (ae_iff.mpr hP_M_supp).mono fun d hd ↦ secondStageCost_le_neg_dotProduct hH
        hH_uniq.hasNoZeroCol hp (tldrPolicy_mem_secondStageFeasible hA hH hvU₀.mem_feasible hd)
    exact add_le_add le_rfl ((rho_mono_ae hρ hP_M
      (measurable_secondStageCost p A hH hH_uniq.hasNoZeroCol hp hx₀_nn)
      (memLp_secondStageCost p A hH hH_uniq.hasNoZeroCol hp hx₀_nn hP_M hP_M_supp)
      (measurable_neg_dotProduct_tldrPolicy p v₀ U₀)
      (memLp_neg_dotProduct_tldrPolicy p v₀ U₀ hP_M) hle).trans
        (le_csSup hbdd_tldr ⟨P_M, hP_M_mem, rfl⟩))
  have hvU₀' : IsTldrBarMin c p A H ρ (twoPointMechanism μ 0 0 s k) x₀ (v₀, U₀) := by
    simpa only [twoPointMechanism_zero_eq_dirac μ 0 0 s k (Or.inl rfl)] using hvU₀
  have hterm2 := tldrCost_sub_tldrBarVal_le_moment_zero hρ hA hp (zero_le_one.trans hk) hmu
    (fun i ↦ (hς i).trans (hςσ i)) (Or.inl rfl) hvU₀'
  simp only [twoPointMechanism_zero_eq_dirac μ 0 0 s k (Or.inl rfl)] at hterm2
  exact ⟨U_bar, hU_nn, hHU_le, by
    linarith [tldrBarVal_dirac_eq_expectationLPVal hρ hA hH hH_uniq hp hmu
      (zero_le_one.trans hk) hxy₀]⟩

/-! ### Theorem 1 (`thm:opt`, `main.tex:298-303`) & Non-Vacuity Witness -/

/-- Uniform bound on `p ⬝ᵥ (U *ᵥ σ)` over all `U ≥ 0` satisfying `H * U ≤ I`, using
`exists_bound_of_mulVec_le_identity`. -/
theorem exists_bound_dotProduct_mulVec_of_H_mul_le (p : Fin Ny → ℝ) (hp : ∀ j, 0 ≤ p j)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    {σ : DemandVec Nd} (hσ : σ ∈ nonnegDemandSet Nd) :
    ∃ M ≥ 0, ∀ U : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j m, 0 ≤ U j m) →
      (∀ m m', (H * U) m m' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) m m') →
      p ⬝ᵥ (U *ᵥ σ) ≤ M := by
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_of_mulVec_le_identity hH hHcol
  let M : ℝ := ∑ j : Fin Ny, p j * ∑ m : Fin Nd, B * σ m
  refine ⟨M, Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (Finset.sum_nonneg fun m _ ↦
      mul_nonneg hB_nonneg ((mem_nonnegDemandSet_iff.mp hσ) m)), fun U hU hHU ↦ ?_⟩
  rw [dotProduct]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_
    ((mem_nonnegDemandSet_iff.mp hσ) m)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hU j m)] using
    (PiLp.norm_apply_le (WithLp.toLp 2 (U j)) m).trans (hB U hU hHU j)

private theorem droObj_moment_sandwich {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) (x_sol k)) :
    ∃ C ≥ 0, ∀ k : ℝ, 1 ≤ k →
      k * expectationLPVal G b c p A H μ ≤
        droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) ∧
      droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) ≤
        droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) ∧
      droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) ≤
        k * expectationLPVal G b c p A H μ + C * k ^ (s / 2) := by
  have hH_uniq := hModel.uniqueNonzeroPerCol
  have hHcol := hH_uniq.hasNoZeroCol
  obtain ⟨M, hM_nonneg, hM⟩ := exists_bound_dotProduct_mulVec_of_H_mul_le p hp hH hHcol hσ
  let C : ℝ := ((1 + 2 * standardRiskCoeff ρ) +
    (2 * Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ)))) * M
  have hC_nn : 0 ≤ C :=
    mul_nonneg (add_nonneg (by linarith [hρ.alphaNonneg]) (by positivity)) hM_nonneg
  refine ⟨C, hC_nn, fun k hk ↦ ?_⟩
  let amb := momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)
  let P_M := twoPointMechanism μ ς τ s k
  have hk_pos : 0 < k := by linarith
  have hkμ := smul_mem_nonnegDemandSet hmu hk_pos.le
  have hamb_ne : amb.Nonempty := ⟨Measure.dirac (k • μ), dirac_mem_momentAmbiguitySet _ hkμ⟩
  have hV_eq := expectationLPVal_smul_eq G b c p A H μ hk_pos
  have hlower : k * expectationLPVal G b c p A H μ ≤ droOpt G (k • b) c p A H ρ amb :=
    hV_eq ▸ expectationLPVal_le_droOpt_moment hρ hH hHcol hc hp hb hmu hk_pos.le s σ
  have hxk_min := hx_sol k hk
  have hxk_feas := hxk_min.mem_firstStageSet
  have hxk_nn : ∀ i, 0 ≤ x_sol k i := (mem_firstStageSet_iff.mp hxk_feas).1
  have hopt_le := droOpt_le_droObj c p A H ρ amb
    (bddBelow_droObj_moment hρ hH hHcol hc hp hb hmu hk_pos.le s σ) hxk_feas
  obtain ⟨⟨v_k, U_k⟩, hvUk_min⟩ :=
    exists_isTldrBarMin_twoPointMechanism c hA hH hHcol hp hρ hk hs hmu hς hτ0 hτ1 hxk_nn
  have hobj_le_cost : droObj c p A H ρ amb (x_sol k) ≤ tldrCost c p ρ amb v_k U_k (x_sol k) :=
    droObj_le_tldrCost c hA hH hHcol hp hρ hamb_ne
      (fun _ hP ↦ ⟨momentAmbiguitySet.isFiniteSecondMomentProb hP,
        momentAmbiguitySet.support_null hP⟩)
      hxk_nn hvUk_min.mem_feasible (bddAbove_tldrCost_moment hp hρ hvUk_min.mem_feasible.v_nonneg
        hvUk_min.mem_feasible.U_nonneg)
  have hk_rpow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg hk_pos.le _
  have hUk_M := hM U_k hvUk_min.mem_feasible.U_nonneg hvUk_min.mem_feasible.H_mul_U_le
  have hU_ς_le_σ : ∀ U : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j m, 0 ≤ U j m) → p ⬝ᵥ (U *ᵥ ς) ≤ p ⬝ᵥ (U *ᵥ σ) := fun U hU ↦
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hςσ m) (hU j m)) (hp j)
  have hcost_le_bound : tldrCost c p ρ amb v_k U_k (x_sol k) ≤
      k * expectationLPVal G b c p A H μ + C * k ^ (s / 2) := by
    by_cases hzero : τ = 0 ∨ ς = 0
    · have hprop3 :=
        tldrCost_sub_tldrBarVal_le_moment_zero hρ hA hp hk_pos.le hmu hσ hzero hvUk_min
      have hP_dirac : P_M = Measure.dirac (k • μ) :=
        twoPointMechanism_zero_eq_dirac μ ς τ s k hzero
      obtain ⟨y_k, hy_k, hy_k_eq⟩ := exists_secondStageOpt A hH hHcol hp hxk_nn hkμ
      have hxy_k_min : IsExpectationLPMin G (k • b) c p A H (k • μ) (x_sol k, y_k) := by
        refine ⟨mem_expectationLPFeasible_iff_secondStage.mpr ⟨hxk_feas, hy_k⟩, fun xy' hxy' ↦ ?_⟩
        rw [mem_expectationLPFeasible_iff_secondStage] at hxy'
        have hlower_k : lowerLevelObj c p A H ρ P_M (x_sol k) = c ⬝ᵥ x_sol k - p ⬝ᵥ y_k := by
          rw [lowerLevelObj_def, hP_dirac, rho_dirac hρ (k • μ)
            (measurable_secondStageCost p A hH hHcol hp hxk_nn), ← hy_k_eq]; ring
        have hlower_x' : lowerLevelObj c p A H ρ P_M xy'.1 ≤ c ⬝ᵥ xy'.1 - p ⬝ᵥ xy'.2 := by
          rw [lowerLevelObj_def, hP_dirac, rho_dirac hρ (k • μ)
            (measurable_secondStageCost p A hH hHcol hp (mem_firstStageSet_iff.mp hxy'.1).1)]
          linarith [secondStageCost_le_neg_dotProduct hH hHcol hp hxy'.2]
        linarith [hxk_min.le_obj hxy'.1]
      have hbar_eq := hP_dirac ▸
        tldrBarVal_dirac_eq_expectationLPVal hρ hA hH hH_uniq hp hmu hk_pos.le hxy_k_min
      have hpos2 : 0 ≤ 2 * Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ)) := by positivity
      have hmul_le : (1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * (p ⬝ᵥ (U_k *ᵥ σ)) ≤
          C * k ^ (s / 2) := by
        have h1 : (1 / 2 + standardRiskCoeff ρ) * (p ⬝ᵥ (U_k *ᵥ σ)) ≤ C :=
          (mul_le_mul_of_nonneg_left hUk_M (by linarith [hρ.alphaNonneg])).trans
            (by dsimp only [C]
                exact mul_le_mul_of_nonneg_right (by linarith [hρ.alphaNonneg]) hM_nonneg)
        simpa only [mul_assoc, mul_comm (k ^ (s / 2))] using
          mul_le_mul_of_nonneg_right h1 hk_rpow_nn
      linarith
    · rcases not_or.mp hzero with ⟨hτ_ne, hς_ne⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne)
      have hprop3 := (tldrCost_sub_tldrBarVal_le_moment hρ hA hp hk hs hmu hς hςσ hτ0 hτ1
        hvUk_min).2 ⟨hς_ne, hτ_pos⟩
      obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ :=
        exists_expectationLPMin_scaled (G := G) A hb hH hHcol hc hp hmu hk_pos.le
      obtain ⟨⟨v₀, U₀⟩, hvU₀⟩ := exists_isTldrBarMin_dirac c hA hH hHcol hp hρ hkμ
        (mem_firstStageSet_iff.mp hxy₀.mem_feasible.1).1
      obtain ⟨U_bar, hU_bar_nn, hHU_bar_le, hprop4⟩ := tldrBarVal_sub_expectationLPVal_le hρ hA hH
        hH_uniq hp hmu hς hςσ hk hs hς_ne hτ_pos hτ1 hxk_min hxy₀ hvU₀
      have hU₀_M := hM U₀ hvU₀.mem_feasible.U_nonneg hvU₀.mem_feasible.H_mul_U_le
      have hUk_ς := (hU_ς_le_σ U_k hvUk_min.mem_feasible.U_nonneg).trans hUk_M
      have hU_bar_ς := (hU_ς_le_σ U_bar hU_bar_nn).trans (hM U_bar hU_bar_nn hHU_bar_le)
      have ha : 0 ≤ 1 / 2 + standardRiskCoeff ρ := by linarith [hρ.alphaNonneg]
      have h1 := mul_le_mul_of_nonneg_left hUk_M (mul_nonneg ha hk_rpow_nn)
      have h2 := mul_le_mul_of_nonneg_left hUk_ς
        (mul_nonneg (Real.sqrt_nonneg ((1 - τ) / τ)) hk_rpow_nn)
      have h3 := mul_le_mul_of_nonneg_left hU₀_M (mul_nonneg ha hk_rpow_nn)
      have h4 := mul_le_mul_of_nonneg_left hU_bar_ς (mul_nonneg
        (add_nonneg (Real.sqrt_nonneg ((1 - τ) / τ)) (Real.sqrt_nonneg (τ / (1 - τ))))
        hk_rpow_nn)
      have hcomb : ((1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * M +
          Real.sqrt ((1 - τ) / τ) * k ^ (s / 2) * M) +
          ((1 / 2 + standardRiskCoeff ρ) * k ^ (s / 2) * M +
          (Real.sqrt ((1 - τ) / τ) + Real.sqrt (τ / (1 - τ))) * k ^ (s / 2) * M) =
          C * k ^ (s / 2) := by dsimp only [C]; ring
      linarith
  exact ⟨hlower, hopt_le, hobj_le_cost.trans hcost_le_bound⟩

private noncomputable def chooseMomentLowerMin (G : Matrix (Fin K) (Fin Nx) ℝ)
    (b : Fin K → ℝ) (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k') {μ ς : DemandVec Nd}
    {τ s : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (k : ℝ) : Fin Nx → ℝ :=
  if hk : 1 ≤ k then (exists_isLowerLevelMin_twoPointMechanism (G := G) (A := A) hρ hH hHcol
    hc hp hb hk hs hmu hς hτ0 hτ1).choose else 0

private theorem chooseMomentLowerMin_spec (G : Matrix (Fin K) (Fin Nx) ℝ)
    (b : Fin K → ℝ) (c : Fin Nx → ℝ) {p : Fin Ny → ℝ} (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hH : ∀ k' j, 0 ≤ H k' j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k') {μ ς : DemandVec Nd}
    {τ s : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hmu : μ ∈ nonnegDemandSet Nd)
    (hς : ∀ i, 0 ≤ ς i) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (k : ℝ) (hk : 1 ≤ k) :
    IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k)
      (chooseMomentLowerMin G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1 k) := by
  rw [chooseMomentLowerMin, dite_eq_left hk]
  exact (exists_isLowerLevelMin_twoPointMechanism (G := G) (A := A) hρ hH hHcol hc hp hb hk
    hs hmu hς hτ0 hτ1).choose_spec

private theorem eventually_moment_sandwich_neg {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) (x_sol k)) :
    ∃ C ≥ 0, ∀ᶠ k : ℝ in atTop, 0 < k ∧
      k * expectationLPVal G b c p A H μ ≤
        droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) ∧
      droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) ≤
        droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) ∧
      droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) ≤
        k * expectationLPVal G b c p A H μ + C * k ^ (s / 2) ∧
      k ^ (s / 2) = k * k ^ (-(1 - s / 2)) ∧
      k * expectationLPVal G b c p A H μ + C * k ^ (s / 2) < 0 ∧
      droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) < 0 := by
  obtain ⟨C, hC_nn, hC⟩ :=
    droObj_moment_sandwich hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ hτ0 hτ1 x_sol hx_sol
  have htend : Tendsto (fun k : ℝ ↦ C * k ^ (-(1 - s / 2))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith [hs.2])).const_mul C
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    htend.eventually (gt_mem_nhds (by linarith [hModel.expectationLPVal_neg] :
      (0 : ℝ) < -expectationLPVal G b c p A H μ / 2))] with k hk hC_lt
  obtain ⟨hlower, hopt_le, hobj_le⟩ := hC k hk
  have hk_pos : 0 < k := by linarith
  have hk_pow : k ^ (s / 2) = k * k ^ (-(1 - s / 2)) := by
    conv_lhs => rw [show s / 2 = 1 + -(1 - s / 2) by ring, Real.rpow_add hk_pos, Real.rpow_one]
  have hsum_neg : k * expectationLPVal G b c p A H μ + C * k ^ (s / 2) < 0 := by
    rw [hk_pow, show k * expectationLPVal G b c p A H μ + C * (k * k ^ (-(1 - s / 2))) =
      k * (expectationLPVal G b c p A H μ + C * k ^ (-(1 - s / 2))) by ring]
    exact mul_neg_of_pos_of_neg hk_pos (by linarith [hModel.expectationLPVal_neg])
  exact ⟨hk_pos, hlower, hopt_le, hobj_le, hk_pow, hsum_neg,
    hopt_le.trans_lt (hobj_le.trans_lt hsum_neg)⟩

/-- Under Assumptions 1–3, `OPT(b^(k), θ^(k))` is strictly negative for all sufficiently large
`k`. -/
theorem eventually_droOpt_lt_zero_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    ∀ᶠ k : ℝ in atTop,
      droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) < 0 := by
  have hHcol := hModel.uniqueNonzeroPerCol.hasNoZeroCol
  obtain ⟨_, _, hev⟩ := eventually_moment_sandwich_neg hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ
    hτ0 hτ1 (chooseMomentLowerMin G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1)
    (chooseMomentLowerMin_spec G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1)
  exact hev.mono fun _ h ↦ h.2.2.2.2.2.2

/-- Theorem 1 (`thm:opt`, `main.tex:298-303`): under Assumptions 1–3 and the scaling scheme
`b^(k) = k b`, `θ^(k) = (k μ, k^{s/2} σ)` (`s ∈ [1, 2)`), for every `(ς, τ) ∈ [0, σ] × [0, τ_max]`
and any sequence of lower-level optimal first-stage solutions `x^{(k)}_{ς,τ}`, the cost ratio
`Obj(x^{(k)}_{ς,τ}, b^(k), θ^(k)) / OPT(b^(k), θ^(k))` converges to `1` as `k → ∞`. -/
theorem tendsto_droObj_div_droOpt_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (x_sol : ℝ → (Fin Nx → ℝ))
    (hx_sol : ∀ k : ℝ, 1 ≤ k →
      IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) (x_sol k)) :
    Tendsto (fun k : ℝ ↦
      droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) /
        droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)))
      atTop (nhds 1) := by
  have hV₁_neg := hModel.expectationLPVal_neg
  obtain ⟨C, _, hev⟩ :=
    eventually_moment_sandwich_neg hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ hτ0 hτ1 x_sol hx_sol
  have htend_lb : Tendsto (fun k : ℝ ↦
      1 + (C / expectationLPVal G b c p A H μ) * k ^ (-(1 - s / 2))) atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_rpow_neg_atTop (by linarith [hs.2])).const_mul _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lb tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with k ⟨hk_pos, hlower, _, hobj_le, hk_pow, hsum_neg, hopt_neg⟩
    set S := k * expectationLPVal G b c p A H μ + C * k ^ (s / 2)
    have h1 : 1 + (C / expectationLPVal G b c p A H μ) * k ^ (-(1 - s / 2)) =
        S / (k * expectationLPVal G b c p A H μ) := by
      dsimp only [S]; rw [hk_pow]; field_simp [hk_pos.ne', hV₁_neg.ne]
    have h2 : S / (k * expectationLPVal G b c p A H μ) ≤
        S / droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_mul_neg S, ← neg_mul_neg S]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← inv_neg, ← inv_neg]; exact inv_anti₀ (neg_pos.mpr hopt_neg) (neg_le_neg hlower)
    have h3 : S / droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) ≤
        droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) /
          droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hobj_le (inv_nonpos.mpr hopt_neg.le)
    exact h1.trans_le (h2.trans h3)
  · filter_upwards [hev] with k ⟨_, _, hopt_le, _, _, _, hopt_neg⟩
    exact (div_le_one_of_neg hopt_neg).mpr hopt_le

/-- Existence form of Theorem 1 (`thm:opt`): there exists a choice of lower-level optimal
first-stage solutions `x_sol k` achieving asymptotic cost ratio `1`. -/
theorem exists_tendsto_droObj_div_droOpt_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) :
    ∃ x_sol : ℝ → (Fin Nx → ℝ),
      (∀ k : ℝ, 1 ≤ k →
        IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) (x_sol k)) ∧
      Tendsto (fun k : ℝ ↦
        droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) /
          droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)))
        atTop (nhds 1) :=
  ⟨_, chooseMomentLowerMin_spec G b c A hρ hH hModel.uniqueNonzeroPerCol.hasNoZeroCol hc hp hb hs
      hmu hς hτ0 hτ1,
    tendsto_droObj_div_droOpt_moment hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ hτ0 hτ1 _
      (chooseMomentLowerMin_spec G b c A hρ hH
        hModel.uniqueNonzeroPerCol.hasNoZeroCol hc hp hb hs hmu hς hτ0 hτ1)⟩

/-- `ℕ`-indexed corollary of Theorem 1 (`thm:opt`). -/
theorem tendsto_natCast_droObj_div_droOpt_moment {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    {μ σ ς : DemandVec Nd} (hModel : ModelParamAssumption G b c p A H μ)
    (hA : ∀ i j, 0 ≤ A i j) (hH : ∀ k' j, 0 ≤ H k' j) (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    (hb : ∀ k', 0 ≤ b k') (hmu : μ ∈ nonnegDemandSet Nd) (hσ : σ ∈ nonnegDemandSet Nd)
    {s τ : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hς : ∀ i, 0 ≤ ς i) (hςσ : ∀ i, ς i ≤ σ i)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tauMax μ ς) (x_sol : ℕ → (Fin Nx → ℝ))
    (hx_sol : ∀ n : ℕ, 1 ≤ n →
      IsLowerLevelMin G ((n : ℝ) • b) c p A H ρ
        (twoPointMechanism μ ς τ s (n : ℝ)) (x_sol n)) :
    Tendsto (fun n : ℕ ↦
      droObj c p A H ρ (momentAmbiguitySet ((n : ℝ) • μ) (((n : ℝ) ^ (s / 2)) • σ)) (x_sol n) /
        droOpt G ((n : ℝ) • b) c p A H ρ
          (momentAmbiguitySet ((n : ℝ) • μ) (((n : ℝ) ^ (s / 2)) • σ)))
      atTop (nhds 1) := by
  classical
  have hHcol := hModel.uniqueNonzeroPerCol.hasNoZeroCol
  let x_real : ℝ → (Fin Nx → ℝ) := fun r ↦
    if hn : ∃ n : ℕ, (n : ℝ) = r ∧ 1 ≤ n then x_sol hn.choose
    else chooseMomentLowerMin G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1 r
  have hx_real : ∀ r : ℝ, 1 ≤ r →
      IsLowerLevelMin G (r • b) c p A H ρ (twoPointMechanism μ ς τ s r) (x_real r) :=
    fun r hr ↦ by
    dsimp only [x_real]
    split_ifs with hn
    · obtain ⟨h_eq, hn1⟩ := hn.choose_spec
      have h_res := hx_sol hn.choose hn1; rwa [h_eq] at h_res
    · exact chooseMomentLowerMin_spec G b c A hρ hH hHcol hc hp hb hs hmu hς hτ0 hτ1 r hr
  refine ((tendsto_droObj_div_droOpt_moment hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ
    hτ0 hτ1 x_real hx_real).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h_ex : ∃ m : ℕ, (m : ℝ) = (n : ℝ) ∧ 1 ≤ m := ⟨n, rfl, hn⟩
  have hxr : x_real (n : ℝ) = x_sol n := by
    dsimp only [x_real]; rw [dite_eq_left h_ex, Nat.cast_injective h_ex.choose_spec.1]
  simp only [Function.comp_apply, hxr]

/-- Joint non-vacuity witness for Theorem 1 (`thm:opt`) on `K = Nx = Ny = Nd = 1` with
`CVaR_{1/2}` (`cvarRisk (1 / 2)`): all hypotheses of `tendsto_droObj_div_droOpt_moment` are
jointly inhabited with `V₀(b, μ) = -5 < 0`. -/
theorem thm_opt_nonvacuity_witness_fin1 :
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![10]
    let c : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![2]
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ : DemandVec 1 := WithLp.toLp 2 ![5]
    let σ : DemandVec 1 := WithLp.toLp 2 ![1]
    let ς : DemandVec 1 := WithLp.toLp 2 ![1]
    let s : ℝ := 1
    let τ : ℝ := 1 / 2
    let ρ : RiskFamily 1 := cvarRisk (1 / 2)
    RiskMeasureAssumption ρ ∧ ModelParamAssumption G b c p A H μ ∧
      expectationLPVal G b c p A H μ = -5 ∧
      (∀ i j, 0 ≤ A i j) ∧ (∀ k' j, 0 ≤ H k' j) ∧ (∀ i, 0 ≤ c i) ∧ (∀ j, 0 ≤ p j) ∧
      (∀ k', 0 ≤ b k') ∧ μ ∈ nonnegDemandSet 1 ∧ σ ∈ nonnegDemandSet 1 ∧
      s ∈ Set.Ico (1 : ℝ) 2 ∧ (∀ i, 0 ≤ ς i) ∧ (∀ i, ς i ≤ σ i) ∧
      0 ≤ τ ∧ τ ≤ tauMax μ ς ∧
      ∃ x_sol : ℝ → (Fin 1 → ℝ),
        (∀ k : ℝ, 1 ≤ k →
          IsLowerLevelMin G (k • b) c p A H ρ (twoPointMechanism μ ς τ s k) (x_sol k)) ∧
        Tendsto (fun k : ℝ ↦
          droObj c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)) (x_sol k) /
            droOpt G (k • b) c p A H ρ (momentAmbiguitySet (k • μ) ((k ^ (s / 2)) • σ)))
          atTop (nhds 1) := by
  intro G b c p A H μ σ ς s τ ρ
  have hρ : RiskMeasureAssumption ρ :=
    riskMeasureAssumption_cvarRisk (Nd := 1) ⟨by norm_num, by norm_num⟩
  have hH_uniq : HasUniqueNonzeroPerCol H := fun j ↦ by
    fin_cases j; exact ⟨0, by simp [H], fun i _ ↦ by fin_cases i; rfl⟩
  have hfeas55 : ((![5] : Fin 1 → ℝ), (![5] : Fin 1 → ℝ)) ∈ expectationLPFeasible G b A H μ := by
    rw [mem_expectationLPFeasible_iff, mem_firstStageSet_iff]
    refine ⟨⟨fun i ↦ by fin_cases i; norm_num, fun k' ↦ by fin_cases k'; simp [G, b]; norm_num⟩,
      fun j ↦ by fin_cases j; norm_num, fun i ↦ by fin_cases i; simp [A],
      fun m ↦ by fin_cases m; simp [H, μ]⟩
  have hobj55 : c ⬝ᵥ (![5] : Fin 1 → ℝ) - p ⬝ᵥ (![5] : Fin 1 → ℝ) = -5 := by
    simp [c, p, dotProduct]; norm_num
  have hV0_eq : expectationLPVal G b c p A H μ = -5 := by
    rw [expectationLPVal_def]
    refine le_antisymm (csInf_le ⟨-10, ?_⟩ ⟨(![5], ![5]), hfeas55, hobj55⟩)
      (le_csInf ⟨-5, ⟨(![5], ![5]), hfeas55, hobj55⟩⟩ ?_) <;>
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_expectationLPFeasible_iff, mem_firstStageSet_iff] at hxy
      have hx0 := hxy.1.1 0; have hy0 := hxy.2.1 0
      have hAy0 := hxy.2.2.1 0; have hHy0 := hxy.2.2.2 0
      simp only [A, H, Matrix.one_mulVec, μ, Matrix.cons_val_zero] at hAy0 hHy0
      simp only [c, p, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]; linarith
  have hModel : ModelParamAssumption G b c p A H μ := ⟨hH_uniq, by rw [hV0_eq]; norm_num⟩
  have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ by fin_cases i; fin_cases j; simp [A]
  have hH : ∀ k' j, 0 ≤ H k' j := fun k' j ↦ by fin_cases k'; fin_cases j; simp [H]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i; norm_num [c]
  have hp : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j; norm_num [p]
  have hb : ∀ k', 0 ≤ b k' := fun k' ↦ by fin_cases k'; norm_num [b]
  have hmu : μ ∈ nonnegDemandSet 1 := fun i ↦ by fin_cases i; norm_num [μ]
  have hσ : σ ∈ nonnegDemandSet 1 := fun i ↦ by fin_cases i; norm_num [σ]
  have hs : s ∈ Set.Ico (1 : ℝ) 2 := ⟨le_rfl, one_lt_two⟩
  have hς : ∀ i, 0 ≤ ς i := fun i ↦ by fin_cases i; norm_num [ς]
  have hςσ : ∀ i, ς i ≤ σ i := fun i ↦ by fin_cases i; norm_num [ς, σ]
  have hτ0 : 0 ≤ τ := by norm_num [τ]
  have hτ1 : τ ≤ tauMax μ ς := by
    rw [tauMax_eq_of_exists_pos ⟨0, by norm_num [ς]⟩ (γ := 5) fun hS ↦ le_antisymm
      ((Finset.inf'_le (fun i ↦ μ i / ς i) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ 0, by norm_num [ς]⟩)).trans_eq (by norm_num [μ, ς]))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; norm_num [μ, ς])]
    norm_num [τ]
  exact ⟨hρ, hModel, hV0_eq, hA, hH, hc, hp, hb, hmu, hσ, hs, hς, hςσ, hτ0, hτ1,
    exists_tendsto_droObj_div_droOpt_moment hρ hModel hA hH hc hp hb hmu hσ hs hς hςσ hτ0 hτ1⟩

end Papers.arxiv_2412_17257
