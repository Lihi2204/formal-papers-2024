module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PiecewiseLinear.BoxMinCost
public import Papers.arxiv_2407_14124.SCOPFFormulation

import PaperLib.Optimization.Benders.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LP Split Reformulation, Attainment, Optimal-Value Hierarchy, and Sensitivity Analysis

Formalizes the linear programming split-variable reformulation and convex piecewise-linear
multi-segment generator cost curve equivalence for C-SCOPF, convexity and compactness of the
feasible sets, global minimum attainment, the optimal-value ordering
$\mathrm{SCOPF} \le \mathrm{C\text{-}SCOPF} \le \mathrm{P\text{-}SCOPF}$ with strict three-way
separation, and comparative-statics sensitivity theorems under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.CSCOPFSplitSchedule`, `IsLPSplitFeasible`, `lpSplitObjective`,
  `sInf_lpSplitObjective_eq_optValCSCOPF`, `plantPiecewiseCost`,
  `exists_segmentDispatch_eq_plantPiecewiseCost`: LP split-variable and piecewise-linear cost
  equivalences.
- `convex_cscopfFeasibleSet`, `isCompact_cscopfFeasibleSet`, `exists_isMinOn_cscopf`,
  `exists_isMinOn_pscopf`, `exists_isMinOn_baseSCOPF`: convexity, compactness, and global optimum
  attainment for all three SCOPF variants.
- `scopf_hierarchy_le`, `triangleHierarchyParams`, `triangleHierarchy_strict_separation`: general
  optimal-value hierarchy `optValBaseSCOPF ≤ optValCSCOPF ≤ optValPSCOPF` and strict separation.
- `baseCost_lt_of_expectedRecourseCost_lt`, `optValCSCOPF_mono_of_hasCostDomination`,
  `optValCSCOPF_antitone_of_hasLimitRelaxation`, `postCENS_antitone_and_baseCost_mono_voll`,
  `cscopf_gamma_saturation_of_sum_demand_le`, `triangleSensitivity_gamma_regimes`,
  `triangleSensitivity_voll_three_regimes`: comparative statics and sensitivity regimes.

## Source correspondence

Formalizes Subsection III-A (piecewise-linear generator cost curves, p. 2), Section IV (SCOPF,
P-SCOPF, and C-SCOPF comparison, p. 4), and Subsection IV-B (Sensitivity analysis, Table III and
Figs. 4--7, pp. 5--6) of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde,
`arXiv:2407.14124v1`.
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

/-! ### 3. LP Split-Variable Reformulation and Piecewise-Linear Generator Cost Curve -/

/-- Nonnegative upward/downward redispatch split schedule replacing `|Δu_g|` with
`genPos + genNeg` and `Δu_g` with `genPos - genNeg`. -/
@[ext]
structure CSCOPFSplitSchedule (Gen Dem K : Type*) where
  /-- Pre-contingency active power generation $u_g^0$. -/
  genBase : Gen → ℝ
  /-- Pre-contingency load shedding $u_d^0$. -/
  shedBase : Dem → ℝ
  /-- Short-term upward generation adjustment $\Delta u_g^{k1,+} \ge 0$. -/
  genPosShort : K → Gen → ℝ
  /-- Short-term downward generation adjustment $\Delta u_g^{k1,-} \ge 0$. -/
  genNegShort : K → Gen → ℝ
  /-- Short-term corrective load shedding $u_d^{k1}$. -/
  shedShort : K → Dem → ℝ
  /-- Long-term upward generation adjustment $\Delta u_g^{k2,+} \ge 0$. -/
  genPosLong : K → Gen → ℝ
  /-- Long-term downward generation adjustment $\Delta u_g^{k2,-} \ge 0$. -/
  genNegLong : K → Gen → ℝ
  /-- Long-term corrective load shedding $u_d^{k2}$. -/
  shedLong : K → Dem → ℝ

section LPSplitAndPiecewiseCost

variable {V E Gen Dem K : Type*}

/-- Projection of an LP split schedule `z` to a `CSCOPFSchedule` via `Δu = genPos - genNeg`. -/
@[expose] def CSCOPFSplitSchedule.toSchedule (z : CSCOPFSplitSchedule Gen Dem K) :
    CSCOPFSchedule Gen Dem K :=
  ⟨z.genBase, z.shedBase, z.genPosShort - z.genNegShort, z.shedShort,
    z.genPosLong - z.genNegLong, z.shedLong⟩
theorem CSCOPFSplitSchedule.toSchedule_def (z : CSCOPFSplitSchedule Gen Dem K) :
    z.toSchedule = ⟨z.genBase, z.shedBase, z.genPosShort - z.genNegShort, z.shedShort,
      z.genPosLong - z.genNegLong, z.shedLong⟩ := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_genBase
    (z : CSCOPFSplitSchedule Gen Dem K) : z.toSchedule.genBase = z.genBase := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_shedBase
    (z : CSCOPFSplitSchedule Gen Dem K) : z.toSchedule.shedBase = z.shedBase := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_genDeltaShort
    (z : CSCOPFSplitSchedule Gen Dem K) :
    z.toSchedule.genDeltaShort = z.genPosShort - z.genNegShort := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_shedShort
    (z : CSCOPFSplitSchedule Gen Dem K) : z.toSchedule.shedShort = z.shedShort := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_genDeltaLong
    (z : CSCOPFSplitSchedule Gen Dem K) :
    z.toSchedule.genDeltaLong = z.genPosLong - z.genNegLong := rfl
@[simp, grind =] theorem CSCOPFSplitSchedule.toSchedule_shedLong
    (z : CSCOPFSplitSchedule Gen Dem K) : z.toSchedule.shedLong = z.shedLong := rfl

/-- Canonical positive/negative part lifting `s ↦ (max Δu 0, max (-Δu) 0)` into
`CSCOPFSplitSchedule`. -/
@[expose] def CSCOPFSchedule.toCanonicalSplit (s : CSCOPFSchedule Gen Dem K) :
    CSCOPFSplitSchedule Gen Dem K :=
  ⟨s.genBase, s.shedBase, fun k g ↦ max (s.genDeltaShort k g) 0,
    fun k g ↦ max (-s.genDeltaShort k g) 0, s.shedShort,
    fun k g ↦ max (s.genDeltaLong k g) 0, fun k g ↦ max (-s.genDeltaLong k g) 0, s.shedLong⟩
theorem CSCOPFSchedule.toCanonicalSplit_def (s : CSCOPFSchedule Gen Dem K) :
    s.toCanonicalSplit = ⟨s.genBase, s.shedBase, fun k g ↦ max (s.genDeltaShort k g) 0,
      fun k g ↦ max (-s.genDeltaShort k g) 0, s.shedShort,
      fun k g ↦ max (s.genDeltaLong k g) 0, fun k g ↦ max (-s.genDeltaLong k g) 0,
      s.shedLong⟩ := rfl

private lemma max_sub_max_neg_eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma max_add_max_neg_eq_abs (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

/-- Projecting `s.toCanonicalSplit` recovers `s` identically. -/
@[simp, grind =] theorem toSchedule_toCanonicalSplit (s : CSCOPFSchedule Gen Dem K) :
    s.toCanonicalSplit.toSchedule = s := by ext <;> simp [CSCOPFSchedule.toCanonicalSplit_def]

/-- Purely linear feasibility predicate on `CSCOPFSplitSchedule`: enforces `IsCSCOPFFeasible P
z.toSchedule` together with `0 ≤ genPos`, `0 ≤ genNeg`, and `genPos + genNeg ≤ rampLimit`. -/
@[expose] def IsLPSplitFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (z : CSCOPFSplitSchedule Gen Dem K) : Prop :=
  IsCSCOPFFeasible P z.toSchedule ∧
    (∀ k g, 0 ≤ z.genPosShort k g ∧ 0 ≤ z.genNegShort k g ∧
      z.genPosShort k g + z.genNegShort k g ≤ P.rampLimitShort k g) ∧
    (∀ k g, 0 ≤ z.genPosLong k g ∧ 0 ≤ z.genNegLong k g ∧
      z.genPosLong k g + z.genNegLong k g ≤ P.rampLimitLong k g)
theorem IsLPSplitFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (z : CSCOPFSplitSchedule Gen Dem K) :
    IsLPSplitFeasible P z = (IsCSCOPFFeasible P z.toSchedule ∧
      (∀ k g, 0 ≤ z.genPosShort k g ∧ 0 ≤ z.genNegShort k g ∧
        z.genPosShort k g + z.genNegShort k g ≤ P.rampLimitShort k g) ∧
      (∀ k g, 0 ≤ z.genPosLong k g ∧ 0 ≤ z.genNegLong k g ∧
        z.genPosLong k g + z.genNegLong k g ≤ P.rampLimitLong k g)) := rfl
@[grind =] theorem isLPSplitFeasible_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (z : CSCOPFSplitSchedule Gen Dem K) :
    IsLPSplitFeasible P z ↔ IsCSCOPFFeasible P z.toSchedule ∧
      (∀ k g, 0 ≤ z.genPosShort k g ∧ 0 ≤ z.genNegShort k g ∧
        z.genPosShort k g + z.genNegShort k g ≤ P.rampLimitShort k g) ∧
      (∀ k g, 0 ≤ z.genPosLong k g ∧ 0 ≤ z.genNegLong k g ∧
        z.genPosLong k g + z.genNegLong k g ≤ P.rampLimitLong k g) := Iff.rfl

/-- Linear ramping bounds `0 ≤ a`, `0 ≤ b`, and `a + b ≤ r` imply `|a - b| ≤ r`. -/
theorem abs_sub_le_of_nonneg_add_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ r) :
    |a - b| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩

/-- Purely linear objective on `CSCOPFSplitSchedule` replacing `|Δu_g|` with `genPos + genNeg`. -/
@[expose] def lpSplitObjective [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (z : CSCOPFSplitSchedule Gen Dem K) : ℝ :=
  baseCost P z.toSchedule +
    ∑ k : K, P.prob k *
      ((∑ g : Gen, P.redispatchCostShort k g * (z.genPosShort k g + z.genNegShort k g) +
          ∑ d : Dem, P.vollShort k d * z.shedShort k d) +
        (∑ g : Gen, P.redispatchCostLong k g * (z.genPosLong k g + z.genNegLong k g) +
          ∑ d : Dem, P.vollLong k d * z.shedLong k d))
theorem lpSplitObjective_def [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (z : CSCOPFSplitSchedule Gen Dem K) :
    lpSplitObjective P z = baseCost P z.toSchedule +
      ∑ k : K, P.prob k *
        ((∑ g : Gen, P.redispatchCostShort k g * (z.genPosShort k g + z.genNegShort k g) +
            ∑ d : Dem, P.vollShort k d * z.shedShort k d) +
          (∑ g : Gen, P.redispatchCostLong k g * (z.genPosLong k g + z.genNegLong k g) +
            ∑ d : Dem, P.vollLong k d * z.shedLong k d)) := rfl
@[simp, grind =] theorem lpSplitObjective_apply [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (z : CSCOPFSplitSchedule Gen Dem K) :
    lpSplitObjective P z = baseCost P z.toSchedule +
      ∑ k : K, P.prob k *
        ((∑ g : Gen, P.redispatchCostShort k g * (z.genPosShort k g + z.genNegShort k g) +
            ∑ d : Dem, P.vollShort k d * z.shedShort k d) +
          (∑ g : Gen, P.redispatchCostLong k g * (z.genPosLong k g + z.genNegLong k g) +
            ∑ d : Dem, P.vollLong k d * z.shedLong k d)) := rfl

/-- Every C-SCOPF-feasible schedule lifts via `toCanonicalSplit` to an LP-split-feasible schedule.
-/
theorem isLPSplitFeasible_toCanonicalSplit [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {s : CSCOPFSchedule Gen Dem K} (hs : IsCSCOPFFeasible P s) :
    IsLPSplitFeasible P s.toCanonicalSplit := by
  rw [isLPSplitFeasible_iff, toSchedule_toCanonicalSplit]
  refine ⟨hs, fun k g ↦ ⟨le_max_right _ _, le_max_right _ _, ?_⟩,
    fun k g ↦ ⟨le_max_right _ _, le_max_right _ _, ?_⟩⟩
  · simpa [CSCOPFSchedule.toCanonicalSplit_def, max_add_max_neg_eq_abs] using (hs.2.1 k).2.2.2.1 g
  · simpa [CSCOPFSchedule.toCanonicalSplit_def, max_add_max_neg_eq_abs] using (hs.2.2 k).2.2.2.1 g

/-- On `s.toCanonicalSplit`, `lpSplitObjective` equals `eocObjective P s`. -/
theorem lpSplitObjective_toCanonicalSplit [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    lpSplitObjective P s.toCanonicalSplit = eocObjective P s := by
  rw [lpSplitObjective_def P, toSchedule_toCanonicalSplit s]
  simp [CSCOPFSchedule.toCanonicalSplit_def]

/-- Every LP-split-feasible schedule projects via `toSchedule` to a C-SCOPF-feasible schedule. -/
theorem IsLPSplitFeasible.isCSCOPFFeasible_toSchedule [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {z : CSCOPFSplitSchedule Gen Dem K} (hz : IsLPSplitFeasible P z) :
    IsCSCOPFFeasible P z.toSchedule := hz.1

/-- Under `IsWellFormedParams P`, projecting any LP-split-feasible schedule `z` to `z.toSchedule`
can only decrease or preserve the objective value. -/
theorem eocObjective_toSchedule_le_lpSplitObjective [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {z : CSCOPFSplitSchedule Gen Dem K}
    (hwf : IsWellFormedParams P) (hz : IsLPSplitFeasible P z) :
    eocObjective P z.toSchedule ≤ lpSplitObjective P z := by
  obtain ⟨_, _, _, hprob, hrcs, hrcl, _⟩ := hwf
  rw [eocObjective_apply, lpSplitObjective_apply]
  refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (hprob k)) _
  · refine add_le_add_left (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hrcs k g)) _
    have ⟨hp, hn, _⟩ := hz.2.1 k g
    simpa only [CSCOPFSplitSchedule.toSchedule_genDeltaShort, Pi.sub_apply] using
      abs_sub_le_of_nonneg_add_le hp hn le_rfl
  · refine add_le_add_left (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (hrcl k g)) _
    have ⟨hp, hn, _⟩ := hz.2.2 k g
    simpa only [CSCOPFSplitSchedule.toSchedule_genDeltaLong, Pi.sub_apply] using
      abs_sub_le_of_nonneg_add_le hp hn le_rfl

/-- Convex piecewise-linear generation cost curve of a physical generating plant modeled as finite
generating segments `Seg` with marginal segment costs `segCost` and capacities `segCap`. -/
@[expose] noncomputable def plantPiecewiseCost {Seg : Type*} [Fintype Seg]
    (segCost segCap : Seg → ℝ) (pTot : ℝ) : ℝ :=
  Optimization.boxMinCost Finset.univ segCost segCap pTot
theorem plantPiecewiseCost_def {Seg : Type*} [Fintype Seg] (segCost segCap : Seg → ℝ) (pTot : ℝ) :
    plantPiecewiseCost segCost segCap pTot =
      Optimization.boxMinCost Finset.univ segCost segCap pTot := rfl
@[simp, grind =] theorem plantPiecewiseCost_apply {Seg : Type*} [Fintype Seg]
    (segCost segCap : Seg → ℝ) (pTot : ℝ) :
    plantPiecewiseCost segCost segCap pTot =
      Optimization.boxMinCost Finset.univ segCost segCap pTot := rfl

/-- `plantPiecewiseCost` is globally convex and continuous on `ℝ`, lower-bounds every feasible
segment dispatch `0 ≤ pSeg m ≤ segCap m`, and is attained by a greedy segment dispatch for every
feasible plant output `0 ≤ pTot ≤ ∑ m, segCap m`. -/
theorem exists_segmentDispatch_eq_plantPiecewiseCost {Seg : Type*} [Fintype Seg]
    (segCost : Seg → ℝ) {segCap : Seg → ℝ} (hcap : ∀ m, 0 ≤ segCap m) :
    ConvexOn ℝ Set.univ (plantPiecewiseCost segCost segCap) ∧
    Continuous (plantPiecewiseCost segCost segCap) ∧
    (∀ pSeg : Seg → ℝ, (∀ m, 0 ≤ pSeg m ∧ pSeg m ≤ segCap m) →
      plantPiecewiseCost segCost segCap (∑ m, pSeg m) ≤ ∑ m, segCost m * pSeg m) ∧
    (∀ pTot : ℝ, 0 ≤ pTot → pTot ≤ ∑ m, segCap m →
      ∃ pSeg : Seg → ℝ, (∀ m, 0 ≤ pSeg m ∧ pSeg m ≤ segCap m) ∧ ∑ m, pSeg m = pTot ∧
        ∑ m, segCost m * pSeg m = plantPiecewiseCost segCost segCap pTot) := by
  refine ⟨Optimization.boxMinCost_convexOn Finset.univ segCost segCap,
    Optimization.boxMinCost_continuous Finset.univ segCost segCap, fun pSeg hp ↦ ?_,
    fun pTot hp₀ hp₁ ↦ ?_⟩
  · exact Optimization.boxMinCost_le_sum_mul ⟨fun m _ ↦ hp m, rfl⟩
  · obtain ⟨pSeg, hfeas, hcost⟩ := Optimization.exists_isBoxSumFeasible_cost_eq_boxMinCost
      (s := Finset.univ) (c := segCost) (fun m _ ↦ hcap m) hp₀ hp₁
    exact ⟨pSeg, fun m ↦ hfeas.1 m (Finset.mem_univ m), hfeas.2, hcost⟩

/-- Modeling each convex piecewise-linear plant `u : UnitId` as separate generating segments
`(u, m) : UnitId × Seg` at the same bus `unitBus u` produces the exact same nodal active power
injection as dispatching the aggregated plant outputs `fun u ↦ ∑ m, pSeg (u, m)`. -/
theorem nodalInjection_segment_eq_unit {UnitId Seg : Type*} [Fintype UnitId] [Fintype Seg]
    [Fintype Dem] [DecidableEq V] (unitBus : UnitId → V) (demBus : Dem → V) (demand : Dem → ℝ)
    (pSeg : UnitId × Seg → ℝ) (u_d : Dem → ℝ) :
    nodalInjection (fun um : UnitId × Seg ↦ unitBus um.1) demBus demand pSeg u_d =
      nodalInjection unitBus demBus demand (fun u ↦ ∑ m : Seg, pSeg (u, m)) u_d := by
  ext v
  simp only [nodalInjection_apply, Matrix.mulVec, dotProduct,
    ElectricalNetwork.assignmentMatrix_apply]
  congr 1; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : unitBus u = v <;> simp [hu]

end LPSplitAndPiecewiseCost

/-! ### 4. Convexity, Compactness, and Existence of Global Optima -/

section CompactnessAndExistence

variable {V E Gen Dem K : Type*}

/-- Optimal objective value of pre-contingency-only Base SCOPF. -/
@[expose] noncomputable def optValBaseSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) : ℝ :=
  sInf (eocObjective P '' {s | IsBaseSCOPFFeasible P s})
theorem optValBaseSCOPF_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    optValBaseSCOPF P = sInf (eocObjective P '' {s | IsBaseSCOPFFeasible P s}) := rfl

/-- Optimal Expected Operational Cost of two-stage Corrective SCOPF (C-SCOPF). -/
@[expose] noncomputable def optValCSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) : ℝ :=
  sInf (eocObjective P '' {s | IsCSCOPFFeasible P s})
theorem optValCSCOPF_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    optValCSCOPF P = sInf (eocObjective P '' {s | IsCSCOPFFeasible P s}) := rfl

/-- Optimal objective value of Preventive SCOPF (P-SCOPF). -/
@[expose] noncomputable def optValPSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) : ℝ :=
  sInf (eocObjective P '' {s | IsPSCOPFFeasible P s})
theorem optValPSCOPF_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    optValPSCOPF P = sInf (eocObjective P '' {s | IsPSCOPFFeasible P s}) := rfl

/-- Exact LP reformulation optimal-value identity: under `IsWellFormedParams P` and nonempty
C-SCOPF feasibility, the LP split objective has the exact same infimum as `optValCSCOPF P`. -/
theorem sInf_lpSplitObjective_eq_optValCSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) (hfeas : {s | IsCSCOPFFeasible P s}.Nonempty) :
    sInf (lpSplitObjective P '' {z | IsLPSplitFeasible P z}) = optValCSCOPF P := by
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hbddC : BddBelow (eocObjective P '' {s | IsCSCOPFFeasible P s}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨s, hs, rfl⟩
    have ⟨hb, _, hle⟩ := baseCost_and_recourse_nonneg_of_isCSCOPFFeasible hwf hs; linarith
  have hbddLP : BddBelow (lpSplitObjective P '' {z | IsLPSplitFeasible P z}) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    have h1 := eocObjective_toSchedule_le_lpSplitObjective hwf hz
    have ⟨hb, _, hle⟩ :=
      baseCost_and_recourse_nonneg_of_isCSCOPFFeasible hwf hz.isCSCOPFFeasible_toSchedule
    linarith
  rw [optValCSCOPF_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨eocObjective P s₀, s₀, hs₀, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [← lpSplitObjective_toCanonicalSplit P s]
    exact csInf_le hbddLP ⟨s.toCanonicalSplit, isLPSplitFeasible_toCanonicalSplit hs, rfl⟩
  · refine le_csInf ⟨_, s₀.toCanonicalSplit, isLPSplitFeasible_toCanonicalSplit hs₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact le_trans (csInf_le hbddC ⟨z.toSchedule, hz.isCSCOPFFeasible_toSchedule, rfl⟩)
      (eocObjective_toSchedule_le_lpSplitObjective hwf hz)

private lemma convex_comb_le {a b x₁ x₂ u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ u) (h₂ : x₂ ≤ u) : a * x₁ + b * x₂ ≤ u := by
  have h1 := mul_le_mul_of_nonneg_left h₁ ha
  have h2 := mul_le_mul_of_nonneg_left h₂ hb
  linarith [show a * u + b * u = u by linear_combination u * hab]

private lemma convex_comb_ge {a b x₁ x₂ l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : l ≤ x₁) (h₂ : l ≤ x₂) : l ≤ a * x₁ + b * x₂ := by
  have h1 := mul_le_mul_of_nonneg_left h₁ ha
  have h2 := mul_le_mul_of_nonneg_left h₂ hb
  linarith [show a * l + b * l = l by linear_combination l * hab]

private lemma nodalInjection_affine [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ)
    {a b : ℝ} (hab : a + b = 1) (ug₁ ug₂ : Gen → ℝ) (ud₁ ud₂ : Dem → ℝ) :
    nodalInjection genBus demBus demand (a • ug₁ + b • ug₂) (a • ud₁ + b • ud₂) =
      a • nodalInjection genBus demBus demand ug₁ ud₁ +
        b • nodalInjection genBus demBus demand ug₂ ud₂ := by
  have hd : demand - (a • ud₁ + b • ud₂) = a • (demand - ud₁) + b • (demand - ud₂) := by
    ext d; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hab * demand d
  ext v; simp only [nodalInjection_apply, hd, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

private lemma isPowerBalanced_convex [Fintype Gen] [Fintype Dem] {demand : Dem → ℝ}
    {ug₁ ug₂ : Gen → ℝ} {ud₁ ud₂ : Dem → ℝ} {a b : ℝ} (hab : a + b = 1)
    (h₁ : IsPowerBalanced demand ug₁ ud₁) (h₂ : IsPowerBalanced demand ug₂ ud₂) :
    IsPowerBalanced demand (a • ug₁ + b • ug₂) (a • ud₁ + b • ud₂) := by
  rw [isPowerBalanced_iff_add_eq_sum_demand] at h₁ h₂ ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination a * h₁ + b * h₂ + (∑ d, demand d) * hab

private lemma isStageFeasible_convex [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (k : K)
    (branchLim : E → ℝ) (rampLim : Gen → ℝ) (shedCap : ℝ)
    {ug₁ ug₂ Δug₁ Δug₂ : Gen → ℝ} {ud₁ ud₂ Δud₁ Δud₂ : Dem → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : IsStageFeasible P k branchLim rampLim shedCap ug₁ ud₁ Δug₁ Δud₁)
    (h₂ : IsStageFeasible P k branchLim rampLim shedCap ug₂ ud₂ Δug₂ Δud₂) :
    IsStageFeasible P k branchLim rampLim shedCap (a • ug₁ + b • ug₂) (a • ud₁ + b • ud₂)
      (a • Δug₁ + b • Δug₂) (a • Δud₁ + b • Δud₂) := by
  obtain ⟨hb₁, hc₁, hg₁, hr₁, hd₁, he₁, hf₁⟩ := h₁
  obtain ⟨hb₂, hc₂, hg₂, hr₂, hd₂, he₂, hf₂⟩ := h₂
  have hug : (a • ug₁ + b • ug₂) + (a • Δug₁ + b • Δug₂) =
      a • (ug₁ + Δug₁) + b • (ug₂ + Δug₂) := by ext g; simp [smul_eq_mul]; ring
  have hud : (a • ud₁ + b • ud₂) + (a • Δud₁ + b • Δud₂) =
      a • (ud₁ + Δud₁) + b • (ud₂ + Δud₂) := by ext d; simp [smul_eq_mul]; ring
  have hinj := hug ▸ hud ▸ nodalInjection_affine P.genBus P.demBus P.demand hab
    (ug₁ + Δug₁) (ug₂ + Δug₂) (ud₁ + Δud₁) (ud₂ + Δud₂)
  have hfl : postBranchFlows P.grid (P.outageBranch k) (nodalInjection P.genBus P.demBus P.demand
        ((a • ug₁ + b • ug₂) + (a • Δug₁ + b • Δug₂))
        ((a • ud₁ + b • ud₂) + (a • Δud₁ + b • Δud₂))) =
      a • postBranchFlows P.grid (P.outageBranch k)
          (nodalInjection P.genBus P.demBus P.demand (ug₁ + Δug₁) (ud₁ + Δud₁)) +
        b • postBranchFlows P.grid (P.outageBranch k)
          (nodalInjection P.genBus P.demBus P.demand (ug₂ + Δug₂) (ud₂ + Δud₂)) := by
    rw [hinj, postBranchFlows_add, postBranchFlows_smul, postBranchFlows_smul]
  rw [isStageFeasible_iff]
  refine ⟨hug ▸ hud ▸ isPowerBalanced_convex hab hb₁ hb₂,
    fun v hv ↦ by rw [hinj, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hc₁ v hv, hc₂ v hv]; simp,
    fun g ↦ by
      have h := congr_fun hug g; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [h]; exact ⟨convex_comb_ge ha hb hab (hg₁ g).1 (hg₂ g).1,
        convex_comb_le ha hb hab (hg₁ g).2 (hg₂ g).2⟩,
    fun g ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * Δug₁ g + b * Δug₂ g| ≤ |a * Δug₁ g| + |b * Δug₂ g| := abs_add_le _ _
        _ = a * |Δug₁ g| + b * |Δug₂ g| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ rampLim g := convex_comb_le ha hb hab (hr₁ g) (hr₂ g),
    fun d ↦ by
      have h := congr_fun hud d; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [h]; exact ⟨convex_comb_ge ha hb hab (hd₁ d).1 (hd₂ d).1,
        convex_comb_le ha hb hab (hd₁ d).2 (hd₂ d).2⟩,
    by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact convex_comb_le ha hb hab he₁ he₂,
    fun l ↦ by
      rw [hfl]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨convex_comb_ge ha hb hab (hf₁ l).1 (hf₂ l).1,
        convex_comb_le ha hb hab (hf₁ l).2 (hf₂ l).2⟩⟩

/-- The pre-contingency feasible set `{s | IsBaseStateFeasible P s}` is convex over `ℝ`. -/
theorem convex_baseStateFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    Convex ℝ {s | IsBaseStateFeasible P s} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have hfl : baseBranchFlows P (a • s₁ + b • s₂) =
      a • baseBranchFlows P s₁ + b • baseBranchFlows P s₂ := by
    change P.grid.ptdfMatrix *ᵥ nodalInjection P.genBus P.demBus P.demand
        (a • s₁.genBase + b • s₂.genBase) (a • s₁.shedBase + b • s₂.shedBase) = _
    rw [nodalInjection_affine P.genBus P.demBus P.demand hab, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]; rfl
  refine ⟨isPowerBalanced_convex hab hs₁.1 hs₂.1,
    fun g ↦ ⟨convex_comb_ge ha hb hab (hs₁.2.1 g).1 (hs₂.2.1 g).1,
      convex_comb_le ha hb hab (hs₁.2.1 g).2 (hs₂.2.1 g).2⟩,
    fun d ↦ ⟨convex_comb_ge ha hb hab (hs₁.2.2.1 d).1 (hs₂.2.2.1 d).1,
      convex_comb_le ha hb hab (hs₁.2.2.1 d).2 (hs₂.2.2.1 d).2⟩,
    by change ∑ d, (a * s₁.shedBase d + b * s₂.shedBase d) ≤ P.maxLoadShedBase
       rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
       exact convex_comb_le ha hb hab hs₁.2.2.2.1 hs₂.2.2.2.1,
    fun l ↦ by rw [hfl]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
               exact ⟨convex_comb_ge ha hb hab (hs₁.2.2.2.2 l).1 (hs₂.2.2.2.2 l).1,
                 convex_comb_le ha hb hab (hs₁.2.2.2.2 l).2 (hs₂.2.2.2.2 l).2⟩⟩

/-- The full two-stage C-SCOPF feasible set `{s | IsCSCOPFFeasible P s}` is convex over `ℝ`. -/
theorem convex_cscopfFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    Convex ℝ {s | IsCSCOPFFeasible P s} := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  exact ⟨convex_baseStateFeasibleSet P hs₁.1 hs₂.1 ha hb hab,
    fun k ↦ isStageFeasible_convex P k _ _ _ ha hb hab (hs₁.2.1 k) (hs₂.2.1 k),
    fun k ↦ isStageFeasible_convex P k _ _ _ ha hb hab (hs₁.2.2 k) (hs₂.2.2 k)⟩

@[fun_prop] private lemma continuous_mulVec_const {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ M *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_; simpa only [Matrix.mulVec, dotProduct] using by fun_prop

private lemma continuous_nodalInjection [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ)
    {X : Type*} [TopologicalSpace X] {ug : X → Gen → ℝ} {ud : X → Dem → ℝ}
    (hug : Continuous ug) (hud : Continuous ud) :
    Continuous (fun x ↦ nodalInjection genBus demBus demand (ug x) (ud x)) :=
  ((continuous_mulVec_const (ElectricalNetwork.assignmentMatrix genBus)).comp hug).sub
    ((continuous_mulVec_const (ElectricalNetwork.assignmentMatrix demBus)).comp
      ((continuous_const (y := demand)).sub hud))

/-- Continuity of `baseCost P` on `CSCOPFSchedule Gen Dem K`. -/
@[fun_prop] theorem continuous_baseCost [Fintype Gen] [Fintype Dem]
    (P : CSCOPFParams V E Gen Dem K) : Continuous (baseCost P) := by
  have h : baseCost P = fun s ↦
      ∑ g, P.genCost g * s.genBase g + ∑ d, P.vollPre d * s.shedBase d :=
    funext fun _ ↦ baseCost_def _ _
  rw [h]; fun_prop

/-- Continuity of `eocObjective P` on `CSCOPFSchedule Gen Dem K`. -/
@[fun_prop] theorem continuous_eocObjective [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) : Continuous (eocObjective P) := by
  have h : eocObjective P = fun s ↦ baseCost P s + expectedRecourseCost P s :=
    funext fun _ ↦ eocObjective_def _ _
  rw [h]; simp only [baseCost_def, expectedRecourseCost_def, stageCorrectiveCostShort_def,
    stageCorrectiveCostLong_def]; fun_prop

private lemma isClosed_forall_Icc {α ι : Type*} [TopologicalSpace α] (f : ι → α → ℝ)
    (hf : ∀ i, Continuous (f i)) (a b : ι → ℝ) :
    IsClosed {x | ∀ i, a i ≤ f i x ∧ f i x ≤ b i} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (hf i)).inter (isClosed_le (hf i) continuous_const)

private lemma isClosed_isBaseStateFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    IsClosed {s : CSCOPFSchedule Gen Dem K | IsBaseStateFeasible P s} := by
  have hbf_cont : Continuous (baseBranchFlows P) :=
    (continuous_mulVec_const P.grid.ptdfMatrix).comp (continuous_nodalInjection P.genBus P.demBus
      P.demand CSCOPFSchedule.continuous_genBase CSCOPFSchedule.continuous_shedBase)
  have hbal : IsClosed {s : CSCOPFSchedule Gen Dem K |
      IsPowerBalanced P.demand s.genBase s.shedBase} := by
    simp only [isPowerBalanced_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
  have hcap : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∑ d, s.shedBase d ≤ P.maxLoadShedBase} := isClosed_le (by fun_prop) continuous_const
  simpa only [IsBaseStateFeasible_def, Set.ofPred_and, Pi.zero_apply, Pi.neg_apply] using
    hbal.inter ((isClosed_forall_Icc (fun g s ↦ s.genBase g) (fun _ ↦ by fun_prop) 0 P.genMax).inter
      ((isClosed_forall_Icc (fun d s ↦ s.shedBase d) (fun _ ↦ by fun_prop) 0 P.demand).inter
        (hcap.inter (isClosed_forall_Icc (fun l s ↦ baseBranchFlows P s l)
          (fun l ↦ (continuous_apply l).comp hbf_cont) (-P.branchLimitBase) P.branchLimitBase))))

private lemma isClosed_isZeroRecourse :
    IsClosed {s : CSCOPFSchedule Gen Dem K | IsZeroRecourse s} := by
  simpa only [IsZeroRecourse_def, Set.ofPred_and] using
    (isClosed_eq CSCOPFSchedule.continuous_genDeltaShort continuous_const).inter
      ((isClosed_eq CSCOPFSchedule.continuous_shedShort continuous_const).inter
        ((isClosed_eq CSCOPFSchedule.continuous_genDeltaLong continuous_const).inter
          (isClosed_eq CSCOPFSchedule.continuous_shedLong continuous_const)))

private lemma isClosed_isStageFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (k : K)
    (branchLim : E → ℝ) (rampLim : Gen → ℝ) (shedCap : ℝ)
    {Δug : CSCOPFSchedule Gen Dem K → Gen → ℝ} {Δud : CSCOPFSchedule Gen Dem K → Dem → ℝ}
    (hΔug : Continuous Δug) (hΔud : Continuous Δud) :
    IsClosed {s : CSCOPFSchedule Gen Dem K |
      IsStageFeasible P k branchLim rampLim shedCap s.genBase s.shedBase (Δug s) (Δud s)} := by
  have hug : Continuous (fun s : CSCOPFSchedule Gen Dem K ↦ s.genBase + Δug s) :=
    CSCOPFSchedule.continuous_genBase.add hΔug
  have hud : Continuous (fun s : CSCOPFSchedule Gen Dem K ↦ s.shedBase + Δud s) :=
    CSCOPFSchedule.continuous_shedBase.add hΔud
  have hinj : Continuous (fun s ↦
      nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s) (s.shedBase + Δud s)) :=
    continuous_nodalInjection P.genBus P.demBus P.demand hug hud
  have hfl : Continuous (fun s ↦ postBranchFlows P.grid (P.outageBranch k)
      (nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s) (s.shedBase + Δud s))) :=
    (continuous_mulVec_const (effectivePostPTDFMatrix P.grid (P.outageBranch k))).comp hinj
  have h1 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      IsPowerBalanced P.demand (s.genBase + Δug s) (s.shedBase + Δud s)} := by
    simp only [isPowerBalanced_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∀ v, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
        nodalInjection P.genBus P.demBus P.demand
          (s.genBase + Δug s) (s.shedBase + Δud s) v = 0} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun v ↦ ?_
    by_cases hv : P.grid.IsPostRefReachable (P.outageBranch k) v
    · have : {s : CSCOPFSchedule Gen Dem K |
          ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s)
              (s.shedBase + Δud s) v = 0} = Set.univ :=
        Set.eq_univ_of_forall fun _ hnv ↦ absurd hv hnv
      rw [this]; exact isClosed_univ
    · have : {s : CSCOPFSchedule Gen Dem K |
          ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s)
              (s.shedBase + Δud s) v = 0} =
          {s | nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s)
              (s.shedBase + Δud s) v = 0} :=
        Set.ext fun _ ↦ ⟨fun h ↦ h hv, fun h _ ↦ h⟩
      rw [this]; exact isClosed_eq ((continuous_apply v).comp hinj) continuous_const
  have h3 := isClosed_forall_Icc (fun g (s : CSCOPFSchedule Gen Dem K) ↦ s.genBase g + Δug s g)
    (fun g ↦ (continuous_apply g).comp hug) 0 P.genMax
  have h4 : IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ g, |Δug s g| ≤ rampLim g} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun g ↦
      isClosed_le ((continuous_apply g).comp hΔug).norm continuous_const
  have h5 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∀ d, 0 ≤ Δud s d ∧ s.shedBase d + Δud s d ≤ P.demand d} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun d ↦
      (isClosed_le continuous_const ((continuous_apply d).comp hΔud)).inter
        (isClosed_le ((continuous_apply d).comp hud) continuous_const)
  have h6 : IsClosed {s : CSCOPFSchedule Gen Dem K | ∑ d, Δud s d ≤ shedCap} :=
    isClosed_le (by fun_prop) continuous_const
  have h7 := isClosed_forall_Icc (fun l (s : CSCOPFSchedule Gen Dem K) ↦
      postBranchFlows P.grid (P.outageBranch k)
        (nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s) (s.shedBase + Δud s)) l)
    (fun l ↦ (continuous_apply l).comp hfl) (-branchLim) branchLim
  simpa only [isStageFeasible_iff, Set.ofPred_and, Pi.zero_apply, Pi.neg_apply] using
    h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

private lemma isClosed_isCSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    IsClosed {s : CSCOPFSchedule Gen Dem K | IsCSCOPFFeasible P s} := by
  have hs_all : IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ k, IsShortStageFeasible P s k} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun k ↦
      isClosed_isStageFeasible P k _ _ _ (by fun_prop) (by fun_prop)
  have hl_all : IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ k, IsLongStageFeasible P s k} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun k ↦
      isClosed_isStageFeasible P k _ _ _ (by fun_prop) (by fun_prop)
  simpa only [IsCSCOPFFeasible_def, Set.ofPred_and] using
    (isClosed_isBaseStateFeasible P).inter (hs_all.inter hl_all)

private lemma isCompact_boundingBox (P : CSCOPFParams V E Gen Dem K) :
    IsCompact {s : CSCOPFSchedule Gen Dem K |
      (∀ g, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
      (∀ d, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
      (∀ k g, -P.rampLimitShort k g ≤ s.genDeltaShort k g ∧
        s.genDeltaShort k g ≤ P.rampLimitShort k g) ∧
      (∀ k d, 0 ≤ s.shedShort k d ∧ s.shedShort k d ≤ P.demand d) ∧
      (∀ k g, -P.rampLimitLong k g ≤ s.genDeltaLong k g ∧
        s.genDeltaLong k g ≤ P.rampLimitLong k g) ∧
      (∀ k d, 0 ≤ s.shedLong k d ∧ s.shedLong k d ≤ P.demand d)} := by
  let B :=
    (Set.univ.pi fun g ↦ Set.Icc 0 (P.genMax g)) ×ˢ
      (Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d)) ×ˢ
      (Set.univ.pi fun k ↦ Set.univ.pi fun g ↦
        Set.Icc (-P.rampLimitShort k g) (P.rampLimitShort k g)) ×ˢ
      (Set.univ.pi fun (_ : K) ↦ Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d)) ×ˢ
      (Set.univ.pi fun k ↦ Set.univ.pi fun g ↦
        Set.Icc (-P.rampLimitLong k g) (P.rampLimitLong k g)) ×ˢ
      (Set.univ.pi fun (_ : K) ↦ Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d))
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have himg : CSCOPFSchedule.tupleCLE.symm '' B = {s : CSCOPFSchedule Gen Dem K |
      (∀ g, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
      (∀ d, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
      (∀ k g, -P.rampLimitShort k g ≤ s.genDeltaShort k g ∧
        s.genDeltaShort k g ≤ P.rampLimitShort k g) ∧
      (∀ k d, 0 ≤ s.shedShort k d ∧ s.shedShort k d ≤ P.demand d) ∧
      (∀ k g, -P.rampLimitLong k g ≤ s.genDeltaLong k g ∧
        s.genDeltaLong k g ≤ P.rampLimitLong k g) ∧
      (∀ k d, 0 ≤ s.shedLong k d ∧ s.shedLong k d ≤ P.demand d)} := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun g ↦ ht.1 g trivial, fun d ↦ ht.2.1 d trivial,
        fun k g ↦ ht.2.2.1 k trivial g trivial, fun k d ↦ ht.2.2.2.1 k trivial d trivial,
        fun k g ↦ ht.2.2.2.2.1 k trivial g trivial, fun k d ↦ ht.2.2.2.2.2 k trivial d trivial⟩
    · intro hs
      exact ⟨s.toTuple, ⟨fun g _ ↦ hs.1 g, fun d _ ↦ hs.2.1 d,
        fun k _ g _ ↦ hs.2.2.1 k g, fun k _ d _ ↦ hs.2.2.2.1 k d,
        fun k _ g _ ↦ hs.2.2.2.2.1 k g, fun k _ d _ ↦ hs.2.2.2.2.2 k d⟩,
        CSCOPFSchedule.ofTuple_toTuple s⟩
  rw [← himg]; exact hB.image CSCOPFSchedule.tupleCLE.symm.continuous

/-- Compactness of the two-stage C-SCOPF feasible set `{s | IsCSCOPFFeasible P s}`. -/
theorem isCompact_cscopfFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    IsCompact {s : CSCOPFSchedule Gen Dem K | IsCSCOPFFeasible P s} := by
  refine (isCompact_boundingBox P).of_isClosed_subset (isClosed_isCSCOPFFeasible P) fun s hs ↦ ?_
  refine ⟨hs.1.2.1, hs.1.2.2.1, fun k g ↦ abs_le.mp ((hs.2.1 k).2.2.2.1 g),
    fun k d ↦ ⟨((hs.2.1 k).2.2.2.2.1 d).1,
      by linarith [(hs.1.2.2.1 d).1, ((hs.2.1 k).2.2.2.2.1 d).2]⟩,
    fun k g ↦ abs_le.mp ((hs.2.2 k).2.2.2.1 g),
    fun k d ↦ ⟨((hs.2.2 k).2.2.2.2.1 d).1,
      by linarith [(hs.1.2.2.1 d).1, ((hs.2.2 k).2.2.2.2.1 d).2]⟩⟩

/-- Compactness of the Base SCOPF feasible set `{s | IsBaseSCOPFFeasible P s}`. -/
theorem isCompact_baseSCOPFFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    IsCompact {s : CSCOPFSchedule Gen Dem K | IsBaseSCOPFFeasible P s} := by
  let P₀ : CSCOPFParams V E Gen Dem K := { P with rampLimitShort := 0, rampLimitLong := 0 }
  refine (isCompact_boundingBox P₀).of_isClosed_subset
    ((isClosed_isBaseStateFeasible P).inter isClosed_isZeroRecourse) fun s ⟨hb, hz⟩ ↦ ?_
  rcases hz with ⟨h1, h2, h3, h4⟩
  refine ⟨hb.2.1, hb.2.2.1, fun k g ↦ by simp [P₀, h1],
    fun k d ↦ by simp [P₀, h2, (hb.2.2.1 d).1.trans (hb.2.2.1 d).2],
    fun k g ↦ by simp [P₀, h3],
    fun k d ↦ by simp [P₀, h4, (hb.2.2.1 d).1.trans (hb.2.2.1 d).2]⟩

/-- Compactness of the Preventive SCOPF feasible set `{s | IsPSCOPFFeasible P s}`. -/
theorem isCompact_pscopfFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) :
    IsCompact {s : CSCOPFSchedule Gen Dem K | IsPSCOPFFeasible P s} := by
  have hpost : IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ k : K,
      IsStageFeasible P k (P.branchLimitLong k) 0 0 s.genBase s.shedBase
        (0 : Gen → ℝ) (0 : Dem → ℝ)} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun k ↦
      isClosed_isStageFeasible P k (P.branchLimitLong k) 0 0 continuous_const continuous_const
  have heq : {s : CSCOPFSchedule Gen Dem K | IsPSCOPFFeasible P s} =
      {s | IsBaseStateFeasible P s} ∩ ({s | IsZeroRecourse s} ∩
        {s | ∀ k : K, IsStageFeasible P k (P.branchLimitLong k) 0 0 s.genBase s.shedBase 0 0}) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, IsPSCOPFFeasible_def,
      isStageFeasible_iff, add_zero, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
      ← baseNodalInjection_def]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ ⟨h1.1, (h3 k).1, h1.2.1, fun _ ↦ le_rfl,
        fun d ↦ ⟨le_rfl, (h1.2.2.1 d).2⟩, le_rfl, (h3 k).2⟩⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ↦ ⟨(h3 k).2.1, (h3 k).2.2.2.2.2.2⟩⟩⟩
  refine (isCompact_baseSCOPFFeasibleSet P).of_isClosed_subset ?_ fun s hs ↦ ⟨hs.1, hs.2.1⟩
  rw [heq]; exact (isClosed_isBaseStateFeasible P).inter (isClosed_isZeroRecourse.inter hpost)

/-- Global minimum attainment for C-SCOPF: whenever `{s | IsCSCOPFFeasible P s}` is nonempty,
`eocObjective P` attains its global minimum `optValCSCOPF P` on `{s | IsCSCOPFFeasible P s}`. -/
theorem exists_isMinOn_cscopf [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hfeas : {s | IsCSCOPFFeasible P s}.Nonempty) :
    ∃ s_opt : CSCOPFSchedule Gen Dem K, IsCSCOPFFeasible P s_opt ∧
      IsMinOn (eocObjective P) {s | IsCSCOPFFeasible P s} s_opt ∧
      eocObjective P s_opt = optValCSCOPF P := by
  obtain ⟨s_opt, hs_opt, hmin⟩ := (isCompact_cscopfFeasibleSet P).exists_isMinOn hfeas
    (continuous_eocObjective P).continuousOn
  exact ⟨s_opt, hs_opt, hmin, (PaperLib.Optimization.sInf_eq_value_of_isMinOn hmin hs_opt).symm⟩

/-- Global minimum attainment for Base SCOPF: whenever `{s | IsBaseSCOPFFeasible P s}` is nonempty,
`eocObjective P` (and `baseCost P`) attains its global minimum `optValBaseSCOPF P`. -/
theorem exists_isMinOn_baseSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hfeas : {s | IsBaseSCOPFFeasible P s}.Nonempty) :
    ∃ s_opt : CSCOPFSchedule Gen Dem K, IsBaseSCOPFFeasible P s_opt ∧
      IsMinOn (eocObjective P) {s | IsBaseSCOPFFeasible P s} s_opt ∧
      eocObjective P s_opt = optValBaseSCOPF P ∧ baseCost P s_opt = optValBaseSCOPF P := by
  obtain ⟨s_opt, hs_opt, hmin⟩ := (isCompact_baseSCOPFFeasibleSet P).exists_isMinOn hfeas
    (continuous_eocObjective P).continuousOn
  have heq := (PaperLib.Optimization.sInf_eq_value_of_isMinOn hmin hs_opt).symm
  exact ⟨s_opt, hs_opt, hmin, heq,
    (eocObjective_eq_baseCost_of_isZeroRecourse P hs_opt.2).symm.trans heq⟩

/-- Global minimum attainment for P-SCOPF: whenever `{s | IsPSCOPFFeasible P s}` is nonempty,
`eocObjective P` (and `baseCost P`) attains its global minimum `optValPSCOPF P`. -/
theorem exists_isMinOn_pscopf [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hfeas : {s | IsPSCOPFFeasible P s}.Nonempty) :
    ∃ s_opt : CSCOPFSchedule Gen Dem K, IsPSCOPFFeasible P s_opt ∧
      IsMinOn (eocObjective P) {s | IsPSCOPFFeasible P s} s_opt ∧
      eocObjective P s_opt = optValPSCOPF P ∧ baseCost P s_opt = optValPSCOPF P := by
  obtain ⟨s_opt, hs_opt, hmin⟩ := (isCompact_pscopfFeasibleSet P).exists_isMinOn hfeas
    (continuous_eocObjective P).continuousOn
  have heq := (PaperLib.Optimization.sInf_eq_value_of_isMinOn hmin hs_opt).symm
  exact ⟨s_opt, hs_opt, hmin, heq,
    (eocObjective_eq_baseCost_of_isZeroRecourse P hs_opt.2.1).symm.trans heq⟩

end CompactnessAndExistence

/-! ### 5. Optimal-Value Hierarchy: Base SCOPF ≤ C-SCOPF ≤ P-SCOPF and Strict Separation -/

section OptimalValueHierarchy

variable {V E Gen Dem K : Type*}

private lemma bddBelow_of_isZeroRecourse [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) {S : Set (CSCOPFSchedule Gen Dem K)}
    (hS : ∀ s ∈ S, IsBaseStateFeasible P s ∧ IsZeroRecourse s) :
    BddBelow (eocObjective P '' S) :=
  ⟨0, by rintro _ ⟨s, hs, rfl⟩
         rw [eocObjective_eq_baseCost_of_isZeroRecourse P (hS s hs).2]
         exact add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hwf.2.1 g) ((hS s hs).1.2.1 g).1)
           (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hwf.2.2.1 d) ((hS s hs).1.2.2.1 d).1)⟩

private lemma bddBelow_cscopf [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} (hwf : IsWellFormedParams P) :
    BddBelow (eocObjective P '' {s | IsCSCOPFFeasible P s}) :=
  ⟨0, by rintro _ ⟨s, hs, rfl⟩
         linarith [(baseCost_and_recourse_nonneg_of_isCSCOPFFeasible hwf hs).1,
           (baseCost_and_recourse_nonneg_of_isCSCOPFFeasible hwf hs).2.2]⟩

private lemma isCSCOPFFeasible_of_isPSCOPFFeasible [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) (hlim : ∀ k l, P.branchLimitLong k l ≤ P.branchLimitShort k l)
    {s : CSCOPFSchedule Gen Dem K} (hs : IsPSCOPFFeasible P s) : IsCSCOPFFeasible P s := by
  obtain ⟨hbase, ⟨hds, hss, hdl, hsl⟩, hpost⟩ := hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrs, hrl, _, hms, hml⟩ := hwf
  refine ⟨hbase, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [isShortStageFeasible_iff, isStageFeasible_iff]
    simp only [hds, hss, Pi.zero_apply, add_zero, abs_zero, Finset.sum_const_zero]
    rw [← baseNodalInjection_def]
    exact ⟨hbase.1, (hpost k).1, hbase.2.1, fun g ↦ hrs k g, fun d ↦ ⟨le_rfl, (hbase.2.2.1 d).2⟩,
      hms k, fun l ↦
        ⟨by linarith [hlim k l, ((hpost k).2 l).1], ((hpost k).2 l).2.trans (hlim k l)⟩⟩
  · rw [isLongStageFeasible_iff, isStageFeasible_iff]
    simp only [hdl, hsl, Pi.zero_apply, add_zero, abs_zero, Finset.sum_const_zero]
    rw [← baseNodalInjection_def]
    exact ⟨hbase.1, (hpost k).1, hbase.2.1, fun g ↦ hrl k g, fun d ↦ ⟨le_rfl, (hbase.2.2.1 d).2⟩,
      hml k, (hpost k).2⟩

/-- General optimal-value hierarchy `optValBaseSCOPF P ≤ optValCSCOPF P ≤ optValPSCOPF P`: under
`IsWellFormedParams P` and `∀ k l, P.branchLimitLong k l ≤ P.branchLimitShort k l`, relaxing
post-contingency security to Base SCOPF lowers or preserves optimal cost, while restricting C-SCOPF
to purely preventive P-SCOPF raises or preserves optimal cost. -/
theorem scopf_hierarchy_le [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P)
    (hlim : ∀ k l, P.branchLimitLong k l ≤ P.branchLimitShort k l) :
    ({s | IsCSCOPFFeasible P s}.Nonempty → optValBaseSCOPF P ≤ optValCSCOPF P) ∧
    ({s | IsPSCOPFFeasible P s}.Nonempty → optValCSCOPF P ≤ optValPSCOPF P) := by
  refine ⟨fun ⟨s₀, hs₀⟩ ↦ ?_, fun hneP ↦ ?_⟩
  · have hbddB := bddBelow_of_isZeroRecourse hwf (S := {s | IsBaseSCOPFFeasible P s}) fun _ h ↦ h
    rw [optValBaseSCOPF_def, optValCSCOPF_def]; refine le_csInf ⟨_, s₀, hs₀, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    calc sInf (eocObjective P '' {s' | IsBaseSCOPFFeasible P s'})
        ≤ eocObjective P (zeroRecourseSchedule s) := csInf_le hbddB
          ⟨zeroRecourseSchedule s, ⟨hs.1, isZeroRecourse_zeroRecourseSchedule s⟩, rfl⟩
      _ = baseCost P s :=
          eocObjective_eq_baseCost_of_isZeroRecourse P (isZeroRecourse_zeroRecourseSchedule s)
      _ ≤ eocObjective P s := (baseCost_and_recourse_nonneg_of_isCSCOPFFeasible hwf hs).2.2
  · rw [optValCSCOPF_def, optValPSCOPF_def]
    exact PaperLib.Optimization.csInf_le_csInf_of_relaxation
      (fun s hs ↦ isCSCOPFFeasible_of_isPSCOPFFeasible hwf hlim hs) hneP (bddBelow_cscopf hwf)

private lemma triangleGrid_flows_of_balanced {p : Fin 3 → ℝ} (hp : p 0 + p 1 + p 2 = 0) :
    let G := triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    G.ptdfMatrix *ᵥ p =
        ![(2 / 3) * p 1 + (1 / 3) * p 2, (1 / 3) * p 1 + (2 / 3) * p 2,
          (1 / 3) * (p 1 - p 2)] ∧
      postBranchFlows G 0 p = ![0, p 1 + p 2, p 1] := by
  intro G
  have hθ0 : G.fullSusceptanceMatrix *ᵥ
      ![0, (2 / 3) * p 1 + (1 / 3) * p 2, (1 / 3) * p 1 + (2 / 3) * p 2] = p := by
    ext v
    rw [PowerGrid.fullSusceptanceMatrix_def, ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
    fin_cases v <;> simp [G, Fin.sum_univ_three] <;> linarith
  have hbase : G.ptdfMatrix *ᵥ p =
      ![(2 / 3) * p 1 + (1 / 3) * p 2, (1 / 3) * p 1 + (2 / 3) * p 2,
        (1 / 3) * (p 1 - p 2)] := by
    nth_rw 1 [← hθ0]
    rw [PowerGrid.ptdfMatrix_def, PowerGrid.fullSusceptanceMatrix_def,
      ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix
        (by rw [← PowerGrid.fullSusceptanceMatrix_def, ← PowerGrid.susceptanceMatrix_def]
            exact PowerGrid.isUnit_det_susceptanceMatrix_of_isRefConnected
              (triangleGrid_isRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num)))]
    ext l; rw [ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]
    fin_cases l <;> norm_num [G, triangleGrid_fromNode, triangleGrid_toNode,
      triangleGrid_reactance, PowerGrid.susceptance_apply]
    ring
  have hconn0 : G.IsPostRefConnected 0 :=
    triangleGrid_isPostRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num) 0
  have hθ' : G.contFullSusceptanceMatrix 0 *ᵥ ![0, 2 * p 1 + p 2, p 1 + p 2] = p := by
    ext v
    rw [PowerGrid.contFullSusceptanceMatrix_def,
      ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
    fin_cases v <;> simp [G, Fin.sum_univ_three] <;> linarith
  have hpost : postBranchFlows G 0 p = ![0, p 1 + p 2, p 1] := by
    rw [postBranchFlows_of_isPostRefConnected hconn0]; nth_rw 1 [← hθ']
    rw [PowerGrid.contPTDFMatrix_def, PowerGrid.contFullSusceptanceMatrix_def,
      ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix
        (by rw [← PowerGrid.contFullSusceptanceMatrix_def, ← PowerGrid.contSusceptanceMatrix_def]
            exact (G.isUnit_det_contSusceptanceMatrix_iff_isPostRefConnected 0).mpr hconn0)]
    ext l; rw [ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]
    fin_cases l <;> norm_num [G, triangleGrid_fromNode, triangleGrid_toNode,
      triangleGrid_reactance, PowerGrid.contSusceptance_apply, PowerGrid.susceptance_apply]
    ring
  exact ⟨hbase, hpost⟩

/-- Meshed three-bus benchmark parameters on `triangleGrid 1 1 1` exhibiting strict three-way
separation between Base SCOPF (`2`), two-stage C-SCOPF (`17 / 5`), and Preventive SCOPF (`24 / 5`)
under single-branch outage `0 : 1 → 0`. -/
@[expose] noncomputable def triangleHierarchyParams :
    CSCOPFParams (Fin 3) (Fin 3) (Fin 2) (Fin 1) (Fin 1) where
  grid := triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  genBus := ![1, 0]; demBus := fun _ ↦ 0; outageBranch := fun _ ↦ 0
  genCost := ![1, 3]; vollPre := fun _ ↦ 100; prob := fun _ ↦ 1 / 2
  redispatchCostShort := fun _ _ ↦ 1; redispatchCostLong := fun _ _ ↦ 1
  vollShort := fun _ _ ↦ 50; vollLong := fun _ _ ↦ 50
  genMax := ![5, 5]; demand := fun _ ↦ 2
  branchLimitBase := ![2, 2, 2]; branchLimitShort := fun _ ↦ ![2, 2, 2]
  branchLimitLong := fun _ ↦ ![3 / 5, 3 / 5, 3 / 5]
  rampLimitShort := fun _ ↦ ![0, 0]; rampLimitLong := fun _ ↦ ![7 / 5, 7 / 5]
  maxLoadShedBase := 0; maxLoadShedShort := fun _ ↦ 0; maxLoadShedLong := fun _ ↦ 0

/-- Strict three-way optimal-value separation on `triangleHierarchyParams`:
`optValBaseSCOPF = 2 < optValCSCOPF = 17 / 5 < optValPSCOPF = 24 / 5`. -/
theorem triangleHierarchy_strict_separation :
    let P := triangleHierarchyParams
    IsWellFormedParams P ∧
      optValBaseSCOPF P = 2 ∧ optValCSCOPF P = 17 / 5 ∧ optValPSCOPF P = 24 / 5 ∧
      optValBaseSCOPF P < optValCSCOPF P ∧ optValCSCOPF P < optValPSCOPF P := by
  intro P
  have hPgrid : P.grid = triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num) := rfl
  have hconn0 : P.grid.IsPostRefConnected 0 :=
    triangleGrid_isPostRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num) 0
  have hwf : IsWellFormedParams P := by
    dsimp only [P, triangleHierarchyParams, isWellFormedParams_iff]
    refine ⟨triangleGrid_isRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    norm_num; exact ⟨fun l ↦ by fin_cases l <;> norm_num, fun l ↦ by fin_cases l <;> norm_num⟩
  have hinj_eq : ∀ ug : Fin 2 → ℝ, ug 0 + ug 1 = 2 →
      nodalInjection P.genBus P.demBus P.demand ug 0 = ![-(ug 0), ug 0, 0] := by
    intro ug hbal; ext v
    fin_cases v <;> simp [P, triangleHierarchyParams, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  have hbase_of : ∀ u : ℝ, 0 ≤ u → u ≤ 2 →
      IsBaseStateFeasible P ⟨![u, 2 - u], 0, 0, 0, 0, 0⟩ := by
    intro u hu₀ hu₂
    have hfl : baseBranchFlows P ⟨![u, 2 - u], 0, 0, 0, 0, 0⟩ =
        ![(2 / 3) * u + (1 / 3) * 0, (1 / 3) * u + (2 / 3) * 0, (1 / 3) * (u - 0)] := by
      rw [baseBranchFlows_def, baseNodalInjection_def]; dsimp only
      rw [hinj_eq _ (by simp), hPgrid]; exact (triangleGrid_flows_of_balanced (by simp)).1
    refine ⟨by simp [P, triangleHierarchyParams, Fin.sum_univ_two],
      fun g ↦ by fin_cases g <;> simp [P, triangleHierarchyParams] <;> constructor <;> linarith,
      fun d ↦ by fin_cases d; norm_num [P, triangleHierarchyParams],
      by norm_num [P, triangleHierarchyParams], fun l ↦ ?_⟩
    rw [hfl]; fin_cases l <;> simp [P, triangleHierarchyParams] <;> constructor <;> linarith
  have hbddBase := bddBelow_of_isZeroRecourse hwf (S := {s | IsBaseSCOPFFeasible P s}) fun _ h ↦ h
  have hbddPSCOPF := bddBelow_of_isZeroRecourse hwf (S := {s | IsPSCOPFFeasible P s})
    fun _ h ↦ ⟨h.1, h.2.1⟩
  let sBase : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) := ⟨![2, 0], 0, 0, 0, 0, 0⟩
  have hsBase : IsBaseSCOPFFeasible P sBase :=
    ⟨by simpa [sBase] using hbase_of 2 (by norm_num) le_rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  have hvalBase : optValBaseSCOPF P = 2 := by
    rw [optValBaseSCOPF_def]; refine le_antisymm ?_ (le_csInf ⟨_, sBase, hsBase, rfl⟩ ?_)
    · exact (csInf_le hbddBase ⟨sBase, hsBase, rfl⟩).trans_eq
        (by simp [P, triangleHierarchyParams, sBase, Fin.sum_univ_two])
    · rintro _ ⟨s, hs, rfl⟩
      have hsd : s.shedBase 0 = 0 :=
        le_antisymm (by simpa [P, triangleHierarchyParams] using hs.1.2.2.2.1) (hs.1.2.2.1 0).1
      have hbal : s.genBase 0 + s.genBase 1 = 2 := by
        simpa [P, triangleHierarchyParams, Fin.sum_univ_two, hsd] using hs.1.1
      rw [eocObjective_eq_baseCost_of_isZeroRecourse P hs.2]
      simp only [baseCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, hsd, mul_zero, add_zero]
      change 1 * s.genBase 0 + 3 * s.genBase 1 ≥ 2; linarith [(hs.1.2.1 0).1, (hs.1.2.1 1).1]
  let sCSCOPF : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) :=
    ⟨![2, 0], 0, 0, 0, fun _ ↦ ![-7 / 5, 7 / 5], 0⟩
  have hsCSCOPF : IsCSCOPFFeasible P sCSCOPF := by
    refine ⟨hsBase.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · rcases Subsingleton.elim k 0 with rfl
      rw [isShortStageFeasible_iff, isStageFeasible_iff]
      have hinj : nodalInjection P.genBus P.demBus P.demand
          (sCSCOPF.genBase + sCSCOPF.genDeltaShort 0)
          (sCSCOPF.shedBase + sCSCOPF.shedShort 0) = ![-(2 : ℝ), 2, 0] := by
        simpa [sCSCOPF] using hinj_eq ![2, 0] (by norm_num)
      have hout : P.outageBranch 0 = 0 := rfl
      rw [hinj, hout, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]
      refine ⟨by norm_num [P, triangleHierarchyParams, sCSCOPF, Fin.sum_univ_two],
        fun v hv ↦ absurd (hconn0 v) hv,
        fun g ↦ by fin_cases g <;> norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun g ↦ by fin_cases g <;> norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun d ↦ by fin_cases d; norm_num [P, triangleHierarchyParams, sCSCOPF],
        by norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun l ↦ by fin_cases l <;> norm_num [P, triangleHierarchyParams]⟩
    · rcases Subsingleton.elim k 0 with rfl
      rw [isLongStageFeasible_iff, isStageFeasible_iff]
      have hinj : nodalInjection P.genBus P.demBus P.demand
          (sCSCOPF.genBase + sCSCOPF.genDeltaLong 0)
          (sCSCOPF.shedBase + sCSCOPF.shedLong 0) = ![-(3 / 5 : ℝ), 3 / 5, 0] := by
        have hgl : sCSCOPF.genBase + sCSCOPF.genDeltaLong 0 = ![3 / 5, 7 / 5] := by
          ext g; fin_cases g <;> norm_num [sCSCOPF]
        have hsl : sCSCOPF.shedBase + sCSCOPF.shedLong 0 = 0 := by simp [sCSCOPF]
        rw [hgl, hsl]; simpa using hinj_eq ![3 / 5, 7 / 5] (by norm_num)
      have hout : P.outageBranch 0 = 0 := rfl
      rw [hinj, hout, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]
      refine ⟨by norm_num [P, triangleHierarchyParams, sCSCOPF, Fin.sum_univ_two],
        fun v hv ↦ absurd (hconn0 v) hv,
        fun g ↦ by fin_cases g <;> norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun g ↦ by fin_cases g <;> norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun d ↦ by fin_cases d; norm_num [P, triangleHierarchyParams, sCSCOPF],
        by norm_num [P, triangleHierarchyParams, sCSCOPF],
        fun l ↦ by fin_cases l <;> norm_num [P, triangleHierarchyParams]⟩
  have hvalCSCOPF : optValCSCOPF P = 17 / 5 := by
    rw [optValCSCOPF_def]; refine le_antisymm ?_ (le_csInf ⟨_, sCSCOPF, hsCSCOPF, rfl⟩ ?_)
    · exact (csInf_le (bddBelow_cscopf hwf) ⟨sCSCOPF, hsCSCOPF, rfl⟩).trans_eq (by
        simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
          stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        norm_num [P, triangleHierarchyParams, sCSCOPF])
    · rintro _ ⟨s, hs, rfl⟩
      have hsd0 : s.shedBase 0 = 0 :=
        le_antisymm (by simpa [P, triangleHierarchyParams] using hs.1.2.2.2.1) (hs.1.2.2.1 0).1
      have hsdL : s.shedLong 0 0 = 0 :=
        le_antisymm (by simpa [P, triangleHierarchyParams] using (hs.2.2 0).2.2.2.2.2.1)
          ((hs.2.2 0).2.2.2.2.1 0).1
      have hbal0 : s.genBase 0 + s.genBase 1 = 2 := by
        simpa [P, triangleHierarchyParams, Fin.sum_univ_two, hsd0] using hs.1.1
      have hbalL : (s.genBase 0 + s.genDeltaLong 0 0) + (s.genBase 1 + s.genDeltaLong 0 1) = 2 := by
        simpa [P, triangleHierarchyParams, Fin.sum_univ_two, hsd0, hsdL] using (hs.2.2 0).1
      have hflL : postBranchFlows P.grid 0 (nodalInjection P.genBus P.demBus P.demand
          (s.genBase + s.genDeltaLong 0) (s.shedBase + s.shedLong 0)) 1 =
          s.genBase 0 + s.genDeltaLong 0 0 := by
        have hinj : nodalInjection P.genBus P.demBus P.demand
            (s.genBase + s.genDeltaLong 0) (s.shedBase + s.shedLong 0) =
            ![-(s.genBase 0 + s.genDeltaLong 0 0), s.genBase 0 + s.genDeltaLong 0 0, 0] := by
          convert hinj_eq (s.genBase + s.genDeltaLong 0) hbalL using 2
          ext d; fin_cases d; simp [hsd0, hsdL]
        rw [hinj, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]; simp
      have hlim1 : s.genBase 0 + s.genDeltaLong 0 0 ≤ 3 / 5 := by
        have htmp := ((hs.2.2 0).2.2.2.2.2.2 1).2
        change postBranchFlows P.grid 0 (nodalInjection P.genBus P.demBus P.demand
          (s.genBase + s.genDeltaLong 0) (s.shedBase + s.shedLong 0)) 1 ≤ 3 / 5 at htmp
        rw [hflL] at htmp; exact htmp
      have h1 : s.genBase 0 - 3 / 5 ≤ |s.genDeltaLong 0 0| := le_trans (by linarith) (neg_le_abs _)
      have h2 : s.genBase 0 - 3 / 5 ≤ |s.genDeltaLong 0 1| := le_trans (by linarith) (le_abs_self _)
      simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
        stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]
      have hnonnegS : 0 ≤ (1 : ℝ) * |s.genDeltaShort 0 0| + 1 * |s.genDeltaShort 0 1| +
          50 * s.shedShort 0 0 := by have := ((hs.2.1 0).2.2.2.2.1 0).1; positivity
      have hub0 : s.genBase 0 ≤ 2 := by linarith [(hs.1.2.1 1).1]
      change (1 * s.genBase 0 + 3 * s.genBase 1 + 100 * s.shedBase 0) +
        (1 / 2) * ((1 * |s.genDeltaShort 0 0| + 1 * |s.genDeltaShort 0 1| + 50 * s.shedShort 0 0) +
          (1 * |s.genDeltaLong 0 0| + 1 * |s.genDeltaLong 0 1| + 50 * s.shedLong 0 0)) ≥ 17 / 5
      rw [hsd0, hsdL]; linarith
  let sPSCOPF : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) := ⟨![3 / 5, 7 / 5], 0, 0, 0, 0, 0⟩
  have hsPSCOPF : IsPSCOPFFeasible P sPSCOPF := by
    have hinj : baseNodalInjection P sPSCOPF = ![-(3 / 5 : ℝ), 3 / 5, 0] := by
      rw [baseNodalInjection_def]; simpa [sPSCOPF] using hinj_eq ![3 / 5, 7 / 5] (by norm_num)
    have hbP : IsBaseStateFeasible P sPSCOPF := by
      convert hbase_of (3 / 5) (by norm_num) (by norm_num) using 2
      ext g; fin_cases g <;> norm_num [sPSCOPF]
    refine ⟨hbP, ⟨rfl, rfl, rfl, rfl⟩, fun k ↦ ?_⟩
    rcases Subsingleton.elim k 0 with rfl
    refine ⟨fun v hv ↦ absurd (hconn0 v) hv, fun l ↦ ?_⟩
    change -P.branchLimitLong 0 l ≤ postBranchFlows P.grid 0 (baseNodalInjection P sPSCOPF) l ∧
      postBranchFlows P.grid 0 (baseNodalInjection P sPSCOPF) l ≤ P.branchLimitLong 0 l
    rw [hinj, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]
    fin_cases l <;> norm_num [P, triangleHierarchyParams]
  have hvalPSCOPF : optValPSCOPF P = 24 / 5 := by
    rw [optValPSCOPF_def]; refine le_antisymm ?_ (le_csInf ⟨_, sPSCOPF, hsPSCOPF, rfl⟩ ?_)
    · exact (csInf_le hbddPSCOPF ⟨sPSCOPF, hsPSCOPF, rfl⟩).trans_eq (by
        simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
          stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        norm_num [P, triangleHierarchyParams, sPSCOPF])
    · rintro _ ⟨s, hs, rfl⟩
      have hsd : s.shedBase 0 = 0 :=
        le_antisymm (by simpa [P, triangleHierarchyParams] using hs.1.2.2.2.1) (hs.1.2.2.1 0).1
      have hbal : s.genBase 0 + s.genBase 1 = 2 := by
        simpa [P, triangleHierarchyParams, Fin.sum_univ_two, hsd] using hs.1.1
      have hshed0 : s.shedBase = 0 := by ext d; fin_cases d; exact hsd
      have hfl1 : postBranchFlows P.grid 0 (baseNodalInjection P s) 1 = s.genBase 0 := by
        have hinj : baseNodalInjection P s = ![-(s.genBase 0), s.genBase 0, 0] := by
          rw [baseNodalInjection_def, hshed0]; exact hinj_eq s.genBase hbal
        rw [hinj, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]; simp
      have hlim1 : s.genBase 0 ≤ 3 / 5 := by
        have htmp := ((hs.2.2 0).2 1).2
        change postBranchFlows P.grid 0 (baseNodalInjection P s) 1 ≤ 3 / 5 at htmp
        rw [hfl1] at htmp; exact htmp
      rw [eocObjective_eq_baseCost_of_isZeroRecourse P hs.2.1]
      simp only [baseCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, hsd, mul_zero, add_zero]
      change 1 * s.genBase 0 + 3 * s.genBase 1 ≥ 24 / 5; linarith
  exact ⟨hwf, hvalBase, hvalCSCOPF, hvalPSCOPF, by linarith, by linarith⟩

end OptimalValueHierarchy

/-! ### 6. Sensitivity Analysis and Comparative Statics (Subsection IV-B) -/

section SensitivityAnalysis

variable {V E Gen Dem K : Type*}

/-- Trade-off between pre-contingency base cost and expected post-contingency recourse cost. -/
theorem baseCost_lt_of_expectedRecourseCost_lt [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) {s₁ s₂ : CSCOPFSchedule Gen Dem K}
    (heoc : eocObjective P s₁ ≤ eocObjective P s₂)
    (hrec : expectedRecourseCost P s₂ < expectedRecourseCost P s₁) :
    baseCost P s₁ < baseCost P s₂ := by
  rw [eocObjective_apply P, eocObjective_apply P] at heoc; linarith

/-- Pointwise domination of objective probabilities and costs (`P₁ ≤ P₂`) with identical network
and physical/policy limits. -/
@[expose] def HasCostDomination (P₁ P₂ : CSCOPFParams V E Gen Dem K) : Prop :=
  P₁.grid = P₂.grid ∧ P₁.genBus = P₂.genBus ∧ P₁.demBus = P₂.demBus ∧
    P₁.outageBranch = P₂.outageBranch ∧ P₁.genMax = P₂.genMax ∧ P₁.demand = P₂.demand ∧
    P₁.branchLimitBase = P₂.branchLimitBase ∧ P₁.branchLimitShort = P₂.branchLimitShort ∧
    P₁.branchLimitLong = P₂.branchLimitLong ∧ P₁.rampLimitShort = P₂.rampLimitShort ∧
    P₁.rampLimitLong = P₂.rampLimitLong ∧ P₁.maxLoadShedBase = P₂.maxLoadShedBase ∧
    P₁.maxLoadShedShort = P₂.maxLoadShedShort ∧ P₁.maxLoadShedLong = P₂.maxLoadShedLong ∧
    (∀ g, P₁.genCost g ≤ P₂.genCost g) ∧ (∀ d, P₁.vollPre d ≤ P₂.vollPre d) ∧
    (∀ k, P₁.prob k ≤ P₂.prob k) ∧
    (∀ k g, P₁.redispatchCostShort k g ≤ P₂.redispatchCostShort k g) ∧
    (∀ k g, P₁.redispatchCostLong k g ≤ P₂.redispatchCostLong k g) ∧
    (∀ k d, P₁.vollShort k d ≤ P₂.vollShort k d) ∧
    (∀ k d, P₁.vollLong k d ≤ P₂.vollLong k d)

/-- Monotonicity of `optValCSCOPF` in contingency probabilities $\pi^k$, VOLL, and post-contingency
redispatch costs. -/
theorem optValCSCOPF_mono_of_hasCostDomination [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P₁ P₂ : CSCOPFParams V E Gen Dem K}
    (hwf₁ : IsWellFormedParams P₁) (hdom : HasCostDomination P₁ P₂)
    (hne₂ : {s | IsCSCOPFFeasible P₂ s}.Nonempty) :
    optValCSCOPF P₁ ≤ optValCSCOPF P₂ := by
  obtain ⟨hg, hgb, hdb, hob, hgm, hdem, hblb, hbls, hbll, hrls, hrll, hmsb, hmss, hmsl,
    hcg, hvp, hpr, hrcs, hrcl, hvs, hvl⟩ := hdom
  have hfeas_eq : ∀ s, IsCSCOPFFeasible P₂ s → IsCSCOPFFeasible P₁ s := by
    intro s hs; have heq : IsCSCOPFFeasible P₁ s = IsCSCOPFFeasible P₂ s := by
      simp only [IsCSCOPFFeasible_def, IsBaseStateFeasible_def, IsShortStageFeasible_def,
        IsLongStageFeasible_def, IsStageFeasible_def, baseBranchFlows_def, baseNodalInjection_def,
        hg, hgb, hdb, hob, hgm, hdem, hblb, hbls, hbll, hrls, hrll, hmsb, hmss, hmsl]
    exact heq.mpr hs
  have hobj_le : ∀ s, IsCSCOPFFeasible P₂ s → eocObjective P₁ s ≤ eocObjective P₂ s := by
    intro s hs; have hs₁ := hfeas_eq s hs
    rw [eocObjective_apply, eocObjective_apply, baseCost_apply, baseCost_apply,
      expectedRecourseCost_apply, expectedRecourseCost_apply]
    refine add_le_add (add_le_add
      (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hcg g) (hs₁.1.2.1 g).1)
      (Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (hvp d) (hs₁.1.2.2.1 d).1))
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul (hpr k) (add_le_add (add_le_add
        (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hrcs k g) (abs_nonneg _))
        (Finset.sum_le_sum fun d _ ↦
          mul_le_mul_of_nonneg_right (hvs k d) ((hs₁.2.1 k).2.2.2.2.1 d).1))
        (add_le_add
          (Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hrcl k g) (abs_nonneg _))
          (Finset.sum_le_sum fun d _ ↦
            mul_le_mul_of_nonneg_right (hvl k d) ((hs₁.2.2 k).2.2.2.2.1 d).1)))
        (add_nonneg (add_nonneg
          (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hwf₁.2.2.2.2.1 k g) (abs_nonneg _))
          (Finset.sum_nonneg fun d _ ↦
            mul_nonneg (hwf₁.2.2.2.2.2.2.1 k d) ((hs₁.2.1 k).2.2.2.2.1 d).1))
          (add_nonneg
            (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hwf₁.2.2.2.2.2.1 k g) (abs_nonneg _))
            (Finset.sum_nonneg fun d _ ↦
              mul_nonneg (hwf₁.2.2.2.2.2.2.2.1 k d) ((hs₁.2.2 k).2.2.2.2.1 d).1)))
        (le_trans (hwf₁.2.2.2.1 k) (hpr k)))
  rw [optValCSCOPF_def, optValCSCOPF_def]
  refine le_csInf ⟨_, hne₂.choose, hne₂.choose_spec, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (csInf_le (bddBelow_cscopf hwf₁) ⟨s, hfeas_eq s hs, rfl⟩).trans (hobj_le s hs)

/-- Pointwise relaxation of capacity, thermal, ramping, and load-shedding limits (`P₁ ≤ P₂`) with
identical network and cost/probability parameters. -/
@[expose] def HasLimitRelaxation (P₁ P₂ : CSCOPFParams V E Gen Dem K) : Prop :=
  P₁.grid = P₂.grid ∧ P₁.genBus = P₂.genBus ∧ P₁.demBus = P₂.demBus ∧
    P₁.outageBranch = P₂.outageBranch ∧ P₁.genCost = P₂.genCost ∧ P₁.vollPre = P₂.vollPre ∧
    P₁.prob = P₂.prob ∧ P₁.redispatchCostShort = P₂.redispatchCostShort ∧
    P₁.redispatchCostLong = P₂.redispatchCostLong ∧ P₁.vollShort = P₂.vollShort ∧
    P₁.vollLong = P₂.vollLong ∧ P₁.demand = P₂.demand ∧
    (∀ g, P₁.genMax g ≤ P₂.genMax g) ∧
    (∀ l, P₁.branchLimitBase l ≤ P₂.branchLimitBase l) ∧
    (∀ k l, P₁.branchLimitShort k l ≤ P₂.branchLimitShort k l) ∧
    (∀ k l, P₁.branchLimitLong k l ≤ P₂.branchLimitLong k l) ∧
    (∀ k g, P₁.rampLimitShort k g ≤ P₂.rampLimitShort k g) ∧
    (∀ k g, P₁.rampLimitLong k g ≤ P₂.rampLimitLong k g) ∧
    P₁.maxLoadShedBase ≤ P₂.maxLoadShedBase ∧
    (∀ k, P₁.maxLoadShedShort k ≤ P₂.maxLoadShedShort k) ∧
    (∀ k, P₁.maxLoadShedLong k ≤ P₂.maxLoadShedLong k)

/-- Antitonicity of `optValCSCOPF` in emergency branch thermal limits $b^{k1}, b^{k2}$, generator
ramping limits $\Delta u^k$, and load-shedding cap $\Gamma$. -/
theorem optValCSCOPF_antitone_of_hasLimitRelaxation [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E] {P₁ P₂ : CSCOPFParams V E Gen Dem K}
    (hwf₂ : IsWellFormedParams P₂) (hrel : HasLimitRelaxation P₁ P₂)
    (hne₁ : {s | IsCSCOPFFeasible P₁ s}.Nonempty) :
    optValCSCOPF P₂ ≤ optValCSCOPF P₁ := by
  obtain ⟨hg, hgb, hdb, hob, hcg, hvp, hpr, hrcs, hrcl, hvs, hvl, hdem,
    hgm, hblb, hbls, hbll, hrls, hrll, hmsb, hmss, hmsl⟩ := hrel
  have hobj_eq : eocObjective P₂ = eocObjective P₁ := by
    ext s; simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
      stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, hcg, hvp, hpr, hrcs, hrcl,
      hvs, hvl]
  have hsub : {s | IsCSCOPFFeasible P₁ s} ⊆ {s | IsCSCOPFFeasible P₂ s} := by
    intro s hs; have h0 := hs.1
    simp only [IsBaseStateFeasible_def, baseBranchFlows_def, baseNodalInjection_def,
      hg, hgb, hdb, hdem] at h0 ⊢
    refine ⟨⟨h0.1, fun g ↦ ⟨(h0.2.1 g).1, (h0.2.1 g).2.trans (hgm g)⟩, h0.2.2.1,
        h0.2.2.2.1.trans hmsb, fun l ↦ by
          simp only [baseBranchFlows_def, baseNodalInjection_def]
          exact ⟨by linarith [hblb l, (h0.2.2.2.2 l).1], (h0.2.2.2.2 l).2.trans (hblb l)⟩⟩,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hs.2.1 k
      simp only [IsShortStageFeasible_def, IsStageFeasible_def, hg, hgb, hdb, hob, hdem] at hk ⊢
      exact ⟨hk.1, hk.2.1, fun g ↦ ⟨(hk.2.2.1 g).1, (hk.2.2.1 g).2.trans (hgm g)⟩,
        fun g ↦ (hk.2.2.2.1 g).trans (hrls k g), hk.2.2.2.2.1, hk.2.2.2.2.2.1.trans (hmss k),
        fun l ↦ ⟨by linarith [hbls k l, (hk.2.2.2.2.2.2 l).1],
          (hk.2.2.2.2.2.2 l).2.trans (hbls k l)⟩⟩
    · have hk := hs.2.2 k
      simp only [IsLongStageFeasible_def, IsStageFeasible_def, hg, hgb, hdb, hob, hdem] at hk ⊢
      exact ⟨hk.1, hk.2.1, fun g ↦ ⟨(hk.2.2.1 g).1, (hk.2.2.1 g).2.trans (hgm g)⟩,
        fun g ↦ (hk.2.2.2.1 g).trans (hrll k g), hk.2.2.2.2.1, hk.2.2.2.2.2.1.trans (hmsl k),
        fun l ↦ ⟨by linarith [hbll k l, (hk.2.2.2.2.2.2 l).1],
          (hk.2.2.2.2.2.2 l).2.trans (hbll k l)⟩⟩
  rw [optValCSCOPF_def, optValCSCOPF_def, ← hobj_eq]
  exact PaperLib.Optimization.csInf_le_csInf_of_relaxation hsub hne₁ (bddBelow_cscopf hwf₂)

/-- Scale post-contingency VOLL parameters (`vollShort`, `vollLong`) uniformly by `α`. -/
@[expose]
def withScaledVOLL (P : CSCOPFParams V E Gen Dem K) (α : ℝ) : CSCOPFParams V E Gen Dem K :=
  { P with vollShort := fun k d ↦ α * P.vollShort k d, vollLong := fun k d ↦ α * P.vollLong k d }
section ScaledVOLL
variable (P : CSCOPFParams V E Gen Dem K) (α : ℝ)
@[simp, grind =] theorem withScaledVOLL_genCost : (withScaledVOLL P α).genCost = P.genCost := rfl
@[simp, grind =] theorem withScaledVOLL_vollPre : (withScaledVOLL P α).vollPre = P.vollPre := rfl
@[simp, grind =] theorem withScaledVOLL_prob : (withScaledVOLL P α).prob = P.prob := rfl
@[simp, grind =] theorem withScaledVOLL_redispatchCostShort :
    (withScaledVOLL P α).redispatchCostShort = P.redispatchCostShort := rfl
@[simp, grind =] theorem withScaledVOLL_redispatchCostLong :
    (withScaledVOLL P α).redispatchCostLong = P.redispatchCostLong := rfl
@[simp, grind =] theorem withScaledVOLL_vollShort (k : K) (d : Dem) :
    (withScaledVOLL P α).vollShort k d = α * P.vollShort k d := rfl
@[simp, grind =] theorem withScaledVOLL_vollLong (k : K) (d : Dem) :
    (withScaledVOLL P α).vollLong k d = α * P.vollLong k d := rfl
end ScaledVOLL

/-- Unit-scale expected post-contingency Cost of Energy Not Served (CENS). -/
@[expose] def expectedPostCENS [Fintype Dem] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : ℝ :=
  ∑ k : K, P.prob k *
    (∑ d : Dem, P.vollShort k d * s.shedShort k d + ∑ d : Dem, P.vollLong k d * s.shedLong k d)
theorem expectedPostCENS_def [Fintype Dem] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    expectedPostCENS P s = ∑ k : K, P.prob k *
      (∑ d : Dem, P.vollShort k d * s.shedShort k d + ∑ d : Dem, P.vollLong k d * s.shedLong k d) :=
  rfl

/-- Expected post-contingency generator redispatch cost across all contingencies. -/
@[expose] def expectedRedispatchCost [Fintype Gen] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) : ℝ :=
  ∑ k : K, P.prob k *
    (∑ g : Gen, P.redispatchCostShort k g * |s.genDeltaShort k g| +
      ∑ g : Gen, P.redispatchCostLong k g * |s.genDeltaLong k g|)
theorem expectedRedispatchCost_def [Fintype Gen] [Fintype K] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    expectedRedispatchCost P s = ∑ k : K, P.prob k *
      (∑ g : Gen, P.redispatchCostShort k g * |s.genDeltaShort k g| +
        ∑ g : Gen, P.redispatchCostLong k g * |s.genDeltaLong k g|) := rfl

private lemma eocObjective_withScaledVOLL [Fintype Gen] [Fintype Dem] [Fintype K]
    (P : CSCOPFParams V E Gen Dem K) (α : ℝ) (s : CSCOPFSchedule Gen Dem K) :
    eocObjective (withScaledVOLL P α) s =
      (baseCost P s + expectedRedispatchCost P s) + α * expectedPostCENS P s := by
  simp only [eocObjective_apply, expectedRecourseCost_apply,
    stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, expectedRedispatchCost_def,
    expectedPostCENS_def, withScaledVOLL_prob, withScaledVOLL_redispatchCostShort,
    withScaledVOLL_redispatchCostLong, withScaledVOLL_vollShort, withScaledVOLL_vollLong]
  rw [add_assoc]; congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]; ring

/-- Revealed-preference comparative statics in VOLL (Figs. 5 and 7): as post-contingency VOLL scales
up (`0 ≤ α₁`, `α₁ < α₂`), optimal expected post-contingency CENS is antitone while optimal
pre-contingency base plus redispatch cost (and `baseCost` alone when redispatch costs vanish) is
monotone. -/
theorem postCENS_antitone_and_baseCost_mono_voll [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    (P : CSCOPFParams V E Gen Dem K) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂)
    {s₁ s₂ : CSCOPFSchedule Gen Dem K}
    (hs₁ : IsCSCOPFFeasible P s₁) (hs₂ : IsCSCOPFFeasible P s₂)
    (hmin₁ : IsMinOn (eocObjective (withScaledVOLL P α₁)) {s | IsCSCOPFFeasible P s} s₁)
    (hmin₂ : IsMinOn (eocObjective (withScaledVOLL P α₂)) {s | IsCSCOPFFeasible P s} s₂) :
    expectedPostCENS P s₂ ≤ expectedPostCENS P s₁ ∧
      baseCost P s₁ + expectedRedispatchCost P s₁ ≤
        baseCost P s₂ + expectedRedispatchCost P s₂ := by
  have h1 : eocObjective (withScaledVOLL P α₁) s₁ ≤ eocObjective (withScaledVOLL P α₁) s₂ :=
    hmin₁ hs₂
  have h2 : eocObjective (withScaledVOLL P α₂) s₂ ≤ eocObjective (withScaledVOLL P α₂) s₁ :=
    hmin₂ hs₁
  rw [eocObjective_withScaledVOLL, eocObjective_withScaledVOLL] at h1 h2
  have hdiff : 0 < α₂ - α₁ := sub_pos.mpr hα
  exact ⟨by nlinarith, by nlinarith⟩

/-- Set a uniform system policy load-shedding cap `Γ` across pre- and post-contingency stages. -/
@[expose] def withUniformLoadShedCap (P : CSCOPFParams V E Gen Dem K) (Γ : ℝ) :
    CSCOPFParams V E Gen Dem K :=
  { P with maxLoadShedBase := Γ, maxLoadShedShort := fun _ ↦ Γ, maxLoadShedLong := fun _ ↦ Γ }
@[simp, grind =] theorem withUniformLoadShedCap_maxLoadShedBase (P : CSCOPFParams V E Gen Dem K)
    (Γ : ℝ) : (withUniformLoadShedCap P Γ).maxLoadShedBase = Γ := rfl
@[simp, grind =] theorem withUniformLoadShedCap_maxLoadShedShort (P : CSCOPFParams V E Gen Dem K)
    (Γ : ℝ) (k : K) : (withUniformLoadShedCap P Γ).maxLoadShedShort k = Γ := rfl
@[simp, grind =] theorem withUniformLoadShedCap_maxLoadShedLong (P : CSCOPFParams V E Gen Dem K)
    (Γ : ℝ) (k : K) : (withUniformLoadShedCap P Γ).maxLoadShedLong k = Γ := rfl

private lemma isCSCOPFFeasible_withUniformLoadShedCap_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) {Γ : ℝ}
    (hΓ : ∑ d : Dem, P.demand d ≤ Γ) (s : CSCOPFSchedule Gen Dem K) :
    IsCSCOPFFeasible (withUniformLoadShedCap P Γ) s ↔
      IsCSCOPFFeasible (withUniformLoadShedCap P (∑ d : Dem, P.demand d)) s := by
  simp only [IsCSCOPFFeasible_def, IsBaseStateFeasible_def, IsShortStageFeasible_def,
    IsLongStageFeasible_def, IsStageFeasible_def, baseBranchFlows_def, baseNodalInjection_def,
    withUniformLoadShedCap_maxLoadShedBase, withUniformLoadShedCap_maxLoadShedShort,
    withUniformLoadShedCap_maxLoadShedLong]
  dsimp only [withUniformLoadShedCap]
  refine ⟨fun ⟨⟨hb1, hb2, hb3, _, hb5⟩, hs, hl⟩ ↦ ⟨⟨hb1, hb2, hb3,
      Finset.sum_le_sum fun d _ ↦ (hb3 d).2, hb5⟩,
    fun k ↦ let ⟨h1, h2, h3, h4, h5, _, h7⟩ := hs k; ⟨h1, h2, h3, h4, h5,
      Finset.sum_le_sum fun d _ ↦ by linarith [(hb3 d).1, (h5 d).2], h7⟩,
    fun k ↦ let ⟨h1, h2, h3, h4, h5, _, h7⟩ := hl k; ⟨h1, h2, h3, h4, h5,
      Finset.sum_le_sum fun d _ ↦ by linarith [(hb3 d).1, (h5 d).2], h7⟩⟩,
    fun ⟨⟨hb1, hb2, hb3, hb4, hb5⟩, hs, hl⟩ ↦ ⟨⟨hb1, hb2, hb3, hb4.trans hΓ, hb5⟩,
      fun k ↦ let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs k; ⟨h1, h2, h3, h4, h5, h6.trans hΓ, h7⟩,
      fun k ↦ let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hl k; ⟨h1, h2, h3, h4, h5, h6.trans hΓ, h7⟩⟩⟩

/-- Load-shedding cap saturation (Fig. 6 plateau): whenever $\Gamma \ge \sum_{d \in \mathcal{D}}
\overline{h}_d^0$, the load-shedding cap constraints are inactive and `optValCSCOPF` is independent
of $\Gamma$. -/
theorem cscopf_gamma_saturation_of_sum_demand_le [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) {Γ₁ Γ₂ : ℝ}
    (hΓ₁ : ∑ d : Dem, P.demand d ≤ Γ₁) (hΓ₂ : ∑ d : Dem, P.demand d ≤ Γ₂) :
    (∀ s, IsCSCOPFFeasible (withUniformLoadShedCap P Γ₁) s ↔
      IsCSCOPFFeasible (withUniformLoadShedCap P Γ₂) s) ∧
      optValCSCOPF (withUniformLoadShedCap P Γ₁) = optValCSCOPF (withUniformLoadShedCap P Γ₂) := by
  have hiff : ∀ s, IsCSCOPFFeasible (withUniformLoadShedCap P Γ₁) s ↔
      IsCSCOPFFeasible (withUniformLoadShedCap P Γ₂) s := fun s ↦
    (isCSCOPFFeasible_withUniformLoadShedCap_iff P hΓ₁ s).trans
      (isCSCOPFFeasible_withUniformLoadShedCap_iff P hΓ₂ s).symm
  have hset : {s | IsCSCOPFFeasible (withUniformLoadShedCap P Γ₁) s} =
      {s | IsCSCOPFFeasible (withUniformLoadShedCap P Γ₂) s} := Set.ext hiff
  refine ⟨hiff, ?_⟩; rw [optValCSCOPF_def, optValCSCOPF_def, hset]; rfl

/-- Parametric three-bus sensitivity benchmark on `triangleGrid 1 1 1` with load-shedding cap `Γ`
and long-term VOLL `v`. -/
@[expose] noncomputable def triangleSensitivityParams (Γ v : ℝ) :
    CSCOPFParams (Fin 3) (Fin 3) (Fin 2) (Fin 1) (Fin 1) where
  grid := triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  genBus := ![0, 1]; demBus := fun _ ↦ 1; outageBranch := fun _ ↦ 0
  genCost := ![1, 3]; vollPre := fun _ ↦ 100; prob := fun _ ↦ 1 / 2
  redispatchCostShort := fun _ _ ↦ 0; redispatchCostLong := fun _ _ ↦ 0
  vollShort := fun _ _ ↦ 0; vollLong := fun _ _ ↦ v
  genMax := ![5, 5]; demand := fun _ ↦ 2
  branchLimitBase := ![2, 2, 2]; branchLimitShort := fun _ ↦ ![2, 2, 2]
  branchLimitLong := fun _ ↦ ![0, 0, 0]
  rampLimitShort := fun _ ↦ ![2, 0]; rampLimitLong := fun _ ↦ ![2, 0]
  maxLoadShedBase := 0; maxLoadShedShort := fun _ ↦ Γ; maxLoadShedLong := fun _ ↦ Γ

private lemma triangleSensitivity_cscopf_formula {Γ v : ℝ} (hΓ : 0 ≤ Γ) (hv : 0 ≤ v) :
    optValCSCOPF (triangleSensitivityParams Γ v) = 6 - max 0 (2 - v / 2) * min 2 Γ := by
  set P := triangleSensitivityParams Γ v
  have hPgrid : P.grid = triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num) := rfl
  have hwf : IsWellFormedParams P := by
    dsimp only [P, triangleSensitivityParams, isWellFormedParams_iff]
    refine ⟨triangleGrid_isRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
    norm_num [hΓ, hv]
    exact ⟨fun l ↦ by fin_cases l <;> norm_num, fun l ↦ by fin_cases l <;> norm_num⟩
  have hinj_eq : ∀ (ug : Fin 2 → ℝ) (ud : Fin 1 → ℝ), ug 0 + ug 1 + ud 0 = 2 →
      nodalInjection P.genBus P.demBus P.demand ug ud = ![ug 0, -(ug 0), 0] := by
    intro ug ud hbal; ext w; fin_cases w <;>
      simp [P, triangleSensitivityParams, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  have hfeas_u : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → u ≤ Γ →
      let s : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) :=
        ⟨![u, 2 - u], 0, fun _ ↦ ![-u, 0], fun _ _ ↦ u, fun _ ↦ ![-u, 0], fun _ _ ↦ u⟩
      IsCSCOPFFeasible P s ∧ eocObjective P s = 6 - (2 - v / 2) * u := by
    intro u hu₀ hu₂ huΓ s
    have hinj0 : baseNodalInjection P s = ![u, -u, 0] := by
      rw [baseNodalInjection_def]; exact hinj_eq ![u, 2 - u] 0 (by simp)
    have hfl0 : baseBranchFlows P s =
        ![(2 / 3) * (-u) + (1 / 3) * 0, (1 / 3) * (-u) + (2 / 3) * 0, (1 / 3) * (-u - 0)] := by
      rw [baseBranchFlows_def, hinj0, hPgrid]; exact (triangleGrid_flows_of_balanced (by simp)).1
    have hstage : ∀ (bLim : Fin 3 → ℝ), (∀ l, 0 ≤ bLim l) →
        IsStageFeasible P 0 bLim ![2, 0] Γ s.genBase s.shedBase ![-u, 0] (fun _ ↦ u) := by
      intro bLim hbLim; rw [isStageFeasible_iff]
      have h1 : nodalInjection P.genBus P.demBus P.demand (s.genBase + ![-u, 0])
          (s.shedBase + fun _ ↦ u) = 0 := by
        rw [hinj_eq _ _ (by simp [s])]; ext w; fin_cases w <;> simp [s]
      rw [h1, postBranchFlows_def, Matrix.mulVec_zero]
      refine ⟨by simp [P, triangleSensitivityParams, s, Fin.sum_univ_two], fun _ _ ↦ rfl,
        fun g ↦ by fin_cases g <;> (dsimp only [P, triangleSensitivityParams, s]; norm_num)
                   constructor <;> linarith,
        fun g ↦ by fin_cases g <;> simp [abs_of_nonpos (by linarith : -u ≤ 0), hu₂],
        fun d ↦ by fin_cases d; dsimp only [P, triangleSensitivityParams, s]; norm_num
                   exact ⟨hu₀, by linarith⟩,
        by simpa [P, triangleSensitivityParams, s] using huΓ,
        fun l ↦ by simp only [Pi.zero_apply]; exact ⟨by linarith [hbLim l], hbLim l⟩⟩
    refine ⟨⟨⟨by simp [P, triangleSensitivityParams, s, Fin.sum_univ_two],
        fun g ↦ by fin_cases g <;>
          (dsimp only [P, triangleSensitivityParams, s]; norm_num; constructor <;> linarith),
        fun d ↦ by fin_cases d; norm_num [P, triangleSensitivityParams, s],
        by norm_num [P, triangleSensitivityParams, s],
        fun l ↦ by rw [hfl0]; fin_cases l <;> simp [P, triangleSensitivityParams] <;>
          constructor <;> linarith⟩,
      fun k ↦ by rcases Subsingleton.elim k 0 with rfl; exact hstage _ (by intro l; fin_cases l <;>
        norm_num [P, triangleSensitivityParams]),
      fun k ↦ by rcases Subsingleton.elim k 0 with rfl; exact hstage _ (by intro l; fin_cases l <;>
        norm_num [P, triangleSensitivityParams])⟩, ?_⟩
    simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
      stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp [P, triangleSensitivityParams, s]; ring
  let uStar : ℝ := if v / 2 ≤ 2 then min 2 Γ else 0
  have huStar : 0 ≤ uStar ∧ uStar ≤ 2 ∧ uStar ≤ Γ ∧
      6 - (2 - v / 2) * uStar = 6 - max 0 (2 - v / 2) * min 2 Γ := by
    dsimp only [uStar]; split_ifs with hv2
    · rw [max_eq_right (by linarith)]
      exact ⟨le_min (by norm_num) hΓ, min_le_left _ _, min_le_right _ _, rfl⟩
    · rw [max_eq_left (by linarith)]; exact ⟨le_rfl, by norm_num, hΓ, by ring⟩
  obtain ⟨hf_opt, he_opt⟩ := hfeas_u uStar huStar.1 huStar.2.1 huStar.2.2.1
  rw [optValCSCOPF_def]
  refine le_antisymm ((csInf_le (bddBelow_cscopf hwf) ⟨_, hf_opt, rfl⟩).trans_eq
      (he_opt.trans huStar.2.2.2)) (le_csInf ⟨_, _, hf_opt, rfl⟩ ?_)
  rintro _ ⟨s, hs, rfl⟩
  have hsd0 : s.shedBase 0 = 0 :=
    le_antisymm (by simpa [P, triangleSensitivityParams] using hs.1.2.2.2.1) (hs.1.2.2.1 0).1
  have hbal0 : s.genBase 0 + s.genBase 1 = 2 := by
    simpa [P, triangleSensitivityParams, Fin.sum_univ_two, hsd0] using hs.1.1
  have hdl1 : s.genDeltaLong 0 1 = 0 :=
    abs_nonpos_iff.mp (by simpa [P, triangleSensitivityParams] using (hs.2.2 0).2.2.2.1 1)
  have hbalL : (s.genBase + s.genDeltaLong 0) 0 + (s.genBase + s.genDeltaLong 0) 1 +
      (s.shedBase + s.shedLong 0) 0 = 2 := by
    have h := (hs.2.2 0).1; rw [isPowerBalanced_iff_add_eq_sum_demand] at h
    simpa [P, triangleSensitivityParams, Fin.sum_univ_two, Fin.sum_univ_one] using h
  have hflL : postBranchFlows P.grid 0 (nodalInjection P.genBus P.demBus P.demand
      (s.genBase + s.genDeltaLong 0) (s.shedBase + s.shedLong 0)) 1 =
      -(s.genBase 0 + s.genDeltaLong 0 0) := by
    rw [hinj_eq _ _ hbalL, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]; simp
  have hlim1 : s.genBase 0 + s.genDeltaLong 0 0 = 0 := by
    have htmp := ((hs.2.2 0).2.2.2.2.2.2 1)
    rw [show P.outageBranch 0 = 0 from rfl, show P.branchLimitLong 0 1 = 0 from rfl,
      neg_zero, hflL] at htmp; linarith
  have heq_shed : s.shedLong 0 0 = s.genBase 0 := by
    simp only [Pi.add_apply, hdl1, hsd0] at hbalL; linarith
  have hu0_nonneg : 0 ≤ s.genBase 0 := (hs.1.2.1 0).1
  have hu0_le_min : s.genBase 0 ≤ min 2 Γ :=
    le_min (by linarith [(hs.1.2.1 1).1])
      (by have := (hs.2.2 0).2.2.2.2.2.1; simpa [P, triangleSensitivityParams, heq_shed] using this)
  simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
    stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
    Fin.sum_univ_one]
  change (1 * s.genBase 0 + 3 * s.genBase 1 + 100 * s.shedBase 0) +
    (1 / 2) * ((0 * |s.genDeltaShort 0 0| + 0 * |s.genDeltaShort 0 1| + 0 * s.shedShort 0 0) +
      (0 * |s.genDeltaLong 0 0| + 0 * |s.genDeltaLong 0 1| + v * s.shedLong 0 0)) ≥
    6 - max 0 (2 - v / 2) * min 2 Γ
  rw [hsd0, heq_shed]
  rcases le_or_gt (v / 2) 2 with hv2 | hv2
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

/-- Closed-form load-shedding cap `Γ` sensitivity regimes on `triangleSensitivityParams Γ 2`
(Fig. 6). -/
theorem triangleSensitivity_gamma_regimes :
    (∀ Γ ∈ Set.Icc (0 : ℝ) 2, optValCSCOPF (triangleSensitivityParams Γ 2) = 6 - Γ) ∧
    (∀ Γ ≥ 2, optValCSCOPF (triangleSensitivityParams Γ 2) = 4) := by
  refine ⟨fun Γ hΓ ↦ ?_, fun Γ hΓ ↦ ?_⟩
  · rw [triangleSensitivity_cscopf_formula hΓ.1 (by norm_num), max_eq_right (by norm_num),
      min_eq_right hΓ.2]; ring
  · rw [triangleSensitivity_cscopf_formula (by linarith) (by norm_num), max_eq_right (by norm_num),
      min_eq_left hΓ]; ring

/-- Closed-form VOLL sensitivity regimes on `triangleSensitivityParams 2 v` (Fig. 7). -/
theorem triangleSensitivity_voll_three_regimes :
    (∀ v ≥ 0,
      optValBaseSCOPF (triangleSensitivityParams 2 v) = 2 ∧
      optValPSCOPF (triangleSensitivityParams 2 v) = 6) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 4, optValCSCOPF (triangleSensitivityParams 2 v) = 2 + v) ∧
    (∀ v ≥ 4, optValCSCOPF (triangleSensitivityParams 2 v) = 6) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · set P := triangleSensitivityParams 2 v
    have hPgrid : P.grid = triangleGrid 1 1 1 (by norm_num) (by norm_num) (by norm_num) := rfl
    have hconn0 : P.grid.IsPostRefConnected 0 :=
      triangleGrid_isPostRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num) 0
    have hwf : IsWellFormedParams P := by
      dsimp only [P, triangleSensitivityParams, isWellFormedParams_iff]
      refine ⟨triangleGrid_isRefConnected 1 1 1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
      norm_num [hv]
      exact ⟨fun l ↦ by fin_cases l <;> norm_num, fun l ↦ by fin_cases l <;> norm_num⟩
    have hinj_eq : ∀ ug : Fin 2 → ℝ, ug 0 + ug 1 = 2 →
        nodalInjection P.genBus P.demBus P.demand ug 0 = ![ug 0, -(ug 0), 0] := by
      intro ug hbal; ext w; fin_cases w <;>
        simp [P, triangleSensitivityParams, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    have hbase_of : ∀ u : ℝ, 0 ≤ u → u ≤ 2 →
        IsBaseStateFeasible P ⟨![u, 2 - u], 0, 0, 0, 0, 0⟩ := by
      intro u hu₀ hu₂
      have hfl : baseBranchFlows P ⟨![u, 2 - u], 0, 0, 0, 0, 0⟩ =
          ![(2 / 3) * (-u) + (1 / 3) * 0, (1 / 3) * (-u) + (2 / 3) * 0, (1 / 3) * (-u - 0)] := by
        rw [baseBranchFlows_def, baseNodalInjection_def]; dsimp only
        rw [hinj_eq _ (by simp), hPgrid]; exact (triangleGrid_flows_of_balanced (by simp)).1
      refine ⟨by simp [P, triangleSensitivityParams, Fin.sum_univ_two],
        fun g ↦ by fin_cases g <;> simp [P, triangleSensitivityParams] <;> constructor <;> linarith,
        fun d ↦ by fin_cases d; norm_num [P, triangleSensitivityParams],
        by norm_num [P, triangleSensitivityParams],
        fun l ↦ by rw [hfl]; fin_cases l <;> simp [P, triangleSensitivityParams] <;>
          constructor <;> linarith⟩
    have hsd_bal : ∀ s, IsBaseStateFeasible P s →
        s.shedBase 0 = 0 ∧ s.genBase 0 + s.genBase 1 = 2 := fun s hb ↦
      have hsd : s.shedBase 0 = 0 :=
        le_antisymm (by simpa [P, triangleSensitivityParams] using hb.2.2.2.1) (hb.2.2.1 0).1
      ⟨hsd, by simpa [P, triangleSensitivityParams, Fin.sum_univ_two, hsd] using hb.1⟩
    let sBase : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) := ⟨![2, 0], 0, 0, 0, 0, 0⟩
    have hsBase : IsBaseSCOPFFeasible P sBase :=
      ⟨by simpa [sBase] using hbase_of 2 (by norm_num) le_rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    have hvalBase : optValBaseSCOPF P = 2 := by
      rw [optValBaseSCOPF_def]; refine le_antisymm
        ((csInf_le (bddBelow_of_isZeroRecourse hwf (S := {s | IsBaseSCOPFFeasible P s}) fun _ h ↦ h)
          ⟨sBase, hsBase, rfl⟩).trans_eq (by simp [P, triangleSensitivityParams, sBase,
            Fin.sum_univ_two]))
        (le_csInf ⟨_, sBase, hsBase, rfl⟩ fun y ⟨s, hs, hy⟩ ↦ by
          subst hy; obtain ⟨hsd, hbal⟩ := hsd_bal s hs.1
          rw [eocObjective_eq_baseCost_of_isZeroRecourse P hs.2]
          simp only [baseCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, hsd, mul_zero, add_zero]
          change 1 * s.genBase 0 + 3 * s.genBase 1 ≥ 2; linarith [(hs.1.2.1 0).1, (hs.1.2.1 1).1])
    let sPSCOPF : CSCOPFSchedule (Fin 2) (Fin 1) (Fin 1) := ⟨![0, 2], 0, 0, 0, 0, 0⟩
    have hsPSCOPF : IsPSCOPFFeasible P sPSCOPF := by
      have hinj : baseNodalInjection P sPSCOPF = 0 := by
        rw [baseNodalInjection_def]; convert hinj_eq ![0, 2] (by norm_num) using 1
        ext w; fin_cases w <;> simp
      refine ⟨by simpa [sPSCOPF] using hbase_of 0 le_rfl (by norm_num),
        ⟨rfl, rfl, rfl, rfl⟩, fun k ↦ ?_⟩
      rcases Subsingleton.elim k 0 with rfl
      refine ⟨fun w hw ↦ absurd (hconn0 w) hw, fun l ↦ ?_⟩
      change -P.branchLimitLong 0 l ≤ postBranchFlows P.grid 0 (baseNodalInjection P sPSCOPF) l ∧
        postBranchFlows P.grid 0 (baseNodalInjection P sPSCOPF) l ≤ P.branchLimitLong 0 l
      rw [hinj, postBranchFlows_def, Matrix.mulVec_zero]
      fin_cases l <;> norm_num [P, triangleSensitivityParams]
    have hvalPSCOPF : optValPSCOPF P = 6 := by
      rw [optValPSCOPF_def]; refine le_antisymm ?_ (le_csInf ⟨_, sPSCOPF, hsPSCOPF, rfl⟩ ?_)
      · exact (csInf_le (bddBelow_of_isZeroRecourse hwf (S := {s | IsPSCOPFFeasible P s})
            fun _ h ↦ ⟨h.1, h.2.1⟩) ⟨sPSCOPF, hsPSCOPF, rfl⟩).trans_eq (by
          simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
            stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Fin.sum_univ_two,
            Fin.sum_univ_one]
          norm_num [P, triangleSensitivityParams, sPSCOPF])
      · rintro _ ⟨s, hs, rfl⟩; obtain ⟨hsd, hbal⟩ := hsd_bal s hs.1
        have hshed0 : s.shedBase = 0 := by ext d; fin_cases d; exact hsd
        have hfl1 : postBranchFlows P.grid 0 (baseNodalInjection P s) 1 = -(s.genBase 0) := by
          have hinj : baseNodalInjection P s = ![s.genBase 0, -(s.genBase 0), 0] := by
            rw [baseNodalInjection_def, hshed0]; exact hinj_eq s.genBase hbal
          rw [hinj, hPgrid, (triangleGrid_flows_of_balanced (by simp)).2]; simp
        have hlim1 := (hs.2.2 0).2 1
        rw [show P.outageBranch 0 = 0 from rfl, show P.branchLimitLong 0 1 = 0 from rfl,
          neg_zero, hfl1] at hlim1
        rw [eocObjective_eq_baseCost_of_isZeroRecourse P hs.2.1]
        simp only [baseCost_apply, Fin.sum_univ_two, Fin.sum_univ_one, hsd, mul_zero, add_zero]
        change 1 * s.genBase 0 + 3 * s.genBase 1 ≥ 6; linarith
    exact ⟨hvalBase, hvalPSCOPF⟩
  · rw [triangleSensitivity_cscopf_formula (by norm_num) hv.1, max_eq_right (by linarith [hv.2]),
      min_self]; ring
  · rw [triangleSensitivity_cscopf_formula (by norm_num) (by linarith), max_eq_left (by linarith),
      min_self]; ring

end SensitivityAnalysis
end Papers.arxiv_2407_14124
