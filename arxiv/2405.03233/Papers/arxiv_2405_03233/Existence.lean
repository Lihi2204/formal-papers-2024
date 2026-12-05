module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03233.Algorithm

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unconditional Existence of Infinite IPDS-ADMM Trajectories

Proves that for every problem instance `P : Problem`, valid parameter tuple `params`, valid initial
penalty `β₀`, and arbitrary initial state `(x₀, z₀)`, an infinite trajectory
`run : IpdsAdmmRun P params` exists starting from `(x₀, z₀)`.

## Main declarations

- `Papers.arxiv_2405_03233.exists_ipdsAdmmRun`: unconditional existence of an infinite
  IPDS-ADMM trajectory starting from any initial primal-dual state `(x₀, z₀)`.

## Source correspondence

Formalizes the well-definedness of every cyclic proximal-linearized primal subproblem (including
the degenerate `blockLip β^t i = 0` subcase via objective coercivity and lower semicontinuity) and
last-block smoothed proximal step of Algorithm `\label{alg:main}`
(`arxiv.tex`, lines 672–707).
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

private lemma coe_sum_real_aux {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- Unconditional existence of an infinite IPDS-ADMM trajectory starting from any initial point
`(x₀, z₀)` for any `Problem`, admissible step-size schedule `params`, and valid initial `β₀`. -/
theorem exists_ipdsAdmmRun (P : Problem) (params : StepRule) (hp : params.IsAdmissible)
    {β₀ : ℝ} (hβ₀_pos : 0 < β₀) (hβ₀_ge : P.L P.lastIdx / (params.δ * P.lamUp) ≤ β₀)
    (x₀ : PrimalSpace P.n P.d) (z₀ : EuclideanSpace ℝ (Fin P.m)) :
    ∃ run : IpdsAdmmRun P params, run.β₀ = β₀ ∧ run.x 0 = x₀ ∧ run.z 0 = z₀ := by
  rcases StepRule.isAdmissible_iff.mp hp with ⟨_, hξ, _, _, hθ₁, _⟩
  have hsingle_init : ∀ (t : ℕ) (xPart xCurr : PrimalSpace P.n P.d)
      (zt : EuclideanSpace ℝ (Fin P.m)) (i : Fin P.n), i ∈ initBlocks P.n →
      ∃ yi : EuclideanSpace ℝ (Fin (P.d i)),
        IsMinOn (fun y ↦ P.h i y +
          ((⟪y - xCurr.ofLp i, P.blockGrad xPart zt (penaltySeq β₀ params.ξ params.p t) i⟫_ℝ +
            (params.θ₁ * P.blockLip (penaltySeq β₀ params.ξ params.p t) i / 2) *
              ‖y - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal)) Set.univ yi := by
    intro t xPart xCurr zt i _
    set βt := penaltySeq β₀ params.ξ params.p t
    have hβt_pos : 0 < βt := penaltySeq_pos hβ₀_pos hξ.le t
    set gt := P.blockGrad xPart zt βt i
    set ρt := params.θ₁ * P.blockLip βt i
    have hρt_nn : 0 ≤ ρt := mul_nonneg hθ₁.le (P.blockLip_nonneg hβt_pos.le i)
    by_cases hρt0 : ρt = 0
    · have hLip0 : P.blockLip βt i = 0 := by
        rcases mul_eq_zero.mp hρt0 with h0 | h0
        · linarith
        · exact h0
      have hLi0 : P.L i = 0 := by
        have h1 := P.L_nonneg i
        have h2 : 0 ≤ βt * ‖matCLM (P.A i)‖ ^ 2 := by positivity
        rw [Problem.blockLip_def] at hLip0
        linarith
      have hAi0 : matCLM (P.A i) = 0 := by
        rw [Problem.blockLip_def, hLi0, zero_add] at hLip0
        have hsq0 : ‖matCLM (P.A i)‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp hLip0 with h0 | h0
          · linarith
          · exact h0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hAiT0 : matCLM ((P.A i)ᵀ) = 0 := by
        rw [← norm_eq_zero, norm_matCLM_transpose, hAi0, norm_zero]
      have hgt_eq : gt = gradient (P.f i) (xPart.ofLp i) := by
        dsimp only [gt]
        rw [Problem.blockGrad_def, hAiT0, zero_apply, add_zero]
      have hgrad_const : ∀ u : EuclideanSpace ℝ (Fin (P.d i)),
          gradient (P.f i) u = gradient (P.f i) (xCurr.ofLp i) := by
        intro u
        have hlip := (P.f_smooth i).lipschitz u (xCurr.ofLp i)
        rw [hLi0, zero_mul, norm_le_zero_iff, sub_eq_zero] at hlip
        exact hlip
      have haff : ∀ y : EuclideanSpace ℝ (Fin (P.d i)),
          ⟪y - xCurr.ofLp i, gt⟫_ℝ = P.f i y - P.f i (xCurr.ofLp i) := by
        intro y
        rw [hgt_eq, hgrad_const (xPart.ofLp i)]
        have habs := (P.f_smooth i).abs_sub_sub_inner_le (xCurr.ofLp i) y
        rw [hLi0, zero_div, zero_mul, abs_nonpos_iff, real_inner_comm] at habs
        linarith
      choose uProper huProper using P.h_proper
      set xBase : PrimalSpace P.n P.d := WithLp.toLp 2 uProper
      set M₀ : ℝ := ∑ j : Fin P.n, (P.f j (xBase.ofLp j) + (P.h j (xBase.ofLp j)).toReal)
      obtain ⟨R₀, _, hcoer⟩ := P.obj_coercive M₀
      set φ : EuclideanSpace ℝ (Fin (P.d i)) → EReal :=
        fun y ↦ P.h i y + (P.f i y - P.f i (xCurr.ofLp i) : ℝ)
      have hφ_lsc : LowerSemicontinuous φ := by
        have hcont_lsc : LowerSemicontinuous (fun y : EuclideanSpace ℝ (Fin (P.d i)) ↦
            ((P.f i y - P.f i (xCurr.ofLp i) : ℝ) : EReal)) :=
          VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
            (((P.f_smooth i).continuous).sub continuous_const)
        exact LowerSemicontinuous.add' (P.h_lsc i) hcont_lsc fun z ↦
          EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
      set mVal : ℝ := (P.h i (uProper i)).toReal + (P.f i (uProper i) - P.f i (xCurr.ofLp i))
      set S : Set (EuclideanSpace ℝ (Fin (P.d i))) := {y | φ y ≤ (mVal : EReal)}
      have hu_mem : uProper i ∈ S := by
        change φ (uProper i) ≤ (mVal : EReal)
        simp only [φ, mVal, EReal.coe_add, EReal.coe_toReal (huProper i) (P.h_ne_bot i _), le_refl]
      have hS_sub : S ⊆ Metric.closedBall 0 R₀ := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right]
        have hy' : φ y ≤ (mVal : EReal) := hy
        have hy_top : P.h i y ≠ ⊤ := by
          intro htop
          dsimp only [φ] at hy'
          rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hy'
          exact EReal.coe_ne_top _ (top_le_iff.mp hy')
        set xTest := P.updateBlock xBase i y
        have hsum_le : (∑ j : Fin P.n, ((P.f j (xTest.ofLp j) : EReal) + P.h j (xTest.ofLp j))) ≤
            (M₀ : EReal) := by
          have hy_re : (P.h i y).toReal + P.f i y ≤
              (P.h i (uProper i)).toReal + P.f i (uProper i) := by
            dsimp only [φ] at hy'
            rw [← EReal.coe_toReal hy_top (P.h_ne_bot i y), ← EReal.coe_add,
              EReal.coe_le_coe_iff] at hy'
            dsimp only [mVal] at hy'
            linarith
          have hfin : ∀ j : Fin P.n, (P.f j (xTest.ofLp j) : EReal) + P.h j (xTest.ofLp j) =
              ((P.f j (xTest.ofLp j) + (P.h j (xTest.ofLp j)).toReal : ℝ) : EReal) := by
            intro j
            have hjt : P.h j (xTest.ofLp j) ≠ ⊤ := by
              by_cases hj : j = i
              · subst hj; simpa [xTest] using hy_top
              · simpa [xTest, P.updateBlock_ofLp_ne hj, xBase] using huProper j
            rw [EReal.coe_add, EReal.coe_toReal hjt (P.h_ne_bot j _)]
          simp_rw [hfin]
          rw [← coe_sum_real_aux, EReal.coe_le_coe_iff]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hM : M₀ = (P.f i (uProper i) + (P.h i (uProper i)).toReal) +
              ∑ j ∈ Finset.univ.erase i, (P.f j (uProper j) + (P.h j (uProper j)).toReal) := by
            dsimp only [M₀, xBase]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [hM]
          have her : ∑ j ∈ Finset.univ.erase i,
              (P.f j (xTest.ofLp j) + (P.h j (xTest.ofLp j)).toReal) =
              ∑ j ∈ Finset.univ.erase i, (P.f j (uProper j) + (P.h j (uProper j)).toReal) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne := Finset.ne_of_mem_erase hj
              simp [xTest, P.updateBlock_ofLp_ne hne, xBase]
          have hi_eq : xTest.ofLp i = y := by simp [xTest]
          rw [her, hi_eq]
          linarith
        have hb := hcoer xTest hsum_le i
        simpa [xTest] using hb
      have hS_comp : IsCompact S := (isCompact_closedBall 0 R₀).of_isClosed_subset
        (hφ_lsc.isClosed_preimage (mVal : EReal)) hS_sub
      obtain ⟨yi, hyiS, hyimin⟩ :=
        LowerSemicontinuousOn.exists_isMinOn ⟨uProper i, hu_mem⟩ hS_comp
          (hφ_lsc.lowerSemicontinuousOn S)
      refine ⟨yi, fun y _ ↦ ?_⟩
      have heq_obj : ∀ w, P.h i w +
          ((⟪w - xCurr.ofLp i, gt⟫_ℝ + (ρt / 2) * ‖w - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal) = φ w := by
        intro w; simp [φ, hρt0, haff w]
      change P.h i yi + ((⟪yi - xCurr.ofLp i, gt⟫_ℝ +
          (ρt / 2) * ‖yi - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal) ≤
        P.h i y + ((⟪y - xCurr.ofLp i, gt⟫_ℝ + (ρt / 2) * ‖y - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal)
      rw [heq_obj yi, heq_obj y]
      by_cases hy : y ∈ S
      · exact hyimin hy
      · have hgt : (mVal : EReal) < φ y := not_le.mp hy
        exact le_trans hyiS hgt.le
    · have hρt_pos : 0 < ρt := lt_of_le_of_ne hρt_nn (Ne.symm hρt0)
      set ct := xCurr.ofLp i - ρt⁻¹ • gt
      obtain ⟨yi, hyi⟩ := P.prox_nonempty i ct ρt hρt_pos
      refine ⟨yi, fun y _ ↦ ?_⟩
      have hquad : ∀ w : EuclideanSpace ℝ (Fin (P.d i)),
          ⟪w - xCurr.ofLp i, gt⟫_ℝ + (ρt / 2) * ‖w - xCurr.ofLp i‖ ^ 2 =
            (ρt / 2) * ‖w - ct‖ ^ 2 - (1 / (2 * ρt)) * ‖gt‖ ^ 2 := by
        intro w
        have hdiff : w - ct = (w - xCurr.ofLp i) + ρt⁻¹ • gt := by dsimp only [ct]; abel
        rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρt_pos.le)]
        field_simp [hρt_pos.ne']
        ring
      have hmin_y : (((ρt / 2) * ‖yi - ct‖ ^ 2 : ℝ) : EReal) + P.h i yi ≤
          (((ρt / 2) * ‖y - ct‖ ^ 2 : ℝ) : EReal) + P.h i y := hyi (Set.mem_univ y)
      change P.h i yi + ((⟪yi - xCurr.ofLp i, gt⟫_ℝ +
          (ρt / 2) * ‖yi - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal) ≤
        P.h i y + ((⟪y - xCurr.ofLp i, gt⟫_ℝ + (ρt / 2) * ‖y - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal)
      rw [hquad yi, hquad y]
      have hrewrite : ∀ w : EuclideanSpace ℝ (Fin (P.d i)),
          P.h i w + (((ρt / 2) * ‖w - ct‖ ^ 2 - (1 / (2 * ρt)) * ‖gt‖ ^ 2 : ℝ) : EReal) =
            ((((ρt / 2) * ‖w - ct‖ ^ 2 : ℝ) : EReal) + P.h i w) +
              ((-(1 / (2 * ρt)) * ‖gt‖ ^ 2 : ℝ) : EReal) := by
        intro w
        rw [sub_eq_add_neg, EReal.coe_add, ← add_assoc, add_comm (P.h i w), neg_mul]
      rw [hrewrite yi, hrewrite y]
      exact add_le_add_left hmin_y _
  have hfull_step : ∀ (t : ℕ) (xCurr : PrimalSpace P.n P.d) (zCurr : EuclideanSpace ℝ (Fin P.m)),
      ∃ (xNext : PrimalSpace P.n P.d) (breveNext : EuclideanSpace ℝ (Fin (P.d P.lastIdx))),
        (∀ i ∈ initBlocks P.n,
          let βt := penaltySeq β₀ params.ξ params.p t
          let gt := P.cyclicGrad xNext xCurr zCurr βt i
          let ρt := params.θ₁ * P.blockLip βt i
          IsMinOn (fun y ↦ P.h i y + ((⟪y - xCurr.ofLp i, gt⟫_ℝ +
            (ρt / 2) * ‖y - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal)) Set.univ (xNext.ofLp i)) ∧
        (let βt := penaltySeq β₀ params.ξ params.p t
          let μt := smoothingSeq P.lamUp params.δ β₀ params.ξ params.p t
          let gt := P.cyclicGrad xNext xCurr zCurr βt P.lastIdx
          let ρt := params.θ₂ * P.blockLip βt P.lastIdx
          let ct := xCurr.ofLp P.lastIdx - ρt⁻¹ • gt
          breveNext = VariationalAnalysis.proximalOp (fun v ↦ (P.hLast v : EReal))
            (Real.toNNReal μt + (Real.toNNReal ρt)⁻¹) ct ∧
          xNext.ofLp P.lastIdx = (1 / (1 + μt * ρt)) • (breveNext + (μt * ρt) • ct)) := by
    intro t xCurr zCurr
    have hrec : ∀ k : ℕ, k ≤ P.n - 1 →
        ∃ xPart : PrimalSpace P.n P.d,
          (∀ j : Fin P.n, k ≤ j.val → xPart.ofLp j = xCurr.ofLp j) ∧
          ∀ i : Fin P.n, i.val < k →
            let βt := penaltySeq β₀ params.ξ params.p t
            let gt := P.cyclicGrad xPart xCurr zCurr βt i
            let ρt := params.θ₁ * P.blockLip βt i
            IsMinOn (fun y ↦ P.h i y + ((⟪y - xCurr.ofLp i, gt⟫_ℝ +
              (ρt / 2) * ‖y - xCurr.ofLp i‖ ^ 2 : ℝ) : EReal)) Set.univ (xPart.ofLp i) := by
      intro k hk
      induction k with
      | zero => exact ⟨xCurr, fun _ _ ↦ rfl, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
      | succ k ih =>
        obtain ⟨xPrev, htail, hprev⟩ := ih (by omega)
        have hk_lt : k < P.n := by have := NeZero.pos P.n; omega
        set ik : Fin P.n := ⟨k, hk_lt⟩
        have hik_init : ik ∈ initBlocks P.n := by
          rw [mem_initBlocks_iff]
          intro heq
          have hv : k = P.n - 1 := congrArg Fin.val heq
          omega
        obtain ⟨yk, hyk⟩ := hsingle_init t (P.prefixUpdated xPrev xCurr ik) xCurr zCurr ik hik_init
        set xNew := P.updateBlock xPrev ik yk
        have hpref_ik : P.prefixUpdated xNew xCurr ik = P.prefixUpdated xPrev xCurr ik := by
          ext j m
          simp only [Problem.prefixUpdated_ofLp]
          split_ifs with hj
          · have hne : j ≠ ik := ne_of_lt hj
            simp [xNew, P.updateBlock_ofLp_ne hne]
          · rfl
        refine ⟨xNew, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
        · have hne : j ≠ ik := by intro heq; subst heq; dsimp only [ik] at hj; omega
          simp only [xNew, P.updateBlock_ofLp_ne hne]
          exact htail j (by omega)
        · by_cases hik_eq : i.val = k
          · have hieq : i = ik := Fin.ext hik_eq
            subst hieq
            dsimp only
            rw [Problem.cyclicGrad_def, hpref_ik]
            have hnew_ik : xNew.ofLp ik = yk := by simp [xNew]
            rw [hnew_ik]
            exact hyk
          · have hi_lt : i.val < k := by omega
            have hpref_i : P.prefixUpdated xNew xCurr i = P.prefixUpdated xPrev xCurr i := by
              ext j m
              simp only [Problem.prefixUpdated_ofLp]
              split_ifs with hj
              · have hne : j ≠ ik := by
                  intro heq; subst heq; change k < i.val at hj; omega
                simp [xNew, P.updateBlock_ofLp_ne hne]
              · rfl
            have hne : i ≠ ik := fun heq ↦ hik_eq (congrArg Fin.val heq)
            have hnew_i : xNew.ofLp i = xPrev.ofLp i := by simp [xNew, P.updateBlock_ofLp_ne hne]
            dsimp only
            rw [Problem.cyclicGrad_def, hpref_i, ← Problem.cyclicGrad_def, hnew_i]
            exact hprev i hi_lt
    obtain ⟨xMid, _, hmid_min⟩ := hrec (P.n - 1) le_rfl
    set βt := penaltySeq β₀ params.ξ params.p t
    set μt := smoothingSeq P.lamUp params.δ β₀ params.ξ params.p t
    set gtLast := P.cyclicGrad xMid xCurr zCurr βt P.lastIdx
    set ρtLast := params.θ₂ * P.blockLip βt P.lastIdx
    set ctLast := xCurr.ofLp P.lastIdx - ρtLast⁻¹ • gtLast
    set breveNext := VariationalAnalysis.proximalOp (fun v ↦ (P.hLast v : EReal))
      (Real.toNNReal μt + (Real.toNNReal ρtLast)⁻¹) ctLast
    set yLast := (1 / (1 + μt * ρtLast)) • (breveNext + (μt * ρtLast) • ctLast)
    set xNext := P.updateBlock xMid P.lastIdx yLast
    have hpref_all : ∀ i : Fin P.n, P.prefixUpdated xNext xCurr i =
        P.prefixUpdated xMid xCurr i := by
      intro i
      ext j m
      simp only [Problem.prefixUpdated_ofLp]
      split_ifs with hj
      · have hne : j ≠ P.lastIdx := by
          intro heq; subst heq
          change P.n - 1 < i.val at hj
          omega
        simp [xNext, P.updateBlock_ofLp_ne hne]
      · rfl
    refine ⟨xNext, breveNext, fun i hi ↦ ?_, ?_⟩
    · have hne : i ≠ P.lastIdx := mem_initBlocks_iff.mp hi
      have hil : i.val < P.n - 1 := by
        have hne_v : i.val ≠ P.n - 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      have hx_i : xNext.ofLp i = xMid.ofLp i := by simp [xNext, P.updateBlock_ofLp_ne hne]
      dsimp only
      rw [Problem.cyclicGrad_def, hpref_all i, ← Problem.cyclicGrad_def, hx_i]
      exact hmid_min i hil
    · dsimp only
      have hgt_eq : P.cyclicGrad xNext xCurr zCurr βt P.lastIdx = gtLast := by
        dsimp only [gtLast]
        rw [Problem.cyclicGrad_def, hpref_all P.lastIdx, ← Problem.cyclicGrad_def]
      have hx_last : xNext.ofLp P.lastIdx = yLast := by simp [xNext]
      rw [hgt_eq, hx_last]
      exact ⟨rfl, rfl⟩
  choose stepX stepB hstep_spec using hfull_step
  let seq : ℕ → PrimalSpace P.n P.d × EuclideanSpace ℝ (Fin (P.d P.lastIdx)) ×
      EuclideanSpace ℝ (Fin P.m) :=
    Nat.rec (x₀, 0, z₀) fun t st ↦
      let xNext := stepX t st.1 st.2.2
      let bNext := stepB t st.1 st.2.2
      let zNext := st.2.2 + (params.σ * penaltySeq β₀ params.ξ params.p t) • P.linResidual xNext
      (xNext, bNext, zNext)
  refine ⟨{
    β₀ := β₀
    β₀_pos := hβ₀_pos
    β₀_ge := hβ₀_ge
    x := fun t ↦ (seq t).1
    xBreve := fun t ↦ (seq t).2.1
    z := fun t ↦ (seq t).2.2
    step_init := fun t i hi ↦ (hstep_spec t (seq t).1 (seq t).2.2).1 i hi
    step_breve := fun t ↦ (hstep_spec t (seq t).1 (seq t).2.2).2.1
    step_last := fun t ↦ (hstep_spec t (seq t).1 (seq t).2.2).2.2
    step_dual := fun t ↦ rfl
  }, rfl, rfl, rfl⟩

end Papers.arxiv_2405_03233

end
