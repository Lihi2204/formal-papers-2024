module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.ClassicalCore
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Zero-Error Continuity and Finite-Support Elimination

Section 5 (zero error `ε = 0`) of `arXiv:2408.15570v1` for classical distributional (`D`) and
randomized (`R`) oracle problems on finite parameter spaces `Θ`: sharp deterministic bounds
`lem_conti_0_cd_deterministic`, `lem_conti_0_cr_deterministic_general`, and
`lem_conti_0_cr_deterministic`, unconditional stochastic right-continuity `lem_conti_0_cd` and
`lem_conti_0_cr`, and finite-support elimination bounds `worst_zero_le_card_support_sub_one` and
`one_sub_div_minSupportProb_le_exp`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u

/-- Pointwise error probability of a deterministic tree algorithm `ClassicalAlg.ofTree t`. -/
theorem errorProbAt_ofTree {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype Y]
    [MeasurableSpace Out] (t : OracleTree X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) :
    (ClassicalAlg.ofTree.{u} t).errorProbAt N F θ = t.errorProb N F θ := by
  let π := ClassicalAlg.ofTree.{u} t
  have hfn : (fun r : π.Seed ↦ (π.tree r).errorProb N F θ) = fun _ ↦ t.errorProb N F θ := rfl
  change ∫ r : π.Seed, (π.tree r).errorProb N F θ ∂(π.law : Measure π.Seed) = _
  rw [hfn, integral_const]
  simp [Measure.real]

/-- Pointwise expected query cost of a deterministic tree algorithm `ClassicalAlg.ofTree t`. -/
theorem expectedCostAt_ofTree {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype X]
    [Fintype Y] [MeasurableSpace Out] (t : OracleTree X Y Out) (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (ClassicalAlg.ofTree.{u} t).expectedCostAt N θ = t.expectedCost N θ := by
  let π := ClassicalAlg.ofTree.{u} t
  rw [← π.integral_expectedCost_eq]
  have hfn : (fun r : π.Seed ↦ (π.tree r).expectedCost N θ) = fun _ ↦ t.expectedCost N θ := rfl
  rw [hfn, integral_const]
  simp [Measure.real]


/-! ### Section 5.2: Classical Continuity at Zero Error (`ε = 0`) -/

section ClassicalContinuityZero

/-- Against a deterministic oracle, any single deterministic oracle tree has error `0` or `1`. -/
private theorem errorProb_eq_zero_or_one_of_isDeterministic {Θ X Y Out : Type*}
    [TopologicalSpace Θ] [Fintype Y] {N : ClassicalOracle Θ X Y} (hN : N.IsDeterministic)
    (F : Θ → Set Out) (θ : Θ) (t : OracleTree X Y Out) :
    t.errorProb N F θ = 0 ∨ t.errorProb N F θ = 1 := by
  induction t with
  | leaf o =>
    classical
    rw [OracleTree.errorProb_leaf]
    by_cases h : o ∈ F θ <;> simp [h]
  | query x next ih =>
    classical
    obtain ⟨y₀, hy₀⟩ := hN.exists_prob_eq_one θ x
    have hother : ∀ y ≠ y₀, N.prob θ x y = 0 := fun y hy ↦ by
      have hsum := N.sum_prob θ x
      rw [← add_sum_erase univ _ (mem_univ y₀), hy₀] at hsum
      have h0 : ∑ z ∈ univ.erase y₀, N.prob θ x z = 0 := by linarith
      exact le_antisymm
        ((single_le_sum (fun z _ ↦ N.prob_nonneg θ x z) (mem_erase.mpr ⟨hy, mem_univ y⟩)).trans_eq
          h0)
        (N.prob_nonneg θ x y)
    have hstep : (OracleTree.query x next).errorProb N F θ = (next y₀).errorProb N F θ := by
      change ∑ y, N.prob θ x y * (next y).errorProb N F θ = _
      rw [Finset.sum_eq_single y₀]
      · simp [hy₀]
      · intro y _ hy; simp [hother y hy]
      · intro hn; exact absurd (mem_univ y₀) hn
    rw [hstep]
    exact ih y₀

/-- Seed-selective fallback combinator: run `π` off the measurable bad-seed set `bad`, and switch
to an independent copy of `π'` on `bad`. -/
private noncomputable def fallbackOnBad {X Y Out : Type*} [Fintype Y]
    [MeasurableSpace Out] (π π' : ClassicalAlg.{u} X Y Out) {bad : Set π.Seed}
    (hbad : MeasurableSet bad) : ClassicalAlg.{u} X Y Out := by
  classical
  exact
    { bound := max π.bound π'.bound
      Seed := π.Seed × π'.Seed
      instMeas := inferInstance
      law := ⟨(π.law : Measure π.Seed).prod (π'.law : Measure π'.Seed), inferInstance⟩
      tree := fun p ↦ if p.1 ∈ bad then π'.tree p.2 else π.tree p.1
      depth_le := fun p ↦ by
        by_cases h : p.1 ∈ bad
        · simp [h, (π'.depth_le p.2).trans (le_max_right _ _)]
        · simp [h, (π.depth_le p.1).trans (le_max_left _ _)]
      measurableSet_skeleton := fun s ↦ by
        have heq : {p : π.Seed × π'.Seed |
            (if p.1 ∈ bad then π'.tree p.2 else π.tree p.1).skeleton = s} =
            (bad ×ˢ {r' | (π'.tree r').skeleton = s}) ∪
              (badᶜ ×ˢ {r | (π.tree r).skeleton = s} ×ˢ (Set.univ : Set π'.Seed) |>.preimage
                fun p : π.Seed × π'.Seed ↦ (p.1, p.1, p.2)) := by
          ext ⟨r, r'⟩
          by_cases h : r ∈ bad <;> simp [h]
        rw [heq]
        exact (hbad.prod (π'.measurableSet_skeleton s)).union
          ((hbad.compl.prod ((π.measurableSet_skeleton s).prod MeasurableSet.univ)).preimage
            (measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)))
      measurable_outputOr := fun o₀ ys E hE ↦ by
        have heq : (fun p : π.Seed × π'.Seed ↦
            (if p.1 ∈ bad then π'.tree p.2 else π.tree p.1).outputOr o₀ ys) ⁻¹' E =
            (bad ×ˢ ((fun r' ↦ (π'.tree r').outputOr o₀ ys) ⁻¹' E)) ∪
              ((badᶜ ∩ ((fun r ↦ (π.tree r).outputOr o₀ ys) ⁻¹' E)) ×ˢ
                (Set.univ : Set π'.Seed)) := by
          ext ⟨r, r'⟩
          by_cases h : r ∈ bad <;> simp [h]
        rw [heq]
        exact (hbad.prod (hE.preimage (π'.measurable_outputOr o₀ ys))).union
          ((hbad.compl.inter (hE.preimage (π.measurable_outputOr o₀ ys))).prod
            MeasurableSet.univ) }

private theorem expectedCostAt_fallbackOnBad_le {Θ X Y Out : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [MeasurableSpace Out]
    (π π' : ClassicalAlg.{u} X Y Out) {bad : Set π.Seed} (hbad : MeasurableSet bad)
    (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (fallbackOnBad π π' hbad).expectedCostAt N θ ≤
      π.expectedCostAt N θ + (π.law : Measure π.Seed).real bad * π'.expectedCostAt N θ := by
  classical
  let σ := fallbackOnBad π π' hbad
  rw [← σ.integral_expectedCost_eq, ← π.integral_expectedCost_eq, ← π'.integral_expectedCost_eq]
  have hint₁ : Integrable (fun r ↦ (π.tree r).expectedCost N θ) (π.law : Measure π.Seed) :=
    π.integrable_tree_of_skeleton (fun t ↦ t.expectedCost N θ) (fun s ↦ s.expectedCost N θ)
      (fun t ↦ (t.expectedCost_skeleton N θ).symm)
  have hint₂ : Integrable (fun r' ↦ (π'.tree r').expectedCost N θ) (π'.law : Measure π'.Seed) :=
    π'.integrable_tree_of_skeleton (fun t ↦ t.expectedCost N θ) (fun s ↦ s.expectedCost N θ)
      (fun t ↦ (t.expectedCost_skeleton N θ).symm)
  have hint_σ : Integrable (fun p : σ.Seed ↦ (σ.tree p).expectedCost N θ)
      (σ.law : Measure σ.Seed) :=
    σ.integrable_tree_of_skeleton (fun t ↦ t.expectedCost N θ) (fun s ↦ s.expectedCost N θ)
      (fun t ↦ (t.expectedCost_skeleton N θ).symm)
  let g : π.Seed × π'.Seed → ℝ := fun p ↦
    (π.tree p.1).expectedCost N θ +
      (bad.indicator (fun _ ↦ (1 : ℝ)) p.1) * (π'.tree p.2).expectedCost N θ
  have hg_int : Integrable g ((π.law : Measure π.Seed).prod (π'.law : Measure π'.Seed)) :=
    (hint₁.comp_fst _).add (((integrable_const (1 : ℝ)).indicator hbad).mul_prod hint₂)
  have hle : ∀ p : π.Seed × π'.Seed, (σ.tree p).expectedCost N θ ≤ g p := fun ⟨r, r'⟩ ↦ by
    dsimp only [g, σ, fallbackOnBad]
    by_cases h : r ∈ bad
    · simp only [h, ↓reduceIte, Set.indicator_of_mem, one_mul]
      linarith [(π.tree r).expectedCost_nonneg N θ]
    · simp [h, Set.indicator_of_notMem]
  calc ∫ p, (σ.tree p).expectedCost N θ ∂(σ.law : Measure σ.Seed)
      ≤ ∫ p, g p ∂((π.law : Measure π.Seed).prod (π'.law : Measure π'.Seed)) :=
        integral_mono hint_σ hg_int hle
    _ = (∫ r, (π.tree r).expectedCost N θ ∂(π.law : Measure π.Seed)) +
          (π.law : Measure π.Seed).real bad *
            ∫ r', (π'.tree r').expectedCost N θ ∂(π'.law : Measure π'.Seed) := by
        dsimp only [g]
        rw [integral_add (hint₁.comp_fst _)
            (((integrable_const (1 : ℝ)).indicator hbad).mul_prod hint₂),
          MeasureTheory.integral_prod _ (hint₁.comp_fst _),
          integral_prod_mul (bad.indicator fun _ ↦ (1 : ℝ))
            (fun r' ↦ (π'.tree r').expectedCost N θ),
          integral_indicator_const _ hbad]
        simp [smul_eq_mul]

private theorem errorProbAt_fallbackOnBad_of_zero {Θ X Y Out : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [Fintype Y] [MeasurableSpace Out]
    (π π' : ClassicalAlg.{u} X Y Out) {bad : Set π.Seed} (hbad : MeasurableSet bad)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out} (_hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1})
    {θ : Θ} (hgood : ∀ r ∉ bad, (π.tree r).errorProb N F θ = 0) :
    (fallbackOnBad π π' hbad).errorProbAt N F θ =
      (π.law : Measure π.Seed).real bad * π'.errorProbAt N F θ := by
  classical
  let σ := fallbackOnBad π π' hbad
  have hpt : ∀ p : π.Seed × π'.Seed,
      (σ.tree p).errorProb N F θ =
        (bad.indicator (fun _ ↦ (1 : ℝ)) p.1) * (π'.tree p.2).errorProb N F θ := fun ⟨r, r'⟩ ↦ by
    dsimp only [σ, fallbackOnBad]
    by_cases h : r ∈ bad
    · simp [h]
    · simp [h, hgood r h]
  rw [ClassicalAlg.errorProbAt_eq_integral, ClassicalAlg.errorProbAt_eq_integral]
  change ∫ p : π.Seed × π'.Seed, (σ.tree p).errorProb N F θ
      ∂((π.law : Measure π.Seed).prod (π'.law : Measure π'.Seed)) = _
  simp_rw [hpt]
  rw [integral_prod_mul (bad.indicator fun _ ↦ (1 : ℝ)) (fun r' ↦ (π'.tree r').errorProb N F θ),
    integral_indicator_const _ hbad, smul_eq_mul, mul_one]

/-- **Lemma `Lem_conti_0_CD` (sharp deterministic form)** (`Proof_continuity.tex:44–53`):
For a classical distributional problem `P_D` on a finite space `Θ` whose oracle `N_Θ` is
deterministic, for every `α ≥ 0` and every `ε > 0` with `√ε < μ_min`,
`D̄([P_D, α]) ≤ D̄([P_D, ε]) + √ε · D̄([P_D, α / √ε])` (assuming `[P_D, α / √ε] ≠ ∅`, which holds
automatically for `α > 0` and equals `[P_D, 0] ≠ ∅` for `α = 0`). -/
theorem lem_conti_0_cd_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hε_lt : Real.sqrt ε < minSupportProb P.dist)
    (hfeas' : (P.feasible (α / Real.sqrt ε)).Nonempty) :
    P.exp α ≤ P.exp ε + Real.sqrt ε * P.exp (α / Real.sqrt ε) := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := half_pos hη
  have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε)
  have : Nonempty (P.feasible (α / Real.sqrt ε)) := hfeas'.to_subtype
  obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε) hη2)
  obtain ⟨⟨π', hπ'⟩, hlt'⟩ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp (α / Real.sqrt ε)) (div_pos hη2 hsq_pos))
  let bad : Set π.Seed :=
    ⋃ θ ∈ probSupport P.dist, {r : π.Seed | 0 < (π.tree r).errorProb P.oracle P.target θ}
  have hbad_meas : MeasurableSet bad :=
    Finset.measurableSet_biUnion _ fun θ _ ↦
      measurableSet_Ioi.preimage
        ((π.measurable_tree_errorProb P.oracle P.measurableSet_target).comp
          (measurable_id.prodMk measurable_const))
  have hbad_prob : (π.law : Measure π.Seed).real bad ≤ Real.sqrt ε := by
    have hpt : ∀ r : π.Seed,
        minSupportProb P.dist * bad.indicator (fun _ ↦ (1 : ℝ)) r ≤
          ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
            (π.tree r).errorProb P.oracle P.target θ := fun r ↦ by
      by_cases hr : r ∈ bad
      · simp only [hr, Set.indicator_of_mem, mul_one]
        obtain ⟨θ₀, hθ₀, hpos⟩ := Set.mem_iUnion₂.mp hr
        have h1 : (π.tree r).errorProb P.oracle P.target θ₀ = 1 :=
          (errorProb_eq_zero_or_one_of_isDeterministic hdet P.target θ₀ (π.tree r)).resolve_left
            hpos.ne'
        calc minSupportProb P.dist
            ≤ (P.dist : Measure Θ).real {θ₀} * 1 := by
              rw [mul_one]
              exact minSupportProb_le P.dist ((mem_probSupport_iff P.dist θ₀).mp hθ₀)
          _ = (P.dist : Measure Θ).real {θ₀} * (π.tree r).errorProb P.oracle P.target θ₀ := by
              rw [h1]
          _ ≤ ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
                (π.tree r).errorProb P.oracle P.target θ :=
              single_le_sum (fun θ _ ↦ mul_nonneg measureReal_nonneg
                ((π.tree r).errorProb_nonneg P.oracle P.target θ)) (mem_univ θ₀)
      · rw [Set.indicator_of_notMem hr, mul_zero]
        exact sum_nonneg fun θ _ ↦
          mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ _)
    have hint_lhs : Integrable
        (fun r ↦ minSupportProb P.dist * bad.indicator (fun _ ↦ (1 : ℝ)) r)
        (π.law : Measure π.Seed) :=
      ((integrable_const (1 : ℝ)).indicator hbad_meas).const_mul _
    have hint_rhs : Integrable
        (fun r ↦ ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
          (π.tree r).errorProb P.oracle P.target θ)
        (π.law : Measure π.Seed) :=
      integrable_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _
    have hmul_le : minSupportProb P.dist * (π.law : Measure π.Seed).real bad ≤ ε := by
      calc minSupportProb P.dist * (π.law : Measure π.Seed).real bad
          = ∫ r, minSupportProb P.dist * bad.indicator (fun _ ↦ (1 : ℝ)) r
              ∂(π.law : Measure π.Seed) := by
            rw [integral_const_mul, integral_indicator_const _ hbad_meas, smul_eq_mul, mul_one]
        _ ≤ ∫ r, (∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
              (π.tree r).errorProb P.oracle P.target θ) ∂(π.law : Measure π.Seed) :=
            integral_mono hint_lhs hint_rhs hpt
        _ = π.distErrorProb P.oracle P.target P.dist := by
            rw [integral_finsetSum _ fun θ _ ↦
              (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _,
              ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
            exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
        _ ≤ ε := hπ
    have hmin_pos := minSupportProb_pos P.dist
    have hdiv : (π.law : Measure π.Seed).real bad ≤ ε / minSupportProb P.dist :=
      (le_div_iff₀ hmin_pos).mpr (by linarith)
    refine hdiv.trans ?_
    rw [div_le_iff₀ hmin_pos]
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
      _ ≤ Real.sqrt ε * minSupportProb P.dist :=
          mul_le_mul_of_nonneg_left hε_lt.le hsq_pos.le
  let σ := fallbackOnBad π π' hbad_meas
  have hσ_feas : σ ∈ P.feasible α := by
    change σ.distErrorProb P.oracle P.target P.dist ≤ α
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
    have hsum_eq : ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
        σ.errorProbAt P.oracle P.target θ =
        (π.law : Measure π.Seed).real bad * π'.distErrorProb P.oracle P.target P.dist := by
      rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist, mul_sum]
      refine sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ probSupport P.dist
      · have hgood : ∀ r ∉ bad, (π.tree r).errorProb P.oracle P.target θ = 0 := fun r hr ↦ by
          have hle0 : ¬(0 < (π.tree r).errorProb P.oracle P.target θ) := fun hp ↦
            hr (Set.mem_biUnion hθ hp)
          exact le_antisymm (not_lt.mp hle0) ((π.tree r).errorProb_nonneg _ _ _)
        rw [errorProbAt_fallbackOnBad_of_zero π π' hbad_meas P.oracle P.measurableSet_target hgood]
        ring
      · have h0 : (P.dist : Measure Θ).real {θ} = 0 :=
          le_antisymm (not_lt.mp (mt (mem_probSupport_iff P.dist θ).mpr hθ)) measureReal_nonneg
        rw [h0, zero_mul, zero_mul, mul_zero]
    rw [hsum_eq]
    calc (π.law : Measure π.Seed).real bad * π'.distErrorProb P.oracle P.target P.dist
        ≤ Real.sqrt ε * (α / Real.sqrt ε) :=
          mul_le_mul hbad_prob hπ' (π'.distErrorProb_nonneg _ _ _) hsq_pos.le
      _ = α := mul_div_cancel₀ α hsq_pos.ne'
  have hσ_cost : σ.expectedCost P.oracle P.dist ≤
      π.expectedCost P.oracle P.dist +
        Real.sqrt ε * π'.expectedCost P.oracle P.dist := by
    simp_rw [ClassicalAlg.expectedCost_eq_integral]
    rw [integral_fintype_prob P.dist, integral_fintype_prob P.dist, integral_fintype_prob P.dist,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun θ _ ↦ ?_
    have hpt := expectedCostAt_fallbackOnBad_le π π' hbad_meas P.oracle θ
    have hle' : (π.law : Measure π.Seed).real bad * π'.expectedCostAt P.oracle θ ≤
        Real.sqrt ε * π'.expectedCostAt P.oracle θ :=
      mul_le_mul_of_nonneg_right hbad_prob (π'.expectedCostAt_nonneg P.oracle θ)
    have hm : (P.dist : Measure Θ).real {θ} * σ.expectedCostAt P.oracle θ ≤
        (P.dist : Measure Θ).real {θ} *
          (π.expectedCostAt P.oracle θ + Real.sqrt ε * π'.expectedCostAt P.oracle θ) :=
      mul_le_mul_of_nonneg_left (hpt.trans (by linarith)) measureReal_nonneg
    linarith
  have _ := hα
  calc P.exp α
      ≤ σ.expectedCost P.oracle P.dist :=
        ciInf_le ⟨(0 : ℝ), by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible α)
    _ ≤ π.expectedCost P.oracle P.dist + Real.sqrt ε * π'.expectedCost P.oracle P.dist := hσ_cost
    _ ≤ (P.exp ε + η / 2) +
          Real.sqrt ε * (P.exp (α / Real.sqrt ε) + (η / 2) / Real.sqrt ε) :=
        add_le_add hlt.le (mul_le_mul_of_nonneg_left hlt'.le hsq_pos.le)
    _ = P.exp ε + Real.sqrt ε * P.exp (α / Real.sqrt ε) + η := by
        rw [mul_add, mul_div_cancel₀ (η / 2) hsq_pos.ne']
        ring

/-- Mixing any `μ ∈ P(Θ)` with weight `t ∈ (0, 1]` on the uniform distribution `U_Θ` produces a
full-support distribution with `μ̄_min ≥ t / |Θ|`. -/
private theorem minSupportProb_mixProbTwo_uniform_ge {Θ : Type u}
    [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (μ : ProbabilityMeasure Θ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / (Fintype.card Θ : ℝ) ≤ minSupportProb (mixProbTwo μ (uniformProb Θ) ht0.le ht1) := by
  refine le_minSupportProb _ fun θ _ ↦ ?_
  rw [mixProbTwo_real_apply, uniformProb_real_singleton]
  have h1 : 0 ≤ (1 - t) * (μ : Measure Θ).real {θ} :=
    mul_nonneg (sub_nonneg.mpr ht1) measureReal_nonneg
  have h2 : t * (1 / (Fintype.card Θ : ℝ)) = t / (Fintype.card Θ : ℝ) := mul_one_div _ _
  linarith

/-- Any algorithm with zero distributional error under a full-support measure `(1 - t) μ + t U_Θ`
(`t > 0`) has zero worst-case error on every `θ ∈ Θ`. -/
private theorem feasible_zero_mixUniform_eq {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (P.toDist (mixProbTwo μ (uniformProb Θ) ht0.le ht1)).feasible 0 = P.feasible 0 := by
  let μbar := mixProbTwo μ (uniformProb Θ) ht0.le ht1
  ext π
  refine ⟨fun hπ θ ↦ ?_, fun hπ ↦ P.feasible_subset_dist μbar 0 hπ⟩
  have hsum : ∑ θ' : Θ, (μbar : Measure Θ).real {θ'} * π.errorProbAt P.oracle P.target θ' ≤ 0 := by
    rw [← integral_fintype_prob μbar]
    exact hπ
  have hterm : (μbar : Measure Θ).real {θ} * π.errorProbAt P.oracle P.target θ ≤ 0 :=
    (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
      (π.errorProbAt_nonneg P.oracle P.target θ'))
      (mem_univ θ)).trans hsum
  have hpos : 0 < (μbar : Measure Θ).real {θ} := by
    have hcard : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
    have hle : t / (Fintype.card Θ : ℝ) ≤ (μbar : Measure Θ).real {θ} := by
      rw [mixProbTwo_real_apply, uniformProb_real_singleton]
      have h1 : 0 ≤ (1 - t) * (μ : Measure Θ).real {θ} :=
        mul_nonneg (sub_nonneg.mpr ht1) measureReal_nonneg
      linarith [mul_one_div t (Fintype.card Θ : ℝ)]
    exact (div_pos ht0 hcard).trans_le hle
  by_contra hlt
  push Not at hlt
  linarith [mul_pos hpos hlt]

private theorem feasible_zero_nonempty_of_isDeterministic_aux {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic) :
    (P.feasible 0).Nonempty := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℝ := 1 / (2 * (Fintype.card Θ : ℝ))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨π, hπ⟩ := P.feasible_pos ε hε_pos
  let g : π.Seed → ℝ := fun r ↦ ∑ θ : Θ, (π.tree r).errorProb P.oracle P.target θ
  have hg_int : Integrable g (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ
  have hint_lt1 : ∫ r, g r ∂(π.law : Measure π.Seed) < 1 := by
    dsimp only [g]
    rw [integral_finsetSum _ fun θ _ ↦
      π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ]
    calc ∑ θ : Θ, π.errorProbAt P.oracle P.target θ
        ≤ ∑ _θ : Θ, ε := sum_le_sum fun θ _ ↦ hπ θ
      _ = (Fintype.card Θ : ℝ) * (1 / (2 * (Fintype.card Θ : ℝ))) := by simp [ε]
      _ = 1 / 2 := by field_simp [hcard_pos.ne']
      _ < 1 := by norm_num
  have hex : ∃ r : π.Seed, g r < 1 := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ℝ) ≤ ∫ r, g r ∂(π.law : Measure π.Seed) := by
      calc (1 : ℝ) = ∫ _r, (1 : ℝ) ∂(π.law : Measure π.Seed) := by simp
        _ ≤ ∫ r, g r ∂(π.law : Measure π.Seed) :=
            integral_mono (integrable_const 1) hg_int hall
    linarith
  obtain ⟨r, hr⟩ := hex
  refine ⟨ClassicalAlg.ofTree (π.tree r), fun θ ↦ ?_⟩
  rw [errorProbAt_ofTree]
  rcases errorProb_eq_zero_or_one_of_isDeterministic hdet P.target θ (π.tree r) with h0 | h1
  · exact h0.le
  · exfalso
    have hge : (1 : ℝ) ≤ g r := by
      rw [← h1]
      exact single_le_sum (fun θ' _ ↦ (π.tree r).errorProb_nonneg P.oracle P.target θ')
        (mem_univ θ)
    linarith

private theorem distExp_toDist_le_randExp {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (P.toDist μ).exp ε ≤ P.exp ε := by
  have : Nonempty (P.feasible ε) := hfeas.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨μ⟩
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have hπD : π ∈ (P.toDist μ).feasible ε := P.feasible_subset_dist μ ε hπ
  exact (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
    (⟨π, hπD⟩ : (P.toDist μ).feasible ε)).trans
    (le_ciSup ⟨(π.worstCost : ℝ), by rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ μ)

private theorem lem_conti_0_cr_deterministic_tight {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) :
    (1 - δ / 2 - δ / (4 * (Fintype.card Θ : ℝ))) *
        P.exp (2 * α * (Fintype.card Θ : ℝ) / δ) ≤
      P.exp ((δ / (4 * (Fintype.card Θ : ℝ))) ^ 2) := by
  have hcard : (1 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast Fintype.card_pos (α := Θ)
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := by linarith
  let td : ℝ := δ / (4 * (Fintype.card Θ : ℝ))
  have htd_pos : 0 < td := div_pos hδ0 (by positivity)
  let eps : ℝ := td ^ 2
  have heps_pos : 0 < eps := sq_pos_of_pos htd_pos
  let eps' : ℝ := 2 * α * (Fintype.card Θ : ℝ) / δ
  have heps'_nn : 0 ≤ eps' := by dsimp only [eps']; positivity
  have hfeas0 : (P.feasible 0).Nonempty := feasible_zero_nonempty_of_isDeterministic_aux P hdet
  have hfeas_eps' : (P.feasible eps').Nonempty := hfeas0.mono (P.feasible_mono heps'_nn)
  have hfeas_div : (P.feasible (α / td)).Nonempty :=
    hfeas0.mono (P.feasible_mono (div_nonneg hα0 htd_pos.le))
  have hfeas_eps : (P.feasible eps).Nonempty := P.feasible_pos eps heps_pos
  have hdual : P.exp eps' = P.expDual eps' := (randExp_eq_randExpDual P hfeas_eps').1
  have hpt : ∀ μ : ProbabilityMeasure Θ,
      (1 - δ / 2) * (⨅ σ : P.feasible eps', σ.1.expectedCost P.oracle μ) ≤
        P.exp eps + td * P.exp (α / td) := by
    intro μ
    have ht0 : 0 < δ / 2 := half_pos hδ0
    have ht1 : δ / 2 ≤ 1 := by linarith
    let μbar := mixProbTwo μ (uniformProb Θ) ht0.le ht1
    let PD := P.toDist μbar
    have hsqrt_eq : Real.sqrt eps = td := Real.sqrt_sq htd_pos.le
    have hsqrt_min : Real.sqrt eps < minSupportProb PD.dist := by
      rw [hsqrt_eq]
      refine lt_of_lt_of_le ?_ (minSupportProb_mixProbTwo_uniform_ge μ ht0 ht1)
      have h2td : (δ / 2) / (Fintype.card Θ : ℝ) = 2 * td := by dsimp only [td]; ring
      rw [h2td]
      linarith
    have hPD_feas_div : (PD.feasible (α / td)).Nonempty :=
      hfeas_div.mono (P.feasible_subset_dist μbar (α / td))
    have hPD_feas_α : (PD.feasible α).Nonempty :=
      (hfeas0.mono (P.feasible_mono hα0)).mono (P.feasible_subset_dist μbar α)
    have hcd := lem_conti_0_cd_deterministic PD hdet hα0 heps_pos hsqrt_min
      (by rwa [hsqrt_eq])
    rw [hsqrt_eq] at hcd
    have hPD_sub : PD.feasible α ⊆ P.feasible eps' := by
      intro π hπ θ
      have hsum : ∑ θ' : Θ, (μbar : Measure Θ).real {θ'} *
          π.errorProbAt P.oracle P.target θ' ≤ α := by
        rw [← integral_fintype_prob μbar]; exact hπ
      have hmin_ge : 2 * td ≤ (μbar : Measure Θ).real {θ} := by
        rw [mixProbTwo_real_apply, uniformProb_real_singleton]
        have h1 : 0 ≤ (1 - δ / 2) * (μ : Measure Θ).real {θ} :=
          mul_nonneg (sub_nonneg.mpr ht1) measureReal_nonneg
        have h2 : 2 * td = (δ / 2) * (1 / (Fintype.card Θ : ℝ)) := by dsimp only [td]; ring
        linarith
      have hterm : 2 * td * π.errorProbAt P.oracle P.target θ ≤ α :=
        calc 2 * td * π.errorProbAt P.oracle P.target θ
            ≤ (μbar : Measure Θ).real {θ} * π.errorProbAt P.oracle P.target θ :=
              mul_le_mul_of_nonneg_right hmin_ge (π.errorProbAt_nonneg P.oracle P.target θ)
          _ ≤ ∑ θ' : Θ, (μbar : Measure Θ).real {θ'} * π.errorProbAt P.oracle P.target θ' :=
              single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
                (π.errorProbAt_nonneg P.oracle P.target θ')) (mem_univ θ)
          _ ≤ α := hsum
      have heps'_eq : α / (2 * td) = eps' := by
        dsimp only [eps', td]; field_simp [hδ0.ne', hcard_pos.ne']; ring
      rw [← heps'_eq, le_div_iff₀ (by positivity)]
      linarith
    have hPD_ge : (1 - δ / 2) * (⨅ σ : P.feasible eps', σ.1.expectedCost P.oracle μ) ≤
        PD.exp α := by
      have : Nonempty (PD.feasible α) := hPD_feas_α.to_subtype
      refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
      have hmix : π.expectedCost P.oracle μbar =
          (1 - δ / 2) * π.expectedCost P.oracle μ +
            (δ / 2) * π.expectedCost P.oracle (uniformProb Θ) :=
        integral_mixProbTwo μ (uniformProb Θ) ht0.le ht1 (π.continuous_expectedCostAt P.oracle)
      have hle0 : (⨅ σ : P.feasible eps', σ.1.expectedCost P.oracle μ) ≤
          π.expectedCost P.oracle μ :=
        ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg P.oracle μ⟩
          (⟨π, hPD_sub hπ⟩ : P.feasible eps')
      have hnnU : 0 ≤ (δ / 2) * π.expectedCost P.oracle (uniformProb Θ) :=
        mul_nonneg ht0.le (π.expectedCost_nonneg P.oracle (uniformProb Θ))
      calc (1 - δ / 2) * (⨅ σ : P.feasible eps', σ.1.expectedCost P.oracle μ)
          ≤ (1 - δ / 2) * π.expectedCost P.oracle μ :=
            mul_le_mul_of_nonneg_left hle0 (by linarith)
        _ ≤ π.expectedCost P.oracle μbar := by linarith
    have h1 := distExp_toDist_le_randExp P μbar hfeas_eps
    have h2 := distExp_toDist_le_randExp P μbar hfeas_div
    linarith [mul_le_mul_of_nonneg_left h2 htd_pos.le]
  have hsup : (1 - δ / 2) * P.exp eps' ≤ P.exp eps + td * P.exp (α / td) := by
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb θ₀⟩
    rw [hdual, ← le_div_iff₀' (by linarith)]
    refine ciSup_le fun μ ↦ ?_
    rw [le_div_iff₀ (by linarith)]
    linarith [hpt μ]
  have heps'_le : eps' ≤ α / td := by
    have h2 : eps' = (1 / 2) * (α / td) := by
      dsimp only [eps', td]; field_simp [hδ0.ne', hcard_pos.ne']; ring
    rw [h2]
    linarith [div_nonneg hα0 htd_pos.le]
  have hexp_mono : P.exp (α / td) ≤ P.exp eps' := P.exp_anti heps'_le hfeas_eps'
  have hmul := mul_le_mul_of_nonneg_left hexp_mono htd_pos.le
  linarith

/-- **Lemma `Lem_conti_0_CR` (full general-`α` deterministic form)**
(`Proof_continuity.tex:118–126`): for a classical randomized problem `P_R` on a nonempty finite
space `Θ` whose oracle `N_Θ` is deterministic, for every `δ ∈ (0, 1)` and every `α ≥ 0` (in
particular for `α ∈ [0, (δ / (4 |Θ|))^3)` as in `Proof_continuity.tex:120`),
`(1 - 3δ / (4 - 2δ)) · R̄([P_R, 2α|Θ|/δ]) ≤ R̄([P_R, (δ / (4 |Θ|))^2])`. -/
theorem lem_conti_0_cr_deterministic_general {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    {δ α : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα0 : 0 ≤ α) :
    (1 - 3 * δ / (4 - 2 * δ)) * P.exp (2 * α * (Fintype.card Θ : ℝ) / δ) ≤
      P.exp ((δ / (4 * (Fintype.card Θ : ℝ))) ^ 2) := by
  have hcard : (1 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast Fintype.card_pos (α := Θ)
  have htd_le : δ / (4 * (Fintype.card Θ : ℝ)) ≤ δ / 4 :=
    div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have h34 : 3 * δ / 4 ≤ 3 * δ / (4 - 2 * δ) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hcoef : 1 - 3 * δ / (4 - 2 * δ) ≤ 1 - δ / 2 - δ / (4 * (Fintype.card Θ : ℝ)) := by linarith
  calc (1 - 3 * δ / (4 - 2 * δ)) * P.exp (2 * α * (Fintype.card Θ : ℝ) / δ)
      ≤ (1 - δ / 2 - δ / (4 * (Fintype.card Θ : ℝ))) *
          P.exp (2 * α * (Fintype.card Θ : ℝ) / δ) :=
        mul_le_mul_of_nonneg_right hcoef (P.exp_nonneg _)
    _ ≤ P.exp ((δ / (4 * (Fintype.card Θ : ℝ))) ^ 2) :=
        lem_conti_0_cr_deterministic_tight P hdet hδ0 hδ1 hα0

/-- **Lemma `Lem_conti_0_CR` (`α = 0` specialization with `1 - δ` prefactor)**
(`Proof_continuity.tex:118–126`): for a classical randomized problem `P_R` on a nonempty finite
space `Θ` with `[P_R, 0] ≠ ∅` whose oracle `N_Θ` is deterministic, for every `δ ∈ (0, 1)` and
every `ε ∈ (0, (δ / (4 |Θ|))^2)`, `(1 - δ) · R̄([P_R, 0]) ≤ R̄([P_R, ε])`. See also
`lem_conti_0_cr_deterministic_general` for the full `α ≥ 0` inequality with prefactor
`1 - 3δ / (4 - 2δ)`. -/
theorem lem_conti_0_cr_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (_hfeas0 : (P.feasible 0).Nonempty)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε_lt : ε < (δ / (4 * (Fintype.card Θ : ℝ))) ^ 2) :
    (1 - δ) * P.exp 0 ≤ P.exp ε := by
  have hcard : (1 : ℝ) ≤ Fintype.card Θ := by exact_mod_cast Fintype.card_pos (α := Θ)
  have htd_le : δ / (4 * (Fintype.card Θ : ℝ)) ≤ δ / 4 :=
    div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
  have hcoef : 1 - δ ≤ 1 - δ / 2 - δ / (4 * (Fintype.card Θ : ℝ)) := by linarith
  have htight := lem_conti_0_cr_deterministic_tight P hdet hδ0 hδ1 le_rfl
  simp only [mul_zero, zero_mul, zero_div] at htight
  calc (1 - δ) * P.exp 0
      ≤ (1 - δ / 2 - δ / (4 * (Fintype.card Θ : ℝ))) * P.exp 0 :=
        mul_le_mul_of_nonneg_right hcoef (P.exp_nonneg 0)
    _ ≤ P.exp ((δ / (4 * (Fintype.card Θ : ℝ))) ^ 2) := htight
    _ ≤ P.exp ε := P.exp_anti hε_lt.le (P.feasible_pos ε hε0)

/-! #### Unconditional Stochastic Continuity at `ε = 0` (`lim_{ε →
  0+} C̄([P_C, ε]) = C̄([P_C, 0])`) -/

/-- Minimum strictly positive transition probability `min_{p_θ(y|x) > 0} p_θ(y|x) ∈ (0, 1]` of a
classical stochastic oracle on finite `Θ, X, Y`. -/
private noncomputable def minPosOracleProb {Θ X Y : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype X] [Fintype Y] (N : ClassicalOracle Θ X Y) : ℝ := by
  classical
  let pos := (univ : Finset (Θ × X × Y)).filter fun q ↦ 0 < N.prob q.1 q.2.1 q.2.2
  exact if h : pos.Nonempty then pos.inf' h (fun q ↦ N.prob q.1 q.2.1 q.2.2) else 1

private theorem minPosOracleProb_pos {Θ X Y : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype X] [Fintype Y] (N : ClassicalOracle Θ X Y) :
    0 < minPosOracleProb N := by
  classical
  unfold minPosOracleProb
  dsimp only
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro q hq
    exact (mem_filter.mp hq).2
  · exact zero_lt_one

private theorem minPosOracleProb_le_one {Θ X Y : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype X] [Fintype Y] (N : ClassicalOracle Θ X Y) :
    minPosOracleProb N ≤ 1 := by
  classical
  unfold minPosOracleProb
  dsimp only
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    exact (Finset.inf'_le _ hq).trans (N.prob_le_one q.1 q.2.1 q.2.2)
  · exact le_rfl

private theorem minPosOracleProb_le {Θ X Y : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype X] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {θ : Θ} {x : X} {y : Y} (h : 0 < N.prob θ x y) :
    minPosOracleProb N ≤ N.prob θ x y := by
  classical
  unfold minPosOracleProb
  have hmem : (θ, x, y) ∈ (univ : Finset (Θ × X × Y)).filter
      fun q ↦ 0 < N.prob q.1 q.2.1 q.2.2 := mem_filter.mpr ⟨mem_univ _, h⟩
  have hne : ((univ : Finset (Θ × X × Y)).filter fun q ↦ 0 < N.prob q.1 q.2.1 q.2.2).Nonempty :=
    ⟨(θ, x, y), hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ hmem

/-- Posterior-checked depth-`L` fallback conversion: run `t` for at most `L` queries while tracking
the unnormalized posterior vector `w : Θ → ℝ`; invoke the zero-error fallback `t₀` either upon
reaching depth `L` or upon reaching a leaf whose posterior failure probability is `≥ τ`. -/
private noncomputable def posteriorFallback {Θ X Y Out : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (F : Θ → Set Out)
    (t₀ : OracleTree X Y Out) (τ : ℝ) :
    ℕ → (Θ → ℝ) → OracleTree X Y Out → OracleTree X Y Out
  | _, w, .leaf o => by
      classical
      exact if (∑ θ with o ∉ F θ, w θ) < τ * (∑ θ, w θ) then .leaf o else t₀
  | 0, _, .query _ _ => t₀
  | L + 1, w, .query x next =>
      .query x fun y ↦ posteriorFallback N F t₀ τ L (fun θ ↦ w θ * N.prob θ x y) (next y)

private theorem errorProb_posteriorFallback_eq_zero {Θ X Y Out : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype X] [Fintype Y] (N : ClassicalOracle Θ X Y) (F : Θ → Set Out)
    (t₀ : OracleTree X Y Out) {τ : ℝ} (L : ℕ) :
    ∀ (w : Θ → ℝ) (t : OracleTree X Y Out) {c : ℝ},
      (∀ θ, 0 ≤ w θ) → ∑ θ, w θ ≤ 1 → τ ≤ c * (minPosOracleProb N) ^ L →
      (∀ θ, 0 < w θ → c ≤ w θ ∧ t₀.errorProb N F θ = 0) →
      ∀ θ, 0 < w θ → (posteriorFallback N F t₀ τ L w t).errorProb N F θ = 0 := by
  classical
  induction L with
  | zero =>
    intro w t c hw0 hw1 hτ hc θ hθ
    cases t with
    | query x next => exact (hc θ hθ).2
    | leaf o =>
      simp only [posteriorFallback]
      split_ifs with hlt
      · rw [OracleTree.errorProb_leaf]
        have hmem : o ∈ F θ := by
          by_contra hnot
          have hle_sum : w θ ≤ ∑ θ' with o ∉ F θ', w θ' :=
            single_le_sum (fun θ' _ ↦ hw0 θ') (mem_filter.mpr ⟨mem_univ θ, hnot⟩)
          have htau_le : τ ≤ w θ := (show τ ≤ c by simpa using hτ).trans (hc θ hθ).1
          have hsum_pos : 0 < ∑ θ', w θ' :=
            lt_of_lt_of_le hθ (single_le_sum (fun θ' _ ↦ hw0 θ') (mem_univ θ))
          have hτ_pos : 0 < τ := by
            by_contra hnp
            push Not at hnp
            have hnn : 0 ≤ ∑ θ' with o ∉ F θ', w θ' := sum_nonneg fun θ' _ ↦ hw0 θ'
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hnp hsum_pos.le]
          nlinarith [mul_le_of_le_one_right hτ_pos.le hw1]
        simp [hmem]
      · exact (hc θ hθ).2
  | succ L ih =>
    intro w t c hw0 hw1 hτ hc θ hθ
    cases t with
    | leaf o =>
      simp only [posteriorFallback]
      split_ifs with hlt
      · rw [OracleTree.errorProb_leaf]
        have hmem : o ∈ F θ := by
          by_contra hnot
          have hle_sum : w θ ≤ ∑ θ' with o ∉ F θ', w θ' :=
            single_le_sum (fun θ' _ ↦ hw0 θ') (mem_filter.mpr ⟨mem_univ θ, hnot⟩)
          have hp1 : (minPosOracleProb N) ^ (L + 1) ≤ 1 :=
            pow_le_one₀ (minPosOracleProb_pos N).le (minPosOracleProb_le_one N)
          have hc_pos : 0 < c := by
            by_contra hnp
            push Not at hnp
            have hτ_le0 : τ ≤ 0 :=
              hτ.trans (mul_nonpos_of_nonpos_of_nonneg hnp
                (pow_nonneg (minPosOracleProb_pos N).le _))
            have hsum_nn : 0 ≤ ∑ θ', w θ' := sum_nonneg fun θ' _ ↦ hw0 θ'
            have hnn : 0 ≤ ∑ θ' with o ∉ F θ', w θ' := sum_nonneg fun θ' _ ↦ hw0 θ'
            linarith [mul_nonpos_of_nonpos_of_nonneg hτ_le0 hsum_nn]
          have htau_le : τ ≤ w θ :=
            (hτ.trans (mul_le_of_le_one_right hc_pos.le hp1)).trans (hc θ hθ).1
          have hτ_pos : 0 < τ := by
            by_contra hnp
            push Not at hnp
            have hsum_nn : 0 ≤ ∑ θ', w θ' := sum_nonneg fun θ' _ ↦ hw0 θ'
            have hnn : 0 ≤ ∑ θ' with o ∉ F θ', w θ' := sum_nonneg fun θ' _ ↦ hw0 θ'
            linarith [mul_nonpos_of_nonpos_of_nonneg hnp hsum_nn]
          nlinarith [mul_le_of_le_one_right hτ_pos.le hw1]
        simp [hmem]
      · exact (hc θ hθ).2
    | query x next =>
      change ∑ y, N.prob θ x y *
        (posteriorFallback N F t₀ τ L (fun θ' ↦ w θ' * N.prob θ' x y) (next y)).errorProb
          N F θ = 0
      refine sum_eq_zero fun y _ ↦ ?_
      rcases eq_or_lt_of_le (N.prob_nonneg θ x y) with hp0 | hp_pos
      · simp [← hp0]
      · have hw'0 : ∀ θ', 0 ≤ w θ' * N.prob θ' x y :=
          fun θ' ↦ mul_nonneg (hw0 θ') (N.prob_nonneg θ' x y)
        have hw'1 : ∑ θ', w θ' * N.prob θ' x y ≤ 1 :=
          (sum_le_sum fun θ' _ ↦
            mul_le_of_le_one_right (hw0 θ') (N.prob_le_one θ' x y)).trans hw1
        have hτ' : τ ≤ (c * minPosOracleProb N) * (minPosOracleProb N) ^ L := by
          simpa [pow_succ, mul_assoc, mul_comm (minPosOracleProb N)] using hτ
        have hc' : ∀ θ', 0 < w θ' * N.prob θ' x y →
            c * minPosOracleProb N ≤ w θ' * N.prob θ' x y ∧ t₀.errorProb N F θ' = 0 := by
          intro θ' hpos'
          have hwθ' : 0 < w θ' := by
            by_contra hle; push Not at hle
            have heq0 : w θ' = 0 := le_antisymm hle (hw0 θ')
            simp [heq0] at hpos'
          have hpθ' : 0 < N.prob θ' x y := by
            by_contra hle; push Not at hle
            have heq0 : N.prob θ' x y = 0 := le_antisymm hle (N.prob_nonneg θ' x y)
            simp [heq0] at hpos'
          exact ⟨mul_le_mul (hc θ' hwθ').1 (minPosOracleProb_le N hpθ')
            (minPosOracleProb_pos N).le (hw0 θ'), (hc θ' hwθ').2⟩
        rw [ih _ (next y) hw'0 hw'1 hτ' hc' θ (mul_pos hθ hp_pos), mul_zero]

private theorem sum_expectedCost_posteriorFallback_le {Θ X Y Out : Type*} [TopologicalSpace Θ]
    [Fintype Θ] [Fintype Y] (N : ClassicalOracle Θ X Y) (F : Θ → Set Out)
    (t₀ : OracleTree X Y Out) {τ : ℝ} (hτ : 0 < τ) (L : ℕ) :
    ∀ (w : Θ → ℝ) (t : OracleTree X Y Out), (∀ θ, 0 ≤ w θ) →
      ∑ θ, w θ * (posteriorFallback N F t₀ τ L w t).expectedCost N θ ≤
        ∑ θ, w θ * t.expectedCost N θ +
          (t₀.depth : ℝ) *
            ((1 / τ) * (∑ θ, w θ * t.errorProb N F θ) + ∑ θ, w θ * t.tailProb N θ L) := by
  classical
  induction L with
  | zero =>
    intro w t hw0
    cases t with
    | query x next =>
      have htail1 : ∀ θ, (OracleTree.query x next).tailProb N θ 0 = 1 := fun θ ↦ by
        have hsum := (OracleTree.query x next).sum_stepProb N θ (le_refl _)
        have h0 : (OracleTree.query x next).stepProb N θ 0 = 0 := rfl
        rw [OracleTree.tailProb_eq_sum]
        have heq : (range ((OracleTree.query x next).depth + 1)).filter (0 < ·) =
            (range ((OracleTree.query x next).depth + 1)).erase 0 := by
          ext k; simp only [mem_filter, mem_range, mem_erase, Nat.pos_iff_ne_zero, and_comm]
        rw [heq, sum_erase_eq_sub (mem_range.mpr (Nat.zero_lt_succ _)), hsum, h0, sub_zero]
      simp only [posteriorFallback, htail1, mul_one]
      have h1 : ∑ θ, w θ * t₀.expectedCost N θ ≤ (t₀.depth : ℝ) * ∑ θ, w θ := by
        rw [mul_sum]
        exact sum_le_sum fun θ _ ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (t₀.expectedCost_le_depth N θ) (hw0 θ)
      have h2 : 0 ≤ ∑ θ, w θ * (OracleTree.query x next).expectedCost N θ :=
        sum_nonneg fun θ _ ↦ mul_nonneg (hw0 θ) ((OracleTree.query x next).expectedCost_nonneg N θ)
      have h3 : 0 ≤ (1 / τ) * ∑ θ, w θ * (OracleTree.query x next).errorProb N F θ :=
        mul_nonneg (by positivity)
          (sum_nonneg fun θ _ ↦
            mul_nonneg (hw0 θ) ((OracleTree.query x next).errorProb_nonneg N F θ))
      have hd : 0 ≤ (t₀.depth : ℝ) := Nat.cast_nonneg _
      nlinarith
    | leaf o =>
      have htail0 : ∀ θ, (OracleTree.leaf o : OracleTree X Y Out).tailProb N θ 0 = 0 :=
        fun θ ↦ OracleTree.tailProb_leaf N θ o 0
      have herr : ∑ θ, w θ * (OracleTree.leaf o : OracleTree X Y Out).errorProb N F θ =
          ∑ θ with o ∉ F θ, w θ := by
        rw [sum_filter]
        exact sum_congr rfl fun θ _ ↦ by
          rw [OracleTree.errorProb_leaf]; split_ifs <;> simp
      simp only [posteriorFallback, OracleTree.expectedCost_leaf, mul_zero, sum_const_zero,
        zero_add,
        htail0, add_zero, herr]
      split_ifs with hlt
      · simp only [OracleTree.expectedCost_leaf, mul_zero, sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by positivity) (sum_nonneg fun θ _ ↦ hw0 θ))
      · push Not at hlt
        have hsum_le : ∑ θ, w θ ≤ (1 / τ) * ∑ θ with o ∉ F θ, w θ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ, mul_comm]
          exact hlt
        calc ∑ θ, w θ * t₀.expectedCost N θ
            ≤ (t₀.depth : ℝ) * ∑ θ, w θ := by
              rw [mul_sum]
              exact sum_le_sum fun θ _ ↦ by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (t₀.expectedCost_le_depth N θ) (hw0 θ)
          _ ≤ (t₀.depth : ℝ) * ((1 / τ) * ∑ θ with o ∉ F θ, w θ) :=
              mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
  | succ L ih =>
    intro w t hw0
    cases t with
    | leaf o =>
      have htail0 : ∀ θ, (OracleTree.leaf o : OracleTree X Y Out).tailProb N θ (L + 1) = 0 :=
        fun θ ↦ OracleTree.tailProb_leaf N θ o (L + 1)
      have herr : ∑ θ, w θ * (OracleTree.leaf o : OracleTree X Y Out).errorProb N F θ =
          ∑ θ with o ∉ F θ, w θ := by
        rw [sum_filter]
        exact sum_congr rfl fun θ _ ↦ by
          rw [OracleTree.errorProb_leaf]; split_ifs <;> simp
      simp only [posteriorFallback, OracleTree.expectedCost_leaf, mul_zero, sum_const_zero,
        zero_add,
        htail0, add_zero, herr]
      split_ifs with hlt
      · simp only [OracleTree.expectedCost_leaf, mul_zero, sum_const_zero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (by positivity) (sum_nonneg fun θ _ ↦ hw0 θ))
      · push Not at hlt
        have hsum_le : ∑ θ, w θ ≤ (1 / τ) * ∑ θ with o ∉ F θ, w θ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ, mul_comm]
          exact hlt
        calc ∑ θ, w θ * t₀.expectedCost N θ
            ≤ (t₀.depth : ℝ) * ∑ θ, w θ := by
              rw [mul_sum]
              exact sum_le_sum fun θ _ ↦ by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (t₀.expectedCost_le_depth N θ) (hw0 θ)
          _ ≤ (t₀.depth : ℝ) * ((1 / τ) * ∑ θ with o ∉ F θ, w θ) :=
              mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    | query x next =>
      have htail_q : ∀ θ, (OracleTree.query x next).tailProb N θ (L + 1) =
          ∑ y, N.prob θ x y * (next y).tailProb N θ L := fun θ ↦ by
        have hB : (next : Y → OracleTree X Y Out) = next := rfl
        let D := (OracleTree.query x next).depth
        have hsub : ∀ y, (next y).depth ≤ D := fun y ↦ by
          have : (next y).depth ≤ univ.sup fun z ↦ (next z).depth :=
            le_sup (f := fun z ↦ (next z).depth) (mem_univ y)
          simp only [D, OracleTree.depth_query]; omega
        rw [(OracleTree.query x next).tailProb_eq_sum_range N θ (L + 1) (le_refl D)]
        have heq_f : (range (D + 1 + 1)).filter (L + 1 < ·) =
            ((range (D + 1)).filter (L < ·)).image Nat.succ := by
          ext k
          simp only [mem_filter, mem_range, mem_image]
          constructor
          · intro ⟨hk1, hk2⟩
            obtain ⟨m, rfl⟩ :=
              Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_trans (Nat.zero_lt_succ L) hk2))
            exact ⟨m, ⟨Nat.lt_of_succ_lt_succ hk1, Nat.lt_of_succ_lt_succ hk2⟩, rfl⟩
          · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
            exact ⟨Nat.succ_lt_succ hm1, Nat.succ_lt_succ hm2⟩
        have hlhs : (OracleTree.query x next).tailProb N θ (L + 1) =
            ∑ m ∈ (range (D + 1)).filter (L < ·),
              ∑ y, N.prob θ x y * (next y).stepProb N θ m := by
          rw [(OracleTree.query x next).tailProb_eq_sum_range N θ (L + 1) (Nat.le_succ D),
            heq_f, sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
          rfl
        rw [(OracleTree.query x next).tailProb_eq_sum_range N θ (L + 1) (le_refl D)] at hlhs
        rw [hlhs, sum_comm]
        exact sum_congr rfl fun y _ ↦ by
          rw [← mul_sum, ← (next y).tailProb_eq_sum_range N θ L (hsub y)]
      have hlhs : ∑ θ, w θ *
          (posteriorFallback N F t₀ τ (L + 1) w (OracleTree.query x next)).expectedCost N θ =
          (∑ θ, w θ) + ∑ y, ∑ θ, (w θ * N.prob θ x y) *
            (posteriorFallback N F t₀ τ L (fun θ' ↦ w θ' * N.prob θ' x y)
              (next y)).expectedCost N θ := by
        simp only [posteriorFallback, OracleTree.expectedCost_query, mul_add, mul_one,
          sum_add_distrib, mul_sum]
        rw [sum_comm]
        simp_rw [mul_assoc]
      rw [hlhs]
      have hstep : ∑ y, ∑ θ, (w θ * N.prob θ x y) *
            (posteriorFallback N F t₀ τ L (fun θ' ↦ w θ' * N.prob θ' x y)
              (next y)).expectedCost N θ ≤
          ∑ y, ((∑ θ, (w θ * N.prob θ x y) * (next y).expectedCost N θ) +
            (t₀.depth : ℝ) *
              ((1 / τ) * (∑ θ, (w θ * N.prob θ x y) * (next y).errorProb N F θ) +
                ∑ θ, (w θ * N.prob θ x y) * (next y).tailProb N θ L)) :=
        sum_le_sum fun y _ ↦
          ih (fun θ ↦ w θ * N.prob θ x y) (next y) fun θ ↦
            mul_nonneg (hw0 θ) (N.prob_nonneg θ x y)
      have hrhs_c : (∑ θ, w θ) + ∑ y, ∑ θ, (w θ * N.prob θ x y) * (next y).expectedCost N θ =
          ∑ θ, w θ * (OracleTree.query x next).expectedCost N θ := by
        rw [sum_comm]
        simp only [OracleTree.expectedCost_query, mul_add, mul_one, sum_add_distrib, mul_sum,
          mul_assoc]
      have hrhs_e : ∑ y, ∑ θ, (w θ * N.prob θ x y) * (next y).errorProb N F θ =
          ∑ θ, w θ * (OracleTree.query x next).errorProb N F θ := by
        rw [sum_comm]
        exact sum_congr rfl fun θ _ ↦ by
          change ∑ y, _ = w θ * ∑ y, N.prob θ x y * (next y).errorProb N F θ
          simp_rw [mul_sum, mul_assoc]
      have hrhs_t : ∑ y, ∑ θ, (w θ * N.prob θ x y) * (next y).tailProb N θ L =
          ∑ θ, w θ * (OracleTree.query x next).tailProb N θ (L + 1) := by
        rw [sum_comm]
        simp_rw [htail_q, mul_sum, mul_assoc]
      simp only [sum_add_distrib, ← mul_sum, hrhs_e, hrhs_t] at hstep
      linarith

/-- Extract a single deterministic zero-error oracle tree from any algorithm in `[P_D, 0]`. -/
private theorem exists_zero_error_tree {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ t₀ : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
      ∀ θ ∈ probSupport P.dist, t₀.errorProb P.oracle P.target θ = 0 := by
  obtain ⟨π₀, hπ₀⟩ := hfeas0
  let g : π₀.Seed → ℝ := fun r ↦
    ∑ θ : Θ, (P.dist : Measure Θ).real {θ} * (π₀.tree r).errorProb P.oracle P.target θ
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦
    sum_nonneg fun θ _ ↦ mul_nonneg measureReal_nonneg ((π₀.tree r).errorProb_nonneg _ _ _)
  have hg_int : Integrable g (π₀.law : Measure π₀.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      (π₀.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _
  have hint_le : ∫ r, g r ∂(π₀.law : Measure π₀.Seed) ≤ 0 := by
    dsimp only [g]
    rw [integral_finsetSum _ fun θ _ ↦
      (π₀.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _]
    have heq : (∑ θ : Θ, ∫ r, (P.dist : Measure Θ).real {θ} *
        (π₀.tree r).errorProb P.oracle P.target θ ∂(π₀.law : Measure π₀.Seed)) =
        π₀.distErrorProb P.oracle P.target P.dist := by
      rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
      exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
    rwa [heq]
  have hint0 : ∫ r, g r ∂(π₀.law : Measure π₀.Seed) = 0 :=
    le_antisymm hint_le (integral_nonneg hg_nn)
  have hae : g =ᵐ[(π₀.law : Measure π₀.Seed)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hint0
  obtain ⟨r₀, hr₀⟩ := hae.exists
  refine ⟨π₀.tree r₀, fun θ hθ ↦ ?_⟩
  have hpos : 0 < (P.dist : Measure Θ).real {θ} := (mem_probSupport_iff P.dist θ).mp hθ
  have hterm : (P.dist : Measure Θ).real {θ} * (π₀.tree r₀).errorProb P.oracle P.target θ ≤ 0 :=
    (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
      ((π₀.tree r₀).errorProb_nonneg P.oracle P.target θ')) (mem_univ θ)).trans_eq hr₀
  by_contra hne
  have hlt := lt_of_le_of_ne ((π₀.tree r₀).errorProb_nonneg _ _ _) (Ne.symm hne)
  linarith [mul_pos hpos hlt]

/-- Quantitative stochastic zero-error stability bound for classical `P_D` on finite `Θ`: given any
zero-error fallback tree `t₀` and any cutoff `L : ℕ`, whenever `0 < √ε ≤ μ_min · p_min^L`,
`D̄([P_D, 0]) ≤ (1 + depth(t₀) / (L + 1)) · D̄([P_D, ε]) + depth(t₀) · √ε`. -/
private theorem exp_zero_le_of_posteriorFallback {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) {t₀ : OracleTree X Y (EuclideanSpace ℝ (Fin d))}
    (ht₀ : ∀ θ ∈ probSupport P.dist, t₀.errorProb P.oracle P.target θ = 0)
    (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hsqrt : Real.sqrt ε ≤ minSupportProb P.dist * (minPosOracleProb P.oracle) ^ L) :
    P.exp 0 ≤
      (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp ε + (t₀.depth : ℝ) * Real.sqrt ε := by
  have hτ : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hfac_pos : 0 < 1 + (t₀.depth : ℝ) / ((L : ℝ) + 1) := by positivity
  have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε)
  obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (P.exp ε) (div_pos hη hfac_pos))
  let w : Θ → ℝ := fun θ ↦ (P.dist : Measure Θ).real {θ}
  let g : π.Seed → ℝ := fun r ↦
    (∑ θ, w θ * (π.tree r).expectedCost P.oracle θ) +
      (t₀.depth : ℝ) *
        ((1 / Real.sqrt ε) * (∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ) +
          ∑ θ, w θ * (π.tree r).tailProb P.oracle θ L)
  have hint_c : ∀ θ, Integrable (fun r ↦ (π.tree r).expectedCost P.oracle θ)
      (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_tree_of_skeleton (fun t ↦ t.expectedCost P.oracle θ)
      (fun s ↦ s.expectedCost P.oracle θ) (fun t ↦ (t.expectedCost_skeleton P.oracle θ).symm)
  have hint_t : ∀ θ, Integrable (fun r ↦ (π.tree r).tailProb P.oracle θ L)
      (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_tree_of_skeleton (fun t ↦ t.tailProb P.oracle θ L)
      (fun s ↦ s.tailProb P.oracle θ L) (fun t ↦ (t.tailProb_skeleton P.oracle θ L).symm)
  have hint_c_sum : Integrable (fun r ↦ ∑ θ, w θ * (π.tree r).expectedCost P.oracle θ)
      (π.law : Measure π.Seed) := integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _
  have hint_e_sum : Integrable (fun r ↦ ∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ)
      (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _
  have hint_t_sum : Integrable (fun r ↦ ∑ θ, w θ * (π.tree r).tailProb P.oracle θ L)
      (π.law : Measure π.Seed) := integrable_finsetSum _ fun θ _ ↦ (hint_t θ).const_mul _
  have hg_int : Integrable g (π.law : Measure π.Seed) :=
    hint_c_sum.add (((hint_e_sum.const_mul _).add hint_t_sum).const_mul _)
  -- Existence of a seed `r*` with `g r* ≤ ∫ g dπ.law`.
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : π.Seed, g r₀ ≤ ∫ r, g r ∂(π.law : Measure π.Seed) := by
    by_contra hall
    push Not at hall
    let M := ∫ r, g r ∂(π.law : Measure π.Seed)
    have hpos_int : 0 < ∫ r, (g r - M) ∂(π.law : Measure π.Seed) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun r ↦ sub_nonneg.mpr (hall r).le)
        (hg_int.sub (integrable_const M))]
      have hsup : Function.support (fun r ↦ g r - M) = Set.univ :=
        Set.eq_univ_of_forall fun r ↦ sub_ne_zero.mpr (hall r).ne'
      change 0 < (π.law : Measure π.Seed) (Function.support fun r ↦ g r - M)
      rw [hsup, measure_univ]
      exact zero_lt_one
    rw [integral_sub hg_int (integrable_const M), integral_const, smul_eq_mul,
      (show (_ : Measure _).real Set.univ =
        1 by simp [Measure.real]), one_mul, sub_self] at hpos_int
    exact lt_irrefl 0 hpos_int
  have hint_eval : ∫ r, g r ∂(π.law : Measure π.Seed) ≤
      (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * π.expectedCost P.oracle P.dist +
        (t₀.depth : ℝ) * Real.sqrt ε := by
    have hc_eq : ∫ r, (∑ θ, w θ * (π.tree r).expectedCost P.oracle θ) ∂(π.law : Measure π.Seed) =
        π.expectedCost P.oracle P.dist := by
      rw [integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _,
        ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob P.dist]
      exact sum_congr rfl fun θ _ ↦ by
        rw [integral_const_mul, π.integral_expectedCost_eq]
    have he_le : ∫ r, (∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ)
        ∂(π.law : Measure π.Seed) ≤ ε := by
      rw [integral_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _]
      have : (∑ θ, ∫ r, w θ * (π.tree r).errorProb P.oracle P.target θ
          ∂(π.law : Measure π.Seed)) = π.distErrorProb P.oracle P.target P.dist := by
        rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
        exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
      rwa [this]
    have ht_le : ∫ r, (∑ θ, w θ * (π.tree r).tailProb P.oracle θ L) ∂(π.law : Measure π.Seed) ≤
        π.expectedCost P.oracle P.dist / ((L : ℝ) + 1) := by
      rw [integral_finsetSum _ fun θ _ ↦ (hint_t θ).const_mul _]
      have : (∑ θ, ∫ r, w θ * (π.tree r).tailProb P.oracle θ L ∂(π.law : Measure π.Seed)) =
          ∫ θ, (∫ r, (π.tree r).tailProb P.oracle θ L ∂(π.law : Measure π.Seed))
            ∂(P.dist : Measure Θ) := by
        rw [integral_fintype_prob P.dist]
        exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
      rw [this]
      exact π.integral_tailProb_le_expectedCost_div P.oracle P.dist L
    have hg_int_eq : ∫ r, g r ∂(π.law : Measure π.Seed) =
        π.expectedCost P.oracle P.dist +
          (t₀.depth : ℝ) *
            ((1 / Real.sqrt ε) *
              (∫ r, (∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ)
                ∂(π.law : Measure π.Seed)) +
              ∫ r, (∑ θ, w θ * (π.tree r).tailProb P.oracle θ L)
                ∂(π.law : Measure π.Seed)) := by
      let f₁ : π.Seed → ℝ := fun r ↦ ∑ θ, w θ * (π.tree r).expectedCost P.oracle θ
      let f₂ : π.Seed → ℝ := fun r ↦ ∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ
      let f₃ : π.Seed → ℝ := fun r ↦ ∑ θ, w θ * (π.tree r).tailProb P.oracle θ L
      have hf23 : Integrable (fun r ↦ (1 / Real.sqrt ε) * f₂ r + f₃ r) (π.law : Measure π.Seed) :=
        (hint_e_sum.const_mul (1 / Real.sqrt ε)).add hint_t_sum
      change ∫ r, (f₁ r + (t₀.depth : ℝ) * ((1 / Real.sqrt ε) * f₂ r + f₃ r))
        ∂(π.law : Measure π.Seed) = _
      rw [integral_add hint_c_sum (hf23.const_mul _), hc_eq, integral_const_mul,
        integral_add (hint_e_sum.const_mul _) hint_t_sum, integral_const_mul]
    rw [hg_int_eq]
    have h1 : (1 / Real.sqrt ε) *
        (∫ r, (∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ) ∂(π.law : Measure π.Seed)) ≤
        Real.sqrt ε := by
      calc (1 / Real.sqrt ε) * _
          ≤ (1 / Real.sqrt ε) * ε := mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = Real.sqrt ε := by
            rw [one_div, inv_mul_eq_div, div_eq_iff hτ.ne', Real.mul_self_sqrt hε.le]
    have hd : 0 ≤ (t₀.depth : ℝ) := Nat.cast_nonneg _
    have hcomb : (t₀.depth : ℝ) *
        ((1 / Real.sqrt ε) *
          (∫ r, (∑ θ, w θ * (π.tree r).errorProb P.oracle P.target θ) ∂(π.law : Measure π.Seed)) +
          ∫ r, (∑ θ, w θ * (π.tree r).tailProb P.oracle θ L) ∂(π.law : Measure π.Seed)) ≤
        (t₀.depth : ℝ) * (Real.sqrt ε + π.expectedCost P.oracle P.dist / ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 ht_le) hd
    have hring : π.expectedCost P.oracle P.dist +
        (t₀.depth : ℝ) * (Real.sqrt ε + π.expectedCost P.oracle P.dist / ((L : ℝ) + 1)) =
        (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * π.expectedCost P.oracle P.dist +
          (t₀.depth : ℝ) * Real.sqrt ε := by ring
    linarith
  let t' := posteriorFallback P.oracle P.target t₀ (Real.sqrt ε) L w (π.tree r₀)
  let σ : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) := ClassicalAlg.ofTree t'
  have hσ_feas : σ ∈ P.feasible 0 := by
    change σ.distErrorProb P.oracle P.target P.dist ≤ 0
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
    refine le_of_eq (sum_eq_zero fun θ _ ↦ ?_)
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ w θ) with hw0 | hw_pos
    · rw [← hw0, zero_mul]
    · have h0 := errorProb_posteriorFallback_eq_zero P.oracle P.target t₀ L w (π.tree r₀)
        (fun _ ↦ measureReal_nonneg) (le_of_eq (sum_measureReal_singleton P.dist)) hsqrt
        (fun θ' hθ' ↦ ⟨minSupportProb_le P.dist hθ', ht₀ θ' ((mem_probSupport_iff _ _).mpr hθ')⟩)
        θ hw_pos
      have hat : σ.errorProbAt P.oracle P.target θ = t'.errorProb P.oracle P.target θ := by
        exact errorProbAt_ofTree _ _ _ _
      rw [hat, h0, mul_zero]
  have hσ_cost : σ.expectedCost P.oracle P.dist ≤ g r₀ := by
    have heq : σ.expectedCost P.oracle P.dist = ∑ θ, w θ * t'.expectedCost P.oracle θ := by
      rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob P.dist]
      exact sum_congr rfl fun θ _ ↦ by
        rw [expectedCostAt_ofTree]
    rw [heq]
    exact sum_expectedCost_posteriorFallback_le P.oracle P.target t₀ hτ L w (π.tree r₀)
      fun _ ↦ measureReal_nonneg
  calc P.exp 0
      ≤ σ.expectedCost P.oracle P.dist :=
        ciInf_le ⟨(0 : ℝ), by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible 0)
    _ ≤ g r₀ := hσ_cost
    _ ≤ (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * π.expectedCost P.oracle P.dist +
          (t₀.depth : ℝ) * Real.sqrt ε := hr₀.trans hint_eval
    _ ≤ (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * (P.exp ε + η / (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)))
          + (t₀.depth : ℝ) * Real.sqrt ε :=
        by linarith [mul_le_mul_of_nonneg_left hlt.le hfac_pos.le]
    _ = (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp ε + (t₀.depth : ℝ) * Real.sqrt ε + η := by
        rw [mul_add, mul_div_cancel₀ η hfac_pos.ne']
        ring

/-- **Unconditional zero-error right-continuity for classical `P_D`**
(`Proof_continuity.tex:44–53`, valid for *all* stochastic classical oracles on finite `Θ` with
`[P_D, 0] ≠ ∅`): `lim_{ε → 0+} D̄([P_D, ε]) = D̄([P_D, 0])`. -/
theorem lem_conti_0_cd {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    Tendsto P.exp (𝓝[>] 0) (𝓝 (P.exp 0)) := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  obtain ⟨t₀, ht₀⟩ := exists_zero_error_tree P hfeas0
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `L` with `t₀.depth * P.exp 0 / (L + 1) < η / 2`.
  obtain ⟨L, hL⟩ := exists_nat_gt ((t₀.depth : ℝ) * P.exp 0 / (η / 2))
  have hL_bound : ((t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp 0 ≤ η / 2 := by
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hL1]
    have hlt := (div_lt_iff₀ (half_pos hη)).mp hL
    have hnn : 0 ≤ η / 2 := (half_pos hη).le
    linarith
  let c₁ := minSupportProb P.dist * (minPosOracleProb P.oracle) ^ L
  have hc₁ : 0 < c₁ := mul_pos (minSupportProb_pos P.dist)
    (pow_pos (minPosOracleProb_pos P.oracle) L)
  let c₂ := (η / 2) / ((t₀.depth : ℝ) + 1)
  have hc₂ : 0 < c₂ := div_pos (half_pos hη) (by positivity)
  let δ := (min c₁ c₂) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (lt_min hc₁ hc₂)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hδ] with ε hε_lt hε_pos
  have hε0 : 0 < ε := hε_pos
  have hsqrt_lt : Real.sqrt ε < min c₁ c₂ := (Real.sqrt_lt' (lt_min hc₁ hc₂)).mpr hε_lt
  have hsqrt_c₁ : Real.sqrt ε ≤ c₁ := hsqrt_lt.le.trans (min_le_left _ _)
  have hsqrt_c₂ : (t₀.depth : ℝ) * Real.sqrt ε < η / 2 := by
    have h1 : Real.sqrt ε < c₂ := hsqrt_lt.trans_le (min_le_right _ _)
    calc (t₀.depth : ℝ) * Real.sqrt ε
        ≤ ((t₀.depth : ℝ) + 1) * Real.sqrt ε :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg ε)
      _ < ((t₀.depth : ℝ) + 1) * c₂ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = η / 2 := mul_div_cancel₀ _ (by positivity)
  have hupper : P.exp ε ≤ P.exp 0 := P.exp_anti hε0.le hfeas0
  have hlower := exp_zero_le_of_posteriorFallback P ht₀ L hε0 hsqrt_c₁
  have hdiff : P.exp 0 - P.exp ε < η := by
    have hstep : (1 + (t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp ε ≤
        P.exp ε + ((t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp 0 := by
      have : ((t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp ε ≤
          ((t₀.depth : ℝ) / ((L : ℝ) + 1)) * P.exp 0 :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      linarith
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
  exact hdiff

/-- **Unconditional zero-error right-continuity for classical `P_R`**
(`Proof_continuity.tex:116–126`, valid for *all* stochastic classical oracles on finite nonempty
`Θ` with `[P_R, 0] ≠ ∅`): `lim_{ε → 0+} R̄([P_R, ε]) = R̄([P_R, 0])`. -/
theorem lem_conti_0_cr {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    Tendsto P.exp (𝓝[>] 0) (𝓝 (P.exp 0)) := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  obtain ⟨hdual0, μ₀, hμ₀⟩ := randExp_eq_randExpDual P hfeas0
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ := min (1 / 2 : ℝ) (η / (P.exp 0 + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hη (add_pos_of_nonneg_of_pos (P.exp_nonneg 0)
    zero_lt_one))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let μbar := mixProbTwo μ₀ (uniformProb Θ) (half_pos hδ0).le (show δ / 2 ≤ 1 by linarith)
  let PD := P.toDist μbar
  have hPD_feas0 : (PD.feasible 0).Nonempty := by
    rwa [feasible_zero_mixUniform_eq P μ₀ (half_pos hδ0) (show δ / 2 ≤ 1 by linarith)]
  have hPD_ge : (1 - δ / 2) * P.exp 0 ≤ PD.exp 0 := by
    rw [hdual0, ← hμ₀]
    have : Nonempty (PD.feasible 0) := hPD_feas0.to_subtype
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    have hπR : π ∈ P.feasible 0 := by
      rwa [← feasible_zero_mixUniform_eq P μ₀ (half_pos hδ0) (show δ / 2 ≤ 1 by linarith)]
    have hmix := integral_mixProbTwo μ₀ (uniformProb Θ) (half_pos hδ0).le (show δ / 2 ≤
      1 by linarith)
      (π.continuous_expectedCostAt P.oracle)
    have hle0 : (⨅ σ : P.feasible 0, σ.1.expectedCost P.oracle μ₀) ≤
        π.expectedCost P.oracle μ₀ :=
      ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg P.oracle μ₀⟩ (⟨π,
        hπR⟩ : P.feasible 0)
    have hnnU : 0 ≤ (δ / 2) * π.expectedCost P.oracle (uniformProb Θ) :=
      mul_nonneg (half_pos hδ0).le (π.expectedCost_nonneg P.oracle (uniformProb Θ))
    calc (1 - δ / 2) * (⨅ σ : P.feasible 0, σ.1.expectedCost P.oracle μ₀)
        ≤ (1 - δ / 2) * π.expectedCost P.oracle μ₀ :=
          mul_le_mul_of_nonneg_left hle0 (by linarith)
      _ ≤ (1 - δ / 2) * π.expectedCost P.oracle μ₀ +
            (δ / 2) * π.expectedCost P.oracle (uniformProb Θ) := le_add_of_nonneg_right hnnU
      _ = π.expectedCost P.oracle μbar := hmix.symm
  have hgap : (δ / 2) * P.exp 0 < η / 2 := by
    have hδ_le : δ ≤ η / (P.exp 0 + 1) := min_le_right _ _
    have h0nn := P.exp_nonneg 0
    have hmul : δ * P.exp 0 < η := by
      calc δ * P.exp 0
          ≤ (η / (P.exp 0 + 1)) * P.exp 0 := mul_le_mul_of_nonneg_right hδ_le h0nn
        _ < (η / (P.exp 0 + 1)) * (P.exp 0 + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hη (by linarith))
        _ = η := div_mul_cancel₀ η (by linarith)
    linarith
  have hcont := (Metric.tendsto_nhds.mp (lem_conti_0_cd PD hPD_feas0)) (η / 2) (half_pos hη)
  filter_upwards [hcont, self_mem_nhdsWithin] with ε hε_close hε_pos
  have hε0 : 0 < ε := hε_pos
  have hupper : P.exp ε ≤ P.exp 0 := P.exp_anti hε0.le hfeas0
  have hPD_le_PR : PD.exp ε ≤ P.exp ε := by
    have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε0)
    have : Nonempty (ProbabilityMeasure Θ) := ⟨μbar⟩
    refine le_ciInf fun ⟨π, hπ⟩ ↦
      (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨π, P.feasible_subset_dist μbar ε hπ⟩ : PD.feasible ε)).trans
        (le_ciSup ⟨(π.worstCost : ℝ), by rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩
        μbar)
  rw [Real.dist_eq] at hε_close ⊢
  have hPD_diff : PD.exp 0 - PD.exp ε < η / 2 := by
    have := (abs_lt.mp hε_close).1
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
  linarith

/-! #### Finite-Support Elimination Bound `D([P_D, 0]) ≤ |supp μ| - 1` -/

/-- For any finite-`Θ` stochastic classical `DistProblem` with `[P_D, 0] ≠ ∅`, zero-error worst-case
complexity satisfies `D([P_D, 0]) ≤ |supp μ| - 1`, and if `D̄([P_D, 0]) > 0` then every algorithm
in `[P_D, ε]` obeys `D̄([P_D, ε]) ≥ 1 - ε / μ_min` (used for unconditional `Cor_direct_sum_worst`
Eq. 2). -/
theorem worst_zero_le_card_support_sub_one {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    P.worst 0 ≤ (probSupport P.dist).card - 1 := by
  classical
  obtain ⟨t₀, ht₀⟩ := exists_zero_error_tree P hfeas0
  -- Any subset `S ⊆ supp μ` with empty target intersection admits a strictly shrinking query `x`.
  have hshrink : ∀ S : Finset Θ, S ⊆ probSupport P.dist →
      (∀ o : EuclideanSpace ℝ (Fin d), ∃ θ ∈ S, o ∉ P.target θ) →
      ∃ x : X, ∀ y : Y, (S.filter fun θ ↦ 0 < P.oracle.prob θ x y).card < S.card := by
    intro S hS hempty
    by_contra hno
    push Not at hno
    have hcommon : ∀ x : X, ∃ y : Y, ∀ θ ∈ S, 0 < P.oracle.prob θ x y := fun x ↦ by
      obtain ⟨y, hy⟩ := hno x
      refine ⟨y, ?_⟩
      have heq : S.filter (fun θ ↦ 0 < P.oracle.prob θ x y) = S :=
        Finset.eq_of_subset_of_card_le (filter_subset _ _) hy
      intro θ hθ
      rw [← heq] at hθ
      exact (mem_filter.mp hθ).2
    have hwalk : ∀ u : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
        (∀ θ ∈ S, u.errorProb P.oracle P.target θ = 0) → False := fun u ↦ by
      induction u with
      | leaf o =>
        intro herr
        obtain ⟨θ, hθ, hnot⟩ := hempty o
        have h0 := herr θ hθ
        rw [OracleTree.errorProb_leaf] at h0
        simp [hnot] at h0
      | query x next ih =>
        intro herr
        obtain ⟨y, hy⟩ := hcommon x
        refine ih y fun θ hθ ↦ ?_
        have hsum : ∑ z, P.oracle.prob θ x z * (next z).errorProb P.oracle P.target θ = 0 :=
          herr θ hθ
        have hterm : P.oracle.prob θ x y * (next y).errorProb P.oracle P.target θ ≤ 0 :=
          (single_le_sum (fun z _ ↦ mul_nonneg (P.oracle.prob_nonneg θ x z)
            ((next z).errorProb_nonneg _ _ _)) (mem_univ y)).trans_eq hsum
        by_contra hne
        have hlt := lt_of_le_of_ne ((next y).errorProb_nonneg _ _ _) (Ne.symm hne)
        linarith [mul_pos (hy θ hθ) hlt]
    exact hwalk t₀ fun θ hθ ↦ ht₀ θ (hS hθ)
  -- Build a deterministic elimination tree of depth `≤ |S| - 1` by induction on `k ≥ |S|`.
  have hbuild : ∀ k : ℕ, ∀ S : Finset Θ, S ⊆ probSupport P.dist → S.card ≤ k →
      ∃ t : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
        t.depth ≤ k - 1 ∧ ∀ θ ∈ S, t.errorProb P.oracle P.target θ = 0 := by
    intro k
    induction k with
    | zero =>
      intro S _ hcard
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨.leaf 0, by simp, fun θ hθ ↦ by simp [hSe] at hθ⟩
    | succ k ih =>
      intro S hS hcard
      by_cases hinter : ∃ o : EuclideanSpace ℝ (Fin d), ∀ θ ∈ S, o ∈ P.target θ
      · obtain ⟨o, ho⟩ := hinter
        refine ⟨.leaf o, by simp, fun θ hθ ↦ ?_⟩
        rw [OracleTree.errorProb_leaf]
        simp [ho θ hθ]
      · push Not at hinter
        obtain ⟨x, hx⟩ := hshrink S hS hinter
        have hS2 : 2 ≤ S.card := by
          by_contra hlt2
          rcases S.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
          · obtain ⟨θ, hθ, _⟩ := hinter 0; simp at hθ
          · have heq : S = {θ₀} := Finset.eq_singleton_iff_unique_mem.mpr
              ⟨hθ₀, fun θ hθ ↦ Finset.card_le_one_iff.mp (by omega) hθ hθ₀⟩
            have h0 := ht₀ θ₀ (hS hθ₀)
            have hex_o : ∃ o, o ∈ P.target θ₀ := by
              have : ∀ u : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
                  u.errorProb P.oracle P.target θ₀ = 0 → ∃ o, o ∈ P.target θ₀ := fun u ↦ by
                induction u with
                | leaf o =>
                  intro h; rw [OracleTree.errorProb_leaf] at h
                  by_cases hm : o ∈ P.target θ₀
                  · exact ⟨o, hm⟩
                  · simp [hm] at h
                | query x' next' ih' =>
                  intro h
                  obtain ⟨y', hy'⟩ : ∃ y' : Y, 0 < P.oracle.prob θ₀ x' y' := by
                    by_contra hall; push Not at hall
                    have hs := P.oracle.sum_prob θ₀ x'
                    have h0s : ∑ y', P.oracle.prob θ₀ x' y' = 0 :=
                      sum_eq_zero fun y' _ ↦ le_antisymm (hall y') (P.oracle.prob_nonneg _ _ _)
                    linarith
                  refine ih' y' ?_
                  have hsum : ∑ z, P.oracle.prob θ₀ x' z *
                      (next' z).errorProb P.oracle P.target θ₀ = 0 := h
                  have hterm := (single_le_sum (fun z _ ↦ mul_nonneg (P.oracle.prob_nonneg _ _ _)
                    ((next' z).errorProb_nonneg _ _ _)) (mem_univ y')).trans_eq hsum
                  by_contra hne
                  linarith [mul_pos hy'
                    (lt_of_le_of_ne ((next' y').errorProb_nonneg _ _ _) (Ne.symm hne))]
              exact this t₀ h0
            obtain ⟨o, ho⟩ := hex_o
            obtain ⟨θ, hθ, hnot⟩ := hinter o
            rw [heq, mem_singleton] at hθ
            exact hnot (hθ ▸ ho)
        have hk_pos : 1 ≤ k := by omega
        have hsub_y : ∀ y : Y,
            ∃ ty : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
              ty.depth ≤ k - 1 ∧
              ∀ θ ∈ S.filter (fun θ ↦ 0 < P.oracle.prob θ x y),
                ty.errorProb P.oracle P.target θ = 0 := fun y ↦
          ih _ ((filter_subset _ S).trans hS) (by have := hx y; omega)
        choose next hnext_d hnext_e using hsub_y
        refine ⟨.query x next, ?_, fun θ hθ ↦ ?_⟩
        · rw [OracleTree.depth_query]
          have hsup : (univ.sup fun y ↦ (next y).depth) ≤ k - 1 :=
            Finset.sup_le fun y _ ↦ hnext_d y
          omega
        · change ∑ y, P.oracle.prob θ x y * (next y).errorProb P.oracle P.target θ = 0
          refine sum_eq_zero fun y _ ↦ ?_
          rcases eq_or_lt_of_le (P.oracle.prob_nonneg θ x y) with hp0 | hp_pos
          · simp [← hp0]
          · rw [hnext_e y θ (mem_filter.mpr ⟨hθ, hp_pos⟩), mul_zero]
  obtain ⟨t, htd, hte⟩ := hbuild (probSupport P.dist).card (probSupport P.dist)
    (Subset.refl _) le_rfl
  let σ : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) := ClassicalAlg.ofTree t
  have hσ_feas : σ ∈ P.feasible 0 := by
    change σ.distErrorProb P.oracle P.target P.dist ≤ 0
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
    refine le_of_eq (sum_eq_zero fun θ _ ↦ ?_)
    by_cases hθ : θ ∈ probSupport P.dist
    · have : σ.errorProbAt P.oracle P.target θ = t.errorProb P.oracle P.target θ := by
        exact errorProbAt_ofTree _ _ _ _
      rw [this, hte θ hθ, mul_zero]
    · have h0 : (P.dist : Measure Θ).real {θ} = 0 :=
        le_antisymm (not_lt.mp (mt (mem_probSupport_iff P.dist θ).mpr hθ)) measureReal_nonneg
      simp [h0]
  have : Nonempty (P.feasible 0) := ⟨⟨σ, hσ_feas⟩⟩
  refine (Nat.sInf_le (Set.mem_range_self (⟨σ, hσ_feas⟩ : P.feasible 0))).trans ?_
  exact (σ.worstCost_le_bound).trans htd

/-- For any finite-`Θ` classical `DistProblem` with `D̄([P_D, 0]) > 0`, every `ε ≥ 0` satisfies
`1 - ε / μ_min ≤ D̄([P_D, ε])` (any zero-query branch errs on at least one `θ ∈ supp μ`, hence
incurs distributional error at least `μ_min`). -/
theorem one_sub_div_minSupportProb_le_exp {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hpos0 : 0 < P.exp 0) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    1 - ε / minSupportProb P.dist ≤ P.exp ε := by
  have hempty : ∀ o : EuclideanSpace ℝ (Fin d), ∃ θ ∈ probSupport P.dist, o ∉ P.target θ := by
    intro o
    by_contra hall
    push Not at hall
    have hconst : ClassicalAlg.const o ∈ P.feasible 0 := by
      change (ClassicalAlg.const o).distErrorProb P.oracle P.target P.dist ≤ 0
      rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
      refine le_of_eq (sum_eq_zero fun θ _ ↦ ?_)
      by_cases hθ : θ ∈ probSupport P.dist
      · have h0 : (ClassicalAlg.const o).errorProbAt P.oracle P.target θ = 0 := by
          classical
          rw [ClassicalAlg.errorProbAt_const]
          simp [hall θ hθ]
        rw [h0, mul_zero]
      · have h0 : (P.dist : Measure Θ).real {θ} = 0 :=
          le_antisymm (not_lt.mp (mt (mem_probSupport_iff P.dist θ).mpr hθ)) measureReal_nonneg
        rw [h0, zero_mul]
    have hle0 : P.exp 0 ≤ 0 :=
      (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨ClassicalAlg.const o, hconst⟩ : P.feasible 0)).trans_eq (by simp)
    linarith
  have htree : ∀ t : OracleTree X Y (EuclideanSpace ℝ (Fin d)),
      minSupportProb P.dist * (1 - ∑ θ, (P.dist : Measure Θ).real {θ} *
        t.expectedCost P.oracle θ) ≤
      ∑ θ, (P.dist : Measure Θ).real {θ} * t.errorProb P.oracle P.target θ := fun t ↦ by
    cases t with
    | leaf o =>
      obtain ⟨θ₀, hθ₀, hnot⟩ := hempty o
      simp only [OracleTree.expectedCost_leaf, mul_zero, sum_const_zero, sub_zero, mul_one]
      calc minSupportProb P.dist
          ≤ (P.dist : Measure Θ).real {θ₀} *
              (OracleTree.leaf o : OracleTree X Y _).errorProb P.oracle P.target θ₀ := by
            classical
            rw [OracleTree.errorProb_leaf]
            simp only [hnot, ↓reduceIte, mul_one]
            exact minSupportProb_le P.dist ((mem_probSupport_iff _ _).mp hθ₀)
        _ ≤ ∑ θ, (P.dist : Measure Θ).real {θ} *
              (OracleTree.leaf o : OracleTree X Y _).errorProb P.oracle P.target θ :=
            single_le_sum (fun θ _ ↦ mul_nonneg measureReal_nonneg
              ((OracleTree.leaf o : OracleTree X Y _).errorProb_nonneg P.oracle P.target θ))
              (mem_univ θ₀)
    | query x next =>
      have hge1 : 1 ≤ ∑ θ, (P.dist : Measure Θ).real {θ} *
          (OracleTree.query x next).expectedCost P.oracle θ := by
        rw [← sum_measureReal_singleton P.dist]
        refine sum_le_sum fun θ _ ↦ ?_
        have h1 : 1 ≤ (OracleTree.query x next).expectedCost P.oracle θ := by
          simp only [OracleTree.expectedCost_query, le_add_iff_nonneg_right]
          exact sum_nonneg fun y _ ↦
            mul_nonneg (P.oracle.prob_nonneg _ _ _) ((next y).expectedCost_nonneg _ _)
        exact le_mul_of_one_le_right measureReal_nonneg h1
      have hlhs : minSupportProb P.dist *
          (1 - ∑ θ, (P.dist : Measure Θ).real {θ} *
            (OracleTree.query x next).expectedCost P.oracle θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (minSupportProb_pos P.dist).le (by linarith)
      exact hlhs.trans (sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((OracleTree.query x next).errorProb_nonneg _ _ _))
  have : Nonempty (P.feasible ε) := hfeas.to_subtype
  have hmin_pos := minSupportProb_pos P.dist
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have hint_c : ∀ θ, Integrable (fun r ↦ (π.tree r).expectedCost P.oracle θ)
      (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_tree_of_skeleton (fun t ↦ t.expectedCost P.oracle θ)
      (fun s ↦ s.expectedCost P.oracle θ) (fun t ↦ (t.expectedCost_skeleton P.oracle θ).symm)
  have hint_lhs : Integrable
      (fun r ↦ minSupportProb P.dist * (1 - ∑ θ, (P.dist : Measure Θ).real {θ} *
        (π.tree r).expectedCost P.oracle θ))
      (π.law : Measure π.Seed) :=
    ((integrable_const (1 : ℝ)).sub
      (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _)).const_mul _
  have hint_rhs : Integrable
      (fun r ↦ ∑ θ, (P.dist : Measure Θ).real {θ} *
        (π.tree r).errorProb P.oracle P.target θ)
      (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _
  have hint_ineq := integral_mono hint_lhs hint_rhs fun r ↦ htree (π.tree r)
  have hlhs_eq : ∫ r, minSupportProb P.dist * (1 - ∑ θ, (P.dist : Measure Θ).real {θ} *
      (π.tree r).expectedCost P.oracle θ) ∂(π.law : Measure π.Seed) =
      minSupportProb P.dist * (1 - π.expectedCost P.oracle P.dist) := by
    rw [integral_const_mul,
      integral_sub (integrable_const (1 : ℝ))
        (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _),
      integral_const, smul_eq_mul, (show (_ : Measure _).real Set.univ =
        1 by simp [Measure.real]), one_mul,
      integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _]
    congr 2
    rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob P.dist]
    exact sum_congr rfl fun θ _ ↦ by
      rw [integral_const_mul, π.integral_expectedCost_eq]
  have hrhs_eq : ∫ r, (∑ θ, (P.dist : Measure Θ).real {θ} *
      (π.tree r).errorProb P.oracle P.target θ) ∂(π.law : Measure π.Seed) =
      π.distErrorProb P.oracle P.target P.dist := by
    rw [integral_finsetSum _ fun θ _ ↦
      (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _,
      ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob P.dist]
    exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
  rw [hlhs_eq, hrhs_eq] at hint_ineq
  have hle : 1 - π.expectedCost P.oracle P.dist ≤ ε / minSupportProb P.dist :=
    (le_div_iff₀ hmin_pos).mpr (by linarith [show π.distErrorProb P.oracle P.target P.dist ≤ ε
      from hπ])
  linarith


end ClassicalContinuityZero

end Papers.arxiv_2408_15570
