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

public import Papers.arxiv_2408_15570.ClassicalZeroError
public import Papers.arxiv_2408_15570.QuantumCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Papers.arxiv_2408_15570.QuantumCombs

/-!
# Quantum Zero-Error Continuity and Classical-Oracle Simulation

Section 5 (`Proof_continuity.tex:182–215`) of Daiki Suruga, *Direct sum theorems beyond query
complexity* (`arXiv:2408.15570v1`):

## Main results

* `lem_conti_0_qd` (`Lem_conti_0_QD`, `Proof_continuity.tex:182–204`): for any finite-`Θ`,
  classical-output (`[Subsingleton HOut]`) quantum distributional problem `P` with
  `(P.feasible 0).Nonempty`, `lim_{ε → +0} QD̄([P, ε]) = QD̄([P, 0])`.
* `lem_conti_0_qr` (`Lem_conti_0_QR`, `Proof_continuity.tex:209–215`): for any finite-`Θ`,
  classical-output (`[Subsingleton HOut]`) quantum randomized problem `P` with
  `(P.feasible 0).Nonempty`, `lim_{ε → +0} QR̄([P, ε]) = QR̄([P, 0])`.
* `exists_classical_trees_of_ofClassical`, `exp_ofClassical_zero_eq_qd`,
  `exp_ofClassical_zero_eq_qr`: exact simulation of any classical-output quantum tree over a
  dephased classical oracle `QuantumOracle.ofClassical N` by a finite mixture of `OracleTree`s,
  yielding `(QDistProblem.ofClassical P).exp 0 = P.exp 0` and
  `(QRandProblem.ofClassical P).exp 0 = P.exp 0` on finite `Θ`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

universe u v v' z

/-! ### Section 5.3: Quantum Right-Continuity at Zero Error (`Lem_conti_0_QD`, `Lem_conti_0_QR`) -/

private theorem tendsto_sum_finset {α β : Type*} (s : Finset α) {f : α → β → ℝ} {l : Filter β}
    {g : α → ℝ} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun b ↦ ∑ a ∈ s, f a b) l (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun x hx ↦ hf x (mem_insert_of_mem hx))

private theorem exists_seed_le_integral_add {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) {g : α → ℝ} (hg : Integrable g (μ : Measure α))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : α, g r ≤ (∫ r', g r' ∂(μ : Measure α)) + δ := by
  by_contra hall
  push Not at hall
  have hle : ∫ _r', ((∫ x, g x ∂(μ : Measure α)) + δ) ∂(μ : Measure α) ≤
      ∫ r', g r' ∂(μ : Measure α) :=
    integral_mono (integrable_const _) hg fun r ↦ (hall r).le
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
  linarith

/-- **Lemma `Lem_conti_0_QD`** (`Proof_continuity.tex:182–204`): for any quantum distributional
oracle problem `P` on a finite parameter space `Θ` with classical output (`[Subsingleton HOut]`)
satisfying `[P_{QD}, 0] ≠ ∅`, `lim_{ε → +0} QD̄([P_{QD}, ε]) = QD̄([P_{QD}, 0])`. -/
theorem lem_conti_0_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d)
    (hfeas0 : (P.feasible 0).Nonempty) :
    Tendsto P.exp (𝓝[>] 0) (𝓝 (P.exp 0)) := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  classical
  rcases eq_or_lt_of_le (P.exp_nonneg 0) with h0 | hp0
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
    have hpos : 0 < ε := hε
    have heq : P.exp ε = 0 :=
      le_antisymm ((P.exp_anti hpos.le hfeas0).trans_eq h0.symm) (P.exp_nonneg ε)
    rw [heq, ← h0, dist_self]
    exact hη
  · obtain ⟨π₀, hπ₀⟩ := id hfeas0
    let cTree : QuantumTree Unit QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun t ↦ ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
        t.expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla
    let eTree : QuantumTree Unit QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun t ↦ ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
        t.errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla
    have hc_int : ∀ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
        Integrable (fun r ↦ cTree (π.tree r)) (π.law : Measure π.Seed) ∧
          (∫ r, cTree (π.tree r) ∂(π.law : Measure π.Seed)) =
            π.expectedCost (fun _ ↦ P.oracle) P.dist := fun π ↦ by
      have hint : ∀ θ : Θ, Integrable
          (fun r ↦ (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla)
          (π.law : Measure π.Seed) :=
        fun θ ↦ π.integrable_seed_expectedCost (fun _ ↦ P.oracle) θ
      refine ⟨integrable_finsetSum _ fun θ _ ↦ (hint θ).const_mul _, ?_⟩
      dsimp only [cTree]
      rw [integral_finsetSum _ fun θ _ ↦ (hint θ).const_mul _,
        QuantumAlg.expectedCost_eq_integral, integral_fintype_prob]
      exact sum_congr rfl fun θ _ ↦ by
        rw [integral_const_mul, π.integral_expectedCost_eq]
    have he_int : ∀ π : QOracleAlg Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)),
        Integrable (fun r ↦ eTree (π.tree r)) (π.law : Measure π.Seed) ∧
          (∫ r, eTree (π.tree r) ∂(π.law : Measure π.Seed)) =
            π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist := fun π ↦ by
      have hint : ∀ θ : Θ, Integrable
          (fun r ↦ (π.tree r).errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla)
          (π.law : Measure π.Seed) :=
        fun θ ↦ π.integrable_seed_errorProb (fun _ ↦ P.oracle) P.measurableSet_target θ
      refine ⟨integrable_finsetSum _ fun θ _ ↦ (hint θ).const_mul _, ?_⟩
      dsimp only [eTree]
      rw [integral_finsetSum _ fun θ _ ↦ (hint θ).const_mul _,
        QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
      exact sum_congr rfl fun θ _ ↦ by
        rw [QuantumAlg.errorProbAt_eq_integral, integral_const_mul]
    have he0_zero : ∫ r, eTree (π₀.tree r) ∂(π₀.law : Measure π₀.Seed) = 0 :=
      le_antisymm ((he_int π₀).2.trans_le hπ₀)
        (integral_nonneg fun r ↦ sum_nonneg fun θ _ ↦
          mul_nonneg measureReal_nonneg
            ((π₀.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
    have hae0 : (fun r ↦ eTree (π₀.tree r)) =ᵐ[(π₀.law : Measure π₀.Seed)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun r ↦ sum_nonneg fun θ _ ↦
          mul_nonneg measureReal_nonneg
            ((π₀.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
        (he_int π₀).1).mp he0_zero
    obtain ⟨r₀, hr₀⟩ : ∃ r : π₀.Seed, eTree (π₀.tree r) = 0 := by
      by_contra hall
      push Not at hall
      have hmeas0 : (π₀.law : Measure π₀.Seed) {r | eTree (π₀.tree r) ≠ 0} = 0 :=
        ae_iff.mp hae0
      have huniv : {r : π₀.Seed | eTree (π₀.tree r) ≠ 0} = Set.univ :=
        Set.eq_univ_of_forall hall
      rw [huniv, measure_univ] at hmeas0
      exact one_ne_zero hmeas0
    let t₀ := π₀.tree r₀
    have ht₀_zero : ∀ θ : Θ, 0 < (P.dist : Measure Θ).real {θ} →
        t₀.errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla = 0 := fun θ hμ ↦ by
      have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
        (t₀.errorProb_nonneg (fun _ ↦ P.oracle.chan θ') (P.target θ') posSemidef_initAncilla))
        (mem_univ θ)).trans_eq hr₀
      by_contra hne
      have hpos := lt_of_le_of_ne
        (t₀.errorProb_nonneg (fun _ ↦ P.oracle.chan θ) (P.target θ) posSemidef_initAncilla)
        (Ne.symm hne)
      linarith [mul_pos hμ hpos]
    let σ₀ : DensityState HOut := DensityState.basis (Classical.arbitrary HOut)
    let realizable : Finset (Finset Θ) :=
      univ.filter fun S ↦ ∃ c : EuclideanSpace ℝ (Fin d), ∀ θ : Θ, (σ₀, c) ∈ P.target θ ↔ θ ∈ S
    have hreal_ne : realizable.Nonempty :=
      ⟨univ.filter (fun θ ↦ (σ₀, (0 : EuclideanSpace ℝ (Fin d))) ∈ P.target θ),
        mem_filter.mpr ⟨mem_univ _, 0, fun θ ↦ by simp⟩⟩
    let mOut : ℕ := realizable.card
    have : NeZero mOut := ⟨(Finset.card_pos.mpr hreal_ne).ne'⟩
    let eFin : realizable ≃ Fin mOut := realizable.equivFin
    let setOfOut : EuclideanSpace ℝ (Fin d) → realizable := fun c ↦
      ⟨univ.filter (fun θ ↦ (σ₀, c) ∈ P.target θ),
        mem_filter.mpr ⟨mem_univ _, c, fun θ ↦ by simp⟩⟩
    let bOf : EuclideanSpace ℝ (Fin d) → Fin mOut := fun c ↦ eFin (setOfOut c)
    let repOut : Fin mOut → EuclideanSpace ℝ (Fin d) :=
      fun b ↦ (mem_filter.mp (eFin.symm b).2).2.choose
    have hrep_spec : ∀ (b : Fin mOut) (θ : Θ),
        (σ₀, repOut b) ∈ P.target θ ↔ θ ∈ (eFin.symm b).1 :=
      fun b θ ↦ (mem_filter.mp (eFin.symm b).2).2.choose_spec θ
    let bad : Θ → Fin mOut → Bool := fun θ b ↦ decide (θ ∉ (eFin.symm b).1)
    have hbad_rep : ∀ θ : Θ,
        {p : DensityState HOut × Fin mOut | (p.1, repOut p.2) ∈ P.target θ} =
          {q | bad θ q.2 = false} := fun θ ↦ by
      ext ⟨σ, b⟩
      have hσ : σ = σ₀ := QuantumTree.densityState_eq_of_subsingleton σ σ₀
      simp [hσ, hrep_spec, bad]
    have hbad_bOf : ∀ θ : Θ,
        {p : DensityState HOut × EuclideanSpace ℝ (Fin d) |
          (p.1, bOf p.2) ∈ {q : DensityState HOut × Fin mOut | bad θ q.2 = false}} =
          P.target θ := fun θ ↦ by
      ext ⟨σ, c⟩
      have hσ : σ = σ₀ := QuantumTree.densityState_eq_of_subsingleton σ σ₀
      simp [hσ, bad, bOf, setOfOut]
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨η, hη, hbad_eps⟩ := hnot
    let η' : ℝ := min η (P.exp 0)
    have hη' : 0 < η' := lt_min hη hp0
    have hη'_le_η : η' ≤ η := min_le_left _ _
    have hη'_le_p0 : η' ≤ P.exp 0 := min_le_right _ _
    let D₀ : ℝ := t₀.queryDepth
    obtain ⟨L, hL⟩ := exists_nat_gt (D₀ * P.exp 0 / (η' / 2))
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hD₀_lt : D₀ * P.exp 0 / ((L : ℝ) + 1) < η' / 2 := by
      rw [div_lt_iff₀ hL1_pos]
      have h1 : D₀ * P.exp 0 < (L : ℝ) * (η' / 2) := (div_lt_iff₀ (by linarith)).mp hL
      linarith
    have hex_u : ∀ k : ℕ, ∃ u : QuantumTree Unit QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 1,
        u.queryDepth ≤ L + t₀.queryDepth ∧
          cTree u ≤ (1 + D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2 + 2 / ((k : ℝ) + 1)) ∧
          eTree u ≤ (P.exp 0 + 2) / ((k : ℝ) + 1) := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      obtain ⟨ε, hε_mem, hε_dist, hdist_ge⟩ :=
        hbad_eps (1 / (((k : ℝ) + 1) ^ 2)) (by positivity)
      have hε_pos : 0 < ε := hε_mem
      have hε_lt : ε < 1 / (((k : ℝ) + 1) ^ 2) := by
        simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_dist
      have hexp_le : P.exp ε ≤ P.exp 0 := P.exp_anti hε_pos.le hfeas0
      have hgap : η ≤ P.exp 0 - P.exp ε := by
        simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hexp_le)] using hdist_ge
      have hlt_inf : P.exp ε < P.exp 0 - η' / 2 := by linarith
      have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε_pos)
      obtain ⟨⟨π, hπ⟩, hπ_cost⟩ := exists_lt_of_ciInf_lt hlt_inf
      let g : π.Seed → ℝ := fun r ↦ cTree (π.tree r) + ((k : ℝ) + 1) * eTree (π.tree r)
      have hg_int : Integrable g (π.law : Measure π.Seed) :=
        (hc_int π).1.add (((he_int π).1).const_mul _)
      obtain ⟨r, hr⟩ := exists_seed_le_integral_add π.law hg_int (div_pos zero_lt_one hk1)
      have hint_eq : ∫ r', g r' ∂(π.law : Measure π.Seed) =
          π.expectedCost (fun _ ↦ P.oracle) P.dist +
            ((k : ℝ) + 1) * π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist := by
        dsimp only [g]
        rw [integral_add (hc_int π).1 (((he_int π).1).const_mul _),
          integral_const_mul, (hc_int π).2, (he_int π).2]
      have hmul_err : ((k : ℝ) + 1) * π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist ≤
          1 / ((k : ℝ) + 1) := by
        calc ((k : ℝ) + 1) * π.distErrorProb (fun _ ↦ P.oracle) P.target P.dist
            ≤ ((k : ℝ) + 1) * ε := mul_le_mul_of_nonneg_left hπ hk1.le
          _ ≤ ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hε_lt.le hk1.le
          _ = 1 / ((k : ℝ) + 1) := by field_simp
      have hc_nn : 0 ≤ cTree (π.tree r) := sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).expectedCost_nonneg _ posSemidef_initAncilla)
      have he_nn : 0 ≤ eTree (π.tree r) := sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla)
      have hg_ub : cTree (π.tree r) + ((k : ℝ) + 1) * eTree (π.tree r) ≤
          P.exp 0 - η' / 2 + 2 / ((k : ℝ) + 1) := by
        have h2 : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
        linarith [hr, hint_eq, hπ_cost, hmul_err, h2]
      have hc_ub : cTree (π.tree r) ≤ P.exp 0 - η' / 2 + 2 / ((k : ℝ) + 1) := by
        linarith [mul_nonneg hk1.le he_nn]
      have he_ub : eTree (π.tree r) ≤ (P.exp 0 + 2) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk1]
        have h1 : 2 / ((k : ℝ) + 1) ≤ 2 :=
          div_le_self (by norm_num) (by linarith [ Nat.cast_nonneg (α := ℝ) k ])
        linarith
      let u := t₀.fallbackTree L (π.tree r)
      refine ⟨u, t₀.queryDepth_fallbackTree_le L (π.tree r), ?_, ?_⟩
      · have hcu : cTree u ≤ (1 + D₀ / ((L : ℝ) + 1)) * cTree (π.tree r) := by
          dsimp only [cTree, u]
          rw [mul_sum]
          refine sum_le_sum fun θ _ ↦ ?_
          have h1 := t₀.expectedCost_fallbackTree_le (fun _ ↦ P.oracle.chan θ) L (π.tree r)
            posSemidef_initAncilla
          have h2 : (π.tree r).tailProb (fun _ ↦ P.oracle.chan θ) initAncilla L ≤
              (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla / ((L : ℝ) + 1) :=
            (le_div_iff₀ hL1_pos).mpr
              (by rw [mul_comm]; exact (π.tree r).succ_mul_tailProb_le_expectedCost _ L)
          have h3 : (u.expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla) ≤
              (1 + D₀ / ((L : ℝ) + 1)) *
                (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla := by
            have hd0 : (t₀.queryDepth : ℝ) = D₀ := rfl
            calc u.expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla
                ≤ (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla +
                    D₀ * ((π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla /
                      ((L : ℝ) + 1)) := by
                  rw [← hd0]
                  exact h1.trans (add_le_add le_rfl
                    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
              _ = (1 + D₀ / ((L : ℝ) + 1)) *
                    (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla := by ring
          calc (P.dist : Measure Θ).real {θ} * u.expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla
              ≤ (P.dist : Measure Θ).real {θ} *
                  ((1 + D₀ / ((L : ℝ) + 1)) *
                    (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla) :=
                mul_le_mul_of_nonneg_left h3 measureReal_nonneg
            _ = (1 + D₀ / ((L : ℝ) + 1)) *
                  ((P.dist : Measure Θ).real {θ} *
                    (π.tree r).expectedCost (fun _ ↦ P.oracle.chan θ) initAncilla) := by ring
        exact hcu.trans (mul_le_mul_of_nonneg_left hc_ub (by positivity))
      · refine (sum_le_sum fun θ _ ↦ ?_).trans he_ub
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := (P.dist : Measure Θ)) (s := {θ}))
          with hμ0 | hμpos
        · simp [← hμ0]
        · exact mul_le_mul_of_nonneg_left
            (QuantumTree.errorProb_fallbackTree_le _ _ (ht₀_zero θ hμpos) L (π.tree r)
              posSemidef_initAncilla)
            hμpos.le
    choose us hus_depth hus_cost hus_err using hex_u
    let vs : ℕ → QuantumTree Unit QIn QOut HOut (Fin mOut) 1 := fun k ↦ (us k).mapCOut bOf
    have hvs_depth : ∀ k, (vs k).queryDepth ≤ L + t₀.queryDepth := fun k ↦ by
      rw [QuantumTree.queryDepth_mapCOut]; exact hus_depth k
    obtain ⟨φ, tLim, hφ, _, hlim_cost, hlim_err⟩ :=
      exists_limit_quantumTree (L + t₀.queryDepth) vs hvs_depth
    let uLim := tLim.mapCOut repOut
    have hlim_eTree : Tendsto (fun n ↦ eTree (us (φ n))) atTop (𝓝 (eTree uLim)) := by
      dsimp only [eTree]
      refine tendsto_sum_finset _ fun θ _ ↦ tendsto_const_nhds.mul ?_
      have heq_n : (fun n ↦ (us (φ n)).errorProb (fun _ ↦ P.oracle.chan θ)
          (P.target θ) initAncilla) =
          fun n ↦ (vs (φ n)).errorProb (fun _ ↦ P.oracle.chan θ)
            {q | bad θ q.2 = false} initAncilla := by
        ext n
        dsimp only [vs]
        rw [QuantumTree.errorProb_mapCOut, hbad_bOf]
      have heq_L : uLim.errorProb (fun _ ↦ P.oracle.chan θ) (P.target θ) initAncilla =
          tLim.errorProb (fun _ ↦ P.oracle.chan θ) {q | bad θ q.2 = false} initAncilla := by
        dsimp only [uLim]
        rw [QuantumTree.errorProb_mapCOut, hbad_rep]
      rw [heq_n, heq_L]
      exact hlim_err (P.oracle.chan θ) (bad θ)
    have hlim_cTree : Tendsto (fun n ↦ cTree (us (φ n))) atTop (𝓝 (cTree uLim)) := by
      dsimp only [cTree]
      refine tendsto_sum_finset _ fun θ _ ↦ tendsto_const_nhds.mul ?_
      simpa [vs, uLim] using hlim_cost (P.oracle.chan θ)
    have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have he_lim_ub : Tendsto (fun n : ℕ ↦ (P.exp 0 + 2) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := P.exp 0 + 2)).mul hinv_zero
      simpa only [mul_one_div, mul_zero] using h
    have he_uLim0 : eTree uLim ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_eTree he_lim_ub
        (Eventually.of_forall fun n ↦ hus_err (φ n))
    have huLim_feas : QuantumAlg.ofTree uLim ∈ P.feasible 0 := by
      change (QuantumAlg.ofTree uLim).distErrorProb (fun _ ↦ P.oracle) P.target P.dist ≤ 0
      rw [← (he_int (QuantumAlg.ofTree uLim)).2]
      have hconst : (fun r ↦ eTree ((QuantumAlg.ofTree uLim).tree r)) = fun _ ↦ eTree uLim := rfl
      rw [hconst, integral_const]
      simpa [Measure.real] using he_uLim0
    have hp0_le_uLim : P.exp 0 ≤ cTree uLim := by
      have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
      refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨QuantumAlg.ofTree uLim, huLim_feas⟩ : P.feasible 0)).trans_eq ?_
      rw [← (hc_int (QuantumAlg.ofTree uLim)).2]
      have hconst : (fun r ↦ cTree ((QuantumAlg.ofTree uLim).tree r)) = fun _ ↦ cTree uLim := rfl
      rw [hconst, integral_const]
      simp [Measure.real]
    have hc_lim_ub : Tendsto
        (fun n : ℕ ↦ (1 + D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2 + 2 / ((φ n : ℝ) + 1)))
        atTop (𝓝 ((1 + D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2))) := by
      have h20 : Tendsto (fun n : ℕ ↦ 2 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hinv_zero
        simpa only [mul_one_div, mul_zero] using h
      have hc := (tendsto_const_nhds (x := 1 + D₀ / ((L : ℝ) + 1))).mul
        ((tendsto_const_nhds (x := P.exp 0 - η' / 2)).add h20)
      simpa only [add_zero] using hc
    have hc_uLim_le : cTree uLim ≤ (1 + D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2) :=
      le_of_tendsto_of_tendsto hlim_cTree hc_lim_ub
        (Eventually.of_forall fun n ↦ hus_cost (φ n))
    have hstrict : (1 + D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2) < P.exp 0 := by
      have hsub_nn : 0 ≤ P.exp 0 - η' / 2 := by linarith
      have hmul_le : (D₀ / ((L : ℝ) + 1)) * (P.exp 0 - η' / 2) ≤
          D₀ * P.exp 0 / ((L : ℝ) + 1) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hL1_pos.le
      linarith
    linarith

/-- **Lemma `Lem_conti_0_QR`** (`Proof_continuity.tex:209–215`): for any quantum randomized oracle
problem `P` on a nonempty finite parameter space `Θ` with classical output (`[Subsingleton HOut]`)
satisfying `[P_{QR}, 0] ≠ ∅`, `lim_{ε → +0} QR̄([P_{QR}, ε]) = QR̄([P_{QR}, 0])`. -/
theorem lem_conti_0_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d)
    (hfeas0 : (P.feasible 0).Nonempty) :
    Tendsto P.exp (𝓝[>] 0) (𝓝 (P.exp 0)) := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  classical
  rcases eq_or_lt_of_le (P.exp_nonneg 0) with h0 | hp0
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨1, zero_lt_one, fun ε hε _ ↦ ?_⟩
    have hpos : 0 < ε := hε
    have heq : P.exp ε = 0 :=
      le_antisymm ((P.exp_anti hpos.le hfeas0).trans_eq h0.symm) (P.exp_nonneg ε)
    rw [heq, ← h0, dist_self]
    exact hη
  · obtain ⟨hdual0, μ₀, hμ₀_eq⟩ := qRandExp_eq_qRandExpDual P hfeas0
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    let t : ℝ := min (1 / 2) (η / (4 * P.exp 0))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hη (by linarith))
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let μbar : ProbabilityMeasure Θ := mixProbTwo μ₀ (uniformProb Θ) ht0.le ht1
    have hμbar_real : ∀ θ : Θ, (μbar : Measure Θ).real {θ} =
        (1 - t) * (μ₀ : Measure Θ).real {θ} + t * (uniformProb Θ : Measure Θ).real {θ} :=
      fun θ ↦ mixProbTwo_real_apply μ₀ (uniformProb Θ) ht0.le ht1 {θ}
    have hμbar_pos : ∀ θ : Θ, 0 < (μbar : Measure Θ).real {θ} := fun θ ↦ by
      rw [hμbar_real, uniformProb_real_singleton]
      have h1 : 0 ≤ (1 - t) * (μ₀ : Measure Θ).real {θ} :=
        mul_nonneg (by linarith) measureReal_nonneg
      have h2 : 0 < t * (1 / (Fintype.card Θ : ℝ)) :=
        mul_pos ht0 (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos))
      linarith
    let QD := P.toQDist μbar
    have hfeas0_eq : QD.feasible 0 = P.feasible 0 := by
      refine Set.Subset.antisymm (fun π hπ θ ↦ ?_) (P.feasible_subset_dist μbar 0)
      have hπ' : π.distErrorProb (fun _ ↦ P.oracle) P.target μbar ≤ 0 := hπ
      have hsum : ∑ θ' : Θ, (μbar : Measure Θ).real {θ'} *
          π.errorProbAt (fun _ ↦ P.oracle) P.target θ' ≤ 0 := by
        rwa [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob] at hπ'
      have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg (hμbar_pos θ').le
        (π.errorProbAt_nonneg (fun _ ↦ P.oracle) P.target θ')) (mem_univ θ)).trans hsum
      by_contra hgt
      push Not at hgt
      linarith [mul_pos (hμbar_pos θ) hgt]
    have hQD_feas0 : (QD.feasible 0).Nonempty := hfeas0_eq ▸ hfeas0
    have hQD_ge : (1 - t) * P.exp 0 ≤ QD.exp 0 := by
      have : Nonempty (QD.feasible 0) := Set.Nonempty.to_subtype hQD_feas0
      have : Nonempty (P.feasible 0) := Set.Nonempty.to_subtype hfeas0
      refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
      have hπR : π ∈ P.feasible 0 := hfeas0_eq ▸ hπ
      have hcost_ge : (1 - t) * π.expectedCost (fun _ ↦ P.oracle) μ₀ ≤
          π.expectedCost (fun _ ↦ P.oracle) μbar := by
        simp_rw [QuantumAlg.expectedCost_eq_integral]
        rw [integral_fintype_prob, integral_fintype_prob, mul_sum]
        refine sum_le_sum fun θ _ ↦ ?_
        rw [hμbar_real]
        have hc_nn := π.expectedCostAt_nonneg (fun _ ↦ P.oracle) θ
        have hu_nn : 0 ≤ t * (uniformProb Θ : Measure Θ).real {θ} *
            π.expectedCostAt (fun _ ↦ P.oracle) θ :=
          mul_nonneg (mul_nonneg ht0.le measureReal_nonneg) hc_nn
        linarith
      have hinf_le : P.exp 0 ≤ π.expectedCost (fun _ ↦ P.oracle) μ₀ := by
        rw [hdual0, ← hμ₀_eq]
        exact ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
          (⟨π, hπR⟩ : P.feasible 0)
      exact (mul_le_mul_of_nonneg_left hinf_le (by linarith)).trans hcost_ge
    have hQD_le_P : ∀ ε : ℝ, 0 < ε → QD.exp ε ≤ P.exp ε := fun ε hε ↦ by
      have : Nonempty (P.feasible ε) := Set.Nonempty.to_subtype (P.feasible_pos ε hε)
      have : Nonempty (QD.feasible ε) := Set.Nonempty.to_subtype (QD.feasible_pos ε hε)
      have : Nonempty (ProbabilityMeasure Θ) := ⟨μbar⟩
      refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
      refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨π, P.feasible_subset_dist μbar ε hπ⟩ : QD.feasible ε)).trans ?_
      exact le_ciSup ⟨(π.worstCost : ℝ), by
        rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ ν⟩ μbar
    have hcont_QD := lem_conti_0_qd QD hQD_feas0
    rw [Metric.tendsto_nhdsWithin_nhds] at hcont_QD
    obtain ⟨δ, hδ, hQD_close⟩ := hcont_QD (η / 2) (by linarith)
    refine ⟨δ, hδ, fun ε hε hε_δ ↦ ?_⟩
    have hε_pos : 0 < ε := hε
    have h1 := hQD_close hε hε_δ
    have hQD_anti : QD.exp ε ≤ QD.exp 0 := QD.exp_anti hε_pos.le hQD_feas0
    have hQD_gap : QD.exp 0 - QD.exp ε < η / 2 := by
      simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hQD_anti)] using h1
    have hP_anti : P.exp ε ≤ P.exp 0 := P.exp_anti hε_pos.le hfeas0
    have ht_bound : t * P.exp 0 ≤ η / 4 := by
      have : t ≤ η / (4 * P.exp 0) := min_le_right _ _
      calc t * P.exp 0 ≤ (η / (4 * P.exp 0)) * P.exp 0 :=
            mul_le_mul_of_nonneg_right this hp0.le
        _ = η / 4 := by field_simp [hp0.ne']
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hP_anti)]
    linarith [hQD_le_P ε hε_pos, hQD_ge, hQD_gap, ht_bound]

/-! ### Exact Classical Mixture Simulation of `QuantumOracle.ofClassical` -/

private theorem apply_amplified_ofClassical_eq {Θ X Y : Type*} [TopologicalSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (N : ClassicalOracle Θ X Y) (θ : Θ) (anc : ℕ)
    (ρ : Matrix (Fin (anc * Fintype.card X)) (Fin (anc * Fintype.card X)) ℂ) :
    (((QuantumOracle.ofClassical N).chan θ).amplified anc).apply ρ =
      ∑ x : X, ∑ y : Y, N.prob θ x y •
        Matrix.reindex (QuantumChannel.ancProdEquiv anc Y).symm
          (QuantumChannel.ancProdEquiv anc Y).symm
          ((Matrix.of fun a₁ a₂ : Fin anc ↦
            ρ ((QuantumChannel.ancProdEquiv anc X).symm (a₁, x))
              ((QuantumChannel.ancProdEquiv anc X).symm (a₂, x))) ⊗ₖ
            Matrix.single y y 1) := by
  ext k₁ k₂
  rw [QuantumOracle.chan_ofClassical, QuantumChannel.apply_amplified_eq]
  rcases hk₁ : QuantumChannel.ancProdEquiv anc Y k₁ with ⟨a₁, y₁⟩
  rcases hk₂ : QuantumChannel.ancProdEquiv anc Y k₂ with ⟨a₂, y₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hk₁, hk₂,
    Matrix.of_apply, QuantumChannel.apply_ofClassical,
    Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.single_apply,
    Complex.real_smul]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [Matrix.diagonal_apply_eq]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_eq_single y₁ (fun y _ hne ↦ by simp [hne]) (by simp)]
    simp
  · rw [Matrix.diagonal_apply_ne _ hy]
    exact (sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
      by_cases h1 : y₁ = y
      · subst h1; simp [hy]
      · simp [Ne.symm h1]).symm

/-- Any classical-output quantum tree `t : QuantumTree Unit X Y Unit COut anc` acting on a positive
semidefinite ancilla state `ρ` over a dephased classical oracle `QuantumOracle.ofClassical N` is
simulated identically (across all `Θ`, `N`, `F`, `θ` simultaneously) by a finite nonnegative
combination of classical `OracleTree`s of depth at most `t.queryDepth`. -/
theorem exists_classical_trees_of_ofClassical {X Y COut : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :
    ∀ {anc : ℕ} (t : QuantumTree Unit X Y Unit COut anc)
      {ρ : Matrix (Fin anc) (Fin anc) ℂ} (_ : ρ.PosSemidef),
      ∃ (m : ℕ) (w : Fin m → ℝ) (ts : Fin m → OracleTree X Y COut),
        (∀ j, 0 ≤ w j) ∧
        (∑ j, w j = ρ.trace.re) ∧
        (∀ j, (ts j).depth ≤ t.queryDepth) ∧
        (∀ {Θ : Type*} [TopologicalSpace Θ] (N : ClassicalOracle Θ X Y) (θ : Θ),
          t.expectedCost (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) ρ =
            ∑ j, w j * (ts j).expectedCost N θ) ∧
        (∀ {Θ : Type*} [TopologicalSpace Θ] (N : ClassicalOracle Θ X Y)
          (F : Θ → Set COut) (θ : Θ),
          t.errorProb (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) (Set.univ ×ˢ F θ) ρ =
            ∑ j, w j * (ts j).errorProb N F θ)
  | _, .halt m op hTP cout, ρ, hρ => by
      refine ⟨m, fun a ↦ ((op a).apply ρ).trace.re, fun a ↦ .leaf (cout a),
        fun a ↦ posSemidef_trace_re_nonneg ((op a).posSemidef_apply hρ),
        by
          have h := congrArg Complex.re (sum_trace_of_isTracePreservingFamily hTP ρ)
          simpa [Complex.re_sum] using h,
        fun _ ↦ Nat.zero_le _,
        fun _ _ ↦ by simp,
        fun N F θ ↦ ?_⟩
      classical
      rw [QuantumTree.errorProb_halt_subsingleton _ _ (DensityState.basis ()) m op hTP cout hρ]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [OracleTree.errorProb_leaf]
      by_cases hm : cout a ∈ F θ <;> simp [hm]
  | _, .measure m _ op hTP next, ρ, hρ => by
      have hsub := fun a : Fin m ↦
        exists_classical_trees_of_ofClassical (next a) ((op a).posSemidef_apply hρ)
      choose ms ws tss hws0 hws_sum hdepth hcost herr using hsub
      let e := Fintype.equivFin (Σ a : Fin m, Fin (ms a))
      refine ⟨Fintype.card (Σ a : Fin m, Fin (ms a)),
        fun k ↦ ws (e.symm k).1 (e.symm k).2,
        fun k ↦ tss (e.symm k).1 (e.symm k).2,
        fun k ↦ hws0 _ _,
        ?_,
        fun k ↦ (hdepth _ _).trans
          (le_sup (f := fun b ↦ (next b).queryDepth) (mem_univ (e.symm k).1)),
        fun N θ ↦ ?_,
        fun N F θ ↦ ?_⟩
      · refine (Equiv.sum_comp e.symm
          (fun p : Σ a : Fin m, Fin (ms a) ↦ ws p.1 p.2)).trans ?_
        rw [Fintype.sum_sigma]
        simp_rw [hws_sum]
        have h := congrArg Complex.re (sum_trace_of_isTracePreservingFamily hTP ρ)
        simpa [Complex.re_sum] using h
      · rw [QuantumTree.expectedCost_measure]
        simp_rw [fun a ↦ hcost a N θ]
        exact (Fintype.sum_sigma (f := fun p : Σ a : Fin m, Fin (ms a) ↦
          ws p.1 p.2 * (tss p.1 p.2).expectedCost N θ)).symm.trans
          (Equiv.sum_comp e.symm (fun p : Σ a : Fin m, Fin (ms a) ↦
            ws p.1 p.2 * (tss p.1 p.2).expectedCost N θ)).symm
      · rw [QuantumTree.errorProb_measure]
        simp_rw [fun a ↦ herr a N F θ]
        exact (Fintype.sum_sigma (f := fun p : Σ a : Fin m, Fin (ms a) ↦
          ws p.1 p.2 * (tss p.1 p.2).errorProb N F θ)).symm.trans
          (Equiv.sum_comp e.symm (fun p : Σ a : Fin m, Fin (ms a) ↦
            ws p.1 p.2 * (tss p.1 p.2).errorProb N F θ)).symm
  | _, .call anc () next, ρ, hρ => by
      classical
      let ρx : X → Matrix (Fin anc) (Fin anc) ℂ := fun x ↦
        Matrix.of fun a₁ a₂ ↦
          ρ ((QuantumChannel.ancProdEquiv anc X).symm (a₁, x))
            ((QuantumChannel.ancProdEquiv anc X).symm (a₂, x))
      have hρx_psd : ∀ x : X, (ρx x).PosSemidef :=
        fun x ↦ hρ.submatrix (fun a ↦ (QuantumChannel.ancProdEquiv anc X).symm (a, x))
      let Mxy : X → Y → Matrix (Fin (anc * Fintype.card Y)) (Fin (anc * Fintype.card Y)) ℂ :=
        fun x y ↦ Matrix.reindex (QuantumChannel.ancProdEquiv anc Y).symm
          (QuantumChannel.ancProdEquiv anc Y).symm (ρx x ⊗ₖ Matrix.single y y 1)
      have hsingle_psd : ∀ y : Y, (Matrix.single y y (1 : ℂ)).PosSemidef := fun y ↦ by
        have heq : (Matrix.single y y (1 : ℂ)) =
            (Matrix.single y y (1 : ℂ))ᴴ * Matrix.single y y (1 : ℂ) := by
          ext y₁ y₂
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, apply_ite star,
            star_one, star_zero]
          by_cases h : y₁ = y ∧ y₂ = y
          · rcases h with ⟨rfl, h2⟩
            rcases h2.symm with rfl
            rw [sum_eq_single y₁ (fun z _ hz ↦ by simp [Ne.symm hz])
              (fun h ↦ absurd (mem_univ y₁) h)]
            simp
          · have hnot : ¬(y = y₁ ∧ y = y₂) := fun hy ↦ h ⟨hy.1.symm, hy.2.symm⟩
            simp only [hnot, ↓reduceIte]
            refine (sum_eq_zero fun z _ ↦ ?_).symm
            by_cases hz : y = z
            · subst hz
              by_cases h1 : y = y₁
              · subst h1
                have h2 : y ≠ y₂ := fun heq ↦ h ⟨rfl, heq.symm⟩
                simp [h2]
              · simp [h1]
            · simp [hz]
        rw [heq]; exact posSemidef_conjTranspose_mul_self _
      have hMxy_psd : ∀ x y, (Mxy x y).PosSemidef := fun x y ↦
        posSemidef_reindex _ (posSemidef_kronecker (hρx_psd x) (hsingle_psd y))
      have hMxy_tr : ∀ x y, (Mxy x y).trace.re = (ρx x).trace.re := fun x y ↦ by
        dsimp only [Mxy]
        rw [trace_reindex_eq, trace_kronecker_eq]
        have h1 : (Matrix.single y y (1 : ℂ)).trace = 1 := by simp [Matrix.trace]
        rw [h1, mul_one]
      have hsum_ρx_tr : ∑ x : X, (ρx x).trace.re = ρ.trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, ρx, Matrix.of_apply]
        rw [sum_comm]
        refine (Fintype.sum_prod_type (f := fun p : Fin anc × X ↦
          (ρ ((QuantumChannel.ancProdEquiv anc X).symm p)
            ((QuantumChannel.ancProdEquiv anc X).symm p)).re)).symm.trans ?_
        exact Equiv.sum_comp (QuantumChannel.ancProdEquiv anc X).symm (fun k ↦ (ρ k k).re)
      have hsub := fun (x : X) (y : Y) ↦
        exists_classical_trees_of_ofClassical next (hMxy_psd x y)
      choose ms ws tss hws0 hws_sum hdepth hcost herr using hsub
      let PosX : X → Type := fun x ↦ { _u : Unit // 0 < (ρx x).trace.re }
      let BranchX : X → Type _ := fun x ↦ PosX x × (∀ y : Y, Fin (ms x y))
      let wX : ∀ x : X, BranchX x → ℝ := fun x b ↦
        (ρx x).trace.re * ∏ y : Y, (ws x y (b.2 y) / (ρx x).trace.re)
      let tX : ∀ x : X, BranchX x → OracleTree X Y COut := fun x b ↦
        .query x fun y ↦ tss x y (b.2 y)
      have hwX_nn : ∀ (x : X) (b : BranchX x), 0 ≤ wX x b := fun x ⟨⟨_, hp⟩, g⟩ ↦
        mul_nonneg hp.le (prod_nonneg fun y _ ↦ div_nonneg (hws0 x y (g y)) hp.le)
      have hwX_sum_fn : ∀ (x : X) (F : (∀ y : Y, Fin (ms x y)) → ℝ),
          (0 < (ρx x).trace.re →
            ∑ b : BranchX x, wX x b * F b.2 =
              ∑ g : (∀ y : Y, Fin (ms x y)),
                ((ρx x).trace.re * ∏ y : Y, (ws x y (g y) / (ρx x).trace.re)) * F g) ∧
          (¬(0 < (ρx x).trace.re) → ∑ b : BranchX x, wX x b * F b.2 = 0) := fun x F ↦ by
        refine ⟨fun hp ↦ ?_, fun hnp ↦ ?_⟩
        · rw [Fintype.sum_prod_type]
          have huniv : (univ : Finset (PosX x)) = {⟨(), hp⟩} := by
            ext ⟨u, _⟩; cases u; simp
          rw [huniv, sum_singleton]
        · have hempty : IsEmpty (BranchX x) := ⟨fun ⟨⟨_, hp⟩, _⟩ ↦ hnp hp⟩
          simp
      have hwX_sum : ∀ x : X, ∑ b : BranchX x, wX x b = (ρx x).trace.re := fun x ↦ by
        have hmul1 : (∑ b : BranchX x, wX x b) = ∑ b : BranchX x, wX x b * 1 := by simp
        rw [hmul1]
        by_cases hp : 0 < (ρx x).trace.re
        · rw [(hwX_sum_fn x (fun _ ↦ 1)).1 hp]
          simp only [mul_one]
          rw [← mul_sum,
            ← Fintype.prod_sum (fun (y : Y) (j : Fin (ms x y)) ↦ ws x y j / (ρx x).trace.re)]
          have h1 : ∀ y : Y, ∑ j : Fin (ms x y), ws x y j / (ρx x).trace.re = 1 := fun y ↦ by
            rw [← sum_div, hws_sum x y, hMxy_tr x y, div_self hp.ne']
          simp [h1]
        · rw [(hwX_sum_fn x (fun _ ↦ 1)).2 hp]
          exact (le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg (hρx_psd x))).symm
      have hwX_marg : ∀ (x : X) (y₀ : Y) (h : Fin (ms x y₀) → ℝ),
          ∑ b : BranchX x, wX x b * h (b.2 y₀) = ∑ j : Fin (ms x y₀), ws x y₀ j * h j := by
        intro x y₀ h
        by_cases hp : 0 < (ρx x).trace.re
        · rw [(hwX_sum_fn x (fun g ↦ h (g y₀))).1 hp]
          have h1 : ∀ y : Y, ∑ j : Fin (ms x y), ws x y j / (ρx x).trace.re = 1 := fun y ↦ by
            rw [← sum_div, hws_sum x y, hMxy_tr x y, div_self hp.ne']
          have hprod_eq : ∀ g : ∀ y : Y, Fin (ms x y),
              ((ρx x).trace.re * ∏ y : Y, (ws x y (g y) / (ρx x).trace.re)) * h (g y₀) =
              (ρx x).trace.re * ∏ y : Y,
                if hy : y = y₀ then (ws x y (g y) / (ρx x).trace.re) * h (hy ▸ g y)
                else ws x y (g y) / (ρx x).trace.re := fun g ↦ by
            rw [mul_assoc]
            congr 1
            rw [← mul_prod_erase univ _ (mem_univ y₀),
              ← mul_prod_erase univ
                (fun y ↦ if hy : y = y₀ then (ws x y (g y) / (ρx x).trace.re) * h (hy ▸ g y)
                  else ws x y (g y) / (ρx x).trace.re) (mem_univ y₀)]
            simp only [↓reduceDIte]
            have her : ∏ y ∈ univ.erase y₀,
                (if hy : y = y₀ then (ws x y (g y) / (ρx x).trace.re) * h (hy ▸ g y)
                  else ws x y (g y) / (ρx x).trace.re) =
                ∏ y ∈ univ.erase y₀, (ws x y (g y) / (ρx x).trace.re) :=
              prod_congr rfl fun y hy ↦ by simp [ne_of_mem_erase hy]
            rw [her]; ring
          simp_rw [hprod_eq]
          rw [← mul_sum, ← Fintype.prod_sum (fun (y : Y) (j : Fin (ms x y)) ↦
              if hy : y = y₀ then (ws x y j / (ρx x).trace.re) * h (hy ▸ j)
              else ws x y j / (ρx x).trace.re),
            ← mul_prod_erase univ _ (mem_univ y₀)]
          have her1 : ∏ y ∈ univ.erase y₀,
              (∑ j : Fin (ms x y),
                if hy : y = y₀ then (ws x y j / (ρx x).trace.re) * h (hy ▸ j)
                else ws x y j / (ρx x).trace.re) = 1 := by
            refine prod_eq_one fun y hy ↦ ?_
            have hne := ne_of_mem_erase hy
            simp only [hne, ↓reduceDIte, h1 y]
          rw [her1, mul_one]
          simp only [↓reduceDIte, mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          field_simp [hp.ne']
        · rw [(hwX_sum_fn x (fun g ↦ h (g y₀))).2 hp]
          have h0 : (ρx x).trace.re = 0 :=
            le_antisymm (not_lt.mp hp) (posSemidef_trace_re_nonneg (hρx_psd x))
          have hsum0 : ∑ j : Fin (ms x y₀), ws x y₀ j = 0 := by
            rw [hws_sum x y₀, hMxy_tr x y₀, h0]
          exact (sum_eq_zero fun j _ ↦ by
            have hj0 : ws x y₀ j = 0 :=
              le_antisymm ((single_le_sum (fun i _ ↦ hws0 x y₀ i) (mem_univ j)).trans_eq hsum0)
                (hws0 x y₀ j)
            simp [hj0]).symm
      let eTot := Fintype.equivFin (Σ x : X, BranchX x)
      refine ⟨Fintype.card (Σ x : X, BranchX x),
        fun k ↦ wX (eTot.symm k).1 (eTot.symm k).2,
        fun k ↦ tX (eTot.symm k).1 (eTot.symm k).2,
        fun k ↦ hwX_nn _ _,
        (Equiv.sum_comp eTot.symm (fun p : Σ x : X, BranchX x ↦ wX p.1 p.2)).trans
          (by rw [Fintype.sum_sigma]; simp_rw [hwX_sum]; exact hsum_ρx_tr),
        fun k ↦ ?_,
        fun N θ ↦ ?_,
        fun N F θ ↦ ?_⟩
      · simp only [tX, OracleTree.depth_query, QuantumTree.queryDepth_call]
        have hs : (univ.sup fun y ↦ (tss (eTot.symm k).1 y ((eTot.symm k).2.2 y)).depth) ≤
            next.queryDepth :=
          Finset.sup_le fun y _ ↦ hdepth (eTot.symm k).1 y ((eTot.symm k).2.2 y)
        omega
      · rw [QuantumTree.expectedCost_call, apply_amplified_ofClassical_eq N θ anc ρ]
        change ρ.trace.re + next.expectedCost (fun _ ↦ (QuantumOracle.ofClassical N).chan θ)
          (∑ x : X, ∑ y : Y, N.prob θ x y • Mxy x y) = _
        rw [QuantumTree.expectedCost_sum, ← hsum_ρx_tr, ← sum_add_distrib]
        have hsm : ∀ x : X,
            next.expectedCost (fun _ ↦ (QuantumOracle.ofClassical N).chan θ)
              (∑ y : Y, N.prob θ x y • Mxy x y) =
            ∑ y : Y, N.prob θ x y * ∑ j : Fin (ms x y), ws x y j * (tss x y j).expectedCost N θ :=
          fun x ↦ by
            rw [QuantumTree.expectedCost_sum]
            exact sum_congr rfl fun y _ ↦ by rw [next.expectedCost_real_smul, hcost x y N θ]
        simp_rw [hsm]
        refine (sum_congr rfl fun x _ ↦ ?_).trans
          ((Fintype.sum_sigma _).symm.trans
            (Equiv.sum_comp eTot.symm
              (fun p : Σ x : X, BranchX x ↦ wX p.1 p.2 * (tX p.1 p.2).expectedCost N θ)).symm)
        simp only [tX, OracleTree.expectedCost_query, mul_add, mul_one, sum_add_distrib, hwX_sum x]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sum, ← hwX_marg x y (fun j ↦ (tss x y j).expectedCost N θ), mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring
      · rw [QuantumTree.errorProb_call, apply_amplified_ofClassical_eq N θ anc ρ]
        change next.errorProb (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) (Set.univ ×ˢ F θ)
          (∑ x : X, ∑ y : Y, N.prob θ x y • Mxy x y) = _
        rw [next.errorProb_sum_posSemidef _ _ _ _ fun x _ ↦
          posSemidef_sum _ fun y _ ↦ (hMxy_psd x y).smul (N.prob_nonneg θ x y)]
        have hsm : ∀ x : X,
            next.errorProb (fun _ ↦ (QuantumOracle.ofClassical N).chan θ) (Set.univ ×ˢ F θ)
              (∑ y : Y, N.prob θ x y • Mxy x y) =
            ∑ y : Y, N.prob θ x y * ∑ j : Fin (ms x y), ws x y j * (tss x y j).errorProb N F θ :=
          fun x ↦ by
            rw [next.errorProb_sum_posSemidef _ _ _ _ fun y _ ↦
              (hMxy_psd x y).smul (N.prob_nonneg θ x y)]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [next.errorProb_real_smul _ _ (N.prob_nonneg θ x y) (hMxy_psd x y),
              herr x y N F θ]
        simp_rw [hsm]
        refine (sum_congr rfl fun x _ ↦ ?_).trans
          ((Fintype.sum_sigma _).symm.trans
            (Equiv.sum_comp eTot.symm
              (fun p : Σ x : X, BranchX x ↦ wX p.1 p.2 * (tX p.1 p.2).errorProb N F θ)).symm)
        have hqe : ∀ b : BranchX x,
            (tX x b).errorProb N F θ =
              ∑ y : Y, N.prob θ x y * (tss x y (b.2 y)).errorProb N F θ := fun _ ↦ rfl
        simp_rw [hqe, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [← mul_sum, ← hwX_marg x y (fun j ↦ (tss x y j).errorProb N F θ), mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring

/-- Zero-error quantum distributional complexity over a dephased classical oracle equals classical
zero-error distributional complexity on finite `Θ`. -/
theorem exp_ofClassical_zero_eq_qd {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    (QDistProblem.ofClassical P).exp 0 = P.exp 0 := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  refine le_antisymm (QDistProblem.exp_ofClassical_le P hfeas0) ?_
  obtain ⟨π₀, hπ₀⟩ := hfeas0
  have hq0 : QuantumAlg.ofClassicalAlg π₀ ∈ (QDistProblem.ofClassical P).feasible 0 := by
    have hπ₀' : π₀.distErrorProb P.oracle P.target P.dist ≤ 0 := hπ₀
    change (QuantumAlg.ofClassicalAlg π₀).distErrorProb _ _ _ ≤ 0
    simpa using hπ₀'
  have : Nonempty ((QDistProblem.ofClassical P).feasible 0) := ⟨⟨_, hq0⟩⟩
  have : Nonempty (P.feasible 0) := ⟨⟨π₀, hπ₀⟩⟩
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  have hint_e : ∀ θ : Θ, Integrable
      (fun r ↦ (π.tree r).errorProb (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
        (Set.univ ×ˢ P.target θ) initAncilla) (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_seed_errorProb (fun _ ↦ (QDistProblem.ofClassical P).oracle)
      (QDistProblem.ofClassical P).measurableSet_target θ
  let eSeed : π.Seed → ℝ := fun r ↦
    ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
      (π.tree r).errorProb (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
        (Set.univ ×ˢ P.target θ) initAncilla
  have he_int : Integrable eSeed (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦ (hint_e θ).const_mul _
  have he0 : ∫ r, eSeed r ∂(π.law : Measure π.Seed) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun r ↦ sum_nonneg fun θ _ ↦
      mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
    dsimp only [eSeed]
    rw [integral_finsetSum _ fun θ _ ↦ (hint_e θ).const_mul _]
    have : (∑ θ : Θ, ∫ r, (P.dist : Measure Θ).real {θ} *
        (π.tree r).errorProb (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
          (Set.univ ×ˢ P.target θ) initAncilla ∂(π.law : Measure π.Seed)) =
        π.distErrorProb (fun _ ↦ (QDistProblem.ofClassical P).oracle)
          (QDistProblem.ofClassical P).target P.dist := by
      rw [QuantumAlg.distErrorProb_eq_integral, integral_fintype_prob]
      exact sum_congr rfl fun θ _ ↦ by
        rw [QuantumAlg.errorProbAt_eq_integral, integral_const_mul,
          QDistProblem.ofClassical_oracle, QDistProblem.ofClassical_target]
    exact this.trans_le hπ
  have hae : eSeed =ᵐ[(π.law : Measure π.Seed)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r ↦ sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ posSemidef_initAncilla))
      he_int).mp he0
  have hae_cost : ∀ᵐ r ∂(π.law : Measure π.Seed),
      P.exp 0 ≤ ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
        (π.tree r).expectedCost (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
          initAncilla := by
    filter_upwards [hae] with r hr
    obtain ⟨m, w, ts, hw0, hw1, _, hcost, herr⟩ :=
      exists_classical_trees_of_ofClassical (π.tree r) posSemidef_initAncilla
    rw [trace_re_initAncilla] at hw1
    have hsum_err0 : ∑ j : Fin m, w j *
        (∑ θ : Θ, (P.dist : Measure Θ).real {θ} * (ts j).errorProb P.oracle P.target θ) = 0 := by
      calc ∑ j : Fin m, w j *
            (∑ θ : Θ, (P.dist : Measure Θ).real {θ} * (ts j).errorProb P.oracle P.target θ)
          = ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
              ∑ j : Fin m, w j * (ts j).errorProb P.oracle P.target θ := by
            simp_rw [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun j _ ↦ by ring
        _ = eSeed r := sum_congr rfl fun θ _ ↦ by rw [← herr P.oracle P.target θ]
        _ = 0 := hr
    have hj_lb : ∀ j : Fin m, w j * P.exp 0 ≤
        w j * ∑ θ : Θ, (P.dist : Measure Θ).real {θ} * (ts j).expectedCost P.oracle θ :=
      fun j ↦ by
        rcases eq_or_lt_of_le (hw0 j) with hwj0 | hwj_pos
        · simp [← hwj0]
        · refine mul_le_mul_of_nonneg_left ?_ hwj_pos.le
          have hterm := (single_le_sum (fun i _ ↦ mul_nonneg (hw0 i)
            (sum_nonneg fun θ _ ↦ mul_nonneg measureReal_nonneg
              ((ts i).errorProb_nonneg P.oracle P.target θ))) (mem_univ j)).trans_eq hsum_err0
          have herr_j0 : ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
              (ts j).errorProb P.oracle P.target θ ≤ 0 := by
            by_contra hgt; push Not at hgt; linarith [mul_pos hwj_pos hgt]
          have hfeas_j : ClassicalAlg.ofTree (ts j) ∈ P.feasible 0 := by
            change (ClassicalAlg.ofTree (ts j)).distErrorProb P.oracle P.target P.dist ≤ 0
            rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
            simpa using herr_j0
          refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨ClassicalAlg.ofTree (ts j), hfeas_j⟩ : P.feasible 0)).trans_eq ?_
          rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob]
          simp
    calc P.exp 0 = (∑ j : Fin m, w j) * P.exp 0 := by rw [hw1, one_mul]
      _ = ∑ j : Fin m, w j * P.exp 0 := sum_mul _ _ _
      _ ≤ ∑ j : Fin m, w j * ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
            (ts j).expectedCost P.oracle θ := sum_le_sum fun j _ ↦ hj_lb j
      _ = ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
            ∑ j : Fin m, w j * (ts j).expectedCost P.oracle θ := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun j _ ↦ by ring
      _ = ∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
            (π.tree r).expectedCost (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
              initAncilla := sum_congr rfl fun θ _ ↦ by rw [← hcost P.oracle θ]
  have hint_c : ∀ θ : Θ, Integrable
      (fun r ↦ (π.tree r).expectedCost (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
        initAncilla) (π.law : Measure π.Seed) :=
    fun θ ↦ π.integrable_seed_expectedCost (fun _ ↦ (QDistProblem.ofClassical P).oracle) θ
  calc P.exp 0
      = ∫ _r, P.exp 0 ∂(π.law : Measure π.Seed) := by simp [Measure.real]
    _ ≤ ∫ r, (∑ θ : Θ, (P.dist : Measure Θ).real {θ} *
          (π.tree r).expectedCost (fun _ ↦ (QuantumOracle.ofClassical P.oracle).chan θ)
            initAncilla) ∂(π.law : Measure π.Seed) :=
        integral_mono_ae (integrable_const _)
          (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _) hae_cost
    _ = π.expectedCost (fun _ ↦ (QDistProblem.ofClassical P).oracle) P.dist := by
        rw [integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _,
          QuantumAlg.expectedCost_eq_integral, integral_fintype_prob]
        exact sum_congr rfl fun θ _ ↦ by
          rw [integral_const_mul, π.integral_expectedCost_eq]; rfl

/-- Zero-error quantum randomized complexity over a dephased classical oracle equals classical
zero-error randomized complexity on nonempty finite `Θ`. -/
theorem exp_ofClassical_zero_eq_qr {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    (QRandProblem.ofClassical P).exp 0 = P.exp 0 := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  refine le_antisymm (QRandProblem.exp_ofClassical_le P hfeas0) ?_
  obtain ⟨hdualC, μ₀, hμ₀_eq⟩ := randExp_eq_randExpDual P hfeas0
  obtain ⟨π₀, hπ₀⟩ := id hfeas0
  have hq0 : QuantumAlg.ofClassicalAlg π₀ ∈ (QRandProblem.ofClassical P).feasible 0 :=
    fun θ ↦ by
      have hθ : π₀.errorProbAt P.oracle P.target θ ≤ 0 := hπ₀ θ
      change (QuantumAlg.ofClassicalAlg π₀).errorProbAt _ _ θ ≤ 0
      simpa using hθ
  have : Nonempty ((QRandProblem.ofClassical P).feasible 0) := ⟨⟨_, hq0⟩⟩
  have : Nonempty (P.feasible 0) := ⟨⟨π₀, hπ₀⟩⟩
  have : Nonempty (ProbabilityMeasure Θ) := ⟨μ₀⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let t : ℝ := min (1 / 2) (η / (2 * (P.exp 0 + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hη (by linarith [P.exp_nonneg 0]))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let μt : ProbabilityMeasure Θ := mixProbTwo μ₀ (uniformProb Θ) ht0.le ht1
  have hμt_real : ∀ θ : Θ, (μt : Measure Θ).real {θ} =
      (1 - t) * (μ₀ : Measure Θ).real {θ} + t * (uniformProb Θ : Measure Θ).real {θ} :=
    fun θ ↦ mixProbTwo_real_apply μ₀ (uniformProb Θ) ht0.le ht1 {θ}
  have hμt_pos : ∀ θ : Θ, 0 < (μt : Measure Θ).real {θ} := fun θ ↦ by
    rw [hμt_real, uniformProb_real_singleton]
    have h1 : 0 ≤ (1 - t) * (μ₀ : Measure Θ).real {θ} :=
      mul_nonneg (by linarith) measureReal_nonneg
    have h2 : 0 < t * (1 / (Fintype.card Θ : ℝ)) :=
      mul_pos ht0 (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos))
    linarith
  let PD := P.toDist μt
  have hPD_feas0_eq : PD.feasible 0 = P.feasible 0 := by
    refine Set.Subset.antisymm (fun π hπ θ ↦ ?_) (P.feasible_subset_dist μt 0)
    have hπ' : π.distErrorProb P.oracle P.target μt ≤ 0 := hπ
    have hsum : ∑ θ' : Θ, (μt : Measure Θ).real {θ'} *
        π.errorProbAt P.oracle P.target θ' ≤ 0 := by
      rwa [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob] at hπ'
    have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg (hμt_pos θ').le
      (π.errorProbAt_nonneg P.oracle P.target θ')) (mem_univ θ)).trans hsum
    by_contra hgt
    push Not at hgt
    linarith [mul_pos (hμt_pos θ) hgt]
  have hPD_feas0 : (PD.feasible 0).Nonempty := hPD_feas0_eq ▸ hfeas0
  have hPD_ge : (1 - t) * P.exp 0 ≤ PD.exp 0 := by
    have : Nonempty (PD.feasible 0) := Set.Nonempty.to_subtype hPD_feas0
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    have hπR : π ∈ P.feasible 0 := hPD_feas0_eq ▸ hπ
    have hcost_ge : (1 - t) * π.expectedCost P.oracle μ₀ ≤ π.expectedCost P.oracle μt := by
      simp_rw [ClassicalAlg.expectedCost_eq_integral]
      rw [integral_fintype_prob, integral_fintype_prob, mul_sum]
      refine sum_le_sum fun θ _ ↦ ?_
      rw [hμt_real]
      have hc_nn := π.expectedCostAt_nonneg P.oracle θ
      have hu_nn : 0 ≤ t * (uniformProb Θ : Measure Θ).real {θ} *
          π.expectedCostAt P.oracle θ :=
        mul_nonneg (mul_nonneg ht0.le measureReal_nonneg) hc_nn
      linarith
    have hinf_le : P.exp 0 ≤ π.expectedCost P.oracle μ₀ := by
      rw [hdualC, ← hμ₀_eq]
      exact ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨π, hπR⟩ : P.feasible 0)
    exact (mul_le_mul_of_nonneg_left hinf_le (by linarith)).trans hcost_ge
  have hQD_le_QR : (QDistProblem.ofClassical PD).exp 0 ≤ (QRandProblem.ofClassical P).exp 0 := by
    have hqPD : ((QDistProblem.ofClassical PD).feasible 0).Nonempty := by
      obtain ⟨σ, hσ⟩ := hPD_feas0
      have hσ' : σ.distErrorProb PD.oracle PD.target PD.dist ≤ 0 := hσ
      exact ⟨QuantumAlg.ofClassicalAlg σ, by
        change (QuantumAlg.ofClassicalAlg σ).distErrorProb _ _ _ ≤ 0
        simpa using hσ'⟩
    have : Nonempty ((QDistProblem.ofClassical PD).feasible 0) := Set.Nonempty.to_subtype hqPD
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    have hπD : π ∈ (QDistProblem.ofClassical PD).feasible 0 :=
      π.distErrorProb_le_of_forall _ _ μt hπ
    refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨π, hπD⟩ : (QDistProblem.ofClassical PD).feasible 0)).trans ?_
    exact le_ciSup ⟨(π.worstCost : ℝ), by
      rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ ν⟩ μt
  have hQD_eq := exp_ofClassical_zero_eq_qd PD hPD_feas0
  have ht_bound : t * P.exp 0 ≤ η / 2 := by
    have hp1 : 0 < P.exp 0 + 1 := by linarith [P.exp_nonneg 0]
    have htle : t ≤ η / (2 * (P.exp 0 + 1)) := min_le_right _ _
    calc t * P.exp 0 ≤ t * (P.exp 0 + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ ≤ (η / (2 * (P.exp 0 + 1))) * (P.exp 0 + 1) := mul_le_mul_of_nonneg_right htle hp1.le
      _ = η / 2 := by field_simp [hp1.ne']
  linarith [hQD_le_QR, hQD_eq, hPD_ge, ht_bound]

end Papers.arxiv_2408_15570
