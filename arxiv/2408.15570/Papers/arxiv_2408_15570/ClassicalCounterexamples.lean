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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Stochastic-Oracle Counterexamples to Literal Zero-Error Thresholds

Zero-`sorry` stochastic-oracle counterexamples `not_lem_conti_0_cd_stochastic`
(`Proof_continuity.tex:44–53`), `not_lem_conti_0_cr_stochastic` (`Proof_continuity.tex:116–126`),
and the parameterized `m`-bit noisy-reveal family `noisyRevealRandProblem` /
`noisyRevealDistProblem` (`noisyReveal_specs`) used to refute problem-independent `ε` thresholds in
`Thm_direct_sum_expec_0` (`Results.tex:127–144`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-- Finite index type `DFin k ≃ Fin k` equipped with its canonical Euclidean-induced discrete
`MetricSpace` and `BorelSpace` (so `DFin k` and `Fin m → DFin k` are compact metric Borel
parameter spaces). -/
@[ext]
structure DFin (k : ℕ) where
  /-- Underlying `Fin k` coordinate. -/
  ofDFin : Fin k
  deriving DecidableEq

/-- Canonical equivalence `DFin k ≃ Fin k`. -/
@[expose] def DFin.equivFin (k : ℕ) : DFin k ≃ Fin k where
  toFun := DFin.ofDFin
  invFun := DFin.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp] theorem DFin.equivFin_apply (k : ℕ) (x : DFin k) :
    DFin.equivFin k x = x.ofDFin := rfl

@[simp] theorem DFin.equivFin_symm_apply (k : ℕ) (i : Fin k) :
    (DFin.equivFin k).symm i = DFin.mk i := rfl

instance instFintypeDFin (k : ℕ) : Fintype (DFin k) :=
  Fintype.ofEquiv (Fin k) (DFin.equivFin k).symm

@[simp] theorem card_dFin (k : ℕ) : Fintype.card (DFin k) = k := by
  simpa using Fintype.card_congr (DFin.equivFin k)

instance instNonemptyDFin (k : ℕ) [NeZero k] : Nonempty (DFin k) := ⟨⟨0⟩⟩

noncomputable instance instMetricSpaceDFin (k : ℕ) : MetricSpace (DFin k) :=
  MetricSpace.induced (fun x : DFin k ↦ (x.ofDFin.val : ℝ))
    (fun _ _ h ↦ DFin.ext (Fin.ext (Nat.cast_injective h))) inferInstance

noncomputable instance instMeasurableSpaceDFin (k : ℕ) : MeasurableSpace (DFin k) := borel (DFin k)

instance instBorelSpaceDFin (k : ℕ) : BorelSpace (DFin k) := ⟨rfl⟩

/-- Counterexample oracle on `Fin 3`: query `none` reveals `θ` with probability `99 / 100` and each
incorrect `θ' ≠ θ` with probability `1 / 200`, while `some j` deterministically tests `θ = j`. -/
noncomputable def fin3NoisyOracle : ClassicalOracle (DFin 3) (Option (DFin 3)) (Fin 3) where
  prob θ q y :=
    match q with
    | none => if y = θ.ofDFin then 99 / 100 else 1 / 200
    | some j => if j = θ then (if y = 0 then 1 else 0) else (if y = 1 then 1 else 0)
  prob_nonneg θ q y := by
    cases q with
    | none => dsimp only; split_ifs <;> norm_num
    | some j => dsimp only; by_cases h : j =
      θ <;> simp only [h, ↓reduceIte] <;> split_ifs <;> norm_num
  sum_prob θ q := by
    cases q with
    | none =>
      rcases θ with ⟨θ⟩
      fin_cases θ <;> simp [Fin.sum_univ_three] <;> norm_num
    | some j =>
      by_cases h : j = θ <;> simp [h]
  continuous_prob _ _ := continuous_of_discreteTopology

/-- Counterexample `DistProblem` on `Fin 3` with uniform prior (`μ_min = 1 / 3`) and
`fin3NoisyOracle` refuting the literal stochastic `Lem_conti_0_CD` bound. -/
noncomputable def fin3NoisyDistProblem : DistProblem (DFin 3) (Option (DFin 3)) (Fin 3) 1 where
  target θ := {EuclideanSpace.single 0 (θ.ofDFin.val : ℝ)}
  measurableSet_target := by
    have heq : {p : DFin 3 × EuclideanSpace ℝ (Fin 1) |
        p.2 ∈ ({EuclideanSpace.single 0 (p.1.ofDFin.val : ℝ)} : Set _)} =
        ⋃ θ : DFin 3, ({θ} : Set (DFin 3)) ×ˢ
          ({EuclideanSpace.single 0 (θ.ofDFin.val : ℝ)} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext ⟨θ, v⟩; simp [eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun θ ↦
      (measurableSet_singleton θ).prod (measurableSet_singleton _)
  oracle := fin3NoisyOracle
  dist := uniformProb (DFin 3)
  feasible_pos ε hε := by
    let t₀ : OracleTree (Option (DFin 3)) (Fin 3) (EuclideanSpace ℝ (Fin 1)) :=
      .query (some ⟨0⟩) fun y₀ ↦
        if y₀ = 0 then .leaf (EuclideanSpace.single 0 (0 : ℝ))
        else .query (some ⟨1⟩) fun y₁ ↦
          if y₁ = 0 then .leaf (EuclideanSpace.single 0 (1 : ℝ))
          else .leaf (EuclideanSpace.single 0 (2 : ℝ))
    refine ⟨ClassicalAlg.ofTree t₀, ?_⟩
    have herr : ∀ θ : DFin 3,
        t₀.errorProb fin3NoisyOracle
          (fun θ' : DFin 3 ↦ ({EuclideanSpace.single 0 (θ'.ofDFin.val : ℝ)} : Set _)) θ = 0 := by
      intro θ
      classical
      cases θ with | mk i =>
        fin_cases i <;>
          simp [t₀, OracleTree.errorProb_leaf, fin3NoisyOracle]
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
    simp [herr, hε.le]

/-- **Counterexample to literal `Lem_conti_0_CD` for stochastic classical oracles**
(`Proof_continuity.tex:44–53`, `arXiv:2408.15570v1`): `fin3NoisyDistProblem` satisfies all standing
hypotheses (`|Θ| = 3`, non-trivial uniform prior with `μ_min = 1 / 3`, `[P_D, 0] ≠ ∅`), and at
`α = 0`, `ε = 1 / 100` obeys `0 < ε`, `√ε = 1 / 10 < 1 / 3 = μ_min`, yet
`D̄([P_D, 0]) = 5 / 3 > 7 / 6 ≥ D̄([P_D, ε]) + √ε · D̄([P_D, α / √ε])`. -/
theorem not_lem_conti_0_cd_stochastic :
    let P := fin3NoisyDistProblem
    let α : ℝ := 0
    let ε : ℝ := 1 / 100
    IsNontrivialDist P.dist ∧ (P.feasible 0).Nonempty ∧
      0 ≤ α ∧ 0 < ε ∧ Real.sqrt ε < minSupportProb P.dist ∧
      P.exp 0 = 5 / 3 ∧ P.exp ε ≤ 1 ∧
      ¬(P.exp α ≤ P.exp ε + Real.sqrt ε * P.exp (α / Real.sqrt ε)) := by
  dsimp only
  let P := fin3NoisyDistProblem
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmin : minSupportProb P.dist = 1 / 3 := by
    change minSupportProb (uniformProb (DFin 3)) = 1 / 3
    refine le_antisymm ?_ ?_
    · have h0 : 0 < (uniformProb (DFin 3) : Measure (DFin 3)).real {(⟨0⟩ : DFin 3)} := by
        rw [uniformProb_real_singleton]; norm_num
      exact (minSupportProb_le (uniformProb (DFin 3)) h0).trans_eq (by
        rw [uniformProb_real_singleton]; norm_num)
    · refine le_minSupportProb _ fun θ _ ↦ ?_; rw [uniformProb_real_singleton]; norm_num
  have hnontriv : IsNontrivialDist P.dist := fun θ ↦ by
    change (uniformProb (DFin 3) : Measure (DFin 3)).real {θ} < 1
    rw [uniformProb_real_singleton]; norm_num
  let t₀ : OracleTree (Option (DFin 3)) (Fin 3) (EuclideanSpace ℝ (Fin 1)) :=
    .query (some ⟨0⟩) fun y₀ ↦
      if y₀ = 0 then .leaf (EuclideanSpace.single 0 (0 : ℝ))
      else .query (some ⟨1⟩) fun y₁ ↦
        if y₁ = 0 then .leaf (EuclideanSpace.single 0 (1 : ℝ))
        else .leaf (EuclideanSpace.single 0 (2 : ℝ))
  have ht₀_err : ∀ θ : DFin 3, t₀.errorProb P.oracle P.target θ = 0 := fun θ ↦ by
    classical
    cases θ with | mk i => fin_cases i <;>
      simp [t₀, P, fin3NoisyDistProblem, OracleTree.errorProb_leaf,
        fin3NoisyOracle]
  have hπ₀_feas : ClassicalAlg.ofTree t₀ ∈ P.feasible 0 := by
    change (ClassicalAlg.ofTree t₀).distErrorProb P.oracle P.target P.dist ≤ 0
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
    simp [ht₀_err]
  have hexp0_le : P.exp 0 ≤ 5 / 3 := by
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.ofTree t₀, hπ₀_feas⟩ : P.feasible 0)).trans_eq ?_
    rw [ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob]
    simp only [expectedCostAt_ofTree, P, fin3NoisyDistProblem, uniformProb_real_singleton,
      card_dFin]
    rw [← Equiv.sum_comp (DFin.equivFin 3).symm]
    simp [Fin.sum_univ_three, t₀, fin3NoisyOracle]
    norm_num
  have hdisj : ∀ θ₁ θ₂ : DFin 3, θ₁ ≠ θ₂ →
      ∀ o : EuclideanSpace ℝ (Fin 1), ¬(o ∈ P.target θ₁ ∧ o ∈ P.target θ₂) := by
    rintro θ₁ θ₂ hne o ⟨h1, h2⟩
    simp only [P, fin3NoisyDistProblem, Set.mem_singleton_iff] at h1 h2
    have hval : (θ₁.ofDFin.val : ℝ) = (θ₂.ofDFin.val : ℝ) := by
      have h0 := congrFun (congrArg WithLp.ofLp (h1.symm.trans h2)) 0
      change (Pi.single (0 : Fin 1) (θ₁.ofDFin.val : ℝ) : Fin 1 → ℝ) 0 =
        (Pi.single (0 : Fin 1) (θ₂.ofDFin.val : ℝ) : Fin 1 → ℝ) 0 at h0
      simpa using h0
    exact hne (DFin.ext (Fin.ext (Nat.cast_injective hval)))
  have h2_lb : ∀ (t : OracleTree (Option (DFin 3)) (Fin 3) (EuclideanSpace ℝ (Fin 1)))
      {θ₁ θ₂ : DFin 3}, θ₁ ≠ θ₂ →
      t.errorProb P.oracle P.target θ₁ = 0 → t.errorProb P.oracle P.target θ₂ = 0 →
      1 ≤ t.expectedCost P.oracle θ₁ := fun t θ₁ θ₂ hne h1 h2 ↦ by
    cases t with
    | leaf o =>
      classical
      rw [OracleTree.errorProb_leaf] at h1 h2
      have hm1 : o ∈ P.target θ₁ := by by_contra hn; simp [hn] at h1
      have hm2 : o ∈ P.target θ₂ := by by_contra hn; simp [hn] at h2
      exact (hdisj θ₁ θ₂ hne o ⟨hm1, hm2⟩).elim
    | query q next =>
      simp only [OracleTree.expectedCost_query, le_add_iff_nonneg_right]
      exact sum_nonneg fun y _ ↦ mul_nonneg (P.oracle.prob_nonneg _ _ _)
        ((next y).expectedCost_nonneg _ _)
  have h3_lb : ∀ t : OracleTree (Option (DFin 3)) (Fin 3) (EuclideanSpace ℝ (Fin 1)),
      (∀ θ : DFin 3, t.errorProb P.oracle P.target θ = 0) →
      5 ≤ ∑ θ : DFin 3, t.expectedCost P.oracle θ := fun t ↦ by
    induction t with
    | leaf o =>
      intro herr
      have hcontra := h2_lb (.leaf o) (by decide : (⟨0⟩ : DFin 3) ≠ ⟨1⟩) (herr ⟨0⟩) (herr ⟨1⟩)
      simp only [OracleTree.expectedCost_leaf] at hcontra
      linarith
    | query q next _ =>
      intro herr
      have hsub_zero : ∀ θ y, 0 < P.oracle.prob θ q y →
          (next y).errorProb P.oracle P.target θ = 0 := fun θ y hp ↦ by
        have hsum : ∑ z, P.oracle.prob θ q z * (next z).errorProb P.oracle P.target θ = 0 := herr θ
        have hterm := (single_le_sum (fun z _ ↦ mul_nonneg (P.oracle.prob_nonneg _ _ _)
          ((next z).errorProb_nonneg _ _ _)) (mem_univ y)).trans_eq hsum
        by_contra hne
        linarith [mul_pos hp (lt_of_le_of_ne ((next y).errorProb_nonneg _ _ _) (Ne.symm hne))]
      cases q with
      | none =>
        have hge2 : ∀ θ : DFin 3, 2 ≤ (OracleTree.query none next).expectedCost P.oracle θ :=
          fun θ ↦ by
            have hall_y : ∀ y : Fin 3, 1 ≤ (next y).expectedCost P.oracle θ := fun y ↦ by
              have hpos : ∀ θ' : DFin 3, 0 < P.oracle.prob θ' none y := fun θ' ↦ by
                change 0 < fin3NoisyOracle.prob θ' none y
                simp only [fin3NoisyOracle]; split_ifs <;> norm_num
              obtain ⟨θ', hne⟩ : ∃ θ' : DFin 3, θ ≠ θ' := by
                rcases θ with ⟨i⟩
                fin_cases i
                · exact ⟨⟨1⟩, by decide⟩
                · exact ⟨⟨0⟩, by decide⟩
                · exact ⟨⟨0⟩, by decide⟩
              exact h2_lb (next y) hne (hsub_zero θ y (hpos θ)) (hsub_zero θ' y (hpos θ'))
            calc (2 : ℝ) = 1 + ∑ y : Fin 3, P.oracle.prob θ none y * 1 := by
                  simp [mul_one, P.oracle.sum_prob]; norm_num
              _ ≤ 1 + ∑ y : Fin 3, P.oracle.prob θ none y * (next y).expectedCost P.oracle θ :=
                  add_le_add_right (sum_le_sum fun y _ ↦
                    mul_le_mul_of_nonneg_left (hall_y y) (P.oracle.prob_nonneg _ _ _)) 1
        have hsum3 : ∑ θ : DFin 3, (OracleTree.query none next).expectedCost P.oracle θ =
          ∑ i : Fin 3, (OracleTree.query none next).expectedCost P.oracle ⟨i⟩ :=
            (Equiv.sum_comp (DFin.equivFin 3).symm _).symm
        rw [hsum3, Fin.sum_univ_three]
        linarith [hge2 ⟨0⟩, hge2 ⟨1⟩, hge2 ⟨2⟩]
      | some j =>
        have hj1 : 1 ≤ (OracleTree.query (some j) next).expectedCost P.oracle j := by
          simp only [OracleTree.expectedCost_query, le_add_iff_nonneg_right]
          exact sum_nonneg fun y _ ↦ mul_nonneg (P.oracle.prob_nonneg _ _ _)
            ((next y).expectedCost_nonneg _ _)
        have hne2 : ∀ θ₁ θ₂ : DFin 3, θ₁ ≠ j → θ₂ ≠ j → θ₁ ≠ θ₂ →
            2 ≤ (OracleTree.query (some j) next).expectedCost P.oracle θ₁ := by
          intro θ₁ θ₂ h1j h2j h12
          have hp1 : P.oracle.prob θ₁ (some j) 1 = 1 := by
            simp [P, fin3NoisyDistProblem, fin3NoisyOracle, Ne.symm h1j]
          have hp2 : P.oracle.prob θ₂ (some j) 1 = 1 := by
            simp [P, fin3NoisyDistProblem, fin3NoisyOracle, Ne.symm h2j]
          have hlb := h2_lb (next 1) h12
            (hsub_zero θ₁ 1 (by linarith)) (hsub_zero θ₂ 1 (by linarith))
          have hterm : P.oracle.prob θ₁ (some j) (1 : Fin 3) *
              (next 1).expectedCost P.oracle θ₁ ≤
              ∑ y : Fin 3, P.oracle.prob θ₁ (some j) y * (next y).expectedCost P.oracle θ₁ :=
            single_le_sum (f := fun y : Fin 3 ↦
              P.oracle.prob θ₁ (some j) y * (next y).expectedCost P.oracle θ₁)
              (fun y _ ↦ mul_nonneg (P.oracle.prob_nonneg _ _ _)
                ((next y).expectedCost_nonneg _ _)) (mem_univ (1 : Fin 3))
          simp only [OracleTree.expectedCost_query]
          rw [hp1, one_mul] at hterm
          linarith
        have hsum3 : ∑ θ : DFin 3, (OracleTree.query (some j) next).expectedCost P.oracle θ =
          ∑ i : Fin 3, (OracleTree.query (some j) next).expectedCost P.oracle ⟨i⟩ :=
            (Equiv.sum_comp (DFin.equivFin 3).symm _).symm
        rw [hsum3, Fin.sum_univ_three]
        have hne2' : ∀ a b : Fin 3, (⟨a⟩ : DFin 3) ≠ j → (⟨b⟩ : DFin 3) ≠ j → a ≠ b →
            2 ≤ (OracleTree.query (some j) next).expectedCost P.oracle ⟨a⟩ :=
          fun a b h1 h2 hab ↦ hne2 ⟨a⟩ ⟨b⟩ h1 h2 (fun hc ↦ hab (congrArg DFin.ofDFin hc))
        rcases j with ⟨j⟩
        rcases j with ⟨jv, hjv⟩
        have hcases : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · have hj0 : (⟨0, hjv⟩ : Fin 3) = 0 := rfl
          rw [hj0] at hj1 hne2' ⊢
          linarith [hj1, hne2' 1 2 (by decide) (by decide) (by decide),
            hne2' 2 1 (by decide) (by decide) (by decide)]
        · have hj1' : (⟨1, hjv⟩ : Fin 3) = 1 := rfl
          rw [hj1'] at hj1 hne2' ⊢
          linarith [hj1, hne2' 0 2 (by decide) (by decide) (by decide),
            hne2' 2 0 (by decide) (by decide) (by decide)]
        · have hj2 : (⟨2, hjv⟩ : Fin 3) = 2 := rfl
          rw [hj2] at hj1 hne2' ⊢
          linarith [hj1, hne2' 0 1 (by decide) (by decide) (by decide),
            hne2' 1 0 (by decide) (by decide) (by decide)]
  have hexp0_ge : 5 / 3 ≤ P.exp 0 := by
    have : Nonempty (P.feasible 0) := ⟨⟨ClassicalAlg.ofTree t₀, hπ₀_feas⟩⟩
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    let errSum : π.Seed → ℝ := fun r ↦
      ∑ θ : DFin 3, (P.dist : Measure (DFin 3)).real {θ} *
        (π.tree r).errorProb P.oracle P.target θ
    have he_int : Integrable errSum (π.law : Measure π.Seed) :=
      integrable_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _
    have he_int0 : ∫ r, errSum r ∂(π.law : Measure π.Seed) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun r ↦ sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ _))
      dsimp only [errSum]
      rw [integral_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ).const_mul _]
      have : (∑ θ : DFin 3, ∫ r, (P.dist : Measure (DFin 3)).real {θ} *
          (π.tree r).errorProb P.oracle P.target θ ∂(π.law : Measure π.Seed)) =
          π.distErrorProb P.oracle P.target P.dist := by
        rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
        exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
      rwa [this]
    have hae : errSum =ᵐ[(π.law : Measure π.Seed)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun r ↦ sum_nonneg fun θ _ ↦
          mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ _)) he_int).mp he_int0
    have hae_cost : ∀ᵐ r ∂(π.law : Measure π.Seed),
        (5 / 3 : ℝ) ≤ ∑ θ : DFin 3, (P.dist : Measure (DFin 3)).real {θ} *
          (π.tree r).expectedCost P.oracle θ := by
      filter_upwards [hae] with r hr
      have herr_r : ∀ θ : DFin 3, (π.tree r).errorProb P.oracle P.target θ = 0 := fun θ ↦ by
        have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
          ((π.tree r).errorProb_nonneg _ _ _)) (mem_univ θ)).trans_eq hr
        have hp : (P.dist : Measure (DFin 3)).real {θ} = 1 / 3 := by
          change (uniformProb (DFin 3) : Measure (DFin 3)).real {θ} = 1 / 3
          rw [uniformProb_real_singleton]; norm_num
        have h0r : (0 : π.Seed → ℝ) r = 0 := rfl
        rw [hp, h0r] at hterm
        exact le_antisymm (by linarith) ((π.tree r).errorProb_nonneg _ _ _)
      have h5 := h3_lb (π.tree r) herr_r
      have hcost_eq : ∑ θ : DFin 3, (P.dist : Measure (DFin 3)).real {θ} *
          (π.tree r).expectedCost P.oracle θ =
          (1 / 3 : ℝ) * ∑ θ : DFin 3, (π.tree r).expectedCost P.oracle θ := by
        rw [mul_sum]
        refine sum_congr rfl fun θ _ ↦ ?_
        change (uniformProb (DFin 3) : Measure (DFin 3)).real {θ} * _ = _
        rw [uniformProb_real_singleton]; norm_num
      rw [hcost_eq]; linarith
    have hint_c : ∀ θ : DFin 3, Integrable (fun r ↦ (π.tree r).expectedCost P.oracle θ)
        (π.law : Measure π.Seed) := fun θ ↦ by
      classical
      have heq : (fun r ↦ (π.tree r).expectedCost P.oracle θ) = fun r ↦
          ∑ s ∈ OracleTree.skeletonsLe π.bound,
            ({r' | (π.tree r').skeleton = s}).indicator (fun _ ↦ s.expectedCost P.oracle θ) r := by
        ext r
        rw [Finset.sum_eq_single (π.tree r).skeleton]
        · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]),
          OracleTree.expectedCost_skeleton]
        · intro s _ hs; exact Set.indicator_of_notMem (Ne.symm hs) _
        · intro hn
          exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
      rw [heq]
      exact integrable_finsetSum _ fun s _ ↦
        (integrable_const _).indicator (π.measurableSet_skeleton s)
    calc (5 / 3 : ℝ)
        = ∫ _r, (5 / 3 : ℝ) ∂(π.law : Measure π.Seed) := by simp
      _ ≤ ∫ r, (∑ θ : DFin 3, (P.dist : Measure (DFin 3)).real {θ} *
            (π.tree r).expectedCost P.oracle θ) ∂(π.law : Measure π.Seed) :=
          integral_mono_ae (integrable_const _)
            (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _) hae_cost
      _ = π.expectedCost P.oracle P.dist := by
          rw [integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _,
            ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob]
          exact sum_congr rfl fun θ _ ↦ by
            rw [integral_const_mul, π.integral_expectedCost_eq]
  have hexp0 : P.exp 0 = 5 / 3 := le_antisymm hexp0_le hexp0_ge
  let t₁ : OracleTree (Option (DFin 3)) (Fin 3) (EuclideanSpace ℝ (Fin 1)) :=
    .query none fun y ↦ .leaf (EuclideanSpace.single 0 (y.val : ℝ))
  have hπ₁_feas : ClassicalAlg.ofTree t₁ ∈ P.feasible (1 / 100) := by
    change (ClassicalAlg.ofTree t₁).distErrorProb P.oracle P.target P.dist ≤ 1 / 100
    rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
    have herr : ∀ θ : DFin 3,
        (ClassicalAlg.ofTree t₁).errorProbAt P.oracle P.target θ = 1 / 100 := fun θ ↦ by
      classical
      rw [errorProbAt_ofTree]
      change ∑ y : Fin 3, P.oracle.prob θ none y *
        (OracleTree.leaf (EuclideanSpace.single 0 (y.val : ℝ))).errorProb P.oracle P.target θ =
        1 / 100
      have hne : ∀ a b : Fin 3,
          EuclideanSpace.single 0 (a.val : ℝ) = (EuclideanSpace.single 0 (b.val : ℝ) :
            EuclideanSpace ℝ (Fin 1)) ↔ a = b := fun a b ↦ by
        refine ⟨fun h ↦ Fin.ext (Nat.cast_injective (R := ℝ) ?_), fun h ↦ by rw [h]⟩
        have h0 := congrFun (congrArg WithLp.ofLp h) 0
        change (Pi.single (0 : Fin 1) (a.val : ℝ) : Fin 1 → ℝ) 0 =
          (Pi.single (0 : Fin 1) (b.val : ℝ) : Fin 1 → ℝ) 0 at h0
        simpa using h0
      simp only [OracleTree.errorProb_leaf, P, fin3NoisyDistProblem, Set.mem_singleton_iff, hne,
        fin3NoisyOracle]
      rcases θ with ⟨i⟩
      fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    calc ∑ x : DFin 3, (P.dist : Measure (DFin 3)).real {x} *
          (ClassicalAlg.ofTree t₁).errorProbAt P.oracle P.target x
        = ∑ x : DFin 3, (P.dist : Measure (DFin 3)).real {x} * (1 / 100) :=
            sum_congr rfl fun x _ ↦ by rw [herr x]
      _ ≤ 1 / 100 := by rw [← sum_mul, sum_measureReal_singleton, one_mul]
  have hexp1_le : P.exp (1 / 100) ≤ 1 := by
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.ofTree t₁, hπ₁_feas⟩ : P.feasible (1 / 100))).trans_eq ?_
    have hc1 : ∀ θ : DFin 3, (ClassicalAlg.ofTree t₁).expectedCostAt P.oracle θ = 1 := fun θ ↦ by
      rw [expectedCostAt_ofTree]
      simp [t₁]
    calc ∫ θ, (ClassicalAlg.ofTree t₁).expectedCostAt P.oracle θ ∂(P.dist : Measure (DFin 3))
        = ∫ _θ, (1 : ℝ) ∂(P.dist : Measure (DFin 3)) :=
            integral_congr_ae (Eventually.of_forall hc1)
      _ = 1 := by simp [integral_const, Measure.real]
  refine ⟨hnontriv, ⟨ClassicalAlg.ofTree t₀, hπ₀_feas⟩, le_rfl, by norm_num, ?_,
    hexp0, hexp1_le, ?_⟩
  · rw [hsqrt, hmin]; norm_num
  · rw [zero_div, hexp0, hsqrt]; linarith

/-- Parameterized `m`-bit noisy-reveal oracle (`m ≥ 1`, `η ∈ (0, 1)`): query `none` returns the
full string `θ : Fin m → DFin 2` with probability `1 - η` and chooses uniformly among the `2^m - 1`
incorrect strings with total probability `η`; query `some i` deterministically returns `θ i`. -/
noncomputable def noisyRevealOracle (m : ℕ) [NeZero m] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ClassicalOracle (Fin m → DFin 2) (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) where
  prob θ q y := by
    classical
    exact match q, y with
      | none, Sum.inl θ' => if θ' = θ then 1 - η else η / ((2 : ℝ) ^ m - 1)
      | none, Sum.inr _ => 0
      | some i, Sum.inr b => if b = (θ i).ofDFin then 1 else 0
      | some _, Sum.inl _ => 0
  prob_nonneg θ q y := by
    classical
    have h2m : (1 : ℝ) < (2 : ℝ) ^ m :=
      one_lt_pow₀ (by norm_num) (NeZero.ne m)
    cases q <;> cases y <;> dsimp only
    · split_ifs
      · linarith
      · exact div_nonneg hη0.le (by linarith)
    · exact le_rfl
    · exact le_rfl
    · split_ifs <;> norm_num
  sum_prob θ q := by
    classical
    cases q with
    | none =>
      rw [Fintype.sum_sum_type]
      simp only [sum_const_zero, add_zero]
      rw [← add_sum_erase univ _ (mem_univ θ)]
      have hcard : ((univ : Finset (Fin m → DFin 2)).erase θ).card = 2 ^ m - 1 := by
        simp [card_erase_of_mem]
      have hrest : ∑ x ∈ univ.erase θ,
          (if x = θ then 1 - η else η / ((2 : ℝ) ^ m - 1)) =
          ((2 ^ m - 1 : ℕ) : ℝ) * (η / ((2 : ℝ) ^ m - 1)) := by
        rw [sum_congr rfl (fun x hx ↦ show (if x = θ then 1 - η else η / ((2 : ℝ) ^ m - 1)) =
          η / ((2 : ℝ) ^ m - 1) by simp [ne_of_mem_erase hx]), sum_const, hcard, nsmul_eq_mul]
      simp only [↓reduceIte, hrest]
      have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (NeZero.ne m)
      rw [Nat.cast_sub hm1]
      push_cast
      rw [mul_div_cancel₀ η (by linarith)]
      ring
    | some i =>
      rw [Fintype.sum_sum_type]
      simp only [sum_const_zero, zero_add]
      rw [Fin.sum_univ_two]
      generalize hb : (θ i).ofDFin = b
      fin_cases b <;> simp
  continuous_prob _ _ := continuous_of_discreteTopology

/-- Embed a Boolean string `θ : Fin m → DFin 2` into `ℝ^m` as its `0/1` indicator vector. -/
noncomputable def boolVecEmbed {m : ℕ} (θ : Fin m → DFin 2) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if (θ i).ofDFin = 1 then (1 : ℝ) else 0

/-- `boolVecEmbed` is injective on `Fin m → DFin 2`. -/
theorem boolVecEmbed_injective (m : ℕ) : Function.Injective (@boolVecEmbed m) := by
  intro θ₁ θ₂ h
  ext i
  have hi : (if (θ₁ i).ofDFin = 1 then (1 : ℝ) else 0) = (if (θ₂ i).ofDFin =
    1 then (1 : ℝ) else 0) :=
    congrFun (congrArg WithLp.ofLp h) i
  rcases h1 : θ₁ i with ⟨b₁⟩
  rcases h2 : θ₂ i with ⟨b₂⟩
  rw [h1, h2] at hi
  fin_cases b₁ <;> fin_cases b₂ <;> simp at hi ⊢

/-- Deterministic `m`-query tree reading all `m` bits of `θ : Fin m → DFin 2` via `some i`. -/
noncomputable def readAllBitsTree (m : ℕ) :
    ∀ (_k : ℕ), (Fin m → DFin 2) →
      OracleTree (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) (EuclideanSpace ℝ (Fin m))
  | 0, acc => .leaf (boolVecEmbed acc)
  | k + 1, acc =>
      if hk : k < m then
        .query (some ⟨k, hk⟩) fun y ↦
          let b := match y with | Sum.inr b => b | Sum.inl _ => 0
          readAllBitsTree m k (Function.update acc ⟨k, hk⟩ ⟨b⟩)
      else readAllBitsTree m k acc

private theorem readAllBitsTree_spec (m : ℕ) [NeZero m] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let N := noisyRevealOracle m hη0 hη1
    let F : (Fin m → DFin 2) → Set (EuclideanSpace ℝ (Fin m)) := fun θ ↦ {boolVecEmbed θ}
    ∀ (k : ℕ), k ≤ m → ∀ (θ acc : Fin m → DFin 2),
      (∀ i : Fin m, k ≤ i.1 → acc i = θ i) →
      (readAllBitsTree m k acc).errorProb N F θ = 0 ∧
        (readAllBitsTree m k acc).expectedCost N θ = k := by
  classical
  intro N F k
  induction k with
  | zero =>
    intro _ θ acc hacc
    have heq : acc = θ := funext fun i ↦ hacc i (Nat.zero_le _)
    subst heq
    simp [readAllBitsTree, OracleTree.errorProb_leaf, F]
  | succ k ih =>
    intro hkm θ acc hacc
    have hk : k < m := Nat.lt_of_succ_le hkm
    have hacc' : ∀ i : Fin m, k ≤ i.1 →
        Function.update acc ⟨k, hk⟩ ⟨(θ ⟨k, hk⟩).ofDFin⟩ i = θ i := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with heq | hlt
      · have : i = ⟨k, hk⟩ := Fin.ext heq.symm
        subst this; simp
      · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ hlt.ne' (congrArg Fin.val h)
        rw [Function.update_of_ne hne]
        exact hacc i (Nat.succ_le_of_lt hlt)
    obtain ⟨he, hc⟩ := ih hk.le θ _ hacc'
    have hprob_eq : ∀ g : ((Fin m → DFin 2) ⊕ Fin 2) → ℝ,
        ∑ y, N.prob θ (some ⟨k, hk⟩) y * g y = g (Sum.inr (θ ⟨k, hk⟩).ofDFin) := fun g ↦ by
      rw [Fintype.sum_sum_type]
      have h1 : ∑ x : Fin m → DFin 2, N.prob θ (some ⟨k, hk⟩) (Sum.inl x) * g (Sum.inl x) = 0 :=
        sum_eq_zero fun x _ ↦ by simp [N, noisyRevealOracle]
      rw [h1, zero_add, Fin.sum_univ_two]
      generalize hb : (θ ⟨k, hk⟩).ofDFin = b
      fin_cases b <;> simp [N, noisyRevealOracle, hb]
    simp only [readAllBitsTree, hk, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · change ∑ y, N.prob θ (some ⟨k, hk⟩) y * _ = 0
      rw [hprob_eq]; exact he
    · simp only [OracleTree.expectedCost_query]
      rw [hprob_eq, hc]; push_cast; ring

/-- Sensitivity lower bound for `noisyRevealOracle m`: every zero-error tree makes at least `m`
expected queries on *every* `θ : Fin m → DFin 2`. -/
theorem noisyRevealOracle_zero_error_cost_ge (m : ℕ) [NeZero m] {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (t : OracleTree (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) (EuclideanSpace ℝ (Fin m)))
    (herr : ∀ θ : Fin m → DFin 2,
      t.errorProb (noisyRevealOracle m hη0 hη1) (fun θ' ↦ {boolVecEmbed θ'}) θ = 0)
    (θ : Fin m → DFin 2) :
    (m : ℝ) ≤ t.expectedCost (noisyRevealOracle m hη0 hη1) θ := by
  classical
  let N := noisyRevealOracle m hη0 hη1
  let F : (Fin m → DFin 2) → Set (EuclideanSpace ℝ (Fin m)) := fun θ' ↦ {boolVecEmbed θ'}
  have hmain : ∀ (u : OracleTree (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2)
      (EuclideanSpace ℝ (Fin m))) (Q : Finset (Fin m)),
      (∀ θ', (∀ i ∈ Q, θ' i = θ i) → u.errorProb N F θ' = 0) →
      (m : ℝ) - (Q.card : ℝ) ≤ u.expectedCost N θ := fun u ↦ by
    induction u with
    | leaf o =>
      intro Q hQ
      have hcard_eq : Q.card = m := by
        by_contra hne
        have hlt : Q.card < (univ : Finset (Fin m)).card := by
          have hle : Q.card ≤ m := by simpa using card_le_univ Q
          simp; omega
        obtain ⟨j, _, hjQ⟩ := exists_mem_notMem_of_card_lt_card hlt
        let θ' := Function.update θ j ⟨1 - (θ j).ofDFin⟩
        have he1 := hQ θ fun _ _ ↦ rfl
        have he2 := hQ θ' fun i hi ↦ Function.update_of_ne (fun h : i =
          j ↦ hjQ (h ▸ hi)) ⟨1 - (θ j).ofDFin⟩ θ
        rw [OracleTree.errorProb_leaf] at he1 he2
        have hm1 : o = boolVecEmbed θ := by
          by_contra hn; simp [F, hn] at he1
        have hm2 : o = boolVecEmbed θ' := by
          by_contra hn; simp [F, hn] at he2
        have heq := boolVecEmbed_injective m (hm1.symm.trans hm2)
        have := congrFun heq j
        simp only [θ', Function.update_self] at this
        rcases h : θ j with ⟨b⟩
        rw [h] at this
        have hv := congrArg DFin.ofDFin this
        fin_cases b <;> exact absurd hv (by decide)
      simp [hcard_eq]
    | query q next ih =>
      intro Q hQ
      have hsub : ∀ θ' y, (∀ i ∈ Q, θ' i = θ i) → 0 < N.prob θ' q y →
          (next y).errorProb N F θ' = 0 := fun θ' y hag hp ↦ by
        have hsum : ∑ z, N.prob θ' q z * (next z).errorProb N F θ' = 0 := hQ θ' hag
        have hterm := (single_le_sum (fun z _ ↦ mul_nonneg (N.prob_nonneg _ _ _)
          ((next z).errorProb_nonneg _ _ _)) (mem_univ y)).trans_eq hsum
        by_contra hne
        linarith [mul_pos hp (lt_of_le_of_ne ((next y).errorProb_nonneg _ _ _) (Ne.symm hne))]
      cases q with
      | none =>
        have hpos_inl : ∀ θ' θ₀ : Fin m → DFin 2, 0 < N.prob θ' none (Sum.inl θ₀) :=
          fun θ' θ₀ ↦ by
            have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (NeZero.ne m)
            simp only [N, noisyRevealOracle]
            split_ifs
            · linarith
            · exact div_pos hη0 (by linarith)
        have hih_inl : ∀ θ₀ : Fin m → DFin 2,
            (m : ℝ) - (Q.card : ℝ) ≤ (next (Sum.inl θ₀)).expectedCost N θ := fun θ₀ ↦
          ih (Sum.inl θ₀) Q fun θ' hag ↦ hsub θ' (Sum.inl θ₀) hag (hpos_inl θ' θ₀)
        have hsum_inl : ∑ θ₀ : Fin m → DFin 2, N.prob θ none (Sum.inl θ₀) = 1 := by
          have hs := N.sum_prob θ none
          rw [Fintype.sum_sum_type] at hs
          have h0 : ∑ b : Fin 2, N.prob θ none (Sum.inr b) = 0 := by simp [N, noisyRevealOracle]
          linarith
        simp only [OracleTree.expectedCost_query]
        rw [Fintype.sum_sum_type]
        have h0r : ∑ b : Fin 2, N.prob θ none (Sum.inr b) * (next (Sum.inr b)).expectedCost N θ =
            0 := sum_eq_zero fun b _ ↦ by simp [N, noisyRevealOracle]
        rw [h0r, add_zero]
        have hge : (m : ℝ) - (Q.card : ℝ) ≤
            ∑ θ₀, N.prob θ none (Sum.inl θ₀) * (next (Sum.inl θ₀)).expectedCost N θ := by
          calc (m : ℝ) - (Q.card : ℝ)
              = ∑ θ₀, N.prob θ none (Sum.inl θ₀) * ((m : ℝ) - (Q.card : ℝ)) := by
                rw [← sum_mul, hsum_inl, one_mul]
            _ ≤ ∑ θ₀, N.prob θ none (Sum.inl θ₀) * (next (Sum.inl θ₀)).expectedCost N θ :=
                sum_le_sum fun θ₀ _ ↦
                  mul_le_mul_of_nonneg_left (hih_inl θ₀) (N.prob_nonneg _ _ _)
        linarith
      | some i =>
        have hih_i : (m : ℝ) - ((insert i Q).card : ℝ) ≤
            (next (Sum.inr (θ i).ofDFin)).expectedCost N θ := by
          refine ih (Sum.inr (θ i).ofDFin) (insert i Q) fun θ' hag ↦ ?_
          have hθi : θ' i = θ i := hag i (mem_insert_self i Q)
          have hp : 0 < N.prob θ' (some i) (Sum.inr (θ i).ofDFin) := by
            simp [N, noisyRevealOracle, hθi]
          exact hsub θ' (Sum.inr (θ i).ofDFin) (fun j hj ↦ hag j (mem_insert_of_mem hj)) hp
        have hcard_ins : ((insert i Q).card : ℝ) ≤ (Q.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le i Q
        have hterm : (next (Sum.inr (θ i).ofDFin)).expectedCost N θ ≤
            ∑ y, N.prob θ (some i) y * (next y).expectedCost N θ := by
          have hp1 : N.prob θ (some i) (Sum.inr (θ i).ofDFin) = 1 := by simp [N, noisyRevealOracle]
          calc (next (Sum.inr (θ i).ofDFin)).expectedCost N θ
              = N.prob θ (some i) (Sum.inr (θ i).ofDFin) *
                  (next (Sum.inr (θ i).ofDFin)).expectedCost N θ := by rw [hp1, one_mul]
            _ ≤ ∑ y, N.prob θ (some i) y * (next y).expectedCost N θ :=
                single_le_sum (fun y _ ↦ mul_nonneg (N.prob_nonneg θ (some i) y)
                  ((next y).expectedCost_nonneg N θ)) (mem_univ (Sum.inr (θ i).ofDFin))
        simp only [OracleTree.expectedCost_query]
        linarith
  simpa using hmain t ∅ fun θ' _ ↦ herr θ'

/-- Parameterized `m`-bit randomized problem `P_R` with `noisyRevealOracle m hη0 hη1`: has
`[P_R, 0] ≠ ∅`, `R̄([P_R, 0]) = m`, and `R̄([P_R, η]) ≤ 1`. -/
@[expose] noncomputable def noisyRevealRandProblem (m : ℕ) [NeZero m] {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    RandProblem (Fin m → DFin 2) (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) m where
  target θ := {boolVecEmbed θ}
  measurableSet_target := by
    have heq : {p : (Fin m → DFin 2) × EuclideanSpace ℝ (Fin m) |
        p.2 ∈ ({boolVecEmbed p.1} : Set _)} =
        ⋃ θ : Fin m → DFin 2, ({θ} : Set _) ×ˢ ({boolVecEmbed θ} : Set _) := by
      ext ⟨θ, v⟩; simp [eq_comm]
    rw [heq]
    exact MeasurableSet.iUnion fun θ ↦
      (measurableSet_singleton θ).prod (measurableSet_singleton _)
  oracle := noisyRevealOracle m hη0 hη1
  feasible_pos ε hε := by
    let t₀ := readAllBitsTree m m (fun _ ↦ ⟨0⟩)
    refine ⟨ClassicalAlg.ofTree t₀, fun θ ↦ ?_⟩
    have h0 := (readAllBitsTree_spec m hη0 hη1 m le_rfl θ (fun _ ↦ ⟨0⟩)
      fun i hi ↦ absurd i.2 (not_lt.mpr hi)).1
    simp [t₀, h0,
      hε.le]

/-- Parameterized `m`-bit distributional problem `P_D` (uniform prior on `Fin m → DFin 2`). -/
@[expose] noncomputable def noisyRevealDistProblem (m : ℕ) [NeZero m] {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    DistProblem (Fin m → DFin 2) (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) m :=
  (noisyRevealRandProblem m hη0 hη1).toDist (uniformProb (Fin m → DFin 2))

/-- Exact complexity evaluation of `noisyRevealRandProblem` and `noisyRevealDistProblem`:
`[P_R, 0] ≠ ∅`, `[P_D, 0] ≠ ∅`, `IsNontrivialDist uniformProb`, `R̄([P_R, 0]) = D̄([P_D, 0]) = m`,
and single-query bounds `R([P_R, η]) ≤ 1`, `R̄([P_R, η]) ≤ 1`, `D̄([P_D, η]) ≤ 1`. -/
theorem noisyReveal_specs (m : ℕ) [NeZero m] {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let PR := noisyRevealRandProblem m hη0 hη1
    let PD := noisyRevealDistProblem m hη0 hη1
    IsNontrivialDist PD.dist ∧ (PR.feasible 0).Nonempty ∧ (PD.feasible 0).Nonempty ∧
      PR.exp 0 = (m : ℝ) ∧ PD.exp 0 = (m : ℝ) ∧
      PR.exp η ≤ 1 ∧ PD.exp η ≤ 1 ∧ PR.expJoint 1 η ≤ 1 ∧ PD.expJoint 1 η ≤ 1 := by
  classical
  intro PR PD
  have h2m : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (NeZero.ne m)
  have hnontriv : IsNontrivialDist PD.dist := fun θ ↦ by
    change (uniformProb (Fin m → DFin 2) : Measure (Fin m → DFin 2)).real {θ} < 1
    rw [uniformProb_real_singleton, Fintype.card_pi]
    simp only [card_dFin, prod_const, card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    exact (div_lt_one hpos).mpr h2m
  let t₀ := readAllBitsTree m m (fun _ ↦ ⟨0⟩)
  have hπ₀_R : ClassicalAlg.ofTree t₀ ∈ PR.feasible 0 := fun θ ↦ by
    have h0 := (readAllBitsTree_spec m hη0 hη1 m le_rfl θ (fun _ ↦ ⟨0⟩)
      fun i hi ↦ absurd i.2 (not_lt.mpr hi)).1
    simp [PR,
      noisyRevealRandProblem,
      t₀, h0]
  have hπ₀_D : ClassicalAlg.ofTree t₀ ∈ PD.feasible 0 :=
    PR.feasible_subset_dist (uniformProb (Fin m → DFin 2)) 0 hπ₀_R
  have hPR0_le : PR.exp 0 ≤ (m : ℝ) := by
    have : Nonempty (ProbabilityMeasure (Fin m → DFin 2)) := ⟨uniformProb (Fin m → DFin 2)⟩
    refine (ciInf_le ⟨(0 : ℝ), by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.ofTree t₀, hπ₀_R⟩ : PR.feasible 0)).trans ?_
    refine ciSup_le fun μ ↦ ?_
    have hcost : ∀ θ, (ClassicalAlg.ofTree t₀).expectedCostAt PR.oracle θ = (m : ℝ) := fun θ ↦ by
      rw [expectedCostAt_ofTree]
      simpa [t₀, PR,
        noisyRevealRandProblem] using
        (readAllBitsTree_spec m hη0 hη1 m le_rfl θ (fun _ ↦ ⟨0⟩)
          fun i hi ↦ absurd i.2 (not_lt.mpr hi)).2
    calc ∫ θ, (ClassicalAlg.ofTree t₀).expectedCostAt PR.oracle θ
          ∂(μ : Measure (Fin m → DFin 2))
        = ∫ _θ, (m : ℝ) ∂(μ : Measure (Fin m → DFin 2)) :=
            integral_congr_ae (Eventually.of_forall hcost)
      _ ≤ (m : ℝ) := by simp [integral_const, Measure.real]
  have hPD0_le_PR0 : PD.exp 0 ≤ PR.exp 0 := by
    have : Nonempty (PR.feasible 0) := ⟨⟨ClassicalAlg.ofTree t₀, hπ₀_R⟩⟩
    have : Nonempty (ProbabilityMeasure (Fin m → DFin 2)) := ⟨uniformProb (Fin m → DFin 2)⟩
    exact le_ciInf fun ⟨π, hπ⟩ ↦
      (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨π, PR.feasible_subset_dist (uniformProb (Fin m → DFin 2)) 0 hπ⟩ : PD.feasible 0)).trans
        (le_ciSup ⟨(π.worstCost : ℝ), by
          rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (uniformProb (Fin m → DFin 2)))
  have hPD0_ge : (m : ℝ) ≤ PD.exp 0 := by
    have : Nonempty (PD.feasible 0) := ⟨⟨ClassicalAlg.ofTree t₀, hπ₀_D⟩⟩
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    let errSum : π.Seed → ℝ := fun r ↦
      ∑ θ : Fin m → DFin 2, (PD.dist : Measure _).real {θ} *
        (π.tree r).errorProb PD.oracle PD.target θ
    have he_int : Integrable errSum (π.law : Measure π.Seed) :=
      integrable_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed PD.oracle PD.measurableSet_target θ).const_mul _
    have he0 : ∫ r, errSum r ∂(π.law : Measure π.Seed) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun r ↦ sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ _))
      dsimp only [errSum]
      rw [integral_finsetSum _ fun θ _ ↦
        (π.integrable_tree_errorProb_seed PD.oracle PD.measurableSet_target θ).const_mul _]
      have : (∑ θ, ∫ r, (PD.dist : Measure _).real {θ} *
          (π.tree r).errorProb PD.oracle PD.target θ ∂(π.law : Measure π.Seed)) =
          π.distErrorProb PD.oracle PD.target PD.dist := by
        rw [ClassicalAlg.distErrorProb_eq_integral, integral_fintype_prob]
        exact sum_congr rfl fun θ _ ↦ integral_const_mul _ _
      rwa [this]
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r ↦ sum_nonneg fun θ _ ↦
        mul_nonneg measureReal_nonneg ((π.tree r).errorProb_nonneg _ _ _)) he_int).mp he0
    have hae_m : ∀ᵐ r ∂(π.law : Measure π.Seed),
        (m : ℝ) ≤ ∑ θ, (PD.dist : Measure _).real {θ} *
          (π.tree r).expectedCost PD.oracle θ := by
      filter_upwards [hae] with r hr
      have herr_r : ∀ θ, (π.tree r).errorProb PD.oracle PD.target θ = 0 := fun θ ↦ by
        have hterm := (single_le_sum (fun θ' _ ↦ mul_nonneg measureReal_nonneg
          ((π.tree r).errorProb_nonneg _ _ _)) (mem_univ θ)).trans_eq hr
        have hp : 0 < (PD.dist : Measure _).real {θ} := by
          change 0 < (uniformProb (Fin m → DFin 2) : Measure (Fin m → DFin 2)).real {θ}
          rw [uniformProb_real_singleton]
          exact div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)
        by_contra hne
        have h0r : (0 : π.Seed → ℝ) r = 0 := rfl
        rw [h0r] at hterm
        linarith [mul_pos hp (lt_of_le_of_ne ((π.tree r).errorProb_nonneg _ _ _) (Ne.symm hne))]
      calc (m : ℝ) = ∑ θ, (PD.dist : Measure _).real {θ} * (m : ℝ) := by
            rw [← sum_mul, sum_measureReal_singleton, one_mul]
        _ ≤ ∑ θ, (PD.dist : Measure _).real {θ} * (π.tree r).expectedCost PD.oracle θ :=
            sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
              (noisyRevealOracle_zero_error_cost_ge m hη0 hη1 (π.tree r) herr_r θ)
              measureReal_nonneg
    have hint_c : ∀ θ, Integrable (fun r ↦ (π.tree r).expectedCost PD.oracle θ)
        (π.law : Measure π.Seed) := fun θ ↦ by
      have heq : (fun r ↦ (π.tree r).expectedCost PD.oracle θ) = fun r ↦
          ∑ s ∈ OracleTree.skeletonsLe π.bound,
            ({r' | (π.tree r').skeleton = s}).indicator (fun _ ↦ s.expectedCost PD.oracle θ) r := by
        ext r
        rw [Finset.sum_eq_single (π.tree r).skeleton]
        · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]),
          OracleTree.expectedCost_skeleton]
        · intro s _ hs; exact Set.indicator_of_notMem (Ne.symm hs) _
        · intro hn
          exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
      rw [heq]
      exact integrable_finsetSum _ fun s _ ↦
        (integrable_const _).indicator (π.measurableSet_skeleton s)
    calc (m : ℝ) = ∫ _r, (m : ℝ) ∂(π.law : Measure π.Seed) := by simp
      _ ≤ ∫ r, (∑ θ, (PD.dist : Measure _).real {θ} *
            (π.tree r).expectedCost PD.oracle θ) ∂(π.law : Measure π.Seed) :=
          integral_mono_ae (integrable_const _)
            (integrable_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _) hae_m
      _ = π.expectedCost PD.oracle PD.dist := by
          rw [integral_finsetSum _ fun θ _ ↦ (hint_c θ).const_mul _,
            ClassicalAlg.expectedCost_eq_integral, integral_fintype_prob]
          exact sum_congr rfl fun θ _ ↦ by
            rw [integral_const_mul, π.integral_expectedCost_eq]
  have hPR0 : PR.exp 0 = (m : ℝ) := le_antisymm hPR0_le (hPD0_ge.trans hPD0_le_PR0)
  have hPD0 : PD.exp 0 = (m : ℝ) := le_antisymm (hPD0_le_PR0.trans hPR0_le) hPD0_ge
  let t₁ : OracleTree (Option (Fin m)) ((Fin m → DFin 2) ⊕ Fin 2) (EuclideanSpace ℝ (Fin m)) :=
    .query none fun y ↦
      match y with
      | Sum.inl θ' => .leaf (boolVecEmbed θ')
      | Sum.inr _ => .leaf 0
  have ht₁_err : ∀ θ, t₁.errorProb PR.oracle PR.target θ = η := fun θ ↦ by
    change ∑ y, PR.oracle.prob θ none y * _ = η
    rw [Fintype.sum_sum_type]
    have h0r : ∑ b : Fin 2, PR.oracle.prob θ none (Sum.inr b) *
        (OracleTree.leaf 0).errorProb PR.oracle PR.target θ = 0 :=
      sum_eq_zero fun b _ ↦ by simp [PR, noisyRevealRandProblem, noisyRevealOracle]
    rw [h0r, add_zero, ← add_sum_erase univ _ (mem_univ θ)]
    have hself : PR.oracle.prob θ none (Sum.inl θ) *
        (OracleTree.leaf (boolVecEmbed θ)).errorProb PR.oracle PR.target θ = 0 := by
      rw [OracleTree.errorProb_leaf]; simp [PR, noisyRevealRandProblem]
    rw [hself, zero_add]
    have hother : ∀ θ' ∈ univ.erase θ,
        PR.oracle.prob θ none (Sum.inl θ') *
          (OracleTree.leaf (boolVecEmbed θ')).errorProb PR.oracle PR.target θ =
        η / ((2 : ℝ) ^ m - 1) := fun θ' hθ' ↦ by
      have hne : θ' ≠ θ := ne_of_mem_erase hθ'
      have hne_v : boolVecEmbed θ' ≠ boolVecEmbed θ := fun h ↦ hne (boolVecEmbed_injective m h)
      rw [OracleTree.errorProb_leaf]
      simp [PR, noisyRevealRandProblem, noisyRevealOracle, hne, hne_v]
    rw [sum_congr rfl hother, sum_const, card_erase_of_mem (mem_univ θ), nsmul_eq_mul]
    simp only [card_univ, Fintype.card_pi, card_dFin, prod_const, Fintype.card_fin]
    rw [Nat.cast_sub (Nat.one_le_pow m 2 (by norm_num))]
    push_cast
    exact mul_div_cancel₀ η (by linarith)
  have hπ₁_R : ClassicalAlg.ofTree t₁ ∈ PR.feasible η := fun θ ↦ by
    simp [ht₁_err]
  have hπ₁_cost : ∀ θ, t₁.expectedCost PR.oracle θ = 1 := fun θ ↦ by
    have hleaf0 : ∀ y : (Fin m → DFin 2) ⊕ Fin 2,
        (match y with
          | Sum.inl θ' => (OracleTree.leaf (boolVecEmbed θ') : OracleTree _ _ _)
          | Sum.inr _ => .leaf 0).expectedCost PR.oracle θ = 0 := by
      rintro (θ' | b) <;> rfl
    simp [t₁, hleaf0]
  have hPRη : PR.exp η ≤ 1 := by
    have : Nonempty (ProbabilityMeasure (Fin m → DFin 2)) := ⟨uniformProb (Fin m → DFin 2)⟩
    refine (ciInf_le ⟨(0 : ℝ), by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.ofTree t₁, hπ₁_R⟩ : PR.feasible η)).trans ?_
    refine ciSup_le fun μ ↦ ?_
    rw [ClassicalAlg.expectedCost_eq_integral]
    simp_rw [expectedCostAt_ofTree, hπ₁_cost]
    simp [integral_const, Measure.real]
  have hPDη : PD.exp η ≤ 1 := by
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.ofTree t₁, PR.feasible_subset_dist (uniformProb (Fin m → DFin 2)) η hπ₁_R⟩ :
        PD.feasible η)).trans ?_
    change (ClassicalAlg.ofTree t₁).expectedCost PR.oracle _ ≤ 1
    rw [ClassicalAlg.expectedCost_eq_integral]
    simp_rw [expectedCostAt_ofTree, hπ₁_cost]
    simp [integral_const, Measure.real]
  have hrep_R : (ClassicalAlg.ofTree t₁).repeatN 1 ∈ PR.feasibleJoint 1 η := fun θ ↦ by
    refine ((ClassicalAlg.ofTree t₁).errorProbAt_repeatN_joint_le PR.oracle
      PR.measurableSet_target θ).trans ?_
    simp [ht₁_err]
  have hPRJ : PR.expJoint 1 η ≤ 1 := by
    have : Nonempty (ProbabilityMeasure (Fin m → DFin 2)) := ⟨uniformProb (Fin m → DFin 2)⟩
    refine (ciInf_le ⟨(0 : ℝ), by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨_, hrep_R⟩ : PR.feasibleJoint 1 η)).trans ?_
    refine ciSup_le fun μ ↦ ?_
    rw [(ClassicalAlg.ofTree t₁).expectedCost_repeatN, Finset.univ_unique, Fin.default_eq_zero,
      sum_singleton, ClassicalAlg.expectedCost_eq_integral]
    simp_rw [expectedCostAt_ofTree, hπ₁_cost]
    simp [integral_const, Measure.real]
  have hrep_D : (ClassicalAlg.ofTree t₁).repeatN 1 ∈ PD.feasibleJoint 1 η :=
    (ClassicalAlg.distErrorProb_le_of_forall _ _ _ _ hrep_R)
  have hPDJ : PD.expJoint 1 η ≤ 1 := by
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨_, hrep_D⟩ : PD.feasibleJoint 1 η)).trans ?_
    have hiid : iidProb 1 PD.dist = piProb (fun _ : Fin 1 ↦ PD.dist) :=
      Subtype.ext (by simp [coe_iidProb, coe_piProb])
    rw [hiid, (ClassicalAlg.ofTree t₁).expectedCost_repeatN]
    simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton]
    rw [ClassicalAlg.expectedCost_eq_integral]
    have hc1 : ∀ θ, t₁.expectedCost PD.oracle θ = 1 := hπ₁_cost
    simp_rw [expectedCostAt_ofTree, hc1]
    simp [integral_const, Measure.real]
  exact ⟨hnontriv, ⟨_, hπ₀_R⟩, ⟨_, hπ₀_D⟩, hPR0, hPD0, hPRη, hPDη, hPRJ, hPDJ⟩

/-- **Counterexample to literal `Lem_conti_0_CR` for stochastic classical oracles**
(`Proof_continuity.tex:116–126`, `arXiv:2408.15570v1`): the `3`-bit problem
`noisyRevealRandProblem 3` (`|Θ| = 8`) satisfies `[P_R, 0] ≠ ∅`, and at `δ = 1 / 2 ∈ (0, 1)`,
`ε = 1 / 10000 ∈ (0, (δ / (4 |Θ|))^2)` obeys `(1 - δ) · R̄([P_R, 0]) = 3 / 2 > 1 ≥ R̄([P_R, ε])`. -/
theorem not_lem_conti_0_cr_stochastic :
    let hη0 : (0 : ℝ) < 1 / 10000 := by norm_num
    let hη1 : (1 / 10000 : ℝ) < 1 := by norm_num
    let P := noisyRevealRandProblem 3 hη0 hη1
    let δ : ℝ := 1 / 2
    let ε : ℝ := 1 / 10000
    (P.feasible 0).Nonempty ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      ε < (δ / (4 * (Fintype.card (Fin 3 → DFin 2) : ℝ))) ^ 2 ∧
      P.exp 0 = 3 ∧ P.exp ε ≤ 1 ∧ ¬((1 - δ) * P.exp 0 ≤ P.exp ε) := by
  dsimp only
  have hη0 : (0 : ℝ) < 1 / 10000 := by norm_num
  have hη1 : (1 / 10000 : ℝ) < 1 := by norm_num
  obtain ⟨_, hfeas0, _, hPR0, _, hPRε, _, _, _⟩ := noisyReveal_specs 3 hη0 hη1
  have hcard : (Fintype.card (Fin 3 → DFin 2) : ℝ) = 8 := by simp [Fintype.card_pi]
  refine ⟨hfeas0, by norm_num, by norm_num, hη0, ?_, by simpa using hPR0, hPRε, ?_⟩
  · rw [hcard]; norm_num
  · rw [hPR0]; norm_num; linarith



end Papers.arxiv_2408_15570
