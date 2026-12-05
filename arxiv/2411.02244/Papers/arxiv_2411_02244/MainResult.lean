module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02244.Defs
public import Papers.arxiv_2411_02244.Estimator
public import Papers.arxiv_2411_02244.Reduction
import CslibFrontier.Foundations.Quantum.Bell
import CslibFrontier.Foundations.Quantum.Measurement
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_02244.PauliInfluence
import Papers.arxiv_2411_02244.RhoInfluence

/-!
# Tolerant Quantum Junta Tester and Main Theorem (`arXiv:2411.02244`, Sections 1.1 & 4.3)

This module formalizes Algorithm 3 (`algorithm:rho junta tester`) and Theorem 1.3
(`theorem:main result`) of `arXiv:2411.02244`, together with concrete `2`-qubit intended-domain
witnesses (`X ⊗ I` and `SWAP`) establishing non-vacuity of both the close and far regimes.

## Main definitions

* `partJuntaDecision`, `tolerantPartJuntaTester`: fixed-partition tolerant quantum `k`-part
  junta tester built on Algorithm 1 and Algorithm 2 with `γ = 1 / 8`.
* `tolerantQuantumJuntaTester`: full non-adaptive tolerant quantum `k`-junta tester
  (`main.tex` Algorithm 3 `algorithm:rho junta tester`, with `l = 24 k²`, `β = ε² / 8`,
  `γ = 1 / 8`, threshold `9 ρ β / 32`, requiring no access to `U†`).
* `pauliX0Unitary`, `swapUnitary`: concrete `2`-qubit witness unitaries (`X ⊗ I` and `SWAP`).

## Main results

* `tolerantPartJuntaTester_run`, `tolerantPartJuntaTester_accept_of_close`,
  `tolerantPartJuntaTester_reject_of_far`: Section 4.3 fixed-partition correctness (`≥ 5 / 6`).
* `tolerantQuantumJuntaTester_isTolerant`, `tolerantQuantumJuntaTester_queries_le`,
  `tolerantQuantumJuntaTester_queries_le_k_ge_two`: completeness, soundness, and query bounds
  of `tolerantQuantumJuntaTester`.
* `theorem_main_result` & `theorem_main_result_k_ge_two` (`main.tex` Theorem
  `theorem:main result`): existence of a non-adaptive tolerant quantum `k`-junta tester without
  `U†` distinguishing `(√ρ / 8) ε`-close from `ε`-far unitaries in
  `O(k (log k + 1) / (ε² ρ (1 - ρ)^k))` queries for all `k ≥ 1` (and
  `O(k log k / (ε² ρ (1 - ρ)^k))` for all `k ≥ 2`).
* `pauliX0Unitary_isCloseToQuantumKJunta`, `swapUnitary_isFarFromQuantumKJunta`: concrete
  non-vacuity witnesses for both branches of Theorem 1.3.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Matrix Cslib.Quantum Cslib.Probability.PMF
open scoped ENNReal Kronecker

/-! ### 1. Fixed-Partition Tolerant Quantum `k`-Part Junta Tester (Section 4.3) -/

/-- Classical decision rule of Algorithm 3 (`main.tex:608-614`): accept (`true`) iff there
exists a subset `S ⊆ [l]` of size `l - k` whose empirical `ρ`-subset influence estimate
satisfies `v_S^ρ ≤ 9 ρ β / 32`. -/
noncomputable def partJuntaDecision (k l m : ℕ) (ρ β : ℝ)
    (samples : Fin m → Finset (Fin l) × Bool) : Bool := by
  classical
  exact decide (∃ S ∈ (Finset.univ : Finset (Fin l)).powersetCard (l - k),
    rhoInfluenceEstimate S samples ≤ 9 * ρ * β / 32)

/-- Characterization of `partJuntaDecision ... = true`. -/
theorem partJuntaDecision_eq_true_iff (k l m : ℕ) (ρ β : ℝ)
    (samples : Fin m → Finset (Fin l) × Bool) :
    partJuntaDecision k l m ρ β samples = true ↔
      ∃ S : Finset (Fin l), S.card = l - k ∧ rhoInfluenceEstimate S samples ≤ 9 * ρ * β / 32 := by
  classical
  simp only [partJuntaDecision, decide_eq_true_eq, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]

/-- Non-adaptive quantum oracle tester for tolerant quantum `k`-part junta testing with respect
to a fixed partition `part : Fin n → Fin l` (`main.tex` Section 4.3). It makes
`m = rhoEstimatorQueries k l ρ β γ` non-adaptive queries to `U` (with no access to `U†`). -/
noncomputable def tolerantPartJuntaTester {n : ℕ} (k l : ℕ) (part : Fin n → Fin l)
    (ρ β γ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : NonAdaptiveUnitaryTester n where
  Seed := Fin (rhoEstimatorQueries k l ρ β γ) → Finset (Fin l)
  fintypeSeed := inferInstance
  decEqSeed := inferInstance
  queries := rhoEstimatorQueries k l ρ β γ
  seedDist := Cslib.Probability.PMF.pi fun _ : Fin (rhoEstimatorQueries k l ρ β γ) =>
    rhoSubsetPMF Finset.univ ρ hρ0 hρ1
  prepState _ _ := Cslib.Quantum.maxEntangled (Fin n → Bool)
  prepState_norm _ _ := Cslib.Quantum.norm_maxEntangled
  measUnitary s i := partialBellUnitary (partUnion part (s i))
  postprocess s out :=
    partJuntaDecision k l (rhoEstimatorQueries k l ρ β γ) ρ β
      (fun i => (s i, influenceEstimatorPost (partUnion part (s i)) (out i)))

/-- Running `tolerantPartJuntaTester` on oracle `U` produces the exact same output distribution
as running Algorithm 1 (`rhoEstimatorPMF`) and applying `partJuntaDecision`. -/
theorem tolerantPartJuntaTester_run {n : ℕ} (k l : ℕ) (part : Fin n → Fin l)
    (ρ β γ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (tolerantPartJuntaTester k l part ρ β γ hρ0 hρ1).run U =
      (rhoEstimatorPMF U part ρ hρ0 hρ1 (rhoEstimatorQueries k l ρ β γ)).map
        (partJuntaDecision k l (rhoEstimatorQueries k l ρ β γ) ρ β) := by
  set m := rhoEstimatorQueries k l ρ β γ
  let A := tolerantPartJuntaTester k l part ρ β γ hρ0 hρ1
  have hqState : ∀ (s : Fin m → Finset (Fin l)) (i : Fin m),
      A.queryState U s i = influenceEstimatorState U (partUnion part (s i)) :=
    fun s i => (NonAdaptiveUnitaryTester.queryState_eq A U s i).trans
      (influenceEstimatorState_eq U (partUnion part (s i))).symm
  rw [NonAdaptiveUnitaryTester.run_eq]
  change (Cslib.Probability.PMF.pi fun _ : Fin m =>
      rhoSubsetPMF Finset.univ ρ hρ0 hρ1).bind (fun s =>
      (Cslib.Probability.PMF.pi fun i : Fin m =>
        Cslib.Quantum.measure (A.queryState U s i) (A.norm_queryState U s i)).map
        (fun out => partJuntaDecision k l m ρ β
          (fun i => (s i, influenceEstimatorPost (partUnion part (s i)) (out i))))) = _
  have hinner : ∀ s : Fin m → Finset (Fin l),
      (Cslib.Probability.PMF.pi fun i : Fin m =>
        Cslib.Quantum.measure (A.queryState U s i) (A.norm_queryState U s i)).map
        (fun out => partJuntaDecision k l m ρ β
          (fun i => (s i, influenceEstimatorPost (partUnion part (s i)) (out i)))) =
      ((Cslib.Probability.PMF.pi fun i : Fin m =>
        influenceEstimatorPMF U (partUnion part (s i))).map (fun b i => (s i, b i))).map
        (partJuntaDecision k l m ρ β) := by
    intro s
    have hcomp : (fun out : Fin m → (Fin n → Bool) × (Fin n → Bool) =>
        partJuntaDecision k l m ρ β
          (fun i => (s i, influenceEstimatorPost (partUnion part (s i)) (out i)))) =
        (partJuntaDecision k l m ρ β) ∘
          (fun (b : Fin m → Bool) i => (s i, b i)) ∘
          (fun (out : Fin m → (Fin n → Bool) × (Fin n → Bool)) i =>
            influenceEstimatorPost (partUnion part (s i)) (out i)) := rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp]
    congr 2
    rw [← Cslib.Probability.PMF.pi_map]
    congr 1
    funext i
    rw [influenceEstimatorPMF_eq]
    congr 1
    ext x
    simp only [Cslib.Quantum.measure_apply]
    congr 3
    exact congrArg (fun v => v.ofLp x) (hqState s i)
  simp_rw [hinner, ← PMF.map_bind]
  congr 1
  -- Apply `Cslib.Probability.PMF.pi_bind_pair` to identify the joint sample distribution
  have hpair := congrArg
    (PMF.map fun q : (Fin m → Finset (Fin l)) × (Fin m → Bool) => fun i => (q.1 i, q.2 i))
    (Cslib.Probability.PMF.pi_bind_pair (fun _ : Fin m => rhoSubsetPMF Finset.univ ρ hρ0 hρ1)
      (fun _ S' => influenceEstimatorPMF U (partUnion part S')))
  have hid : (fun x : Fin m → Finset (Fin l) × Bool => fun i => x i) = id := rfl
  have hzip : (Cslib.Probability.PMF.pi fun _ : Fin m =>
        (rhoSubsetPMF Finset.univ ρ hρ0 hρ1).bind fun S' =>
          (influenceEstimatorPMF U (partUnion part S')).map fun b => (S', b)) =
      (Cslib.Probability.PMF.pi fun _ : Fin m => rhoSubsetPMF Finset.univ ρ hρ0 hρ1).bind
        fun s => (Cslib.Probability.PMF.pi fun i : Fin m =>
          influenceEstimatorPMF U (partUnion part (s i))).map fun b i => (s i, b i) := by
    simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.mk.eta, hid,
      PMF.map_id] using hpair
  rw [rhoEstimatorPMF_eq]
  simp_rw [rhoEstimatorSamplePMF_eq]
  exact hzip.symm

/-- **Completeness of the fixed-partition tester** (`main.tex` Section 4.3, line 590):
if `U` is `(ρ β / 4)`-close to a quantum `k`-part junta with respect to `part`, then
`tolerantPartJuntaTester` (with `γ = 1 / 8`) accepts with probability at least `5 / 6`. -/
theorem tolerantPartJuntaTester_accept_of_close {n k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hkl : k ≤ l) {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (part : Fin n → Fin l) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hclose : IsCloseToKPartJunta part k (ρ * β / 4) U) :
    (5 / 6 : ℝ) ≤
      ((tolerantPartJuntaTester k l part ρ β (1 / 8) hρ0.le hρ1.le).run U true).toReal := by
  obtain ⟨S₀, hS₀card, hS₀inf⟩ := isCloseToKPartJunta_iff.mp hclose
  have hS₀rho : rhoSubsetInfluence U.1 part S₀ ρ ≤ ρ * β / 4 :=
    (lemma_rho_influence_and_influence U.1 part S₀ hρ0.le hρ1.le).2.trans hS₀inf
  rw [tolerantPartJuntaTester_run]
  set m := rhoEstimatorQueries k l ρ β (1 / 8)
  have hprob := lemma_rho_bound hk hl hkl hρ0 hρ1 hβ0 hβ1 (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) part U
  have hfive := one_sub_three_div_pow_ge_five_sixths hk hl
  have hsub :
      {samples : Fin m → Finset (Fin l) × Bool |
        ∀ S : Finset (Fin l), S.card = l - k →
          (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
            (1 - 1 / 8) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * rhoSubsetInfluence U.1 part S ρ) ∧
          (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
            0 ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * (ρ * β / 4))} ⊆
      (partJuntaDecision k l m ρ β) ⁻¹' {true} := by
    intro samples hsamples
    rw [Set.mem_preimage, Set.mem_singleton_iff, partJuntaDecision_eq_true_iff]
    have hS₀est := ((Set.mem_ofPred.mp hsamples S₀ hS₀card).2 hS₀rho).2
    refine ⟨S₀, hS₀card, ?_⟩
    linarith
  have hmono :
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure
        {samples : Fin m → Finset (Fin l) × Bool |
          ∀ S : Finset (Fin l), S.card = l - k →
            (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
              (1 - 1 / 8) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * rhoSubsetInfluence U.1 part S ρ) ∧
            (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
              0 ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * (ρ * β / 4))}).toReal ≤
      (((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).map
        (partJuntaDecision k l m ρ β)) true).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure.mono hsub)
  exact hfive.trans (hprob.trans hmono)

/-- **Soundness of the fixed-partition tester** (`main.tex` Section 4.3, lines 592-594):
if `U` is `β`-far from every quantum `k`-part junta with respect to `part`, then
`tolerantPartJuntaTester` (with `γ = 1 / 8`) rejects with probability at least `5 / 6`. -/
theorem tolerantPartJuntaTester_reject_of_far {n k l : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hkl : k ≤ l) {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (part : Fin n → Fin l) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hfar : IsFarFromKPartJunta part k β U) :
    (5 / 6 : ℝ) ≤
      ((tolerantPartJuntaTester k l part ρ β (1 / 8) hρ0.le hρ1.le).run U false).toReal := by
  rw [tolerantPartJuntaTester_run]
  set m := rhoEstimatorQueries k l ρ β (1 / 8)
  have hprob := lemma_rho_bound hk hl hkl hρ0 hρ1 hβ0 hβ1 (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) part U
  have hfive := one_sub_three_div_pow_ge_five_sixths hk hl
  have hsub :
      {samples : Fin m → Finset (Fin l) × Bool |
        ∀ S : Finset (Fin l), S.card = l - k →
          (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
            (1 - 1 / 8) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * rhoSubsetInfluence U.1 part S ρ) ∧
          (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
            0 ≤ rhoInfluenceEstimate S samples ∧
            rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * (ρ * β / 4))} ⊆
      (partJuntaDecision k l m ρ β) ⁻¹' {false} := by
    intro samples hsamples
    rw [Set.mem_preimage, Set.mem_singleton_iff, Bool.eq_false_iff]
    intro htrue
    obtain ⟨S, hScard, hSest⟩ := (partJuntaDecision_eq_true_iff k l m ρ β samples).mp htrue
    have hSinf : β < influence U.1 (partUnion part S) := isFarFromKPartJunta_iff.mp hfar S hScard
    have hSrho : ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ := by
      have h1 : ρ * β / 3 < (ρ / 3) * influence U.1 (partUnion part S) := by
        rw [show ρ * β / 3 = (ρ / 3) * β by ring]
        exact mul_lt_mul_of_pos_left hSinf (by positivity)
      exact lt_of_lt_of_le h1 (lemma_rho_influence_and_influence U.1 part S hρ0.le hρ1.le).1
    have hlb := ((Set.mem_ofPred.mp hsamples S hScard).1 hSrho).1
    have hρβ : 0 < ρ * β := mul_pos hρ0 hβ0
    linarith
  have hmono :
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure
        {samples : Fin m → Finset (Fin l) × Bool |
          ∀ S : Finset (Fin l), S.card = l - k →
            (ρ * β / 3 < rhoSubsetInfluence U.1 part S ρ →
              (1 - 1 / 8) * rhoSubsetInfluence U.1 part S ρ ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * rhoSubsetInfluence U.1 part S ρ) ∧
            (rhoSubsetInfluence U.1 part S ρ ≤ ρ * β / 4 →
              0 ≤ rhoInfluenceEstimate S samples ∧
              rhoInfluenceEstimate S samples ≤ (1 + 1 / 8) * (ρ * β / 4))}).toReal ≤
      (((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).map
        (partJuntaDecision k l m ρ β)) false).toReal := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((rhoEstimatorPMF U part ρ hρ0.le hρ1.le m).toOuterMeasure.mono hsub)
  exact hfive.trans (hprob.trans hmono)

/-! ### 2. Algorithm 3 (`algorithm:rho junta tester`) and Theorem 1.3 (`theorem:main result`) -/

/-- **Algorithm 3 (`algorithm:rho junta tester`)**: the full non-adaptive tolerant quantum
`k`-junta tester of `arXiv:2411.02244` (using `l = 24 k²`, `β = ε² / 8`, `γ = 1 / 8`,
threshold `9 ρ β / 32`, and zero queries to `U†`). -/
noncomputable def tolerantQuantumJuntaTester (n k : ℕ) (hk : 1 ≤ k) (ε ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : NonAdaptiveUnitaryTester n :=
  reduceToPartJuntaTester (l := 24 * k ^ 2)
    (q := rhoEstimatorQueries k (24 * k ^ 2) ρ (ε ^ 2 / 8) (1 / 8))
    (by positivity)
    (fun part => tolerantPartJuntaTester k (24 * k ^ 2) part ρ (ε ^ 2 / 8) (1 / 8) hρ0 hρ1)
    (fun _ => rfl) (fun _ => rfl)

/-- Exact query count of `tolerantQuantumJuntaTester`. -/
theorem tolerantQuantumJuntaTester_queries (n k : ℕ) (hk : 1 ≤ k) (ε ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (tolerantQuantumJuntaTester n k hk ε ρ hρ0 hρ1).queries =
      rhoEstimatorQueries k (24 * k ^ 2) ρ (ε ^ 2 / 8) (1 / 8) :=
  reduceToPartJuntaTester_queries _ _ _ _

/-- Correctness of Algorithm 3: `tolerantQuantumJuntaTester` is a `((√ρ / 8) ε, ε)` tolerant
quantum `k`-junta tester (`main.tex` Theorem `theorem:main result`). -/
theorem tolerantQuantumJuntaTester_isTolerant {n k : ℕ} (hk : 1 ≤ k)
    {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IsTolerantQuantumJuntaTester k ((Real.sqrt ρ / 8) * ε) ε
      (tolerantQuantumJuntaTester n k hk ε ρ hρ0.le hρ1.le) := by
  have hl : 2 ≤ 24 * k ^ 2 := by nlinarith
  have hkl : k ≤ 24 * k ^ 2 := by nlinarith
  have hβ0 : 0 < ε ^ 2 / 8 := by positivity
  have hβ1 : ε ^ 2 / 8 < 1 := by nlinarith
  have hred := proposition_reduction_to_part_juntas_tester (n := n) hk hβ0.le
    (by positivity : 0 ≤ ρ * (ε ^ 2 / 8) / 4)
    (fun part => tolerantPartJuntaTester k (24 * k ^ 2) part ρ (ε ^ 2 / 8) (1 / 8) hρ0.le hρ1.le)
    (fun _ => rfl) (fun _ => rfl)
    (fun part U hU =>
      tolerantPartJuntaTester_accept_of_close hk hl hkl hρ0 hρ1 hβ0 hβ1 part U hU)
    (fun part U hU =>
      tolerantPartJuntaTester_reject_of_far hk hl hkl hρ0 hρ1 hβ0 hβ1 part U hU)
  have hε1_eq : Real.sqrt (ρ * (ε ^ 2 / 8) / 4 / 2) = (Real.sqrt ρ / 8) * ε := by
    rw [show ρ * (ε ^ 2 / 8) / 4 / 2 = ρ * (ε / 8) ^ 2 by ring,
      Real.sqrt_mul hρ0.le, Real.sqrt_sq (by positivity)]
    ring
  have hε2_eq : 2 * Real.sqrt (2 * (ε ^ 2 / 8)) = ε := by
    rw [show 2 * (ε ^ 2 / 8) = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have ht := hred.2
  rw [hε1_eq, hε2_eq] at ht
  exact ht

/-- Elementary logarithm upper bound `log (24 k²) ≤ 5 (log k + 1)` for all `k ≥ 1`. -/
private lemma log_twentyfour_mul_sq_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (24 * (k : ℝ) ^ 2) ≤ 5 * (Real.log (k : ℝ) + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlog24 : Real.log (24 : ℝ) ≤ 5 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h24 : (24 : ℝ) ≤ Real.exp 5 := by
      calc (24 : ℝ) ≤ 2 ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log (24 : ℝ) ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h24
      _ = 5 := Real.log_exp 5
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith

/-- Elementary logarithm bound `1 / 2 ≤ log 2`. -/
private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

/-- Query complexity upper bound for `tolerantQuantumJuntaTester` valid for ALL `k ≥ 1`. -/
theorem tolerantQuantumJuntaTester_queries_le {n k : ℕ} (hk : 1 ≤ k)
    {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((tolerantQuantumJuntaTester n k hk ε ρ hρ0.le hρ1.le).queries : ℝ) ≤
      368641 * ((k : ℝ) * (Real.log k + 1) / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
  rw [tolerantQuantumJuntaTester_queries, rhoEstimatorQueries_eq]
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hdenom_pos : 0 < ε ^ 2 * ρ * (1 - ρ) ^ k := by positivity
  have hdenom_le1 : ε ^ 2 * ρ * (1 - ρ) ^ k ≤ 1 := by
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hpow : (1 - ρ) ^ k ≤ 1 := pow_le_one₀ h1ρ.le (by linarith)
    have h1 : ε ^ 2 * ρ ≤ 1 := by nlinarith
    have h1_nonneg : 0 ≤ ε ^ 2 * ρ := by positivity
    nlinarith
  have hlog_ge0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_r
  have hunit : 1 ≤ (k : ℝ) * (Real.log k + 1) / (ε ^ 2 * ρ * (1 - ρ) ^ k) := by
    rw [one_le_div hdenom_pos]
    nlinarith
  have harg_eq :
      144 * (k : ℝ) * Real.log ((24 * k ^ 2 : ℕ) : ℝ) /
        ((1 / 8 : ℝ) ^ 2 * (ε ^ 2 / 8) * ρ * (1 - ρ) ^ k) =
      73728 * ((k : ℝ) * Real.log (24 * (k : ℝ) ^ 2) / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
    have hcast : ((24 * k ^ 2 : ℕ) : ℝ) = 24 * (k : ℝ) ^ 2 := by push_cast; rfl
    rw [hcast]
    field_simp [hdenom_pos.ne']
    ring
  have hceil_le :
      (Nat.ceil (144 * (k : ℝ) * Real.log ((24 * k ^ 2 : ℕ) : ℝ) /
        ((1 / 8 : ℝ) ^ 2 * (ε ^ 2 / 8) * ρ * (1 - ρ) ^ k)) : ℝ) ≤
      144 * (k : ℝ) * Real.log ((24 * k ^ 2 : ℕ) : ℝ) /
        ((1 / 8 : ℝ) ^ 2 * (ε ^ 2 / 8) * ρ * (1 - ρ) ^ k) + 1 :=
    (Nat.ceil_lt_add_one (by
      rw [harg_eq]
      have h24 : (1 : ℝ) ≤ 24 * (k : ℝ) ^ 2 := by nlinarith
      have hlog : 0 ≤ Real.log (24 * (k : ℝ) ^ 2) := Real.log_nonneg h24
      positivity)).le
  rw [harg_eq] at hceil_le ⊢
  have hlog_bd := log_twentyfour_mul_sq_le hk
  have hfrac_le :
      (k : ℝ) * Real.log (24 * (k : ℝ) ^ 2) / (ε ^ 2 * ρ * (1 - ρ) ^ k) ≤
      5 * ((k : ℝ) * (Real.log k + 1) / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    nlinarith
  linarith

/-- Query complexity upper bound for `tolerantQuantumJuntaTester` in exact `k log k` form
(`main.tex:132`) for all `k ≥ 2`. -/
theorem tolerantQuantumJuntaTester_queries_le_k_ge_two {n k : ℕ} (hk : 2 ≤ k)
    {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((tolerantQuantumJuntaTester n k (by omega) ε ρ hρ0.le hρ1.le).queries : ℝ) ≤
      1105923 * ((k : ℝ) * Real.log k / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
  have hk1 : 1 ≤ k := by omega
  have hbase := tolerantQuantumJuntaTester_queries_le (n := n) hk1 hε0 hε1 hρ0 hρ1
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    one_half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hdenom_pos : 0 < ε ^ 2 * ρ * (1 - ρ) ^ k := by positivity
  have hcmp :
      (k : ℝ) * (Real.log k + 1) / (ε ^ 2 * ρ * (1 - ρ) ^ k) ≤
      3 * ((k : ℝ) * Real.log k / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith
  linarith

/-- **Theorem 1.3 (`theorem:main result`, `main.tex:126-133`)**:
for all `k ≥ 1`, `ε ∈ (0, 1)`, and `ρ ∈ (0, 1)`, there exists a non-adaptive quantum
unitary-oracle tester (requiring no access to `U†`) that accepts every `((√ρ / 8) ε)`-close
quantum `k`-junta with probability `≥ 2 / 3`, rejects every `ε`-far unitary with probability
`≥ 2 / 3`, and uses `O(k (log k + 1) / (ε² ρ (1 - ρ)^k))` queries to `U`. -/
theorem theorem_main_result :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 1 ≤ k → ∀ {ε ρ : ℝ}, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
        ∃ A : NonAdaptiveUnitaryTester n,
          IsTolerantQuantumJuntaTester k ((Real.sqrt ρ / 8) * ε) ε A ∧
          (A.queries : ℝ) ≤ C * ((k : ℝ) * (Real.log k + 1) / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
  refine ⟨368641, by norm_num, fun n k hk ε ρ hε0 hε1 hρ0 hρ1 => ?_⟩
  exact ⟨tolerantQuantumJuntaTester n k hk ε ρ hρ0.le hρ1.le,
    tolerantQuantumJuntaTester_isTolerant hk hε0 hε1 hρ0 hρ1,
    tolerantQuantumJuntaTester_queries_le hk hε0 hε1 hρ0 hρ1⟩

/-- **Theorem 1.3 (`theorem:main result`, `k ≥ 2` exact `k log k` form)**:
for all `k ≥ 2`, `ε ∈ (0, 1)`, and `ρ ∈ (0, 1)`, the query complexity satisfies the literal
`O(k log k / (ε² ρ (1 - ρ)^k))` bound of `main.tex:132`. -/
theorem theorem_main_result_k_ge_two :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 2 ≤ k → ∀ {ε ρ : ℝ}, 0 < ε → ε < 1 → 0 < ρ → ρ < 1 →
        ∃ A : NonAdaptiveUnitaryTester n,
          IsTolerantQuantumJuntaTester k ((Real.sqrt ρ / 8) * ε) ε A ∧
          (A.queries : ℝ) ≤ C * ((k : ℝ) * Real.log k / (ε ^ 2 * ρ * (1 - ρ) ^ k)) := by
  refine ⟨1105923, by norm_num, fun n k hk ε ρ hε0 hε1 hρ0 hρ1 => ?_⟩
  exact ⟨tolerantQuantumJuntaTester n k (by omega) ε ρ hρ0.le hρ1.le,
    tolerantQuantumJuntaTester_isTolerant (by omega) hε0 hε1 hρ0 hρ1,
    tolerantQuantumJuntaTester_queries_le_k_ge_two hk hε0 hε1 hρ0 hρ1⟩

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses (`n = 2`, `k = 1`) -/

/-- Helper `2 × 2` Pauli `X` matrix indexed by `({0} : Finset (Fin 2)) → Bool`. -/
private noncomputable def pauliX0Block :
    Matrix ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool)
      ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) ℂ :=
  Matrix.of fun a b => Cslib.Quantum.pauliX (a ⟨0, Finset.mem_singleton_self 0⟩)
    (b ⟨0, Finset.mem_singleton_self 0⟩)

/-- `pauliX0Block` is unitary. -/
private lemma pauliX0Block_mem_unitaryGroup :
    pauliX0Block ∈ Matrix.unitaryGroup ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  let e0 : ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) ≃ Bool :=
    { toFun := fun f => f ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun x _ => x
      left_inv := fun f => by
        funext ⟨i, hi⟩
        have : i = 0 := Finset.mem_singleton.mp hi
        subst this; rfl
      right_inv := fun _ => rfl }
  have hsum := Fintype.sum_equiv e0
    (fun c => pauliX0Blockᴴ a c * pauliX0Block c b)
    (fun x => (Cslib.Quantum.pauliX)ᴴ (e0 a) x * Cslib.Quantum.pauliX x (e0 b)) (fun c => rfl)
  change (∑ c, pauliX0Blockᴴ a c * pauliX0Block c b) = _
  rw [hsum, ← Matrix.mul_apply, Cslib.Quantum.pauliX_isHermitian.eq,
    Cslib.Quantum.pauliX_mul_self, Matrix.one_apply]
  have hiff : e0 a = e0 b ↔ a = b := e0.injective.eq_iff
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, mt hiff.mp hab]

/-- Single-qubit Pauli `X` acting on qubit `0` of a `2`-qubit system (`X ⊗ I`). -/
noncomputable def pauliX0Unitary : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨tensorWithIdCompl ({0} : Finset (Fin 2)) pauliX0Block,
    tensorWithIdCompl_mem_unitaryGroup ({0} : Finset (Fin 2)) pauliX0Block_mem_unitaryGroup⟩

/-- `pauliX0Unitary` (`X ⊗ I`) is a concrete nontrivial quantum `1`-junta on `2` qubits. -/
theorem pauliX0Unitary_isQuantumKJunta : IsQuantumKJunta 1 pauliX0Unitary := by
  rw [isQuantumKJunta_iff]
  refine ⟨{0}, by simp, ?_⟩
  rw [isQuantumJuntaOn_iff]
  exact ⟨⟨pauliX0Block, pauliX0Block_mem_unitaryGroup⟩, rfl⟩

/-- `pauliX0Unitary` (`X ⊗ I`) concretely inhabits the close branch of `theorem_main_result`. -/
theorem pauliX0Unitary_isCloseToQuantumKJunta {ε ρ : ℝ} (hε0 : 0 < ε) (hρ0 : 0 < ρ) :
    IsCloseToQuantumKJunta 1 ((Real.sqrt ρ / 8) * ε) pauliX0Unitary := by
  rw [isCloseToQuantumKJunta_iff]
  refine ⟨pauliX0Unitary, pauliX0Unitary_isQuantumKJunta, ?_⟩
  have h0 : operatorDist pauliX0Unitary.1 pauliX0Unitary.1 = 0 := by
    rw [operatorDist_eq_zero_iff]
    refine ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
  rw [h0]
  positivity

/-- The `2`-qubit `SWAP` matrix. -/
def swapMatrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun a b => if a 0 = b 1 ∧ a 1 = b 0 then 1 else 0

/-- `swapMatrix` is unitary (`SWAPᴴ * SWAP = I`). -/
theorem swapMatrix_mem_unitaryGroup :
    swapMatrix ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  let sw (x : Fin 2 → Bool) : Fin 2 → Bool := fun i => if i = 0 then x 1 else x 0
  have hchar : ∀ x y : Fin 2 → Bool, (x 0 = y 1 ∧ x 1 = y 0) ↔ x = sw y := by
    intro x y
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · simpa [sw] using h0
      · simpa [sw] using h1
    · intro h; subst h; simp [sw]
  rw [Finset.sum_eq_single (sw a)]
  · simp only [Matrix.conjTranspose_apply, swapMatrix, Matrix.of_apply, hchar]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : sw a ≠ sw b := by
        intro h
        apply hab
        funext i
        rcases i with ⟨_ | _ | k, hk⟩
        · have := congrFun h 1; simpa [sw] using this
        · have := congrFun h 0; simpa [sw] using this
        · omega
      simp [hab, hne]
  · intro c _ hc
    simp only [Matrix.conjTranspose_apply, swapMatrix, Matrix.of_apply, hchar, hc, ↓reduceIte,
      star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `2`-qubit `SWAP` gate as an element of `Matrix.unitaryGroup (Fin 2 → Bool) ℂ`. -/
def swapUnitary : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
  ⟨swapMatrix, swapMatrix_mem_unitaryGroup⟩

/-- Exact Pauli coefficients of `SWAP = (I⊗I + X⊗X + Y⊗Y + Z⊗Z) / 2`:
`pauliCoeff SWAP x = if x 0 = x 1 then 1 / 2 else 0`. -/
theorem pauliCoeff_swap (x : Fin 2 → Fin 4) :
    pauliCoeff swapUnitary.1 x = if x 0 = x 1 then (1 / 2 : ℂ) else 0 := by
  rw [pauliCoeff_eq, hsInner_eq_trace, (pauliString_isHermitian x).eq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pauliString_apply, swapUnitary, swapMatrix,
    Matrix.of_apply, Fin.prod_univ_two]
  let sw (a : Fin 2 → Bool) : Fin 2 → Bool := fun i => if i = 0 then a 1 else a 0
  have hchar : ∀ a b : Fin 2 → Bool, (b 0 = a 1 ∧ b 1 = a 0) ↔ b = sw a := by
    intro a b
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · simpa [sw] using h0
      · simpa [sw] using h1
    · intro h; subst h; simp [sw]
  have hinner : ∀ a : Fin 2 → Bool,
      (∑ b : Fin 2 → Bool,
          pauliMatrix (x 0) (a 0) (b 0) * pauliMatrix (x 1) (a 1) (b 1) *
            if b 0 = a 1 ∧ b 1 = a 0 then 1 else 0) =
        pauliMatrix (x 0) (a 0) (a 1) * pauliMatrix (x 1) (a 1) (a 0) := by
    intro a
    rw [Finset.sum_eq_single (sw a)]
    · simp [sw]
    · intro b _ hb
      have hnot : ¬ (b 0 = a 1 ∧ b 1 = a 0) := mt (hchar a b).mp hb
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have htr : (∑ a : Fin 2 → Bool,
        pauliMatrix (x 0) (a 0) (a 1) * pauliMatrix (x 1) (a 1) (a 0)) =
      (pauliMatrix (x 0) * pauliMatrix (x 1)).trace := by
    have hsum := Fintype.sum_equiv e2
      (fun a => pauliMatrix (x 0) (a 0) (a 1) * pauliMatrix (x 1) (a 1) (a 0))
      (fun p => pauliMatrix (x 0) p.1 p.2 * pauliMatrix (x 1) p.2 p.1) (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type, Matrix.trace]
    simp [Matrix.mul_apply]
  rw [htr, trace_pauliMatrix_mul]
  split_ifs <;> norm_num

/-- Every nonempty qubit subset has exact influence `3 / 4` on `SWAP`. -/
theorem influence_swap_of_nonempty {S : Finset (Fin 2)} (hS : S.Nonempty) :
    influence swapUnitary.1 S = 3 / 4 := by
  rw [influence_eq_sum]
  simp_rw [pauliCoeff_swap]
  have hfilt : (∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 4 => (pauliSupport x ∩ S).Nonempty),
        ‖if x 0 = x 1 then (1 / 2 : ℂ) else 0‖ ^ 2) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 4 => x 0 = x 1 ∧ x 0 ≠ 0),
        (1 / 4 : ℝ) := by
    have h1 : ∀ x : Fin 2 → Fin 4,
        (x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 4 => (pauliSupport x ∩ S).Nonempty) ∧
          x 0 = x 1) ↔
        x ∈ Finset.univ.filter (fun x : Fin 2 → Fin 4 => x 0 = x 1 ∧ x 0 ≠ 0) := by
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
        Finset.mem_inter, mem_pauliSupport_iff]
      constructor
      · rintro ⟨⟨i, hi0, _⟩, heq⟩
        refine ⟨heq, ?_⟩
        rcases i with ⟨_ | _ | k, hk⟩
        · exact hi0
        · rwa [heq]
        · omega
      · rintro ⟨heq, hne0⟩
        obtain ⟨i, hiS⟩ := hS
        refine ⟨⟨i, ?_, hiS⟩, heq⟩
        rcases i with ⟨_ | _ | k, hk⟩
        · exact hne0
        · change x 1 ≠ 0; rwa [← heq]
        · omega
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases heq : x 0 = x 1
    · have hiff : (pauliSupport x ∩ S).Nonempty ↔ x 0 ≠ 0 := by
        have h := h1 x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨fun hm => (h.mp ⟨hm, heq⟩).2, fun hne => (h.mpr ⟨heq, hne⟩).1⟩
      by_cases hne0 : x 0 ≠ 0
      · simp only [eq_true heq, eq_true hne0, eq_true (hiff.mpr hne0), and_self, ↓reduceIte]
        norm_num
      · simp only [eq_true heq, eq_false hne0, eq_false (mt hiff.mp hne0), and_false, ↓reduceIte]
    · simp only [eq_false heq, false_and, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      split_ifs <;> rfl
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  let eDiag : {a : Fin 4 // a ≠ 0} ↪ (Fin 2 → Fin 4) :=
    ⟨fun a _ => a.1, fun a b h => Subtype.ext (congrFun h 0)⟩
  have hcard : (Finset.univ.filter (fun x : Fin 2 → Fin 4 => x 0 = x 1 ∧ x 0 ≠ 0)).card = 3 := by
    have hset : Finset.univ.filter (fun x : Fin 2 → Fin 4 => x 0 = x 1 ∧ x 0 ≠ 0) =
        (Finset.univ : Finset {a : Fin 4 // a ≠ 0}).map eDiag := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, eDiag]
      constructor
      · rintro ⟨heq, hne0⟩
        refine ⟨⟨x 0, hne0⟩, ?_⟩
        funext i
        rcases i with ⟨_ | _ | k, hk⟩
        · rfl
        · exact heq
        · omega
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨rfl, ha⟩
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin]
    have h0 : Fintype.card {a : Fin 4 // a = 0} = 1 := by simp
    omega
  rw [hcard]
  norm_num

/-- **Concrete far-regime non-vacuity witness**: the `2`-qubit `SWAP` gate is `(1 / 2)`-far
from every quantum `1`-junta, concretely inhabiting the far branch of `theorem_main_result`,
`lemma_far_from_k_juntas`, `lemma_violate_be_k_part`, and `proposition_reduction_to_part_juntas`. -/
theorem swapUnitary_isFarFromQuantumKJunta :
    IsFarFromQuantumKJunta 1 (1 / 2) swapUnitary := by
  rw [isFarFromQuantumKJunta_iff]
  intro V hVk
  by_contra hle
  push Not at hle
  obtain ⟨T, hTcard, hVT⟩ := isQuantumKJunta_iff.mp hVk
  have hTc_nonempty : Tᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  have hinf_eq : influence swapUnitary.1 Tᶜ = 3 / 4 :=
    influence_swap_of_nonempty hTc_nonempty
  have hinf_le : influence swapUnitary.1 Tᶜ ≤ 2 * (1 / 2 : ℝ) ^ 2 :=
    lemma_close_to_k_juntas (isCloseToQuantumJuntaOn_iff.mpr ⟨V, hVT, hle⟩)
  linarith

/-! ### 4. Formalization Notes Counterexample Witnesses -/

/-- **Counterexample to the literal `k log k` query bound at `k = 1` (`main.tex:132`)**:
any tolerant quantum `1`-junta tester on `2` qubits distinguishing `((√ρ / 8) * (1 / 2))`-close
from `(1 / 2)`-far unitaries must make at least `1` query (since `pauliX0Unitary` is close and
`swapUnitary` is far), whereas `C * (1 * Real.log 1 / ((1 / 2)^2 * ρ * (1 - ρ)^1)) = 0` for
every `C : ℝ`. -/
theorem query_bound_k_eq_one_impossible {ρ : ℝ} (hρ0 : 0 < ρ)
    (A : NonAdaptiveUnitaryTester 2)
    (hA : IsTolerantQuantumJuntaTester 1 ((Real.sqrt ρ / 8) * (1 / 2)) (1 / 2) A) :
    1 ≤ A.queries ∧
      ∀ C : ℝ, ¬ ((A.queries : ℝ) ≤
        C * ((1 : ℝ) * Real.log (1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * ρ * (1 - ρ) ^ 1))) := by
  have hq : 1 ≤ A.queries := by
    by_contra h0
    have hq0 : A.queries = 0 := by omega
    have hrun_eq : A.run pauliX0Unitary = A.run swapUnitary := by
      rw [A.run_eq, A.run_eq]
      congr 1
      funext s
      congr 1
      have hpi : (fun i : Fin A.queries =>
          Cslib.Quantum.measure (A.queryState pauliX0Unitary s i)
            (A.norm_queryState pauliX0Unitary s i)) =
          (fun i : Fin A.queries =>
            Cslib.Quantum.measure (A.queryState swapUnitary s i)
              (A.norm_queryState swapUnitary s i)) := by
        funext i
        exact Fin.elim0 (hq0 ▸ i)
      rw [hpi]
    obtain ⟨hacc, hrej⟩ := isTolerantQuantumJuntaTester_iff.mp hA
    have ht : (2 / 3 : ℝ) ≤ (A.run pauliX0Unitary true).toReal :=
      hacc pauliX0Unitary (pauliX0Unitary_isCloseToQuantumKJunta (by norm_num) hρ0)
    have hf : (2 / 3 : ℝ) ≤ (A.run pauliX0Unitary false).toReal := by
      rw [hrun_eq]
      exact hrej swapUnitary swapUnitary_isFarFromQuantumKJunta
    have hsum : (A.run pauliX0Unitary true).toReal + (A.run pauliX0Unitary false).toReal = 1 := by
      have hts := (A.run pauliX0Unitary).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      have h1 := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
      exact h1
    linarith
  refine ⟨hq, fun C hle => ?_⟩
  simp only [Real.log_one, mul_zero, zero_div] at hle
  have hq_r : (1 : ℝ) ≤ (A.queries : ℝ) := by exact_mod_cast hq
  linarith

/-- **Counterexample to `β = ε² / 16` in Algorithm 3 (`main.tex:606`)**: for every
`ε ∈ (0, 1)` and `ρ ∈ (0, 1)`, there exist a concrete `2`-qubit unitary `U` and a `24`-part
partition `part : Fin 2 → Fin 24` such that `U` is `((√ρ / 8) ε)`-close to a quantum `1`-junta
(and hence `(ρ (ε² / 8) / 4)`-close to a `1`-part junta), yet `U` is NOT `(ρ (ε² / 16) / 4)`-close
to any `1`-part junta with respect to `part`. -/
theorem algorithm3_beta_div16_counterexample {ε ρ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ) (part : Fin 2 → Fin 24),
      IsCloseToQuantumKJunta 1 ((Real.sqrt ρ / 8) * ε) U ∧
      IsCloseToKPartJunta part 1 (ρ * (ε ^ 2 / 8) / 4) U ∧
      ¬ IsCloseToKPartJunta part 1 (ρ * (ε ^ 2 / 16) / 4) U := by
  let d : ℝ := (Real.sqrt ρ / 8) * ε
  have hd_pos : 0 < d := by positivity
  have hd_sq : d ^ 2 = ρ * ε ^ 2 / 64 := by
    dsimp only [d]; rw [mul_pow, div_pow, Real.sq_sqrt hρ0.le]; ring
  have hd_sq_pos : 0 < d ^ 2 := by positivity
  have hd_sq_lt : d ^ 2 < 1 / 64 := by
    rw [hd_sq]
    have hε2 : ε ^ 2 < 1 := by nlinarith
    nlinarith
  let c : ℝ := 1 - d ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c2
  let z : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
  have hstar_z : star z = (c : ℂ) - (s : ℂ) * Complex.I := by
    simp [z, Complex.conj_ofReal]
    ring
  have hz_unit : star z * z = 1 := by
    rw [hstar_z]
    have hcs : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
      exact_mod_cast (by linarith [hs_sq] : c ^ 2 + s ^ 2 = 1)
    calc ((c : ℂ) - (s : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I)
        = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (c : ℂ) ^ 2 + (s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := hcs
  have hz_unit' : z * star z = 1 := by rw [mul_comm, hz_unit]
  let w (b : Bool) : ℂ := if b then star z else z
  have hw_unit : ∀ b : Bool, star (w b) * w b = 1 := by
    intro b
    cases b
    · simp only [w, Bool.false_eq_true, ↓reduceIte]; exact hz_unit
    · simp only [w, ↓reduceIte, star_star]; exact hz_unit'
  let Umat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    Matrix.of fun a b => if a = b then w (a 0) * w (a 1) else 0
  have hUmat : Umat ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.conjTranspose_apply, Umat, Matrix.of_apply, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [star_mul]
        calc star (w (a 1)) * star (w (a 0)) * (w (a 0) * w (a 1))
            = (star (w (a 0)) * w (a 0)) * (star (w (a 1)) * w (a 1)) := by ring
          _ = 1 := by rw [hw_unit, hw_unit, mul_one]
      · simp [hab]
    · intro x _ hxa
      simp [Matrix.conjTranspose_apply, Umat, hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  let U : Matrix.unitaryGroup (Fin 2 → Bool) ℂ := ⟨Umat, hUmat⟩
  let Vblock : Matrix ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool)
      ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) ℂ :=
    Matrix.of fun a b => if a = b then w (a ⟨0, Finset.mem_singleton_self 0⟩) else 0
  have hVblock : Vblock ∈
      Matrix.unitaryGroup ({i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.conjTranspose_apply, Vblock, Matrix.of_apply, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        exact hw_unit (a ⟨0, Finset.mem_singleton_self 0⟩)
      · simp [hab]
    · intro x _ hxa; simp [Matrix.conjTranspose_apply, Vblock, hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  let V : Matrix.unitaryGroup (Fin 2 → Bool) ℂ :=
    ⟨tensorWithIdCompl ({0} : Finset (Fin 2)) Vblock,
      tensorWithIdCompl_mem_unitaryGroup ({0} : Finset (Fin 2)) hVblock⟩
  have hV_junta : IsQuantumKJunta 1 V := by
    rw [isQuantumKJunta_iff]
    refine ⟨{0}, by simp, ?_⟩
    rw [isQuantumJuntaOn_iff]
    exact ⟨⟨Vblock, hVblock⟩, rfl⟩
  let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun a => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hhs_UV : hsInner U.1 V.1 = (4 * c : ℂ) := by
    rw [hsInner_eq_trace, Matrix.trace]
    have hdiag : ∀ a : Fin 2 → Bool, (U.1ᴴ * V.1) a a = star (w (a 1)) := by
      intro a
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [Matrix.conjTranspose_apply, U, Umat, V, Matrix.of_apply, ↓reduceIte,
          tensorWithIdCompl_apply, Vblock, implies_true]
        rw [star_mul]
        calc star (w (a 1)) * star (w (a 0)) * w (a 0)
            = star (w (a 1)) * (star (w (a 0)) * w (a 0)) := by ring
          _ = star (w (a 1)) := by rw [hw_unit, mul_one]
      · intro x _ hxa; simp [Matrix.conjTranspose_apply, U, Umat, hxa]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [Matrix.diag_apply, hdiag]
    have hsum := Fintype.sum_equiv e2 (fun a => star (w (a 1))) (fun p => star (w p.2))
      (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true, star_star]
    rw [hstar_z]
    dsimp only [z]
    ring
  have hdist_UV : operatorDist U.1 V.1 = d := by
    rw [operatorDist_eq_sqrt_one_sub_norm_hsInner, hhs_UV]
    have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
    have hnorm : ‖(4 * (c : ℂ))‖ = 4 * c := by
      rw [show (4 * (c : ℂ)) = ((4 * c : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
    rw [hcard, hnorm]
    have h1 : 1 - 4 * c / 4 = d ^ 2 := by dsimp only [c]; ring
    rw [h1, Real.sqrt_sq hd_pos.le]
  have hclose_junta : IsCloseToQuantumKJunta 1 d U :=
    isCloseToQuantumKJunta_iff.mpr ⟨V, hV_junta, hdist_UV.le⟩
  let part : Fin 2 → Fin 24 := fun i => ⟨i.1, by omega⟩
  have hclose_div8 : IsCloseToKPartJunta part 1 (ρ * (ε ^ 2 / 8) / 4) U := by
    have h := lemma_approximate_be_k_part (n := 2) (k := 1) (l := 24) (by omega) part hclose_junta
    have h2d : 2 * d ^ 2 = ρ * (ε ^ 2 / 8) / 4 := by rw [hd_sq]; ring
    rwa [h2d] at h
  have hcoeff_single : ∀ (j : Fin 2),
      pauliCoeff U.1 (fun i => if i = j then 3 else 0) = ((c * s : ℝ) : ℂ) * Complex.I := by
    intro j
    rw [pauliCoeff_eq, hsInner_eq_trace, (pauliString_isHermitian _).eq, Matrix.trace]
    have hdiag : ∀ a : Fin 2 → Bool,
        (pauliString (fun i => if i = j then 3 else 0) * U.1) a a =
          (if a j then (-1 : ℂ) else 1) * (w (a 0) * w (a 1)) := by
      intro a
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [U, Umat, Matrix.of_apply, ↓reduceIte, pauliString_apply, Fin.prod_univ_two]
        fin_cases j <;>
          simp [pauliMatrix_zero, pauliMatrix_three, Cslib.Quantum.pauliZ_apply]
      · intro x _ hxa; simp [U, Umat, hxa]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp only [Matrix.diag_apply, hdiag]
    have hsum := Fintype.sum_equiv e2
      (fun a => (if a j then (-1 : ℂ) else 1) * (w (a 0) * w (a 1)))
      (fun p => (if (if j = 0 then p.1 else p.2) then (-1 : ℂ) else 1) * (w p.1 * w p.2))
      (fun a => by fin_cases j <;> rfl)
    rw [hsum, Fintype.sum_prod_type]
    have hj : j = 0 ∨ j = 1 := by
      rcases j with ⟨_ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hj with rfl | rfl
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, w, hstar_z, z]
      push_cast
      ring
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Fin.one_eq_zero_iff,
        Nat.succ_ne_self, w, hstar_z, z]
      push_cast
      ring
  have hinf_lb : ∀ j : Fin 2, ρ * (ε ^ 2 / 16) / 4 < influence U.1 ({j} : Finset (Fin 2)) := by
    intro j
    let xj : Fin 2 → Fin 4 := fun i => if i = j then 3 else 0
    have hmem : xj ∈ Finset.univ.filter (fun x : Fin 2 → Fin 4 =>
        (pauliSupport x ∩ ({j} : Finset (Fin 2))).Nonempty) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨j, Finset.mem_inter.mpr ⟨?_, Finset.mem_singleton_self j⟩⟩
      rw [mem_pauliSupport_iff]
      simp [xj]
    have hle_inf : ‖pauliCoeff U.1 xj‖ ^ 2 ≤ influence U.1 ({j} : Finset (Fin 2)) := by
      rw [influence_eq_sum]
      exact Finset.single_le_sum (f := fun x : Fin 2 → Fin 4 => ‖pauliCoeff U.1 x‖ ^ 2)
        (fun _ _ => sq_nonneg _) hmem
    have hnorm_xj : ‖pauliCoeff U.1 xj‖ ^ 2 = c ^ 2 * (1 - c ^ 2) := by
      rw [hcoeff_single j, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow, hs_sq]
    have hgt : ρ * (ε ^ 2 / 16) / 4 < c ^ 2 * (1 - c ^ 2) := by
      have h1 : 1 - c ^ 2 = (1 + c) * d ^ 2 := by dsimp only [c]; ring
      have hc_gt : (63 / 64 : ℝ) < c := by dsimp only [c]; linarith
      have hc2_gt : (9 / 10 : ℝ) < c ^ 2 := by nlinarith
      have h1c_gt : (19 / 10 : ℝ) < 1 + c := by linarith
      have hprod : (1 : ℝ) < c ^ 2 * (1 + c) := by nlinarith
      have hrhs : ρ * (ε ^ 2 / 16) / 4 = d ^ 2 := by rw [hd_sq]; ring
      rw [hrhs, h1]
      nlinarith
    linarith
  refine ⟨U, part, hclose_junta, hclose_div8, ?_⟩
  rw [isCloseToKPartJunta_iff]
  rintro ⟨S, hScard, hSinf⟩
  have hor : part 0 ∈ S ∨ part 1 ∈ S := by
    by_contra hnot
    push Not at hnot
    have hsub : S ⊆ ({part 0, part 1} : Finset (Fin 24))ᶜ := by
      intro x hx
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hnot.1 (h ▸ hx), fun h => hnot.2 (h ▸ hx)⟩
    have hpair : ({part 0, part 1} : Finset (Fin 24)).card = 2 := by
      rw [Finset.card_pair]
      decide
    have hle : S.card ≤ 22 := by
      calc S.card ≤ ({part 0, part 1} : Finset (Fin 24))ᶜ.card := Finset.card_le_card hsub
        _ = 24 - 2 := by rw [Finset.card_compl, Fintype.card_fin, hpair]
        _ = 22 := by norm_num
    omega
  rcases hor with h0 | h1
  · have hsub : ({0} : Finset (Fin 2)) ⊆ partUnion part S := by
      intro i hi
      rw [Finset.mem_singleton.mp hi, mem_partUnion_iff]
      exact h0
    have hmono := influence_mono U.1 hsub
    linarith [hinf_lb 0]
  · have hsub : ({1} : Finset (Fin 2)) ⊆ partUnion part S := by
      intro i hi
      rw [Finset.mem_singleton.mp hi, mem_partUnion_iff]
      exact h1
    have hmono := influence_mono U.1 hsub
    linarith [hinf_lb 1]

end Papers.arxiv_2411_02244
