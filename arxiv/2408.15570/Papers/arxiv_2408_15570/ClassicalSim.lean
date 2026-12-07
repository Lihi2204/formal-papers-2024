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


public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2408_15570.ClassicalAlgs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Repetition and Coordinate Simulation of Classical Oracle Algorithms

This module defines `n`-fold independent sequential repetition `ClassicalAlg.repeatN` and
single-coordinate private-sampling simulation `ClassicalAlg.simulateCoord` of `n`-instance
classical adaptive oracle algorithms.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u v v' w

private theorem cont_sum_aux {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | @insert i s hi ih =>
    have h : Continuous fun a ↦ f i a + ∑ j ∈ s, f j a :=
      Continuous.add (hf i (mem_insert_self i s)) (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h

private theorem cont_prod_aux {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (1 : ℝ))
  | @insert i s hi ih =>
    have h : Continuous fun a ↦ f i a * ∏ j ∈ s, f j a :=
      Continuous.mul (hf i (mem_insert_self i s)) (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
    simpa only [prod_insert hi] using h

private theorem measure_sum_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert ha, ih]

private theorem measure_prod_univ' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (μ.prod ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [← Set.univ_prod_univ, Measure.prod_prod]


namespace OracleTree

section SimTable

variable {Θ X Y Out : Type*}

/-- Expected number of queries made by an `n`-oracle tree specifically to coordinate `i`. -/
@[expose] def coordCost [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {n : ℕ} (i : Fin n) (θ : Fin n → Θ) : OracleTree (Fin n × X) Y Out → ℝ
  | leaf _ => 0
  | query q next =>
      (if q.1 = i then 1 else 0) + ∑ y, N.prob (θ q.1) q.2 y * (next y).coordCost N i θ

theorem sum_coordCost [TopologicalSpace Θ] [Fintype Y] (N : ClassicalOracle Θ X Y)
    {n : ℕ} (θ : Fin n → Θ) (t : OracleTree (Fin n × X) Y Out) :
    ∑ i : Fin n, t.coordCost N i θ = t.expectedCost (N.prod n) θ := by
  induction t with
  | leaf _ => simp [coordCost]
  | query q next ih =>
    simp only [coordCost, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
      OracleTree.expectedCost_query (N.prod n) θ q next]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← mul_sum, ih]
    rfl

/-- Coordinate simulation using a table `resp : Fin B → Fin n → X → Y` of independent private
oracle draws `resp s j x ~ N_{θ_j}(· | x)` for each step `s < B`. -/
@[expose] def simCoordTable {n : ℕ} (o₀ : Out) (i : Fin n) :
    (B : ℕ) → (Fin B → Fin n → X → Y) → OracleTree (Fin n × X) Y (Fin n → Out) →
      OracleTree X Y Out
  | _, _, leaf o => leaf (o i)
  | 0, _, query _ _ => leaf o₀
  | B + 1, resp, query q next =>
      if q.1 = i then
        query q.2 fun y ↦ simCoordTable o₀ i B (fun s ↦ resp s.succ) (next y)
      else
        simCoordTable o₀ i B (fun s ↦ resp s.succ) (next (resp 0 q.1 q.2))

theorem depth_simCoordTable_le [Fintype Y] {n : ℕ} (o₀ : Out) (i : Fin n) :
    ∀ (B : ℕ) (resp : Fin B → Fin n → X → Y) (t : OracleTree (Fin n × X) Y (Fin n → Out)),
      (simCoordTable o₀ i B resp t).depth ≤ B
  | _, _, leaf _ => by simp [simCoordTable]
  | 0, _, query _ _ => by simp [simCoordTable]
  | B + 1, resp, query q next => by
    simp only [simCoordTable]
    split_ifs
    · simp only [depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff]
      exact fun y _ ↦ depth_simCoordTable_le o₀ i B _ (next y)
    · exact (depth_simCoordTable_le o₀ i B _ _).trans (Nat.le_succ B)

/-- Product probability weight `∏_{s, j, x} p_{θ_j}(resp s j x | x)` of a private response table. -/
def tableWeight [TopologicalSpace Θ] [Fintype X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (B : ℕ) (θ : Fin n → Θ)
    (resp : Fin B → Fin n → X → Y) : ℝ :=
  ∏ s : Fin B, ∏ j : Fin n, ∏ x : X, N.prob (θ j) x (resp s j x)

theorem tableWeight_nonneg [TopologicalSpace Θ] [Fintype X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (B : ℕ) (θ : Fin n → Θ)
    (resp : Fin B → Fin n → X → Y) :
    0 ≤ tableWeight N B θ resp :=
  prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ N.prob_nonneg _ _ _

theorem continuous_tableWeight [TopologicalSpace Θ] [Fintype X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (B : ℕ) (resp : Fin B → Fin n → X → Y) :
    Continuous fun θ : Fin n → Θ ↦ tableWeight N B θ resp :=
  cont_prod_aux _ _ fun _ _ ↦ cont_prod_aux _ _ fun j _ ↦
    cont_prod_aux _ _ fun x _ ↦ (N.continuous_prob x _).comp (continuous_apply j)

private theorem sum_stepWeight [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (θ : Fin n → Θ) :
    ∑ row : Fin n → X → Y, ∏ j : Fin n, ∏ x : X, N.prob (θ j) x (row j x) = 1 := by
  classical
  have hinner : ∀ j : Fin n, ∑ f : X → Y, ∏ x : X, N.prob (θ j) x (f x) = 1 := fun j ↦
    (Fintype.prod_sum fun x y ↦ N.prob (θ j) x y).symm.trans
      (prod_eq_one fun x _ ↦ N.sum_prob (θ j) x)
  exact (Fintype.prod_sum fun j (f : X → Y) ↦ ∏ x : X, N.prob (θ j) x (f x)).symm.trans
    (prod_eq_one fun j _ ↦ hinner j)

private theorem sum_stepWeight_eval [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (θ : Fin n → Θ) (j₀ : Fin n) (x₀ : X) (g : Y → ℝ) :
    ∑ row : Fin n → X → Y,
        (∏ j : Fin n, ∏ x : X, N.prob (θ j) x (row j x)) * g (row j₀ x₀) =
      ∑ y : Y, N.prob (θ j₀) x₀ y * g y := by
  classical
  let e : (Fin n × X → Y) ≃ (Fin n → X → Y) := Equiv.curry (Fin n) X Y
  rw [← Equiv.sum_comp e]
  have hprod : ∀ f : Fin n × X → Y,
      (∏ j : Fin n, ∏ x : X, N.prob (θ j) x (e f j x)) =
        ∏ p : Fin n × X, N.prob (θ p.1) p.2 (f p) :=
    fun f ↦ (Fintype.prod_prod_type fun p ↦ N.prob (θ p.1) p.2 (f p)).symm
  simp_rw [hprod]
  let p₀ : Fin n × X := (j₀, x₀)
  change ∑ f : Fin n × X → Y, (∏ p, N.prob (θ p.1) p.2 (f p)) * g (f p₀) = _
  have hsplit : ∀ f : Fin n × X → Y,
      (∏ p, N.prob (θ p.1) p.2 (f p)) * g (f p₀) =
        (N.prob (θ p₀.1) p₀.2 (f p₀) * g (f p₀)) *
          ∏ p ∈ univ.erase p₀, N.prob (θ p.1) p.2 (f p) := fun f ↦ by
    rw [← Finset.mul_prod_erase univ _ (mem_univ p₀)]
    ring
  simp_rw [hsplit]
  let w : (p : Fin n × X) → Y → ℝ := fun p y ↦
    if p = p₀ then N.prob (θ p₀.1) p₀.2 y * g y else N.prob (θ p.1) p.2 y
  have hw : ∀ f : Fin n × X → Y,
      (N.prob (θ p₀.1) p₀.2 (f p₀) * g (f p₀)) *
        (∏ p ∈ univ.erase p₀, N.prob (θ p.1) p.2 (f p)) =
      ∏ p : Fin n × X, w p (f p) := fun f ↦ by
    rw [← Finset.mul_prod_erase univ (fun p ↦ w p (f p)) (mem_univ p₀)]
    congr 1
    · simp [w]
    · exact prod_congr rfl fun p hp ↦ by simp [w, ne_of_mem_erase hp]
  refine (sum_congr rfl fun f _ ↦ hw f).trans ?_
  rw [← Fintype.prod_sum w, ← Finset.mul_prod_erase univ (fun p ↦ ∑ y, w p y) (mem_univ p₀)]
  have hrest : ∏ p ∈ univ.erase p₀, ∑ y, w p y = 1 :=
    prod_eq_one fun p hp ↦ by simp [w, ne_of_mem_erase hp, N.sum_prob]
  rw [hrest, mul_one]
  simp [w, p₀]

/-- The step-indexed response-table weights form a probability distribution for every `θ`. -/
theorem sum_tableWeight [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (B : ℕ) (θ : Fin n → Θ) :
    ∑ resp : Fin B → Fin n → X → Y, tableWeight N B θ resp = 1 := by
  unfold tableWeight
  exact (Fintype.prod_sum fun (_ : Fin B) (row : Fin n → X → Y) ↦
    ∏ j : Fin n, ∏ x : X, N.prob (θ j) x (row j x)).symm.trans
    (prod_eq_one fun _ _ ↦ sum_stepWeight N θ)

private theorem sum_tableWeight_succ [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (B : ℕ) (θ : Fin n → Θ)
    (G : (Fin n → X → Y) → (Fin B → Fin n → X → Y) → ℝ) :
    ∑ resp : Fin (B + 1) → Fin n → X → Y,
        tableWeight N (B + 1) θ resp * G (resp 0) (fun s ↦ resp s.succ) =
      ∑ row : Fin n → X → Y, (∏ j, ∏ x, N.prob (θ j) x (row j x)) *
        ∑ tail : Fin B → Fin n → X → Y, tableWeight N B θ tail * G row tail := by
  let e : ((Fin n → X → Y) × (Fin B → Fin n → X → Y)) ≃ (Fin (B + 1) → Fin n → X → Y) :=
    Fin.consEquiv fun _ ↦ Fin n → X → Y
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun row _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun tail _ ↦ ?_
  simp only [e, Fin.consEquiv_apply, tableWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- Exact expected-cost identity for coordinate simulation: averaging `simCoordTable` over private
oracle responses gives the coordinate-`i` query cost of `t` on `θ[i := θ_real]`. -/
theorem sum_tableWeight_expectedCost_simCoordTable [TopologicalSpace Θ] [Fintype X] [DecidableEq X]
    [Fintype Y]
    (N : ClassicalOracle Θ X Y) {n : ℕ} (o₀ : Out) (i : Fin n) :
    ∀ (B : ℕ) (t : OracleTree (Fin n × X) Y (Fin n → Out)), t.depth ≤ B →
      ∀ (θ : Fin n → Θ) (θ_real : Θ),
        ∑ resp, tableWeight N B θ resp * (simCoordTable o₀ i B resp t).expectedCost N θ_real =
          by classical exact t.coordCost N i (Function.update θ i θ_real)
  | B, leaf o, _, θ, _ => by
    simp [simCoordTable, coordCost]
  | 0, query _ _, hB, _, _ => by simp at hB
  | B + 1, query q next, hB, θ, θ_real => by
    classical
    simp only [depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff] at hB
    by_cases hqi : q.1 = i
    · have hfn : ∀ resp : Fin (B + 1) → Fin n → X → Y,
          (simCoordTable o₀ i (B + 1) resp (query q next)).expectedCost N θ_real =
            1 + ∑ y, N.prob θ_real q.2 y *
              (simCoordTable o₀ i B (fun s ↦ resp s.succ) (next y)).expectedCost N θ_real :=
        fun resp ↦ by simp [simCoordTable, hqi]
      simp_rw [hfn]
      rw [sum_tableWeight_succ N B θ (fun _ tail ↦
        1 + ∑ y, N.prob θ_real q.2 y *
          (simCoordTable o₀ i B tail (next y)).expectedCost N θ_real),
        ← sum_mul, sum_stepWeight N θ, one_mul]
      simp_rw [mul_add, mul_one, sum_add_distrib, sum_tableWeight N B θ, mul_sum]
      rw [sum_comm]
      have hsub : ∑ y, ∑ tail,
          tableWeight N B θ tail *
            (N.prob θ_real q.2 y *
              (simCoordTable o₀ i B tail (next y)).expectedCost N θ_real) =
          ∑ y, N.prob θ_real q.2 y *
            (next y).coordCost N i (Function.update θ i θ_real) :=
        sum_congr rfl fun y _ ↦ by
          simp_rw [← mul_left_comm (N.prob θ_real q.2 y), ← mul_sum]
          rw [sum_tableWeight_expectedCost_simCoordTable N o₀ i B (next y)
            (hB y (mem_univ y)) θ θ_real]
      rw [hsub]
      simp [coordCost, hqi]
    · have hfn : ∀ resp : Fin (B + 1) → Fin n → X → Y,
          (simCoordTable o₀ i (B + 1) resp (query q next)).expectedCost N θ_real =
            (simCoordTable o₀ i B (fun s ↦ resp s.succ)
              (next (resp 0 q.1 q.2))).expectedCost N θ_real :=
        fun resp ↦ by simp [simCoordTable, hqi]
      simp_rw [hfn]
      rw [sum_tableWeight_succ N B θ (fun row tail ↦
        (simCoordTable o₀ i B tail (next (row q.1 q.2))).expectedCost N θ_real)]
      simp_rw [fun (row : Fin n → X → Y) ↦ sum_tableWeight_expectedCost_simCoordTable N o₀ i B
        (next (row q.1 q.2)) (hB _ (mem_univ _)) θ θ_real]
      rw [sum_stepWeight_eval N θ q.1 q.2 fun y ↦
        (next y).coordCost N i (Function.update θ i θ_real)]
      simp [coordCost, hqi]

/-- Exact error-probability identity for coordinate simulation: averaging `simCoordTable` over
private oracle responses gives the coordinate-`i` error of `t` on `θ[i := θ_real]`. -/
theorem sum_tableWeight_errorProb_simCoordTable [TopologicalSpace Θ] [Fintype X] [DecidableEq X]
    [Fintype Y]
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) {n : ℕ} (o₀ : Out) (i : Fin n) :
    ∀ (B : ℕ) (t : OracleTree (Fin n × X) Y (Fin n → Out)), t.depth ≤ B →
      ∀ (θ : Fin n → Θ) (θ_real : Θ),
        ∑ resp, tableWeight N B θ resp * (simCoordTable o₀ i B resp t).errorProb N F θ_real =
          by classical exact t.errorProb (N.prod n) (coordTarget F i) (Function.update θ i θ_real)
  | B, leaf o, _, θ, θ_real => by
    classical
    simp [simCoordTable, errorProb_leaf, coordTarget, sum_tableWeight]
  | 0, query _ _, hB, _, _ => by simp at hB
  | B + 1, query q next, hB, θ, θ_real => by
    classical
    simp only [depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff] at hB
    by_cases hqi : q.1 = i
    · have hfn : ∀ resp : Fin (B + 1) → Fin n → X → Y,
          (simCoordTable o₀ i (B + 1) resp (query q next)).errorProb N F θ_real =
            ∑ y, N.prob θ_real q.2 y *
              (simCoordTable o₀ i B (fun s ↦ resp s.succ) (next y)).errorProb N F θ_real :=
        fun resp ↦ by simp [simCoordTable, hqi]
      simp_rw [hfn]
      rw [sum_tableWeight_succ N B θ (fun _ tail ↦
        ∑ y, N.prob θ_real q.2 y *
          (simCoordTable o₀ i B tail (next y)).errorProb N F θ_real),
        ← sum_mul, sum_stepWeight N θ, one_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      have hsub : ∑ y, ∑ tail,
          tableWeight N B θ tail *
            (N.prob θ_real q.2 y *
              (simCoordTable o₀ i B tail (next y)).errorProb N F θ_real) =
          ∑ y, N.prob θ_real q.2 y *
            (next y).errorProb (N.prod n) (coordTarget F i) (Function.update θ i θ_real) :=
        sum_congr rfl fun y _ ↦ by
          simp_rw [← mul_left_comm (N.prob θ_real q.2 y), ← mul_sum]
          rw [sum_tableWeight_errorProb_simCoordTable N F o₀ i B (next y)
            (hB y (mem_univ y)) θ θ_real]
      rw [hsub]
      simp [hqi]
    · have hfn : ∀ resp : Fin (B + 1) → Fin n → X → Y,
          (simCoordTable o₀ i (B + 1) resp (query q next)).errorProb N F θ_real =
            (simCoordTable o₀ i B (fun s ↦ resp s.succ)
              (next (resp 0 q.1 q.2))).errorProb N F θ_real :=
        fun resp ↦ by simp [simCoordTable, hqi]
      simp_rw [hfn]
      rw [sum_tableWeight_succ N B θ (fun row tail ↦
        (simCoordTable o₀ i B tail (next (row q.1 q.2))).errorProb N F θ_real)]
      simp_rw [fun (row : Fin n → X → Y) ↦ sum_tableWeight_errorProb_simCoordTable N F o₀ i B
        (next (row q.1 q.2)) (hB _ (mem_univ _)) θ θ_real]
      rw [sum_stepWeight_eval N θ q.1 q.2 fun y ↦
        (next y).errorProb (N.prod n) (coordTarget F i) (Function.update θ i θ_real)]
      simp [hqi]


end SimTable

end OracleTree

namespace ClassicalAlg

section RepeatN

variable {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype X] [Fintype Y]
  [MeasurableSpace Out]

omit [Fintype X] in
theorem errorProbAt_seqFirst_coord [Finite X] {n : ℕ} (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out))
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (i : Fin (n + 1)) (θ : Fin (n + 1) → Θ) :
    (seqFirst π₁ π₂).errorProbAt (N.prod (n + 1)) (coordTarget F i) θ =
      Fin.cases (π₁.errorProbAt N F (θ 0))
        (fun j ↦ π₂.errorProbAt (N.prod n) (coordTarget F j) (fun l ↦ θ l.succ)) i := by
  simp_rw [errorProbAt_eq_integral]
  change ∫ p : π₁.Seed × π₂.Seed, _ ∂((π₁.law : Measure _).prod (π₂.law : Measure _)) = _
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hpt : ∀ p : π₁.Seed × π₂.Seed,
        ((seqFirst π₁ π₂).tree p).errorProb (N.prod (n + 1)) (coordTarget F 0) θ =
          (π₁.tree p.1).errorProb N F (θ 0) := fun ⟨r₁, r₂⟩ ↦ by
      rw [tree_seqFirst]
      rw [OracleTree.errorProb_bind_const_map (S := F (θ 0)) (N.prod (n + 1))
        ((π₁.tree r₁).onCoord 0) (π₂.tree r₂).shiftCoords
        (fun o₁ o₂ ↦ Fin.cons o₁ o₂) (coordTarget F 0) θ (fun _ _ ↦ Iff.rfl)]
      induction π₁.tree r₁ with
      | leaf _ => classical simp [OracleTree.errorProb_leaf]
      | query x next ih =>
        simp only [OracleTree.onCoord_query, OracleTree.errorProb_query]
        exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ 0) x y * ·) (ih y)
    have hcongr : ∫ p : π₁.Seed × π₂.Seed,
        ((seqFirst π₁ π₂).tree p).errorProb (N.prod (n + 1)) (coordTarget F 0) θ
        ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) =
        ∫ p : π₁.Seed × π₂.Seed,
          ((π₁.tree p.1).errorProb N F (θ 0)) * (fun _ : π₂.Seed ↦ (1 : ℝ)) p.2
        ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ (hpt p).trans (mul_one _).symm)
    rw [hcongr]
    rw [integral_prod_mul (fun r₁ ↦ (π₁.tree r₁).errorProb N F (θ 0)) (fun _ ↦ (1 : ℝ))]
    simp
  · have hpt : ∀ p : π₁.Seed × π₂.Seed,
        ((seqFirst π₁ π₂).tree p).errorProb (N.prod (n + 1)) (coordTarget F j.succ) θ =
          (π₂.tree p.2).errorProb (N.prod n) (coordTarget F j) (fun l ↦ θ l.succ) :=
      fun ⟨r₁, r₂⟩ ↦ by
        rw [tree_seqFirst]
        rw [OracleTree.errorProb_bind_snd_map (S := coordTarget F j fun l ↦ θ l.succ)
          (N.prod (n + 1)) ((π₁.tree r₁).onCoord 0) (π₂.tree r₂).shiftCoords
          (fun o₁ o₂ ↦ Fin.cons o₁ o₂) (coordTarget F j.succ) θ (fun _ _ ↦ Iff.rfl)]
        induction π₂.tree r₂ with
        | leaf _ => classical simp [OracleTree.errorProb_leaf]
        | query q next ih =>
          simp only [OracleTree.shiftCoords_query, OracleTree.errorProb_query]
          exact sum_congr rfl fun y _ ↦ congrArg (N.prob (θ q.1.succ) q.2 y * ·) (ih y)
    have hcongr : ∫ p : π₁.Seed × π₂.Seed,
        ((seqFirst π₁ π₂).tree p).errorProb (N.prod (n + 1)) (coordTarget F j.succ) θ
        ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) =
        ∫ p : π₁.Seed × π₂.Seed,
          (fun _ : π₁.Seed ↦ (1 : ℝ)) p.1 *
            ((π₂.tree p.2).errorProb (N.prod n) (coordTarget F j) (fun l ↦ θ l.succ))
        ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ (hpt p).trans (one_mul _).symm)
    rw [hcongr]
    rw [integral_prod_mul (fun _ ↦ (1 : ℝ))
      (fun r₂ ↦ (π₂.tree r₂).errorProb (N.prod n) (coordTarget F j) (fun l ↦ θ l.succ))]
    simp


omit [Fintype X] in
/-- Sequential `n`-fold repetition `π^{\otimes n}` running `n` independent copies of `π` on the `n`
oracles (`Proof_additivity.tex:27, 90`, `Proof_algorithms.tex:20, 60`). -/
noncomputable def repeatN [Finite X] (π : ClassicalAlg.{w} X Y Out) :
    (n : ℕ) → ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out)
  | 0 => const Fin.elim0
  | n + 1 => seqFirst π (π.repeatN n)

theorem expectedCost_repeatN [CompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    ∀ {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ),
      (π.repeatN n).expectedCost (N.prod n) (piProb μ) =
        ∑ i : Fin n, π.expectedCost N (μ i) := by
  intro n
  induction n with
  | zero =>
    intro μ
    rw [repeatN, ClassicalAlg.expectedCost_const Fin.elim0 (N.prod 0) (piProb μ)]
    simp
  | succ n ih =>
    intro μ
    rw [repeatN, expectedCost_seqFirst π (π.repeatN n) N, ih, Fin.sum_univ_succ]

theorem varianceCost_repeatN [CompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    ∀ {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ),
      (π.repeatN n).varianceCost (N.prod n) (piProb μ) =
        ∑ i : Fin n, π.varianceCost N (μ i) := by
  intro n
  induction n with
  | zero =>
    intro μ
    have hsq : ∀ θ,
        (const.{w} (X := Fin 0 × X) (Y := Y) (Fin.elim0 : Fin 0 → Out)).expectedSqCostAt
          (N.prod 0) θ = 0 :=
      fun θ ↦ by
        rw [ClassicalAlg.expectedSqCostAt_eq_sum, ClassicalAlg.const_eq_ofTree,
          ClassicalAlg.bound_ofTree, OracleTree.depth_leaf]
        simp
    rw [repeatN, ClassicalAlg.varianceCost_eq_sub, ClassicalAlg.expectedCost_const,
      ClassicalAlg.expectedSqCost_eq_integral]
    simp [hsq]
  | succ n ih =>
    intro μ
    rw [repeatN, varianceCost_seqFirst π (π.repeatN n) N, ih, Fin.sum_univ_succ]

omit [Fintype X] in
theorem errorProbAt_repeatN_coord [Finite X] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) :
    ∀ {n : ℕ} (i : Fin n) (θ : Fin n → Θ),
      (π.repeatN n).errorProbAt (N.prod n) (coordTarget F i) θ = π.errorProbAt N F (θ i) := by
  intro n
  induction n with
  | zero => intro i _; exact Fin.elim0 i
  | succ n ih =>
    intro i θ
    rw [repeatN, errorProbAt_seqFirst_coord π (π.repeatN n) N F]
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact ih j (fun l ↦ θ l.succ)

omit [Fintype X] in
theorem distErrorProb_repeatN_coord [Finite X] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty Out] (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    {F : Θ → Set Out} (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1})
    {n : ℕ} (i : Fin n) (μ : Fin n → ProbabilityMeasure Θ) :
    (π.repeatN n).distErrorProb (N.prod n) (coordTarget F i) (piProb μ) =
      π.distErrorProb N F (μ i) := by
  simp_rw [distErrorProb_eq_integral]
  simp_rw [π.errorProbAt_repeatN_coord N F i, coe_piProb]
  have hmp := MeasureTheory.measurePreserving_eval (fun j ↦ (μ j : Measure Θ)) i
  have hint := π.integrable_errorProbAt N hF (μ i)
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)]

omit [Fintype X] in
/-- Union-bound estimate on the joint `n`-instance error probability of `π.repeatN n`. -/
theorem errorProbAt_repeatN_joint_le [Finite X] [SecondCountableTopology Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) {n : ℕ} (θ : Fin n → Θ) :
    (π.repeatN n).errorProbAt (N.prod n) (jointTarget F n) θ ≤
      ∑ i : Fin n, π.errorProbAt N F (θ i) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hF_coord : ∀ i : Fin n,
      MeasurableSet {p : (Fin n → Θ) × (Fin n → Out) | p.2 ∈ coordTarget F i p.1} := fun i ↦
    by
      change MeasurableSet ((fun p : (Fin n → Θ) × (Fin n →
        Out) ↦ (p.1 i, p.2 i)) ⁻¹' {q | q.2 ∈ F q.1})
      exact hF.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hF_joint :
      MeasurableSet {p : (Fin n → Θ) × (Fin n → Out) | p.2 ∈ jointTarget F n p.1} := by
    have heq : {p : (Fin n → Θ) × (Fin n → Out) | p.2 ∈ jointTarget F n p.1} =
        ⋂ i : Fin n, {p | p.2 ∈ coordTarget F i p.1} := by
      ext ⟨θ, o⟩; simp [mem_jointTarget_iff, mem_coordTarget_iff]
    rw [heq]
    exact MeasurableSet.iInter hF_coord
  have hle : (π.repeatN n).errorProbAt (N.prod n) (jointTarget F n) θ ≤
      ∑ i : Fin n, (π.repeatN n).errorProbAt (N.prod n) (coordTarget F i) θ := by
    simp_rw [errorProbAt_eq_integral]
    rw [← integral_finsetSum _ fun i _ ↦
      (π.repeatN n).integrable_tree_errorProb_seed (N.prod n) (hF_coord i) θ]
    exact integral_mono ((π.repeatN n).integrable_tree_errorProb_seed (N.prod n) hF_joint θ)
      (integrable_finsetSum _ fun i _ ↦
        (π.repeatN n).integrable_tree_errorProb_seed (N.prod n) (hF_coord i) θ)
      fun r ↦ OracleTree.errorProb_joint_le_sum_coord N F θ _
  refine hle.trans_eq ?_
  exact sum_congr rfl fun i _ ↦ π.errorProbAt_repeatN_coord N F i θ

end RepeatN

section Simulation

variable {Θ : Type u} {X : Type v} {Y : Type v'} {Out : Type*}
  [TopologicalSpace Θ] [CompactSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [Fintype X] [Fintype Y] [MeasurableSpace Out]

/-- Map a real-oracle answer sequence `ys : List Y` back to the full `n`-oracle answer sequence
under coordinate simulation of skeleton `s` with private response table `resp`. -/
private def simFullPath {n : ℕ} (i : Fin n) :
    (B : ℕ) → (Fin B → Fin n → X → Y) → OracleTree (Fin n × X) Y Unit → List Y →
      Option (List Y)
  | _, _, .leaf (), [] => some []
  | _, _, .leaf (), _ :: _ => none
  | 0, _, .query _ _, _ => none
  | B + 1, resp, .query q next, ys =>
      if q.1 = i then
        match ys with
        | [] => none
        | y :: rest => (simFullPath i B (fun s ↦ resp s.succ) (next y) rest).map (y :: ·)
      else
        let y₀ := resp 0 q.1 q.2
        (simFullPath i B (fun s ↦ resp s.succ) (next y₀) ys).map (y₀ :: ·)

omit [Fintype X] [TopologicalSpace Θ] [CompactSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Out] in
private theorem outputOr_simCoordTable {n : ℕ} (o₀ d : Out) (i : Fin n) :
    ∀ (B : ℕ) (resp : Fin B → Fin n → X → Y)
      (t : OracleTree (Fin n × X) Y (Fin n → Out)), t.depth ≤ B →
      ∀ (ys : List Y),
        (OracleTree.simCoordTable o₀ i B resp t).outputOr d ys =
          match simFullPath i B resp t.skeleton ys with
          | some full => (t.outputOr (fun _ ↦ d) full) i
          | none => d
  | B, _, .leaf o, _, [] => by cases B <;> rfl
  | B, _, .leaf o, _, _ :: _ => by cases B <;> rfl
  | 0, _, .query _ _, hB, _ => by simp at hB
  | B + 1, resp, .query q next, hB, ys => by
    simp only [OracleTree.depth_query, Nat.add_le_add_iff_right, Finset.sup_le_iff] at hB
    simp only [OracleTree.simCoordTable, OracleTree.skeleton, OracleTree.map, simFullPath]
    by_cases hqi : q.1 = i
    · simp only [hqi, ↓reduceIte]
      cases ys with
      | nil => rfl
      | cons y rest =>
        rw [OracleTree.outputOr,
          outputOr_simCoordTable o₀ d i B _ (next y) (hB y (mem_univ y)) rest]
        change (match simFullPath i B (fun s ↦ resp s.succ) (next y).skeleton rest with
            | some full => ((next y).outputOr (fun _ ↦ d) full) i | none => d) =
          match (simFullPath i B (fun s ↦ resp s.succ) (next y).skeleton rest).map (y :: ·) with
          | some full => ((OracleTree.query q next).outputOr (fun _ ↦ d) full) i | none => d
        cases simFullPath i B (fun s ↦ resp s.succ) (next y).skeleton rest <;> rfl
    · simp only [hqi, ↓reduceIte]
      let y₀ := resp 0 q.1 q.2
      rw [outputOr_simCoordTable o₀ d i B _ (next y₀) (hB y₀ (mem_univ y₀)) ys]
      change (match simFullPath i B (fun s ↦ resp s.succ) (next y₀).skeleton ys with
          | some full => ((next y₀).outputOr (fun _ ↦ d) full) i | none => d) =
        match (simFullPath i B (fun s ↦ resp s.succ) (next y₀).skeleton ys).map (y₀ :: ·) with
        | some full => ((OracleTree.query q next).outputOr (fun _ ↦ d) full) i | none => d
      cases simFullPath i B (fun s ↦ resp s.succ) (next y₀).skeleton ys <;> rfl

/-- Simulate an `n`-oracle algorithm `π_n` on a single instance at slot `i : Fin n`, privately
sampling the remaining coordinates from `μ` and their oracle answers from `N`
(`Proof_additivity.tex:10–16, 56–61`). -/
noncomputable def simulateCoord {n : ℕ} (π : OracleAlgN Θ X Y Out n)
    (N : ClassicalOracle Θ X Y) (μ : Fin n → ProbabilityMeasure Θ) (o₀ : Out) (i : Fin n) :
    OracleAlg Θ X Y Out := by
  classical
  let Resp := Fin π.bound → Fin n → X → Y
  let mResp : MeasurableSpace Resp := ⊤
  have : MeasurableSingletonClass Resp := ⟨fun _ ↦ trivial⟩
  let mParam : Measure (Fin n → Θ) := (piProb μ : Measure (Fin n → Θ))
  let mJoint : Measure ((Fin n → Θ) × Resp) :=
    ∑ resp : Resp,
      (mParam.withDensity fun θ ↦ ENNReal.ofReal (OracleTree.tableWeight N π.bound θ resp)).prod
        (Measure.dirac resp)
  have hmJoint_prob : IsProbabilityMeasure mJoint := ⟨by
    dsimp only [mJoint]
    rw [measure_sum_apply']
    simp only [measure_prod_univ', measure_univ, mul_one,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← lintegral_finsetSum _ fun resp _ ↦
      (OracleTree.continuous_tableWeight N π.bound resp).measurable.ennreal_ofReal]
    have h1 : ∀ θ, ∑ resp : Resp, ENNReal.ofReal (OracleTree.tableWeight N π.bound θ resp) = 1 :=
      fun θ ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun resp _ ↦
          OracleTree.tableWeight_nonneg N π.bound θ resp,
          OracleTree.sum_tableWeight N π.bound θ, ENNReal.ofReal_one]
    rw [lintegral_congr h1]
    simp [mParam]⟩
  let Snew : Type (max u v v') := π.Seed × ((Fin n → Θ) × Resp)
  exact
    { bound := π.bound
      Seed := Snew
      instMeas := inferInstance
      law := ⟨(π.law : Measure π.Seed).prod mJoint, inferInstance⟩
      tree := fun p ↦ OracleTree.simCoordTable o₀ i π.bound p.2.2 (π.tree p.1)
      depth_le := fun p ↦ OracleTree.depth_simCoordTable_le o₀ i π.bound p.2.2 (π.tree p.1)
      measurableSet_skeleton := fun s ↦ by
        classical
        have hsk_of : ∀ (B : ℕ) (resp : Fin B → Fin n → X → Y),
            ∃ f : OracleTree (Fin n × X) Y Unit → OracleTree X Y Unit,
              ∀ t : OracleTree (Fin n × X) Y (Fin n → Out),
                (OracleTree.simCoordTable o₀ i B resp t).skeleton = f t.skeleton := by
          intro B
          induction B with
          | zero =>
            intro _
            exact ⟨fun _ ↦ .leaf (), fun t ↦ by cases t <;> rfl⟩
          | succ B ih =>
            intro resp
            obtain ⟨f, hf⟩ := ih (fun s ↦ resp s.succ)
            refine ⟨fun u ↦ match u with
              | .leaf () => .leaf ()
              | .query q next =>
                  if q.1 = i then .query q.2 fun y ↦ f (next y)
                  else f (next (resp 0 q.1 q.2)),
              fun t ↦ ?_⟩
            cases t with
            | leaf _ => rfl
            | query q next =>
              simp only [OracleTree.simCoordTable, OracleTree.skeleton_query]
              split_ifs
              · simp only [OracleTree.skeleton_query]
                exact congrArg (OracleTree.query q.2) (funext fun y ↦ hf (next y))
              · exact hf _
        obtain ⟨f, hf⟩ := Classical.axiomOfChoice (hsk_of π.bound)
        let pairs := (OracleTree.skeletonsLe π.bound ×ˢ (univ : Finset Resp)).filter
          fun q ↦ f q.2 q.1 = s
        have heq : {p : Snew |
            (OracleTree.simCoordTable o₀ i π.bound p.2.2 (π.tree p.1)).skeleton = s} =
            ⋃ q ∈ pairs, {r | (π.tree r).skeleton = q.1} ×ˢ
              ((Set.univ : Set (Fin n → Θ)) ×ˢ ({q.2} : Set Resp)) := by
          ext ⟨r, θ, resp⟩
          have hmem : ((π.tree r).skeleton, resp) ∈
              OracleTree.skeletonsLe π.bound ×ˢ (univ : Finset Resp) :=
            mem_product.mpr ⟨(OracleTree.mem_skeletonsLe_iff _ _).mpr
              (by simpa using π.depth_le r), mem_univ resp⟩
          simp only [Set.mem_ofPred_eq, hf resp (π.tree r), Set.mem_iUnion]
          exact ⟨fun h ↦ ⟨((π.tree r).skeleton, resp), mem_filter.mpr ⟨hmem, h⟩, rfl, trivial, rfl⟩,
            fun ⟨q, hq, h1, _, h2⟩ ↦ by
              change (π.tree r).skeleton = q.1 at h1
              change resp = q.2 at h2
              rw [h1, h2]
              exact (mem_filter.mp hq).2⟩
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun q _ ↦
          (π.measurableSet_skeleton q.1).prod (MeasurableSet.univ.prod (measurableSet_singleton _))
      measurable_outputOr := fun d ys ↦ by
        classical
        intro E hE
        let pairs : Finset (OracleTree (Fin n × X) Y Unit × Resp) :=
          OracleTree.skeletonsLe (X := Fin n × X) (Y := Y) π.bound ×ˢ (univ : Finset Resp)
        have hno_trunc : ∀ (r : π.Seed) (resp : Resp),
            (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)).outputOr d ys =
              match simFullPath i π.bound resp (π.tree r).skeleton ys with
              | some full => ((π.tree r).outputOr (fun _ ↦ d) full) i
              | none => d := fun r resp ↦
          outputOr_simCoordTable o₀ d i π.bound resp (π.tree r) (π.depth_le r) ys
        have heq : (fun p : Snew ↦
            (OracleTree.simCoordTable o₀ i π.bound p.2.2 (π.tree p.1)).outputOr d ys) ⁻¹' E =
            ⋃ q ∈ pairs,
              ({r | (π.tree r).skeleton = q.1} ×ˢ
                ((Set.univ : Set (Fin n → Θ)) ×ˢ ({q.2} : Set Resp))) ∩
              match simFullPath i π.bound q.2 q.1 ys with
              | some full => {p : Snew | ((π.tree p.1).outputOr (fun _ ↦ d) full) i ∈ E}
              | none => {p : Snew | d ∈ E} := by
          ext ⟨r, θ, resp⟩
          have hm : ((π.tree r).skeleton, resp) ∈ pairs :=
            mem_product.mpr ⟨(OracleTree.mem_skeletonsLe_iff _ _).mpr
              (by simpa using π.depth_le r), mem_univ _⟩
          simp only [Set.mem_preimage, hno_trunc, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro h
            refine ⟨_, hm, ⟨rfl, trivial, rfl⟩, ?_⟩
            dsimp only
            cases hs : simFullPath i π.bound resp (π.tree r).skeleton ys <;>
              simpa [hs] using h
          · rintro ⟨⟨u, rp⟩, _, ⟨hu, _, hrp⟩, h⟩
            change (π.tree r).skeleton = u at hu
            change resp = rp at hrp
            dsimp only at h
            change (match simFullPath i π.bound resp (π.tree r).skeleton ys with
              | some full => ((π.tree r).outputOr (fun _ ↦ d) full) i | none => d) ∈ E
            rw [hu, hrp]
            cases hs : simFullPath i π.bound rp u ys <;> simpa [hs] using h
        rw [heq]
        refine Finset.measurableSet_biUnion _ fun q _ ↦
          ((π.measurableSet_skeleton q.1).prod
            (MeasurableSet.univ.prod (measurableSet_singleton _))).inter ?_
        cases simFullPath i π.bound q.2 q.1 ys with
        | none => exact MeasurableSet.const _
        | some full =>
          exact hE.preimage
            (((measurable_pi_apply i).comp (π.measurable_outputOr _ full)).comp measurable_fst) }

/-- General integral evaluation for `simulateCoord`. -/
private theorem integral_simulateCoord {n : ℕ} (π : OracleAlgN Θ X Y Out n)
    (N : ClassicalOracle Θ X Y) (μ : Fin n → ProbabilityMeasure Θ) (o₀ : Out) (i : Fin n)
    (g : OracleTree X Y Out → ℝ) {C : ℝ} (hnn : ∀ t, 0 ≤ g t) (hbd : ∀ t, g t ≤ C)
    (hm : ∀ resp, Measurable fun r : π.Seed ↦
      g (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r))) :
    ∫ p, g (((π.simulateCoord N μ o₀ i).tree) p) ∂((π.simulateCoord N μ o₀ i).law : Measure _) =
      ∫ θ : Fin n → Θ,
        (∫ r : π.Seed,
          (by
            classical
            exact ∑ resp, OracleTree.tableWeight N π.bound θ resp *
              g (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)))
          ∂(π.law : Measure π.Seed))
        ∂(piProb μ : Measure (Fin n → Θ)) := by
  classical
  let Resp := Fin π.bound → Fin n → X → Y
  let mResp : MeasurableSpace Resp := ⊤
  have hsingR : MeasurableSingletonClass Resp := ⟨fun _ ↦ trivial⟩
  let mParam : Measure (Fin n → Θ) := (piProb μ : Measure (Fin n → Θ))
  let mW : Resp → Measure (Fin n → Θ) := fun resp ↦
    mParam.withDensity fun θ ↦ ENNReal.ofReal (OracleTree.tableWeight N π.bound θ resp)
  have hfinW : ∀ resp : Resp, IsFiniteMeasure (mW resp) := fun resp ↦ ⟨by
    simp only [mW, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ θ, ENNReal.ofReal (OracleTree.tableWeight N π.bound θ resp) ∂mParam
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂mParam := lintegral_mono fun θ ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            rw [← OracleTree.sum_tableWeight N π.bound θ]
            exact single_le_sum (fun rp _ ↦ OracleTree.tableWeight_nonneg N π.bound θ rp)
              (mem_univ resp))
      _ < ⊤ := by simp [mParam]⟩
  let mJoint : Measure ((Fin n → Θ) × Resp) :=
    ∑ resp : Resp, (mW resp).prod (Measure.dirac resp)
  have : IsFiniteMeasure mJoint := ⟨by
    dsimp only [mJoint]
    rw [measure_sum_apply']
    simp only [measure_prod_univ', measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun resp _ ↦ measure_lt_top (mW resp) Set.univ⟩
  let F : π.Seed × ((Fin n → Θ) × Resp) → ℝ :=
    fun p ↦ g (OracleTree.simCoordTable o₀ i π.bound p.2.2 (π.tree p.1))
  have hFm : Measurable F := by
    classical
    have hsum : F = fun p ↦ ∑ resp : Resp,
        (if p.2.2 = resp then (1 : ℝ) else 0) *
          g (OracleTree.simCoordTable o₀ i π.bound resp (π.tree p.1)) := by
      ext ⟨r, θ, rp⟩; simp [F]
    rw [hsum]
    refine Finset.measurable_sum _ fun resp _ ↦ ?_
    have h1 : Measurable fun p : π.Seed × ((Fin n → Θ) × Resp) ↦
        if p.2.2 = resp then (1 : ℝ) else 0 :=
      Measurable.ite
        ((@measurableSet_singleton Resp mResp hsingR resp).preimage
          (measurable_snd.comp measurable_snd)) measurable_const measurable_const
    exact h1.mul ((hm resp).comp measurable_fst)
  have hFint : Integrable F ((π.law : Measure π.Seed).prod mJoint) :=
    Integrable.of_bound hFm.aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hnn _)]
        exact (hbd _).trans (le_max_left C 0))
  change ∫ p, F p ∂((π.law : Measure π.Seed).prod mJoint) = _
  rw [integral_prod_symm F hFint]
  have hinner_const : ∀ p₂ : (Fin n → Θ) × Resp,
      ∫ r, F (r, p₂) ∂(π.law : Measure π.Seed) =
        ∫ r, g (OracleTree.simCoordTable o₀ i π.bound p₂.2 (π.tree r))
          ∂(π.law : Measure π.Seed) := fun _ ↦ rfl
  let H : Resp → ℝ := fun resp ↦
    ∫ r, g (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)) ∂(π.law : Measure π.Seed)
  simp_rw [hinner_const]
  dsimp only [mJoint]
  rw [integral_finsetSum_measure fun resp _ ↦ by
    have : IsFiniteMeasure ((mW resp).prod (Measure.dirac resp)) := inferInstance
    exact Integrable.of_bound
      ((@measurable_from_top Resp ℝ _ H).comp measurable_snd).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun p₂ ↦ by
        have h0 : 0 ≤ H p₂.2 := integral_nonneg fun _ ↦ hnn _
        rw [Real.norm_of_nonneg h0]
        calc H p₂.2 ≤ ∫ _, max C 0 ∂(π.law : Measure π.Seed) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ hnn _) (integrable_const _)
                (Eventually.of_forall fun _ ↦ (hbd _).trans (le_max_left C 0))
          _ = max C 0 := by simp)]
  have heach : ∀ resp : Resp,
      ∫ p₂ : (Fin n → Θ) × Resp, H p₂.2 ∂((mW resp).prod (Measure.dirac resp)) =
        ∫ θ, OracleTree.tableWeight N π.bound θ resp * H resp ∂mParam := fun resp ↦ by
    have h1mul : (fun p₂ : (Fin n → Θ) × Resp ↦ H p₂.2) =
        fun p₂ ↦ (fun _ : Fin n → Θ ↦ (1 : ℝ)) p₂.1 * H p₂.2 := funext fun _ ↦ (one_mul _).symm
    rw [h1mul, integral_prod_mul (fun _ : Fin n → Θ ↦ (1 : ℝ)) H,
      @integral_dirac Resp ℝ _ _ _ mResp hsingR H resp]
    simp only [integral_const, smul_eq_mul, mul_one, mW, Measure.real,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint_w : Integrable (fun θ ↦ OracleTree.tableWeight N π.bound θ resp) mParam :=
      (OracleTree.continuous_tableWeight N π.bound resp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_mul_const,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun θ ↦ OracleTree.tableWeight_nonneg N π.bound θ resp)
        hint_w.aestronglyMeasurable]
  refine (sum_congr rfl fun resp _ ↦ heach resp).trans ?_
  rw [← integral_finsetSum _ fun resp _ ↦
    ((OracleTree.continuous_tableWeight N π.bound resp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [H]
  simp_rw [← integral_const_mul]
  rw [integral_finsetSum _ fun resp _ ↦
    (Integrable.of_bound (hm resp).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hnn _)]
        exact (hbd _).trans (le_max_left C 0))).const_mul _]

omit [CompactSpace Θ] [BorelSpace Θ] in
/-- Updating slot `i` of `θ ~ piProb μ` with independent `θ_i ~ μ i` preserves `piProb μ`. -/
private theorem integral_update_piProb {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ) (i : Fin n)
    {f : (Fin n → Θ) → ℝ} (hf : Integrable f (piProb μ : Measure (Fin n → Θ))) :
    ∫ θ_i : Θ, (∫ θ : Fin n → Θ, (by classical exact f (Function.update θ i θ_i))
      ∂(piProb μ : Measure (Fin n → Θ))) ∂(μ i : Measure Θ) =
      ∫ θ : Fin n → Θ, f θ ∂(piProb μ : Measure (Fin n → Θ)) := by
  classical
  let upd : Θ × (Fin n → Θ) → (Fin n → Θ) := fun p ↦ Function.update p.2 i p.1
  have hmp_upd : MeasurePreserving upd
      ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ)))
      (Measure.pi fun j ↦ (μ j : Measure Θ)) := by
    let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Θ) (· = i)
    have hmpSub := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun j : Fin n ↦ (μ j : Measure Θ)) (· = i)
    let ftEq : Fintype {k : Fin n // k = i} := Subtype.fintype (· = i)
    let mEq := @Measure.pi {k : Fin n // k = i} (fun _ ↦ Θ) ftEq _ fun j ↦ (μ j.1 : Measure Θ)
    let mNe := Measure.pi fun j : {k : Fin n // ¬(k = i)} ↦ (μ j.1 : Measure Θ)
    have hprojNe : MeasurePreserving (fun θ : Fin n → Θ ↦ (eSub θ).2)
        (Measure.pi fun j ↦ (μ j : Measure Θ)) mNe :=
      MeasureTheory.measurePreserving_snd.comp hmpSub
    let toEq : Θ → ∀ j : {k : Fin n // k = i}, Θ := fun x _ ↦ x
    have hmpEq : MeasurePreserving toEq (μ i : Measure Θ) mEq := by
      let _ : Unique {k : Fin n // k = i} :=
        ⟨⟨⟨i, rfl⟩⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
      have hmEq : mEq = @Measure.pi {k : Fin n // k = i} (fun _ ↦ Θ) Unique.fintype _
          fun _ ↦ (μ i : Measure Θ) := by
        dsimp only [mEq]
        have hft : ftEq = Unique.fintype := Subsingleton.elim _ _
        rw [hft]
        exact congrArg (@Measure.pi _ _ Unique.fintype _) (funext fun ⟨k, hk⟩ ↦ by subst hk; rfl)
      rw [hmEq]
      exact (MeasureTheory.measurePreserving_funUnique (μ i : Measure Θ)
        {k : Fin n // k = i}).symm
    have hprod : MeasurePreserving (Prod.map toEq (fun θ : Fin n → Θ ↦ (eSub θ).2))
        ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ))) (mEq.prod mNe) :=
      hmpEq.prod hprojNe
    dsimp only [mEq, mNe] at hprod
    have hcomp : MeasurePreserving (eSub.symm ∘ Prod.map toEq (fun θ ↦ (eSub θ).2))
        ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ)))
        (Measure.pi fun j ↦ (μ j : Measure Θ)) := hmpSub.symm.comp hprod
    convert hcomp using 1
    ext ⟨x, θ⟩ j
    simp only [upd, Function.comp_apply, Prod.map_apply, eSub,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      toEq]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [coe_piProb] at hf ⊢
  let mProd := (μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ))
  have hint_comp : Integrable (f ∘ upd) mProd :=
    hmp_upd.integrable_comp_of_integrable hf
  calc ∫ θ_i, (∫ θ, (f ∘ upd) (θ_i, θ) ∂(Measure.pi fun j ↦ (μ j : Measure Θ))) ∂(μ i : Measure Θ)
      = ∫ z, (f ∘ upd) z ∂mProd := (MeasureTheory.integral_prod (f ∘ upd) hint_comp).symm
    _ = ∫ θ, f θ ∂(Measure.map upd mProd) :=
        (integral_map hmp_upd.measurable.aemeasurable
          (by simpa [mProd, hmp_upd.map_eq] using hf.aestronglyMeasurable)).symm
    _ = ∫ θ, f θ ∂(Measure.pi fun j ↦ (μ j : Measure Θ)) := by rw [hmp_upd.map_eq]

/-- Sum of expected costs of simulated single-instance algorithms equals the `n`-fold expected cost
(`Proof_additivity.tex:17, 63–69`). -/
theorem sum_expectedCost_simulateCoord {n : ℕ} (π : OracleAlgN Θ X Y Out n)
    (N : ClassicalOracle Θ X Y) (μ : Fin n → ProbabilityMeasure Θ) (o₀ : Out) :
    ∑ i : Fin n, (π.simulateCoord N μ o₀ i).expectedCost N (μ i) =
      π.expectedCost (N.prod n) (piProb μ) := by
  classical
  have hcoord_cont : ∀ i : Fin n,
      Continuous fun θ : Fin n → Θ ↦
        ∫ r, (π.tree r).coordCost N i θ ∂(π.law : Measure π.Seed) := fun i ↦ by
    have hsk_cc : ∀ (t : OracleTree (Fin n × X) Y (Fin n → Out)) (θ : Fin n → Θ),
        t.coordCost N i θ = t.skeleton.coordCost N i θ := fun t θ ↦ by
      induction t with
      | leaf _ => rfl
      | query q next ih => simp [OracleTree.coordCost, ih]
    have hcont_s : ∀ s : OracleTree (Fin n × X) Y Unit,
        Continuous fun θ : Fin n → Θ ↦ s.coordCost N i θ := fun s ↦ by
      induction s with
      | leaf _ => exact continuous_const
      | query q next ih =>
        exact continuous_const.add (cont_sum_aux _ _ fun y _ ↦
          ((N.continuous_prob q.2 y).comp (continuous_apply q.1)).mul (ih y))
    have heq : (fun θ : Fin n → Θ ↦ ∫ r, (π.tree r).coordCost N i θ ∂(π.law : Measure π.Seed)) =
        fun θ ↦ ∑ s ∈ OracleTree.skeletonsLe π.bound,
          (π.law : Measure π.Seed).real {r | (π.tree r).skeleton = s} * s.coordCost N i θ := by
      ext θ
      have hpt : ∀ r, (π.tree r).coordCost N i θ =
          ∑ s ∈ OracleTree.skeletonsLe π.bound,
            ({r' | (π.tree r').skeleton = s}).indicator (fun _ ↦ s.coordCost N i θ) r := fun r ↦ by
        rw [Finset.sum_eq_single (π.tree r).skeleton]
        · simp [hsk_cc]
        · intro s _ hs; simp [Set.indicator_of_notMem, Ne.symm hs]
        · intro hn
          exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
      simp_rw [hpt]
      rw [integral_finsetSum _ fun s _ ↦
        (integrable_const _).indicator (π.measurableSet_skeleton s)]
      exact sum_congr rfl fun s _ ↦ by
        rw [integral_indicator_const _ (π.measurableSet_skeleton s), smul_eq_mul]
    rw [heq]
    exact cont_sum_aux _ _ fun s _ ↦ continuous_const.mul (hcont_s s)
  have heach : ∀ i : Fin n, (π.simulateCoord N μ o₀ i).expectedCost N (μ i) =
      ∫ θ : Fin n → Θ, (∫ r, (π.tree r).coordCost N i θ ∂(π.law : Measure π.Seed))
        ∂(piProb μ : Measure (Fin n → Θ)) := fun i ↦ by
    rw [expectedCost_eq_integral]
    simp_rw [← (π.simulateCoord N μ o₀ i).integral_expectedCost_eq]
    have hm : ∀ (θ_i : Θ) (resp : Fin π.bound → Fin n → X → Y),
        Measurable fun r : π.Seed ↦
          (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)).expectedCost N θ_i := by
      intro θ_i resp
      have hpt : (fun r ↦
          (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)).expectedCost N θ_i) =
          fun r ↦ ∑ s ∈ OracleTree.skeletonsLe π.bound,
            (if ((π.simulateCoord N μ o₀ i).tree (r, (fun j ↦ θ_i,
              resp))).skeleton
              = s then (1 : ℝ) else 0) * s.expectedCost N θ_i := by
        ext r
        let t' := OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)
        rw [Finset.sum_eq_single t'.skeleton]
        · have htr : ((π.simulateCoord N μ o₀ i).tree (r, (fun _ ↦ θ_i, resp))) = t' := rfl
          simp only [↓reduceIte, one_mul, htr, OracleTree.expectedCost_skeleton]; rfl
        · intro s _ hs
          have htr : ((π.simulateCoord N μ o₀ i).tree (r, (fun _ ↦ θ_i, resp))) = t' := rfl
          simp [htr, Ne.symm hs]
        · intro hn
          exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr
            (by simpa [t'] using OracleTree.depth_simCoordTable_le o₀ i π.bound resp (π.tree r))) hn
      rw [hpt]
      refine Finset.measurable_sum _ fun s _ ↦ ?_
      have hset : MeasurableSet {r : π.Seed |
          ((π.simulateCoord N μ o₀ i).tree (r, (fun _ ↦ θ_i, resp))).skeleton = s} :=
        ((π.simulateCoord N μ o₀ i).measurableSet_skeleton s).preimage
          ((measurable_id.prodMk measurable_const))
      exact (measurable_const.piecewise hset measurable_const).mul measurable_const
    have hstep : ∀ θ_i : Θ,
        ∫ p, ((π.simulateCoord N μ o₀ i).tree p).expectedCost N θ_i
          ∂((π.simulateCoord N μ o₀ i).law : Measure _) =
        ∫ θ, (∫ r, (π.tree r).coordCost N i (Function.update θ i θ_i)
          ∂(π.law : Measure π.Seed)) ∂(piProb μ : Measure _) := fun θ_i ↦ by
      have hclamp : ∀ p, ((π.simulateCoord N μ o₀ i).tree p).expectedCost N θ_i =
          min (((π.simulateCoord N μ o₀ i).tree p).expectedCost N θ_i) π.bound := fun p ↦
        (min_eq_left (((_ : OracleTree X Y Out).expectedCost_le_depth N θ_i).trans
          (by exact_mod_cast (π.simulateCoord N μ o₀ i).depth_le p))).symm
      have hcl_int : ∫ p, ((π.simulateCoord N μ o₀ i).tree p).expectedCost N θ_i
          ∂((π.simulateCoord N μ o₀ i).law : Measure _) =
          ∫ p, min (((π.simulateCoord N μ o₀ i).tree p).expectedCost N θ_i) π.bound
          ∂((π.simulateCoord N μ o₀ i).law : Measure _) :=
        integral_congr_ae (Eventually.of_forall hclamp)
      rw [hcl_int, integral_simulateCoord π N μ o₀ i (fun t ↦ min (t.expectedCost N θ_i) π.bound)
        (C := π.bound) (fun t ↦ le_min (t.expectedCost_nonneg N θ_i) (Nat.cast_nonneg _))
        (fun _ ↦ min_le_right _ _)
        (fun resp ↦ (hm θ_i resp).min measurable_const)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦
        integral_congr_ae (Eventually.of_forall fun r ↦ ?_))
      have hmin_eq : ∀ resp,
          min ((OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)).expectedCost N θ_i)
            π.bound =
          (OracleTree.simCoordTable o₀ i π.bound resp (π.tree r)).expectedCost N θ_i :=
        fun resp ↦ min_eq_left (((OracleTree.simCoordTable o₀ i π.bound resp (π.tree r))
          |>.expectedCost_le_depth N θ_i).trans
          (by exact_mod_cast OracleTree.depth_simCoordTable_le o₀ i π.bound resp (π.tree r)))
      simp_rw [hmin_eq]
      let _ : DecidableEq X := Classical.decEq X
      exact OracleTree.sum_tableWeight_expectedCost_simCoordTable N o₀ i π.bound (π.tree r)
        (π.depth_le r) θ θ_i
    simp_rw [hstep]
    exact integral_update_piProb μ i
      ((hcoord_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [heach]
  rw [← integral_finsetSum _ fun i _ ↦
    (hcoord_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [expectedCost_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hint_cc : ∀ i : Fin n,
      Integrable (fun r ↦ (π.tree r).coordCost N i θ) (π.law : Measure π.Seed) := fun i ↦ by
    have hsk_cc : ∀ t : OracleTree (Fin n × X) Y (Fin n → Out),
        t.coordCost N i θ = t.skeleton.coordCost N i θ := fun t ↦ by
      induction t with
      | leaf _ => rfl
      | query q next ih => simp [OracleTree.coordCost, ih]
    have heq : (fun r ↦ (π.tree r).coordCost N i θ) = fun r ↦
        ∑ s ∈ OracleTree.skeletonsLe π.bound,
          ({r' | (π.tree r').skeleton = s}).indicator (fun _ ↦ s.coordCost N i θ) r := by
      ext r
      rw [Finset.sum_eq_single (π.tree r).skeleton]
      · simp [hsk_cc]
      · intro s _ hs; simp [Set.indicator_of_notMem, Ne.symm hs]
      · intro hn
        exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
    rw [heq]
    exact integrable_finsetSum _ fun s _ ↦
      (integrable_const _).indicator (π.measurableSet_skeleton s)
  dsimp only
  rw [← integral_finsetSum _ fun i _ ↦ hint_cc i]
  simp_rw [OracleTree.sum_coordCost, π.integral_expectedCost_eq]

/-- Pointwise error probability of `simulateCoord i` at `θ_i ∈ Θ`. -/
theorem errorProbAt_simulateCoord {n : ℕ} (π : OracleAlgN Θ X Y Out n)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1})
    (μ : Fin n → ProbabilityMeasure Θ) (o₀ : Out) (i : Fin n) (θ_i : Θ) :
    (π.simulateCoord N μ o₀ i).errorProbAt N F θ_i =
      ∫ θ : Fin n → Θ,
        (by classical exact π.errorProbAt (N.prod n) (coordTarget F i) (Function.update θ i θ_i))
        ∂(piProb μ : Measure (Fin n → Θ)) := by
  classical
  have : Nonempty Out := ⟨o₀⟩
  rw [errorProbAt_eq_integral]
  rw [integral_simulateCoord π N μ o₀ i (fun t ↦ t.errorProb N F θ_i) (C := 1)
    (fun t ↦ t.errorProb_nonneg N F θ_i) (fun t ↦ t.errorProb_le_one N F θ_i)
    (fun resp ↦ by
      let emb : π.Seed → (π.simulateCoord N μ o₀ i).Seed × Θ :=
        fun r ↦ ((r, (fun _ ↦ θ_i, resp)), θ_i)
      have hemb : Measurable emb :=
        (measurable_id.prodMk measurable_const).prodMk measurable_const
      exact ((π.simulateCoord N μ o₀ i).measurable_tree_errorProb N hF).comp hemb)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦
    integral_congr_ae (Eventually.of_forall fun r ↦ ?_))
  let _ : DecidableEq X := Classical.decEq X
  exact OracleTree.sum_tableWeight_errorProb_simCoordTable N F o₀ i π.bound (π.tree r)
    (π.depth_le r) θ θ_i

/-- Distributional error of `simulateCoord i` under `μ i` equals coordinate-`i` error of `π` under
`piProb μ`. -/
theorem distErrorProb_simulateCoord {n : ℕ} (π : OracleAlgN Θ X Y Out n)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1})
    (μ : Fin n → ProbabilityMeasure Θ) (o₀ : Out) (i : Fin n) :
    (π.simulateCoord N μ o₀ i).distErrorProb N F (μ i) =
      π.distErrorProb (N.prod n) (coordTarget F i) (piProb μ) := by
  have : Nonempty Out := ⟨o₀⟩
  have hF_coord :
      MeasurableSet {p : (Fin n → Θ) × (Fin n → Out) | p.2 ∈ coordTarget F i p.1} :=
    by
      change MeasurableSet ((fun p : (Fin n → Θ) × (Fin n →
        Out) ↦ (p.1 i, p.2 i)) ⁻¹' {q | q.2 ∈ F q.1})
      exact hF.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  simp_rw [distErrorProb_eq_integral]
  simp_rw [π.errorProbAt_simulateCoord N hF μ o₀ i]
  exact integral_update_piProb μ i (π.integrable_errorProbAt (N.prod n) hF_coord (piProb μ))

end Simulation

end ClassicalAlg

end Papers.arxiv_2408_15570
