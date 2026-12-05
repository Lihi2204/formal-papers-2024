module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Feasibility of Finite-State Entropy and Mutual Information Estimation

Constructs explicit periodic-block empirical plug-in estimators to prove unconditional
nonemptiness of the feasible finite-state estimator sets defining `minimaxEntropyStates` and
`minimaxMutualInfoStates` (for all `1 ≤ n`, `1 ≤ m`, `0 < ε`, and `0 < δ`), formalizing the
baseline feasibility claim from Section 1 of Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- `exists_entropyEstimator_worstCaseErrProb_le`: for all `1 ≤ n`, `0 < ε`, `0 < δ`, there exists
  `0 < S` and an `S`-state entropy estimator with worst-case asymptotic `ε`-error at most `δ`.
- `exists_mutualInfoEstimator_worstCaseErrProb_le`: for all `1 ≤ n`, `1 ≤ m`, `0 < ε`, `0 < δ`,
  there exists `0 < S` and an `S`-state mutual information estimator with worst-case asymptotic
  `ε`-error at most `δ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal
open Filter InformationTheory

/-! ### 1. Word Distributions and Deterministic Machine Evolution -/

section WordEvolution

private def wordDist {α : Type*} (p : PMF α) : (t : ℕ) → PMF (Fin t → α)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (wordDist p t).bind fun xs ↦ p.map fun x ↦ Fin.snoc xs x

private def foldSteps {β α : Type*} (step : β → α → β) (s : β) :
    {k : ℕ} → (Fin k → α) → β
  | 0, _ => s
  | k + 1, xs => step (foldSteps step s (Fin.init xs)) (xs (Fin.last k))

private def detStepDist {β α : Type*} (step : β → α → β) (p : PMF α) (μ : PMF β) : PMF β :=
  μ.bind fun s ↦ p.map (step s)

private def detStateDist {β α : Type*} (init : β) (step : β → α → β) (p : PMF α) :
    ℕ → PMF β
  | 0 => PMF.pure init
  | t + 1 => detStepDist step p (detStateDist init step p t)

private lemma detStateDist_add {β α : Type*} (init : β) (step : β → α → β) (p : PMF α)
    (a b : ℕ) :
    detStateDist init step p (a + b) = (detStepDist step p)^[b] (detStateDist init step p a) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, detStateDist, ih, Function.iterate_succ_apply']

private lemma iterate_detStepDist {β α : Type*} (step : β → α → β) (p : PMF α)
    (μ : PMF β) (b : ℕ) :
    (detStepDist step p)^[b] μ = μ.bind fun s ↦ (wordDist p b).map (foldSteps step s) := by
  induction b with
  | zero => simp [wordDist, foldSteps, PMF.pure_map, PMF.bind_pure]
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [detStepDist, PMF.bind_bind, PMF.bind_map, PMF.map_bind, wordDist, PMF.map_comp]
    congr 1; funext s; congr 1; funext xs; dsimp only [Function.comp_def]
    congr 1; funext x; simp [foldSteps, Fin.init_snoc, Fin.snoc_last]

private lemma detMachine_stateDist {β α : Type*} {S : ℕ} (e : β ≃ Fin S)
    (init : β) (step : β → α → β) (p : PMF α) (t : ℕ) :
    ({ init := e init
       transition := fun s x ↦ PMF.pure (e (step (e.symm s) x)) } :
        FiniteStateMachine S α).stateDist p t =
      (detStateDist init step p t).map e := by
  induction t with
  | zero => rw [FiniteStateMachine.stateDist_zero, detStateDist, PMF.pure_map]
  | succ t ih =>
    rw [FiniteStateMachine.stateDist_succ, ih, detStateDist, detStepDist,
      PMF.bind_map, PMF.map_bind]
    congr 1; funext s; dsimp only [Function.comp_def]
    simp only [e.symm_apply_apply]; rw [PMF.map_comp]; exact PMF.bind_pure_comp (⇑e ∘ step s) p

private lemma sum_ite_pmf_map {β γ : Type*} [Fintype β] [Fintype γ]
    (μ : PMF β) (g : β → γ) (P : γ → Prop) [DecidablePred P] :
    ∑ c : γ, (if P c then ((μ.map g) c).toReal else 0) =
      ∑ b : β, (if P (g b) then (μ b).toReal else 0) := by
  classical
  have hmap : ∀ c : γ, ((μ.map g) c).toReal = ∑ b : β, if c = g b then (μ b).toReal else 0 := by
    intro c
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun b _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
    exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  calc ∑ c : γ, (if P c then ((μ.map g) c).toReal else 0)
      = ∑ c : γ, ∑ b : β, if P c then (if c = g b then (μ b).toReal else 0) else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hmap c]; by_cases hP : P c <;> simp [hP]
    _ = ∑ b : β, ∑ c : γ, if P c then (if c = g b then (μ b).toReal else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ b : β, (if P (g b) then (μ b).toReal else 0) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single (g b)]
          · by_cases hP : P (g b) <;> simp [hP]
          · intro c _ hc; by_cases hP : P c <;> simp [hP, hc]
          · intro hb; exact absurd (Finset.mem_univ (g b)) hb

private lemma sum_mul_pmf_bind {β γ : Type*} [Fintype β] [Fintype γ]
    (μ : PMF β) (ν : β → PMF γ) (F : γ → ℝ) :
    ∑ z : γ, ((μ.bind ν) z).toReal * F z =
      ∑ b : β, (μ b).toReal * ∑ z : γ, (ν b z).toReal * F z := by
  have h1 : ∀ z : γ, ((μ.bind ν) z).toReal * F z =
      ∑ b : β, (μ b).toReal * (ν b z).toReal * F z := fun z ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun b _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [ENNReal.toReal_mul]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_mul_wordDist_succ {α : Type*} [Fintype α] (p : PMF α) (k : ℕ)
    (F : (Fin (k + 1) → α) → ℝ) :
    ∑ xs : Fin (k + 1) → α, (wordDist p (k + 1) xs).toReal * F xs =
      ∑ xs : Fin k → α, (wordDist p k xs).toReal *
        ∑ x : α, (p x).toReal * F (Fin.snoc xs x) := by
  rw [wordDist, sum_mul_pmf_bind]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [← PMF.bind_pure_comp, sum_mul_pmf_bind]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single (Fin.snoc xs x)]
  · simp
  · intro z _ hz; simp [PMF.pure_apply, hz]
  · intro hz; exact absurd (Finset.mem_univ _) hz

end WordEvolution

/-! ### 2. Periodic-Block Empirical Machine -/

section EmpiricalBlockMachine

private def empCount {α : Type*} [DecidableEq α] {k : ℕ} (xs : Fin k → α) (y : α) : ℕ :=
  ∑ i : Fin k, if xs i = y then 1 else 0

private lemma empCount_le {α : Type*} [DecidableEq α] {k : ℕ} (xs : Fin k → α) (y : α) :
    empCount xs y ≤ k := by
  calc empCount xs y
      ≤ ∑ _ : Fin k, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = k := by simp

private lemma empCount_sum {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (xs : Fin k → α) :
    ∑ y : α, empCount xs y = k := by
  simp only [empCount]; rw [Finset.sum_comm]
  calc ∑ i : Fin k, ∑ y : α, (if xs i = y then 1 else 0)
      = ∑ _ : Fin k, (1 : ℕ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single (xs i)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hi; exact absurd (Finset.mem_univ (xs i)) hi
    _ = k := by simp

private abbrev EmpBlockState (α : Type*) (N : ℕ) : Type _ :=
  Fin N × (α → Fin (N + 1)) × (α → Fin (N + 1))

private def empCountsVec {α : Type*} [DecidableEq α] (N : ℕ) {k : ℕ} (hk : k ≤ N)
    (xs : Fin k → α) : α → Fin (N + 1) :=
  fun y ↦ ⟨empCount xs y, Nat.lt_succ_of_le ((empCount_le xs y).trans hk)⟩

private def incCount {α : Type*} [DecidableEq α] (N : ℕ) (c : α → Fin (N + 1)) (x : α) :
    α → Fin (N + 1) :=
  fun y ↦ if x = y then ⟨min ((c y).val + 1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ else c y

private def empBlockStep {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (s : EmpBlockState α N) (x : α) : EmpBlockState α N :=
  let cur' := incCount N s.2.1 x
  if h : s.1.val + 1 < N then (⟨s.1.val + 1, h⟩, cur', s.2.2) else (⟨0, hN⟩, (fun _ ↦ 0), cur')

private lemma foldSteps_empBlockStep_le {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (saved₀ : α → Fin (N + 1)) :
    ∀ (k : ℕ) (hk : k ≤ N) (xs : Fin k → α),
      foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), saved₀) xs =
        if hlt : k < N then (⟨k, hlt⟩, empCountsVec N hk xs, saved₀)
        else (⟨0, hN⟩, (fun _ ↦ 0), empCountsVec N hk xs)
  | 0, hk, xs => by
    have hlt : 0 < N := hN
    split_ifs; rw [foldSteps]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext y; ext; simp [empCountsVec, empCount]
  | k + 1, hk, xs => by
    have hlt' : k < N := Nat.lt_of_succ_le hk
    have ih' : foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), saved₀) (Fin.init xs) =
        (⟨k, hlt'⟩, empCountsVec N hlt'.le (Fin.init xs), saved₀) := by
      rw [foldSteps_empBlockStep_le hN saved₀ k hlt'.le (Fin.init xs)]; split_ifs; rfl
    rw [foldSteps, ih', empBlockStep]
    have hinc : incCount N (empCountsVec N hlt'.le (Fin.init xs)) (xs (Fin.last k)) =
        empCountsVec N hk xs := by
      funext y; ext
      have hcnt : empCount xs y =
          empCount (Fin.init xs) y + if xs (Fin.last k) = y then 1 else 0 := by
        have hsnoc : empCount (Fin.snoc (Fin.init xs) (xs (Fin.last k))) y =
            empCount (Fin.init xs) y + if xs (Fin.last k) = y then 1 else 0 := by
          simp only [empCount, Fin.sum_univ_castSucc, Fin.snoc_last]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
        rwa [Fin.snoc_init_self] at hsnoc
      have hle : empCount (Fin.init xs) y + 1 ≤ N :=
        Nat.succ_le_of_lt ((empCount_le (Fin.init xs) y).trans_lt hlt')
      simp only [incCount, empCountsVec]
      split_ifs with hxy <;> simp [hcnt, hxy, min_eq_left hle]
    dsimp only
    split_ifs <;> [exact Prod.ext rfl (Prod.ext hinc rfl); exact Prod.ext rfl (Prod.ext rfl hinc)]

private lemma foldSteps_empBlockStep_mod {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N) :
    ∀ (k : ℕ) (xs : Fin k → α),
      (foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0)) xs).1.val = k % N ∧
        (k % N = 0 →
          (foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0)) xs).2.1 =
            fun _ ↦ 0)
  | 0, _ => by simp [foldSteps]
  | k + 1, xs => by
    have ih := foldSteps_empBlockStep_mod hN k (Fin.init xs)
    rw [foldSteps, empBlockStep]
    split_ifs with h
    · have hmod : (k + 1) % N = k % N + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by simpa [hmod] using ih.1, fun h0 ↦ by omega⟩
    · have hklt : k % N < N := Nat.mod_lt k hN
      have hkeq : k % N + 1 = N := by omega
      have hmod : (k + 1) % N = 0 := by rw [← Nat.mod_add_mod, hkeq, Nat.mod_self]
      exact ⟨by simp [hmod], fun _ ↦ rfl⟩

private lemma detStateDist_empBlock_saved {α : Type*} [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) (p : PMF α) {t : ℕ} (ht : N ≤ t) :
    (detStateDist (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0)) (empBlockStep hN) p t).map
        (fun s : EmpBlockState α N ↦ s.2.2) =
      (wordDist p N).map (empCountsVec N le_rfl) := by
  let init₀ : EmpBlockState α N := (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0))
  let q : ℕ := t / N - 1
  let r : ℕ := t % N
  have hq : 1 ≤ t / N := Nat.div_pos ht hN
  have ht_eq : t = q * N + N + r := by
    have hdiv := Nat.div_add_mod t N
    have hmul : N * (t / N) = q * N + N := by
      have : t / N = q + 1 := by omega
      rw [this, mul_add, mul_one, mul_comm N q]
    omega
  have hr : r < N := Nat.mod_lt t hN
  have hμ0 : detStateDist init₀ (empBlockStep hN) p (q * N) =
      (wordDist p (q * N)).map (foldSteps (empBlockStep hN) init₀) := by
    simpa [detStateDist, iterate_detStepDist, PMF.pure_bind] using
      detStateDist_add init₀ (empBlockStep hN) p 0 (q * N)
  have hμ1 : detStateDist init₀ (empBlockStep hN) p (q * N + N) =
      (wordDist p N).map fun xs ↦ (⟨0, hN⟩, (fun _ ↦ 0), empCountsVec N le_rfl xs) := by
    rw [detStateDist_add, iterate_detStepDist, hμ0, PMF.bind_map]
    have hconst : ∀ xs₀ : Fin (q * N) → α,
        (wordDist p N).map (foldSteps (empBlockStep hN)
          (foldSteps (empBlockStep hN) init₀ xs₀)) =
          (wordDist p N).map fun xs ↦ (⟨0, hN⟩, (fun _ ↦ 0), empCountsVec N le_rfl xs) := by
      intro xs₀
      have hmod := foldSteps_empBlockStep_mod hN (q * N) xs₀
      have h0 : (q * N) % N = 0 := Nat.mul_mod_left q N
      have hst : foldSteps (empBlockStep hN) init₀ xs₀ =
          (⟨0, hN⟩, (fun _ ↦ 0), (foldSteps (empBlockStep hN) init₀ xs₀).2.2) :=
        Prod.ext (Fin.ext (hmod.1.trans h0)) (Prod.ext (hmod.2 h0) rfl)
      rw [hst]; congr 1; funext xs
      simpa [lt_irrefl N] using
        foldSteps_empBlockStep_le hN (foldSteps (empBlockStep hN) init₀ xs₀).2.2 N le_rfl xs
    simp_rw [Function.comp_def, hconst]; exact PMF.bind_const _ _
  rw [ht_eq, detStateDist_add, iterate_detStepDist, hμ1, PMF.map_bind, PMF.bind_map]
  have hkeep : ∀ xs : Fin N → α,
      ((wordDist p r).map
          (foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), empCountsVec N le_rfl xs))).map
          (fun s : EmpBlockState α N ↦ s.2.2) =
        PMF.pure (empCountsVec N le_rfl xs) := by
    intro xs; rw [PMF.map_comp]
    have hfun : (fun s : EmpBlockState α N ↦ s.2.2) ∘
        foldSteps (empBlockStep hN) (⟨0, hN⟩, (fun _ ↦ 0), empCountsVec N le_rfl xs) =
          Function.const (Fin r → α) (empCountsVec N le_rfl xs) := by
      funext ys; dsimp only [Function.comp_def, Function.const]
      rw [foldSteps_empBlockStep_le hN (empCountsVec N le_rfl xs) r hr.le ys]; split_ifs; rfl
    rw [hfun, PMF.map_const]
  simp_rw [Function.comp_def, hkeep]; exact PMF.bind_pure_comp _ _

private def empBlockMachine (α : Type*) [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) : FiniteStateMachine (Fintype.card (EmpBlockState α N)) α :=
  let e := Fintype.equivFin (EmpBlockState α N)
  { init := e (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0))
    transition := fun s x ↦ PMF.pure (e (empBlockStep hN (e.symm s) x)) }

private def empCountsPMF {α : Type*} [Fintype α] [Nonempty α]
    (N : ℕ) (hN : 1 ≤ N) (c : α → Fin (N + 1)) : PMF α :=
  by classical exact
    if hc : ∑ y : α, (c y).val = N then
      PMF.ofFintype (fun y ↦ ((c y).val : ℝ≥0∞) / (N : ℝ≥0∞)) (by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hc]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N))
    else
      PMF.uniformFintype α

private lemma empCountsPMF_apply_toReal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (N : ℕ) (hN : 1 ≤ N) (xs : Fin N → α) (y : α) :
    (empCountsPMF N hN (empCountsVec N le_rfl xs) y).toReal = (empCount xs y : ℝ) / (N : ℝ) := by
  classical
  have hc : ∑ z : α, (empCountsVec N le_rfl xs z).val = N := by
    simpa [empCountsVec] using empCount_sum xs
  rw [empCountsPMF]; split_ifs
  rw [PMF.ofFintype_apply, ENNReal.toReal_div]; simp [empCountsVec]

end EmpiricalBlockMachine

/-! ### 3. Inductive Variance and Chebyshev Concentration -/

section Concentration

private def empDev {α : Type*} [DecidableEq α] (p : PMF α) (y : α) {k : ℕ}
    (xs : Fin k → α) : ℝ :=
  ∑ i : Fin k, ((if xs i = y then (1 : ℝ) else 0) - (p y).toReal)

private lemma empDev_snoc {α : Type*} [DecidableEq α] (p : PMF α) (y : α) {k : ℕ}
    (xs : Fin k → α) (x : α) :
    empDev p y (Fin.snoc xs x) =
      empDev p y xs + ((if x = y then (1 : ℝ) else 0) - (p y).toReal) := by
  simp only [empDev, Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]

private lemma sum_wordDist_empDev_and_sq {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (y : α) (k : ℕ) :
    (∑ xs : Fin k → α, (wordDist p k xs).toReal * empDev p y xs = 0) ∧
      (∑ xs : Fin k → α, (wordDist p k xs).toReal * (empDev p y xs) ^ 2 =
        (k : ℝ) * ((p y).toReal * (1 - (p y).toReal))) := by
  let q : ℝ := (p y).toReal
  let d : α → ℝ := fun x ↦ (if x = y then 1 else 0) - q
  have hsite : ∑ x : α, (if x = y then (p x).toReal else 0) = (p y).toReal := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hd_mean : ∑ x : α, (p x).toReal * d x = 0 := by
    have hsplit : ∑ x : α, (p x).toReal * d x =
        (∑ x : α, (if x = y then (p x).toReal else 0)) - q * ∑ x : α, (p x).toReal := by
      simp_rw [d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      congr 1; simp_rw [mul_comm _ q, ← Finset.mul_sum]
    rw [hsplit, hsite, PMF.sum_toReal_eq_one p, mul_one, sub_self]
  have hd_sq : ∑ x : α, (p x).toReal * (d x) ^ 2 = q * (1 - q) := by
    have hterm : ∀ x : α, (p x).toReal * (d x) ^ 2 =
        (if x = y then (p x).toReal else 0) -
          2 * q * (if x = y then (p x).toReal else 0) + q ^ 2 * (p x).toReal := fun x ↦ by
      dsimp only [d]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsite, PMF.sum_toReal_eq_one p]
    change q - 2 * q * q + q ^ 2 * 1 = q * (1 - q); ring
  induction k with
  | zero => simp [empDev]
  | succ k ih =>
    have hmean : ∑ xs : Fin (k + 1) → α, (wordDist p (k + 1) xs).toReal * empDev p y xs = 0 := by
      rw [sum_mul_wordDist_succ]
      have hinner : ∀ xs : Fin k → α,
          ∑ x : α, (p x).toReal * empDev p y (Fin.snoc xs x) = empDev p y xs := fun xs ↦ by
        simp_rw [empDev_snoc, mul_add, Finset.sum_add_distrib, mul_comm _ (empDev p y xs),
          ← Finset.mul_sum, PMF.sum_toReal_eq_one p]
        simpa [d] using congrArg (empDev p y xs * 1 + ·) hd_mean
      simp_rw [hinner, ih.1]
    have hvar : ∑ xs : Fin (k + 1) → α,
        (wordDist p (k + 1) xs).toReal * (empDev p y xs) ^ 2 =
        ((k + 1 : ℕ) : ℝ) * (q * (1 - q)) := by
      rw [sum_mul_wordDist_succ]
      have hinner : ∀ xs : Fin k → α,
          ∑ x : α, (p x).toReal * (empDev p y (Fin.snoc xs x)) ^ 2 =
            (empDev p y xs) ^ 2 + q * (1 - q) := fun xs ↦ by
        have hterm : ∀ x : α, (p x).toReal * (empDev p y (Fin.snoc xs x)) ^ 2 =
            (empDev p y xs) ^ 2 * (p x).toReal +
              2 * empDev p y xs * ((p x).toReal * d x) + (p x).toReal * (d x) ^ 2 := fun x ↦ by
          rw [empDev_snoc]; dsimp only [d, q]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          PMF.sum_toReal_eq_one p, hd_mean, hd_sq]; ring
      simp_rw [hinner, mul_add, Finset.sum_add_distrib, ih.2, ← Finset.sum_mul,
        PMF.sum_toReal_eq_one (wordDist p k), one_mul]
      push_cast; ring
    exact ⟨hmean, hvar⟩

private lemma wordDist_empFreq_bad_single_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (hN : 1 ≤ N) (y : α) {η : ℝ} (hη : 0 < η) :
    ∑ xs : Fin N → α,
        (if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then (wordDist p N xs).toReal else 0) ≤
      1 / (4 * (N : ℝ) * η ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < ((N : ℝ) * η) ^ 2 := by positivity
  have hbound : ((N : ℝ) * η) ^ 2 * ∑ xs : Fin N → α,
      (if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then (wordDist p N xs).toReal else 0) ≤
      (N : ℝ) / 4 := by
    rw [Finset.mul_sum]
    have hterm : ∀ xs : Fin N → α, ((N : ℝ) * η) ^ 2 *
        (if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then
          (wordDist p N xs).toReal else 0) ≤
        (wordDist p N xs).toReal * (empDev p y xs) ^ 2 := fun xs ↦ by
      split_ifs with h
      · have hdev : (N : ℝ) * η ≤ |empDev p y xs| := by
          have hEq : (N : ℝ) * |(empCount xs y : ℝ) / N - (p y).toReal| = |empDev p y xs| := by
            calc (N : ℝ) * |(empCount xs y : ℝ) / N - (p y).toReal|
                = |(N : ℝ)| * |(empCount xs y : ℝ) / N - (p y).toReal| := by
                    rw [abs_of_pos hNpos]
              _ = |(N : ℝ) * ((empCount xs y : ℝ) / N - (p y).toReal)| := (abs_mul _ _).symm
              _ = |empDev p y xs| := by
                    simp only [empDev, empCount, Finset.sum_sub_distrib, Nat.cast_sum,
                      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_const,
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    congr 1; field_simp
          linarith [mul_le_mul_of_nonneg_left h hNpos.le]
        have hsq : ((N : ℝ) * η) ^ 2 ≤ (empDev p y xs) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hdev 2
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      · rw [mul_zero]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    refine (Finset.sum_le_sum fun xs _ ↦ hterm xs).trans ?_
    rw [(sum_wordDist_empDev_and_sq p y N).2]
    have hquarter : (p y).toReal * (1 - (p y).toReal) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((p y).toReal - 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left hquarter hNpos.le]
  exact ((le_div_iff₀' hden).mpr hbound).trans_eq (by field_simp)

private lemma wordDist_empFreq_bad_le {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η)
    (P : (Fin N → α) → Prop) [DecidablePred P]
    (hP : ∀ xs : Fin N → α, P xs → ∃ y : α, η ≤ |(empCount xs y : ℝ) / N - (p y).toReal|) :
    ∑ xs : Fin N → α, (if P xs then (wordDist p N xs).toReal else 0) ≤
      (Fintype.card α : ℝ) / (4 * (N : ℝ) * η ^ 2) := by
  classical
  have hpoint : ∀ xs : Fin N → α, (if P xs then (wordDist p N xs).toReal else 0) ≤
      ∑ y : α, if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then
        (wordDist p N xs).toReal else 0 := fun xs ↦ by
    split_ifs with h
    · obtain ⟨y, hy⟩ := hP xs h
      simpa [hy] using Finset.single_le_sum (f := fun y ↦
          if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then
            (wordDist p N xs).toReal else 0)
        (fun z _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (Finset.mem_univ y)
    · exact Finset.sum_nonneg fun y _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  calc ∑ xs : Fin N → α, (if P xs then (wordDist p N xs).toReal else 0)
      ≤ ∑ xs : Fin N → α, ∑ y : α,
          if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then
            (wordDist p N xs).toReal else 0 := Finset.sum_le_sum fun xs _ ↦ hpoint xs
    _ = ∑ y : α, ∑ xs : Fin N → α,
          if η ≤ |(empCount xs y : ℝ) / N - (p y).toReal| then
            (wordDist p N xs).toReal else 0 := Finset.sum_comm
    _ ≤ ∑ _ : α, 1 / (4 * (N : ℝ) * η ^ 2) :=
          Finset.sum_le_sum fun y _ ↦ wordDist_empFreq_bad_single_le p hN y hη
    _ = (Fintype.card α : ℝ) / (4 * (N : ℝ) * η ^ 2) := by simp [div_eq_mul_inv]

end Concentration

/-! ### 4. Uniform Continuity of Shannon Entropy and Mutual Information -/

section UniformContinuity

private lemma exists_delta_shannonEntropyBits {β : Type*} [Fintype β] [Nonempty β]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p q : PMF β,
      (∀ x : β, |(q x).toReal - (p x).toReal| < η) →
        |shannonEntropyBits q - shannonEntropyBits p| ≤ ε := by
  have hc : UniformContinuousOn Real.negMulLog (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  let ε₁ : ℝ := ε * Real.log 2 / Fintype.card β
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hc ε₁ hε₁
  refine ⟨η, hη_pos, fun p q hpq ↦ ?_⟩
  have hmem : ∀ (r : PMF β) (x : β), (r x).toReal ∈ Set.Icc (0 : ℝ) 1 := fun r x ↦
    ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one r x)⟩
  have hterm : ∀ x : β,
      |Real.negMulLog (q x).toReal - Real.negMulLog (p x).toReal| < ε₁ := fun x ↦ by
    simpa [Real.dist_eq] using hη (q x).toReal (hmem q x) (p x).toReal (hmem p x)
      (by simpa [Real.dist_eq] using hpq x)
  rw [shannonEntropyBits_def, shannonEntropyBits_def, ← sub_div, abs_div, abs_of_pos hlog2,
    div_le_iff₀ hlog2, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    ← Finset.sum_sub_distrib]
  calc |∑ x : β, (Real.negMulLog (q x).toReal - Real.negMulLog (p x).toReal)|
      ≤ ∑ x : β, |Real.negMulLog (q x).toReal - Real.negMulLog (p x).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : β, ε₁ := Finset.sum_le_sum fun x _ ↦ (hterm x).le
    _ = ε * Real.log 2 := by simp [ε₁]; field_simp

private lemma pmf_map_fst_toReal {n m : ℕ} (r : PMF (Fin n × Fin m)) (x : Fin n) :
    ((r.map Prod.fst) x).toReal = ∑ y : Fin m, (r (x, y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
    Finset.sum_eq_single x]
  · simp only [↓reduceIte]; exact ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top _ _)
  · intro a _ ha; simp [ha.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma pmf_map_snd_toReal {n m : ℕ} (r : PMF (Fin n × Fin m)) (y : Fin m) :
    ((r.map Prod.snd) y).toReal = ∑ x : Fin n, (r (x, y)).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
    ENNReal.toReal_sum (fun b _ ↦ ENNReal.sum_ne_top.mpr fun a _ ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
    Finset.sum_eq_single y]
  · simp only [↓reduceIte]; exact ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)
  · intro b _ hb; simp [hb.symm]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma exists_delta_mutualInfoBits {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p q : PMF (Fin n × Fin m),
      (∀ xy : Fin n × Fin m, |(q xy).toReal - (p xy).toReal| < η) →
        |mutualInfoBits q - mutualInfoBits p| ≤ ε := by
  have _hne_n : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨η₁, _, hη₁⟩ := exists_delta_shannonEntropyBits (β := Fin n) (ε := ε / 3) (by positivity)
  obtain ⟨η₂, _, hη₂⟩ := exists_delta_shannonEntropyBits (β := Fin m) (ε := ε / 3) (by positivity)
  obtain ⟨η₃, _, hη₃⟩ :=
    exists_delta_shannonEntropyBits (β := Fin n × Fin m) (ε := ε / 3) (by positivity)
  let η : ℝ := min (η₁ / m) (min (η₂ / n) η₃)
  refine ⟨η, by positivity, fun p q hpq ↦ ?_⟩
  have hf := hη₁ (p.map Prod.fst) (q.map Prod.fst) fun x ↦ by
    rw [pmf_map_fst_toReal, pmf_map_fst_toReal, ← Finset.sum_sub_distrib]
    calc |∑ y : Fin m, ((q (x, y)).toReal - (p (x, y)).toReal)|
        ≤ ∑ y : Fin m, |(q (x, y)).toReal - (p (x, y)).toReal| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ : Fin m, η :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦ hpq (x, y)
      _ ≤ (m : ℝ) * (η₁ / m) :=
          by simpa using mul_le_mul_of_nonneg_left (min_le_left _ _) hm_pos.le
      _ = η₁ := mul_div_cancel₀ _ hm_pos.ne'
  have hs := hη₂ (p.map Prod.snd) (q.map Prod.snd) fun y ↦ by
    rw [pmf_map_snd_toReal, pmf_map_snd_toReal, ← Finset.sum_sub_distrib]
    calc |∑ x : Fin n, ((q (x, y)).toReal - (p (x, y)).toReal)|
        ≤ ∑ x : Fin n, |(q (x, y)).toReal - (p (x, y)).toReal| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ : Fin n, η :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hpq (x, y)
      _ ≤ (n : ℝ) * (η₂ / n) := by
          simpa using
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hn_pos.le
      _ = η₂ := mul_div_cancel₀ _ hn_pos.ne'
  have hj := hη₃ p q fun xy ↦ (hpq xy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [mutualInfoBits_def, mutualInfoBits_def]
  exact abs_le.mpr ⟨by linarith [abs_le.mp hf, abs_le.mp hs, abs_le.mp hj],
    by linarith [abs_le.mp hf, abs_le.mp hs, abs_le.mp hj]⟩

end UniformContinuity

/-! ### 5. Unconditional Feasibility of Finite-State Estimators -/

section Feasibility

private lemma exists_nat_block_len {α : Type*} [Fintype α] {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ (Fintype.card α : ℝ) / (4 * (N : ℝ) * η ^ 2) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 : ℝ) ((Fintype.card α : ℝ) / (4 * δ * η ^ 2)))
  have hN1 : 1 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have h2 : (Fintype.card α : ℝ) / (4 * δ * η ^ 2) ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  refine ⟨N, hN1, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [(div_le_iff₀ (by positivity)).mp h2, mul_comm δ (N : ℝ)]

private lemma empBlock_err_sum_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {N : ℕ} (hN : 1 ≤ N) {η δ ε : ℝ} (hη_pos : 0 < η)
    (hNbound : (Fintype.card α : ℝ) / (4 * (N : ℝ) * η ^ 2) ≤ δ)
    (f : PMF α → ℝ) (p : PMF α)
    (hcont : ∀ q : PMF α, (∀ x : α, |(q x).toReal - (p x).toReal| < η) → |f q - f p| ≤ ε)
    {t : ℕ} (ht : N ≤ t) :
    ∑ s : Fin (Fintype.card (EmpBlockState α N)),
        (if |f (empCountsPMF N hN ((Fintype.equivFin (EmpBlockState α N)).symm s).2.2) - f p| > ε
        then (((empBlockMachine α hN).stateDist p t) s).toReal else 0) ≤ δ := by
  classical
  let e := Fintype.equivFin (EmpBlockState α N)
  let init₀ : EmpBlockState α N := (⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0))
  have hpush : ∑ s : Fin (Fintype.card (EmpBlockState α N)),
      (if |f (empCountsPMF N hN (e.symm s).2.2) - f p| > ε then
        (((empBlockMachine α hN).stateDist p t) s).toReal else 0) =
      ∑ c : α → Fin (N + 1),
        (if |f (empCountsPMF N hN c) - f p| > ε then
          ((((empBlockMachine α hN).stateDist p t).map (fun s ↦ (e.symm s).2.2)) c).toReal
        else 0) :=
    (sum_ite_pmf_map ((empBlockMachine α hN).stateDist p t) (fun s ↦ (e.symm s).2.2)
      (fun c ↦ |f (empCountsPMF N hN c) - f p| > ε)).symm
  have hmap_eq : ((empBlockMachine α hN).stateDist p t).map (fun s ↦ (e.symm s).2.2) =
      (wordDist p N).map (empCountsVec N le_rfl) := by
    have hm : (empBlockMachine α hN).stateDist p t =
        (detStateDist init₀ (empBlockStep hN) p t).map e :=
      detMachine_stateDist e init₀ (empBlockStep hN) p t
    rw [hm, PMF.map_comp]
    have hfun : (fun s ↦ (e.symm s).2.2) ∘ e = fun s : EmpBlockState α N ↦ s.2.2 := by
      funext s; simp
    rw [hfun]; exact detStateDist_empBlock_saved hN p ht
  change ∑ s, (if |f (empCountsPMF N hN (e.symm s).2.2) - f p| > ε then _ else 0) ≤ δ
  rw [hpush, hmap_eq, sum_ite_pmf_map]
  refine (wordDist_empFreq_bad_le p hN hη_pos
    (fun xs ↦ |f (empCountsPMF N hN (empCountsVec N le_rfl xs)) - f p| > ε) ?_).trans hNbound
  intro xs hbad
  by_contra! hgood
  have hclose : ∀ y : α,
      |(empCountsPMF N hN (empCountsVec N le_rfl xs) y).toReal - (p y).toReal| < η := by
    intro y; rw [empCountsPMF_apply_toReal]; exact hgood y
  exact not_lt_of_ge (hcont (empCountsPMF N hN (empCountsVec N le_rfl xs)) hclose) hbad

/-- For every alphabet size `n ≥ 1`, accuracy tolerance `ε > 0`, and error probability `δ > 0`,
the set of feasible finite-state entropy estimator state counts is nonempty. -/
theorem exists_entropyEstimator_worstCaseErrProb_le {n : ℕ} (hn : 1 ≤ n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    {S : ℕ | 0 < S ∧ ∃ est : EntropyEstimator S n, est.worstCaseErrProb ε ≤ δ}.Nonempty := by
  have _hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _hne_pmf : Nonempty (PMF (Fin n)) := ⟨PMF.pure ⟨0, hn⟩⟩
  obtain ⟨η, hη_pos, hη⟩ := exists_delta_shannonEntropyBits (β := Fin n) hε
  obtain ⟨N, hN, hNbound⟩ := exists_nat_block_len (α := Fin n) hη_pos hδ
  let e := Fintype.equivFin (EmpBlockState (Fin n) N)
  have hS : 0 < Fintype.card (EmpBlockState (Fin n) N) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0))⟩
  let est : EntropyEstimator (Fintype.card (EmpBlockState (Fin n) N)) n :=
    { machine := empBlockMachine (Fin n) hN
      estimate := fun s ↦ shannonEntropyBits (empCountsPMF N hN (e.symm s).2.2)
      estimate_mem := fun s ↦
        ⟨shannonEntropyBits_nonneg _,
          by simpa [Fintype.card_fin] using
            shannonEntropyBits_le_logb_card (empCountsPMF N hN (e.symm s).2.2)⟩ }
  refine ⟨_, hS, est, ?_⟩
  rw [EntropyEstimator.worstCaseErrProb_def]
  refine ciSup_le fun p ↦ Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Eventually.of_forall (est.errProb_nonneg p ε)))
    (Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩)
  classical
  rw [EntropyEstimator.errProb_eq_sum_ite]
  exact empBlock_err_sum_le hN hη_pos hNbound shannonEntropyBits p (fun q hq ↦ hη p q hq) ht

/-- For all alphabet sizes `n ≥ 1` and `m ≥ 1`, accuracy tolerance `ε > 0`, and error probability
`δ > 0`, the set of feasible finite-state mutual information estimator state counts is
nonempty. -/
theorem exists_mutualInfoEstimator_worstCaseErrProb_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S n m,
      est.worstCaseErrProb ε ≤ δ}.Nonempty := by
  have _hne : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
  have _hne_pmf : Nonempty (PMF (Fin n × Fin m)) := ⟨PMF.pure (⟨0, hn⟩, ⟨0, hm⟩)⟩
  obtain ⟨η, hη_pos, hη⟩ := exists_delta_mutualInfoBits hn hm hε
  obtain ⟨N, hN, hNbound⟩ := exists_nat_block_len (α := Fin n × Fin m) hη_pos hδ
  let e := Fintype.equivFin (EmpBlockState (Fin n × Fin m) N)
  have hS : 0 < Fintype.card (EmpBlockState (Fin n × Fin m) N) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN⟩, (fun _ ↦ 0), (fun _ ↦ 0))⟩
  let est : MutualInfoEstimator (Fintype.card (EmpBlockState (Fin n × Fin m) N)) n m :=
    { machine := empBlockMachine (Fin n × Fin m) hN
      estimate := fun s ↦ mutualInfoBits (empCountsPMF N hN (e.symm s).2.2) }
  refine ⟨_, hS, est, ?_⟩
  rw [MutualInfoEstimator.worstCaseErrProb_def]
  refine ciSup_le fun p ↦ Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Eventually.of_forall (est.errProb_nonneg p ε)))
    (Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩)
  classical
  rw [MutualInfoEstimator.errProb_eq_sum_ite]
  exact empBlock_err_sum_le hN hη_pos hNbound mutualInfoBits p (fun q hq ↦ hη p q hq) ht

end Feasibility

end Papers.arxiv_2406_06312

end
