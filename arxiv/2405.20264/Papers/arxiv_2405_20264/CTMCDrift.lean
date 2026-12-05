module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CTMC Expected Drift and Table 1 Typo Witness (`arXiv:2405.20264v1`, Section 2.4)

This module formalizes Section 2.4 (`main.tex:358-395`) of Djuikem & Arino (2025) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `ctmcRate_expectedDrift`: exact infinitesimal expected jump identity linking the repaired
   Table 1 CTMC transition rates `ctmcRate` to the deterministic ODE vector field `slirVecField`.
2. `literalTable1Rate_expectedDrift_I` and `literalTable1Rate_drift_counterexample`: proof that the
   literal `I_{pv} → I_{pv} + 1` recovery transition in Table 1 (`main.tex:390`) differs from the
   ODE drift by `2 * γ_{pv} * I_{pv}` and explicit counterexample witness.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

public section

/-! ### 1. CTMC Expected Drift Identity and Table 1 Typo Witness -/

section CTMCDrift

private lemma summable_ite_and_mul_drift {β : Type*} [DecidableEq β]
    (P : Prop) [Decidable P] (j₀ : β) (r : ℝ) (w : β → ℝ) :
    Summable (fun j : β ↦ (if P ∧ j = j₀ then r else 0) * w j) := by
  have h : (fun j : β ↦ (if P ∧ j = j₀ then r else 0) * w j) =
      fun j ↦ if j = j₀ then (if P then r * w j₀ else 0) else 0 := by
    funext j
    by_cases hj : j = j₀
    · subst hj; by_cases hP : P <;> simp [hP]
    · simp [hj]
  rw [h]
  exact (hasSum_ite_eq j₀ _).summable

private lemma tsum_ite_and_mul_drift {β : Type*} [DecidableEq β]
    (P : Prop) [Decidable P] (j₀ : β) (r : ℝ) (w : β → ℝ) :
    (∑' j : β, (if P ∧ j = j₀ then r else 0) * w j) = if P then r * w j₀ else 0 := by
  have h : (fun j : β ↦ (if P ∧ j = j₀ then r else 0) * w j) =
      fun j ↦ if j = j₀ then (if P then r * w j₀ else 0) else 0 := by
    funext j
    by_cases hj : j = j₀
    · subst hj; by_cases hP : P <;> simp [hP]
    · simp [hj]
  rw [h, tsum_ite_eq]

private lemma summable_sum_ite_and_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (P : α → Prop) [∀ a, Decidable (P a)] (f : α → β) (r : α → ℝ) (w : β → ℝ) :
    Summable (fun j : β ↦ (∑ a : α, if P a ∧ j = f a then r a else 0) * w j) := by
  simp_rw [Finset.sum_mul]
  exact summable_sum fun a _ ↦ summable_ite_and_mul_drift (P a) (f a) (r a) w

private lemma tsum_sum_ite_and_mul {α β : Type*} [Fintype α] [DecidableEq β]
    (P : α → Prop) [∀ a, Decidable (P a)] (f : α → β) (r : α → ℝ) (w : β → ℝ) :
    (∑' j : β, (∑ a : α, if P a ∧ j = f a then r a else 0) * w j) =
      ∑ a : α, if P a then r a * w (f a) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_ite_and_mul_drift (P a) (f a) (r a) w)]
  exact Finset.sum_congr rfl fun a _ ↦ tsum_ite_and_mul_drift (P a) (f a) (r a) w

private lemma summable_sum2_ite_and_mul {σ ν β : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq β] (P : σ → ν → Prop) [∀ q v, Decidable (P q v)]
    (f : σ → ν → β) (r : σ → ν → ℝ) (w : β → ℝ) :
    Summable (fun j : β ↦
      (∑ q : σ, ∑ v : ν, if P q v ∧ j = f q v then r q v else 0) * w j) := by
  simp_rw [Finset.sum_mul]
  exact summable_sum fun q _ ↦ summable_sum fun v _ ↦
    summable_ite_and_mul_drift (P q v) (f q v) (r q v) w

private lemma tsum_sum2_ite_and_mul {σ ν β : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq β] (P : σ → ν → Prop) [∀ q v, Decidable (P q v)]
    (f : σ → ν → β) (r : σ → ν → ℝ) (w : β → ℝ) :
    (∑' j : β, (∑ q : σ, ∑ v : ν, if P q v ∧ j = f q v then r q v else 0) * w j) =
      ∑ q : σ, ∑ v : ν, if P q v then r q v * w (f q v) else 0 := by
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun q _ ↦
    summable_sum fun v _ ↦ summable_ite_and_mul_drift (P q v) (f q v) (r q v) w)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun v _ ↦ summable_ite_and_mul_drift (P q v) (f q v) (r q v) w)]
  exact Finset.sum_congr rfl fun v _ ↦ tsum_ite_and_mul_drift (P q v) (f q v) (r q v) w

private lemma drift_add_single {α : Type*} [DecidableEq α] (k : α → ℕ) (a c : α) :
    (((k + (Pi.single a (1 : ℕ) : α → ℕ)) c : ℕ) : ℝ) - (k c : ℝ) =
      if c = a then 1 else 0 := by
  simp only [Pi.add_apply]
  by_cases h : c = a
  · subst h; simp
  · simp [h]

private lemma drift_sub_one {α : Type*} [DecidableEq α] (k : α → ℕ) (a c : α)
    (hk : 1 ≤ k a) :
    ((Function.update k a (k a - 1) c : ℕ) : ℝ) - (k c : ℝ) = if c = a then -1 else 0 := by
  by_cases h : c = a
  · subst h
    simp only [Function.update_self, ↓reduceIte]
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  · simp [h]

private lemma drift_sub_add {α : Type*} [DecidableEq α] (k : α → ℕ) {a b : α}
    (hab : a ≠ b) (c : α) (hk : 1 ≤ k a) :
    ((Function.update (Function.update k a (k a - 1)) b (k b + 1) c : ℕ) : ℝ) - (k c : ℝ) =
      (if c = b then (1 : ℝ) else 0) + (if c = a then -1 else 0) := by
  by_cases hcb : c = b
  · subst hcb; simp [hab.symm]
  · by_cases hca : c = a
    · subst hca
      simp only [Function.update_of_ne hcb, Function.update_self]
      rw [Nat.cast_sub hk, Nat.cast_one]
      simp [hcb]
    · simp [hcb, hca]

private lemma drift_add_add {α : Type*} [DecidableEq α] (k : α → ℕ) {a b : α}
    (hab : a ≠ b) (c : α) :
    ((Function.update (Function.update k a (k a + 1)) b (k b + 1) c : ℕ) : ℝ) - (k c : ℝ) =
      (if c = b then (1 : ℝ) else 0) + (if c = a then 1 else 0) := by
  by_cases hcb : c = b
  · subst hcb; simp [hab.symm]
  · by_cases hca : c = a
    · subst hca; simp [Function.update_self, hcb]
    · simp [hcb, hca]

private lemma sum_ite_eq_pair {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (q₀ : σ) (v₀ : ν) (f : σ → ν → ℝ) :
    (∑ q : σ, ∑ v : ν, if q₀ = q ∧ v₀ = v then f q v else 0) = f q₀ v₀ := by
  simp [ite_and]

private lemma sum_sum_ite_eq_fst {σ ν : Type*} [Fintype σ] [Fintype ν] [DecidableEq σ]
    (q₀ : σ) (f : σ → ν → ℝ) :
    (∑ q : σ, ∑ v : ν, if q₀ = q then f q v else 0) = ∑ v : ν, f q₀ v := by
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private lemma ite_eq_true_and {α : Type*} (a b : α) [Decidable (a = b)] (r : ℝ) :
    (if a = b then r else 0) = if True ∧ a = b then r else 0 := by
  simp

private lemma tsum_ctmc_common_terms {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (k : CompIdx σ ν → ℕ)
    (c : CompIdx σ ν) :
    (∑' j : CompIdx σ ν → ℕ,
      ((∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
         then p.d q * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
         then p.d q * k (CompIdx.L q v) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
           j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
         then p.d q * k (CompIdx.I q v) else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧
           j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
         then p.d q * k (CompIdx.R q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
             (CompIdx.L q v) (k (CompIdx.L q v) + 1)
         then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
             (CompIdx.I q v) (k (CompIdx.I q v) + 1)
         then p.ε q v * k (CompIdx.L q v) else 0)) * ((j c : ℝ) - (k c : ℝ))) =
    (∑ q : σ, p.b q * (if c = CompIdx.S q then 1 else 0)) +
    (∑ q : σ, p.d q * (k (CompIdx.S q) : ℝ) * (if c = CompIdx.S q then -1 else 0)) +
    (∑ q : σ, ∑ v : ν, p.d q * (k (CompIdx.L q v) : ℝ) *
      (if c = CompIdx.L q v then -1 else 0)) +
    (∑ q : σ, ∑ v : ν, p.d q * (k (CompIdx.I q v) : ℝ) *
      (if c = CompIdx.I q v then -1 else 0)) +
    (∑ q : σ, p.d q * (k (CompIdx.R q) : ℝ) * (if c = CompIdx.R q then -1 else 0)) +
    (∑ q : σ, ∑ v : ν, (∑ r : σ, p.β q r v * (k (CompIdx.I r v) : ℝ)) *
      (k (CompIdx.S q) : ℝ) * ((if c = CompIdx.L q v then 1 else 0) +
        (if c = CompIdx.S q then -1 else 0))) +
    (∑ q : σ, ∑ v : ν, p.ε q v * (k (CompIdx.L q v) : ℝ) *
      ((if c = CompIdx.I q v then 1 else 0) + (if c = CompIdx.L q v then -1 else 0))) := by
  let w : (CompIdx σ ν → ℕ) → ℝ := fun j ↦ (j c : ℝ) - (k c : ℝ)
  have hs1 : Summable fun j ↦ (∑ q : σ,
      if True ∧ j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) * w j :=
    summable_sum_ite_and_mul (fun _ ↦ True) _ _ w
  have hs2 := summable_sum_ite_and_mul (fun q : σ ↦ 1 ≤ k (CompIdx.S q))
    (fun q ↦ Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
    (fun q ↦ p.d q * k (CompIdx.S q)) w
  have hs3 := summable_sum2_ite_and_mul (fun q v ↦ 1 ≤ k (CompIdx.L q v))
    (fun q v ↦ Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
    (fun q v ↦ p.d q * k (CompIdx.L q v)) w
  have hs4 := summable_sum2_ite_and_mul (fun q v ↦ 1 ≤ k (CompIdx.I q v))
    (fun q v ↦ Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
    (fun q v ↦ p.d q * k (CompIdx.I q v)) w
  have hs5 := summable_sum_ite_and_mul (fun q : σ ↦ 1 ≤ k (CompIdx.R q))
    (fun q ↦ Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1))
    (fun q ↦ p.d q * k (CompIdx.R q)) w
  have hs6 := summable_sum2_ite_and_mul (fun q (_ : ν) ↦ 1 ≤ k (CompIdx.S q))
    (fun q v ↦ Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
      (CompIdx.L q v) (k (CompIdx.L q v) + 1))
    (fun q v ↦ (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q)) w
  have hs7 := summable_sum2_ite_and_mul (fun q v ↦ 1 ≤ k (CompIdx.L q v))
    (fun q v ↦ Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
      (CompIdx.I q v) (k (CompIdx.I q v) + 1))
    (fun q v ↦ p.ε q v * k (CompIdx.L q v)) w
  simp_rw [ite_eq_true_and]
  change ∑' j : CompIdx σ ν → ℕ, (_ + _ + _ + _ + _ + _ + _) * w j = _
  simp only [add_mul]
  rw [Summable.tsum_add (hs1.add hs2 |>.add hs3 |>.add hs4 |>.add hs5 |>.add hs6) hs7,
    Summable.tsum_add (hs1.add hs2 |>.add hs3 |>.add hs4 |>.add hs5) hs6,
    Summable.tsum_add (hs1.add hs2 |>.add hs3 |>.add hs4) hs5,
    Summable.tsum_add (hs1.add hs2 |>.add hs3) hs4,
    Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
  rw [tsum_sum_ite_and_mul (fun _ ↦ True), tsum_sum_ite_and_mul, tsum_sum2_ite_and_mul,
    tsum_sum2_ite_and_mul, tsum_sum_ite_and_mul, tsum_sum2_ite_and_mul, tsum_sum2_ite_and_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine Finset.sum_congr rfl fun q _ ↦ ?_; simp [w, drift_add_single]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.S q)
    · simp [hk, w, drift_sub_one k (CompIdx.S q) c hk]
    · have hk0 : k (CompIdx.S q) = 0 := by omega
      simp [hk0]
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.L q v)
    · simp [hk, w, drift_sub_one k (CompIdx.L q v) c hk]
    · have hk0 : k (CompIdx.L q v) = 0 := by omega
      simp [hk0]
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.I q v)
    · simp [hk, w, drift_sub_one k (CompIdx.I q v) c hk]
    · have hk0 : k (CompIdx.I q v) = 0 := by omega
      simp [hk0]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.R q)
    · simp [hk, w, drift_sub_one k (CompIdx.R q) c hk]
    · have hk0 : k (CompIdx.R q) = 0 := by omega
      simp [hk0]
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.S q)
    · have hne : (CompIdx.S q : CompIdx σ ν) ≠ CompIdx.L q v := by simp
      simp [hk, w, drift_sub_add k hne c hk]
    · have hk0 : k (CompIdx.S q) = 0 := by omega
      simp [hk0]
  · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.L q v)
    · have hne : (CompIdx.L q v : CompIdx σ ν) ≠ CompIdx.I q v := by simp
      simp [hk, w, drift_sub_add k hne c hk]
    · have hk0 : k (CompIdx.L q v) = 0 := by omega
      simp [hk0]

private lemma summable_ctmc_common {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (k : CompIdx σ ν → ℕ)
    (w : (CompIdx σ ν → ℕ) → ℝ) :
    Summable fun j ↦
      ((∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
         then p.d q * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
         then p.d q * k (CompIdx.L q v) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
           j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
         then p.d q * k (CompIdx.I q v) else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧
           j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
         then p.d q * k (CompIdx.R q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
             (CompIdx.L q v) (k (CompIdx.L q v) + 1)
         then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
             (CompIdx.I q v) (k (CompIdx.I q v) + 1)
         then p.ε q v * k (CompIdx.L q v) else 0)) * w j := by
  simp only [add_mul]
  have hs1 : Summable fun j ↦ (∑ q : σ,
      if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) * w j := by
    simp_rw [ite_eq_true_and]
    exact summable_sum_ite_and_mul (fun _ ↦ True) _ _ w
  exact (((((hs1.add (summable_sum_ite_and_mul _ _ _ w)).add
    (summable_sum2_ite_and_mul _ _ _ w)).add
    (summable_sum2_ite_and_mul _ _ _ w)).add
    (summable_sum_ite_and_mul _ _ _ w)).add
    (summable_sum2_ite_and_mul _ _ _ w)).add
    (summable_sum2_ite_and_mul _ _ _ w)

/-- Exact expected infinitesimal drift identity (`main.tex:358-395`) for the repaired CTMC rates
`ctmcRate`: the expected one-step jump matches the deterministic ODE vector field
`slirVecField` at every integer population vector `k`. -/
theorem ctmcRate_expectedDrift {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (k : CompIdx σ ν → ℕ)
    (c : CompIdx σ ν) :
    ∑' j : CompIdx σ ν → ℕ, ctmcRate p k j * ((j c : ℝ) - (k c : ℝ)) =
      slirVecField p (fun x ↦ (k x : ℝ)) c := by
  let w : (CompIdx σ ν → ℕ) → ℝ := fun j ↦ (j c : ℝ) - (k c : ℝ)
  have h8_sum := summable_sum2_ite_and_mul (fun q v ↦ 1 ≤ k (CompIdx.I q v))
    (fun q v ↦ Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
      (CompIdx.R q) (k (CompIdx.R q) + 1))
    (fun q v ↦ p.γ q v * k (CompIdx.I q v)) w
  have h8 : (∑' j, (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
      j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
        (CompIdx.R q) (k (CompIdx.R q) + 1)
      then p.γ q v * k (CompIdx.I q v) else 0) * w j) =
      ∑ q : σ, ∑ v : ν, p.γ q v * (k (CompIdx.I q v) : ℝ) *
        ((if c = CompIdx.R q then 1 else 0) + (if c = CompIdx.I q v then -1 else 0)) := by
    rw [tsum_sum2_ite_and_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.I q v)
    · have hne : (CompIdx.I q v : CompIdx σ ν) ≠ CompIdx.R q := by simp
      simp [hk, w, drift_sub_add k hne c hk]
    · have hk0 : k (CompIdx.I q v) = 0 := by omega
      simp [hk0]
  have hsplit : ∀ j : CompIdx σ ν → ℕ, ctmcRate p k j * w j =
      ((∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
         then p.d q * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
         then p.d q * k (CompIdx.L q v) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
           j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
         then p.d q * k (CompIdx.I q v) else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧
           j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
         then p.d q * k (CompIdx.R q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
             (CompIdx.L q v) (k (CompIdx.L q v) + 1)
         then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
             (CompIdx.I q v) (k (CompIdx.I q v) + 1)
         then p.ε q v * k (CompIdx.L q v) else 0)) * w j +
      (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
          j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1))
            (CompIdx.R q) (k (CompIdx.R q) + 1)
        then p.γ q v * k (CompIdx.I q v) else 0) * w j := fun j ↦ by
    rw [ctmcRate_def, add_mul]
  change ∑' j : CompIdx σ ν → ℕ, ctmcRate p k j * w j = _
  simp_rw [hsplit]
  rw [Summable.tsum_add (summable_ctmc_common p k w) h8_sum, tsum_ctmc_common_terms, h8]
  cases c with
  | S q₀ =>
      simp only [slirVecField_S, CompIdx.S.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_neg, Finset.sum_ite_eq,
        Finset.mem_univ, zero_add, sum_sum_ite_eq_fst]
      simp_rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      ring
  | L q₀ v₀ =>
      simp only [slirVecField_L, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        zero_add, CompIdx.L.injEq, mul_ite, mul_one, mul_neg, add_zero, sum_ite_eq_pair]
      ring
  | I q₀ v₀ =>
      simp only [slirVecField_I, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, CompIdx.I.injEq, mul_ite, mul_one, mul_neg, sum_ite_eq_pair]
      ring
  | R q₀ =>
      simp only [slirVecField_R, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero, CompIdx.R.injEq, mul_ite, mul_one, mul_neg, Finset.sum_ite_eq,
        Finset.mem_univ, sum_sum_ite_eq_fst]
      ring

/-- Exact expected drift of `literalTable1Rate` (`main.tex:390`) on infectious compartment
`I_{qv}`: the `I_{qv} → I_{qv} + 1` recovery typo adds `2 * γ_{qv} * k(I_{qv})` to the true
ODE drift `slirVecField`. -/
theorem literalTable1Rate_expectedDrift_I {σ ν : Type*} [Fintype σ] [Fintype ν]
    [DecidableEq σ] [DecidableEq ν] (p : ModelParams σ ν) (k : CompIdx σ ν → ℕ)
    (q₀ : σ) (v₀ : ν) :
    ∑' j : CompIdx σ ν → ℕ,
      literalTable1Rate p k j * ((j (CompIdx.I q₀ v₀) : ℝ) - (k (CompIdx.I q₀ v₀) : ℝ)) =
      slirVecField p (fun x ↦ (k x : ℝ)) (CompIdx.I q₀ v₀) +
        2 * p.γ q₀ v₀ * (k (CompIdx.I q₀ v₀) : ℝ) := by
  let c : CompIdx σ ν := CompIdx.I q₀ v₀
  let w : (CompIdx σ ν → ℕ) → ℝ := fun j ↦ (j c : ℝ) - (k c : ℝ)
  have h8_sum := summable_sum2_ite_and_mul (fun q v ↦ 1 ≤ k (CompIdx.I q v))
    (fun q v ↦ Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) + 1))
      (CompIdx.R q) (k (CompIdx.R q) + 1))
    (fun q v ↦ p.γ q v * k (CompIdx.I q v)) w
  have h8 : (∑' j, (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
      j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) + 1))
        (CompIdx.R q) (k (CompIdx.R q) + 1)
      then p.γ q v * k (CompIdx.I q v) else 0) * w j) =
      ∑ q : σ, ∑ v : ν, p.γ q v * (k (CompIdx.I q v) : ℝ) *
        ((if c = CompIdx.R q then 1 else 0) + (if c = CompIdx.I q v then 1 else 0)) := by
    rw [tsum_sum2_ite_and_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hk : 1 ≤ k (CompIdx.I q v)
    · have hne : (CompIdx.I q v : CompIdx σ ν) ≠ CompIdx.R q := by simp
      simp [hk, w, drift_add_add k hne c]
    · have hk0 : k (CompIdx.I q v) = 0 := by omega
      simp [hk0]
  have hsplit : ∀ j : CompIdx σ ν → ℕ, literalTable1Rate p k j * w j =
      ((∑ q : σ, if j = k + Pi.single (CompIdx.S q : CompIdx σ ν) (1 : ℕ) then p.b q else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1)
         then p.d q * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1)
         then p.d q * k (CompIdx.L q v) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
           j = Function.update k (CompIdx.I q v) (k (CompIdx.I q v) - 1)
         then p.d q * k (CompIdx.I q v) else 0) +
       (∑ q : σ, if 1 ≤ k (CompIdx.R q) ∧
           j = Function.update k (CompIdx.R q) (k (CompIdx.R q) - 1)
         then p.d q * k (CompIdx.R q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.S q) ∧
           j = Function.update (Function.update k (CompIdx.S q) (k (CompIdx.S q) - 1))
             (CompIdx.L q v) (k (CompIdx.L q v) + 1)
         then (∑ r : σ, p.β q r v * k (CompIdx.I r v)) * k (CompIdx.S q) else 0) +
       (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.L q v) ∧
           j = Function.update (Function.update k (CompIdx.L q v) (k (CompIdx.L q v) - 1))
             (CompIdx.I q v) (k (CompIdx.I q v) + 1)
         then p.ε q v * k (CompIdx.L q v) else 0)) * w j +
      (∑ q : σ, ∑ v : ν, if 1 ≤ k (CompIdx.I q v) ∧
          j = Function.update (Function.update k (CompIdx.I q v) (k (CompIdx.I q v) + 1))
            (CompIdx.R q) (k (CompIdx.R q) + 1)
        then p.γ q v * k (CompIdx.I q v) else 0) * w j := fun j ↦ by
    rw [literalTable1Rate_def, add_mul]
  change ∑' j : CompIdx σ ν → ℕ, literalTable1Rate p k j * w j = _
  simp_rw [hsplit]
  rw [Summable.tsum_add (summable_ctmc_common p k w) h8_sum, tsum_ctmc_common_terms, h8]
  simp only [c, slirVecField_I, reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, CompIdx.I.injEq, mul_ite, mul_one, mul_neg, sum_ite_eq_pair]
  ring

/-- Counterexample witnessing the Table 1 recovery typo (`main.tex:390`): for a 1-species,
1-pathogen model at `k(I_{0,0}) = 1`, `literalTable1Rate` exceeds the true ODE drift by
`2 * γ_{0,0}`. -/
theorem literalTable1Rate_drift_counterexample :
    ∃ (p : ModelParams (Fin 1) (Fin 1)) (k : CompIdx (Fin 1) (Fin 1) → ℕ),
      k (CompIdx.I 0 0) = 1 ∧
      (∑' j : CompIdx (Fin 1) (Fin 1) → ℕ,
        literalTable1Rate p k j * ((j (CompIdx.I 0 0) : ℝ) - (k (CompIdx.I 0 0) : ℝ))) =
        slirVecField p (fun x ↦ (k x : ℝ)) (CompIdx.I 0 0) + 2 * p.γ 0 0 ∧
      (∑' j : CompIdx (Fin 1) (Fin 1) → ℕ,
        literalTable1Rate p k j * ((j (CompIdx.I 0 0) : ℝ) - (k (CompIdx.I 0 0) : ℝ))) ≠
        slirVecField p (fun x ↦ (k x : ℝ)) (CompIdx.I 0 0) := by
  let p : ModelParams (Fin 1) (Fin 1) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1, β := fun _ _ _ ↦ 1
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one, hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ zero_le_one }
  let k : CompIdx (Fin 1) (Fin 1) → ℕ
    | CompIdx.I 0 0 => 1
    | _ => 0
  refine ⟨p, k, rfl, ?_, ?_⟩
  · simpa [k] using literalTable1Rate_expectedDrift_I p k 0 0
  · have h := literalTable1Rate_expectedDrift_I p k 0 0
    have hγ : (0 : ℝ) < 2 * p.γ 0 0 := by have := p.hγ 0 0; linarith
    rw [h]; simp [k]; linarith

end CTMCDrift

end

end Papers.arxiv_2405_20264
