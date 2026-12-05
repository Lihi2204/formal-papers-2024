module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chamsi Hssaine, Huseyin Topaloglu, Garrett
   van Ryzin, "Online Allocation of Throughput-Constrained Resources Using Proxy Assignments",
   arXiv:2412.12321, https://arxiv.org/abs/2412.12321. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12321.ProxyDecomposition
public import Papers.arxiv_2412_12321.ProxyRegret

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Expected Regret Theorem (`thm:regret`)

Bridges the multi-epoch proxy trajectory `canonicalProxyDualTraj` (`ProxyDecomposition.lean`) to
the per-epoch proxy OGD regret bound (`ProxyRegret.lean`) and combines `alg_costs_vs_proxy_regret`
and `proxy_cost_epoch_1` to prove Theorem 1 (`\label{thm:regret}` in `parts/main-result.tex`)
under standard Lean axioms, together with a non-degenerate joint non-vacuity witness.

## Main declarations

- `Papers.arxiv_2412_12321.epochSliceMu`,
  `Papers.arxiv_2412_12321.isEpochProxyOGDTraj_canonical`: epoch-`k` slice of
  `canonicalProxyDualTraj` satisfying `IsEpochProxyOGDTraj`.
- `Papers.arxiv_2412_12321.proxyOnlineCost_eq_epochProxyOnlineCost`,
  `Papers.arxiv_2412_12321.proxyOfflineOpt_eq_epochProxyOfflineOpt`: exact identification between
  full-horizon and epoch-sliced proxy objectives and benchmarks.
- `Papers.arxiv_2412_12321.thm_regret_bound`: explicit finite-sample upper bound on expected
  regret of Algorithm 2 (`alg:multi-stages`) for any `K ∣ T` and `η > 0`.
- `Papers.arxiv_2412_12321.thm_regret`: asymptotic `O(K ^ (5 / 2) * √T)` expected regret
  bound for `η = Θ(√(K / T))` (`thm:regret`).
- `Papers.arxiv_2412_12321.thm_regret_nonvacuity_example`: non-degenerate `K = 2, n = 2, m = 2`
  intended-domain witness jointly satisfying every hypothesis of `thm_regret_bound` and
  `thm_regret`.

## Source correspondence

- `parts/main-result.tex`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2412_12321

/-! ### Bridging `canonicalProxyDualTraj` to single-epoch OGD trajectories -/

private lemma epochOfPeriod_epochPeriodIdx {K T : ℕ} (hdiv : K ∣ T) (k : Fin K)
    (s : Fin (T / K)) : epochOfPeriod K T hdiv (epochPeriodIdx K T k hdiv s) = k := by
  rw [epochOfPeriod_eq_iff, epochPeriodIdx_val]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [add_mul, one_mul]
  exact Nat.add_lt_add_left s.2 _

private lemma auxIdealObj_eq_epochAuxReg {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (k : Fin K) (z : Fin m → ℕ) (μ b : Fin K → Fin m → ℝ) :
    auxIdealObj I T k z μ b = epochAuxReg I T k z b +
      ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, μ k' i * b k' i := by
  rw [auxIdealObj_def, epochAuxReg_def]
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  push_cast
  rfl

/-- Epoch-`k` slice of the dual shadow-price trajectory `canonicalProxyDualTraj` with a final
step-`T/K` OGD state appended to satisfy `IsEpochProxyOGDTraj`. -/
noncomputable def epochSliceMu {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (hdiv : K ∣ T)
    (hM : 0 < T / K) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) (k : Fin K) :
    Fin (T / K + 1) → Fin K → Fin m → ℝ :=
  let traj := canonicalProxyDualTraj I T hdiv η μInit ω
  fun r k' i ↦
    if hr : r.1 < T / K then traj.μ (epochPeriodIdx K T k hdiv ⟨r.1, hr⟩) k' i
    else
      let last : Fin (T / K) := ⟨T / K - 1, Nat.sub_lt hM zero_lt_one⟩
      let tLast := epochPeriodIdx K T k hdiv last
      traj.μ tLast k' i + η * (traj.a tLast k' i - (traj.xtilde tLast k' i : ℝ))

/-- Unfolding formula for `epochSliceMu` at in-epoch steps `s.castSucc`. -/
@[simp]
lemma epochSliceMu_castSucc {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (hdiv : K ∣ T)
    (hM : 0 < T / K) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n) (k : Fin K)
    (s : Fin (T / K)) :
    epochSliceMu I T hdiv hM η μInit ω k s.castSucc =
      (canonicalProxyDualTraj I T hdiv η μInit ω).μ (epochPeriodIdx K T k hdiv s) := by
  ext k' i
  simp only [epochSliceMu, Fin.val_castSucc, s.2, ↓reduceDIte, Fin.eta]

/-- The epoch-`k` slice of `canonicalProxyDualTraj` satisfies `IsEpochProxyOGDTraj`. -/
theorem isEpochProxyOGDTraj_canonical {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (hdiv : K ∣ T) (hM : 0 < T / K) (η : ℝ) (μInit : Fin K → Fin m → ℝ) (ω : Fin T → Fin n)
    (k : Fin K) :
    let traj := canonicalProxyDualTraj I T hdiv η μInit ω
    let z₀ := fun i ↦ resPeriodCount traj.x 0 (k.1 * (T / K)) i
    IsEpochProxyOGDTraj I T k (fun s ↦ ω (epochPeriodIdx K T k hdiv s)) z₀ μInit η
      (fun s ↦ traj.xtilde (epochPeriodIdx K T k hdiv s))
      (fun s ↦ traj.a (epochPeriodIdx K T k hdiv s))
      (epochSliceMu I T hdiv hM η μInit ω k) := by
  intro traj z₀
  have htraj := isProxyDualTraj_canonicalProxyDualTraj I T hdiv η μInit ω
  rw [isEpochProxyOGDTraj_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k' hk' i
    have h0 : (0 : Fin (T / K + 1)) = (⟨0, hM⟩ : Fin (T / K)).castSucc := Fin.ext rfl
    rw [h0, epochSliceMu_castSucc]
    have hreset := htraj.reset (epochPeriodIdx K T k hdiv ⟨0, hM⟩) (by
      rw [epochOfPeriod_epochPeriodIdx, epochPeriodIdx_val]; simp) k'
      (by rw [epochOfPeriod_epochPeriodIdx]; exact hk')
    exact congrFun hreset i
  · intro s k' hk'
    rw [epochSliceMu_castSucc]
    have hpm := htraj.proxy_min (epochPeriodIdx K T k hdiv s) k'
      (by rw [epochOfPeriod_epochPeriodIdx]; exact hk')
    exact hpm
  · intro s
    rw [epochSliceMu_castSucc]
    have haux := htraj.aux_min (epochPeriodIdx K T k hdiv s)
    rw [epochOfPeriod_epochPeriodIdx] at haux
    refine ⟨haux.1, ?_⟩
    have heq : (fun b : Fin K → Fin m → ℝ ↦ epochAuxReg I T k z₀ b +
        ∑ k' : Fin K with k ≤ k', ∑ i : Fin m,
          traj.μ (epochPeriodIdx K T k hdiv s) k' i * b k' i) =
        auxIdealObj I T k z₀ (traj.μ (epochPeriodIdx K T k hdiv s)) :=
      funext fun b ↦ (auxIdealObj_eq_epochAuxReg I T k z₀ _ b).symm
    rw [heq]
    exact haux.2
  · intro s k' hk' i
    rw [epochSliceMu_castSucc]
    by_cases hs : s.1 + 1 < T / K
    · have hsucc : s.succ = (⟨s.1 + 1, hs⟩ : Fin (T / K)).castSucc := Fin.ext rfl
      rw [hsucc, epochSliceMu_castSucc]
      have hlt : (epochPeriodIdx K T k hdiv s).1 + 1 < (k.1 + 1) * (T / K) := by
        rw [epochPeriodIdx_val, add_mul, one_mul]; omega
      have hogd := htraj.ogd_step (epochPeriodIdx K T k hdiv s)
        (by rw [epochOfPeriod_epochPeriodIdx]; exact hlt) k'
        (by rw [epochOfPeriod_epochPeriodIdx]; exact hk') i
      have hltT : (epochPeriodIdx K T k hdiv s).1 + 1 < T :=
        lt_of_lt_of_le hlt ((Nat.mul_le_mul_right _ k.2).trans_eq (Nat.mul_div_cancel' hdiv))
      have heq_idx : (⟨(epochPeriodIdx K T k hdiv s).1 + 1, hltT⟩ : Fin T) =
          epochPeriodIdx K T k hdiv ⟨s.1 + 1, hs⟩ := by
        ext; simp [epochPeriodIdx_val]; ring
      simpa only [heq_idx] using hogd
    · have hs_eq : s.1 = T / K - 1 := by have := s.2; omega
      have hlast : s = ⟨T / K - 1, Nat.sub_lt hM zero_lt_one⟩ := Fin.ext hs_eq
      have hnot : ¬ s.succ.1 < T / K := by simp [Fin.val_succ]; omega
      simp only [epochSliceMu, hnot, ↓reduceDIte]
      subst hlast
      rfl

/-! ### Equivalence of full-horizon and epoch-sliced proxy costs and offline optima -/

private lemma proxyAssignTypeCount_eq_epoch_sum {K T n m : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k : Fin K) (k' : Fin K) (j : Fin n) (i : Fin m) :
    proxyAssignTypeCount K ω xtilde k k'.1 (k'.1 + 1) j i =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦ ω (epochPeriodIdx K T k hdiv s) = j),
        xtilde (epochPeriodIdx K T k hdiv s) k' i := by
  rw [proxyAssignTypeCount_def, Finset.sum_eq_single k' (fun q _ hne ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne) (by simp),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Nat.lt_succ_self _⟩ h]
  refine Finset.sum_bij (fun t ht ↦ ⟨t.1 - k.1 * (T / K), by
      have ht' := (Finset.mem_filter.mp ht).2
      rw [add_mul, one_mul] at ht'; omega⟩) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · have ht' := (Finset.mem_filter.mp ht).2
    have hlt : t.1 - k.1 * (T / K) < T / K := by
      have h2 := ht'.2.1; rw [add_mul, one_mul] at h2; omega
    have hidx : epochPeriodIdx K T k hdiv ⟨t.1 - k.1 * (T / K), hlt⟩ = t := by
      ext; simp only [epochPeriodIdx_val]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx, ht'.2.2]
  · have h1 := (Finset.mem_filter.mp ht₁).2.1
    have h2 := (Finset.mem_filter.mp ht₂).2.1
    have hval := congrArg Fin.val h
    dsimp only at hval
    ext; omega
  · have hs' := (Finset.mem_filter.mp hs).2
    have hlt : (epochPeriodIdx K T k hdiv s).1 < (k.1 + 1) * (T / K) := by
      rw [epochPeriodIdx_val, add_mul, one_mul]
      exact Nat.add_lt_add_left s.2 _
    have hge : k.1 * (T / K) ≤ (epochPeriodIdx K T k hdiv s).1 := by
      rw [epochPeriodIdx_val]; exact Nat.le_add_right _ _
    refine ⟨epochPeriodIdx K T k hdiv s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hge, hlt, hs'⟩, Fin.ext (by simp [epochPeriodIdx_val])⟩
  · have ht' := (Finset.mem_filter.mp ht).2
    have hlt : t.1 - k.1 * (T / K) < T / K := by
      have h2 := ht'.2.1; rw [add_mul, one_mul] at h2; omega
    have hidx : epochPeriodIdx K T k hdiv ⟨t.1 - k.1 * (T / K), hlt⟩ = t := by
      ext; simp only [epochPeriodIdx_val]; omega
    exact congrArg (fun u ↦ xtilde u k' i) hidx.symm

private lemma proxyAssignResCount_eq_epoch_sum {K T m : ℕ} (hdiv : K ∣ T)
    (xtilde : Fin T → Fin K → Fin m → ℕ) (k k' : Fin K) (_hk' : k ≤ k') (i : Fin m) :
    proxyAssignResCount K xtilde k k.1 (k'.1 + 1) i =
      ∑ k'' ∈ Finset.Icc k k', ∑ s : Fin (T / K),
        xtilde (epochPeriodIdx K T k hdiv s) k'' i := by
  rw [proxyAssignResCount_def, ← Finset.sum_filter]
  have hflt : Finset.univ.filter (fun q : Fin K ↦ k.1 ≤ q.1 ∧ q.1 < k'.1 + 1) =
      Finset.Icc k k' := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
    omega
  rw [hflt]
  refine Finset.sum_congr rfl fun k'' _ ↦ ?_
  refine Finset.sum_bij (fun t ht ↦ ⟨t.1 - k.1 * (T / K), by
      have ht' := (Finset.mem_filter.mp ht).2
      rw [add_mul, one_mul] at ht'; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h1 := (Finset.mem_filter.mp ht₁).2.1
      have h2 := (Finset.mem_filter.mp ht₂).2.1
      have hval := congrArg Fin.val h
      dsimp only at hval
      ext; omega) (fun s _ ↦ ?_) (fun t ht ↦ ?_)
  · have hlt : (epochPeriodIdx K T k hdiv s).1 < (k.1 + 1) * (T / K) := by
      rw [epochPeriodIdx_val, add_mul, one_mul]
      exact Nat.add_lt_add_left s.2 _
    have hge : k.1 * (T / K) ≤ (epochPeriodIdx K T k hdiv s).1 := by
      rw [epochPeriodIdx_val]; exact Nat.le_add_right _ _
    exact ⟨epochPeriodIdx K T k hdiv s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hge, hlt⟩, Fin.ext (by simp [epochPeriodIdx_val])⟩
  · have ht' := (Finset.mem_filter.mp ht).2
    have hlt : t.1 - k.1 * (T / K) < T / K := by
      have h2 := ht'.2; rw [add_mul, one_mul] at h2; omega
    have hidx : epochPeriodIdx K T k hdiv ⟨t.1 - k.1 * (T / K), hlt⟩ = t := by
      ext; simp only [epochPeriodIdx_val]; omega
    exact congrArg (fun u ↦ xtilde u k'' i) hidx.symm

/-- Exact equality between `proxyOnlineCost` and `epochProxyOnlineCost`. -/
theorem proxyOnlineCost_eq_epochProxyOnlineCost {K n m T : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (hM : 0 < T / K) (ω : Fin T → Fin n) (xtilde : Fin T → Fin K → Fin m → ℕ)
    (k : Fin K) (z : Fin m → ℕ) :
    proxyOnlineCost I T ω xtilde k z =
      epochProxyOnlineCost I T k (fun s ↦ ω (epochPeriodIdx K T k hdiv s)) z
        (fun s ↦ xtilde (epochPeriodIdx K T k hdiv s)) := by
  have hMpos : ((T / K : ℕ) : ℝ) ≠ 0 := by positivity
  rw [proxyOnlineCost_def, epochProxyOnlineCost_def]
  congr 1
  · have htype (j : Fin n) (i : Fin m) :
        (proxyAssignTypeCount K ω xtilde k k.1 K j i : ℝ) =
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦
                ω (epochPeriodIdx K T k hdiv s) = j),
              (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
      rw [proxyAssignTypeCount_def, ← Finset.sum_filter]
      have hflt : Finset.univ.filter (fun k' : Fin K ↦ k.1 ≤ k'.1 ∧ k'.1 < K) =
          Finset.univ.filter (fun k' : Fin K ↦ k ≤ k') := by
        ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, k'.2⟩⟩
      rw [hflt, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← Nat.cast_sum, ← proxyAssignTypeCount_eq_epoch_sum hdiv]
      rw [proxyAssignTypeCount_def, Finset.sum_eq_single k' (fun q _ hne ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne) (by simp),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Nat.lt_succ_self _⟩ h]
    calc (∑ j : Fin n, ∑ i : Fin m, I.cost j i * (proxyAssignTypeCount K ω xtilde k k.1 K j i : ℝ))
        = ∑ j : Fin n, ∑ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦
                ω (epochPeriodIdx K T k hdiv s) = j),
              I.cost j i * (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [htype j i, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦
                ω (epochPeriodIdx K T k hdiv s) = j),
              I.cost (ω (epochPeriodIdx K T k hdiv s)) i *
                (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
          rw [(Finset.mem_filter.mp hs).2]
      _ = ∑ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ j : Fin n, ∑ s ∈ Finset.univ.filter (fun s : Fin (T / K) ↦
                ω (epochPeriodIdx K T k hdiv s) = j),
              I.cost (ω (epochPeriodIdx K T k hdiv s)) i *
                (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ s : Fin (T / K), I.cost (ω (epochPeriodIdx K T k hdiv s)) i *
              (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (by ext s; simp [Finset.mem_biUnion]) fun _ _ ↦ rfl
          · intro j₁ _ j₂ _ hj
            rw [Function.onFun, Finset.disjoint_left]
            intro s hs₁ hs₂
            exact hj ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      _ = ∑ s : Fin (T / K), ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
            ∑ i : Fin m, I.cost (ω (epochPeriodIdx K T k hdiv s)) i *
              (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ) := by
          rw [Finset.sum_comm]
          have hstep := Finset.sum_congr rfl fun (k' : Fin K)
              (_ : k' ∈ Finset.univ.filter (fun q : Fin K ↦ k ≤ q)) ↦
            Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
              (t := (Finset.univ : Finset (Fin (T / K))))
              (f := fun i s ↦ I.cost (ω (epochPeriodIdx K T k hdiv s)) i *
                (xtilde (epochPeriodIdx K T k hdiv s) k' i : ℝ))
          exact hstep.trans Finset.sum_comm
  · congr 1
    rw [epochAuxReg_def]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hkk' : k ≤ k' := (Finset.mem_filter.mp hk').2
    rw [Finset.mul_sum]
    have hcast : ((k'.1 + 1 : ℕ) : ℝ) = (k'.1 + 1 : ℝ) := by push_cast; rfl
    rw [hcast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [proxyAssignResCount_eq_epoch_sum hdiv xtilde k k' hkk' i]
    simp_rw [div_div, ← Finset.sum_div]
    rw [Nat.cast_add, Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_div, mul_comm (↑k'.1 + 1 : ℝ)]

private lemma epochArrivalCount_eq_filter_card {K T n : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (k : Fin K) (j : Fin n) :
    epochArrivalCount K ω k j =
      (Finset.univ.filter (fun s : Fin (T / K) ↦ ω (epochPeriodIdx K T k hdiv s) = j)).card := by
  rw [epochArrivalCount_def, arrivalCount_def]
  refine Finset.card_bij (fun t ht ↦ ⟨t.1 - k.1 * (T / K), by
      have ht' := (Finset.mem_filter.mp ht).2
      rw [add_mul, one_mul] at ht'; omega⟩) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    (fun s hs ↦ ?_)
  · have ht' := (Finset.mem_filter.mp ht).2
    have hlt : t.1 - k.1 * (T / K) < T / K := by
      have h2 := ht'.2.1; rw [add_mul, one_mul] at h2; omega
    have hidx : epochPeriodIdx K T k hdiv ⟨t.1 - k.1 * (T / K), hlt⟩ = t := by
      ext; simp only [epochPeriodIdx_val]; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hidx, ht'.2.2]
  · have h1 := (Finset.mem_filter.mp ht₁).2.1
    have h2 := (Finset.mem_filter.mp ht₂).2.1
    have hval := congrArg Fin.val h
    dsimp only at hval
    ext; omega
  · have hs' := (Finset.mem_filter.mp hs).2
    have hlt : (epochPeriodIdx K T k hdiv s).1 < (k.1 + 1) * (T / K) := by
      rw [epochPeriodIdx_val, add_mul, one_mul]
      exact Nat.add_lt_add_left s.2 _
    have hge : k.1 * (T / K) ≤ (epochPeriodIdx K T k hdiv s).1 := by
      rw [epochPeriodIdx_val]; exact Nat.le_add_right _ _
    refine ⟨epochPeriodIdx K T k hdiv s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hge, hlt, hs'⟩, Fin.ext (by simp [epochPeriodIdx_val])⟩

/-- Exact equality between `proxyOfflineOpt` and `epochProxyOfflineOpt`. -/
theorem proxyOfflineOpt_eq_epochProxyOfflineOpt {K n m T : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) :
    proxyOfflineOpt I T ω k z =
      epochProxyOfflineOpt I T k (fun s ↦ ω (epochPeriodIdx K T k hdiv s)) z := by
  rw [proxyOfflineOpt_def, epochProxyOfflineOpt_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, isFeasibleProxyOfflinePlan_iff,
    isFeasibleEpochProxyPlan_iff, ← epochArrivalCount_eq_filter_card hdiv ω k]
  have hplan_eq (Z : Fin K → Fin n → Fin m → ℕ) :
      proxyOfflinePlanCost I T k z Z = epochProxyOfflinePlanCost I T k z Z := by
    rw [proxyOfflinePlanCost_def, epochProxyOfflinePlanCost_def, epochAuxReg_def]
    congr 1
    · calc (∑ j : Fin n, ∑ i : Fin m, I.cost j i *
              ((∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), Z k' j i : ℕ) : ℝ))
          = ∑ j : Fin n, ∑ i : Fin m,
              ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'), I.cost j i * (Z k' j i : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Nat.cast_sum, Finset.mul_sum]
        _ = ∑ i : Fin m, ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
              ∑ j : Fin n, I.cost j i * (Z k' j i : ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k' ∈ Finset.univ.filter (fun k' : Fin K ↦ k ≤ k'),
              ∑ j : Fin n, ∑ i : Fin m, I.cost j i * (Z k' j i : ℝ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k' _ ↦ Finset.sum_comm
    · congr 1
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [Finset.mul_sum]
      have hcast : (k'.1 + 1 : ℝ) = ((k'.1 + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      simp_rw [div_div, ← Finset.sum_div]
      rw [Nat.cast_add, Nat.cast_sum]
      simp_rw [Nat.cast_sum]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_div, mul_comm (↑k'.1 + 1 : ℝ)]
  constructor
  · rintro ⟨Z, ⟨h1, h2, _⟩, rfl⟩
    exact ⟨Z, ⟨h1, h2⟩, (hplan_eq Z).symm⟩
  · rintro ⟨Z, ⟨h1, h2⟩, rfl⟩
    let Z' : Fin K → Fin n → Fin m → ℕ := fun k' j i ↦ if k ≤ k' then Z k' j i else 0
    refine ⟨Z', ⟨fun k' hk' j ↦ by simp [Z', hk', h1 k' hk' j],
        fun k' hk' j i hi ↦ by simp [Z', hk', h2 k' hk' j i hi],
        fun k' hk' _ _ ↦ by simp [Z', not_le.mpr hk']⟩, ?_⟩
    rw [hplan_eq Z']
    rw [epochProxyOfflinePlanCost_def, epochProxyOfflinePlanCost_def]
    congr 1
    · refine Finset.sum_congr rfl fun k' hk' ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z', (Finset.mem_filter.mp hk').2]
    · congr 1; rw [epochAuxReg_def, epochAuxReg_def]
      refine Finset.sum_congr rfl fun k' _ ↦ congrArg _ <| Finset.sum_congr rfl fun i _ ↦
        congrArg (I.devCost k' i) <| congrArg _ <| Finset.sum_congr rfl fun k'' hk'' ↦ ?_
      have hk''1 := (Finset.mem_Icc.mp hk'').1
      have hsumZ : (∑ j : Fin n, (Z' k'' j i : ℝ)) = ∑ j : Fin n, (Z k'' j i : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Z', hk''1]
      rw [hsumZ]

/-! ### Measurability, integrability, and arrival-prefix dependence -/

private lemma dependsOnlyOnArrivals_of_agree {Ω α : Type*} {T n : ℕ} [Nonempty (Fin n)]
    (j_arr : Fin T → Ω → Fin n) (S : Finset (Fin T)) (X : (Fin T → Fin n) → α)
    (hagree : ∀ ω₁ ω₂ : Fin T → Fin n, (∀ τ ∈ S, ω₁ τ = ω₂ τ) → X ω₁ = X ω₂) :
    DependsOnlyOnArrivals j_arr S (fun s ↦ X (fun t ↦ j_arr t s)) := by
  classical
  rw [dependsOnlyOnArrivals_iff]
  let d₀ : Fin n := Classical.arbitrary (Fin n)
  let pad : (↥S → Fin n) → (Fin T → Fin n) := fun u τ ↦ if h : τ ∈ S then u ⟨τ, h⟩ else d₀
  refine ⟨fun u ↦ X (pad u), fun s ↦ ?_⟩
  exact hagree (fun t ↦ j_arr t s) (pad fun t ↦ j_arr t.1 s) fun τ hτ ↦ by simp [pad, hτ]

private lemma dependsOnlyOnArrivals_z0 {Ω : Type*} {K n m T : ℕ} [Nonempty (Fin n)]
    (I : AllocationInstance K n m) (hdiv : K ∣ T) (η : ℝ) (μInit : Fin K → Fin m → ℝ)
    (j_arr : Fin T → Ω → Fin n) (k : Fin K) :
    DependsOnlyOnArrivals j_arr (epochBeforeFinset K T k)
      (fun s i ↦ resPeriodCount
        (canonicalProxyDualTraj I T hdiv η μInit (fun t ↦ j_arr t s)).x 0 (k.1 * (T / K)) i) := by
  refine dependsOnlyOnArrivals_of_agree j_arr (epochBeforeFinset K T k)
    (fun ω i ↦ resPeriodCount (canonicalProxyDualTraj I T hdiv η μInit ω).x 0 (k.1 * (T / K)) i)
    fun ω₁ ω₂ hagree ↦ ?_
  ext i
  simp only [resPeriodCount_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t.1 < k.1 * (T / K) := (Finset.mem_filter.mp ht).2.2
  have heq := (canonicalProxyDualTraj_eq_of_prefix_eq I T hdiv η μInit t fun τ hτ ↦
    hagree τ (by rw [epochBeforeFinset_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt hτ ht'⟩)).2.1
  rw [heq]

private lemma dependsOnlyOnArrivals_step_mu {Ω : Type*} {K n m T : ℕ} [Nonempty (Fin n)]
    (I : AllocationInstance K n m) (hdiv : K ∣ T) (hM : 0 < T / K) (η : ℝ)
    (μInit : Fin K → Fin m → ℝ) (j_arr : Fin T → Ω → Fin n) (k : Fin K) (s : Fin (T / K)) :
    DependsOnlyOnArrivals j_arr (stepBeforeFinset K T k s.1)
      (fun ω ↦ epochSliceMu I T hdiv hM η μInit (fun t ↦ j_arr t ω) k s.castSucc) := by
  simp_rw [epochSliceMu_castSucc]
  refine dependsOnlyOnArrivals_of_agree j_arr (stepBeforeFinset K T k s.1)
    (fun ω ↦ (canonicalProxyDualTraj I T hdiv η μInit ω).μ (epochPeriodIdx K T k hdiv s))
    fun ω₁ ω₂ hagree ↦ ?_
  refine (canonicalProxyDualTraj_mu_eq_of_lt I T hdiv η μInit (epochPeriodIdx K T k hdiv s)
    fun τ hτ ↦ hagree τ ?_).1
  rw [stepBeforeFinset_def]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [epochPeriodIdx_val] using hτ⟩

private lemma integrable_comp_arrivals' {Ω : Type*} [MeasurableSpace Ω] {n T : ℕ}
    {P : Measure Ω} {p : Fin n → ℝ} (hp : IsProbDist p) {arr : Fin T → Ω → Fin n}
    (harr : ∀ t : Fin T, HasLaw (arr t) (arrivalMeasure hp) P) [IsProbabilityMeasure P]
    (f : (Fin T → Fin n) → ℝ) : Integrable (fun s ↦ f (fun t ↦ arr t s)) P := by
  have := hp.nonempty
  have hne : Nonempty (Fin T → Fin n) := if hT : T = 0 then ⟨hT ▸ Fin.elim0⟩ else
    ⟨fun _ ↦ Classical.arbitrary (Fin n)⟩
  exact Integrable.of_bound ((measurable_of_finite f).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun t ↦ (harr t).aemeasurable)).aestronglyMeasurable
    ((Finset.univ.sup' Finset.univ_nonempty fun ω ↦ ‖f ω‖₊ : ℝ≥0) : ℝ)
    (Filter.Eventually.of_forall fun _ ↦ by
      exact_mod_cast Finset.le_sup' (fun ω ↦ ‖f ω‖₊) (Finset.mem_univ _))

/-! ### Main Theorem (`thm:regret`) -/

/-- Explicit finite-sample expected regret bound for Algorithm 2 (`canonicalProxyDualTraj`). -/
theorem thm_regret_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T) (hK : 0 < K)
    {p : Fin n → ℝ} (hp : IsProbDist p) {arr : Fin T → Ω → Fin n}
    (hj_iid : IsIIDArrivals P hp arr) (μInit : Fin K → Fin m → ℝ) {η : ℝ} (hη : 0 < η) :
    let traj := fun ω : Fin T → Fin n ↦ canonicalProxyDualTraj I T hdiv η μInit ω
    let C : ℝ := I.lipschitzBound * m + m * cMax I + 1
    ∫ s, regret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).x ∂P ≤
      ((∑ k : Fin K, ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
        (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2) / η +
      (η / 2) * (T : ℝ) * ((K : ℝ) * (m : ℝ)) +
      3 * (n : ℝ) * C * ((K : ℝ) ^ (5 / 2 : ℝ) + (K : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (T : ℝ) := by
  intro traj C
  have ⟨hj_ind, hj_law⟩ := (isIIDArrivals_def P hp arr).mp hj_iid
  have := hj_ind.isProbabilityMeasure
  have := hp.nonempty
  by_cases hT : T = 0
  · subst hT
    have hreg0 : (fun s ↦ regret I 0 (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).x) =
        fun _ ↦ 0 := by
      ext s
      rw [regret_def, totalCost_def]
      have hdiv0 : 0 / K = 0 := Nat.zero_div K
      have hoff0 : offlineOpt I 0 (fun t ↦ arr t s) = 0 := by
        obtain ⟨Z, hZ, hcost⟩ := exists_isMinOn_offlineOpt I 0 (fun t ↦ arr t s)
        rw [isFeasibleOfflinePlan_iff] at hZ
        have hZ0 (k j i) : Z k j i = 0 := by
          have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
            (hZ.1 k j)
          simp [epochArrivalCount_def, arrivalCount_def, hdiv0] at hle
          omega
        rw [← hcost, epochPlanTotalCost_def]
        simp [hZ0, hdiv0]
      simp [typePeriodCount_def, hdiv0, hoff0]
    rw [hreg0, integral_zero]
    have hnum : 0 ≤ (∑ k : Fin K, ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
        (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2 := by
      refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have h1 : 0 ≤ ((∑ k : Fin K, ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
        (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2) / η := div_nonneg hnum hη.le
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    exact h1
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hKT : K ≤ T := Nat.le_of_dvd hTpos hdiv
    have hM : 0 < T / K := Nat.div_pos hKT hK
    have hxtilde (ω : Fin T → Fin n) (t : Fin T) (k' : Fin K)
        (hk' : epochOfPeriod K T hdiv t ≤ k') :
        IsFeasibleAssign I.allowed (ω t) ((traj ω).xtilde t k') :=
      ((isProxyDualTraj_canonicalProxyDualTraj I T hdiv η μInit ω).proxy_min t k' hk').1
    have hx_eq (ω : Fin T → Fin n) (t : Fin T) :
        (traj ω).x t = (traj ω).xtilde t (epochOfPeriod K T hdiv t) :=
      (isProxyDualTraj_canonicalProxyDualTraj I T hdiv η μInit ω).primal_eq t
    have hj_law' : ∀ t : Fin T,
        HasLaw (arr t) (TauCeti.Probability.categoricalMeasure (toStdSimplexNNReal hp)) P :=
      fun t ↦ (arrivalMeasure_def hp) ▸ hj_law t
    have h1 := alg_costs_vs_proxy_regret I hdiv hK hp hj_ind hj_law'
      (fun ω ↦ (traj ω).xtilde) (fun ω ↦ (traj ω).x) hxtilde hx_eq
    have h2 := proxy_cost_epoch_1 I hdiv hK hp hj_ind hj_law'
    have h3 (k : Fin K) :
        ∫ s, proxyRegret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).xtilde
          (traj (fun t ↦ arr t s)).x k ∂P ≤
          ((∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
            (m : ℝ) * (K : ℝ) ^ 3 * I.lipschitzBound ^ 2) / η +
          (η / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ)) := by
      let z₀ : Ω → Fin m → ℕ :=
        fun s i ↦ resPeriodCount (traj (fun t ↦ arr t s)).x 0 (k.1 * (T / K)) i
      have hrew : (fun s ↦ proxyRegret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).xtilde
            (traj (fun t ↦ arr t s)).x k) =
          fun s ↦ epochProxyOnlineCost I T k (fun s' ↦ arr (epochPeriodIdx K T k hdiv s') s)
              (z₀ s) (fun s' ↦ (traj (fun t ↦ arr t s)).xtilde (epochPeriodIdx K T k hdiv s')) -
            epochProxyOfflineOpt I T k (fun s' ↦ arr (epochPeriodIdx K T k hdiv s') s)
              (z₀ s) := by
        ext s
        rw [proxyRegret_def, proxyOnlineCost_eq_epochProxyOnlineCost I hdiv hM,
          proxyOfflineOpt_eq_epochProxyOfflineOpt I hdiv]
      rw [hrew]
      have hXa : AEMeasurable (fun s (τ : Fin T) ↦ arr τ s) P :=
        AEMeasurable.of_eval fun t ↦ (hj_law t).aemeasurable
      have hx_meas : AEStronglyMeasurable (fun s ↦ epochProxyOnlineCost I T k
          (fun s' ↦ arr (epochPeriodIdx K T k hdiv s') s) (z₀ s)
          (fun s' ↦ (traj (fun t ↦ arr t s)).xtilde (epochPeriodIdx K T k hdiv s'))) P :=
        (Measurable.of_discrete (α := Fin T → Fin n) (f := fun ω ↦ epochProxyOnlineCost I T k
          (fun s' ↦ ω (epochPeriodIdx K T k hdiv s'))
          (fun i ↦ resPeriodCount (traj ω).x 0 (k.1 * (T / K)) i)
          (fun s' ↦ (traj ω).xtilde (epochPeriodIdx K T k hdiv s')))).comp_aemeasurable hXa
          |>.aestronglyMeasurable
      have hx_feas (s : Ω) (t : Fin T) :
          IsFeasibleAssign I.allowed (arr t s) ((traj (fun τ ↦ arr τ s)).x t) := by
        rw [hx_eq (fun τ ↦ arr τ s) t]
        exact hxtilde (fun τ ↦ arr τ s) t (epochOfPeriod K T hdiv t) le_rfl
      exact expected_epochProxyRegret_le I hdiv hM k hp hj_iid
        (dependsOnlyOnArrivals_z0 I hdiv η μInit arr k)
        (fun s i ↦ resPeriodCount_zero_le (fun t ↦ arr t s) (hx_feas s) _ i)
        μInit hη (dependsOnlyOnArrivals_step_mu I hdiv hM η μInit arr k) hx_meas
        (fun s ↦ isEpochProxyOGDTraj_canonical I T hdiv hM η μInit (fun t ↦ arr t s) k)
    have hsum3 :
        (∑ k : Fin K, ∫ s, proxyRegret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).xtilde
          (traj (fun t ↦ arr t s)).x k ∂P) ≤
        ((∑ k : Fin K, ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
          (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2) / η +
        (η / 2) * (T : ℝ) * ((K : ℝ) * (m : ℝ)) := by
      refine (Finset.sum_le_sum fun k _ ↦ h3 k).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hKT_eq : (K : ℝ) * ((T / K : ℕ) : ℝ) = (T : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdiv
      rw [show (K : ℝ) * ((m : ℝ) * (K : ℝ) ^ 3 * I.lipschitzBound ^ 2) =
        (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2 by ring]
      rw [show (K : ℝ) * ((η / 2) * ((T / K : ℕ) : ℝ) * ((K : ℝ) * (m : ℝ))) =
        (η / 2) * ((K : ℝ) * ((T / K : ℕ) : ℝ)) * ((K : ℝ) * (m : ℝ)) by ring, hKT_eq]
    have hint_tot := integrable_comp_arrivals' hp hj_law fun ω ↦ totalCost I T ω (traj ω).x
    have hint_off := integrable_comp_arrivals' hp hj_law fun ω ↦ offlineOpt I T ω
    simp_rw [regret_def]
    rw [integral_sub hint_tot hint_off]
    dsimp only [C] at h1 h2 ⊢
    linarith

/-- **Theorem 1 (`thm:regret`)**: For `η = Θ(√(K / T))`, the expected regret of Algorithm 2
(`canonicalProxyDualTraj`) is `O(K ^ (5 / 2) * √T)` as `T → ∞` over multiples of `K`. -/
theorem thm_regret {K n m : ℕ} (I : AllocationInstance K n m) (hK : 0 < K)
    {p : Fin n → ℝ} (hp : IsProbDist p) (μInit : Fin K → Fin m → ℝ)
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {P : ∀ T, Measure (Ω T)}
    {arr : ∀ T, Fin T → Ω T → Fin n}
    (hj_iid : ∀ T, K ∣ T → 0 < T / K → IsIIDArrivals (P T) hp (arr T))
    {η : ℕ → ℝ} (hη_pos : ∀ᶠ T in atTop ⊓ 𝓟 {T : ℕ | K ∣ T}, 0 < η T)
    (hη_theta : η =Θ[atTop ⊓ 𝓟 {T : ℕ | K ∣ T}]
      (fun T : ℕ ↦ Real.sqrt ((K : ℝ) / (T : ℝ)))) :
    (fun T : ℕ ↦ if hdiv : K ∣ T then
        ∫ s, regret I T (fun t ↦ arr T t s)
          (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      else 0) =O[atTop ⊓ 𝓟 {T : ℕ | K ∣ T}]
        (fun T : ℕ ↦ (K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := (isBigO_iff'').mp hη_theta.isBigO_symm
  obtain ⟨C₂, _, hC₂⟩ := isBigO_iff'.mp hη_theta.isBigO
  let A : ℝ := (∑ k : Fin K, ∑ k' : Fin K with k ≤ k', ∑ i : Fin m, (μInit k' i) ^ 2) +
    (K : ℝ) ^ 4 * (m : ℝ) * I.lipschitzBound ^ 2
  let C : ℝ := I.lipschitzBound * m + m * cMax I + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK52 : (0 : ℝ) < (K : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hA_nn : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by have := I.lipschitzBound_nonneg; positivity)
  have hC_nn : 0 ≤ C := by have := I.lipschitzBound_nonneg; have := cMax_nonneg I; positivity
  let M : ℝ := (A / c₁) / ((K : ℝ) ^ (3 : ℝ)) +
    (C₂ / 2) * (m : ℝ) / ((K : ℝ) ^ (1 : ℝ)) + 3 * (n : ℝ) * C * (1 + (K : ℝ) ^ (-1 : ℝ))
  refine IsBigO.of_bound M ?_
  filter_upwards [Filter.eventually_inf_principal.mpr (.of_forall fun _ h ↦ h),
    (eventually_ge_atTop K).filter_mono inf_le_left, hη_pos, hc₁, hC₂] with
      T hdiv hKT hηT hc₁T hC₂T
  have hTpos : 0 < T := lt_of_lt_of_le hK hKT
  have hM : 0 < T / K := Nat.div_pos hKT hK
  have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hsqrtK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTposR
  have hsqrt_div : Real.sqrt ((K : ℝ) / (T : ℝ)) = Real.sqrt (K : ℝ) / Real.sqrt (T : ℝ) :=
    Real.sqrt_div hKpos.le (T : ℝ)
  simp only [Real.norm_eq_abs, abs_of_pos hηT, hsqrt_div,
    abs_of_pos (div_pos hsqrtK hsqrtT)] at hc₁T hC₂T
  have hreg := thm_regret_bound I hdiv hK hp (hj_iid T hdiv hM) μInit hηT
  dsimp only at hreg
  have ⟨hj_ind, _⟩ := (isIIDArrivals_def (P T) hp (arr T)).mp (hj_iid T hdiv hM)
  have := hj_ind.isProbabilityMeasure
  have hnonneg : 0 ≤ ∫ s, regret I T (fun t ↦ arr T t s)
      (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T) := by
    refine integral_nonneg (Pi.le_def.mpr fun s ↦ ?_)
    change (0 : ℝ) ≤ regret I T (fun t ↦ arr T t s)
      (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr T t s)).x
    rw [regret_def, sub_nonneg]
    refine offlineOpt_le_totalCost I hdiv (fun t ↦ arr T t s) fun t ↦ ?_
    rw [(isProxyDualTraj_canonicalProxyDualTraj I T hdiv (η T) μInit
      (fun t ↦ arr T t s)).primal_eq t]
    exact ((isProxyDualTraj_canonicalProxyDualTraj I T hdiv (η T) μInit
      (fun t ↦ arr T t s)).proxy_min t _ le_rfl).1
  have h1_inv : 1 / η T ≤ (1 / c₁) * (Real.sqrt (T : ℝ) / Real.sqrt (K : ℝ)) := by
    calc 1 / η T ≤ 1 / (c₁ * (Real.sqrt (K : ℝ) / Real.sqrt (T : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hc₁T
      _ = (1 / c₁) * (Real.sqrt (T : ℝ) / Real.sqrt (K : ℝ)) := by
          field_simp [hc₁_pos.ne', hsqrtK.ne', hsqrtT.ne']
  have hterm1 : A / η T ≤ ((A / c₁) / ((K : ℝ) ^ (3 : ℝ))) *
      ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
    have hK_eq : Real.sqrt (K : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ) = (K : ℝ) ^ (3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]
      norm_num
    calc A / η T = A * (1 / η T) := div_eq_mul_one_div A (η T)
      _ ≤ A * ((1 / c₁) * (Real.sqrt (T : ℝ) / Real.sqrt (K : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_inv hA_nn
      _ = ((A / c₁) / ((K : ℝ) ^ (3 : ℝ))) * ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
          field_simp [hc₁_pos.ne', hsqrtK.ne', hKpos.ne']
          rw [mul_assoc, hK_eq]
  have hterm2 : (η T / 2) * (T : ℝ) * ((K : ℝ) * (m : ℝ)) ≤
      ((C₂ / 2) * (m : ℝ) / ((K : ℝ) ^ (1 : ℝ))) * ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
    have hT_sq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hTposR.le
    have hK_eq : Real.sqrt (K : ℝ) * (K : ℝ) ^ (1 : ℝ) * (K : ℝ) = (K : ℝ) ^ (5 / 2 : ℝ) := by
      calc Real.sqrt (K : ℝ) * (K : ℝ) ^ (1 : ℝ) * (K : ℝ)
          = (K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (1 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = (K : ℝ) ^ (1 / 2 + 1 + 1 : ℝ) := by
            rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]
        _ = (K : ℝ) ^ (5 / 2 : ℝ) := by norm_num
    have h_mul : η T * (T : ℝ) ≤ C₂ * Real.sqrt (K : ℝ) * Real.sqrt (T : ℝ) := by
      calc η T * (T : ℝ) ≤ (C₂ * (Real.sqrt (K : ℝ) / Real.sqrt (T : ℝ))) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hC₂T hTposR.le
        _ = C₂ * Real.sqrt (K : ℝ) * ((Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) / Real.sqrt (T : ℝ))
            := by rw [hT_sq]; ring
        _ = C₂ * Real.sqrt (K : ℝ) * Real.sqrt (T : ℝ) := by field_simp [hsqrtT.ne']
    calc (η T / 2) * (T : ℝ) * ((K : ℝ) * (m : ℝ))
        = (η T * (T : ℝ)) * (((K : ℝ) * (m : ℝ)) / 2) := by ring
      _ ≤ (C₂ * Real.sqrt (K : ℝ) * Real.sqrt (T : ℝ)) * (((K : ℝ) * (m : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_right h_mul (by positivity)
      _ = ((C₂ / 2) * (m : ℝ) / ((K : ℝ) ^ (1 : ℝ))) *
            ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
          field_simp [hKpos.ne']
          rw [← hK_eq]; ring
  have hterm3 : 3 * (n : ℝ) * C * ((K : ℝ) ^ (5 / 2 : ℝ) + (K : ℝ) ^ (3 / 2 : ℝ)) *
        Real.sqrt (T : ℝ) =
      (3 * (n : ℝ) * C * (1 + (K : ℝ) ^ (-1 : ℝ))) *
        ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
    have hK32 : (K : ℝ) ^ (3 / 2 : ℝ) = (K : ℝ) ^ (-1 : ℝ) * (K : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add hKpos]; norm_num
    rw [hK32]; ring
  simp only [hdiv, ↓reduceDIte, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (mul_nonneg hK52.le hsqrtT.le)]
  calc ∫ s, regret I T (fun t ↦ arr T t s)
        (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr T t s)).x ∂(P T)
      ≤ A / η T + (η T / 2) * (T : ℝ) * ((K : ℝ) * (m : ℝ)) +
          3 * (n : ℝ) * C * ((K : ℝ) ^ (5 / 2 : ℝ) + (K : ℝ) ^ (3 / 2 : ℝ)) *
            Real.sqrt (T : ℝ) := hreg
    _ ≤ M * ((K : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
        dsimp only [M]; linarith

/-! ### Joint non-vacuity on a non-degenerate `K = 2, n = 2, m = 2` instance -/

/-- Non-degenerate `K = 2, n = 2, m = 2` intended-domain instance with heterogeneous costs,
asymmetric feasibility sets, time-varying targets, and absolute deviation penalties. -/
noncomputable def exampleMultiEpochInstance : AllocationInstance 2 2 2 :=
  absPenaltyInstance 2 2 2
    (fun j i ↦ if j = i then -1 else 1 / 2)
    (fun j ↦ if j = 0 then Finset.univ else {1})
    (fun k i ↦ if k = i then 1 / 4 else 1 / 2)
    (fun k i ↦ by fin_cases k <;> fin_cases i <;> simp <;> norm_num)
    (fun _ _ ↦ 2)
    (fun _ _ ↦ by norm_num)

/-- Arrival distribution `(1/3, 2/3)` on `Fin 2` for the joint non-vacuity witness. -/
lemma exampleArrivalProb_isProbDist : IsProbDist (![1 / 3, 2 / 3] : Fin 2 → ℝ) :=
  isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- Joint non-vacuity witness confirming all hypotheses of `thm_regret_bound` and `thm_regret`
hold simultaneously on `exampleMultiEpochInstance` under `arrivalProductMeasure`. -/
theorem thm_regret_nonvacuity_example :
    let I := exampleMultiEpochInstance
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let hp : IsProbDist p := exampleArrivalProb_isProbDist
    let μInit : Fin 2 → Fin 2 → ℝ := 0
    let η : ℕ → ℝ := fun T ↦ Real.sqrt (2 / (T : ℝ))
    (∀ T : ℕ, 0 < T → ∀ hdiv : 2 ∣ T,
      let P := arrivalProductMeasure hp T
      let arr : Fin T → (Fin T → Fin 2) → Fin 2 := fun t ω ↦ ω t
      ∃ (traj : (Fin T → Fin 2) → ProxyDualTraj T 2 2),
        (∀ ω, IsProxyDualTraj I T hdiv (η T) μInit ω
          (traj ω).xtilde (traj ω).x (traj ω).a (traj ω).μ) ∧
        0 ≤ ∫ s, regret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).x ∂P ∧
        ∫ s, regret I T (fun t ↦ arr t s) (traj (fun t ↦ arr t s)).x ∂P ≤
          ((2 : ℝ) ^ 4 * 2 * I.lipschitzBound ^ 2) / η T +
            (η T / 2) * (T : ℝ) * (2 * 2) +
            3 * 2 * (I.lipschitzBound * 2 + 2 * cMax I + 1) *
              ((2 : ℝ) ^ (5 / 2 : ℝ) + (2 : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt (T : ℝ)) ∧
    ((fun T : ℕ ↦ if hdiv : 2 ∣ T then
        ∫ s, regret I T (fun t ↦ s t)
          (canonicalProxyDualTraj I T hdiv (η T) μInit s).x ∂(arrivalProductMeasure hp T)
      else 0) =O[atTop ⊓ 𝓟 {T : ℕ | 2 ∣ T}]
        fun T : ℕ ↦ (2 : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (T : ℝ)) := by
  intro I p hp μInit η
  constructor
  · intro T hT hdiv
    let P := arrivalProductMeasure hp T
    let arr : Fin T → (Fin T → Fin 2) → Fin 2 := fun t ω ↦ ω t
    have hiid := isIIDArrivals_eval_arrivalProductMeasure hp T
    have hηpos : 0 < η T := Real.sqrt_pos.mpr (by positivity)
    have hbound := thm_regret_bound I hdiv zero_lt_two hp hiid μInit hηpos
    dsimp only at hbound
    simp only [μInit, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add, Nat.cast_ofNat] at hbound
    have hnn : 0 ≤ ∫ s, regret I T (fun t ↦ arr t s)
        (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr t s)).x ∂P := by
      refine integral_nonneg (Pi.le_def.mpr fun s ↦ ?_)
      change (0 : ℝ) ≤ regret I T (fun t ↦ arr t s)
        (canonicalProxyDualTraj I T hdiv (η T) μInit (fun t ↦ arr t s)).x
      rw [regret_def, sub_nonneg]
      refine offlineOpt_le_totalCost I hdiv (fun t ↦ arr t s) fun t ↦ ?_
      rw [(isProxyDualTraj_canonicalProxyDualTraj I T hdiv (η T) μInit
        (fun t ↦ arr t s)).primal_eq t]
      exact ((isProxyDualTraj_canonicalProxyDualTraj I T hdiv (η T) μInit
        (fun t ↦ arr t s)).proxy_min t _ le_rfl).1
    exact ⟨canonicalProxyDualTraj I T hdiv (η T) μInit,
      fun ω ↦ isProxyDualTraj_canonicalProxyDualTraj I T hdiv (η T) μInit ω, hnn, hbound⟩
  · have hη_pos : ∀ᶠ T in atTop ⊓ 𝓟 {T : ℕ | 2 ∣ T}, 0 < η T := by
      filter_upwards [(eventually_gt_atTop 0).filter_mono inf_le_left] with T hT
      exact Real.sqrt_pos.mpr (by positivity)
    have hη_theta : η =Θ[atTop ⊓ 𝓟 {T : ℕ | 2 ∣ T}]
        (fun T : ℕ ↦ Real.sqrt ((2 : ℝ) / (T : ℝ))) := by
      simpa only [η, Nat.cast_ofNat] using isTheta_refl
        (fun T : ℕ ↦ Real.sqrt ((2 : ℝ) / (T : ℝ))) (atTop ⊓ 𝓟 {T : ℕ | 2 ∣ T})
    exact thm_regret I zero_lt_two hp μInit
      (fun T _ _ ↦ isIIDArrivals_eval_arrivalProductMeasure hp T) hη_pos hη_theta

end Papers.arxiv_2412_12321
