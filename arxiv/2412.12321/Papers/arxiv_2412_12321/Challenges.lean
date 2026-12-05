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

public import Papers.arxiv_2412_12321.Model
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Challenges of Multi-Epoch Target Following

Formalizes Section 3 (`parts/challenges.tex`), Appendix A (`parts/single_epoch_alg.tex`), and
myopic benchmarks (`parts/experiments.tex`, `parts/apx_exper.tex`): `myopicOfflineOpt`,
`myopicEpochCost`, `HasMyopicVanishingRegret`, Proposition 1 (`prop_myopic_is_bad`),
Algorithm 1 (`IsNaivePrimalDualTraj`, `exists_naivePrimalDualTraj`), Proposition 2
(`prop_bad_example`, `prop_bad_example_linear`), `footnote5_counterexample`,
`IsSingleEpochDualGDTraj`, `myopicEpochTarget`, `smartMyopicEpochTarget`,
`IsMyopicBenchmarkTraj`, and `singleEpoch_eq_epoch0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2412_12321

/-! ### Myopic offline optimum and vanishing regret -/

/-- Single-epoch myopic feasibility for `Z` on arrival sequence `ω` in epoch `k`. -/
def IsFeasibleMyopicPlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (Z : Fin n → Fin m → ℕ) : Prop :=
  (∀ j, ∑ i, Z j i ≤ epochArrivalCount K ω k j) ∧ (∀ j i, i ∉ I.allowed j → Z j i = 0)
@[simp] lemma isFeasibleMyopicPlan_iff {K n m : ℕ} {I : AllocationInstance K n m} {T : ℕ}
    {ω : Fin T → Fin n} {k : Fin K} {Z : Fin n → Fin m → ℕ} :
    IsFeasibleMyopicPlan I T ω k Z ↔ (∀ j, ∑ i, Z j i ≤ epochArrivalCount K ω k j) ∧
      (∀ j i, i ∉ I.allowed j → Z j i = 0) := by rfl
lemma isFeasibleMyopicPlan_zero {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) : IsFeasibleMyopicPlan I T ω k 0 := by simp

/-- Myopic epoch-`k` assignment and deviation cost of `Z` given prior consumption `z`. -/
noncomputable def myopicPlanCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (Z : Fin n → Fin m → ℕ) : ℝ :=
  (∑ j, ∑ i, I.cost j i * (Z j i : ℝ)) + (((k.1 + 1) * (T / K) : ℕ) : ℝ) *
    ∑ i, I.devCost k i (((z i + ∑ j, Z j i : ℕ) : ℝ) / (((k.1 + 1) * (T / K) : ℕ) : ℝ))
lemma myopicPlanCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (k : Fin K)
    (z : Fin m → ℕ) (Z : Fin n → Fin m → ℕ) : myopicPlanCost I T k z Z =
      (∑ j, ∑ i, I.cost j i * (Z j i : ℝ)) + (((k.1 + 1) * (T / K) : ℕ) : ℝ) * ∑ i,
        I.devCost k i (((z i + ∑ j, Z j i : ℕ) : ℝ) / (((k.1 + 1) * (T / K) : ℕ) : ℝ)) := by rfl

/-- Myopic offline optimum `V_k^{myo-off}[ω_k | z]` for epoch `k` given prior consumption `z`. -/
noncomputable def myopicOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) : ℝ :=
  sInf (myopicPlanCost I T k z '' {Z | IsFeasibleMyopicPlan I T ω k Z})
lemma myopicOfflineOpt_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ) (ω : Fin T → Fin n)
    (k : Fin K) (z : Fin m → ℕ) : myopicOfflineOpt I T ω k z =
      sInf (myopicPlanCost I T k z '' {Z | IsFeasibleMyopicPlan I T ω k Z}) := by rfl
lemma finite_isFeasibleMyopicPlan {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) :
    {Z : Fin n → Fin m → ℕ | IsFeasibleMyopicPlan I T ω k Z}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ Set.finite_Iic (T / K)).subset fun _ hZ j i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      ((hZ.1 j).trans (epochArrivalCount_le_epochLen K ω k j))
lemma exists_isMinOn_myopicOfflineOpt {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) : ∃ Z_off : Fin n → Fin m → ℕ,
      IsFeasibleMyopicPlan I T ω k Z_off ∧
        myopicPlanCost I T k z Z_off = myopicOfflineOpt I T ω k z := by
  classical
  let hf := finite_isFeasibleMyopicPlan I T ω k
  obtain ⟨Z₀, hZm, hm⟩ := hf.toFinset.exists_min_image (myopicPlanCost I T k z)
    ⟨0, hf.mem_toFinset.mpr (isFeasibleMyopicPlan_zero I T ω k)⟩
  have hZf := hf.mem_toFinset.mp hZm; rw [myopicOfflineOpt_def]
  exact ⟨Z₀, hZf, le_antisymm (le_csInf ⟨_, Z₀, hZf, rfl⟩ fun _ ⟨_, hZ, h⟩ ↦
    h ▸ hm _ (hf.mem_toFinset.mpr hZ)) (csInf_le (hf.image _).bddBelow ⟨Z₀, hZf, rfl⟩)⟩
lemma myopicOfflineOpt_le_of_feasible {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (k : Fin K) (z : Fin m → ℕ) {Z : Fin n → Fin m → ℕ}
    (hZ : IsFeasibleMyopicPlan I T ω k Z) :
    myopicOfflineOpt I T ω k z ≤ myopicPlanCost I T k z Z := myopicOfflineOpt_def I T ω k z ▸
  csInf_le ((finite_isFeasibleMyopicPlan I T ω k).image _).bddBelow ⟨Z, hZ, rfl⟩

/-- Epoch-`k` assignment and deviation cost incurred by period assignments `x`. -/
noncomputable def myopicEpochCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) (k : Fin K) : ℝ :=
  (∑ j, ∑ i, I.cost j i * (typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i : ℝ)) +
    (((k.1 + 1) * (T / K) : ℕ) : ℝ) * ∑ i, I.devCost k i
      ((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) / (((k.1 + 1) * (T / K) : ℕ) : ℝ))
lemma myopicEpochCost_def {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) (k : Fin K) : myopicEpochCost I T ω x k =
      (∑ j, ∑ i, I.cost j i * (typePeriodCount ω x (k.1 * (T / K))
        ((k.1 + 1) * (T / K)) j i : ℝ)) + (((k.1 + 1) * (T / K) : ℕ) : ℝ) * ∑ i, I.devCost k i
        ((resPeriodCount x 0 ((k.1 + 1) * (T / K)) i : ℝ) / (((k.1 + 1) * (T / K) : ℕ) : ℝ)) := by
  rfl
lemma myopicEpochCost_eq_myopicPlanCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) (k : Fin K) : myopicEpochCost I T ω x k =
      myopicPlanCost I T k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i)
        (fun j i ↦ typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i) := by
  rw [myopicEpochCost_def, myopicPlanCost_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [resPeriodCount_split x (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_add_right k.1 1)) i,
    resPeriodCount_eq_sum_typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) i]
lemma myopicOfflineOpt_le_myopicEpochCost {K n m : ℕ} (I : AllocationInstance K n m) (T : ℕ)
    (ω : Fin T → Fin n) {x : Fin T → Fin m → ℕ}
    (hx : ∀ t : Fin T, IsFeasibleAssign I.allowed (ω t) (x t)) (k : Fin K) :
    myopicOfflineOpt I T ω k (fun i ↦ resPeriodCount x 0 (k.1 * (T / K)) i) ≤
      myopicEpochCost I T ω x k := myopicEpochCost_eq_myopicPlanCost I T ω x k ▸
  myopicOfflineOpt_le_of_feasible I T ω k _ ⟨fun j ↦ epochArrivalCount_def K ω k j ▸
    sum_typePeriodCount_le_arrivalCount ω hx _ _ j,
    fun _ _ hi ↦ typePeriodCount_eq_zero_of_not_mem ω hx _ _ hi⟩
private lemma sum_typePeriodCount_epochs {K T n m : ℕ} (hdiv : K ∣ T) (ω : Fin T → Fin n)
    (x : Fin T → Fin m → ℕ) (j : Fin n) (i : Fin m) : ∑ k : Fin K,
      typePeriodCount ω x (k.1 * (T / K)) ((k.1 + 1) * (T / K)) j i =
        typePeriodCount ω x 0 T j i := by
  have hKM : K * (T / K) = T := Nat.mul_div_cancel' hdiv; simp only [typePeriodCount_def]
  rw [← Finset.sum_biUnion]
  · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    refine ⟨fun ⟨k, _, h2, hω⟩ ↦ ⟨Nat.zero_le _, lt_of_lt_of_le h2 ((Nat.mul_le_mul_right _
      k.2).trans_eq hKM), hω⟩, fun ⟨_, _, hω⟩ ↦ by
      have hMp : 0 < T / K := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hKM; omega
      exact ⟨⟨t.1 / (T / K), (Nat.div_lt_iff_lt_mul hMp).mpr (t.2.trans_eq hKM.symm)⟩,
        Nat.div_mul_le_self _ _, (Nat.lt_div_mul_add hMp).trans_eq (by ring), hω⟩⟩
  · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro t h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rcases lt_trichotomy k₁.1 k₂.1 with h | h | h
    · have : (k₁.1 + 1) * (T / K) ≤ k₂.1 * (T / K) := Nat.mul_le_mul_right _ h; omega
    · exact hne (Fin.ext h)
    · have : (k₂.1 + 1) * (T / K) ≤ k₁.1 * (T / K) := Nat.mul_le_mul_right _ h; omega
lemma sum_myopicEpochCost_eq_totalCost {K n m T : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (x : Fin T → Fin m → ℕ) :
    ∑ k : Fin K, myopicEpochCost I T ω x k = totalCost I T ω x := by
  simp only [myopicEpochCost_def, totalCost_def, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    exact_mod_cast sum_typePeriodCount_epochs hdiv ω x j i
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

/-- Policy family `(x T)` has *myopic vanishing regret* if `∃ α ∈ [0, 1), C ≥ 0` bounding
conditional expected myopic regret given `Z(k(T/K)) = z` by `C * T ^ α`. -/
def HasMyopicVanishingRegret {K n m : ℕ} (I : AllocationInstance K n m) (Ω : ℕ → Type*)
    [∀ T, MeasurableSpace (Ω T)] (P : ∀ T, Measure (Ω T)) (ω : ∀ T, Ω T → Fin T → Fin n)
    (x : ∀ T, Ω T → Fin T → Fin m → ℕ) : Prop :=
  ∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), K ∣ T → ∀ k z,
    let E := {s | (fun i ↦ resPeriodCount (x T s) 0 (k.1 * (T / K)) i) = z}
    0 < (P T).real E → ∫ s, (myopicEpochCost I T (ω T s) (x T s) k -
      myopicOfflineOpt I T (ω T s) k z) ∂(P T)[|E] ≤ C * (T : ℝ) ^ α
lemma hasMyopicVanishingRegret_def {K n m : ℕ} (I : AllocationInstance K n m) (Ω : ℕ → Type*)
    [∀ T, MeasurableSpace (Ω T)] (P : ∀ T, Measure (Ω T)) (ω : ∀ T, Ω T → Fin T → Fin n)
    (x : ∀ T, Ω T → Fin T → Fin m → ℕ) : HasMyopicVanishingRegret I Ω P ω x =
      (∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), K ∣ T → ∀ k z,
        let E := {s | (fun i ↦ resPeriodCount (x T s) 0 (k.1 * (T / K)) i) = z}
        0 < (P T).real E → ∫ s, (myopicEpochCost I T (ω T s) (x T s) k -
          myopicOfflineOpt I T (ω T s) k z) ∂(P T)[|E] ≤ C * (T : ℝ) ^ α) := by rfl


/-! ### Proposition 1: Failure of myopic policies -/

private noncomputable def mkSingleAbsInstance (c₀ : ℝ) (ρ : Fin 2 → ℝ)
    (hρ : ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ : 0 ≤ δ) : AllocationInstance 2 1 1 where
  cost _ _ := c₀; allowed _ := Finset.univ; target k _ := ρ k; target_mem_Icc k _ := hρ k
  devCost k _ a := δ * |a - ρ k|; lipschitzBound := δ; lipschitzBound_nonneg := hδ
  devCost_target _ _ := by simp
  devCost_nonneg _ _ _ _ := mul_nonneg hδ (abs_nonneg _)
  devCost_convex k _ := ⟨convex_Icc 0 1, fun x _ y _ u v hu hv huv ↦ by
    dsimp only; have h1 : u * x + v * y - ρ k = u * (x - ρ k) + v * (y - ρ k) := by
      calc u * x + v * y - ρ k = u * x + v * y - (u + v) * ρ k := by rw [huv, one_mul]
        _ = u * (x - ρ k) + v * (y - ρ k) := by ring
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h1]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hδ).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]; ring)⟩
  devCost_lipschitz k _ := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal δ hδ, ← mul_sub, abs_mul, abs_of_nonneg hδ]
    simpa [sub_sub_sub_cancel_right] using
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (a - ρ k) (b - ρ k)) hδ
private lemma mkSingleAbs_cost {c₀ : ℝ} {ρ : Fin 2 → ℝ} {hρ : ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1}
    {δ : ℝ} {hδ : 0 ≤ δ} (j i : Fin 1) : (mkSingleAbsInstance c₀ ρ hρ δ hδ).cost j i = c₀ := rfl
private lemma mkSingleAbs_devCost {c₀ : ℝ} {ρ : Fin 2 → ℝ} {hρ : ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1}
    {δ : ℝ} {hδ : 0 ≤ δ} (k : Fin 2) (i : Fin 1) (a : ℝ) :
    (mkSingleAbsInstance c₀ ρ hρ δ hδ).devCost k i a = δ * |a - ρ k| := rfl

/-- Section 3.1 bad instance (`prop:myopic-is-bad`): `K = 2, n = 1, m = 1`, `c = -1`,
`ρ₀ = 0, ρ₁ = 1`, `g_k(a) = δ |a - ρ_k|` (`1 < δ`). -/
noncomputable def myopicBadInstance (δ : ℝ) (hδ : 1 < δ) : AllocationInstance 2 1 1 :=
  mkSingleAbsInstance (-1) (fun k ↦ if k = 0 then 0 else 1) (fun k ↦ by fin_cases k <;> simp)
    δ (by linarith)
@[simp] lemma myopicBadInstance_cost (δ : ℝ) (hδ : 1 < δ) (j i : Fin 1) :
    (myopicBadInstance δ hδ).cost j i = -1 := by rfl
@[simp] lemma myopicBadInstance_allowed (δ : ℝ) (hδ : 1 < δ) (j : Fin 1) :
    (myopicBadInstance δ hδ).allowed j = Finset.univ := by rfl
@[simp] lemma myopicBadInstance_target (δ : ℝ) (hδ : 1 < δ) (k : Fin 2) (i : Fin 1) :
    (myopicBadInstance δ hδ).target k i = if k = 0 then 0 else 1 := by rfl
@[simp] lemma myopicBadInstance_devCost (δ : ℝ) (hδ : 1 < δ) (k : Fin 2) (i : Fin 1) (a : ℝ) :
    (myopicBadInstance δ hδ).devCost k i a = δ * |a - if k = 0 then 0 else 1| := by rfl

private lemma filter_Ico_image {T : ℕ} (a b : ℕ) (hb : b ≤ T) : Finset.image (fun t : Fin T ↦ t.1)
    (Finset.univ.filter fun t : Fin T ↦ a ≤ t.1 ∧ t.1 < b) = Finset.Ico a b := by
  ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ Finset.mem_Ico.mpr ht, fun ht ↦ let ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
    ⟨⟨t, lt_of_lt_of_le h2 hb⟩, ⟨h1, h2⟩, rfl⟩⟩
private lemma epochArrivalCount_const_zero (N : ℕ) (k : Fin 2) :
    epochArrivalCount 2 (fun _ : Fin (2 * N) ↦ (0 : Fin 1)) k 0 = N := by
  rw [epochArrivalCount_def, arrivalCount_def, Nat.mul_div_right N zero_lt_two]
  simp only [and_true]; rw [← Finset.card_image_of_injective _
    (fun _ _ h ↦ Fin.ext h), filter_Ico_image _ _ (Nat.mul_le_mul_right N k.2), Nat.card_Ico,
    Nat.succ_eq_add_one, add_mul, one_mul, Nat.add_sub_cancel_left]
private lemma resPeriodCount_succ {T m : ℕ} (x : Fin T → Fin m → ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b < T) (i : Fin m) :
    resPeriodCount x a (b + 1) i = resPeriodCount x a b i + x ⟨b, hb⟩ i := by
  rw [resPeriodCount_split x hab (Nat.le_succ b) i]; congr 1
  rw [resPeriodCount_def, show (Finset.univ.filter fun t : Fin T ↦ b ≤ t.1 ∧ t.1 < b + 1) =
    {⟨b, hb⟩} by ext t; simp [Fin.ext_iff]; omega, Finset.sum_singleton]
private lemma resPeriodCount_le_sub_real {T : ℕ} (x : Fin T → Fin 1 → ℕ) (hx : ∀ t, x t 0 ≤ 1)
    (a b : ℕ) (hb : b ≤ T) : (resPeriodCount x a b 0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by
  rw [resPeriodCount_def]; norm_cast; exact (Finset.sum_le_sum fun t _ ↦ hx t).trans_eq (by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_image_of_injective _
      (fun _ _ h ↦ Fin.ext h), filter_Ico_image a b hb, Nat.card_Ico])
private lemma typePeriodCount_const_zero {T : ℕ} (x : Fin T → Fin 1 → ℕ) (a b : ℕ) :
    typePeriodCount (fun _ : Fin T ↦ (0 : Fin 1)) x a b 0 0 = resPeriodCount x a b 0 := by
  simp [typePeriodCount_def, resPeriodCount_def]
private lemma epochPlanTotalCost_mkSingleAbs (c₀ : ℝ) (ρ : Fin 2 → ℝ)
    (hρ : ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ : 0 ≤ δ) (N : ℕ)
    (Z : Fin 2 → Fin 1 → Fin 1 → ℕ) : epochPlanTotalCost (mkSingleAbsInstance c₀ ρ hρ δ hδ)
      (2 * N) Z = c₀ * ((Z 0 0 0 : ℝ) + (Z 1 0 0 : ℝ)) + ((N : ℝ) * (δ * |(Z 0 0 0 : ℝ) /
        (N : ℝ) - ρ 0|) + (2 * (N : ℝ)) * (δ * |((Z 0 0 0 : ℝ) + (Z 1 0 0 : ℝ)) /
          (2 * (N : ℝ)) - ρ 1|)) := by
  rw [epochPlanTotalCost_def]; simp only [mkSingleAbs_cost, mkSingleAbs_devCost,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Fin.val_zero,
    zero_add, Fin.val_one, Nat.reduceAdd, show (2 * N) / 2 = N by omega, Fin.isValue, le_refl,
    ↓reduceIte, Nat.cast_mul, Nat.cast_one, one_mul, Nat.cast_ofNat,
    show ¬ ((1 : ℕ) ≤ 0) by decide, show (0 : ℕ) ≤ 1 by decide, add_zero]
private lemma totalCost_mkSingleAbs (c₀ : ℝ) (ρ : Fin 2 → ℝ)
    (hρ : ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) (hδ : 0 ≤ δ) (N : ℕ)
    (x : Fin (2 * N) → Fin 1 → ℕ) : totalCost (mkSingleAbsInstance c₀ ρ hρ δ hδ) (2 * N)
      (fun _ ↦ 0) x = c₀ * ((resPeriodCount x 0 N 0 : ℝ) + (resPeriodCount x N (2 * N) 0 : ℝ)) +
        ((N : ℝ) * (δ * |(resPeriodCount x 0 N 0 : ℝ) / (N : ℝ) - ρ 0|) + (2 * (N : ℝ)) *
          (δ * |((resPeriodCount x 0 N 0 : ℝ) + (resPeriodCount x N (2 * N) 0 : ℝ)) /
            (2 * (N : ℝ)) - ρ 1|)) := by
  rw [totalCost_def]; simp only [mkSingleAbs_cost, mkSingleAbs_devCost, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, typePeriodCount_const_zero, Fin.sum_univ_two,
    Fin.val_zero, zero_add, Nat.cast_one, one_mul, Fin.val_one, Nat.reduceAdd,
    show (2 * N) / 2 = N by omega, Nat.cast_mul, Nat.cast_ofNat]
  rw [resPeriodCount_split x (Nat.zero_le N) (by omega : N ≤ 2 * N) 0]; push_cast; rfl
private lemma myopicBad_total_formula (δ : ℝ) (N X₀ X₁ : ℕ) (hX₀ : X₀ ≤ N) (hX₁ : X₁ ≤ N) :
    -1 * ((X₀ : ℝ) + (X₁ : ℝ)) + ((N : ℝ) * (δ * |(X₀ : ℝ) / (N : ℝ) - 0|) +
      (2 * (N : ℝ)) * (δ * |((X₀ : ℝ) + (X₁ : ℝ)) / (2 * (N : ℝ)) - 1|)) =
      2 * δ * (N : ℝ) - (X₀ : ℝ) - (1 + δ) * (X₁ : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNp
  · simp [Nat.eq_zero_of_le_zero hX₀, Nat.eq_zero_of_le_zero hX₁]
  · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
    have hle : ((X₀ : ℝ) + (X₁ : ℝ)) / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; norm_cast; omega
    rw [sub_zero, abs_of_nonneg (by positivity), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    field_simp; ring

lemma myopicOfflineOpt_myopicBadInstance_zero (δ : ℝ) (hδ : 1 < δ) (T : ℕ) :
    myopicOfflineOpt (myopicBadInstance δ hδ) T (fun _ ↦ 0) 0 0 = 0 := by
  refine le_antisymm ((myopicOfflineOpt_le_of_feasible _ T _ 0 0
    (isFeasibleMyopicPlan_zero _ T _ 0)).trans_eq (by simp [myopicPlanCost_def])) ?_
  obtain ⟨Z, hZ, hm⟩ := exists_isMinOn_myopicOfflineOpt (myopicBadInstance δ hδ) T (fun _ ↦ 0) 0 0
  rw [← hm, myopicPlanCost_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, myopicBadInstance_cost, myopicBadInstance_devCost, Fin.val_zero,
    zero_add, one_mul, Pi.zero_apply, ↓reduceIte, sub_zero]
  rcases Nat.eq_zero_or_pos (T / 2) with hM | hMp
  · have hZ0 : Z 0 0 ≤ 0 := by simpa [epochArrivalCount_def, arrivalCount_def, hM] using hZ.1 0
    simp [hM, Nat.eq_zero_of_le_zero hZ0]
  · have hM : (0 : ℝ) < (T / 2 : ℕ) := Nat.cast_pos.mpr hMp
    rw [abs_of_nonneg (by positivity), mul_left_comm, mul_div_cancel₀ _ hM.ne']
    linarith [mul_nonneg (by linarith : 0 ≤ δ - 1) (Nat.cast_nonneg (Z 0 0) : (0 : ℝ) ≤ _)]

lemma myopicOfflineOpt_myopicBadInstance_one (δ : ℝ) (hδ : 1 < δ) {T : ℕ} (hdiv : 2 ∣ T) :
    myopicOfflineOpt (myopicBadInstance δ hδ) T (fun _ ↦ 0) 1 0 = (δ - 1) * ((T : ℝ) / 2) := by
  obtain ⟨N, rfl⟩ := hdiv; have harr := epochArrivalCount_const_zero N 1
  have hcost (Z : Fin 1 → Fin 1 → ℕ) (hZl : Z 0 0 ≤ N) : myopicPlanCost
      (myopicBadInstance δ hδ) (2 * N) 1 0 Z = 2 * δ * (N : ℝ) - (δ + 1) * (Z 0 0 : ℝ) := by
    have hf := myopicBad_total_formula δ N 0 (Z 0 0) (Nat.zero_le _) hZl
    simp only [Nat.cast_zero, zero_add, zero_div, sub_zero, abs_zero, mul_zero] at hf
    rw [myopicPlanCost_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, myopicBadInstance_cost, myopicBadInstance_devCost, Fin.val_one,
      Nat.reduceAdd, show (2 * N) / 2 = N by omega, Pi.zero_apply, zero_add, one_ne_zero,
      ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]; linarith [hf]
  refine le_antisymm ((myopicOfflineOpt_le_of_feasible _ (2 * N) _ 1 0 (Z := fun _ _ ↦ N)
      ⟨fun j ↦ by fin_cases j; simp [harr], fun _ i h ↦ absurd (Finset.mem_univ i) h⟩).trans_eq
      (by rw [hcost _ le_rfl]; push_cast; ring)) ?_
  obtain ⟨Z, hZ, hm⟩ := exists_isMinOn_myopicOfflineOpt (myopicBadInstance δ hδ) (2 * N)
    (fun _ ↦ 0) 1 0
  have hZl : Z 0 0 ≤ N := by simpa [harr] using hZ.1 0
  rw [← hm, hcost Z hZl]; push_cast
  linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hZl : (Z 0 0 : ℝ) ≤ N)
    (by linarith : 0 ≤ δ + 1)]

lemma offlineOpt_myopicBadInstance (δ : ℝ) (hδ : 1 < δ) {T : ℕ} (hdiv : 2 ∣ T) :
    offlineOpt (myopicBadInstance δ hδ) T (fun _ ↦ 0) = (δ / 2 - 1) * (T : ℝ) := by
  obtain ⟨N, rfl⟩ := hdiv; have harr (k : Fin 2) := epochArrivalCount_const_zero N k
  have hcost (Z : Fin 2 → Fin 1 → Fin 1 → ℕ) (ha : Z 0 0 0 ≤ N) (hb : Z 1 0 0 ≤ N) :
      epochPlanTotalCost (myopicBadInstance δ hδ) (2 * N) Z =
        2 * δ * (N : ℝ) - (Z 0 0 0 : ℝ) - (1 + δ) * (Z 1 0 0 : ℝ) := by
    rw [myopicBadInstance, epochPlanTotalCost_mkSingleAbs]; simp only [Fin.isValue, ↓reduceIte,
      one_ne_zero]; exact myopicBad_total_formula δ N _ _ ha hb
  refine le_antisymm ((offlineOpt_le_of_isFeasibleOfflinePlan _ (2 * N) (fun _ ↦ 0)
      (Z_inc := fun _ _ _ ↦ N) (by rw [isFeasibleOfflinePlan_iff]; exact ⟨fun k j ↦ by
          fin_cases k <;> fin_cases j <;> simp [harr 0, harr 1],
        fun _ _ i h ↦ absurd (Finset.mem_univ i) h⟩)).trans_eq
      (by rw [hcost _ le_rfl le_rfl]; push_cast; ring)) ?_
  obtain ⟨Z, hZ, hm⟩ := exists_isMinOn_offlineOpt (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0)
  rw [isFeasibleOfflinePlan_iff] at hZ; rw [← hm]
  have ha : Z 0 0 0 ≤ N := by simpa [harr 0] using hZ.1 0 0
  have hb : Z 1 0 0 ≤ N := by simpa [harr 1] using hZ.1 1 0
  rw [hcost Z ha hb]; push_cast; linarith [mul_le_mul_of_nonneg_left
    (by exact_mod_cast hb : (Z 1 0 0 : ℝ) ≤ N) (by linarith : 0 ≤ 1 + δ),
    (by exact_mod_cast ha : (Z 0 0 0 : ℝ) ≤ N)]

private lemma totalCost_myopicBad (δ : ℝ) (hδ : 1 < δ) (N : ℕ) (x : Fin (2 * N) → Fin 1 → ℕ)
    (hfeas : ∀ t, IsFeasibleAssign (myopicBadInstance δ hδ).allowed 0 (x t)) :
    totalCost (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0) x = 2 * δ * (N : ℝ) -
      (resPeriodCount x 0 N 0 : ℝ) - (1 + δ) * (resPeriodCount x N (2 * N) 0 : ℝ) := by
  have hle (a b : ℕ) (hb : b ≤ 2 * N) : resPeriodCount x a b 0 ≤ b - a := by
    exact_mod_cast resPeriodCount_le_sub_real x (fun t ↦ (hfeas t).le_one 0) a b hb
  rw [myopicBadInstance, totalCost_mkSingleAbs]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  exact myopicBad_total_formula δ N _ _ (by simpa using hle 0 N (by omega))
    (by simpa [show 2 * N - N = N by omega] using hle N _ le_rfl)

/-- **Proposition 1 (`prop:myopic-is-bad`)**: For `myopicBadInstance δ`, any randomized policy
with myopic vanishing regret (`α ∈ [0, 1)`) incurs expected regret at least
`T / 2 - δ * C * T ^ α` for every even `T`, and therefore `Ω(T)` linear expected regret. -/
theorem prop_myopic_is_bad (δ : ℝ) (hδ : 1 < δ) (Ω : ℕ → Type*) [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    (x : ∀ T, Ω T → Fin T → Fin 1 → ℕ) (hmeas : ∀ T, Measurable (x T))
    (hfeas : ∀ T s t, IsFeasibleAssign (myopicBadInstance δ hδ).allowed 0 (x T s t))
    (hvan : HasMyopicVanishingRegret (myopicBadInstance δ hδ) Ω P (fun _ _ _ ↦ 0) x) :
    (∃ α ∈ Set.Ico (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ T : ℕ, 2 ∣ T → (T : ℝ) / 2 - δ * C * (T : ℝ) ^ α
      ≤ ∫ s, regret (myopicBadInstance δ hδ) T (fun _ ↦ 0) (x T s) ∂(P T)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (2 * N : ℝ) ≤
      ∫ s, regret (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0) (x (2 * N) s) ∂(P (2 * N))) := by
  rcases hvan with ⟨α, hα, C₀, hC₀, hbound⟩
  let C : ℝ := (C₀ + 1) / (δ * (δ - 1)); have hCpos : 0 < C := by positivity
  have hmain : ∀ T : ℕ, 2 ∣ T → (T : ℝ) / 2 - δ * C * (T : ℝ) ^ α ≤
      ∫ s, regret (myopicBadInstance δ hδ) T (fun _ ↦ 0) (x T s) ∂(P T) := by
    intro T hdiv; obtain ⟨N, rfl⟩ := hdiv; by_cases hN : N = 0
    · subst hN; have hoff := offlineOpt_myopicBadInstance δ hδ (dvd_zero 2)
      rw [show (fun s ↦ regret (myopicBadInstance δ hδ) 0 (fun _ ↦ 0) (x 0 s)) = fun _ ↦ (0 : ℝ)
        from by ext s; rw [regret_def, totalCost_myopicBad δ hδ 0 _ (hfeas 0 s)]
                simp [hoff, resPeriodCount_def], integral_zero]
      simp only [mul_zero, Nat.cast_zero, zero_div, zero_sub]
      linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ δ) hCpos.le) (Real.rpow_nonneg le_rfl α)]
    · have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hEu : {s : Ω (2 * N) | (fun i ↦ resPeriodCount (x (2 * N) s) 0
          ((0 : Fin 2).1 * ((2 * N) / 2)) i) = 0} = Set.univ := by
        ext s; simp [resPeriodCount_def]; rfl
      have hvan0 := hbound (2 * N) (dvd_mul_right 2 N) 0 0 (by rw [hEu]; simp [Measure.real])
      dsimp only at hvan0; rw [hEu, cond_univ, myopicOfflineOpt_myopicBadInstance_zero] at hvan0
      have hX_int (a b : ℕ) (hb : b ≤ 2 * N) : Integrable (fun s ↦
          (resPeriodCount (x (2 * N) s) a b 0 : ℝ)) (P (2 * N)) := by
        have hm0 : Measurable (fun s ↦ resPeriodCount (x (2 * N) s) a b 0) := by
          simp only [resPeriodCount_def]
          exact Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply 0).comp
            ((measurable_pi_apply t).comp (hmeas _))
        exact Integrable.of_bound (measurable_from_top.comp hm0).aestronglyMeasurable
          ((b - a : ℕ) : ℝ) (Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact resPeriodCount_le_sub_real _ (fun t ↦ (hfeas _ s t).le_one 0) a b hb)
      have hreq : (fun s ↦ regret (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0) (x (2 * N) s)) =
          fun s ↦ (δ + 2) * (N : ℝ) - (resPeriodCount (x (2 * N) s) 0 N 0 : ℝ) -
            (1 + δ) * (resPeriodCount (x (2 * N) s) N (2 * N) 0 : ℝ) := by
        ext s; rw [regret_def, totalCost_myopicBad δ hδ N _ (hfeas (2 * N) s),
          offlineOpt_myopicBadInstance δ hδ (dvd_mul_right 2 N)]; push_cast; ring
      have hmyo (s) : myopicEpochCost (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0)
          (x (2 * N) s) 0 = (δ - 1) * (resPeriodCount (x (2 * N) s) 0 N 0 : ℝ) := by
        rw [myopicEpochCost_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, myopicBadInstance_cost, neg_one_mul, Fin.val_zero, zero_mul,
          zero_add, one_mul, show (2 * N) / 2 = N by omega, myopicBadInstance_devCost, ↓reduceIte,
          sub_zero, typePeriodCount_const_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
          hNp.le)]; rw [mul_left_comm, mul_div_cancel₀ _ hNp.ne']; ring
      simp_rw [hmyo, sub_zero] at hvan0; rw [integral_const_mul] at hvan0
      have hEZ : ∫ s, (resPeriodCount (x (2 * N) s) 0 N 0 : ℝ) ∂(P (2 * N)) ≤
          δ * C * ((2 * N : ℕ) : ℝ) ^ α := by
        have h1 : ∫ s, (resPeriodCount (x (2 * N) s) 0 N 0 : ℝ) ∂(P (2 * N)) ≤
            (C₀ / (δ - 1)) * ((2 * N : ℕ) : ℝ) ^ α := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
        have h2 : C₀ / (δ - 1) ≤ δ * C := by
          dsimp [C]; rw [show δ * ((C₀ + 1) / (δ * (δ - 1))) = (C₀ + 1) / (δ - 1) by field_simp]
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hZ0 := hX_int 0 N (by omega); have hZ1 := hX_int N (2 * N) le_rfl
      have hreg_int : Integrable (fun s ↦
          regret (myopicBadInstance δ hδ) (2 * N) (fun _ ↦ 0) (x (2 * N) s)) (P (2 * N)) := by
        rw [hreq]; exact ((integrable_const _).sub hZ0).sub (hZ1.const_mul _)
      have hmono := integral_mono_ae ((integrable_const (((2 * N : ℕ) : ℝ) / 2)).sub hZ0)
        hreg_int (Eventually.of_forall fun s ↦ by
          dsimp only [Pi.sub_apply]; rw [congrFun hreq s]
          have hX₁ : (resPeriodCount (x (2 * N) s) N (2 * N) 0 : ℝ) ≤ (N : ℝ) := by
            simpa [show 2 * N - N = N by omega] using resPeriodCount_le_sub_real
              (x (2 * N) s) (fun t ↦ (hfeas (2 * N) s t).le_one 0) N (2 * N) le_rfl
          have := mul_le_mul_of_nonneg_left hX₁ (by linarith : 0 ≤ 1 + δ); push_cast; linarith)
      simp only [Pi.sub_apply] at hmono; rw [integral_sub (integrable_const _) hZ0,
        integral_const, smul_eq_mul, Measure.real] at hmono
      simp only [measure_univ, ENNReal.toReal_one, one_mul] at hmono; linarith
  refine ⟨⟨α, hα, C, hCpos, hmain⟩, 1 / 4, by norm_num, ?_⟩
  have htend : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ)) ^ (α - 1)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ)) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [show -(1 - α) = α - 1 by ring] using ht1
  filter_upwards [((htend.const_mul (δ * C)).eventually (gt_mem_nhds (by rw [mul_zero]; norm_num :
    (δ * C) * 0 < 1 / 4))).and (eventually_gt_atTop 0)] with N ⟨hN, _⟩
  have h2Np : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hbd := hmain (2 * N) (dvd_mul_right 2 N)
  rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl] at hbd
  linarith [show δ * C * (2 * (N : ℝ)) ^ α ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) by
    rw [show (2 * (N : ℝ)) ^ α = (2 * (N : ℝ)) ^ (α - 1) * (2 * (N : ℝ)) by
      rw [← Real.rpow_add_one h2Np.ne']; ring_nf, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN.le h2Np.le]

/-! ### Algorithm 1 (`alg:bad-example`), Proposition 2 (`prop:bad-example`), and Footnote 5 -/

/-- Zero-indexed epoch containing period `t : Fin T` when `K ∣ T`. -/
def periodEpoch (K T : ℕ) (hdiv : K ∣ T) (t : Fin T) : Fin K := ⟨t.1 / (T / K), by
  have hKM : K * (T / K) = T := Nat.mul_div_cancel' hdiv
  have hMp : 0 < T / K := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, mul_zero] at hKM; exact absurd t.2 (by omega)
  exact (Nat.div_lt_iff_lt_mul hMp).mpr (t.2.trans_eq hKM.symm)⟩
@[simp] lemma periodEpoch_val (K T : ℕ) (hdiv : K ∣ T) (t : Fin T) :
    (periodEpoch K T hdiv t).1 = t.1 / (T / K) := by rfl

/-- Trajectory predicate for Algorithm 1 (`alg:bad-example`, Naive Primal-Dual Algorithm). -/
def IsNaivePrimalDualTraj {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T)
    (ω : Fin T → Fin n) (η : ℝ) (x : Fin T → Fin m → ℕ) (a : Fin T → Fin K → Fin m → ℝ)
    (μ : ℕ → Fin K → Fin m → ℝ) : Prop :=
  (∀ t, IsFeasibleAssign I.allowed (ω t) (x t)) ∧
  (∀ t, IsMinOn (fun v ↦ ∑ i, (v i : ℝ) * (I.cost (ω t) i -
      ∑ k', if (periodEpoch K T hdiv t).1 ≤ k'.1 then μ t.1 k' i else 0))
    {v | IsFeasibleAssign I.allowed (ω t) v} (x t)) ∧
  (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i, a t k' i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i,
    IsMinOn (fun u ↦ I.devCost k' i u + μ t.1 k' i * u) (Set.Icc (0 : ℝ) 1) (a t k' i)) ∧
  (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i,
    μ (t.1 + 1) k' i = μ t.1 k' i + η * (a t k' i - (x t i : ℝ)))
lemma isNaivePrimalDualTraj_def {K n m T : ℕ} (I : AllocationInstance K n m) (hdiv : K ∣ T)
    (ω : Fin T → Fin n) (η : ℝ) (x : Fin T → Fin m → ℕ) (a : Fin T → Fin K → Fin m → ℝ)
    (μ : ℕ → Fin K → Fin m → ℝ) : IsNaivePrimalDualTraj I hdiv ω η x a μ =
      ((∀ t, IsFeasibleAssign I.allowed (ω t) (x t)) ∧
      (∀ t, IsMinOn (fun v ↦ ∑ i, (v i : ℝ) * (I.cost (ω t) i -
          ∑ k', if (periodEpoch K T hdiv t).1 ≤ k'.1 then μ t.1 k' i else 0))
        {v | IsFeasibleAssign I.allowed (ω t) v} (x t)) ∧
      (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i, a t k' i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i,
        IsMinOn (fun u ↦ I.devCost k' i u + μ t.1 k' i * u) (Set.Icc (0 : ℝ) 1) (a t k' i)) ∧
      (∀ t k', (periodEpoch K T hdiv t).1 ≤ k'.1 → ∀ i,
        μ (t.1 + 1) k' i = μ t.1 k' i + η * (a t k' i - (x t i : ℝ)))) := by rfl

/-- Existence of a trajectory for Algorithm 1 (`alg:bad-example`) from any initial dual `μ₀`. -/
theorem exists_naivePrimalDualTraj {K n m T : ℕ} (I : AllocationInstance K n m)
    (hdiv : K ∣ T) (ω : Fin T → Fin n) (η : ℝ) (μ₀ : Fin K → Fin m → ℝ) :
    ∃ (x : Fin T → Fin m → ℕ) (a : Fin T → Fin K → Fin m → ℝ) (μ : ℕ → Fin K → Fin m → ℝ),
      μ 0 = μ₀ ∧ IsNaivePrimalDualTraj I hdiv ω η x a μ := by
  classical
  have ha_ex (k' : Fin K) (i : Fin m) (c : ℝ) : ∃ a ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun u ↦ I.devCost k' i u + c * u) (Set.Icc (0 : ℝ) 1) a :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
      ((I.devCost_lipschitz k' i).continuousOn.add (continuousOn_const.mul continuousOn_id))
  let xStep (v : Fin K → Fin m → ℝ) (t : Fin T) := (exists_isMinOn_feasibleAssign I.allowed (ω t)
    fun w : Fin m → ℕ ↦ ∑ i, (w i : ℝ) * (I.cost (ω t) i - ∑ k',
      if (periodEpoch K T hdiv t).1 ≤ k'.1 then v k' i else 0)).choose
  let aStep (v : Fin K → Fin m → ℝ) (k' : Fin K) (i : Fin m) := (ha_ex k' i (v k' i)).choose
  let μSeq : ℕ → Fin K → Fin m → ℝ := Nat.rec μ₀ fun t prev ↦ if ht : t < T then
    fun k' i ↦ prev k' i + η * (aStep prev k' i - (xStep prev ⟨t, ht⟩ i : ℝ)) else prev
  refine ⟨fun t ↦ xStep (μSeq t.1) t, fun t ↦ aStep (μSeq t.1), μSeq, rfl, ?_⟩
  rw [isNaivePrimalDualTraj_def]
  exact ⟨fun t ↦ (exists_isMinOn_feasibleAssign I.allowed (ω t) _).choose_spec.1,
    fun t ↦ (exists_isMinOn_feasibleAssign I.allowed (ω t) _).choose_spec.2,
    fun t k' _ i ↦ (ha_ex k' i (μSeq t.1 k' i)).choose_spec.1,
    fun t k' _ i ↦ (ha_ex k' i (μSeq t.1 k' i)).choose_spec.2, fun t k' _ i ↦ by simp [μSeq, t.2]⟩

/-- Section 3.2 bad instance (`prop:bad-example`): `K = 2, n = 1, m = 1`, `c = 0`,
`ρ₀ = 0, ρ₁ = 1 / 2`, `g_k(a) = δ |a - ρ_k|`. -/
noncomputable def badNaiveInstance (δ : ℝ) (hδ : 0 ≤ δ) : AllocationInstance 2 1 1 :=
  mkSingleAbsInstance 0 (fun k ↦ if k = 0 then 0 else 1 / 2)
    (fun k ↦ by fin_cases k; { simp }; simp; norm_num) δ hδ
@[simp] lemma badNaiveInstance_cost (δ : ℝ) (hδ : 0 ≤ δ) (j i : Fin 1) :
    (badNaiveInstance δ hδ).cost j i = 0 := by rfl
@[simp] lemma badNaiveInstance_allowed (δ : ℝ) (hδ : 0 ≤ δ) (j : Fin 1) :
    (badNaiveInstance δ hδ).allowed j = Finset.univ := by rfl
@[simp] lemma badNaiveInstance_target (δ : ℝ) (hδ : 0 ≤ δ) (k : Fin 2) (i : Fin 1) :
    (badNaiveInstance δ hδ).target k i = if k = 0 then 0 else 1 / 2 := by rfl
@[simp] lemma badNaiveInstance_devCost (δ : ℝ) (hδ : 0 ≤ δ) (k : Fin 2) (i : Fin 1) (a : ℝ) :
    (badNaiveInstance δ hδ).devCost k i a = δ * |a - if k = 0 then 0 else 1 / 2| := by rfl

lemma offlineOpt_badNaiveInstance_eq_zero (δ : ℝ) (hδ : 0 ≤ δ) {T : ℕ} (hdiv : 2 ∣ T) :
    offlineOpt (badNaiveInstance δ hδ) T (fun _ ↦ 0) = 0 := by
  obtain ⟨N, rfl⟩ := hdiv; refine le_antisymm ?_ ?_
  · let Z_opt : Fin 2 → Fin 1 → Fin 1 → ℕ := fun k _ _ ↦ if k = 0 then 0 else N
    refine (offlineOpt_le_of_isFeasibleOfflinePlan (badNaiveInstance δ hδ) (2 * N) (fun _ ↦ 0)
      (Z_inc := Z_opt) (by rw [isFeasibleOfflinePlan_iff]; exact ⟨fun k j ↦ by
        fin_cases k <;> fin_cases j <;> simp [Z_opt, epochArrivalCount_const_zero N 0,
          epochArrivalCount_const_zero N 1],
        fun _ _ i h ↦ absurd (Finset.mem_univ i) h⟩)).trans_eq ?_
    rw [badNaiveInstance, epochPlanTotalCost_mkSingleAbs]; simp only [zero_mul, Fin.isValue,
      ↓reduceIte, one_ne_zero, Z_opt, Nat.cast_zero, zero_add, zero_div, sub_zero, abs_zero,
      mul_zero]
    by_cases hN : N = 0
    · subst hN; simp
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [show (N : ℝ) / (2 * (N : ℝ)) - 1 / 2 = 0 by field_simp; ring]; simp
  · obtain ⟨_, _, hm⟩ := exists_isMinOn_offlineOpt (badNaiveInstance δ hδ) (2 * N) (fun _ ↦ 0)
    rw [← hm, epochPlanTotalCost_def]; simp only [Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Fin.sum_univ_two, badNaiveInstance_cost, badNaiveInstance_devCost,
      zero_mul, zero_add]; positivity

private lemma periodEpoch2_eq_zero {N : ℕ} (t : Fin (2 * N)) (ht : t.1 < N) :
    periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t = 0 :=
  Fin.ext (by rw [periodEpoch_val, Nat.mul_div_right N zero_lt_two, Nat.div_eq_of_lt ht]; rfl)
private lemma pe2_le0 {N : ℕ} (t : Fin (2 * N)) (ht : t.1 < N) :
    (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t).1 ≤ (0 : Fin 2).1 := by
  rw [periodEpoch2_eq_zero t ht]
private lemma periodEpoch2_eq_one {N : ℕ} (t : Fin (2 * N)) (ht : N ≤ t.1) :
    periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t = 1 := Fin.ext (by
  have := t.2; obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le' ht
  rw [periodEpoch_val, Nat.mul_div_right N zero_lt_two, Fin.val_one, hs,
    Nat.add_div_right _ (by omega : 0 < N), Nat.div_eq_of_lt (by omega : s < N), zero_add])
private lemma periodEpoch2_le_one {N : ℕ} (t : Fin (2 * N)) :
    (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t).1 ≤ (1 : Fin 2).1 :=
  Nat.le_of_lt_succ (periodEpoch _ _ _ t).2
private lemma abs_add_mul_min_cases {δ ρ c a : ℝ} (hδ : 0 ≤ δ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun u : ℝ ↦ δ * |u - ρ| + c * u) (Set.Icc (0 : ℝ) 1) a) :
    (c < δ → ρ ≤ a) ∧ (-δ < c → a ≤ ρ) ∧ (δ < c → a = 0) := by
  have hmρ := isMinOn_iff.mp hmin ρ hρ; simp only [sub_self, abs_zero, mul_zero, zero_add] at hmρ
  refine ⟨fun hc ↦ not_lt.mp fun hlt ↦ ?_, fun hc ↦ not_lt.mp fun hgt ↦ ?_, fun hc ↦ ?_⟩
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hmρ
    linarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hlt)]
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hmρ
    linarith [mul_pos (by linarith : 0 < δ + c) (sub_pos.mpr hgt)]
  · have hm0 := isMinOn_iff.mp hmin 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_sub, abs_neg, abs_of_nonneg hρ.1, mul_zero, add_zero] at hm0
    have := mul_le_mul_of_nonneg_left (show ρ - a ≤ |a - ρ| by
      rw [← abs_neg (a - ρ), neg_sub]; exact le_abs_self _) hδ
    by_contra hne; linarith [mul_pos (sub_pos.mpr hc) (lt_of_le_of_ne ha.1 (Ne.symm hne))]

section BadNaiveHelpers
variable {δ η : ℝ} (hδ : 0 ≤ δ) {N : ℕ} {x : Fin (2 * N) → Fin 1 → ℕ}
  {a : Fin (2 * N) → Fin 2 → Fin 1 → ℝ} {μ : ℕ → Fin 2 → Fin 1 → ℝ}
private lemma badNaive_primal_cases (htraj : IsNaivePrimalDualTraj (badNaiveInstance δ hδ)
      (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ) (t : Fin (2 * N)) :
    (0 < (∑ k', if (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t).1 ≤ k'.1
      then μ t.1 k' 0 else 0) → x t 0 = 1) ∧
    ((∑ k', if (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) t).1 ≤ k'.1
      then μ t.1 k' 0 else 0) < 0 → x t 0 = 0) := by
  have hx0 := isMinOn_iff.mp (htraj.2.1 t) (fun _ ↦ 0) (by simp)
  have hx1 := isMinOn_iff.mp (htraj.2.1 t) (fun _ ↦ 1) (by simp)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, badNaiveInstance_cost,
    zero_sub, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at hx0 hx1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((htraj.1 t).le_one 0) with h | h
  · exact ⟨fun _ ↦ by rw [h, Nat.cast_zero, zero_mul] at hx1; linarith, fun _ ↦ h⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ by rw [h, Nat.cast_one, one_mul] at hx0; linarith⟩
private lemma badNaive_aux0_eq_zero (htraj : IsNaivePrimalDualTraj (badNaiveInstance δ hδ)
      (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ) (t : Fin (2 * N)) (ht : t.1 < N)
    (hμ : -δ < μ t.1 0 0) : a t 0 0 = 0 :=
  le_antisymm ((abs_add_mul_min_cases hδ ⟨le_rfl, zero_le_one⟩ (htraj.2.2.1 t 0 (pe2_le0 t ht) 0)
    (by simpa [badNaiveInstance_devCost] using htraj.2.2.2.1 t 0 (pe2_le0 t ht) 0)).2.1 hμ)
    (htraj.2.2.1 t 0 (pe2_le0 t ht) 0).1
private lemma badNaive_aux1_cases (htraj : IsNaivePrimalDualTraj (badNaiveInstance δ hδ)
      (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ) (t : Fin (2 * N)) :
    (μ t.1 1 0 < δ → 1 / 2 ≤ a t 1 0) ∧ (-δ < μ t.1 1 0 → a t 1 0 ≤ 1 / 2) ∧
      (δ < μ t.1 1 0 → a t 1 0 = 0) :=
  abs_add_mul_min_cases hδ ⟨by norm_num, by norm_num⟩ (htraj.2.2.1 t 1 (periodEpoch2_le_one t) 0)
    (by simpa [badNaiveInstance_devCost] using htraj.2.2.2.1 t 1 (periodEpoch2_le_one t) 0)
private lemma badNaive_mu0_nonpos (hη0 : 0 ≤ η) (hηδ : η ≤ δ) (hμ0 : μ 0 = 0)
    (htraj : IsNaivePrimalDualTraj (badNaiveInstance δ hδ) (dvd_mul_right 2 N)
      (fun _ ↦ 0) η x a μ) : ∀ t ≤ N, μ t 0 0 ≤ 0 := by
  intro t; induction t with
  | zero => intro _; simp [hμ0]
  | succ t ih =>
    intro ht; have iht := ih (Nat.le_of_succ_le ht); let ft : Fin (2 * N) := ⟨t, by omega⟩
    have ha0 := htraj.2.2.1 ft 0 (pe2_le0 ft (by simpa using ht)) 0
    have hx0 : (0 : ℝ) ≤ (x ft 0 : ℝ) := Nat.cast_nonneg _
    rw [htraj.2.2.2.2 ft 0 (pe2_le0 ft (by simpa using ht)) 0]
    by_cases hgt : -δ < μ t 0 0
    · rw [badNaive_aux0_eq_zero hδ htraj ft (by simpa using ht) hgt]; nlinarith
    · push Not at hgt; nlinarith [ha0.2]
end BadNaiveHelpers

section BadNaiveProp2
variable {B η : ℝ} (hη0 : 0 < η) (hηB : η ≤ B) {N : ℕ} {x : Fin (2 * N) → Fin 1 → ℕ}
  {a : Fin (2 * N) → Fin 2 → Fin 1 → ℝ} {μ : ℕ → Fin 2 → Fin 1 → ℝ} (hμ0 : μ 0 = 0)
  (htraj : IsNaivePrimalDualTraj (badNaiveInstance (2 * B + 8) (by linarith))
    (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ)
include hη0 hηB hμ0 htraj
private lemma badNaive_epoch0_invariants : ∀ t ≤ N, μ t 0 0 ≤ 0 ∧
    |μ t 0 0 + μ t 1 0| ≤ 2 * η ∧ -η ≤ μ t 1 0 ∧ μ t 1 0 ≤ (2 * B + 8) + η / 2 := by
  have hδ : (0 : ℝ) ≤ 2 * B + 8 := by linarith [hη0.trans_le hηB]
  intro t; induction t with
  | zero => intro _; simp [hμ0]; constructor <;> linarith
  | succ t ih =>
    intro ht; obtain ⟨_, ihsum, _, _⟩ := ih (Nat.le_of_succ_le ht)
    let ft : Fin (2 * N) := ⟨t, by omega⟩; have hpe0 := pe2_le0 ft (by simpa using ht)
    have ha0 := htraj.2.2.1 ft 0 hpe0 0; have ha1 := htraj.2.2.1 ft 1 (periodEpoch2_le_one ft) 0
    have hmu0 := htraj.2.2.2.2 ft 0 hpe0 0
    have hmu1 := htraj.2.2.2.2 ft 1 (periodEpoch2_le_one ft) 0
    have hxR0 : (0 : ℝ) ≤ (x ft 0 : ℝ) := Nat.cast_nonneg _
    have hxR1 : (x ft 0 : ℝ) ≤ 1 := by exact_mod_cast (htraj.1 ft).le_one 0
    have hsum_eq : (∑ k' : Fin 2, if (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) ft).1 ≤ k'.1
          then μ ft.1 k' 0 else 0) = μ t 0 0 + μ t 1 0 := by
      simp [periodEpoch2_eq_zero ft (by simpa using ht), Fin.sum_univ_two, ft]
    refine ⟨badNaive_mu0_nonpos hδ hη0.le (by linarith) hμ0 htraj (t + 1) ht, ?_, ?_, ?_⟩
    · rw [show μ (t + 1) 0 0 + μ (t + 1) 1 0 = (μ t 0 0 + μ t 1 0) +
          η * (a ft 0 0 + a ft 1 0 - 2 * (x ft 0 : ℝ)) by rw [hmu0, hmu1]; ring, abs_le]
      rw [abs_le] at ihsum; rcases lt_trichotomy (μ t 0 0 + μ t 1 0) 0 with h | h | h
      · rw [(badNaive_primal_cases hδ htraj ft).2 (hsum_eq.symm ▸ h), Nat.cast_zero]
        exact ⟨by nlinarith [ha0.1, ha1.1], by nlinarith [ha0.2, ha1.2]⟩
      · rw [h, zero_add]; exact ⟨by nlinarith [ha0.1, ha1.1, hxR1], by nlinarith [ha0.2, ha1.2]⟩
      · rw [(badNaive_primal_cases hδ htraj ft).1 (hsum_eq.symm ▸ h), Nat.cast_one]
        exact ⟨by nlinarith [ha0.1, ha1.1], by nlinarith [ha0.2, ha1.2]⟩
    · by_cases hneg1 : μ t 1 0 < 0
      · rw [hmu1, (badNaive_primal_cases hδ htraj ft).2 (hsum_eq.symm ▸ (by linarith)),
          Nat.cast_zero]; nlinarith [ha1.1]
      · rw [hmu1]; nlinarith [ha1.1, hxR1]
    · have hc := badNaive_aux1_cases hδ htraj ft; by_cases hgt : 2 * B + 8 < μ t 1 0
      · rw [hmu1, hc.2.2 hgt]; nlinarith
      · rw [hmu1]; nlinarith [hc.2.1 (by linarith)]
private lemma badNaive_epoch1_invariants : ∀ s ≤ N, -η ≤ μ (N + s) 1 0 := by
  have hδ : (0 : ℝ) ≤ 2 * B + 8 := by linarith [hη0.trans_le hηB]
  intro s; induction s with
  | zero => intro _; simpa using (badNaive_epoch0_invariants hη0 hηB hμ0 htraj N le_rfl).2.2.1
  | succ s ih =>
    intro hs; have hlo := ih (Nat.le_of_succ_le hs); let ft : Fin (2 * N) := ⟨N + s, by omega⟩
    have ha1 := htraj.2.2.1 ft 1 (periodEpoch2_le_one ft) 0
    have hxR1 : (x ft 0 : ℝ) ≤ 1 := by exact_mod_cast (htraj.1 ft).le_one 0
    have hsum_eq : (∑ k' : Fin 2, if (periodEpoch 2 (2 * N) (dvd_mul_right 2 N) ft).1 ≤ k'.1
          then μ ft.1 k' 0 else 0) = μ (N + s) 1 0 := by
      simp [periodEpoch2_eq_one ft (by simp [ft]), Fin.sum_univ_two, ft]
    rw [show N + (s + 1) = ft.1 + 1 by dsimp [ft]; omega,
      htraj.2.2.2.2 ft 1 (periodEpoch2_le_one ft) 0]
    by_cases hneg : μ (N + s) 1 0 < 0
    · rw [(badNaive_primal_cases hδ htraj ft).2 (hsum_eq.symm ▸ hneg), Nat.cast_zero]
      nlinarith [ha1.1]
    · nlinarith [ha1.1, hxR1]
private lemma badNaive_preHit_formulas :
    ∀ t ≤ N, (∀ s < t, -(2 * B + 8) < μ s 0 0 ∧ μ s 1 0 < 2 * B + 8) →
      μ t 0 0 = -η * (resPeriodCount x 0 t 0 : ℝ) ∧
      μ t 1 0 = η * ((t : ℝ) / 2 - (resPeriodCount x 0 t 0 : ℝ)) := by
  have hδ : (0 : ℝ) ≤ 2 * B + 8 := by linarith [hη0.trans_le hηB]
  have hinv0 := badNaive_epoch0_invariants hη0 hηB hμ0 htraj
  intro t; induction t with
  | zero => intro _ _; simp [hμ0, resPeriodCount_def]
  | succ t ih =>
    intro ht hlt; obtain ⟨ih0, ih1⟩ := ih (Nat.le_of_succ_le ht) fun s hs ↦ hlt s (by omega)
    let ft : Fin (2 * N) := ⟨t, by omega⟩; have hst := hlt t (Nat.lt_succ_self t)
    have hc := badNaive_aux1_cases hδ htraj ft
    have ha1 : a ft 1 0 = 1 / 2 := le_antisymm (hc.2.1 (by linarith [(hinv0 t (by omega)).2.2.1]))
      (hc.1 hst.2)
    rw [htraj.2.2.2.2 ft 0 (pe2_le0 ft (by simpa using ht)) 0,
      htraj.2.2.2.2 ft 1 (periodEpoch2_le_one ft) 0,
      badNaive_aux0_eq_zero hδ htraj ft (by simpa using ht) hst.1, ha1, ih0, ih1,
      resPeriodCount_succ x (Nat.zero_le t) (by omega : t < 2 * N) 0]
    dsimp only [ft]; push_cast; constructor <;> ring
private lemma badNaive_hit_X1_le
    (hhit : ∃ t < N, μ t 0 0 ≤ -(2 * B + 8) ∨ 2 * B + 8 ≤ μ t 1 0) :
    (resPeriodCount x N (2 * N) 0 : ℝ) ≤ 3 * (N : ℝ) / 4 + 7 / 2 := by
  classical
  have hδp : 0 < 2 * B + 8 := by linarith [hη0.trans_le hηB]
  have hinv0 := badNaive_epoch0_invariants hη0 hηB hμ0 htraj
  have hinv1 := badNaive_epoch1_invariants hη0 hηB hμ0 htraj
  let t₀ := Nat.find hhit; have ht₀s := Nat.find_spec hhit; have ht₀N : t₀ < N := ht₀s.1
  obtain ⟨hμ0_t₀, hμ1_t₀⟩ := badNaive_preHit_formulas hη0 hηB hμ0 htraj t₀ ht₀N.le
    fun s hs ↦ by have := Nat.find_min hhit hs; push Not at this; exact this (hs.trans ht₀N)
  have hsum := abs_le.mp (hinv0 t₀ ht₀N.le).2.1
  have hδ_eta : 2 * B + 8 ≤ η * (N : ℝ) / 4 + 2 * η := by
    have hle := mul_le_mul_of_nonneg_left (by exact_mod_cast ht₀N.le : (t₀ : ℝ) ≤ N) hη0.le
    have : η * ((t₀ : ℝ) / 2 - (resPeriodCount x 0 t₀ 0 : ℝ)) =
      η * (t₀ : ℝ) / 2 - η * (resPeriodCount x 0 t₀ 0 : ℝ) := by ring
    rcases ht₀s.2 with h | h <;> linarith [hμ0_t₀, hμ1_t₀, hsum.1, hsum.2]
  have htel1 : ∀ s ≤ N, μ (N + s) 1 0 ≤
      μ N 1 0 + η * ((s : ℝ) / 2 - (resPeriodCount x N (N + s) 0 : ℝ)) := by
    intro s; induction s with
    | zero => intro _; simp [resPeriodCount_def, show
        (Finset.univ.filter fun t : Fin (2 * N) ↦ N ≤ t.1 ∧ t.1 < N) = ∅ by ext; simp]
    | succ s ih =>
      intro hs; have ihs := ih (Nat.le_of_succ_le hs); let fs : Fin (2 * N) := ⟨N + s, by omega⟩
      have ha1 := (badNaive_aux1_cases hδp.le htraj fs).2.1 (by linarith [hinv1 s (by omega)])
      rw [show N + (s + 1) = (N + s) + 1 by ring, htraj.2.2.2.2 fs 1 (periodEpoch2_le_one fs) 0,
        resPeriodCount_succ x (by omega : N ≤ N + s) (by omega : N + s < 2 * N) 0]
      dsimp only [fs]; push_cast; nlinarith
  have h1 := htel1 N le_rfl; have hloN := hinv1 N le_rfl; rw [← two_mul] at h1 hloN
  have hmul : η * (resPeriodCount x N (2 * N) 0 : ℝ) ≤ η * (3 * (N : ℝ) / 4 + 7 / 2) := by
    have : η * (3 * (N : ℝ) / 4 + 7 / 2) =
        η * (N : ℝ) / 4 + η * (N : ℝ) / 2 + 3 * η + η / 2 := by ring
    linarith [(hinv0 N le_rfl).2.2.2]
  exact le_of_mul_le_mul_left hmul hη0
end BadNaiveProp2

/-- **Proposition 2 (`prop:bad-example`)**: For any `B > 0`, taking `δ = 2 * B + 8`, for ANY
`η ∈ (0, B]` and ANY Algorithm 1 trajectory starting from `μ 0 = 0` on `badNaiveInstance δ`
(`2 ∣ T`), the regret is at least `δ * (T / 16 - 4)`. -/
theorem prop_bad_example (B : ℝ) (hB : 0 < B) :
    let δ := 2 * B + 8; let I := badNaiveInstance δ (by linarith)
    ∀ (η : ℝ), η ∈ Set.Ioc 0 B → ∀ (T : ℕ) (hdiv : 2 ∣ T)
        (x : Fin T → Fin 1 → ℕ) (a : Fin T → Fin 2 → Fin 1 → ℝ) (μ : ℕ → Fin 2 → Fin 1 → ℝ),
        μ 0 = 0 → IsNaivePrimalDualTraj I hdiv (fun _ ↦ 0) η x a μ →
        δ * ((T : ℝ) / 16 - 4) ≤ regret I T (fun _ ↦ 0) x := by
  classical
  intro δ I η ⟨hη0, hηB⟩ T hdiv x a μ hμ0 htraj; obtain ⟨N, rfl⟩ := hdiv
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  by_cases hN : N = 0
  · subst hN; rw [regret_def, totalCost_def, offlineOpt_badNaiveInstance_eq_zero δ hδpos.le
      (dvd_mul_right 2 0)]; simp [I]; linarith
  · have htraj' : IsNaivePrimalDualTraj (badNaiveInstance (2 * B + 8) (by linarith))
        (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ := htraj
    let X₀ := resPeriodCount x 0 N 0; let X₁ := resPeriodCount x N (2 * N) 0
    have hreg_eq : regret I (2 * N) (fun _ ↦ 0) x =
        δ * (X₀ : ℝ) + δ * |((X₀ : ℝ) + (X₁ : ℝ)) - (N : ℝ)| := by
      rw [regret_def, offlineOpt_badNaiveInstance_eq_zero δ hδpos.le (dvd_mul_right 2 N),
        sub_zero, show I = badNaiveInstance δ (by linarith) by rfl, badNaiveInstance,
        totalCost_mkSingleAbs]
      simp only [zero_mul, zero_add, Fin.isValue, ↓reduceIte, one_ne_zero, sub_zero]
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_left_comm,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN), mul_left_comm (2 * (N : ℝ)),
        show |((X₀ : ℝ) + (X₁ : ℝ)) - (N : ℝ)| = |(2 * (N : ℝ)) * (((X₀ : ℝ) + (X₁ : ℝ)) /
          (2 * (N : ℝ)) - 1 / 2)| by congr 1; field_simp,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    have hcore : ((2 * N : ℕ) : ℝ) / 16 - 4 ≤ (X₀ : ℝ) + |((X₀ : ℝ) + (X₁ : ℝ)) - (N : ℝ)| := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl]
      by_cases hhit : ∃ t < N, μ t 0 0 ≤ -δ ∨ δ ≤ μ t 1 0
      · linarith [badNaive_hit_X1_le hη0 hηB hμ0 htraj' hhit,
          neg_le_abs (((X₀ : ℝ) + (X₁ : ℝ)) - (N : ℝ))]
      · push Not at hhit
        obtain ⟨hN0, hN1⟩ := badNaive_preHit_formulas hη0 hηB hμ0 htraj' N le_rfl hhit
        have hN_ub : η * ((N : ℝ) / 2 - 2 * (X₀ : ℝ)) ≤ η * 2 := by
          rw [show η * ((N : ℝ) / 2 - 2 * (X₀ : ℝ)) = μ N 0 0 + μ N 1 0 by rw [hN0, hN1]; ring]
          linarith [(abs_le.mp (badNaive_epoch0_invariants hη0 hηB hμ0 htraj' N le_rfl).2.1).2]
        linarith [le_of_mul_le_mul_left hN_ub hη0, abs_nonneg (((X₀ : ℝ) + (X₁ : ℝ)) - (N : ℝ))]
    rw [hreg_eq, ← mul_add]; exact mul_le_mul_of_nonneg_left hcore hδpos.le

/-- Eventual linear regret corollary of Proposition 2 (`prop:bad-example`). -/
theorem prop_bad_example_linear (B : ℝ) (hB : 0 < B) :
    let δ := 2 * B + 8; let I := badNaiveInstance δ (by linarith)
    ∃ c : ℝ, 0 < c ∧ ∀ (η : ℝ), η ∈ Set.Ioc 0 B → ∀ᶠ N : ℕ in atTop,
      ∀ (x : Fin (2 * N) → Fin 1 → ℕ) (a : Fin (2 * N) → Fin 2 → Fin 1 → ℝ)
        (μ : ℕ → Fin 2 → Fin 1 → ℝ),
        μ 0 = 0 → IsNaivePrimalDualTraj I (dvd_mul_right 2 N) (fun _ ↦ 0) η x a μ →
        c * (2 * N : ℝ) ≤ regret I (2 * N) (fun _ ↦ 0) x := by
  intro δ I; refine ⟨δ / 32, by dsimp [δ]; positivity, fun η hη ↦ ?_⟩
  filter_upwards [eventually_ge_atTop 64] with N hN x a μ hμ0 htraj
  have hbase := prop_bad_example B hB η hη (2 * N) (dvd_mul_right 2 N) x a μ hμ0 htraj
  have hNR : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; rfl] at hbase
  exact (show (δ / 32) * (2 * (N : ℝ)) ≤ δ * ((2 * (N : ℝ)) / 16 - 4) by
    rw [show (δ / 32) * (2 * (N : ℝ)) = δ * ((2 * (N : ℝ)) / 32) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [δ]; linarith)).trans hbase

/-- **Footnote 5 counterexample**: For `ρ₀ = 0, ρ₁ = 1/2`, `η = 1`, `μ 0 = 0`, any `δ ≥ 1`, any
`t₀ : ℕ`, and any even `T = 2 * N` with `N ≥ t₀ + Nat.floor (6 * δ) + 4`, NO trajectory of
Algorithm 1 satisfies `a t 0 0 = 0 ∧ a t 1 0 = 1/2` for all `t ∈ (t₀, N)`. -/
theorem footnote5_counterexample (δ : ℝ) (hδ : 1 ≤ δ) (t₀ N : ℕ)
    (hN : t₀ + Nat.floor (6 * δ) + 4 ≤ N) (x : Fin (2 * N) → Fin 1 → ℕ)
    (a : Fin (2 * N) → Fin 2 → Fin 1 → ℝ) (μ : ℕ → Fin 2 → Fin 1 → ℝ) (hμ0 : μ 0 = 0)
    (htraj : IsNaivePrimalDualTraj (badNaiveInstance δ (by linarith))
      (dvd_mul_right 2 N) (fun _ ↦ 0) 1 x a μ) :
    ¬ ∀ t : Fin (2 * N), t₀ < t.1 → t.1 < N → a t 0 0 = 0 ∧ a t 1 0 = 1 / 2 := by
  intro hpers; let t₁ := t₀ + 1; let t₂ := N - 1; have ht₂_lt_N : t₂ < N := by omega
  have hμ0_le_t₁ := badNaive_mu0_nonpos (by linarith) zero_le_one hδ hμ0 htraj t₁ (by omega)
  have hgap (t : Fin (2 * N)) (ht1 : t₀ < t.1) (ht2 : t.1 < N) :
      -δ ≤ μ t.1 0 0 ∧ -δ ≤ μ t.1 1 0 ∧ μ t.1 1 0 ≤ δ := by
    obtain ⟨ha0, ha1⟩ := hpers t ht1 ht2
    have hm0 := isMinOn_iff.mp (htraj.2.2.2.1 t 0 (pe2_le0 t ht2) 0) 1 ⟨zero_le_one, le_rfl⟩
    have hm1a := isMinOn_iff.mp (htraj.2.2.2.1 t 1 (periodEpoch2_le_one t) 0) 0
      ⟨le_rfl, zero_le_one⟩
    have hm1b := isMinOn_iff.mp (htraj.2.2.2.1 t 1 (periodEpoch2_le_one t) 0) 1
      ⟨zero_le_one, le_rfl⟩
    simp only [badNaiveInstance_devCost, ↓reduceIte, one_ne_zero, ha0, ha1, sub_zero, abs_zero,
      mul_zero, add_zero, abs_one, mul_one, sub_self, show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num,
      show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at hm0 hm1a hm1b
    exact ⟨by linarith, by linarith, by linarith⟩
  have hbd_t₁ := hgap ⟨t₁, by omega⟩ (by dsimp [t₁]; omega) (by dsimp [t₁]; omega)
  have hbd_t₂ := hgap ⟨t₂, by omega⟩ (by dsimp [t₂]; omega) ht₂_lt_N
  have hdrift : ∀ d : ℕ, t₁ + d ≤ t₂ →
      μ (t₁ + d) 1 0 - μ (t₁ + d) 0 0 = (μ t₁ 1 0 - μ t₁ 0 0) + (d : ℝ) * (1 / 2) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd; let fs : Fin (2 * N) := ⟨t₁ + d, by omega⟩
      obtain ⟨ha0, ha1⟩ := hpers fs (by dsimp [fs, t₁]; omega) (by dsimp [fs]; omega)
      rw [show t₁ + (d + 1) = t₁ + d + 1 by ring, htraj.2.2.2.2 fs 0 (pe2_le0 fs
        (by dsimp [fs]; omega)) 0, htraj.2.2.2.2 fs 1 (periodEpoch2_le_one fs) 0, ha0, ha1]
      have : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; rfl
      linarith [ih (Nat.le_of_succ_le hd)]
  have htel := hdrift (t₂ - t₁) (by omega); rw [Nat.add_sub_cancel' (by omega)] at htel
  have hfl : 6 * δ < (Nat.floor (6 * δ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hR : ((Nat.floor (6 * δ) + 2 : ℕ) : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.floor (6 * δ) + 2 ≤ t₂ - t₁)
  push_cast at hR; linarith [hbd_t₂.1, hbd_t₂.2.2, hbd_t₁.2.1, hμ0_le_t₁]

/-! ### Single-epoch dual GD (`alg:single-epoch`) and myopic benchmarks (`alg:benchmark`) -/

/-- Trajectory predicate for Algorithm 3 (`alg:single-epoch`) on a single-epoch instance. -/
def IsSingleEpochDualGDTraj {n m T : ℕ} (I : AllocationInstance 1 n m) (ω : Fin T → Fin n)
    (η : ℝ) (x : Fin T → Fin m → ℕ) (a : Fin T → Fin m → ℝ) (μ : ℕ → Fin m → ℝ) : Prop :=
  (∀ t, IsFeasibleAssign I.allowed (ω t) (x t)) ∧
  (∀ t, IsMinOn (fun v ↦ ∑ i, (v i : ℝ) * (I.cost (ω t) i - μ t.1 i))
    {v | IsFeasibleAssign I.allowed (ω t) v} (x t)) ∧ (∀ t i, a t i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ t, IsMinOn (fun u ↦ ∑ i, I.devCost 0 i (u i) + ∑ i, μ t.1 i * u i)
    {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} (a t)) ∧
  (∀ t i, μ (t.1 + 1) i = μ t.1 i + η * (a t i - (x t i : ℝ)))
lemma isSingleEpochDualGDTraj_def {n m T : ℕ} (I : AllocationInstance 1 n m) (ω : Fin T → Fin n)
    (η : ℝ) (x : Fin T → Fin m → ℕ) (a : Fin T → Fin m → ℝ) (μ : ℕ → Fin m → ℝ) :
    IsSingleEpochDualGDTraj I ω η x a μ = ((∀ t, IsFeasibleAssign I.allowed (ω t) (x t)) ∧
      (∀ t, IsMinOn (fun v ↦ ∑ i, (v i : ℝ) * (I.cost (ω t) i - μ t.1 i))
        {v | IsFeasibleAssign I.allowed (ω t) v} (x t)) ∧ (∀ t i, a t i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, IsMinOn (fun u ↦ ∑ i, I.devCost 0 i (u i) + ∑ i, μ t.1 i * u i)
        {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} (a t)) ∧
      (∀ t i, μ (t.1 + 1) i = μ t.1 i + η * (a t i - (x t i : ℝ)))) := by rfl

/-- Epoch-specific target `ρ̃_{ki}` for `Myopic-Epoch` (`eq:myopic`). -/
noncomputable def myopicEpochTarget {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K)
    (i : Fin m) : ℝ := if k.1 = 0 then I.target k i else ((k.1 + 1 : ℕ) : ℝ) * I.target k i -
  (k.1 : ℝ) * I.target ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ i
@[simp] lemma myopicEpochTarget_zero {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K)
    (hk : k.1 = 0) (i : Fin m) : myopicEpochTarget I k i = I.target k i := by
  simp [myopicEpochTarget, hk]
lemma myopicEpochTarget_eq {K n m : ℕ} (I : AllocationInstance K n m) (k : Fin K) (hk : k.1 ≠ 0)
    (i : Fin m) : ((k.1 + 1 : ℕ) : ℝ) * I.target k i = myopicEpochTarget I k i +
      (k.1 : ℝ) * I.target ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩ i := by
  simp [myopicEpochTarget, hk]

/-- Epoch-specific target `ρ̃_{ki}` for `Smart Myopic-Epoch` (`eq:smart-myopic`). -/
noncomputable def smartMyopicEpochTarget {K n m T : ℕ} (I : AllocationInstance K n m)
    (x : Fin T → Fin m → ℕ) (k : Fin K) (i : Fin m) : ℝ := ((k.1 + 1 : ℕ) : ℝ) * I.target k i -
  (resPeriodCount x 0 (k.1 * (T / K)) i : ℝ) / ((T / K : ℕ) : ℝ)
@[simp] lemma smartMyopicEpochTarget_zero {K n m T : ℕ} (I : AllocationInstance K n m)
    (x : Fin T → Fin m → ℕ) (k : Fin K) (hk : k.1 = 0) (i : Fin m) :
    smartMyopicEpochTarget I x k i = I.target k i := by
  simp [smartMyopicEpochTarget, hk, resPeriodCount_def]
lemma smartMyopicEpochTarget_eq {K n m T : ℕ} (I : AllocationInstance K n m)
    (x : Fin T → Fin m → ℕ) (k : Fin K) (hM : 0 < T / K) (i : Fin m) : I.target k i =
      smartMyopicEpochTarget I x k i / ((k.1 + 1 : ℕ) : ℝ) + (resPeriodCount x 0 (k.1 * (T / K)) i
        : ℝ) / (((k.1 + 1 : ℕ) : ℝ) * ((T / K : ℕ) : ℝ)) := by
  rw [smartMyopicEpochTarget]; have hkpos : ((k.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hMpos : ((T / K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp; ring

/-- Trajectory predicate for Algorithm 4 (`alg:benchmark`, Myopic Benchmark Algorithms). -/
def IsMyopicBenchmarkTraj {K n m T : ℕ} (I : AllocationInstance K n m) (ω : Fin T → Fin n)
    (k : Fin K) (δ η : ℝ) (ρTilde : Fin m → ℝ) (x : Fin T → Fin m → ℕ)
    (a : Fin T → Fin m → ℝ) (μ : ℕ → Fin m → ℝ) : Prop :=
  ∀ t, k.1 * (T / K) ≤ t.1 → t.1 < (k.1 + 1) * (T / K) → IsFeasibleAssign I.allowed (ω t) (x t) ∧
    IsMinOn (fun v ↦ ∑ i, (v i : ℝ) * (I.cost (ω t) i - μ t.1 i))
      {v | IsFeasibleAssign I.allowed (ω t) v} (x t) ∧ (∀ i, a t i ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMinOn (fun u ↦ δ * ∑ i, |u i - ρTilde i| + ∑ i, μ t.1 i * u i)
      {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} (a t) ∧
    (∀ i, μ (t.1 + 1) i = μ t.1 i + η * (a t i - (x t i : ℝ)))
lemma isMyopicBenchmarkTraj_def {K n m T : ℕ} (I : AllocationInstance K n m) (ω : Fin T → Fin n)
    (k : Fin K) (δ η : ℝ) (ρTilde : Fin m → ℝ) (x : Fin T → Fin m → ℕ)
    (a : Fin T → Fin m → ℝ) (μ : ℕ → Fin m → ℝ) : IsMyopicBenchmarkTraj I ω k δ η ρTilde x a μ =
      (∀ t, k.1 * (T / K) ≤ t.1 → t.1 < (k.1 + 1) * (T / K) →
        IsFeasibleAssign I.allowed (ω t) (x t) ∧ IsMinOn (fun v ↦ ∑ i, (v i : ℝ) *
          (I.cost (ω t) i - μ t.1 i)) {v | IsFeasibleAssign I.allowed (ω t) v} (x t) ∧
        (∀ i, a t i ∈ Set.Icc (0 : ℝ) 1) ∧ IsMinOn (fun u ↦ δ * ∑ i, |u i - ρTilde i| +
          ∑ i, μ t.1 i * u i) {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} (a t) ∧
        (∀ i, μ (t.1 + 1) i = μ t.1 i + η * (a t i - (x t i : ℝ)))) := by rfl

/-- Equivalence between `IsSingleEpochDualGDTraj` (`alg:single-epoch`) and
`IsNaivePrimalDualTraj` (`alg:bad-example`) when `K = 1`. -/
theorem singleEpoch_eq_epoch0 {n m T : ℕ} (I : AllocationInstance 1 n m) (ω : Fin T → Fin n)
    (η : ℝ) (x : Fin T → Fin m → ℕ) (a : Fin T → Fin m → ℝ) (μ : ℕ → Fin m → ℝ) :
    IsSingleEpochDualGDTraj I ω η x a μ ↔
      IsNaivePrimalDualTraj I (one_dvd T) ω η x (fun t _ ↦ a t) (fun s _ ↦ μ s) := by
  classical
  rw [isSingleEpochDualGDTraj_def, isNaivePrimalDualTraj_def]
  have hsep (t : Fin T) (ha : ∀ j : Fin m, a t j ∈ Set.Icc (0 : ℝ) 1) :
      IsMinOn (fun u : Fin m → ℝ ↦ ∑ i, I.devCost 0 i (u i) + ∑ i, μ t.1 i * u i)
        {u | ∀ i, u i ∈ Set.Icc (0 : ℝ) 1} (a t) ↔ ∀ i : Fin m,
        IsMinOn (fun u : ℝ ↦ I.devCost 0 i u + μ t.1 i * u) (Set.Icc (0 : ℝ) 1) (a t i) := by
    refine ⟨fun hm i u hu ↦ ?_, fun ha' u hu ↦ by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ ha' i (hu i)⟩
    let u' : Fin m → ℝ := fun j ↦ if j = i then u else a t j
    have hle := isMinOn_iff.mp hm u' fun j ↦ by by_cases hj : j = i <;> simp [u', hj, hu, ha j]
    simp only [← Finset.sum_add_distrib] at hle
    have hse : ∑ j ∈ Finset.univ.erase i, (I.devCost 0 j (u' j) + μ t.1 j * u' j) =
        ∑ j ∈ Finset.univ.erase i, (I.devCost 0 j (a t j) + μ t.1 j * a t j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [u', Finset.ne_of_mem_erase hj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hse] at hle
    simpa [u'] using (add_le_add_iff_right _).mp hle
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, fun t ↦ by simpa [Fin.sum_univ_one] using h2 t,
      fun t _ _ i ↦ h3 t i, fun t k' _ i ↦ by fin_cases k'; exact (hsep t (h3 t)).mp (h4 t) i,
      fun t k' _ i ↦ by fin_cases k'; exact h5 t i⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, fun t ↦ by simpa [Fin.sum_univ_one] using h2 t,
      fun t i ↦ h3 t 0 (by simp) i, fun t ↦ (hsep t fun j ↦ h3 t 0 (by simp) j).mpr fun i ↦
        h4 t 0 (by simp) i, fun t i ↦ h5 t 0 (by simp) i⟩⟩

end Papers.arxiv_2412_12321
